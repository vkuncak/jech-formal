import Lean

/-!
# Executable proof-dependency audit

`#audit_jech "verification/audit-report.json"` audits every loaded public
Jech mathematical definition and theorem. It is a metaprogram, not an axiom
or a theorem about the consistency of the development.

Two checks serve different purposes. Lean's `collectAxioms` verifies the
kernel axiom closure, including declaration types. Separately, an explicit
graph follows proof/definition bodies and resolves `Expr.proj` to the actual
structure field. It does not expand declaration types or all constructor
fields merely because `[SetTheory V]` appears in a signature. Lambda and
let type annotations are omitted; explicit proposition/motive expressions
in bodies are retained. This is syntactic dependency evidence, not a proof
of conservativity over first-order ZF.

The universe firewall is enforced by checking graph reachability after
stopping at four documented upstream bootstrap declarations: `empty_exists`,
`omega`, `mem_omega`, and `univChain_one_inductive`. Raw paths are retained
alongside the cut paths, so this exception never conceals inherited strength.
The source audit separately forbids direct chapter references to the chain.

This module uses private, partial metaprogramming functions to inspect a
finite environment graph. These functions are excluded from mathematical
coverage; they manufacture no proof and are never imported by a math module.
-/

namespace Jech.Audit

open Lean Elab Command

private def allowedAxioms : Array Name :=
  #[`propext, `Classical.choice, `Quot.sound]

private def chainFields : Array Name :=
  #[`ConLeche.SetTheory.univChain, `ConLeche.SetTheory.univChain_mem,
    `ConLeche.SetTheory.univChain_tg]

private def observedTargets : Array Name := chainFields ++
  #[`ConLeche.SetTheory.regularity, `ConLeche.SetTheory.image,
    `ConLeche.SetTheory.mem_image, `Classical.choice, `Classical.choose,
    `Classical.propDecidable, `ConLeche.SetTheory.schoice]

private def bootstrapBoundaries : Array Name :=
  #[`ConLeche.SetTheory.empty_exists, `ConLeche.SetTheory.omega,
    `ConLeche.SetTheory.mem_omega, `ConLeche.SetTheory.univChain_one_inductive]

private def classEliminators : Array Name :=
  #[`ConLeche.SetTheory.mk, `ConLeche.SetTheory.rec,
    `ConLeche.SetTheory.recOn, `ConLeche.SetTheory.casesOn]

private def isProjectName (n : Name) : Bool :=
  let u := privateToUserName n
  (`Jech).isPrefixOf u && !(`Jech.Audit).isPrefixOf u

private def hasGeneratedSegment : Name → Bool
  | .anonymous => false
  | n@(.str p s) => n.isInternalDetail || Lean.Meta.isEqnLikeSuffix s ||
      hasGeneratedSegment p
  | .num _ _ => true

private def isPublicMath (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  isProjectName n && !isPrivateName n && !hasGeneratedSegment n &&
    !isAuxRecursor env n && !isNoConfusion env n &&
    -- Compiler-registered field/parent projections have no separate source
    -- declaration. Their bodies are still traversed when mathematical roots
    -- use them; all-project axiom/unsafe checks also still cover them.
    (env.getProjectionFnInfo? n).isNone &&
    (ci.isDefinition || ci.isTheorem || ci.isInductive)

private partial def expressionDependencies (env : Environment) (e : Expr)
    (acc : NameSet := {}) : NameSet :=
  match e with
  | .const n _ => acc.insert n
  | .app f a => expressionDependencies env a (expressionDependencies env f acc)
  | .lam _ _ b _ => expressionDependencies env b acc
  | .forallE _ a b _ =>
      expressionDependencies env b (expressionDependencies env a acc)
  | .letE _ _ v b _ =>
      expressionDependencies env b (expressionDependencies env v acc)
  | .mdata _ b => expressionDependencies env b acc
  | .proj s i b =>
      let acc := match (getStructureInfo? env s).bind (·.getProjFn? i) with
        | some p => acc.insert p
        | none => acc
      expressionDependencies env b acc
  | _ => acc

private structure DependencyGraph where
  edges : NameMap (Array Name) := {}
  unsafeDecls : NameSet := {}
  partialDecls : NameSet := {}
  missingDecls : NameSet := {}
  hiddenSetTheoryBodies : NameSet := {}

private partial def buildGraph (env : Environment) (todo : List Name)
    (g : DependencyGraph := {}) : DependencyGraph :=
  match todo with
  | [] => g
  | n :: rest =>
    if g.edges.contains n then buildGraph env rest g else
    match env.find? n with
    | none => buildGraph env rest
        { g with edges := g.edges.insert n #[], missingDecls := g.missingDecls.insert n }
    | some ci =>
      let deps := (ci.value? (allowOpaque := true)).map
        (fun e => (expressionDependencies env e).toArray.qsort Name.lt) |>.getD #[]
      let g := { g with edges := g.edges.insert n deps
                        unsafeDecls := if ci.isUnsafe then g.unsafeDecls.insert n else g.unsafeDecls
                        partialDecls := if ci.isPartial then g.partialDecls.insert n else g.partialDecls
                        hiddenSetTheoryBodies :=
                          if (`ConLeche).isPrefixOf n && ci.isAxiom then
                            g.hiddenSetTheoryBodies.insert n
                          else g.hiddenSetTheoryBodies }
      buildGraph env (deps.toList ++ rest) g

private def pathsFrom (g : DependencyGraph) (root : Name) (stops : Array Name)
    (targets : Array Name) : NameMap (Array Name) := Id.run do
  let mut queue : Array (Name × Array Name) := #[(root, #[root])]
  let mut seen : NameSet := {}
  let mut result : NameMap (Array Name) := {}
  let mut pos := 0
  while pos < queue.size do
    let (n, path) := queue[pos]!
    pos := pos + 1
    if seen.contains n then continue
    seen := seen.insert n
    if targets.contains n then result := result.insert n path
    if stops.contains n then continue
    for child in (g.edges.find? n).getD #[] do
      if !seen.contains child then queue := queue.push (child, path.push child)
  return result

private def namesJson (xs : Array Name) : Json := toJson (xs.map Name.toString)

private def pathsJson (paths : NameMap (Array Name)) : Json :=
  Json.mkObj (observedTargets.toList.map fun n =>
    (n.toString, (paths.find? n).map namesJson |>.getD Json.null))

private def pathString (path : Array Name) : String :=
  String.intercalate " → " (path.toList.map Name.toString)

/-- Run the Jech mathematical dependency audit and write its reproducible JSON
report. The command fails on unexpected kernel axioms, missing public
mathematical documentation, unavailable dependency bodies, unsafe mathematical
dependencies, or universe-chain paths outside the declared bootstrap boundary.
This command checks compiled terms; it is not itself a mathematical result. -/
elab "#audit_jech " output:str : command => do
  let env := (← getEnv).setExporting false
  let some stInfo := getStructureInfo? env `ConLeche.SetTheory
    | throwError "Jech audit: ConLeche.SetTheory structure metadata is unavailable"
  for n in chainFields ++ #[`ConLeche.SetTheory.regularity, `ConLeche.SetTheory.image] do
    unless stInfo.fieldInfo.any (·.projFn == n) do
      throwError "Jech audit: cannot resolve SetTheory projection {n}"
  let all := env.constants.toList.toArray
  let generatedProjections := (all.filterMap fun (n, _) =>
    if isProjectName n && (env.getProjectionFnInfo? n).isSome then some n else none).qsort Name.lt
  let mut roots : Array Name := #[]
  for (n, ci) in all do
    if isPublicMath env n ci && (← findDeclarationRangesCore? n).isSome then
      roots := roots.push n
  roots := roots.qsort Name.lt
  if roots.isEmpty then throwError "Jech audit: no mathematical declarations were loaded"
  for (n, ci) in all do
    if isProjectName n then
      if ci.isAxiom then throwError "Jech audit: new project axiom {n}"
      if (ci.isUnsafe || ci.isPartial) && (← findDeclarationRangesCore? n).isSome then
        throwError "Jech audit: unsafe or partial mathematical declaration {n}"
  let graph := buildGraph env roots.toList
  unless graph.missingDecls.isEmpty do
    throwError "Jech audit: missing dependency declarations {graph.missingDecls.toArray}"
  unless graph.hiddenSetTheoryBodies.isEmpty do
    throwError "Jech audit: upstream proof bodies unavailable or axiomatic: \
      {graph.hiddenSetTheoryBodies.toArray}; use an ordinary import/full private view"
  unless graph.unsafeDecls.isEmpty do
    throwError "Jech audit: mathematical bodies reach unsafe declarations {graph.unsafeDecls.toArray}"
  unless graph.partialDecls.isEmpty do
    throwError "Jech audit: mathematical bodies reach partial declarations {graph.partialDecls.toArray}"
  let mut entries : Array Json := #[]
  let mut allAxioms : NameSet := {}
  let mut rawChainRoots : Nat := 0
  let mut substantiveRegularityRoots : Nat := 0
  for n in roots do
    let axs ← collectAxioms n
    for ax in axs do
      unless allowedAxioms.contains ax do
        throwError "Jech audit: {n} depends on unapproved axiom {ax}"
      allAxioms := allAxioms.insert ax
    let doc ← liftIO <| findDocString? env n
    unless doc.any (fun s => !s.trimAscii.toString.isEmpty) do
      throwError "Jech audit: public mathematical declaration lacks documentation: {n}"
    let raw := pathsFrom graph n #[] (observedTargets ++ classEliminators)
    let cut := pathsFrom graph n bootstrapBoundaries (observedTargets ++ classEliminators)
    for target in chainFields do
      if let some path := cut.find? target then
        throwError "Jech audit: universe-chain dependency outside the bootstrap boundary:\n\
          {pathString path}"
    for target in classEliminators do
      if let some path := raw.find? target then
        throwError "Jech audit: SetTheory construction/elimination needs manual field analysis:\n\
          {pathString path}"
    if chainFields.any (raw.contains ·) then rawChainRoots := rawChainRoots + 1
    if cut.contains `ConLeche.SetTheory.regularity then
      substantiveRegularityRoots := substantiveRegularityRoots + 1
    let kind := match env.find? n with
      | some (.thmInfo _) => "theorem"
      | some (.inductInfo _) => "inductive"
      | _ => "definition"
    entries := entries.push <| Json.mkObj [
      ("name", toJson n.toString), ("kind", toJson kind),
      ("documented", toJson true), ("kernel_axioms", namesJson axs),
      ("raw_body_paths", pathsJson raw),
      ("paths_outside_bootstrap", pathsJson cut)]
  let report := Json.mkObj [
    ("status", toJson "passed"),
    ("compiled_audit_status", toJson "passed"),
    ("method", toJson "Lean.collectAxioms plus transitive body graph, including resolved Expr.proj fields"),
    ("scope", toJson "All loaded source-located public Jech mathematical definitions, theorems, and inductives; audit tooling and generated declarations excluded"),
    ("limitations", toJson #[
      "Not a first-order proof-calculus or conservativity theorem.",
      "Body graph omits declaration signatures and lambda/let type annotations; explicit body motives are retained.",
      "Raw inherited universe strength is retained in the report; the firewall permits named empty/Infinity bootstraps.",
      "Classical.choice and Classical.choose paths are syntactic evidence, not an automatic classification of set-level choice."]),
    ("declaration_count", toJson roots.size),
    ("generated_structure_projections", namesJson generatedProjections),
    ("body_graph_node_count", toJson graph.edges.size),
    ("kernel_axioms", namesJson (allAxioms.toArray.qsort Name.lt)),
    ("bootstrap_boundaries", namesJson bootstrapBoundaries),
    ("declarations_with_raw_universe_paths", toJson rawChainRoots),
    ("declarations_with_regularity_outside_bootstrap", toJson substantiveRegularityRoots),
    ("universe_paths_outside_bootstrap", toJson (0 : Nat)),
    ("declarations", Json.arr entries)]
  let path : System.FilePath := output.getString
  if let some parent := path.parent then liftIO <| IO.FS.createDirAll parent
  liftIO <| IO.FS.writeFile path (report.pretty ++ "\n")
  logInfo m!"Jech audit passed: {roots.size} public mathematical declarations; \
    kernel axioms {allAxioms.toArray.qsort Name.lt}; \
    {rawChainRoots} retain documented universe-bootstrap paths; \
    zero universe paths survive the bootstrap cut. Report: {path}"

/-! The weak-fragment audit is deliberately stricter than the ordinary
universe firewall: it follows every declaration type and every binder type,
and permits no ConLeche dependency or bootstrap exception at all. -/

private partial def fullExpressionDependencies (env : Environment) (e : Expr)
    (acc : NameSet := {}) : NameSet :=
  match e with
  | .const n _ => acc.insert n
  | .app f a => fullExpressionDependencies env a (fullExpressionDependencies env f acc)
  | .lam _ t b _ | .forallE _ t b _ =>
      fullExpressionDependencies env b (fullExpressionDependencies env t acc)
  | .letE _ t v b _ => fullExpressionDependencies env b
      (fullExpressionDependencies env v (fullExpressionDependencies env t acc))
  | .mdata _ b => fullExpressionDependencies env b acc
  | .proj s i b =>
      let acc := match (getStructureInfo? env s).bind (·.getProjFn? i) with
        | some p => (acc.insert s).insert p
        | none => acc.insert s
      fullExpressionDependencies env b acc
  | _ => acc

private partial def buildFullGraph (env : Environment) (todo : List Name)
    (g : DependencyGraph := {}) : DependencyGraph :=
  match todo with
  | [] => g
  | n :: rest =>
    if g.edges.contains n then buildFullGraph env rest g else
    match env.find? n with
    | none => buildFullGraph env rest
        { g with edges := g.edges.insert n #[], missingDecls := g.missingDecls.insert n }
    | some ci =>
      let typeDeps := fullExpressionDependencies env ci.type
      let deps := ((ci.value? (allowOpaque := true)).map
        (fun e => fullExpressionDependencies env e typeDeps) |>.getD typeDeps).toArray.qsort Name.lt
      let g := { g with edges := g.edges.insert n deps
                        unsafeDecls := if ci.isUnsafe then g.unsafeDecls.insert n else g.unsafeDecls
                        partialDecls := if ci.isPartial then g.partialDecls.insert n else g.partialDecls }
      buildFullGraph env (deps.toList ++ rest) g

/-- Audit a restricted theorem's complete constant closure, including all
signatures and binder annotations. Only the `FiniteFragment` project namespace
is permitted; every ConLeche dependency is rejected, with no bootstrap cut.
The command writes evidence, not a first-order conservativity theorem. -/
elab "#audit_finite_fragment " "[" roots:ident,* "] " output:str : command => do
  let env := (← getEnv).setExporting false
  let roots := roots.getElems.map (·.getId)
  if roots.isEmpty then throwError "Finite-fragment audit: no roots supplied"
  let mut entries : Array Json := #[]
  for n in roots do
    let some ci := env.find? n
      | throwError "Finite-fragment audit: unknown root {n}"
    let graph := buildFullGraph env [n]
    unless graph.missingDecls.isEmpty do
      throwError "Finite-fragment audit: missing constants {graph.missingDecls.toArray}"
    unless graph.unsafeDecls.isEmpty && graph.partialDecls.isEmpty do
      throwError "Finite-fragment audit: unsafe or partial dependencies"
    let closure := (graph.edges.toList.map Prod.fst).toArray.qsort Name.lt
    let forbidden := closure.filter fun name =>
      let u := privateToUserName name
      (`ConLeche).isPrefixOf u ||
        ((`Jech).isPrefixOf u && !(`Jech.Foundations.FiniteFragment).isPrefixOf u)
    unless forbidden.isEmpty do
      let paths := pathsFrom graph n #[] forbidden
      let witness := forbidden[0]!
      throwError "Finite-fragment audit: forbidden full-foundation dependency:\n\
        {pathString ((paths.find? witness).getD #[n, witness])}"
    let axs ← collectAxioms n
    for ax in axs do
      unless allowedAxioms.contains ax do
        throwError "Finite-fragment audit: unapproved axiom {ax}"
    entries := entries.push <| Json.mkObj [
      ("name", toJson n.toString),
      ("type_constants", namesJson ((fullExpressionDependencies env ci.type).toArray.qsort Name.lt)),
      ("kernel_axioms", namesJson axs),
      ("full_dependency_count", toJson closure.size),
      ("full_dependency_closure", namesJson closure),
      ("forbidden_dependencies", Json.arr #[])]
  let report := Json.mkObj [
    ("status", toJson "passed"),
    ("method", toJson "Transitive type-and-body closure, including binder types and resolved structure projections"),
    ("allowed_project_namespace", toJson "Jech.Foundations.FiniteFragment"),
    ("forbidden_namespace", toJson "ConLeche"),
    ("bootstrap_exceptions", Json.arr #[]),
    ("limitations", toJson #[
      "Syntactic compiled dependency evidence, not a first-order conservativity theorem.",
      "The permitted fragment has semantic Separation and Replacement for Lean predicates and assignments."]),
    ("roots", Json.arr entries)]
  let path : System.FilePath := output.getString
  if let some parent := path.parent then liftIO <| IO.FS.createDirAll parent
  liftIO <| IO.FS.writeFile path (report.pretty ++ "\n")
  logInfo m!"Finite-fragment audit passed: {roots.size} roots; no ConLeche or \
    full-foundation dependencies in types or bodies. Report: {path}"

/-- Check that migrated declarations use none of the listed representation
names or their namespace members in their compiled types and bodies. Follow
resolved projections and binder types. The existing ConLeche bootstrap
boundaries are left in place, and the ordinary universe audit still checks
the raw paths to them. -/
elab "#audit_set_representations " "[" roots:ident,* "] "
    " excluding " "[" excluded:ident,* "]" : command => do
  let env := (← getEnv).setExporting false
  let roots := roots.getElems.map (·.getId)
  let excluded := excluded.getElems.map (·.getId)
  if roots.isEmpty || excluded.isEmpty then
    throwError "Representation audit: supply roots and excluded names"
  let graph := buildFullGraph env roots.toList
  unless graph.missingDecls.isEmpty do
    throwError "Representation audit: missing constants {graph.missingDecls.toArray}"
  let forbidden := (graph.edges.toList.map Prod.fst).toArray.filter fun name =>
    excluded.any (·.isPrefixOf (privateToUserName name))
  let mut faults : Array String := #[]
  for name in roots do
    let paths := pathsFrom graph name bootstrapBoundaries forbidden
    for namePrefix in excluded do
      let hits := paths.toList.filter (fun (target, _) => namePrefix.isPrefixOf (privateToUserName target))
      if let some (_, path) := (hits.toArray.qsort (fun a b => a.2.size < b.2.size))[0]? then
        faults := faults.push (pathString path)
  unless faults.isEmpty do
    throwError "Representation audit: excluded dependencies:\n{String.intercalate "\n" faults.toList}"
  logInfo m!"Representation audit passed for {roots.size} roots with the documented bootstrap cuts. \
    Excluded {excluded.toList}."

end Jech.Audit
