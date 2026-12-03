import Jech.Chapter04.BaireSpace
import Jech.Chapter04.CantorBendixson

/-!
# Closed sets and sequential trees

## A closed set recorded by its finite possibilities

A **sequential tree** is a set of finite natural sequences closed under
taking earlier prefixes. Its nodes record finite information, and its
paths record all infinite sequences compatible with that information.
The empty tree is allowed. A nonempty tree contains the empty sequence.

**Equations (4.4) and (4.5).** A tree $T\subseteq\mathrm{Seq}$ satisfies
$t\in T\Rightarrow t\restriction n\in T$ for every natural $n$, and

$$[T]=\{f\in\mathcal N:(\forall n\in\omega)\ f\restriction n\in T\}.$$

The restriction convention is harmless beyond a node's length: it then
returns the whole node. Equivalently, whenever two finite sequences
satisfy $s\subseteq t\in T$, the shorter sequence $s$ belongs to $T$.

**Equation (4.6).** For a set $F$ of Baire points, put

$$T_F=\{s\in\mathrm{Seq}:(\exists f\in F)\ s\subseteq f\}.$$

Every path set $[T]$ is closed. Conversely, if $F$ is closed, then
$[T_F]=F$. These statements describe exactly how finite information
determines a closed subset of Baire space.

<details class="proof" markdown="1">
<summary>Proof of the closed-set representation</summary>

If $f$ is not a path, some prefix $s=f\restriction n$ is missing from
the tree. Every point extending $s$ has the same length-$n$ prefix and
is also not a path. Thus $O(s)$ witnesses openness of the complement.

Every member of $F$ is a path through $T_F$. For the reverse inclusion,
suppose a path $f$ were outside the closed set $F$. The open complement
contains some cylinder determined by a prefix of $f$. Because that
prefix belongs to $T_F$, a point of $F$ extends it, contradicting the
choice of the cylinder. This argument uses individual witnesses only;
it does not choose a sequence of approximating points of $F$.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem restrict_eq_self_of_domain_subset {f A : V}
    (hf : IsFunction f) (hd : dom f ⊆ˢ A) : restrict f A = f := by
  apply Subset.antisymm (restrict_subset f A)
  intro p hp
  obtain ⟨x, y, rfl⟩ := hf.1 p hp
  exact kpair_mem_restrict.mpr ⟨hp, hd x (mem_dom.mpr ⟨y, hp⟩)⟩

/-- **Source:** Jech, Chapter 4, finite restrictions in (4.4), p.43.
**Statement:** Restricting a finite natural sequence to any natural
ordinal produces another finite natural sequence.
**Proof:** Compare the two natural lengths; the restriction has the
smaller domain, and beyond the original length it is unchanged.
**Formalization:** Both bounded and beyond-length restrictions are covered. -/
theorem finiteSequence_restrict {s n : V}
    (hs : s ∈ˢ finiteSequences (omega : V)) (hn : n ∈ˢ (omega : V)) :
    restrict s n ∈ˢ finiteSequences (omega : V) := by
  obtain ⟨m, hm, hsm⟩ := mem_finiteSequences.mp hs
  rcases (ordinal_natural hn).subset_total (ordinal_natural hm) with hnm | hmn
  · refine mem_finiteSequences.mpr ⟨n, hn, restrict_isFunction hsm.1 n, ?_, ?_⟩
    · apply dom_restrict_eq_of_subset
      rwa [hsm.2.1]
    · exact fun x hx => hsm.2.2 x (ran_mono (restrict_subset s n) x hx)
  · have hd : dom s ⊆ˢ n := hsm.2.1.symm ▸ hmn
    rw [restrict_eq_self_of_domain_subset hsm.1 hd]
    exact hs

/-- **Source:** Jech, Chapter 4, equivalent prefix conventions in (4.4), p.43.
**Statement:** A finite natural subgraph of another finite sequence is
its restriction to the shorter graph's domain.
**Proof:** Domain inclusion follows from graph inclusion; their values
agree on that domain. **Formalization:** Identifies the actual finite graphs. -/
theorem finiteSequence_eq_restrict {s t : V}
    (hs : s ∈ˢ finiteSequences (omega : V)) (ht : t ∈ˢ finiteSequences (omega : V))
    (hst : s ⊆ˢ t) : restrict t (dom s) = s := by
  obtain ⟨_, _, hsF⟩ := mem_finiteSequences.mp hs
  obtain ⟨_, _, htF⟩ := mem_finiteSequences.mp ht
  have hd := dom_restrict_eq_of_subset (dom_mono hst)
  apply function_ext (restrict_isFunction htF.1 _) hsF.1 hd
  intro i hi
  have his : i ∈ˢ dom s := hd ▸ hi
  rw [value_restrict htF.1 (dom_mono hst i his) his]
  exact (((function_subset_iff hsF.1 htF.1).mp hst).2 i his).symm

/-- **Source:** Jech, Chapter 4, equation (4.4), p.43.
**Definition:** A sequential tree is an internal set of finite natural
sequences closed under taking shorter finite subgraphs.
**Rationale:** Finite natural domains make graph inclusion exactly prefix extension.
**Formalization:** The equivalence with arbitrary-natural restrictions follows below. -/
structure IsSequentialTree (T : V) : Prop where
  subsets : T ⊆ˢ finiteSequences omega
  downward : ∀ {s t}, s ∈ˢ finiteSequences omega → t ∈ˢ T → s ⊆ˢ t → s ∈ˢ T

/-- **Source:** Jech, Chapter 4, equation (4.4), p.43.
**Statement:** The tree predicate is equivalent to closure under every
natural restriction. **Proof:** Restrictions are finite subgraphs;
conversely a finite subgraph is the restriction to its own natural domain.
**Formalization:** This includes restrictions beyond the original node length. -/
theorem sequentialTree_iff_restrictions {T : V} :
    IsSequentialTree T ↔ T ⊆ˢ finiteSequences (omega : V) ∧
      ∀ t, t ∈ˢ T → ∀ n, n ∈ˢ (omega : V) → restrict t n ∈ˢ T := by
  constructor
  · intro hT
    refine ⟨hT.subsets, ?_⟩
    intro t ht n hn
    exact hT.downward (finiteSequence_restrict (hT.subsets t ht) hn)
      ht (restrict_subset t n)
  · rintro ⟨hT, hres⟩
    refine ⟨hT, ?_⟩
    intro s t hs ht hst
    obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp hs
    have h := hres t ht n hn
    rw [← hsn.2.1, finiteSequence_eq_restrict hs (hT t ht) hst] at h
    exact h

/-- **Source:** Jech, Chapter 4, equation (4.5), p.43.
**Definition:** The path set consists of Baire points whose every natural
prefix belongs to the node set.
**Rationale:** Infinite compatibility is tested by finite observations.
**Formalization:** Separation forms an actual subset of the Baire carrier. -/
noncomputable def treePaths (T : V) : V :=
  sep baireSpace (fun f => ∀ n, n ∈ˢ (omega : V) → bairePrefix f n ∈ˢ T)

/-- **Source:** Jech, Chapter 4, equation (4.5), p.43.
**Statement:** Path membership means Baire membership and membership of
every finite prefix in the tree.
**Proof:** Expand Separation. **Formalization:** No tree premise is needed for this membership law. -/
theorem mem_treePaths {T f : V} : f ∈ˢ treePaths T ↔
    f ∈ˢ (baireSpace : V) ∧ ∀ n, n ∈ˢ (omega : V) → bairePrefix f n ∈ˢ T := mem_sep

/-- **Source:** Jech, Chapter 4, path containment in (4.5), p.43.
**Statement:** Enlarging the node set enlarges the path set.
**Proof:** Every finite prefix in the smaller set remains in the larger one.
**Formalization:** The conclusion is an internal set inclusion. -/
theorem treePaths_mono {S T : V} (hST : S ⊆ˢ T) : treePaths S ⊆ˢ treePaths T :=
  fun _ hf => mem_treePaths.mpr ⟨(mem_treePaths.mp hf).1,
    fun n hn => hST _ ((mem_treePaths.mp hf).2 n hn)⟩

/-- **Source:** Jech, Chapter 4, closedness following (4.5), p.43.
**Statement:** Every path set is closed in Baire space.
**Proof:** A missing prefix determines an open cylinder containing no path.
**Formalization:** The statement even holds for node sets not closed under prefixes. -/
theorem treePaths_closed (T : V) : IsClosed baireTopology baireSpace (treePaths T) := by
  classical
  refine ⟨sep_subset, mem_topologyFromBasis.mpr ⟨sep_subset, ?_⟩⟩
  intro f hf
  have hfB := (mem_diff.mp hf).1
  have hmissing : ∃ n, n ∈ˢ (omega : V) ∧ ¬ bairePrefix f n ∈ˢ T := by
    apply Classical.byContradiction
    intro hnone
    apply (mem_diff.mp hf).2
    refine mem_treePaths.mpr ⟨hfB, ?_⟩
    intro n hn
    apply Classical.byContradiction
    exact fun h => hnone ⟨n, hn, h⟩
  obtain ⟨n, hn, hbad⟩ := hmissing
  refine ⟨baireCylinder (bairePrefix f n),
    mem_image.mpr ⟨_, bairePrefix_mem hfB hn, rfl⟩, bairePrefix_self_mem hfB, ?_⟩
  intro g hg
  have hg' := mem_baireCylinder.mp hg
  refine mem_diff.mpr ⟨hg'.1, ?_⟩
  intro hpath
  have he := bairePrefix_eq_of_subset (bairePrefix_function hfB hn) hg'.1 hn hg'.2
  exact hbad (he ▸ (mem_treePaths.mp hpath).2 n hn)

/-- **Source:** Jech, Chapter 4, equation (4.6), p.43.
**Definition:** The tree of a set of Baire points consists of all finite
natural prefixes realized by those points.
**Rationale:** It records exactly the finite information visible in the set.
**Formalization:** Separation bounds the node set by the internal finite-sequence carrier. -/
noncomputable def closedTree (F : V) : V :=
  sep (finiteSequences omega) (fun s => ∃ f, f ∈ˢ F ∧ s ⊆ˢ f)

/-- **Source:** Jech, Chapter 4, equation (4.6), p.43.
**Statement:** A node of the associated tree is a finite natural sequence
extending to a member of the original set.
**Proof:** Expand Separation. **Formalization:** The extending point remains an explicit witness. -/
theorem mem_closedTree {F s : V} : s ∈ˢ closedTree F ↔
    s ∈ˢ finiteSequences (omega : V) ∧ ∃ f, f ∈ˢ F ∧ s ⊆ˢ f := mem_sep

/-- **Source:** Jech, Chapter 4, tree claim following (4.6), p.43.
**Statement:** The associated node set is a sequential tree.
**Proof:** Any shorter prefix extends to the same witnessing point.
**Formalization:** No simultaneous choice of witnesses is required. -/
theorem closedTree_isTree (F : V) : IsSequentialTree (closedTree F) := by
  refine ⟨sep_subset, ?_⟩
  intro s t hs ht hst
  obtain ⟨_, f, hf, htf⟩ := mem_closedTree.mp ht
  exact mem_closedTree.mpr ⟨hs, f, hf, Subset.trans hst htf⟩

/-- **Source:** Jech, Chapter 4, associated-tree monotonicity, p.43.
**Statement:** Inclusion of point sets implies inclusion of their associated trees.
**Proof:** Retain each prefix witness in the larger set.
**Formalization:** This is an internal set inclusion. -/
theorem closedTree_mono {F G : V} (hFG : F ⊆ˢ G) : closedTree F ⊆ˢ closedTree G := by
  intro s hs
  obtain ⟨hs, f, hf, hsf⟩ := mem_closedTree.mp hs
  exact mem_closedTree.mpr ⟨hs, f, hFG f hf, hsf⟩

/-- **Source:** Jech, Chapter 4, representation after (4.6), p.43.
**Statement:** A Baire subset is contained in the path set of its associated tree.
**Proof:** Every prefix is witnessed by the point itself.
**Formalization:** The carrier-inclusion premise is explicit. -/
theorem subset_paths_closedTree {F : V} (hF : F ⊆ˢ (baireSpace : V)) :
    F ⊆ˢ treePaths (closedTree F) := by
  intro f hf
  refine mem_treePaths.mpr ⟨hF f hf, ?_⟩
  intro n hn
  exact mem_closedTree.mpr ⟨bairePrefix_mem (hF f hf) hn, f, hf, restrict_subset f n⟩

/-- **Source:** Jech, Chapter 4, exact representation after (4.6), p.43.
**Statement:** A closed Baire set is exactly the path set of its associated tree.
**Proof:** A point outside the closed set has a disjoint prefix cylinder,
which contradicts that prefix's membership in the associated tree.
**Formalization:** The equality identifies actual internal subsets of Baire space. -/
theorem treePaths_closedTree {F : V} (hF : IsClosed baireTopology baireSpace F) :
    treePaths (closedTree F) = F := by
  classical
  apply Subset.antisymm _ (subset_paths_closedTree hF.1)
  intro f hf
  apply Classical.byContradiction
  intro hnot
  have hpath := mem_treePaths.mp hf
  obtain ⟨n, hn, hO⟩ := baire_open_prefix hF.2 (mem_diff.mpr ⟨hpath.1, hnot⟩)
  obtain ⟨_, g, hg, hpre⟩ := mem_closedTree.mp (hpath.2 n hn)
  exact (mem_diff.mp (hO g (mem_baireCylinder.mpr ⟨hF.1 g hg, hpre⟩))).2 hg

/-- **Source:** Jech, Chapter 4, Exercise 4.18, p.45.
**Definition:** A tree has no maximal node when every node has a proper
extension in the tree. **Rationale:** This excludes finite dead ends.
**Formalization:** Proper extension includes graph inclusion and graph inequality. -/
def HasNoMaximalNodes (T : V) : Prop :=
  ∀ s, s ∈ˢ T → ∃ t, t ∈ˢ T ∧ s ⊆ˢ t ∧ s ≠ t

/-!
## Exercise 4.18 — closed sets and trees without dead ends

**Statement.** Prove that $T_F$ has no maximal node. Show that
$F\mapsto T_F$ is a one-to-one correspondence between closed subsets
of Baire space and sequential trees without maximal nodes.

The distinction matters: an arbitrary tree may contain dead ends that
lie on no infinite path. Such nodes disappear when one passes from
$T$ to $[T]$ and then back to $T_{[T]}$. A tree without maximal nodes
loses no information in this process.

<details class="proof" markdown="1">
<summary>Solution: extending a node and choosing a branch</summary>

A prefix realized by an infinite point has a one-coordinate-longer
prefix realized by the same point, so $T_F$ has no maximal node.
Conversely, any proper extension of a node has a first new coordinate.
Restricting to that coordinate gives a one-step extension in the tree.

Choose the least natural number that gives such an immediate extension,
then repeat this fixed rule by recursion on omega. The union of the
successive finite graphs is a Baire point, since every natural position
eventually enters its domain and assigned values never change. All its
prefixes belong to the tree. Thus every node lies on a path. The two
constructions are now inverse: $[T_F]=F$ for closed $F$, and
$T_{[T]}=T$ for trees without maximal nodes. Least natural successors
replace any appeal to countable Choice.

</details>
-/

/-- **Source:** Jech, Chapter 4, Exercise 4.18, p.45.
**Statement:** The associated tree of a Baire subset has no maximal node.
**Proof:** Extend a realized prefix by the next value of its witnessing point.
**Formalization:** A longer restriction has a strictly larger natural domain. -/
theorem closedTree_noMaximal {F : V} (hF : F ⊆ˢ (baireSpace : V)) :
    HasNoMaximalNodes (closedTree F) := by
  intro s hs
  obtain ⟨hsseq, f, hf, hsf⟩ := mem_closedTree.mp hs
  obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp hsseq
  have hfB := hF f hf
  have hp := bairePrefix_function hfB (vsucc_mem_omega hn)
  refine ⟨bairePrefix f (vsucc n), mem_closedTree.mpr
    ⟨bairePrefix_mem hfB (vsucc_mem_omega hn), f, hf, restrict_subset f _⟩, ?_, ?_⟩
  · intro p hps
    obtain ⟨i, y, rfl⟩ := hsn.1.1 p hps
    exact kpair_mem_restrict.mpr ⟨hsf _ hps,
      mem_vsucc.mpr (Or.inl (hsn.2.1 ▸ mem_dom.mpr ⟨y, hps⟩))⟩
  · intro he
    have hd := congrArg dom he
    rw [hsn.2.1, hp.2.1] at hd
    exact natural_ne_vsucc hn hd

private theorem finiteSequence_append_function {s n a : V}
    (hs : IsFunctionFrom s n omega) (hn : n ∈ˢ (omega : V))
    (ha : a ∈ˢ (omega : V)) : IsFunctionFrom (sequenceAppend s n a) (vsucc n) omega := by
  have hseq : IsSequence s n := ⟨ordinal_natural hn, hs.1, hs.2.1⟩
  refine ⟨(hseq.append a).2.1, (hseq.append a).2.2, ?_⟩
  intro y hy
  obtain ⟨i, hi⟩ := mem_ran.mp hy
  rcases kpair_mem_sequenceAppend.mp hi with hi | ⟨_, rfl⟩
  · exact hs.2.2 y (mem_ran.mpr ⟨i, hi⟩)
  · exact ha

/-- **Source:** Jech, Chapter 4, Exercise 4.18, p.45.
**Statement:** In a sequential tree without maximal nodes, every node
has a one-coordinate extension in the tree.
**Proof:** A proper extension has a first new coordinate; truncate it
immediately after that coordinate.
**Formalization:** The new entry is a natural number and the extension is an actual appended graph. -/
theorem tree_immediate_extension {T s : V} (hT : IsSequentialTree T)
    (hno : HasNoMaximalNodes T) (hs : s ∈ˢ T) :
    ∃ a, a ∈ˢ (omega : V) ∧ sequenceAppend s (dom s) a ∈ˢ T := by
  obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp (hT.subsets s hs)
  obtain ⟨t, ht, hst, hne⟩ := hno s hs
  obtain ⟨m, hm, htm⟩ := mem_finiteSequences.mp (hT.subsets t ht)
  have hnm : n ⊆ˢ m := by
    have h := dom_mono hst
    rwa [hsn.2.1, htm.2.1] at h
  have hnmem : n ∈ˢ m := by
    rcases ((ordinal_natural hn).subset_iff (ordinal_natural hm)).mp hnm with he | hmem
    · apply False.elim
      apply hne
      apply function_ext hsn.1 htm.1
      · rw [hsn.2.1, htm.2.1, he]
      · exact ((function_subset_iff hsn.1 htm.1).mp hst).2
    · exact hmem
  have ha := function_value_mem htm hnmem
  have happ := finiteSequence_append_function hsn hn ha
  refine ⟨value t n, ha, ?_⟩
  rw [hsn.2.1]
  apply hT.downward (mem_finiteSequences.mpr ⟨vsucc n, vsucc_mem_omega hn, happ⟩) ht
  intro p hp
  rcases mem_binUnion.mp hp with hp | hp
  · exact hst p hp
  · have he := mem_sing.mp hp
    rw [he]
    exact pair_value_mem htm.1 (htm.2.1.symm ▸ hnmem)

/-- **Source:** Jech, Chapter 4, canonical branch construction for Exercise 4.18,
p.45. **Definition:** Extend a node by the least natural entry that keeps
it in the tree. **Rationale:** Natural order supplies a unique successor choice.
**Formalization:** The rule is totalized outside its proved successful domain. -/
noncomputable def treeNext (T s : V) : V :=
  sequenceAppend s (dom s)
    (ordinalLeast omega (fun a => sequenceAppend s (dom s) a ∈ˢ T))

/-- **Source:** Jech, Chapter 4, canonical branch construction, p.45.
**Statement:** The least-successor rule stays in the tree, extends the
current node, and increases its length by one.
**Proof:** Apply ordinal leastness to the immediate-extension witness.
**Formalization:** No choice of successors from arbitrary sets is postulated. -/
theorem treeNext_spec {T s : V} (hT : IsSequentialTree T)
    (hno : HasNoMaximalNodes T) (hs : s ∈ˢ T) :
    treeNext T s ∈ˢ T ∧ s ⊆ˢ treeNext T s ∧
      dom (treeNext T s) = vsucc (dom s) := by
  have hleast := ordinalLeast_spec ordinal_omega
    (fun a => sequenceAppend s (dom s) a ∈ˢ T) (tree_immediate_extension hT hno hs)
  obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp (hT.subsets s hs)
  have hseq : IsSequence s (dom s) := ⟨hsn.2.1.symm ▸ ordinal_natural hn, hsn.1, rfl⟩
  exact ⟨hleast.2.1, fun _ hp => mem_binUnion.mpr (Or.inl hp),
    (hseq.append _).2.2⟩

/-- **Source:** Jech, Chapter 4, canonical branch construction for Exercise 4.18,
p.45. **Definition:** The nth branch stage is the nth iterate of the least
successor rule, starting at the prescribed node.
**Rationale:** Recursion gives all finite approximations in one internal sequence.
**Formalization:** The iteration uses the proved omega recursion from Chapter 2. -/
noncomputable def treeStage (T s n : V) : V :=
  value (omegaIteration (treeNext T) s) n

/-- **Source:** Jech, Chapter 4, branch recursion, p.45.
**Statement:** The initial branch stage is the specified node.
**Proof:** Use the zero equation for omega iteration.
**Formalization:** The statement is equality of internal finite graphs. -/
theorem treeStage_zero (T s : V) : treeStage T s empty = s :=
  omegaIteration_zero _ _

/-- **Source:** Jech, Chapter 4, branch recursion, p.45.
**Statement:** Each next branch stage applies the least-successor rule.
**Proof:** Use the successor equation for omega iteration.
**Formalization:** The index is an actual natural ordinal. -/
theorem treeStage_succ (T s : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    treeStage T s (vsucc n) = treeNext T (treeStage T s n) :=
  omegaIteration_succ _ _ hn

/-- **Source:** Jech, Chapter 4, branch-recursion invariant, p.45.
**Statement:** All natural branch stages remain nodes of the tree.
**Proof:** Induct using the successful least-successor specification.
**Formalization:** The starting node and no-maximal-node premise are explicit. -/
theorem treeStage_mem {T s n : V} (hT : IsSequentialTree T)
    (hno : HasNoMaximalNodes T) (hs : s ∈ˢ T) (hn : n ∈ˢ (omega : V)) :
    treeStage T s n ∈ˢ T := by
  apply natural_induction (fun n => treeStage T s n ∈ˢ T) _ _ hn
  · rwa [treeStage_zero]
  · intro m hm ih
    rw [treeStage_succ _ _ hm]
    exact (treeNext_spec hT hno ih).1

/-- **Source:** Jech, Chapter 4, increasing branch stages, p.45.
**Statement:** Each finite approximation is contained in its successor.
**Proof:** Apply the graph inclusion in the successor specification.
**Formalization:** Earlier assigned values are never changed. -/
theorem treeStage_subset_succ {T s n : V} (hT : IsSequentialTree T)
    (hno : HasNoMaximalNodes T) (hs : s ∈ˢ T) (hn : n ∈ˢ (omega : V)) :
    treeStage T s n ⊆ˢ treeStage T s (vsucc n) := by
  rw [treeStage_succ _ _ hn]
  exact (treeNext_spec hT hno (treeStage_mem hT hno hs hn)).2.1

/-- **Source:** Jech, Chapter 4, increasing branch stages, p.45.
**Statement:** An earlier branch stage is contained in every later stage.
**Proof:** Induct through successive inclusions.
**Formalization:** Natural numerals faithfully index the internal omega sequence. -/
theorem treeStage_mono {T s : V} (hT : IsSequentialTree T)
    (hno : HasNoMaximalNodes T) (hs : s ∈ˢ T) {m n : Nat} (hmn : m ≤ n) :
    treeStage T s (vnat m) ⊆ˢ treeStage T s (vnat n) := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hmn
    exact Subset.refl _
  | succ n ih =>
    rcases Nat.le_or_eq_of_le_succ hmn with h | h
    · exact Subset.trans (ih h) (treeStage_subset_succ hT hno hs (vnat_mem_omega n))
    · subst m
      exact Subset.refl _

/-- **Source:** Jech, Chapter 4, exhaustion of the branch domain, p.45.
**Statement:** After n steps the branch stage has length at least n.
**Proof:** Each step adds one coordinate to a natural-length node.
**Formalization:** This lower bound suffices for the union to have exact domain omega. -/
theorem treeStage_domain_long {T s : V} (hT : IsSequentialTree T)
    (hno : HasNoMaximalNodes T) (hs : s ∈ˢ T) (n : Nat) :
    vnat n ⊆ˢ dom (treeStage T s (vnat n)) := by
  induction n with
  | zero => exact empty_subset _
  | succ n ih =>
    have hn := vnat_mem_omega (V := V) n
    have hstage := treeStage_mem hT hno hs hn
    have hdom := (treeNext_spec hT hno hstage).2.2
    change vsucc (vnat n) ⊆ˢ dom (treeStage T s (vsucc (vnat n)))
    rw [treeStage_succ _ _ hn, hdom]
    intro i hi
    rcases mem_vsucc.mp hi with hi | rfl
    · exact mem_vsucc.mpr (Or.inl (ih i hi))
    · obtain ⟨m, hm, hsm⟩ := mem_finiteSequences.mp (hT.subsets _ hstage)
      have hsub : vnat n ⊆ˢ m := hsm.2.1 ▸ ih
      rcases ((ordinal_natural hn).subset_iff (ordinal_natural hm)).mp hsub with he | hmem
      · rw [hsm.2.1, he]
        exact self_mem_vsucc _
      · exact mem_vsucc.mpr (Or.inl (hsm.2.1.symm ▸ hmem))

/-- **Source:** Jech, Chapter 4, canonical path in Exercise 4.18, p.45.
**Definition:** The canonical branch is the union of all least-successor
stages. **Rationale:** Compatible finite information determines one infinite graph.
**Formalization:** Replacement on omega and Union form the actual path set of pairs. -/
noncomputable def treeBranch (T s : V) : V :=
  sUnion (image (treeStage T s) omega)

/-- **Source:** Jech, Chapter 4, branch-union membership, p.45.
**Statement:** A pair belongs to the branch exactly when it occurs at
some natural stage. **Proof:** Expand union and image membership.
**Formalization:** The stage witness is an internal natural. -/
theorem mem_treeBranch {T s p : V} : p ∈ˢ treeBranch T s ↔
    ∃ n, n ∈ˢ (omega : V) ∧ p ∈ˢ treeStage T s n := by
  constructor
  · intro hp
    obtain ⟨a, ha, hp⟩ := mem_sUnion.mp hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ha
    exact ⟨n, hn, hp⟩
  · rintro ⟨n, hn, hp⟩
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨n, hn, rfl⟩, hp⟩

/-- **Source:** Jech, Chapter 4, branch construction for Exercise 4.18, p.45.
**Statement:** The union of the least-successor stages is a Baire point.
**Proof:** Two graph pairs occur together at a later stage, giving
functionality; growing domains exhaust omega, and all values remain natural.
**Formalization:** Verifies the complete internal function-space specification. -/
theorem treeBranch_mem_baire {T s : V} (hT : IsSequentialTree T)
    (hno : HasNoMaximalNodes T) (hs : s ∈ˢ T) :
    treeBranch T s ∈ˢ (baireSpace : V) := by
  have hstage : ∀ n, n ∈ˢ (omega : V) →
      IsFunctionFrom (treeStage T s n) (dom (treeStage T s n)) omega := by
    intro n hn
    obtain ⟨_, _, hF⟩ := mem_finiteSequences.mp (hT.subsets _ (treeStage_mem hT hno hs hn))
    exact ⟨hF.1, rfl, hF.2.2⟩
  apply mem_baireSpace.mpr
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨n, hn, hp⟩ := mem_treeBranch.mp hp
    exact (hstage n hn).1.1 p hp
  · intro i y z hy hz
    obtain ⟨n, hn, hy⟩ := mem_treeBranch.mp hy
    obtain ⟨m, hm, hz⟩ := mem_treeBranch.mp hz
    obtain ⟨n, rfl⟩ := mem_omega_iff.mp hn
    obtain ⟨m, rfl⟩ := mem_omega_iff.mp hm
    rcases Nat.le_total n m with h | h
    · exact (hstage _ (vnat_mem_omega m)).1.2 i y z
        (treeStage_mono hT hno hs h _ hy) hz
    · exact (hstage _ (vnat_mem_omega n)).1.2 i y z hy
        (treeStage_mono hT hno hs h _ hz)
  · apply ext
    intro i
    constructor
    · intro hi
      obtain ⟨y, hy⟩ := mem_dom.mp hi
      obtain ⟨n, hn, hy⟩ := mem_treeBranch.mp hy
      obtain ⟨m, hm, hF⟩ := mem_finiteSequences.mp (hT.subsets _ (treeStage_mem hT hno hs hn))
      exact ordinal_omega.transitive _ _ hm (hF.2.1 ▸ mem_dom.mpr ⟨y, hy⟩)
    · intro hi
      obtain ⟨n, rfl⟩ := mem_omega_iff.mp hi
      have hdom := treeStage_domain_long hT hno hs (n + 1) _ (self_mem_vsucc (vnat n))
      exact mem_dom.mpr ⟨_, mem_treeBranch.mpr ⟨vnat (n + 1), vnat_mem_omega _,
        pair_value_mem (hstage _ (vnat_mem_omega (n + 1))).1 hdom⟩⟩
  · intro y hy
    obtain ⟨i, hi⟩ := mem_ran.mp hy
    obtain ⟨n, hn, hi⟩ := mem_treeBranch.mp hi
    exact (hstage n hn).2.2 y (mem_ran.mpr ⟨i, hi⟩)

/-- **Source:** Jech, Chapter 4, Exercise 4.18, p.45.
**Statement:** Every node in a tree without maximal nodes has the
constructed infinite branch extending it.
**Proof:** Each finite prefix of the union is contained in a sufficiently
long stage and hence belongs to the tree; the initial stage is retained.
**Formalization:** Returns the specified least-successor branch, not an unspecified chosen path. -/
theorem treeBranch_spec {T s : V} (hT : IsSequentialTree T)
    (hno : HasNoMaximalNodes T) (hs : s ∈ˢ T) :
    treeBranch T s ∈ˢ treePaths T ∧ s ⊆ˢ treeBranch T s := by
  have hf := treeBranch_mem_baire hT hno hs
  have hF := mem_baireSpace.mp hf
  have hstageSub : ∀ n, n ∈ˢ (omega : V) → treeStage T s n ⊆ˢ treeBranch T s :=
    fun n hn _ hp => mem_treeBranch.mpr ⟨n, hn, hp⟩
  refine ⟨mem_treePaths.mpr ⟨hf, ?_⟩, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
    have hn := vnat_mem_omega (V := V) k
    have ht := treeStage_mem hT hno hs hn
    obtain ⟨m, _, htm⟩ := mem_finiteSequences.mp (hT.subsets _ ht)
    have hp := bairePrefix_function hf hn
    apply hT.downward (bairePrefix_mem hf hn) ht
    apply (function_subset_iff hp.1 htm.1).mpr
    refine ⟨hp.2.1.symm ▸ treeStage_domain_long hT hno hs k, ?_⟩
    intro i hi
    have hin := hp.2.1 ▸ hi
    rw [bairePrefix_value hf hn hin]
    exact (((function_subset_iff htm.1 hF.1).mp (hstageSub _ hn)).2
      i (treeStage_domain_long hT hno hs k i hin)).symm
  · have h := hstageSub empty empty_mem_omega
    rwa [treeStage_zero] at h

/-- **Source:** Jech, Chapter 4, Exercise 4.18, p.45.
**Statement:** A sequential tree without maximal nodes is recovered from
its path set. **Proof:** Every node lies on its canonical branch;
every finite prefix of a path belongs to the original tree.
**Formalization:** This is the second exact inverse identity in the correspondence. -/
theorem closedTree_treePaths {T : V} (hT : IsSequentialTree T)
    (hno : HasNoMaximalNodes T) : closedTree (treePaths T) = T := by
  apply Subset.antisymm
  · intro s hs
    obtain ⟨hsseq, f, hf, hsf⟩ := mem_closedTree.mp hs
    obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp hsseq
    have hp := mem_treePaths.mp hf
    have he := bairePrefix_eq_of_subset hsn hp.1 hn hsf
    exact he ▸ hp.2 n hn
  · intro s hs
    exact mem_closedTree.mpr ⟨hT.subsets s hs, treeBranch T s,
      (treeBranch_spec hT hno hs).1, (treeBranch_spec hT hno hs).2⟩

/-- **Source:** Jech, Chapter 4, Exercise 4.18, p.45.
**Statement:** The closed-set/tree constructions are mutually inverse
between closed Baire subsets and sequential trees without maximal nodes.
**Proof:** Combine the two representation equalities and the corresponding
closedness and no-maximal-node facts.
**Formalization:** Both directions include their precise carrier conditions. -/
theorem closed_sets_pruned_trees :
    (∀ F : V, IsClosed baireTopology baireSpace F →
      IsSequentialTree (closedTree F) ∧ HasNoMaximalNodes (closedTree F) ∧
        treePaths (closedTree F) = F) ∧
    (∀ T : V, IsSequentialTree T → HasNoMaximalNodes T →
      IsClosed baireTopology baireSpace (treePaths T) ∧ closedTree (treePaths T) = T) :=
  ⟨fun F hF => ⟨closedTree_isTree F, closedTree_noMaximal hF.1, treePaths_closedTree hF⟩,
    fun T hT hno => ⟨treePaths_closed T, closedTree_treePaths hT hno⟩⟩

/-!
## Lemma 4.11 — perfect sets and perfect trees

**Lemma 4.11.** A closed Baire set is nonempty and perfect exactly when
its associated tree is nonempty and every node has two incomparable
extensions in the tree. Incomparable means that neither finite graph
extends the other. The two extensions need not occur at the immediately
next level: splitting may happen further along a branch.

**Equation (4.7).** The splitting derivative retains precisely those
nodes above which such a pair of extensions exists:

$$T'=\{t\in T:(\exists s_1,s_2\in T)\ t\subseteq s_1,s_2
\text{ and }s_1,s_2\text{ are incomparable}\}.$$

It is again a tree and is contained in $T$. A nonempty tree is perfect
exactly when this operation leaves it unchanged.

<details class="proof" markdown="1">
<summary>Proof of the perfect-set characterization</summary>

If $F$ is perfect, a cylinder around a point of $F$ contains another
point of $F$. The two points differ at a natural coordinate. Taking
their prefixes long enough to include that coordinate and the original
prefix gives incomparable extensions in $T_F$.

Conversely, in a perfect tree every node lies on an infinite path, by
the least-successor construction. Given a path and one of its prefix
neighborhoods, split that prefix into two incomparable nodes and take
paths through both. These paths are distinct, so at least one differs
from the original path. Thus every neighborhood contains another path.
The path set is closed and nonempty, and hence perfect. The exact
closed-set representation transfers this conclusion back to $F$.

</details>
-/

/-- **Source:** Jech, Chapter 4, splitting in Lemma 4.11 and (4.7), p.43.
**Definition:** A node splits in T when it has two incomparable extending
nodes in T. **Rationale:** This is finite evidence for two distinct possible paths.
**Formalization:** Both extension inclusions and both failures of comparability are explicit. -/
def SplitsIn (T t : V) : Prop :=
  ∃ s₁, s₁ ∈ˢ T ∧ t ⊆ˢ s₁ ∧ ∃ s₂, s₂ ∈ˢ T ∧ t ⊆ˢ s₂ ∧
    ¬ s₁ ⊆ˢ s₂ ∧ ¬ s₂ ⊆ˢ s₁

/-- **Source:** Jech, Chapter 4, perfect trees before Lemma 4.11, p.43.
**Definition:** A perfect tree is a nonempty sequential tree in which
every node splits. **Rationale:** Nonemptiness matches the book's convention for perfect sets.
**Formalization:** The predicate distinguishes the empty fixed point from a perfect tree. -/
def IsPerfectTree (T : V) : Prop :=
  IsSequentialTree T ∧ T ≠ empty ∧ ∀ t, t ∈ˢ T → SplitsIn T t

private theorem finite_subgraph_prefix {s f n : V} (hs : IsFunction s)
    (_hf : f ∈ˢ (baireSpace : V)) (hsf : s ⊆ˢ f) (hd : dom s ⊆ˢ n) :
    s ⊆ˢ bairePrefix f n := by
  intro p hp
  obtain ⟨i, y, rfl⟩ := hs.1 p hp
  exact kpair_mem_restrict.mpr ⟨hsf _ hp, hd i (mem_dom.mpr ⟨y, hp⟩)⟩

private theorem distinct_extensions_incomparable_prefixes {s f g : V}
    (hs : s ∈ˢ finiteSequences (omega : V)) (hf : f ∈ˢ (baireSpace : V))
    (hg : g ∈ˢ (baireSpace : V)) (hsf : s ⊆ˢ f) (hsg : s ⊆ˢ g) (hne : f ≠ g) :
    ∃ n, n ∈ˢ (omega : V) ∧ s ⊆ˢ bairePrefix f n ∧ s ⊆ˢ bairePrefix g n ∧
      ¬ bairePrefix f n ⊆ˢ bairePrefix g n ∧ ¬ bairePrefix g n ⊆ˢ bairePrefix f n := by
  obtain ⟨m, hm, hsm⟩ := mem_finiteSequences.mp hs
  obtain ⟨i, hi, hdiff⟩ := baire_points_differ hf hg hne
  let n := ordinalMax m (vsucc i)
  have hn : n ∈ˢ (omega : V) :=
    (ordinalMax_mem_iff (ordinal_natural hm) (ordinal_natural hi).succ ordinal_omega).mpr
      ⟨hm, vsucc_mem_omega hi⟩
  have hdn : dom s ⊆ˢ n := by
    intro x hx
    exact mem_binUnion.mpr (Or.inl (hsm.2.1 ▸ hx))
  have hin : i ∈ˢ n := mem_binUnion.mpr (Or.inr (self_mem_vsucc i))
  have hp := bairePrefix_function hf hn
  have hq := bairePrefix_function hg hn
  refine ⟨n, hn, finite_subgraph_prefix hsm.1 hf hsf hdn,
    finite_subgraph_prefix hsm.1 hg hsg hdn, ?_, ?_⟩
  · intro hsub
    have he := ((function_subset_iff hp.1 hq.1).mp hsub).2 i (hp.2.1.symm ▸ hin)
    rw [bairePrefix_value hf hn hin, bairePrefix_value hg hn hin] at he
    exact hdiff he
  · intro hsub
    have he := ((function_subset_iff hq.1 hp.1).mp hsub).2 i (hq.2.1.symm ▸ hin)
    rw [bairePrefix_value hg hn hin, bairePrefix_value hf hn hin] at he
    exact hdiff he.symm

/-- **Source:** Jech, Chapter 4, splitting argument in (4.7), p.43.
**Statement:** A finite prefix shared by two distinct paths splits in the tree.
**Proof:** Extend both prefixes past a coordinate where the paths differ.
**Formalization:** The longer natural length is the maximum of two explicit ordinal bounds. -/
theorem distinct_paths_split {T s f g : V}
    (hs : s ∈ˢ finiteSequences (omega : V)) (hf : f ∈ˢ treePaths T)
    (hg : g ∈ˢ treePaths T) (hsf : s ⊆ˢ f) (hsg : s ⊆ˢ g) (hne : f ≠ g) :
    SplitsIn T s := by
  have hfp := mem_treePaths.mp hf
  have hgp := mem_treePaths.mp hg
  obtain ⟨n, hn, hsf', hsg', hinc, hinc'⟩ :=
    distinct_extensions_incomparable_prefixes hs hfp.1 hgp.1 hsf hsg hne
  exact ⟨_, hfp.2 n hn, hsf', _, hgp.2 n hn, hsg', hinc, hinc'⟩

/-- **Source:** Jech, Chapter 4, perfect trees and Exercise 4.18, pp.43,45.
**Statement:** A perfect tree has no maximal node.
**Proof:** Either splitting extension must properly extend the original node;
otherwise its comparability with the other extension contradicts splitting.
**Formalization:** This permits the canonical branch construction at every node. -/
theorem perfectTree_noMaximal {T : V} (hT : IsPerfectTree T) : HasNoMaximalNodes T := by
  intro s hs
  obtain ⟨a, ha, hsa, b, _, hsb, hab, _⟩ := hT.2.2 s hs
  exact ⟨a, ha, hsa, fun he => hab (he ▸ hsb)⟩

/-- **Source:** Jech, Chapter 4, forward direction of Lemma 4.11, p.43.
**Statement:** The associated tree of a perfect Baire set is perfect.
**Proof:** A second point in a prefix neighborhood gives two distinct
extensions; sufficiently long prefixes are incomparable.
**Formalization:** Uses the generic neighborhood definition of a perfect set. -/
theorem perfectSet_closedTree {F : V} (hF : IsPerfectSet baireTopology baireSpace F) :
    IsPerfectTree (closedTree F) := by
  refine ⟨closedTree_isTree F, ?_, ?_⟩
  · intro he
    obtain ⟨f, hf⟩ := nonempty_iff_ne_empty.mpr hF.1
    have hnode := mem_closedTree.mpr ⟨empty_mem_finiteSequences_omega, f, hf, empty_subset f⟩
    rw [he] at hnode
    exact not_mem_empty _ hnode
  · intro s hs
    obtain ⟨hsseq, f, hf, hsf⟩ := mem_closedTree.mp hs
    obtain ⟨g, hgO, hgF, hgf⟩ := (hF.2.2 f hf).2 _ (baireCylinder_open hsseq)
      (mem_baireCylinder.mpr ⟨hF.2.1.1 f hf, hsf⟩)
    obtain ⟨n, hn, hsp, hsq, hpq, hqp⟩ := distinct_extensions_incomparable_prefixes
      hsseq (hF.2.1.1 f hf) (hF.2.1.1 g hgF) hsf (mem_baireCylinder.mp hgO).2 (Ne.symm hgf)
    exact ⟨_, mem_closedTree.mpr ⟨bairePrefix_mem (hF.2.1.1 f hf) hn, f, hf, restrict_subset f n⟩,
      hsp, _, mem_closedTree.mpr ⟨bairePrefix_mem (hF.2.1.1 g hgF) hn, g, hgF, restrict_subset g n⟩,
      hsq, hpq, hqp⟩

/-- **Source:** Jech, Chapter 4, reverse direction of Lemma 4.11, p.43.
**Statement:** The path set of a perfect sequential tree is a perfect Baire set.
**Proof:** Split any prescribed prefix, take canonical branches through
both incompatible extensions, and use one different from the given path.
**Formalization:** All new points are explicitly constructed least-successor branches. -/
theorem perfectTree_paths {T : V} (hT : IsPerfectTree T) :
    IsPerfectSet baireTopology baireSpace (treePaths T) := by
  classical
  have hno := perfectTree_noMaximal hT
  refine ⟨?_, treePaths_closed T, ?_⟩
  · obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.mpr hT.2.1
    exact nonempty_iff_ne_empty.mp ⟨_, (treeBranch_spec hT.1 hno hs).1⟩
  · intro f hf
    have hfp := mem_treePaths.mp hf
    refine ⟨hfp.1, ?_⟩
    intro U hU hfU
    obtain ⟨n, hn, hOU⟩ := baire_open_prefix hU hfU
    obtain ⟨a, ha, hpa, b, hb, hpb, hab, hba⟩ := hT.2.2 _ (hfp.2 n hn)
    have hfa := treeBranch_spec hT.1 hno ha
    have hfb := treeBranch_spec hT.1 hno hb
    have hOa : treeBranch T a ∈ˢ baireCylinder (bairePrefix f n) :=
      mem_baireCylinder.mpr ⟨(mem_treePaths.mp hfa.1).1, Subset.trans hpa hfa.2⟩
    have hOb : treeBranch T b ∈ˢ baireCylinder (bairePrefix f n) :=
      mem_baireCylinder.mpr ⟨(mem_treePaths.mp hfb.1).1, Subset.trans hpb hfb.2⟩
    by_cases he : treeBranch T a = f
    · refine ⟨treeBranch T b, hOU _ hOb, hfb.1, ?_⟩
      intro he'
      have hc := finiteSequences_comparable_in_extension (hT.1.subsets a ha) (hT.1.subsets b hb)
        (mem_baireSpace.mp hfp.1).1 (he ▸ hfa.2) (he' ▸ hfb.2)
      rcases hc with hc | hc
      · exact hab hc
      · exact hba hc
    · exact ⟨treeBranch T a, hOU _ hOa, hfa.1, he⟩

/-- **Source:** Jech, Chapter 4, Lemma 4.11, p.43.
**Statement:** A closed Baire set is perfect exactly when its associated
tree is perfect. **Proof:** Use the two perfectness implications and the
exact identity between a closed set and its associated path set.
**Formalization:** Both perfectness predicates include nonemptiness. -/
theorem perfect_closedTree_iff {F : V} (hF : IsClosed baireTopology baireSpace F) :
    IsPerfectSet baireTopology baireSpace F ↔ IsPerfectTree (closedTree F) := by
  constructor
  · exact perfectSet_closedTree
  · intro hT
    have h := perfectTree_paths hT
    rwa [treePaths_closedTree hF] at h

/-- **Source:** Jech, Chapter 4, equation (4.7), p.43.
**Definition:** The splitting derivative retains those nodes with two
incomparable extensions. **Rationale:** Removing nonsplitting nodes removes
only paths that are uniquely determined by some finite prefix.
**Formalization:** Separation makes the derivative an actual subset of the tree. -/
noncomputable def treeDerivative (T : V) : V := sep T (SplitsIn T)

/-- **Source:** Jech, Chapter 4, equation (4.7), p.43.
**Statement:** A node belongs to the derivative exactly when it belongs
to the tree and splits there. **Proof:** Expand Separation.
**Formalization:** Retains the node-membership premise independently of splitting. -/
theorem mem_treeDerivative {T s : V} :
    s ∈ˢ treeDerivative T ↔ s ∈ˢ T ∧ SplitsIn T s := mem_sep

/-- **Source:** Jech, Chapter 4, derivative contraction in (4.7), p.43.
**Statement:** The splitting derivative is contained in its original tree.
**Proof:** Apply the Separation bound.
**Formalization:** This holds even outside the sequential-tree predicate. -/
theorem treeDerivative_subset (T : V) : treeDerivative T ⊆ˢ T := sep_subset

/-- **Source:** Jech, Chapter 4, derivative subtree in (4.7), p.43.
**Statement:** The derivative of a sequential tree is a sequential tree.
**Proof:** A prefix of a splitting node has the same two incomparable
extensions, and belongs to the original tree by downward closure.
**Formalization:** The split witnesses are reused without choosing replacements. -/
theorem treeDerivative_isTree {T : V} (hT : IsSequentialTree T) :
    IsSequentialTree (treeDerivative T) := by
  refine ⟨Subset.trans (treeDerivative_subset T) hT.subsets, ?_⟩
  intro s t hs ht hst
  obtain ⟨ht, a, ha, hta, b, hb, htb, hab, hba⟩ := mem_treeDerivative.mp ht
  exact mem_treeDerivative.mpr ⟨hT.downward hs ht hst,
    a, ha, Subset.trans hst hta, b, hb, Subset.trans hst htb, hab, hba⟩

/-- **Source:** Jech, Chapter 4, splitting monotonicity, p.43.
**Statement:** Enlarging a tree enlarges its splitting derivative.
**Proof:** Keep both split witnesses in the larger tree.
**Formalization:** No additional closure hypothesis is needed. -/
theorem treeDerivative_mono {S T : V} (hST : S ⊆ˢ T) :
    treeDerivative S ⊆ˢ treeDerivative T := by
  intro s hs
  obtain ⟨hs, a, ha, hsa, b, hb, hsb, hab, hba⟩ := mem_treeDerivative.mp hs
  exact mem_treeDerivative.mpr ⟨hST s hs, a, hST a ha, hsa, b, hST b hb, hsb, hab, hba⟩

/-- **Source:** Jech, Chapter 4, fixed trees following (4.7), p.43.
**Statement:** A sequential tree is perfect exactly when it is nonempty
and equal to its splitting derivative.
**Proof:** Equality means that every original node splits.
**Formalization:** The empty fixed tree is expressly excluded from perfectness. -/
theorem perfectTree_iff_fixed {T : V} (hT : IsSequentialTree T) :
    IsPerfectTree T ↔ T ≠ empty ∧ treeDerivative T = T := by
  constructor
  · intro h
    exact ⟨h.2.1, Subset.antisymm (treeDerivative_subset T)
      (fun s hs => mem_treeDerivative.mpr ⟨hs, h.2.2 s hs⟩)⟩
  · rintro ⟨hne, he⟩
    exact ⟨hT, hne, fun s hs => (mem_treeDerivative.mp (he.symm ▸ hs)).2⟩

/-!
## Only countably many paths disappear at one step

The set $[T]\setminus[T']$ is at most countable. For a removed path
$f$, take the least natural length at which its prefix is absent from
$T'$, and label $f$ by that finite prefix. Two different removed paths
cannot receive the same label: their differing later values would give
two incomparable extensions of that label inside $T$, so the label
would have survived in $T'$ after all.

<details class="proof" markdown="1">
<summary>Proof</summary>

Failure to be a path through $T'$ supplies a missing natural prefix.
The least such length exists because omega is well ordered. The prefix
still belongs to $T$, since the point is a path through $T$. Equality
of the labels of two points gives a common prefix; if the points are
different, the preceding splitting lemma puts that prefix in $T'$,
a contradiction. The label map is therefore an internal injection
into the countable finite-sequence carrier. This proof produces a
specified injection and can be used uniformly at later derivative stages.

</details>
-/

/-- **Source:** Jech, Chapter 4, counting removed paths after (4.7), p.43.
**Definition:** The exit node of a path is its prefix at the least length
missing from the splitting derivative.
**Rationale:** This finite label uniquely identifies each removed path.
**Formalization:** Natural least selection gives a uniform assignment in the tree parameter. -/
noncomputable def treeExitNode (T f : V) : V :=
  bairePrefix f (ordinalLeast omega (fun n => ¬ bairePrefix f n ∈ˢ treeDerivative T))

/-- **Source:** Jech, Chapter 4, removed-path labels after (4.7), p.43.
**Statement:** The exit node of a removed path is a finite natural prefix
in the tree and outside its derivative.
**Proof:** Apply least-natural selection to failure of the path condition.
**Formalization:** The label remains an actual subgraph of the path. -/
theorem treeExitNode_spec {T f : V} (hf : f ∈ˢ diff (treePaths T) (treePaths (treeDerivative T))) :
    treeExitNode T f ∈ˢ finiteSequences (omega : V) ∧ treeExitNode T f ⊆ˢ f ∧
      treeExitNode T f ∈ˢ T ∧ ¬ treeExitNode T f ∈ˢ treeDerivative T := by
  classical
  have hp := mem_treePaths.mp (mem_diff.mp hf).1
  have hmissing : ∃ n, n ∈ˢ (omega : V) ∧ ¬ bairePrefix f n ∈ˢ treeDerivative T := by
    apply Classical.byContradiction
    intro hnone
    apply (mem_diff.mp hf).2
    refine mem_treePaths.mpr ⟨hp.1, ?_⟩
    intro n hn
    apply Classical.byContradiction
    exact fun h => hnone ⟨n, hn, h⟩
  have hl := ordinalLeast_spec ordinal_omega
    (fun n => ¬ bairePrefix f n ∈ˢ treeDerivative T) hmissing
  exact ⟨bairePrefix_mem hp.1 hl.1, restrict_subset f _, hp.2 _ hl.1, hl.2.1⟩

/-- **Source:** Jech, Chapter 4, injectivity of the labels after (4.7), p.43.
**Statement:** Equal exit nodes imply equal removed paths.
**Proof:** Distinct paths sharing that finite prefix would make it split,
contradicting its absence from the derivative.
**Formalization:** This is the injectivity proof for the actual graph of the label assignment. -/
theorem treeExitNode_injective {T f g : V}
    (hf : f ∈ˢ diff (treePaths T) (treePaths (treeDerivative T)))
    (hg : g ∈ˢ diff (treePaths T) (treePaths (treeDerivative T)))
    (he : treeExitNode T f = treeExitNode T g) : f = g := by
  classical
  apply Classical.byContradiction
  intro hne
  have hs := treeExitNode_spec hf
  have ht := treeExitNode_spec hg
  apply hs.2.2.2
  exact mem_treeDerivative.mpr ⟨hs.2.2.1,
    distinct_paths_split hs.1 (mem_diff.mp hf).1 (mem_diff.mp hg).1
      hs.2.1 (he.symm ▸ ht.2.1) hne⟩

/-- **Source:** Jech, Chapter 4, countability following (4.7), p.43.
**Statement:** Only at most countably many paths disappear at a splitting
derivative step. **Proof:** The exit-node graph injects the removed paths
into the countable carrier of finite natural sequences.
**Formalization:** The explicit uniform injection avoids any choice of separate counting maps. -/
theorem treeDerivative_removed_atMostCountable (T : V) :
    AtMostCountable (diff (treePaths T) (treePaths (treeDerivative T))) := by
  apply atMostCountable_iff_cardinalLE_omega.mpr
  have h : CardinalLE (diff (treePaths T) (treePaths (treeDerivative T))) (finiteSequences (omega : V)) :=
    ⟨graph _ (treeExitNode T), graph_isInjectionFrom
      (fun _ hf => (treeExitNode_spec hf).1)
      (fun _ _ hf hg he => treeExitNode_injective hf hg he)⟩
  exact h.trans finiteSequences_omega_countable.cardinalLE

/-!
## The correspondence is an internal bijection

The collections on both sides of Exercise 4.18 are sets: closed Baire
subsets lie in $\mathcal P(\mathcal N)$, and trees without maximal nodes
lie in $\mathcal P(\mathrm{Seq})$. Separating the required objects in
these bounds and taking the graph of $F\mapsto T_F$ therefore produces
an actual internal bijection. Its inverse is the path-set construction
already verified above.
-/

/-- **Source:** Jech, Chapter 4, closed-set side of Exercise 4.18, p.45.
**Definition:** The carrier of all closed Baire subsets.
**Rationale:** A one-to-one correspondence needs actual source and target sets.
**Formalization:** Separation bounds the family by the power set of Baire space. -/
noncomputable def closedBaireSets : V :=
  sep (power baireSpace) (IsClosed baireTopology baireSpace)

/-- **Source:** Jech, Chapter 4, closed-set side of Exercise 4.18, p.45.
**Statement:** Membership in the closed-set carrier is exactly closedness
in Baire space. **Proof:** Closedness already includes the carrier bound.
**Formalization:** The power-set condition is proved redundant rather than omitted. -/
theorem mem_closedBaireSets {F : V} : F ∈ˢ (closedBaireSets : V) ↔
    IsClosed baireTopology baireSpace F :=
  ⟨fun h => (mem_sep.mp h).2, fun h => mem_sep.mpr ⟨mem_power.mpr h.1, h⟩⟩

/-- **Source:** Jech, Chapter 4, tree side of Exercise 4.18, p.45.
**Definition:** The carrier of sequential trees with no maximal node.
**Rationale:** These and only these trees retain every node when reconstructed from paths.
**Formalization:** Separation bounds the carrier by the power set of finite natural sequences. -/
noncomputable def prunedSequentialTrees : V :=
  sep (power (finiteSequences omega)) (fun T => IsSequentialTree T ∧ HasNoMaximalNodes T)

/-- **Source:** Jech, Chapter 4, tree side of Exercise 4.18, p.45.
**Statement:** Membership in the pruned-tree carrier is exactly the
sequential-tree and no-maximal-node conditions.
**Proof:** The tree predicate already supplies the power-set bound.
**Formalization:** Includes the empty tree and its vacuous pruning condition. -/
theorem mem_prunedSequentialTrees {T : V} : T ∈ˢ (prunedSequentialTrees : V) ↔
    IsSequentialTree T ∧ HasNoMaximalNodes T :=
  ⟨fun h => (mem_sep.mp h).2, fun h => mem_sep.mpr ⟨mem_power.mpr h.1.subsets, h⟩⟩

/-- **Source:** Jech, Chapter 4, one-to-one correspondence in Exercise 4.18, p.45.
**Statement:** The actual graph of the associated-tree assignment is a
bijection from closed Baire subsets to sequential trees without maximal nodes.
**Proof:** The two proved inverse identities give injectivity and surjectivity.
**Formalization:** This supplies the complete internal function-graph witness to the correspondence. -/
theorem closedTree_bijection :
    IsBijectionFrom (graph (closedBaireSets : V) closedTree) closedBaireSets prunedSequentialTrees := by
  apply graph_isBijectionFrom
  · intro F hF
    have h := mem_closedBaireSets.mp hF
    exact mem_prunedSequentialTrees.mpr ⟨closedTree_isTree F, closedTree_noMaximal h.1⟩
  · intro F G hF hG he
    have h := congrArg treePaths he
    rwa [treePaths_closedTree (mem_closedBaireSets.mp hF),
      treePaths_closedTree (mem_closedBaireSets.mp hG)] at h
  · intro T hT
    have h := mem_prunedSequentialTrees.mp hT
    exact ⟨treePaths T, mem_closedBaireSets.mpr (treePaths_closed T), closedTree_treePaths h.1 h.2⟩

end Jech.Chapter04
