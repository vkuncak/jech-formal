import Jech.Chapter07.FirstOrderSyntax
import Jech.Chapter04.Integers

/-!
# The internal set of sentences

## A bound for every finite expression

Although a language may have arbitrarily many symbols, all its finite
expressions form a set. Begin with the symbols and the natural numbers.
At each finite stage retain the previous stage and add all ordered pairs
of its members. The union of these stages is closed under ordered pairs:
two given inputs occur together at some finite stage, and their pair
occurs at the next stage.

Each syntax constructor receives a different natural-number tag.
Its other coordinates contain the symbol, variable name, or recursively
coded constituent expressions. Consequently every well-formed expression
has a code in this pair-closed set. Separation now gives the actual set
of sentence codes. This argument uses no universe-sized collection of
syntax and no assumption that the language is countable.

Coding must preserve distinctions. Equal tagged codes have equal tags;
the tags identify the same constructor, ordered-pair injectivity recovers
its inputs, and induction recovers the constituent expressions. Thus
the coding is injective. Decoding a code consequently recovers a unique
expression. This unique decoding is not a selection of representatives
of the later provable-equivalence classes.

<details class="proof" markdown="1">
<summary>Finite-stage closure and faithful coding</summary>

The stages increase by construction. If two members occur at stages
$m$ and $n$, both occur at stage $\max(m,n)$, so their ordered pair is
added at its successor. Natural tags and all symbols already occur at
stage zero. Structural induction therefore places every syntax code
in the union. The same closure will bound finite proof trees.

For injectivity, compare the outer constructor tags before considering
any payload. Different tags cannot agree, because internal finite ordinal
names are injective. For equal tags, ordered-pair injectivity and the
induction hypotheses recover each recursive argument. This includes
the empty argument list and zero-arity symbol applications separately.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, set-sized syntax for the Lindenbaum
example, p.79. **Definition:** Stage zero contains the supplied alphabet
and omega; each successor adds all pairs of previous members.
**Rationale:** Every finite syntax tree needs finitely many pair operations.
**Formalization:** Natural-number recursion is bounded internally below. -/
noncomputable def syntaxPairStage (A : V) : Nat → V
  | 0 => binUnion A omega
  | n + 1 => binUnion (syntaxPairStage A n) (prod (syntaxPairStage A n) (syntaxPairStage A n))

/-- **Source:** Jech, Chapter 7, finite-syntax carrier for p.79.
**Definition:** The internal omega-indexed graph of the pair stages.
**Rationale:** The union is taken over an actual set-sized family.
**Formalization:** Internal natural ordinals have their proved unique indices. -/
noncomputable def syntaxPairStages (A : V) : V :=
  graph omega (fun n => syntaxPairStage A (naturalValue n))

/-- **Source:** Jech, Chapter 7, finite-syntax carrier for p.79.
**Definition:** The union of the range of the actual stage graph.
**Rationale:** This one internal set bounds syntax and proof trees.
**Formalization:** Only Replacement, omega and ordinary union are used. -/
noncomputable def syntaxPairClosure (A : V) : V := sUnion (ran (syntaxPairStages A))

private theorem syntaxPairStage_step (A : V) (n : Nat) :
    syntaxPairStage A n ⊆ˢ syntaxPairStage A (n + 1) := by
  intro x hx
  exact mem_binUnion.mpr (Or.inl hx)

private theorem syntaxPairStage_mono (A : V) {n m : Nat} (h : n ≤ m) :
    syntaxPairStage A n ⊆ˢ syntaxPairStage A m := by
  induction m with
  | zero =>
      have hn : n = 0 := by omega
      subst n
      exact Subset.refl _
  | succ m ih =>
      by_cases hnm : n ≤ m
      · exact Subset.trans (ih hnm) (syntaxPairStage_step A m)
      · have hn : n = m + 1 := by omega
        subst n
        exact Subset.refl _

/-- **Source:** Jech, Chapter 7, finite-stage meaning of the syntax
bound, p.79. **Statement:** A code belongs to the closure exactly when
it belongs to some finite pair stage.
**Proof:** Decode the natural domain point of the stage graph.
**Formalization:** Establishes both directions of the internal/external index bridge. -/
theorem mem_syntaxPairClosure {A x : V} :
    x ∈ˢ syntaxPairClosure A ↔ ∃ n : Nat, x ∈ˢ syntaxPairStage A n := by
  constructor
  · intro hx
    obtain ⟨S, hS, hxS⟩ := mem_sUnion.mp hx
    obtain ⟨n, hn⟩ := mem_ran.mp hS
    obtain ⟨hnω, he⟩ := kpair_mem_graph.mp hn
    obtain ⟨k, rfl⟩ := mem_omega_iff.mp hnω
    rw [naturalValue_vnat] at he
    exact ⟨k, he ▸ hxS⟩
  · rintro ⟨n, hn⟩
    refine mem_sUnion.mpr ⟨syntaxPairStage A n, mem_ran.mpr ⟨vnat n, ?_⟩, hn⟩
    exact kpair_mem_graph.mpr ⟨vnat_mem_omega n, by rw [naturalValue_vnat]⟩

/-- **Source:** Jech, Chapter 7, alphabet inclusion in the syntax
bound, p.79. **Statement:** Every alphabet symbol and every natural
number belongs to the pair closure.
**Proof:** They belong to stage zero.
**Formalization:** The two inclusions concern the actual internal sets. -/
theorem syntaxPairClosure_base (A : V) : A ⊆ˢ syntaxPairClosure A ∧
    (omega : V) ⊆ˢ syntaxPairClosure A := by
  constructor
  · intro x hx
    exact mem_syntaxPairClosure.mpr ⟨0, mem_binUnion.mpr (Or.inl hx)⟩
  · intro x hx
    exact mem_syntaxPairClosure.mpr ⟨0, mem_binUnion.mpr (Or.inr hx)⟩

/-- **Source:** Jech, Chapter 7, finite tree coding for p.79.
**Statement:** The constructed closure contains the ordered pair of
any two of its members. **Proof:** Put both inputs in their larger
finite stage and move to its successor.
**Formalization:** No Regularity or Choice assumption is used. -/
theorem syntaxPairClosure_pair {A x y : V} (hx : x ∈ˢ syntaxPairClosure A)
    (hy : y ∈ˢ syntaxPairClosure A) : kpair x y ∈ˢ syntaxPairClosure A := by
  obtain ⟨n, hn⟩ := mem_syntaxPairClosure.mp hx
  obtain ⟨m, hm⟩ := mem_syntaxPairClosure.mp hy
  exact mem_syntaxPairClosure.mpr ⟨max n m + 1, mem_binUnion.mpr (Or.inr
    (kpair_mem_prod.mpr ⟨syntaxPairStage_mono A (Nat.le_max_left n m) x hn,
      syntaxPairStage_mono A (Nat.le_max_right n m) y hm⟩))⟩

namespace FirstOrderSyntax

/-- **Source:** Jech, Chapter 7, actual sentence codes for the
Lindenbaum example, p.79. **Definition:** Encode finite syntax by
distinct natural tags and ordered-pair payloads.
**Rationale:** Every constructor and every constituent can be recovered.
**Formalization:** All codes are objects of the same internal set universe. -/
noncomputable def code : FirstOrderSyntax V → V
  | .var n => kpair (vnat 0) (vnat n)
  | .func f args => kpair (vnat 1) (kpair f args.code)
  | .nil => kpair (vnat 2) empty
  | .cons t args => kpair (vnat 3) (kpair t.code args.code)
  | .equal s t => kpair (vnat 4) (kpair s.code t.code)
  | .rel r args => kpair (vnat 5) (kpair r args.code)
  | .neg φ => kpair (vnat 6) φ.code
  | .conj φ ψ => kpair (vnat 7) (kpair φ.code ψ.code)
  | .disj φ ψ => kpair (vnat 8) (kpair φ.code ψ.code)
  | .imp φ ψ => kpair (vnat 9) (kpair φ.code ψ.code)
  | .iff φ ψ => kpair (vnat 10) (kpair φ.code ψ.code)
  | .all n φ => kpair (vnat 11) (kpair (vnat n) φ.code)
  | .ex n φ => kpair (vnat 12) (kpair (vnat n) φ.code)

private theorem syntaxPair_eq {a b c d : V} :
    kpair a b = kpair c d ↔ a = c ∧ b = d := by
  constructor
  · exact kpair_inj
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem syntaxCode_eq_iff (φ ψ : FirstOrderSyntax V) : φ.code = ψ.code ↔ φ = ψ := by
  induction φ generalizing ψ <;> cases ψ <;>
    simp_all [code, syntaxPair_eq, finiteOrdinal_eq_iff]

/-- **Source:** Jech, Chapter 7, faithful internal syntax for p.79.
**Statement:** Equal syntax codes encode the same finite expression.
**Proof:** Compare tags, recover ordered-pair coordinates and use
structural induction. **Formalization:** This gives genuine injectivity,
including different constructors and all zero-arity cases. -/
theorem code_injective {φ ψ : FirstOrderSyntax V} (h : φ.code = ψ.code) : φ = ψ := by
  exact (syntaxCode_eq_iff φ ψ).mp h

/-- **Source:** Jech, Chapter 7, boundedness of first-order syntax,
p.79. **Statement:** Every well-formed code belongs to the pair closure
of the language's two symbol sets.
**Proof:** Induct on syntax and repeatedly use pair closure.
**Formalization:** No external syntax collection is used as an internal carrier. -/
theorem code_mem {L : FirstOrderLanguage V} {φ : FirstOrderSyntax V}
    (hφ : φ.WellFormed L) :
    φ.code ∈ˢ syntaxPairClosure (binUnion L.functions L.relations) := by
  have hn : ∀ n : Nat, (vnat n : V) ∈ˢ syntaxPairClosure (binUnion L.functions L.relations) :=
    fun n => (syntaxPairClosure_base _).2 _ (vnat_mem_omega n)
  induction φ with
  | var n => exact syntaxPairClosure_pair (hn 0) (hn n)
  | nil => exact syntaxPairClosure_pair (hn 2) (hn 0)
  | func f args ih =>
      exact syntaxPairClosure_pair (hn 1) (syntaxPairClosure_pair
        ((syntaxPairClosure_base _).1 _ (mem_binUnion.mpr (Or.inl hφ.1))) (ih hφ.2.1))
  | rel r args ih =>
      exact syntaxPairClosure_pair (hn 5) (syntaxPairClosure_pair
        ((syntaxPairClosure_base _).1 _ (mem_binUnion.mpr (Or.inr hφ.1))) (ih hφ.2.1))
  | cons s r ihs ihr | equal s r ihs ihr | conj s r ihs ihr | disj s r ihs ihr | imp s r ihs ihr | iff s r ihs ihr =>
      exact syntaxPairClosure_pair (hn _) (syntaxPairClosure_pair (ihs hφ.1) (ihr hφ.2.2.1))
  | neg φ ih => exact syntaxPairClosure_pair (hn 6) (ih hφ.1)
  | all n φ ih | ex n φ ih =>
      exact syntaxPairClosure_pair (hn _) (syntaxPairClosure_pair (hn n) (ih hφ.1))

end FirstOrderSyntax

/-- **Source:** Jech, Chapter 7, decoding of actual first-order
sentence codes, p.79. **Definition:** Recover the uniquely encoded finite
expression; use the fixed tautology for a noncode.
**Rationale:** Internal operations may be totalized outside their carriers.
**Formalization:** Injectivity proves unique decoding; this is not a choice
of representatives of provable-equivalence classes. -/
noncomputable def firstOrderDecode (x : V) : FirstOrderSyntax V := by
  classical
  exact if h : ∃ φ : FirstOrderSyntax V, x = φ.code then Classical.choose h
    else FirstOrderSyntax.truth

/-- **Source:** Jech, Chapter 7, exact syntax representation, p.79.
**Statement:** Decoding a code returns its original expression.
**Proof:** Injectivity identifies the unique candidate.
**Formalization:** The irrelevant default cannot affect a genuine code. -/
theorem firstOrderDecode_code (φ : FirstOrderSyntax V) : firstOrderDecode φ.code = φ := by
  classical
  have h : ∃ ψ : FirstOrderSyntax V, φ.code = ψ.code := ⟨φ, rfl⟩
  rw [firstOrderDecode, dite_eq_left h]
  exact FirstOrderSyntax.code_injective (Classical.choose_spec h).symm

/-- **Source:** Jech, Chapter 7, the actual set S of all sentences,
p.79. **Definition:** Separate exactly the well-formed closed formula
codes from the pair-closure bound.
**Rationale:** This is the source's set of syntax, before quotienting.
**Formalization:** The carrier is an actual V-object, with a proved exact bridge. -/
noncomputable def firstOrderSentences (L : FirstOrderLanguage V) : V :=
  sep (syntaxPairClosure (binUnion L.functions L.relations))
    (fun x => ∃ φ : FirstOrderSyntax V, φ.IsSentence L ∧ x = φ.code)

/-- **Source:** Jech, Chapter 7, exact description of S, p.79.
**Statement:** Its members are precisely the codes of sentences in
the stipulated language. **Proof:** Separation gives one direction;
the syntax bound gives the other.
**Formalization:** Both coverage and the internal carrier bound are checked. -/
theorem mem_firstOrderSentences {L : FirstOrderLanguage V} {x : V} :
    x ∈ˢ firstOrderSentences L ↔
      ∃ φ : FirstOrderSyntax V, φ.IsSentence L ∧ x = φ.code := by
  constructor
  · exact fun hx => (mem_sep.mp hx).2
  · rintro ⟨φ, hφ, rfl⟩
    exact mem_sep.mpr ⟨φ.code_mem hφ.1.1, φ, hφ, rfl⟩

end Jech.Chapter07
