import Jech.Chapter10.ScaleMeasures
import Jech.Chapter04.ContinuumHypothesis
import Jech.Chapter05.ContinuumFunction
import Jech.Chapter07.CompleteFilterExamples

/-!
# The continuum hypothesis and an omega-one scale

## Corollary 10.17

**Statement.** If there is a nontrivial countably additive measure on
$2^{\aleph_0}$, then $2^{\aleph_0}>\aleph_1$.

Under the continuum hypothesis, the space of natural sequences can be
listed by $\omega_1$. At each stage of the scale, require the next
function to dominate the entire earlier history and the sequence with
that stage's index in the listing. Every such family is at most countable.

<details class="proof" markdown="1">
<summary>Proof by diagonalization and transfinite recursion</summary>

Inject an at most countable family of sequences into $\omega$. At
coordinate $n$, the new sequence takes one more than the maximum of
all $n$-th values whose assigned indices are at most $n$. Use zero for
unassigned indices. Once $n$ reaches a sequence's assigned index, the
new value strictly exceeds that sequence's value at coordinate $n$.
This gives a common strict eventual upper bound for the whole family.

Given an $\omega_1$ listing of all sequences, choose the least index of
an upper bound for each stage's requirements. The rule acts on the
actual earlier graph, so ordinal recursion supplies a scale graph of
length $\omega_1$. It increases strictly in the eventual order and
is cofinal because each listed sequence is covered at its own stage.

Cantor's theorem and cardinal successor minimality make the continuum
at least $\aleph_1$. If equality held, the preceding construction would
supply an $\omega_1$ scale. A nontrivial countably additive measure on
$\omega_1$ has an $\omega_1$-complete null ideal, since its small families
are precisely the at most countable ones. Lemma 10.6 makes the measure
$\omega_1$-additive, giving the obstruction of Lemma 10.16.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private theorem naturalPrefixSup_mem {g n : V} (hg : IsFunctionFrom g omega omega)
    (hn : n ∈ˢ (omega : V)) : setPrefixUnion g n ∈ˢ (omega : V) := by
  refine natural_induction (fun n => setPrefixUnion g n ∈ˢ (omega : V)) ?_ ?_ hn
  · rw [setPrefixUnion_zero]
    exact empty_mem_omega
  · intro m hm ih
    have hv := function_value_mem hg hm
    rw [setPrefixUnion_succ]
    rcases (ordinal_natural ih).subset_total (ordinal_natural hv) with h | h
    · have he : binUnion (setPrefixUnion g m) (value g m) = value g m :=
        Subset.antisymm (fun x hx => (mem_binUnion.mp hx).elim (h x) id) (subset_binUnion_right _ _)
      exact he.symm ▸ hv
    · have he : binUnion (setPrefixUnion g m) (value g m) = setPrefixUnion g m :=
        Subset.antisymm (fun x hx => (mem_binUnion.mp hx).elim id (h x)) (subset_binUnion_left _ _)
      exact he.symm ▸ ih

/-- **Source:** Jech, Chapter 10, diagonalization in Corollary 10.17, p. 134.
**Statement:** An at most countable family of natural sequences has a single strict eventual upper bound.
**Proof:** Inject the family into omega, and at coordinate n take the successor of the maximum among the first n plus one indexed values.
**Formalization:** An internal graph supplies the indexed coordinate values, defaulting to zero at unused indices. The upper bound is also an internal graph. -/
theorem countable_sequences_have_eventual_upper {H : V} (hH : AtMostCountable H)
    (hsub : H ⊆ˢ functionSet (omega : V) omega) :
    ∃ g, IsFunctionFrom g omega omega ∧ ∀ f, f ∈ˢ H → StrictEventuallyBelow f g := by
  classical
  obtain ⟨e, he⟩ := atMostCountable_iff_cardinalLE_omega.mp hH
  let coord := fun n => graph omega (fun i =>
    if i ∈ˢ ran e then value (value (Jech.Chapter01.inverse e) i) n else empty)
  have hc (n : V) (hn : n ∈ˢ (omega : V)) : IsFunctionFrom (coord n) omega omega := by
    apply graph_isFunctionFrom
    intro i _
    split
    · rename_i hi
      have hh := function_value_mem (inverse_isBijectionFrom he.toRange).1 hi
      exact function_value_mem (mem_functionSet.mp (hsub _ hh)) hn
    · exact empty_mem_omega
  let b := fun n => setPrefixUnion (coord n) (vsucc n)
  let g := graph omega (fun n => vsucc (b n))
  have hb (n : V) (hn : n ∈ˢ (omega : V)) : b n ∈ˢ (omega : V) :=
    naturalPrefixSup_mem (hc n hn) (vsucc_mem_omega hn)
  refine ⟨g, graph_isFunctionFrom (fun n hn => vsucc_mem_omega (hb n hn)), ?_⟩
  intro f hf
  let i := value e f
  have hi : i ∈ˢ (omega : V) := function_value_mem he.1 hf
  have hir : i ∈ˢ ran e := value_mem_ran he.1.1 (he.1.2.1.symm ▸ hf)
  refine ⟨i, hi, ?_⟩
  intro n hn hin
  have hin' : i ∈ˢ vsucc n := by
    rcases ((ordinal_natural hi).subset_iff (ordinal_natural hn)).mp hin with h | h
    · exact mem_vsucc.mpr (Or.inr h)
    · exact mem_vsucc.mpr (Or.inl h)
  have hv : value (coord n) i = value f n := by
    unfold coord
    rw [value_graph_on _ _ hi, ite_eq_left hir, bijection_inverse_value he.toRange hf]
  have hle : value f n ⊆ˢ b n := by
    intro z hz
    exact mem_setPrefixUnion.mpr ⟨i, hin', hv.symm ▸ hz⟩
  have hval := function_value_mem (mem_functionSet.mp (hsub f hf)) hn
  rw [show value g n = vsucc (b n) from value_graph_on _ _ hn]
  rcases ((ordinal_natural hval).subset_iff (ordinal_natural (hb n hn))).mp hle with h | h
  · exact mem_vsucc.mpr (Or.inr h)
  · exact mem_vsucc.mpr (Or.inl h)

/-- **Source:** Jech, Chapter 10, transfinite recursion in Corollary 10.17, p. 134.
**Statement:** A listing of all natural sequences by omega one gives an actual strict eventual-domination scale of that length.
**Proof:** At each stage take the first listed common bound of the earlier graph values and the sequence listed at the stage.
**Formalization:** The stage rule acts on the actual earlier graph, whose domain determines the stage. Ordinal recursion builds the entire scale. -/
theorem continuumScale_of_listing {E : V}
    (hE : IsFunctionOnto E (hartogs (omega : V)) (functionSet omega omega)) :
    ∃ F, IsDominatingScale F (hartogs (omega : V)) := by
  let w := hartogs (omega : V)
  let req := fun a p => binUnion (ran p) (sing (value E a))
  let next := fun p => value E (ordinalLeast w
    (fun i => ∀ f, f ∈ˢ req (dom p) p → StrictEventuallyBelow f (value E i)))
  let X := ordinalRecursion next
  let F := graph w X
  have hw : IsOrdinal w := hartogs_ordinal omega
  have hs : ∀ a, a ∈ˢ w → X a ∈ˢ functionSet omega omega ∧
      (∀ b, b ∈ˢ a → StrictEventuallyBelow (X b) (X a)) ∧ StrictEventuallyBelow (value E a) (X a) := by
    intro a ha
    refine ordinal_induction (fun a => a ∈ˢ w → X a ∈ˢ functionSet omega omega ∧
      (∀ b, b ∈ˢ a → StrictEventuallyBelow (X b) (X a)) ∧ StrictEventuallyBelow (value E a) (X a))
      ?_ a (hw.mem ha) ha
    intro a ha ih haw
    let p := graph a X
    let H := req a p
    have hp : IsFunctionFrom p a (functionSet omega omega) := graph_isFunctionFrom
      (fun b hb => (ih b hb (hw.transitive _ _ haw hb)).1)
    have hac : AtMostCountable a := atMostCountable_iff_cardinalLE_omega.mpr (mem_hartogs_iff.mp haw).2
    have hpr : AtMostCountable (ran p) := by
      rw [show p = graph a X from rfl, ran_graph_eq_image]
      exact atMostCountable_image hac X
    have hc : AtMostCountable H := atMostCountable_binUnion hpr
      (Or.inl (finiteSet_singleton (value E a)))
    have hsub : H ⊆ˢ functionSet omega omega := by
      intro f hf
      rcases mem_binUnion.mp hf with h | h
      · exact hp.2.2 f h
      · exact (mem_sing.mp h).symm ▸ function_value_mem hE.1 haw
    obtain ⟨g, hg, hbound⟩ := countable_sequences_have_eventual_upper hc hsub
    obtain ⟨i, hi, he⟩ := surjection_value_surjective hE (mem_functionSet.mpr hg)
    let Q := fun i => ∀ f, f ∈ˢ H → StrictEventuallyBelow f (value E i)
    have hQ : Q i := by
      intro f hf
      rw [he]
      exact hbound f hf
    have hsel := ordinalLeast_spec hw Q ⟨i, hi, hQ⟩
    have hnext : X a = value E (ordinalLeast w Q) := by
      rw [show X a = next (graph a X) from ordinalRecursion_equation next ha]
      unfold next
      rw [dom_graph]
    rw [hnext]
    refine ⟨function_value_mem hE.1 hsel.1, ?_, ?_⟩
    · intro b hb
      apply hsel.2.1
      exact mem_binUnion.mpr (Or.inl (mem_ran.mpr ⟨b, kpair_mem_graph.mpr ⟨hb, rfl⟩⟩))
    · exact hsel.2.1 _ (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)))
  have hvalue (a : V) (ha : a ∈ˢ w) : value F a = X a := value_graph_on _ _ ha
  refine ⟨F, graph_isFunctionFrom (fun a ha => (hs a ha).1), ?_, ?_⟩
  · intro a ha b hb hab
    rw [hvalue a ha, hvalue b hb]
    exact (hs b hb).2.1 a hab
  · intro g hg
    obtain ⟨a, ha, he⟩ := surjection_value_surjective hE (mem_functionSet.mpr hg)
    exact ⟨a, ha, (hvalue a ha).symm ▸ he ▸ (hs a ha).2.2⟩

/-- **Source:** Jech, Chapter 10, Corollary 10.17, p. 134.
**Statement:** The continuum hypothesis supplies an actual omega-one strict eventual-domination scale.
**Proof:** Combine the known bijection between natural sequences and reals with the CH bijection, and apply the transfinite construction to its inverse listing.
**Formalization:** The listing and the resulting scale are internal function graphs on the Hartogs ordinal of omega. -/
theorem continuumHypothesis_exists_scale (hCH : ContinuumHypothesis (V := V)) :
    ∃ F, IsDominatingScale F (cardinalSuccessor (omega : V)) := by
  obtain ⟨E, hE⟩ := (natural_sequences_equinumerous_reals.trans hCH).symm
  exact continuumScale_of_listing ⟨hE.1, hE.2.2⟩

/-- **Source:** Jech, Chapter 10, Corollary 10.17, pp. 133–134.
**Statement:** A nontrivial countably additive measure on the continuum implies that the continuum exceeds aleph one.
**Proof:** At equality, CH supplies the scale. Countable completeness of the null ideal is aleph-one completeness, so Lemma 10.6 gives a measure to which Lemma 10.16 applies.
**Formalization:** The continuum and aleph one are the canonical internal cardinals. The measure is transported only across equality of the carriers.
**Axiom note:** AC is explicit for canonical cardinalities and the countable family-size comparison. -/
theorem corollary_10_17 (hAC : AxiomOfChoice V) {m : V}
    (hm : IsNontrivialMeasure m (continuum hAC (omega : V))) :
    cardinalSuccessor (omega : V) ∈ˢ continuum hAC (omega : V) := by
  have hcont := continuum_isCardinal hAC (omega : V)
  have hsucc := cardinalSuccessor_isCardinal (omega : V)
  have hle := cardinalSuccessor_minimal hcont (cardinal_lt_continuum hAC omega_isCardinal)
  rcases (hsucc.ordinal.subset_iff hcont.ordinal).mp hle with he | hlt
  · have hp := cardinality_equinumerous hAC (power (omega : V))
    rw [← continuum_eq_cardinality_power, ← he] at hp
    have hCH : ContinuumHypothesis (V := V) := real_equinumerous_power_omega.trans hp
    obtain ⟨F, hF⟩ := continuumHypothesis_exists_scale hCH
    have hm' : IsNontrivialMeasure m (cardinalSuccessor (omega : V)) := he.symm ▸ hm
    have hI : IsKappaCompleteIdealOn (measureNullIdeal m (cardinalSuccessor (omega : V)))
        (cardinalSuccessor omega) (cardinalSuccessor omega) := by
      refine ⟨hm'.nullIdeal.toIsIdealOn, ?_⟩
      intro H hH hsmall
      exact hm'.nullIdeal.countable_union_mem hH ((small_omegaSuccessor_iff_countable hAC).mp hsmall)
    have hmv := lemma_10_6 hAC.countableChoice hsucc hm' hI
    exact (lemma_10_16 hF ⟨hsucc, cardinalSuccessor_gt ordinal_omega, m, hmv⟩).elim
  · exact hlt

end Jech.Chapter10
