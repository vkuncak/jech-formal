import Jech.Chapter08.SilverFamilies
import Jech.Chapter03.CofinalityExamples
import Jech.Chapter05.UnionBounds

/-!
# Making a cofinal sequence continuous

## Filling the limit stages

A strictly increasing cofinal sequence need not be continuous.
It may jump at a limit position. To obtain the normal sequences
used in Silver's theorem and in the later discussion of clubs
in arbitrary ordinals, we fill each positive limit position by
the supremum of the earlier values. At zero and successor
positions we retain the original sequence value.

This modification stays strictly increasing. Below a positive
limit position there is always room for the successor of any
earlier index; that successor value lies above the earlier
value and below the supremum. Cofinality is preserved because
all successor positions are retained. Continuity follows from
the same successor positions: the original and modified
prefixes have exactly the same supremum at a limit.

The construction uses actual internal graph restrictions and
their range suprema. It does not choose a separate cofinal
sequence at each stage. If the original values are cardinals,
the inserted suprema remain cardinals, since a supremum of
cardinals is a cardinal.

<details class="proof" markdown="1">
<summary>The bounds behind the construction</summary>

The modified value at $i$ is at most the original value there.
For $i<j$, if $j$ is a positive limit, the old value at $i+1$
is already below the new value at $j$. If $j$ is zero or a
successor, its retained original value is larger than the old,
and therefore the new, value at $i$.

At a positive limit $a$, the modified prefix has no larger
supremum than the old prefix. Conversely every old value at
$i<a$ is below the retained value at $i+1<a$, so the old
prefix has no larger supremum either. These comparisons prove
the claimed equality of suprema and the exact continuity law.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

attribute [local instance] Classical.propDecidable

private theorem ordinal_le_lt_mem {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive b a hbc hm

private theorem mem_assignment_sup {A x : V} {F : V → V} :
    x ∈ˢ sequenceSup (graph A F) ↔ ∃ i, i ∈ˢ A ∧ x ∈ˢ F i := by
  rw [sequenceSup_graph]
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact ⟨i, hi, hxy⟩
  · rintro ⟨i, hi, hxi⟩
    exact mem_sUnion.mpr ⟨F i, mem_image.mpr ⟨i, hi, rfl⟩, hxi⟩

/-- **Source:** Jech, Chapter 8, normal cofinal sequences in Lemma 8.14 and the general-ordinal discussion, pp.96–99.
**Definition:** A normal cofinal sequence is a strictly increasing cofinal internal graph continuous at every positive limit position.
**Rationale:** This expresses the common ordinal construction independently of whether its values are cardinals.
**Formalization:** Retains the exact internal domain, target, and prefix-supremum equality. -/
structure IsNormalCofinalSequence (f b a : V) : Prop where
  cofinal : IsIncreasingCofinalSequence f b a
  continuous : ∀ i, i ∈ˢ b → IsLimitOrdinal i → i ≠ empty →
    value f i = sequenceSup (graph i (value f))

/-- **Source:** Jech, Chapter 8, construction of continuous cofinal sequences, pp.96–99.
**Definition:** The continuous envelope replaces a positive-limit value by the supremum of the original prefix and retains every other value.
**Rationale:** Filling limit stages removes jumps without destroying strict increase or cofinality.
**Formalization:** The inserted value is an actual range union of an internal prefix graph. -/
noncomputable def continuousCofinalValue (f i : V) : V :=
  if IsLimitOrdinal i ∧ i ≠ empty then sequenceSup (graph i (value f)) else value f i

/-- **Source:** Jech, Chapter 8, continuous-envelope successor positions, pp.96–99.
**Statement:** The construction leaves every ordinal successor position unchanged.
**Proof:** A successor cannot be a limit ordinal.
**Formalization:** This exact formula is later used both for strict increase and for cofinality. -/
theorem continuousCofinalValue_succ {f i : V} (hi : IsOrdinal i) :
    continuousCofinalValue f (vsucc i) = value f (vsucc i) := by
  unfold continuousCofinalValue
  exact ite_eq_right (fun h => h.1.2 i hi rfl)

/-- **Source:** Jech, Chapter 8, bounds for the continuous envelope, pp.96–99.
**Statement:** Every modified sequence value is an ordinal no greater than its original value.
**Proof:** Original values have this property trivially; every earlier value lies below the current one, so their supremum is included in it.
**Formalization:** Works at zero and at all successor and limit domain positions. -/
theorem continuousCofinalValue_le {f b a i : V} (ha : IsOrdinal a)
    (hf : IsIncreasingCofinalSequence f b a) (hi : i ∈ˢ b) :
    IsOrdinal (continuousCofinalValue f i) ∧ continuousCofinalValue f i ⊆ˢ value f i := by
  have hfi := ha.mem (function_value_mem hf.1.1 hi)
  unfold continuousCofinalValue
  split
  · apply ordinal_sup_of_function hfi
    apply graph_isFunctionFrom
    intro j hj
    exact hf.2.2.2 j (hf.2.1.1.transitive i j hi hj) i hi hj
  · exact ⟨hfi, Subset.refl _⟩

/-- **Source:** Jech, Chapter 8, increase of the continuous envelope, pp.96–99.
**Statement:** The modified values remain strictly increasing on the original domain.
**Proof:** At a limit endpoint insert the next successor position between the earlier value and the supremum; otherwise use the retained endpoint and the pointwise upper bound.
**Formalization:** Establishes strict membership comparison, not only monotonicity. -/
theorem continuousCofinalValue_strict {f b a i j : V} (ha : IsOrdinal a)
    (hf : IsIncreasingCofinalSequence f b a) (hi : i ∈ˢ b) (hj : j ∈ˢ b) (hij : i ∈ˢ j) :
    continuousCofinalValue f i ∈ˢ continuousCofinalValue f j := by
  have hvi := continuousCofinalValue_le ha hf hi
  have hfi := ha.mem (function_value_mem hf.1.1 hi)
  by_cases hlim : IsLimitOrdinal j ∧ j ≠ empty
  · have hsij := hlim.1.succ_mem hij
    have hsib := hf.2.1.1.transitive j (vsucc i) hj hsij
    have hfsi := ha.mem (function_value_mem hf.1.1 hsib)
    have he : continuousCofinalValue f j = sequenceSup (graph j (value f)) := ite_eq_left hlim
    rw [he]
    exact mem_assignment_sup.mpr ⟨vsucc i, hsij,
      ordinal_le_lt_mem hvi.1 hfi hfsi hvi.2 (hf.2.2.2 i hi (vsucc i) hsib (self_mem_vsucc i))⟩
  · have he : continuousCofinalValue f j = value f j := ite_eq_right hlim
    rw [he]
    exact ordinal_le_lt_mem hvi.1 hfi (ha.mem (function_value_mem hf.1.1 hj)) hvi.2
      (hf.2.2.2 i hi j hj hij)

/-- **Source:** Jech, Chapter 8, normal cofinal sequence construction, pp.96–99.
**Definition:** The continuous cofinal sequence is the graph of the modified values on the unchanged domain.
**Rationale:** Supplies one actual set-coded sequence for the normality certificate.
**Formalization:** Replacement preserves the source's exact ordinal index set. -/
noncomputable def continuousCofinalSequence (f b : V) : V :=
  graph b (continuousCofinalValue f)

/-- **Source:** Jech, Chapter 8, continuous sequence evaluation, pp.96–99.
**Statement:** An actual domain member evaluates to the corresponding continuous-envelope value.
**Proof:** Evaluate the defining graph.
**Formalization:** Connects the set-coded sequence to the construction's value rule. -/
theorem continuousCofinalSequence_value {f b i : V} (hi : i ∈ˢ b) :
    value (continuousCofinalSequence f b) i = continuousCofinalValue f i := value_graph_on b _ hi

/-- **Source:** Jech, Chapter 8, continuous cofinal sequence construction, pp.96–99.
**Statement:** The continuous envelope of an increasing cofinal sequence is a normal cofinal sequence with the same domain and target.
**Proof:** Use the pointwise bound for target membership, retained successors for cofinality, strict increase, and equality of old and new prefix suprema for continuity.
**Formalization:** Proves every clause for the actual constructed graph. -/
theorem continuousCofinalSequence_normal {f b a : V} (ha : IsOrdinal a)
    (hf : IsIncreasingCofinalSequence f b a) :
    IsNormalCofinalSequence (continuousCofinalSequence f b) b a := by
  have hm : ∀ i, i ∈ˢ b → continuousCofinalValue f i ∈ˢ a := by
    intro i hi
    have hvi := continuousCofinalValue_le ha hf hi
    exact ordinal_le_lt_mem hvi.1 (ha.mem (function_value_mem hf.1.1 hi)) ha hvi.2
      (function_value_mem hf.1.1 hi)
  have hfun : IsFunctionFrom (continuousCofinalSequence f b) b a := graph_isFunctionFrom hm
  refine ⟨⟨(cofinalMap_iff_above ha hfun).mpr ?_, hf.2.1, hf.2.2.1, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := (cofinalMap_iff_above ha hf.1.1).mp hf.1 x hx
    have hs := hf.2.1.succ_mem hi
    refine ⟨vsucc i, hs, ?_⟩
    rw [continuousCofinalSequence_value hs, continuousCofinalValue_succ (hf.2.1.1.mem hi)]
    exact (ha.mem (function_value_mem hf.1.1 hs)).transitive (value f i) x
      (hf.2.2.2 i hi (vsucc i) hs (self_mem_vsucc i)) hxi
  · intro i hi j hj hij
    rw [continuousCofinalSequence_value hi, continuousCofinalSequence_value hj]
    exact continuousCofinalValue_strict ha hf hi hj hij
  · intro i hi hil hin
    rw [continuousCofinalSequence_value hi,
      show continuousCofinalValue f i = sequenceSup (graph i (value f)) from ite_eq_left ⟨hil, hin⟩]
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨j, hj, hxj⟩ := mem_assignment_sup.mp hx
      have hji := hil.succ_mem hj
      have hjb := hf.2.1.1.transitive i j hi hj
      have hsjb := hf.2.1.1.transitive i (vsucc j) hi hji
      refine mem_assignment_sup.mpr ⟨vsucc j, hji, ?_⟩
      rw [continuousCofinalSequence_value hsjb, continuousCofinalValue_succ (hil.1.mem hj)]
      exact (ha.mem (function_value_mem hf.1.1 hsjb)).transitive _ _
        (hf.2.2.2 j hjb (vsucc j) hsjb (self_mem_vsucc j)) hxj
    · intro hx
      obtain ⟨j, hj, hxj⟩ := mem_assignment_sup.mp hx
      have hjb := hf.2.1.1.transitive i j hi hj
      rw [continuousCofinalSequence_value hjb] at hxj
      exact mem_assignment_sup.mpr ⟨j, hj, (continuousCofinalValue_le ha hf hjb).2 x hxj⟩

/-- **Source:** Jech, Chapter 8, cofinal normal sequences, p.99.
**Statement:** Every positive limit ordinal admits a normal cofinal sequence of length equal to its cofinality.
**Proof:** Take the sequence witnessing the definition of cofinality and apply the verified continuous-envelope construction.
**Formalization:** Provides an actual set-coded sequence, with no Choice assumption. -/
theorem normal_cofinal_sequence_exists {a : V} (ha : IsLimitOrdinal a) (han : a ≠ empty) :
    ∃ f, IsNormalCofinalSequence f (cofinality a) a := by
  obtain ⟨f, hf⟩ := (cofinality_spec ha han).1
  exact ⟨continuousCofinalSequence f (cofinality a), continuousCofinalSequence_normal ha.1 hf⟩

/-- **Source:** Jech, Chapter 8, normal sequences of cardinals in Lemma 8.14, pp.96–98.
**Statement:** If the original cofinal sequence has cardinal values, its continuous envelope is a normal cardinal sequence.
**Proof:** Retained values are cardinals, and inserted prefix suprema are suprema of cardinals.
**Formalization:** The normal-cardinal predicate is the same one used by the Silver family bounds. -/
theorem continuousCofinalSequence_cardinals {f b a : V} (ha : IsOrdinal a)
    (hf : IsIncreasingCofinalSequence f b a) (hc : ∀ i, i ∈ˢ b → IsCardinal (value f i)) :
    IsNormalCardinalSequence (continuousCofinalSequence f b) b a := by
  have hn := continuousCofinalSequence_normal ha hf
  refine ⟨hn.cofinal, ?_, hn.continuous⟩
  intro i hi
  rw [continuousCofinalSequence_value hi]
  unfold continuousCofinalValue
  split
  · rw [sequenceSup_graph]
    apply cardinal_sup
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact hc j (hf.2.1.1.transitive i j hi hj)
  · exact hc i hi

/-- **Source:** Jech, Chapter 8, singular-cardinal setup in Silver's theorem, pp.96–97.
**Statement:** Under Choice every singular cardinal is a limit cardinal.
**Proof:** The successor-or-limit alternative and regularity of infinite successor cardinals rule out a successor.
**Formalization:** The argument uses the proved Chapter 5 successor regularity theorem, with Choice explicit. -/
theorem IsSingularCardinal.isLimitCardinal (hAC : AxiomOfChoice V) {k : V}
    (hk : IsSingularCardinal k) : IsLimitCardinal k := by
  rcases infinite_cardinal_successor_or_limit hk.1 hk.2.1 with hs | hl
  · obtain ⟨a, ha, he⟩ := hs
    have hr : IsRegularCardinal k := he.symm ▸ aleph_succ_regular hAC ha
    have hbad := hk.2.2
    rw [hr.2.2] at hbad
    exact (hk.1.ordinal.not_mem_self hbad).elim
  · exact hl

/-- **Source:** Jech, Chapter 8, normal cofinal cardinal sequences used in Silver's theorems, pp.96–97.
**Statement:** Every singular cardinal has a normal cofinal sequence of cardinals indexed by its cofinality.
**Proof:** Its nonzero limit aleph index supplies an increasing cofinal cardinal sequence; take the continuous envelope and identify the two cofinalities.
**Formalization:** Establishes existence of the exact internal object required by Lemma 8.14, rather than treating it as an additional hypothesis.
**Axiom note:** Choice is used only to rule out a singular successor cardinal through the already proved regularity theorem. -/
theorem singular_normal_cardinal_sequence_exists (hAC : AxiomOfChoice V) {k : V}
    (hk : IsSingularCardinal k) : ∃ K, IsNormalCardinalSequence K (cofinality k) k := by
  obtain ⟨a, ha, he⟩ := IsSingularCardinal.isLimitCardinal hAC hk
  have han : a ≠ empty := by
    intro hz
    have hke : k = omega := by rw [he, hz, aleph_zero]
    have hbad := hk.2.2
    rw [hke, cofinality_omega] at hbad
    exact ordinal_omega.not_mem_self hbad
  obtain ⟨f, hf, hc⟩ := aleph_limit_cofinal_cardinals ha han
  have hN := continuousCofinalSequence_cardinals (aleph_ordinal ha.1) hf hc
  have hcf : cofinality k = cofinality a := by rw [he, cofinality_aleph_limit ha han]
  exact ⟨continuousCofinalSequence f (cofinality a), hcf.symm ▸ he.symm ▸ hN⟩

end Jech.Chapter08
