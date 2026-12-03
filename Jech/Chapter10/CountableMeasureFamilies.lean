import Jech.Chapter10.TotalMeasures
import Jech.Chapter10.CountableIndexedSums

/-!
# Countable additivity for a family of sets

The measure law is stated for a sequence indexed by $\omega$.
We will also need it for an actual at most countable family $W$
of pairwise disjoint subsets:

$$\mu\!\left(\bigcup W\right)=\sum_{A\in W}\mu(A).$$

An injection of $W$ into $\omega$ turns this family into a sequence
by placing each member at its assigned position and the empty set
at every unused position. Its union is exactly $\bigcup W$.
Different occupied positions contain different original members,
so they are disjoint; empty padding creates no intersections.
The ordinary countable-additivity law applies to this sequence.

Its sequence of measure values is precisely the zero-padded
enumeration of the values on $W$, because the empty set has measure
zero. The countable indexed-sum theorem therefore identifies the
right-hand side with the arbitrary indexed sum just defined.
This proof covers finite and empty families as well as countably
infinite ones, and needs no further Choice.

<details class="proof" markdown="1">
<summary>Proof of the family form of countable additivity</summary>

Regard the counting injection as a bijection onto its range and use
its actual inverse graph. At an occupied natural position, the
inverse selects the unique original member; elsewhere use the
empty set. These values are subsets of the carrier. Two distinct
occupied positions have different inverse values by injectivity
of the inverse graph, and the supplied family-disjointness
hypothesis applies. If either position is unoccupied, emptiness
proves disjointness directly.

For the union equality, an element of a sequence term at an occupied
position belongs to that original family member. Unoccupied terms
contain no elements. Conversely, a member of any original family
set appears in the sequence at that set's assigned position.
Apply countable additivity to the resulting sequence. Pointwise
evaluation identifies its measure-value sequence with the already
constructed countable enumeration of the values on $W$. Their
series are equal, and that series equals the indexed sum on $W$.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04
open scoped Classical

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, countable positive-family enumeration in Lemma 10.6, p.129.
**Definition:** The set-family sequence lists members at their assigned natural positions and uses the empty set elsewhere.
**Rationale:** Empty padding preserves disjointness and gives measure-zero values.
**Formalization:** Uses an actual inverse graph of the supplied counting injection. -/
noncomputable def countableSetFamilySequence (p : V) : V := by
  classical
  exact graph omega (fun n => if n ∈ˢ ran p then value (inverse p) n else empty)

private theorem countableSetFamilySequence_value {p n : V} (hn : n ∈ˢ (omega : V)) :
    value (countableSetFamilySequence p) n =
      if n ∈ˢ ran p then value (inverse p) n else empty := by
  classical
  exact value_graph_on _ _ hn

private theorem countable_inverse {p W : V} (hp : IsInjectionFrom p W omega) :
    IsBijectionFrom (inverse p) (ran p) W :=
  inverse_isBijectionFrom ⟨⟨hp.1.1, hp.1.2.1, Subset.refl _⟩, hp.2, rfl⟩

private theorem countableSetFamilySequence_at_image {p W A : V}
    (hp : IsInjectionFrom p W omega) (hA : A ∈ˢ W) :
    value (countableSetFamilySequence p) (value p A) = A := by
  classical
  have hdom : A ∈ˢ dom p := hp.1.2.1.symm ▸ hA
  rw [countableSetFamilySequence_value (function_value_mem hp.1 hA),
    ite_eq_left (value_mem_ran hp.1.1 hdom)]
  exact value_inverse_of_pair hp.2 (pair_value_mem hp.1.1 hdom)

/-- **Source:** Jech, Chapter 10, the enumerated subset family in Lemma 10.6, p.129.
**Statement:** The padded enumeration of a countable family of carrier subsets is a sequence of carrier subsets.
**Proof:** Occupied positions have inverse values in the original family, and the empty padding is a carrier subset.
**Formalization:** Proves the exact omega domain and power-set codomain of the actual graph. -/
theorem countableSetFamilySequence_function {p W S : V} (hp : IsInjectionFrom p W omega)
    (hW : W ⊆ˢ power S) : IsFunctionFrom (countableSetFamilySequence p) omega (power S) := by
  classical
  unfold countableSetFamilySequence
  apply graph_isFunctionFrom
  intro n _
  by_cases hn : n ∈ˢ ran p
  · rw [ite_eq_left hn]
    exact hW _ (function_value_mem (countable_inverse hp).1 hn)
  · rw [ite_eq_right hn]
    exact mem_power.mpr (empty_subset S)

/-- **Source:** Jech, Chapter 10, disjointness of the sequence used in Lemma 10.6, p.129.
**Statement:** The padded enumeration of a pairwise disjoint family is a disjoint set sequence.
**Proof:** Distinct occupied positions have distinct inverse values; unoccupied positions contain the empty set.
**Formalization:** The injection prevents repeated positive family members from invalidating sequence disjointness. -/
theorem countableSetFamilySequence_disjoint {p W : V} (hp : IsInjectionFrom p W omega)
    (hd : PairwiseDisjoint W) : IsDisjointSetSequence (countableSetFamilySequence p) := by
  classical
  intro i hi j hj hij x hxi hxj
  rw [countableSetFamilySequence_value hi] at hxi
  rw [countableSetFamilySequence_value hj] at hxj
  by_cases hiR : i ∈ˢ ran p
  · rw [ite_eq_left hiR] at hxi
    by_cases hjR : j ∈ˢ ran p
    · rw [ite_eq_left hjR] at hxj
      have hinv := countable_inverse hp
      have hne : value (inverse p) i ≠ value (inverse p) j :=
        fun he => hij ((show IsInjectionFrom (inverse p) (ran p) W from ⟨hinv.1, hinv.2.1⟩).value_injective hiR hjR he)
      exact hd _ _ (function_value_mem hinv.1 hiR) (function_value_mem hinv.1 hjR) hne x hxi hxj
    · rw [ite_eq_right hjR] at hxj
      exact not_mem_empty x hxj
  · rw [ite_eq_right hiR] at hxi
    exact not_mem_empty x hxi

/-- **Source:** Jech, Chapter 10, the positive-family union in Lemma 10.6, p.129.
**Statement:** The union of the padded sequence equals the union of the original countable family.
**Proof:** Occupied terms are original family members, and each original member appears at its assigned position.
**Formalization:** Equality concerns the union of the actual graph range, including empty and finite families. -/
theorem countableSetFamilySequence_union {p W S : V} (hp : IsInjectionFrom p W omega)
    (hW : W ⊆ˢ power S) : sUnion (ran (countableSetFamilySequence p)) = sUnion W := by
  classical
  have hF := countableSetFamilySequence_function hp hW
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    obtain ⟨n, hpair⟩ := mem_ran.mp hA
    have hn : n ∈ˢ omega := hF.2.1 ▸ mem_dom.mpr ⟨A, hpair⟩
    have he : value (countableSetFamilySequence p) n = A := value_eq_of_pair hF.1 hpair
    have hxv : x ∈ˢ value (countableSetFamilySequence p) n := he.symm ▸ hxA
    rw [countableSetFamilySequence_value hn] at hxv
    by_cases hnR : n ∈ˢ ran p
    · rw [ite_eq_left hnR] at hxv
      exact mem_sUnion.mpr ⟨value (inverse p) n,
        function_value_mem (countable_inverse hp).1 hnR, hxv⟩
    · rw [ite_eq_right hnR] at hxv
      exact (not_mem_empty x hxv).elim
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    have hn := function_value_mem hp.1 hA
    have he := countableSetFamilySequence_at_image hp hA
    apply mem_sUnion.mpr
    refine ⟨A, ?_, hxA⟩
    rw [← he]
    exact value_mem_ran hF.1 (hF.2.1.symm ▸ hn)

/-- **Source:** Jech, Chapter 10, the countable positive-family summation step in Lemma 10.6, p.129.
**Statement:** The measure of the union of an at most countable disjoint family is its arbitrary indexed sum of measures.
**Proof:** Pad an injected enumeration by empty sets, apply countable additivity, and identify its value series with the indexed sum.
**Formalization:** Reconciles the sequence-based measure law with the actual-family sum in (10.10).
**Axiom note:** Uses only the supplied countability witness, with no additional Choice. -/
theorem measure_countable_family_add {m S W : V} (hm : IsMeasureOn m (power S) S)
    (hcount : AtMostCountable W) (hW : W ⊆ˢ power S) (hd : PairwiseDisjoint W) :
    value m (sUnion W) = ennIndexedSum m W := by
  classical
  obtain ⟨p, hp⟩ := hcount.cardinalLE
  have hF := countableSetFamilySequence_function hp hW
  have hv : ∀ A, A ∈ˢ W → value m A ∈ˢ (ennrealSet : V) :=
    fun A hA => function_value_mem hm.function (hW A hA)
  rw [← countableSetFamilySequence_union hp hW,
    hm.countable_add _ hF (countableSetFamilySequence_disjoint hp hd),
    ennIndexedSum_eq_countableSequence hp hv]
  apply ennSum_congr
    (graph_isFunctionFrom (fun _ hn => function_value_mem hm.function (function_value_mem hF hn)))
    (ennCountableSequence_function hp hv)
  intro n hn
  rw [value_graph_on _ _ hn, countableSetFamilySequence_value hn]
  unfold ennCountableSequence
  rw [value_graph_on _ _ hn]
  by_cases hnR : n ∈ˢ ran p
  · simp only [hnR, ite_true]
  · simp only [hnR, ite_false, hm.empty_eq]

end Jech.Chapter10
