import Jech.Chapter09.OrdinalPairTargets
import Jech.Chapter08.NormalCofinalSequences
import Jech.Chapter05.CardinalExponentiation

/-!
# Regular cardinals cofinal in a singular cardinal

## The cardinal sequence in the singular case of Theorem 9.7

Let $\kappa$ be singular and put $\lambda=\operatorname{cf}\kappa$.
The proof of Dushnik–Miller uses an increasing cofinal sequence

$$\langle\kappa_i:i<\lambda\rangle$$

of regular cardinals, each greater than $\lambda$. This sequence is
not an additional assumption. Choice makes every infinite successor
cardinal regular and therefore makes a singular cardinal a limit
cardinal. The earlier cofinality theory then supplies an actual
increasing cofinal sequence of smaller cardinals.

It is convenient to remember the predecessor of every selected
successor cardinal. We construct cardinals $\mu_i$ with
$\lambda\leq\mu_i<\kappa$ and put $\kappa_i=\mu_i^+$.
For $i<j$, initiality gives $\kappa_i\leq\mu_j<\kappa_j$.
Remembering $\mu_i$ will also justify the later thinning of a
$\kappa_i$-sized set into only $\lambda$ possible bound classes.

<details class="proof" markdown="1">
<summary>Removing the small initial part and taking successors</summary>

Start with an increasing cofinal cardinal sequence $K$ of length
$\lambda$. The indices where $K(i)\geq\lambda$ are cofinal in
$\lambda$: above both a prescribed old value and $\lambda$, the
cofinal sequence has a later value. Since $\lambda$ is regular,
this set of indices has cardinality $\lambda$. Its inherited order
type is exactly $\lambda$, so its inverse canonical order-type
map re-enumerates it increasingly with that domain.

Compose the old sequence with this actual re-enumeration graph.
The resulting $\mu_i$ remain cofinal and strictly increasing, and
all are at least $\lambda$. Their cardinal successors stay below
the limit cardinal $\kappa$. Taking successors preserves strict
increase and cofinality; the successor regularity theorem supplies
regularity at every coordinate. No simultaneous choice of cofinal
sequences, or of bijections at individual coordinates, is used.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

private theorem scale_le_lt {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc hm

/-- **Source:** Jech, Chapter 9, the cofinal regular-cardinal sequence in Theorem 9.7, p.112.
**Definition:** A successor-cardinal scale records an increasing cofinal graph of predecessor cardinals, each at least its index cardinal, whose cardinal successors remain below the target.
**Rationale:** The predecessor values certify both successor regularity and the later large-fibre thinning estimate.
**Formalization:** The cofinal sequence, its domain, its values, and all successor bounds are internal sets. -/
structure IsSuccessorCardinalScale (M l k : V) : Prop where
  cofinal : IsIncreasingCofinalSequence M l k
  cardinal : ∀ i, i ∈ˢ l → IsCardinal (value M i)
  aboveIndex : ∀ i, i ∈ˢ l → l ⊆ˢ value M i
  successorBelow : ∀ i, i ∈ˢ l → cardinalSuccessor (value M i) ∈ˢ k

/-- **Source:** Jech, Chapter 9, the regular-cardinal coordinates in Theorem 9.7.
**Definition:** The successor graph replaces each predecessor-cardinal value by its cardinal successor.
**Rationale:** This is the actual sequence denoted by kappa-i in the singular-case proof.
**Formalization:** Replacement constructs one set-coded graph on the displayed index carrier. -/
noncomputable def successorCardinalSequence (M l : V) : V :=
  graph l (fun i => cardinalSuccessor (value M i))

/-- **Source:** Jech, Chapter 9, evaluating the singular-case regular-cardinal sequence.
**Statement:** At every index the successor graph has exactly the cardinal successor of the recorded predecessor value.
**Proof:** Evaluate its defining graph.
**Formalization:** The domain membership premise makes the totalized evaluation exact. -/
theorem successorCardinalSequence_value {M l i : V} (hi : i ∈ˢ l) :
    value (successorCardinalSequence M l) i = cardinalSuccessor (value M i) :=
  value_graph_on l _ hi

/-- **Source:** Jech, Chapter 9, the increasing regular sequence used in Theorem 9.7.
**Statement:** The successor graph of a scale is an increasing cofinal sequence in the same target.
**Proof:** A later predecessor cardinal bounds the earlier cardinal successor; each successor dominates its predecessor, preserving cofinality.
**Formalization:** The conclusion includes exact graph typing, range supremum, and strict comparison at all indices. -/
theorem IsSuccessorCardinalScale.successor_cofinal {M l k : V}
    (hM : IsSuccessorCardinalScale M l k) (hk : IsOrdinal k) :
    IsIncreasingCofinalSequence (successorCardinalSequence M l) l k := by
  have hf : IsFunctionFrom (successorCardinalSequence M l) l k :=
    graph_isFunctionFrom hM.successorBelow
  refine ⟨(cofinalMap_iff_above hk hf).mpr ?_, hM.cofinal.2.1,
    hM.cofinal.2.2.1, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := (cofinalMap_iff_above hk hM.cofinal.1.1).mp hM.cofinal.1 x hx
    refine ⟨i, hi, ?_⟩
    rw [successorCardinalSequence_value hi]
    exact (cardinalSuccessor_isCardinal (value M i)).ordinal.transitive _ _
      (cardinalSuccessor_gt (hM.cardinal i hi).ordinal) hxi
  · intro i hi j hj hij
    rw [successorCardinalSequence_value hi, successorCardinalSequence_value hj]
    exact scale_le_lt (cardinalSuccessor_isCardinal (value M i)).ordinal
      (hM.cardinal j hj).ordinal (cardinalSuccessor_isCardinal (value M j)).ordinal
      (cardinalSuccessor_minimal (hM.cardinal j hj) (hM.cofinal.2.2.2 i hi j hj hij))
      (cardinalSuccessor_gt (hM.cardinal j hj).ordinal)

/-- **Source:** Jech, Chapter 9, the bounds on the regular sequence in Theorem 9.7.
**Statement:** When the index is infinite, every successor-scale value is regular and strictly exceeds that index.
**Proof:** Its predecessor contains the infinite index; apply successor regularity and successor minimality.
**Formalization:** Choice is an explicit premise of the already proved successor-regularity dependency. -/
theorem IsSuccessorCardinalScale.successor_regular (hAC : AxiomOfChoice V)
    {M l k i : V} (hM : IsSuccessorCardinalScale M l k)
    (hl : IsOrdinal l) (hω : (omega : V) ⊆ˢ l) (hi : i ∈ˢ l) :
    IsRegularCardinal (value (successorCardinalSequence M l) i) ∧
      l ∈ˢ value (successorCardinalSequence M l) i := by
  rw [successorCardinalSequence_value hi]
  exact ⟨cardinalSuccessor_regular hAC (hM.cardinal i hi)
      (Subset.trans hω (hM.aboveIndex i hi)),
    scale_le_lt hl (hM.cardinal i hi).ordinal
      (cardinalSuccessor_isCardinal (value M i)).ordinal
      (hM.aboveIndex i hi) (cardinalSuccessor_gt (hM.cardinal i hi).ordinal)⟩

/-- **Source:** Jech, Chapter 9, existence of the cofinal regular-cardinal sequence in Theorem 9.7, p.112.
**Statement:** Every singular cardinal under Choice has a successor-cardinal scale indexed by its cofinality.
**Proof:** Restrict an existing cofinal cardinal sequence to its cofinal tail above the index cardinal, re-enumerate that tail by its exact ordinal order type, and use that singular cardinals are limit cardinals.
**Formalization:** The re-enumeration and the resulting sequence are actual internal graphs; the sole AC use is through the stated singular-limit and successor-regularity foundations. -/
theorem singular_successor_cardinal_scale (hAC : AxiomOfChoice V) {k : V}
    (hk : IsSingularCardinal k) :
    ∃ M, IsSuccessorCardinalScale M (cofinality k) k := by
  let l := cofinality k
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  have hkn := ne_empty_of_mem (hk.2.1 _ empty_mem_omega)
  have hl : IsRegularCardinal l := cofinality_regular hlim hkn
  have hlk : l ∈ˢ k := hk.2.2
  obtain ⟨K, hK⟩ := singular_normal_cardinal_sequence_exists hAC hk
  let T := sep l (fun i => l ⊆ˢ value K i)
  have hT : T ⊆ˢ l := sep_subset
  have hTcof : IsCofinalSubset T l := by
    apply (cofinalSubset_iff_above hl.1.ordinal hT).mpr
    intro i hi
    have hKi := function_value_mem hK.cofinal.1.1 hi
    have hmax := (ordinalMax_mem_iff hl.1.ordinal (hK.cardinal i hi).ordinal
      hk.1.ordinal).mpr ⟨hlk, hKi⟩
    obtain ⟨j, hj, hmaxj⟩ := (cofinalMap_iff_above hk.1.ordinal hK.cofinal.1.1).mp
      hK.cofinal.1 (ordinalMax l (value K i)) hmax
    have hp := (ordinalMax_mem_iff hl.1.ordinal (hK.cardinal i hi).ordinal
      (hK.cardinal j hj).ordinal).mp hmaxj
    have hij : i ∈ˢ j := by
      rcases (hl.1.ordinal.mem hi).trichotomy (hl.1.ordinal.mem hj) with h | he | h
      · exact h
      · exact ((hK.cardinal j hj).ordinal.not_mem_self (he ▸ hp.2)).elim
      · have hji := hK.cofinal.2.2.2 j hj i hi h
        exact ((hK.cardinal j hj).ordinal.not_mem_self
          ((hK.cardinal j hj).ordinal.transitive _ _ hp.2 hji)).elim
    exact ⟨j, mem_sep.mpr ⟨hj, (hK.cardinal j hj).ordinal.subset_of_mem hp.1⟩, hij⟩
  obtain ⟨e, he⟩ := (ordinalSubset_orderIsomorphic_cardinal hl.1 hT
    (regular_unbounded_equinumerous hl hTcof)).symm
  let M := graph l (fun i => value K (value e i))
  have hem : ∀ i, i ∈ˢ l → value e i ∈ˢ T := fun i hi => function_value_mem he.1.1 hi
  have hM : IsFunctionFrom M l k := graph_isFunctionFrom
    (fun i hi => function_value_mem hK.cofinal.1.1 (hT _ (hem i hi)))
  have hMc : ∀ i, i ∈ˢ l → IsCardinal (value M i) := by
    intro i hi
    rw [show value M i = value K (value e i) from value_graph_on l _ hi]
    exact hK.cardinal _ (hT _ (hem i hi))
  refine ⟨M, ⟨⟨(cofinalMap_iff_above hk.1.ordinal hM).mpr ?_,
    hK.cofinal.2.1, hK.cofinal.2.2.1, ?_⟩, hMc, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨j, hj, hxj⟩ := (cofinalMap_iff_above hk.1.ordinal hK.cofinal.1.1).mp
      hK.cofinal.1 x hx
    obtain ⟨t, ht, hjt⟩ := (cofinalSubset_iff_above hl.1.ordinal hT).mp hTcof j hj
    let i := value (inverse e) t
    have hi : i ∈ˢ l := function_value_mem he.inverse.1.1 ht
    refine ⟨i, hi, ?_⟩
    rw [show value M i = value K (value e i) from value_graph_on l _ hi,
      show value e i = t from bijection_value_inverse he.1 ht]
    exact (hK.cardinal t (hT t ht)).ordinal.transitive _ _
      (hK.cofinal.2.2.2 j hj t (hT t ht) hjt) hxj
  · intro i hi j hj hij
    rw [show value M i = value K (value e i) from value_graph_on l _ hi,
      show value M j = value K (value e j) from value_graph_on l _ hj]
    exact hK.cofinal.2.2.2 _ (hT _ (hem i hi)) _ (hT _ (hem j hj))
      ((he.2 i hi j hj).mp hij)
  · intro i hi
    rw [show value M i = value K (value e i) from value_graph_on l _ hi]
    exact (mem_sep.mp (hem i hi)).2
  · intro i hi
    exact limitCardinal_successor_below (IsSingularCardinal.isLimitCardinal hAC hk)
      (function_value_mem hM hi)

end Jech.Chapter09
