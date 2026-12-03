import Jech.Chapter07.BooleanSaturation

/-!
# Completing an antichain to a partition

## Absorbing the remainder without changing the size

An antichain need not fill the unit. If its sum $s$ exists,
the unused part is $-s$. One can append that part, but then a
cardinality comparison is needed. A more exact construction
works for every nonempty antichain: choose one member $w_0$
and replace it by $w_0+(-s)$. Leave all other members unchanged.
The resulting family is a partition of one and is bijective
with the original antichain.

This construction needs only the displayed sum and one
member of the family. It uses no axiom of internal Choice.
Completeness supplies the sum for an arbitrary antichain;
nonemptiness is automatic for an antichain of an infinite
cardinal size.

<details class="proof" markdown="1">
<summary>Proof of the exact partition construction</summary>

Every old member lies below $s$ and is therefore disjoint
from $-s$. The enlarged member remains disjoint from each
unchanged member by finite distributivity. It is nonzero,
since it contains $w_0$. It cannot equal any other old member:
that equality would put the nonzero $w_0$ below a member
disjoint from it. Hence the replacement map is injective as
well as onto its image.

Any upper bound of the new family bounds every old member,
so it lies above $s$. It also bounds $-s$, which lies below
the enlarged member. Thus it lies above $s+(-s)=1$. This
proves that the new family's supremum is one.

</details>

For a complete Boolean algebra, the antichain chain condition
therefore agrees with the source's statement that there is no
partition of the specified infinite size. We prove the bridge
even for an arbitrary nonempty size set; the infinite-cardinal
instance then follows immediately. Keeping this bridge explicit
prevents a maximal-partition condition from being used in an
incomplete algebra without justification.
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, equivalence of partitions and antichains for saturation, p.84.
**Statement:** A nonempty antichain with an existing sum is equinumerous with a partition of the unit.
**Proof:** Replace one member by its join with the complement of the sum, prove the replacement map injective, and verify the supremum universal property.
**Formalization:** Constructs the partition as an actual image and the bijection as an internal graph; no internal Choice is used. -/
theorem IsBooleanAntichain.partition_equinumerous_of_supremum {W s : V}
    (hW : IsBooleanAntichain hB W) (hne : W ≠ empty) (hs : IsBooleanSupremum hB W s) :
    ∃ P, IsBooleanPartition hB P one ∧ EquinumerousSets P W := by
  classical
  obtain ⟨w₀, hw₀⟩ := nonempty_iff_ne_empty.mpr hne
  have hwB := hW.subset w₀ hw₀
  let c := join w₀ (neg s)
  have hc : c ∈ˢ B := hB.join_closed hwB (hB.neg_closed hs.2.1)
  have hwc : BooleanLE zero meet neg w₀ c := hB.le_join_left hwB (hB.neg_closed hs.2.1)
  have hcne : c ≠ zero := by
    intro he
    exact hW.ne_zero hw₀ ((hB.le_zero_iff hwB).mp (he ▸ hwc))
  have hcs : ∀ w, w ∈ˢ W → w ≠ w₀ → meet c w = zero := by
    intro w hw hn
    have hsw : meet (neg s) w = zero := by
      rw [hB.meet_comm (hB.neg_closed hs.2.1) (hW.subset w hw)]
      exact (hB.disjoint_iff_le_neg (hW.subset w hw) (hB.neg_closed hs.2.1)).mpr
        (by rw [hB.neg_neg hs.2.1]; exact hs.2.2.1 w hw)
    change meet (join w₀ (neg s)) w = zero
    rw [hB.meet_comm hc (hW.subset w hw),
      hB.meet_join_distrib (hW.subset w hw) hwB (hB.neg_closed hs.2.1),
      hW.2 w hw w₀ hw₀ hn, hB.meet_comm (hW.subset w hw) (hB.neg_closed hs.2.1),
      hsw, hB.join_zero hB.zero_mem]
  have hc_old : ∀ w, w ∈ˢ W → w ≠ w₀ → c ≠ w := by
    intro w hw hn he
    have hh := hcs w hw hn
    rw [← he, hB.meet_self hc] at hh
    exact hcne hh
  let F := fun w => if w = w₀ then c else w
  have hFB : ∀ w, w ∈ˢ W → F w ∈ˢ B := by
    intro w hw
    by_cases he : w = w₀
    · simpa only [F, ite_eq_left he] using hc
    · simpa only [F, ite_eq_right he] using hW.subset w hw
  have hFne : ∀ w, w ∈ˢ W → F w ≠ zero := by
    intro w hw
    by_cases he : w = w₀
    · simpa only [F, ite_eq_left he] using hcne
    · simpa only [F, ite_eq_right he] using hW.ne_zero hw
  have hFinj : ∀ w v, w ∈ˢ W → v ∈ˢ W → F w = F v → w = v := by
    intro w v hw hv he
    by_cases hw0 : w = w₀
    · by_cases hv0 : v = w₀
      · exact hw0.trans hv0.symm
      · exact (hc_old v hv hv0 (by simpa only [F, ite_eq_left hw0, ite_eq_right hv0] using he)).elim
    · by_cases hv0 : v = w₀
      · exact (hc_old w hw hw0 (by simpa only [F, ite_eq_right hw0, ite_eq_left hv0] using he.symm)).elim
      · simpa only [F, ite_eq_right hw0, ite_eq_right hv0] using he
  let P := image F W
  have hP : IsBooleanAntichain hB P := by
    refine ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      exact mem_booleanPositive.mpr ⟨hFB w hw, hFne w hw⟩
    · intro y hy z hz hn
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
      have hwv : w ≠ v := fun he => hn (congrArg F he)
      by_cases hw0 : w = w₀
      · have hv0 : v ≠ w₀ := fun he => hwv (hw0.trans he.symm)
        simpa only [F, ite_eq_left hw0, ite_eq_right hv0] using hcs v hv hv0
      · by_cases hv0 : v = w₀
        · have hh := hcs w hw hw0
          rw [hB.meet_comm hc (hW.subset w hw)] at hh
          simpa only [F, ite_eq_right hw0, ite_eq_left hv0] using hh
        · simpa only [F, ite_eq_right hw0, ite_eq_right hv0] using hW.2 w hw v hv hwv
  have hleF : ∀ w, w ∈ˢ W → BooleanLE zero meet neg w (F w) := by
    intro w hw
    by_cases he : w = w₀
    · subst w
      simpa only [F, ite_eq_left rfl] using hwc
    · simpa only [F, ite_eq_right he] using hB.le_refl (hW.subset w hw)
  have hsup : IsBooleanSupremum hB P one := by
    refine ⟨hP.subset, hB.one_mem, fun w hw => hB.le_one (hP.subset w hw), ?_⟩
    intro z hz hu
    have hsz : BooleanLE zero meet neg s z := by
      apply hs.2.2.2 z hz
      intro w hw
      exact hB.le_trans (hW.subset w hw) (hFB w hw) hz (hleF w hw)
        (hu (F w) (mem_image.mpr ⟨w, hw, rfl⟩))
    have hcP : c ∈ˢ P := by
      apply mem_image.mpr
      exact ⟨w₀, hw₀, by simp only [F, ite_eq_left rfl]⟩
    have hnsz := hB.le_trans (hB.neg_closed hs.2.1) hc hz
      (hB.le_join_right hwB (hB.neg_closed hs.2.1)) (hu c hcP)
    have hh := hB.join_le hs.2.1 (hB.neg_closed hs.2.1) hz hsz hnsz
    rwa [hB.join_neg hs.2.1] at hh
  refine ⟨P, ⟨hP, hsup⟩, EquinumerousSets.symm ?_⟩
  refine ⟨graph W F, graph_isBijectionFrom ?_ hFinj ?_⟩
  · exact fun w hw => mem_image.mpr ⟨w, hw, rfl⟩
  · intro y hy
    obtain ⟨w, hw, he⟩ := mem_image.mp hy
    exact ⟨w, hw, he.symm⟩

/-- **Source:** Jech, Chapter 7, partition formulation of saturation, p.84.
**Statement:** In a complete algebra, a nonempty antichain has an equinumerous partition of one.
**Proof:** Completeness supplies its sum, and the exact replacement construction fills the remainder.
**Formalization:** No internal Choice or infinite-cardinal arithmetic is needed. -/
theorem IsBooleanAntichain.partition_equinumerous {W : V}
    (hW : IsBooleanAntichain hB W) (hne : W ≠ empty) (hc : IsCompleteBooleanAlgebra hB) :
    ∃ P, IsBooleanPartition hB P one ∧ EquinumerousSets P W := by
  obtain ⟨s, hs⟩ := (hc W hW.subset).1
  exact hW.partition_equinumerous_of_supremum hne hs

/-- **Source:** Jech, Chapter 7, equivalence of the two saturation formulations, p.84.
**Statement:** For a complete algebra and a nonempty size set, the chain condition is equivalent to the absence of a partition of that exact size.
**Proof:** One direction restricts partitions to antichains; conversely, an exact-size antichain is nonempty and can be replaced by an equinumerous partition.
**Formalization:** Establishes the source bridge without assuming internal Choice. -/
theorem kappaChainCondition_iff_no_partition {k : V} (hk : k ≠ empty)
    (hc : IsCompleteBooleanAlgebra hB) :
    IsKappaChainCondition hB k ↔ HasNoBooleanPartitionOfSize hB k := by
  refine ⟨IsKappaChainCondition.no_partition, ?_⟩
  intro hn
  apply (kappaChainCondition_iff_no_exact_antichain k).mpr
  intro W hW he
  have hne : W ≠ empty := by
    intro hW0
    obtain ⟨f, hf⟩ := he.symm
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hk
    have hv := function_value_mem hf.1 hx
    rw [hW0] at hv
    exact not_mem_empty _ hv
  obtain ⟨P, hP, hPW⟩ := hW.partition_equinumerous hne hc
  exact hn ⟨P, hP, hPW.trans he⟩

end Jech.Chapter07
