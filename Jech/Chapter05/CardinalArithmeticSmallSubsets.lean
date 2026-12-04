import Jech.Chapter05.CardinalArithmeticSubsets
import Jech.Chapter05.UnionBounds

/-!
# Counting subsets below a cardinal bound

## Equation (5.11): the size of the small-subset family

**Statement.** Let $\kappa$ be an infinite cardinal and suppose
$\kappa\leq |A|$. Then

$$|P_\kappa(A)|=|A|^{<\kappa}.$$

The left side counts every subset of $A$ whose size is strictly less
than $\kappa$. The right side is the supremum of the powers
$|A|^\mu$ for cardinal exponents $\mu<\kappa$. The connection
is the preceding sized-subset theorem: the subsets of each one
permitted size $\mu$ form a family of size $|A|^\mu$.

There can be many permitted sizes, so taking their union still needs
an estimate. There are at most $\kappa$ such sizes. The supremum on
the right is already at least $|A|$, since the exponent $1$ occurs;
it is consequently at least $\kappa$ and is infinite. The general
union bound therefore shows that collecting all those families does
not increase this supremum.

<details class="proof" markdown="1">
<summary>Both cardinal inequalities</summary>

Write $S=|A|^{<\kappa}$. For each cardinal $\mu<\kappa$,
the inclusion $[A]^\mu\subseteq P_\kappa(A)$ gives
$|A|^\mu\leq|P_\kappa(A)|$. Taking the supremum yields the
lower bound $S\leq|P_\kappa(A)|$.

Conversely, $P_\kappa(A)$ is exactly the union of the families
$[A]^\mu$ over cardinal $\mu<\kappa$. Each such family has
size at most $S$. The family of families also has size at most
$\kappa\leq S$, because it is an image of a subset of
$\kappa$. Apply the infinite-cardinal union bound to obtain
$|P_\kappa(A)|\leq S$. The assumption $\kappa\leq|A|$
ensures that every allowed exponent is small enough for the
sized-subset theorem, including the exponent zero.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, union decomposition in equation (5.11), p.52.
**Statement:** The small-subset family is the union of all sized-subset families at smaller cardinal exponents.
**Proof:** Each subset has its own cardinal representative, and sized membership places that representative below the bound.
**Formalization:** Both the family of families and its union are actual internal sets. -/
theorem smallCardinalSubsets_union (hAC : AxiomOfChoice V) (A k : V) :
    smallCardinalSubsets hAC A k =
      sUnion (image (cardinalSubsets hAC A) (sep k IsCardinal)) := by
  apply ext
  intro X
  constructor
  · intro hX
    have h := (mem_smallCardinalSubsets hAC).mp hX
    exact mem_sUnion.mpr ⟨cardinalSubsets hAC A (cardinality hAC X),
      mem_image.mpr ⟨cardinality hAC X,
        mem_sep.mpr ⟨h.2, cardinality_isCardinal hAC X⟩, rfl⟩,
      (mem_cardinalSubsets hAC).mpr ⟨h.1, rfl⟩⟩
  · intro hX
    obtain ⟨B, hB, hXB⟩ := mem_sUnion.mp hX
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hB
    have h := (mem_cardinalSubsets hAC).mp hXB
    exact (mem_smallCardinalSubsets hAC).mpr ⟨h.1, h.2.symm ▸ (mem_sep.mp hm).1⟩

/-- **Source:** Jech, Chapter 5, equation (5.11), p.52.
**Statement:** If an infinite cardinal injects into A, the number of its smaller-sized subsets of A equals the corresponding bounded cardinal power.
**Proof:** Use the sized-subset equality for each exponent and the infinite-cardinal union bound for the union of those families.
**Formalization:** Includes every smaller cardinal exponent, including zero; AC remains an explicit premise. -/
theorem cardinality_smallCardinalSubsets (hAC : AxiomOfChoice V) {A k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) (hle : CardinalLE k A) :
    cardinality hAC (smallCardinalSubsets hAC A k) = cardinalPowBelow hAC A k := by
  let S := cardinalPowBelow hAC A k
  have hS : IsCardinal S := cardinalPowBelow_isCardinal hAC A k
  have hAk : k ⊆ˢ cardinality hAC A :=
    (cardinalLE_iff_subset_of_cardinals hk (cardinality_isCardinal hAC A)).mp
      (hle.trans (cardinality_equinumerous hAC A).cardinalLE)
  have hA : InfiniteSet A := by
    intro hfin
    have hm := (finiteSet_iff_cardinality_mem_omega hAC).mp hfin
    exact (cardinality_isCardinal hAC A).ordinal.not_mem_self (hAk _ (hω _ hm))
  have hAS : CardinalLE A S :=
    (base_cardinalLE_power (B := vsucc empty) (vsucc_ne_empty empty)).trans
      ((cardinality_equinumerous hAC (cardinalPowerCarrier A (vsucc empty))).cardinalLE.trans
        (cardinalLE_of_subset (cardinalPow_le_below hAC (vnat_isCardinal 1)
          (hω _ (vsucc_mem_omega empty_mem_omega)))))
  have hkS : k ⊆ˢ S := (cardinalLE_iff_subset_of_cardinals hk hS).mp (hle.trans hAS)
  have hωS : (omega : V) ⊆ˢ S := Subset.trans hω hkS
  have hsize : ∀ m, IsCardinal m → m ∈ˢ k →
      cardinality hAC (cardinalSubsets hAC A m) = cardinalPow hAC A m := by
    intro m hm hmk
    exact cardinality_cardinalSubsets hAC hA hm
      ((cardinalLE_of_subset (hk.ordinal.subset_of_mem hmk)).trans hle)
  apply Subset.antisymm
  · have hfamily : CardinalLE (image (cardinalSubsets hAC A) (sep k IsCardinal)) S := by
      apply CardinalLE.trans (B := sep k IsCardinal)
      · exact (cardinality_le_iff hAC).mp (cardinality_image_le hAC _ _)
      · exact (cardinalLE_of_subset sep_subset).trans (cardinalLE_of_subset hkS)
    have hbound : ∀ B, B ∈ˢ image (cardinalSubsets hAC A) (sep k IsCardinal) →
        CardinalLE B S := by
      intro B hB
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hB
      have hs := mem_sep.mp hm
      have he := cardinality_equinumerous hAC (cardinalSubsets hAC A m)
      rw [hsize m hs.2 hs.1] at he
      exact he.cardinalLE.trans (cardinalLE_of_subset (cardinalPow_le_below hAC hs.2 hs.1))
    have h := (cardinality_le_iff hAC).mpr
      (union_cardinalLE_infinite hAC hS hωS hfamily hbound)
    rw [← smallCardinalSubsets_union, cardinality_of_cardinal hAC hS] at h
    exact h
  · apply cardinalPowBelow_le hAC
    intro m hm hmk
    rw [← hsize m hm hmk]
    apply cardinality_mono hAC
    intro X hX
    have h := (mem_cardinalSubsets hAC).mp hX
    exact (mem_smallCardinalSubsets hAC).mpr ⟨h.1, h.2.symm ▸ hmk⟩

end Jech.Chapter05
