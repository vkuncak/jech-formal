import Jech.Chapter10.SigmaSaturatedIdeals

/-!
# Restricting an ideal to a positive set

## The new carrier must remain positive

For an ideal $I$ on $S$ and a subset $A\subseteq S$, the restricted
family is

$$I\mathbin{\upharpoonright}A=\{B\subseteq A:B\in I\}.$$

It is a proper ideal on $A$ exactly when $A$ is not already small.
This is the ideal counterpart of restricting a measure to a positive
set. No numerical normalization is needed: an ideal records only
smallness, and changing units of measure would leave it unchanged.

All relevant closure bounds pass to the restriction. A countable
union, or a union of fewer than $\kappa$ restricted members, remains
inside $A$ and belongs to the original ideal. If the original ideal
is sigma-saturated in the exact sense of (10.8), then so is the
restriction. Its positive subsets are still positive for the old
ideal, and a disjoint family does not change when viewed in the
larger carrier.

<details class="proof" markdown="1">
<summary>Proof of the restriction properties</summary>

The family is the actual intersection $\mathcal P(A)\cap I$.
It contains the empty set and is closed under smaller subsets and
binary unions. Membership of $A$ would assert $A\in I$, which the
positive-carrier hypothesis excludes. For an indexed family, union
membership shows that its union stays inside $A$; its original ideal
membership follows from the corresponding completeness assumption.

Every point of $A$ is a point of $S$, so its singleton remains in
the restricted ideal. A family of restricted-positive subsets is
also an original-positive family: since each member already lies
inside $A$, original ideal membership would also be restricted
membership. Apply the original disjoint-family countability bound.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, positive restrictions in Lemmas 10.5(ii) and 10.9(ii), pp.129–130.
**Definition:** Restrict an ideal by intersecting it with the power set of the new carrier.
**Rationale:** Keeps precisely the old small sets that fit in the new carrier.
**Formalization:** This is the literal internal family from the source. -/
noncomputable def idealRestriction (I A : V) : V := inter (power A) I

/-- **Source:** Jech, Chapter 10, membership in an ideal restriction, p.130.
**Statement:** Restricted-ideal membership means inclusion in the restricted carrier and membership in the old ideal.
**Proof:** Expand intersection and power-set membership.
**Formalization:** No ideal or positivity assumptions are needed for this exact identity. -/
theorem mem_idealRestriction {I A B : V} :
    B ∈ˢ idealRestriction I A ↔ B ⊆ˢ A ∧ B ∈ˢ I := by
  rw [idealRestriction, mem_inter, mem_power_iff_subset]

/-- **Source:** Jech, Chapter 10, proper positive-carrier restriction, pp.129–130.
**Statement:** Restriction of a proper ideal to a positive carrier subset is a proper ideal there.
**Proof:** Downward and binary-union closure restrict, and positivity excludes the new whole carrier.
**Formalization:** Positivity is explicit rather than silently allowing an improper restricted ideal. -/
theorem idealRestriction_isIdeal {I S A : V} (hI : IsIdealOn I S)
    (_hA : A ⊆ˢ S) (hpos : ¬ A ∈ˢ I) : IsIdealOn (idealRestriction I A) A := by
  refine ⟨inter_subset_left _ _, mem_idealRestriction.mpr ⟨empty_subset A, hI.empty_mem⟩,
    fun h => hpos (mem_idealRestriction.mp h).2, ?_, ?_⟩
  · intro B C hB hC
    have hb := mem_idealRestriction.mp hB
    have hc := mem_idealRestriction.mp hC
    exact mem_idealRestriction.mpr ⟨fun x hx => (mem_binUnion.mp hx).elim (hb.1 x) (hc.1 x),
      hI.union_mem hb.2 hc.2⟩
  · intro B C hB hCB
    have hb := mem_idealRestriction.mp hB
    exact mem_idealRestriction.mpr ⟨Subset.trans hCB hb.1, hI.downwards hb.2 hCB⟩

/-- **Source:** Jech, Chapter 10, countable completeness of positive ideal restrictions, pp.129–130.
**Statement:** A positive restriction of a countably complete ideal is countably complete.
**Proof:** The union stays inside the restricted carrier and belongs to the old ideal by its closure law.
**Formalization:** Countable families are actual internal families, including finite ones. -/
theorem idealRestriction_countablyComplete {I S A : V} (hI : IsCountablyCompleteIdealOn I S)
    (hA : A ⊆ˢ S) (hpos : ¬ A ∈ˢ I) : IsCountablyCompleteIdealOn (idealRestriction I A) A := by
  refine ⟨idealRestriction_isIdeal hI.toIsIdealOn hA hpos, ?_⟩
  intro H hH hc
  refine mem_idealRestriction.mpr ⟨?_, hI.countable_union_mem
    (fun B hB => (mem_idealRestriction.mp (hH B hB)).2) hc⟩
  intro x hx
  obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
  exact (mem_idealRestriction.mp (hH B hB)).1 x hxB

/-- **Source:** Jech, Chapter 10, kappa-complete restrictions in Corollary 10.10, p.131.
**Statement:** A positive restriction of a kappa-complete ideal is kappa-complete.
**Proof:** Transfer the small-union law and retain the restricted carrier bound.
**Formalization:** Uses the same internal CardinalLT family-size bound without an extra regularity premise. -/
theorem idealRestriction_kappaComplete {I S A k : V} (hI : IsKappaCompleteIdealOn I S k)
    (hA : A ⊆ˢ S) (hpos : ¬ A ∈ˢ I) : IsKappaCompleteIdealOn (idealRestriction I A) A k := by
  refine ⟨idealRestriction_isIdeal hI.toIsIdealOn hA hpos, ?_⟩
  intro H hH hs
  refine mem_idealRestriction.mpr ⟨?_, hI.small_union_mem
    (fun B hB => (mem_idealRestriction.mp (hH B hB)).2) hs⟩
  intro x hx
  obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
  exact (mem_idealRestriction.mp (hH B hB)).1 x hxB

/-- **Source:** Jech, Chapter 10, sigma-saturation of positive ideal restrictions, pp.129–130.
**Statement:** A positive restriction of a sigma-saturated set ideal is sigma-saturated on the new carrier.
**Proof:** Countable completeness and null singletons restrict, and disjoint positive subsets remain positive in the original carrier.
**Formalization:** Preserves the literal disjoint-family formulation of (10.8), without invoking a quotient-antichain convention. -/
theorem idealRestriction_sigmaSaturated {I S A : V} (hI : IsSigmaSaturatedSetIdealOn I S)
    (hA : A ⊆ˢ S) (hpos : ¬ A ∈ˢ I) :
    IsSigmaSaturatedSetIdealOn (idealRestriction I A) A := by
  refine { (idealRestriction_countablyComplete hI.toIsCountablyCompleteIdealOn hA hpos) with
    singleton_mem := ?_, disjoint_countable := ?_ }
  · intro x hx
    exact mem_idealRestriction.mpr ⟨fun _ hy => (mem_sing.mp hy).symm ▸ hx,
      hI.singleton_mem x (hA x hx)⟩
  · intro W hW hp hd
    apply hI.disjoint_countable W
      (fun B hB => mem_power.mpr (Subset.trans (mem_power.mp (hW B hB)) hA))
      (fun B hB hBI => hp B hB (mem_idealRestriction.mpr ⟨mem_power.mp (hW B hB), hBI⟩)) hd

end Jech.Chapter10
