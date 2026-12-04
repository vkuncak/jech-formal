import Jech.Chapter07.SetIdealSaturation
import Jech.Chapter09.FiniteDeltaLemma
import Jech.Chapter10.SigmaSaturatedIdeals

/-!
# Disjoint refinements and quotient antichains

The definition in (10.8) bounds families of literally disjoint positive sets.
In the quotient by the ideal, different classes have zero meet when their
representatives intersect in an ideal member. For a countably complete ideal,
these conditions imply the same bound on the size of a family.

<details class="proof" markdown="1">
<summary>Disjoint refinement of the first uncountable subfamily</summary>

If a family with small intersections is uncountable, take a subfamily indexed
injectively by $\omega_1$. From the set at index $\alpha$, remove its intersections
with all earlier sets. The earlier indices form a countable set. The removed
part therefore belongs to the ideal, so the retained part is positive. Each
retained part is disjoint from all earlier ones. The retained family still has
size $\aleph_1$, violating (10.8). Conversely, empty intersections already
belong to the ideal, so the quotient bound applies to disjoint families too.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
  Jech.Chapter05 Jech.Chapter07 Jech.Chapter09

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def previousIntersections (f a : V) : V :=
  image (fun b => inter (value f a) (value f b)) a

private noncomputable def disjointRefinementValue (f a : V) : V :=
  diff (value f a) (sUnion (previousIntersections f a))

private theorem refinement_subset (f a : V) : disjointRefinementValue f a ⊆ˢ value f a :=
  fun _ hx => (mem_diff.mp hx).1

private theorem refinement_positive {I S W f a : V}
    (hI : IsCountablyCompleteIdealOn I S) (hW : IsIdealAntichain I S W)
    (hf : IsInjectionFrom f (hartogs (omega : V)) W)
    (ha : a ∈ˢ hartogs (omega : V)) : ¬ disjointRefinementValue f a ∈ˢ I := by
  have haOrd := hartogs_ordinal (omega : V)
  have hv := function_value_mem hf.1 ha
  have hprev : previousIntersections f a ⊆ˢ I := by
    intro X hX
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hX
    have hb' := haOrd.transitive a b ha hb
    have hne : value f a ≠ value f b := by
      intro he
      exact (haOrd.mem ha).not_mem_self ((hf.value_injective ha hb' he).symm ▸ hb)
    exact hW.2.2 _ hv _ (function_value_mem hf.1 hb') hne
  have hcount : AtMostCountable a := atMostCountable_iff_cardinalLE_omega.mpr
    (mem_hartogs_iff.mp ha).2
  have hremoved : sUnion (previousIntersections f a) ∈ˢ I :=
    hI.countable_union_mem hprev (atMostCountable_image hcount _)
  intro hkept
  have hunion := hI.union_mem hkept hremoved
  apply hW.2.1 _ hv
  apply hI.downwards hunion
  intro x hx
  by_cases hxremoved : x ∈ˢ sUnion (previousIntersections f a)
  · exact mem_binUnion.mpr (Or.inr hxremoved)
  · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hx, hxremoved⟩))

private theorem refinement_disjoint_of_mem {f a b : V} (hab : a ∈ˢ b) :
    DisjointSets (disjointRefinementValue f a) (disjointRefinementValue f b) := by
  intro x hx hx'
  exact (mem_diff.mp hx').2 (mem_sUnion.mpr
    ⟨inter (value f b) (value f a), mem_image.mpr ⟨a, hab, rfl⟩,
      mem_inter.mpr ⟨refinement_subset f b x hx', refinement_subset f a x hx⟩⟩)

/-- **Source:** Jech, Chapter 10, equation (10.8), p.128, and Chapter 7, quotient chain conditions, p.84.
**Statement:** A literally sigma-saturated ideal has the countable ideal chain condition.
**Proof:** Disjointly refine an omega-one-sized subfamily by removing at each stage its intersections with earlier members.
**Formalization:** Constructs the actual image family of positive differences. Choice selects the original subfamily, and countable ideal completeness keeps the removed parts small. -/
theorem IsSigmaSaturatedSetIdealOn.idealChainCondition (hAC : AxiomOfChoice V)
    {I S : V} (hI : IsSigmaSaturatedSetIdealOn I S) : HasCountableIdealChainCondition I S := by
  refine ⟨hI.toIsIdealOn, ?_⟩
  intro W hW
  apply Classical.byContradiction
  intro hcount
  obtain ⟨Z, hZW, he⟩ := uncountable_has_omegaOne_subfamily hAC
    (uncountable_iff_not_atMostCountable.mpr hcount)
  obtain ⟨f, hf⟩ := he.symm
  have hf' : IsInjectionFrom f (hartogs (omega : V)) W :=
    ⟨⟨hf.1.1, hf.1.2.1, Subset.trans hf.1.2.2 hZW⟩, hf.2.1⟩
  let U := image (disjointRefinementValue f) (hartogs (omega : V))
  have hpositive : ∀ a, a ∈ˢ hartogs (omega : V) → ¬ disjointRefinementValue f a ∈ˢ I :=
    fun _ ha => refinement_positive hI.toIsCountablyCompleteIdealOn hW hf' ha
  have hdisjoint : ∀ a b, a ∈ˢ hartogs (omega : V) → b ∈ˢ hartogs (omega : V) → a ≠ b →
      DisjointSets (disjointRefinementValue f a) (disjointRefinementValue f b) := by
    intro a b ha hb hne
    rcases ((hartogs_ordinal (omega : V)).mem ha).trichotomy ((hartogs_ordinal (omega : V)).mem hb) with hab | he | hba
    · exact refinement_disjoint_of_mem hab
    · exact (hne he).elim
    · exact fun x hx hy => refinement_disjoint_of_mem hba x hy hx
  have hU : AtMostCountable U := by
    apply hI.disjoint_countable
    · intro X hX
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hX
      exact mem_power.mpr (Subset.trans (refinement_subset f a)
        (mem_power.mp (hW.1 _ (function_value_mem hf'.1 ha))))
    · intro X hX
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hX
      exact hpositive a ha
    · intro X hX Y hY hne
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hX
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hY
      exact hdisjoint a b ha hb (fun he => hne (congrArg (disjointRefinementValue f) he))
  have hinj : ∀ a b, a ∈ˢ hartogs (omega : V) → b ∈ˢ hartogs (omega : V) →
      disjointRefinementValue f a = disjointRefinementValue f b → a = b := by
    intro a b ha hb he
    apply Classical.byContradiction
    intro hne
    apply hpositive a ha
    have hz : disjointRefinementValue f a = empty := by
      apply ext
      intro x
      exact ⟨fun hx => (hdisjoint a b ha hb hne x hx (he ▸ hx)).elim,
        fun hx => (not_mem_empty x hx).elim⟩
    exact hz ▸ hI.empty_mem
  exact hartogs_not_cardinalLE (omega : V) (CardinalLE.trans ⟨_, graph_isInjectionFrom (fun a ha => mem_image.mpr ⟨a, ha, rfl⟩) hinj⟩ hU.cardinalLE)

/-- **Source:** Jech, Chapter 10, equation (10.8), p.128, and Chapter 7, quotient chain conditions, p.84.
**Statement:** For a proper countably complete ideal containing every singleton, (10.8) is equivalent to the countable chain condition of the Boolean quotient.
**Proof:** Use disjoint refinement in one direction. In the other direction, literal disjointness makes every intersection empty and hence a member of the ideal.
**Formalization:** The quotient is the existing internal Boolean algebra of classes. The hypothesis of Choice is explicit. -/
theorem sigmaSaturatedSetIdealOn_iff_quotient_ccc (hAC : AxiomOfChoice V) {I S : V}
    (hI : IsCountablyCompleteIdealOn I S) (hs : ∀ x, x ∈ˢ S → sing x ∈ˢ I) :
    IsSigmaSaturatedSetIdealOn I S ↔ HasCountableBooleanChainCondition hI.quotientAlgebra := by
  refine ⟨fun h => (h.idealChainCondition hAC).quotient hAC, ?_⟩
  intro hQ
  refine ⟨hI, hs, ?_⟩
  intro W hW hp hd
  exact (hI.toIsIdealOn.countableChainCondition_of_quotient hQ).countable W
    ⟨hW, hp, fun A hA B hB hne =>
      (disjoint_iff_inter_empty.mp (hd A hA B hB hne)).symm ▸ hI.empty_mem⟩

end Jech.Chapter10
