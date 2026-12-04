import Jech.Chapter04.OrdinalMetricTopology

/-!
# The ordinal real line is Polish

The principal cuts of the ordinal rationals are dense in the cut
order. They are at most countable because a reduced numerator and
denominator lie in the product of the tagged integers with omega.
The interval description of the native real metric gives the same
topology, and the identity graph witnesses the Polish presentation.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, countability of the rationals, pp. 37–39.
**Statement:** The reduced ordinal rational carrier is at most countable.
**Proof:** It is a subset of the product of the tagged integers and omega, both countable.
**Formalization:** The numerator and denominator are the actual coordinates of a reduced fraction. -/
theorem rationalOrdinalSet_atMostCountable : AtMostCountable (rationalOrdinalSet : V) :=
  atMostCountable_subset (atMostCountable_prod (Or.inr integer_countable) (Or.inr omega_countable)) sep_subset

/-- **Source:** Jech, Chapter 4, dense principal cuts of the reals, pp. 39–40.
**Statement:** The principal cuts of the ordinal rational order form an at most countable set.
**Proof:** Take the image of the at most countable reduced carrier.
**Formalization:** The dense set consists of actual lower cuts. -/
theorem rationalOrdinalPrincipalCuts_atMostCountable :
    AtMostCountable (principalCutImage RationalOrdinalLT (rationalOrdinalSet : V)) :=
  atMostCountable_image rationalOrdinalSet_atMostCountable _

/-- **Source:** Jech, Chapter 4, usual metric topology of the reals, p. 40.
**Statement:** The native generic metric topology at the ordinal real metric equals its specialized topology.
**Proof:** The two Separation definitions use the same ball predicates.
**Formalization:** Both sides are the same internal family of subsets. -/
theorem realOrdinalMetricTopology_eq_ordinalMetricTopology :
    (realOrdinalMetricTopology : V) = ordinalMetricTopology realOrdinalMetric realOrdinalSet := rfl

/-- **Source:** Jech, Chapter 4, separability of the real line, p. 40.
**Statement:** The ordinal real metric topology is separable.
**Proof:** It is the cut order topology, where the at most countable family of principal cuts is order-dense.
**Formalization:** The density witness is the actual image of the ordinal rational carrier. -/
theorem realOrdinalMetric_separable :
    IsSeparable (realOrdinalMetricTopology : V) realOrdinalSet := by
  rw [realOrdinalMetricTopology_eq_orderTopology]
  exact orderTopology_separable
    (dedekindCuts_dense rationalOrdinalDenseOrder rationalOrdinalNoEndpoints)
    (dedekindCuts_noEndpoints rationalOrdinalDenseOrder rationalOrdinalNoEndpoints)
    (principalCutImage_dense rationalOrdinalDenseOrder rationalOrdinalNoEndpoints)
    rationalOrdinalPrincipalCuts_atMostCountable

private theorem ordinal_identity_homeomorphism {T X : V} (hT : IsTopologyOn T X) :
    IsHomeomorphismFrom (identityOrderMap X) X T X T := by
  have hid := identityOrderMap_bijective X
  have hcont {g : V} (hg : IsFunctionFrom g X X)
      (hv : ∀ x, x ∈ˢ X → value g x = x) : IsContinuousFrom g X T X T := by
    refine ⟨hg, ?_⟩
    intro U hU
    have he : inverseImage g U = U := by
      apply ext
      intro x
      constructor
      · intro hx
        obtain ⟨hxX, hval⟩ := (preimage_mem_iff hg).mp hx
        rwa [hv x hxX] at hval
      · intro hx
        have hxX := hT.open_subset hU x hx
        exact (preimage_mem_iff hg).mpr ⟨hxX, (hv x hxX).symm ▸ hx⟩
    exact he.symm ▸ hU
  refine ⟨hid, hcont hid.1 (fun _ hx => value_identityOrderMap hx), ?_⟩
  apply hcont (inverse_isBijectionFrom hid).1
  intro x hx
  have h := bijection_inverse_value hid hx
  rwa [value_identityOrderMap hx] at h

/-- **Source:** Jech, Chapter 4, the real line as a Polish space, p. 44.
**Statement:** The ordinal real line with its native metric topology is Polish.
**Proof:** Use native metric completeness and the countable dense family of principal cuts. The identity is an internal homeomorphism.
**Formalization:** The Polish witness uses the bounded ordinal real metric graph on the original carrier. -/
theorem realOrdinal_polish :
    IsRealOrdinalPolishSpace (realOrdinalMetricTopology : V) realOrdinalSet := by
  have ht : IsTopologyOn (realOrdinalMetricTopology : V) realOrdinalSet := by
    rw [realOrdinalMetricTopology_eq_ordinalMetricTopology]
    exact ordinalMetricTopology_isTopology _ _
  refine ⟨ht, realOrdinalSet, realOrdinalMetric, identityOrderMap realOrdinalSet,
    realOrdinalMetric_complete, ?_, ?_⟩
  · rw [← realOrdinalMetricTopology_eq_ordinalMetricTopology]
    exact realOrdinalMetric_separable
  · rw [← realOrdinalMetricTopology_eq_ordinalMetricTopology]
    exact ordinal_identity_homeomorphism ht

end Jech.Chapter04
