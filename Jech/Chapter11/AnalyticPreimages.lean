import Jech.Chapter11.BorelAnalytic

/-!
# Pulling analytic descriptions back along continuous maps

An analytic membership witness can be kept while the point itself is
changed by a continuous map. Suppose $A\subseteq Y$ is the projection
of a closed relation $C\subseteq Y\times\mathcal N$, and
$f:X\to Y$ is continuous. Then $x\in f^{-1}(A)$ means that some
parameter $a$ satisfies $(f(x),a)\in C$. Thus the new closed relation
is the inverse image of $C$ under $(x,a)\mapsto(f(x),a)$.

This proves continuous inverse-image closure of analytic sets in
Polish spaces. It also explains why we retain the auxiliary witness
as a separate coordinate: inverse images change the observed point,
while the existential witness continues to serve the same purpose.
The proof needs no new selection of witnesses and hence no additional
Choice premise.

<details class="proof" markdown="1">
<summary>Proof of inverse-image closure</summary>

The product of $f$ with the identity of Baire space is continuous.
Its inverse image of the closed witness relation is therefore closed.
The exact projection identity follows in both directions by retaining
the same second coordinate. Apply the already proved equivalence
between analytic sets and closed projections in the two Polish
spaces. The argument includes empty spaces and empty relations.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, continuous inverse images of analytic sets, p.144.
**Statement:** Projection commutes with a coordinate inverse image which
changes the point and leaves the witness unchanged.
**Proof:** In both directions use the same second-coordinate witness and
the exact evaluation of the product graph.
**Formalization:** Equality of actual bounded projection and inverse-image sets. -/
theorem firstProjectionSet_coordinatePreimage {X Y Z f C : V}
    (hf : IsFunctionFrom f X Y) :
    firstProjectionSet X Z
      (inverseImage (coordinateProductMap X Z f (identityOrderMap Z)) C) =
      inverseImage f (firstProjectionSet Y Z C) := by
  have hp := coordinateProductMap_function hf (identityOrderMap_bijective Z).1
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxX, z, hz, hxz⟩ := mem_firstProjectionSet.mp hx
    have hv := ((preimage_mem_iff hp).mp hxz).2
    rw [value_coordinateProductMap hxX hz, value_identityOrderMap hz] at hv
    exact (preimage_mem_iff hf).mpr ⟨hxX,
      mem_firstProjectionSet.mpr ⟨function_value_mem hf hxX, z, hz, hv⟩⟩
  · intro hx
    obtain ⟨hxX, hv⟩ := (preimage_mem_iff hf).mp hx
    obtain ⟨_, z, hz, hvz⟩ := mem_firstProjectionSet.mp hv
    refine mem_firstProjectionSet.mpr ⟨hxX, z, hz, (preimage_mem_iff hp).mpr
      ⟨kpair_mem_prod.mpr ⟨hxX, hz⟩, ?_⟩⟩
    rwa [value_coordinateProductMap hxX hz, value_identityOrderMap hz]

/-- **Source:** Jech, continuous inverse images of closed projections, p.144.
**Statement:** A continuous inverse image of a closed Baire projection has
an actual closed Baire-projection representation.
**Proof:** Pull its witness relation back by the product of the map and
the identity, then use the exact projection identity.
**Formalization:** No choice of pointwise witnesses is made. -/
theorem closedProjection_continuous_preimage {T X S Y f A : V}
    (hT : IsTopologyOn T X) (hf : IsContinuousFrom f X T Y S)
    (hA : IsClosedProjection S Y A) : IsClosedProjection T X (inverseImage f A) := by
  obtain ⟨C, hC, hAC⟩ := hA
  have hp := coordinateProductMap_continuous hT baire_isTopology hf
    (continuous_identityMap baire_isTopology)
  refine ⟨inverseImage (coordinateProductMap X baireSpace f (identityOrderMap baireSpace)) C,
    hp.closed_preimage hC, ?_⟩
  rw [firstProjectionSet_coordinatePreimage hf.1, hAC]

/-- **Source:** Jech, the analytic continuous-inverse-image closure assertion, p.144.
**Statement:** Continuous inverse images of analytic sets between Polish
spaces are analytic.
**Proof:** Convert the target set to a closed projection, pull back its
closed relation, and apply the source-space projection equivalence.
**Formalization:** Both actual Polish carriers and the continuous internal graph are explicit.
**Axiom note:** This closure theorem needs no additional Choice assumption. -/
theorem analytic_continuous_preimage {T X S Y f A : V}
    (hP : IsPolishSpace T X) (hQ : IsPolishSpace S Y)
    (hf : IsContinuousFrom f X T Y S) (hA : IsAnalytic S Y A) :
    IsAnalytic T X (inverseImage f A) :=
  closedProjection_analytic hP (closedProjection_continuous_preimage hP.1 hf
    ((analytic_iff_closedProjection hQ).mp hA))

end Jech.Chapter11
