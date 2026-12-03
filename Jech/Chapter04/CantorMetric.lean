import Jech.Chapter04.BaireMetric
import Jech.Chapter04.CantorSpace

/-!
# Cantor space as a compact Polish space

## Restricting the complete sequence metric

Cantor space consists of the binary infinite sequences inside Baire
space. We retain the same distance: two distinct binary sequences
have distance $2^{-(n+1)}$ when their first disagreement occurs at
coordinate $n$. The metric graph is the restriction of the Baire
metric graph to the square of the binary carrier.

Its dyadic balls are exactly binary prefix cylinders. Thus its metric
topology agrees with the previously constructed Cantor topology.
The binary carrier is closed in Baire space: a sequence that takes
a nonbinary value has a prefix neighborhood disjoint from it.
Closedness retains Cauchy limits, so the restricted metric is
complete. The explicitly constructed countable family of binary
eventually-zero sequences proves separability. In particular, no
general claim that arbitrary subspaces of separable spaces are
separable is needed here.

The earlier binary-branch argument already proves compactness in
the finite-subcover sense. Together these results exhibit Cantor
space as a compact Polish space. This abstract binary sequence
space is the domain used in later Cantor-copy constructions; its
identification with a particular subset of the real line is a
separate homeomorphism theorem.

<details class="proof" markdown="1">
<summary>Proof of compatibility, completeness, and Polishness</summary>

Restriction leaves every distance between binary points unchanged,
so all metric laws follow from the Baire laws. A ball in the restricted
metric is the intersection of the ambient ball with the binary
carrier. Substituting the exact Baire ball identity gives the binary
prefix cylinder, and the metric topology is precisely the previously
proved subspace topology.

A Cauchy sequence in the binary carrier is Cauchy in Baire space.
Its ambient limit remains binary because the carrier is closed.
Hence the restricted metric is complete. The established dense
eventually-zero family supplies separability for this same topology.
The internal identity graph then witnesses the definition of a
Polish space. Finally, topology equality transfers the finite-subcover
compactness theorem without changing its cover or finite-subcover
witnesses.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, Cantor-space and Polish-space examples, pp.42–44.
**Definition:** The Cantor metric is the Baire metric restricted to
the square of the binary sequence carrier.
**Rationale:** Binary sequences use the same first-disagreement scale.
**Formalization:** Restriction produces an actual internal distance graph. -/
noncomputable def cantorMetric : V := restrictedMetric baireMetric cantorSpace

/-- **Source:** Jech, Chapter 4, sequence metrics on Cantor space, pp.42–44.
**Statement:** The restricted distance graph is a metric on Cantor space.
**Proof:** Apply the metric restriction theorem to the binary subcarrier.
**Formalization:** Includes exact square-domain functionality and real-valuedness. -/
theorem cantor_isMetric : IsMetricOn (cantorMetric : V) cantorSpace :=
  restrictedMetric_isMetric baire_isMetric cantor_subset_baire

/-- **Source:** Jech, Chapter 4, first-disagreement distance for binary sequences, pp.42–44.
**Statement:** The distance of two Cantor points is their Baire first-disagreement distance.
**Proof:** Restricted evaluation is unchanged, then evaluate the ambient metric graph.
**Formalization:** The formula includes zero on the diagonal. -/
theorem metricDistance_cantor {f g : V} (hf : f ∈ˢ (cantorSpace : V))
    (hg : g ∈ˢ (cantorSpace : V)) :
    metricDistance cantorMetric f g = baireDistance f g := by
  rw [cantorMetric, metricDistance_restricted baire_isMetric cantor_subset_baire hf hg,
    metricDistance_baire (cantor_subset_baire _ hf) (cantor_subset_baire _ hg)]

/-- **Source:** Jech, Chapter 4, binary cylinder neighborhoods, pp.42–44.
**Statement:** A dyadic Cantor ball equals the binary cylinder determined
by the center's successor-length prefix.
**Proof:** Intersect the ambient Baire ball identity with the binary carrier.
**Formalization:** The radius at n retains exactly the coordinates in n+1. -/
theorem cantorMetric_ball_dyadic {f n : V} (hf : f ∈ˢ (cantorSpace : V))
    (hn : n ∈ˢ (omega : V)) :
    metricBall cantorMetric cantorSpace f (dyadicRadius n) =
      cantorCylinder (bairePrefix f (vsucc n)) := by
  rw [cantorMetric, metricBall_restricted baire_isMetric cantor_subset_baire hf,
    baireMetric_ball_dyadic (cantor_subset_baire _ hf) hn,
    cantorCylinder_eq_inter_baire]

/-- **Source:** Jech, Chapter 4, topology of binary sequence space, pp.42–44.
**Statement:** The Cantor metric induces exactly the finite binary-cylinder topology.
**Proof:** Restricted metric topology is subspace topology, which agrees
with the previously constructed Cantor topology.
**Formalization:** Establishes equality of the actual internal open-set families. -/
theorem cantorMetric_topology :
    metricTopology (cantorMetric : V) cantorSpace = cantorTopology := by
  rw [cantorMetric, restrictedMetric_topology baire_isMetric cantor_subset_baire,
    baireMetric_topology, ← cantorTopology_eq_subspace]

/-- **Source:** Jech, Chapter 4, complete sequence metrics and Cantor space, pp.42–44.
**Statement:** The binary first-disagreement metric is complete.
**Proof:** Cantor space is closed in the complete Baire metric carrier.
**Formalization:** Transfers the actual internal Cauchy sequence and limit
through metric restriction, without choosing a new limit. -/
theorem cantorMetric_complete : IsCompleteMetric (cantorMetric : V) cantorSpace := by
  apply restrictedMetric_complete baireMetric_complete
  rw [baireMetric_topology]
  exact cantor_closed_in_baire

/-- **Source:** Jech, Chapter 4, separability of binary sequence space, pp.42–44.
**Statement:** The Cantor metric is separable.
**Proof:** Transfer the explicit countable dense eventually-zero family
through the topology equality.
**Formalization:** Uses a particular internal dense family, not a general separable-subspace assertion. -/
theorem cantorMetric_separable : IsSeparableMetric (cantorMetric : V) cantorSpace := by
  refine ⟨cantor_isMetric, ?_⟩
  rw [cantorMetric_topology]
  exact cantor_separable

/-- **Source:** Jech, Chapter 4, Definition 4.12 and Cantor-space example, p.44.
**Statement:** Cantor space with its finite-cylinder topology is Polish.
**Proof:** Its specified compatible metric is complete and separable.
**Formalization:** The general internal Polish theorem supplies an identity homeomorphism. -/
theorem cantor_polish : IsPolishSpace (cantorTopology : V) cantorSpace := by
  rw [← cantorMetric_topology]
  exact complete_separable_metric_isPolish cantorMetric_complete cantorMetric_separable.2

/-- **Source:** Jech, Chapter 4, compact Cantor space and Cantor-copy constructions, pp.43–45.
**Statement:** The Cantor metric carrier is compact in its metric topology.
**Proof:** Transfer the proved binary-cylinder finite-subcover theorem
along exact topology equality.
**Formalization:** Quantifies over actual internal open covers and finite subcovers. -/
theorem cantorMetric_compact :
    IsCompactSet (metricTopology (cantorMetric : V) cantorSpace) cantorSpace cantorSpace := by
  rw [cantorMetric_topology]
  exact cantor_compact

end Jech.Chapter04
