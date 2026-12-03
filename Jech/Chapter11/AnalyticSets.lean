import Jech.Chapter11.ProductMaps

/-!
# Analytic sets and closed projection witnesses

## Definition 11.4 — continuous Baire images

An **analytic** subset of a Polish space is a continuous image of
Baire space, with the empty set included as well. Including the
empty set makes the definition agree with the projection and closure
theorems that follow. It is a necessary boundary convention: Baire
space is nonempty, so no function from it can have empty range.
For every nonempty analytic set, the definition is exactly the
source's continuous-image formulation.

Continuous images allow a point to have many descriptions. A Borel
description uses countable Boolean operations; an analytic description
instead asks whether there exists a Baire parameter producing the
point. This existential interpretation becomes especially clear
when the description is written as a projection.

## Definition 11.5 — projection

For $C\subseteq X\times Y$, its projection onto $X$ is

$$\{x\in X:\text{there is }y\in Y\text{ with }(x,y)\in C\}.$$

The second coordinate is a membership witness. Projecting a closed
set may produce a set which is not closed, because the witnesses
need not remain in a bounded or compact part of their space.
Nevertheless, for Polish spaces, projection of a closed subset of
$X\times\mathcal N$ gives exactly the analytic subsets of $X$.

<details class="proof" markdown="1">
<summary>Proof of the continuous-image and closed-projection equivalence</summary>

Every nonempty closed subspace of a Polish space is Polish, so
Lemma 11.1 parametrizes it continuously by Baire space. It follows
that closed sets are analytic, including the empty case by convention.
An analytic set remains analytic under a continuous map: compose
its Baire parametrization with that map, restricting the target of
the parametrization to its actual range when necessary.

If $A=f(\mathcal N)$, the set $\{(f(y),y):y\in\mathcal N\}$
is the reversed graph of $f$. A continuous graph with Hausdorff
target is closed, and swapping its coordinates preserves closedness.
Its first projection is exactly $A$. Conversely, a closed subset of
$X\times\mathcal N$ is analytic because that product is Polish;
its continuous first-coordinate projection is therefore analytic.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Definition 11.4, p.142, with the empty-set boundary made explicit.
**Definition:** An analytic set is the empty subset or the exact range of
an actual continuous Baire map into the ambient carrier.
**Rationale:** The empty convention is required by the later closed-set and projection claims.
**Formalization:** Continuous maps, ranges, and the ambient subset are internal sets;
Polish hypotheses are imposed on the theorems that require them. -/
def IsAnalytic (T X A : V) : Prop :=
  A ⊆ˢ X ∧ (A = empty ∨ ∃ f,
    IsContinuousFrom f baireSpace baireTopology X T ∧ ran f = A)

/-- **Source:** Jech, the analytic pointclass in Definition 11.4, p.142.
**Definition:** The actual family of analytic subsets of an ambient space.
**Rationale:** Later operations and the projective hierarchy quantify over this pointclass as a set.
**Formalization:** Separation from the actual power set bounds every member. -/
noncomputable def analyticSets (T X : V) : V := sep (power X) (IsAnalytic T X)

/-- **Source:** Jech, analytic pointclass membership, p.142.
**Statement:** Membership in the analytic family is exactly the analytic predicate.
**Proof:** Its explicit carrier inclusion supplies the power-set bound in Separation.
**Formalization:** Bridges the actual family and its readable property. -/
theorem mem_analyticSets {T X A : V} : A ∈ˢ analyticSets T X ↔ IsAnalytic T X A :=
  ⟨fun h => (mem_sep.mp h).2, fun h => mem_sep.mpr ⟨mem_power.mpr h.1, h⟩⟩

/-- **Source:** Jech, the empty case implicit in the analytic closure claims, pp.142–143.
**Statement:** The empty subset is analytic in every ambient space.
**Proof:** Use the explicit empty branch of the definition.
**Formalization:** Does not assert a nonexistent surjection from Baire space onto the empty set. -/
theorem analytic_empty (T X : V) : IsAnalytic T X empty :=
  ⟨empty_subset X, Or.inl rfl⟩

/-- **Source:** Jech, Definition 11.4 for nonempty sets, p.142.
**Statement:** A nonempty set is analytic exactly when it is the range of a continuous Baire map.
**Proof:** Exclude the empty branch; the range equality supplies the ambient carrier bound conversely.
**Formalization:** States the exact source definition at the boundary where it is literally valid. -/
theorem analytic_nonempty_iff {T X A : V} (hne : A ≠ empty) :
    IsAnalytic T X A ↔ ∃ f,
      IsContinuousFrom f baireSpace baireTopology X T ∧ ran f = A := by
  constructor
  · intro hA
    exact hA.2.elim (fun he => (hne he).elim) id
  · rintro ⟨f, hf, hr⟩
    exact ⟨hr ▸ hf.1.2.2, Or.inr ⟨f, hf, hr⟩⟩

/-- **Source:** Jech, continuous Baire images in Definition 11.4, p.142.
**Statement:** The exact range of a continuous Baire map is analytic.
**Proof:** The same internal graph is its witnessing parametrization.
**Formalization:** Retains exact range equality instead of only a covering image. -/
theorem analytic_of_baire_image {T X f : V}
    (hf : IsContinuousFrom f baireSpace baireTopology X T) : IsAnalytic T X (ran f) :=
  ⟨hf.1.2.2, Or.inr ⟨f, hf, rfl⟩⟩

/-- **Source:** Jech, the nonempty boundary of Definition 11.4, p.142.
**Statement:** The range of an actual Baire function is nonempty.
**Proof:** Evaluate it at the constant-zero Baire point.
**Formalization:** Verifies the reason for treating the empty analytic set separately. -/
theorem baire_function_range_nonempty {X f : V} (hf : IsFunctionFrom f baireSpace X) :
    ran f ≠ empty := by
  have hz : graph omega (fun _ : V => empty) ∈ˢ (baireSpace : V) :=
    mem_baireSpace.mpr (graph_isFunctionFrom (fun _ _ => empty_mem_omega))
  exact ne_empty_of_mem (value_mem_ran hf.1 (hf.2.1.symm ▸ hz))

/-- **Source:** Jech, closed sets are analytic in the proof of Lemma 11.6, p.142.
**Statement:** Every closed subset of a Polish space is analytic.
**Proof:** A nonempty closed subspace is Polish and has a continuous Baire
surjection; include its inherited topology into the ambient topology.
**Formalization:** Includes the empty closed subset without a surjection claim. -/
theorem closed_analytic {T X A : V} (hP : IsPolishSpace T X) (hA : IsClosed T X A) :
    IsAnalytic T X A := by
  classical
  by_cases he : A = empty
  · exact he.symm ▸ analytic_empty T X
  obtain ⟨f, hf, hc⟩ := lemma_11_1 (polish_closed_subspace hP hA) he
  exact ⟨hA.1, Or.inr ⟨f, hc.toAmbient hA.1, hf.2⟩⟩

/-- **Source:** Jech, composition of analytic parametrizations, p.142.
**Statement:** The range of a composite is the image of the inner range under the outer values.
**Proof:** Composite evaluation gives one direction; each inner range pair
supplies the source witness for the other.
**Formalization:** Equality of actual relation ranges and Replacement images. -/
theorem ran_compose_eq_image {f g X Y Z : V} (hf : IsFunctionFrom f X Y)
    (hg : IsFunctionFrom g Y Z) : ran (compose g f) = image (value g) (ran f) := by
  have hc := compose_isFunctionFrom hg hf
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨x, hxz⟩ := mem_ran.mp hz
    have hx : x ∈ˢ X := hc.2.1 ▸ mem_dom.mpr ⟨z, hxz⟩
    have he := value_eq_of_pair hc.1 hxz
    rw [value_compose_from hg hf hx] at he
    exact mem_image.mpr ⟨value f x, value_mem_ran hf.1 (hf.2.1.symm ▸ hx), he.symm⟩
  · intro hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨x, hxy⟩ := mem_ran.mp hy
    have hx : x ∈ˢ X := hf.2.1 ▸ mem_dom.mpr ⟨y, hxy⟩
    have hp := value_mem_ran hc.1 (hc.2.1.symm ▸ hx)
    rw [value_compose_from hg hf hx, value_eq_of_pair hf.1 hxy] at hp
    exact hp

/-- **Source:** Jech, continuous images of analytic sets in Lemma 11.6, p.142.
**Statement:** A continuous function on an analytic subspace has analytic range.
**Proof:** Retarget the Baire parametrization to its exact range with the
subspace topology and compose; handle an empty domain directly.
**Formalization:** The function need only be defined on the actual analytic subspace. -/
theorem analytic_continuous_subspace_image {T X A S Y f : V}
    (hA : IsAnalytic T X A) (hf : IsContinuousFrom f A (subspaceTopology T A) Y S) :
    IsAnalytic S Y (ran f) := by
  rcases hA.2 with he | ⟨g, hg, hr⟩
  · have hzero : ran f = empty := by
      apply eq_empty
      intro y hy
      obtain ⟨x, hxy⟩ := mem_ran.mp hy
      exact not_mem_empty x (he ▸ hf.1.2.1 ▸ mem_dom.mpr ⟨y, hxy⟩)
    rw [hzero]
    exact analytic_empty S Y
  · have hgA : IsContinuousFrom g baireSpace baireTopology A (subspaceTopology T A) :=
      hr ▸ hg.toRange
    have hc := analytic_of_baire_image (hf.comp hgA)
    have he : ran (compose f g) = ran f := by
      rw [ran_compose_eq_image hgA.1 hf.1, hr, image_values_eq_range hf.1]
    exact he ▸ hc

/-- **Source:** Jech, closure of analytic sets under continuous images, p.142.
**Statement:** The image of an analytic subset under a continuous ambient map is analytic.
**Proof:** Restrict the continuous graph to the subset and apply the preceding image theorem.
**Formalization:** Uses the proved equality of the restricted range with the actual image. -/
theorem analytic_continuous_image {T X S Y A f : V}
    (hA : IsAnalytic T X A) (hf : IsContinuousFrom f X T Y S) :
    IsAnalytic S Y (image (value f) A) := by
  have h := analytic_continuous_subspace_image hA (continuous_restrict_domain hf hA.1)
  rwa [ran_restrict_eq_image hf.1 hA.1] at h

/-- **Source:** Jech, Definition 11.5, p.142.
**Definition:** Project an actual product subset by existentially quantifying its second coordinate.
**Rationale:** The auxiliary coordinate records a membership witness.
**Formalization:** Separation on the first carrier retains all ambient bounds. -/
noncomputable def firstProjectionSet (X Y C : V) : V :=
  sep X (fun x => ∃ y, y ∈ˢ Y ∧ kpair x y ∈ˢ C)

/-- **Source:** Jech, exact projection membership in Definition 11.5, p.142.
**Statement:** A point is projected exactly when it has a second-carrier witness in the product set.
**Proof:** Unfold Separation.
**Formalization:** Both carrier qualifications are explicit. -/
theorem mem_firstProjectionSet {X Y C x : V} :
    x ∈ˢ firstProjectionSet X Y C ↔ x ∈ˢ X ∧ ∃ y, y ∈ˢ Y ∧ kpair x y ∈ˢ C := mem_sep

/-- **Source:** Jech, projection carrier bound, p.142.
**Statement:** The projection is a subset of its first carrier.
**Proof:** It is obtained by Separation from that carrier.
**Formalization:** Valid even without a product bound on the input set. -/
theorem firstProjectionSet_subset (X Y C : V) : firstProjectionSet X Y C ⊆ˢ X := sep_subset

/-- **Source:** Jech, empty projections in Lemma 11.6, pp.142–143.
**Statement:** The empty set has empty projection.
**Proof:** A projected point would require a pair in the empty set.
**Formalization:** Includes arbitrary and empty factor carriers. -/
theorem firstProjectionSet_empty (X Y : V) : firstProjectionSet X Y empty = empty := by
  apply eq_empty
  intro x hx
  obtain ⟨_, y, _, hp⟩ := mem_firstProjectionSet.mp hx
  exact not_mem_empty _ hp

/-- **Source:** Jech, the continuous projection map in Lemma 11.6, p.142.
**Statement:** A bounded product set's projection equals its image under the actual first-coordinate graph.
**Proof:** Evaluate the graph at each product witness and reverse the membership argument.
**Formalization:** Relates the existential definition to the established continuous map. -/
theorem firstProjectionSet_eq_image {X Y C : V} (hC : C ⊆ˢ prod X Y) :
    firstProjectionSet X Y C = image (value (firstProjection X Y)) C := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxX, y, hy, hxy⟩ := mem_firstProjectionSet.mp hx
    refine mem_image.mpr ⟨kpair x y, hxy, ?_⟩
    rw [firstProjection, value_graph_on _ _ (kpair_mem_prod.mpr ⟨hxX, hy⟩), pairFirst_kpair]
  · intro hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨x, hxX, y, hy, he⟩ := mem_prod.mp (hC p hp)
    rw [he] at hp ⊢
    rw [firstProjection, value_graph_on _ _ (kpair_mem_prod.mpr ⟨hxX, hy⟩), pairFirst_kpair]
    exact mem_firstProjectionSet.mpr ⟨hxX, y, hy, hp⟩

/-- **Source:** Jech, the reversed graph's projection in Lemma 11.6, p.142.
**Statement:** Projecting a reversed function graph onto the image coordinate gives exactly its range.
**Proof:** A reversed pair is an original function pair; its domain and range bounds supply the carriers.
**Formalization:** Does not require the original function to be injective. -/
theorem firstProjectionSet_inverseGraph {X Y f : V} (hf : IsFunctionFrom f Y X) :
    firstProjectionSet X Y (Jech.Chapter01.inverse f) = ran f := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨_, y, _, hxy⟩ := mem_firstProjectionSet.mp hx
    exact mem_ran.mpr ⟨y, kpair_mem_inverse.mp hxy⟩
  · intro hx
    obtain ⟨y, hyx⟩ := mem_ran.mp hx
    exact mem_firstProjectionSet.mpr ⟨hf.2.2 x hx, y,
      hf.2.1 ▸ mem_dom.mpr ⟨x, hyx⟩, kpair_mem_inverse.mpr hyx⟩

/-- **Source:** Jech, analytic projections in Lemma 11.6, p.142.
**Statement:** Projecting an analytic product set gives an analytic subset of the first space.
**Proof:** The projection is its image under a continuous coordinate map.
**Formalization:** Uses the actual bounded product carrier of the analytic set. -/
theorem analytic_projection {T X S Y C : V} (hT : IsTopologyOn T X)
    (hS : IsTopologyOn S Y) (hC : IsAnalytic (productTopology T X S Y) (prod X Y) C) :
    IsAnalytic T X (firstProjectionSet X Y C) := by
  rw [firstProjectionSet_eq_image hC.1]
  exact analytic_continuous_image hC (firstProjection_continuous hT hS)

/-- **Source:** Jech, closed witnesses in Lemma 11.6(iv), p.142.
**Definition:** A closed projection is the exact first projection of a
closed subset of the product with Baire space.
**Rationale:** A closed witness relation will characterize analytic membership.
**Formalization:** The witness is an actual closed internal product subset. -/
def IsClosedProjection (T X A : V) : Prop :=
  ∃ C, IsClosed (productTopology T X baireTopology baireSpace) (prod X baireSpace) C ∧
    A = firstProjectionSet X baireSpace C

/-- **Source:** Jech, closed projections are analytic in Lemma 11.6, p.142.
**Statement:** A closed projection onto a Polish space is analytic.
**Proof:** Its closed witness is analytic in the Polish product, and its first projection is continuous.
**Formalization:** Includes empty closed witnesses and empty ambient spaces. -/
theorem closedProjection_analytic {T X A : V} (hP : IsPolishSpace T X)
    (hA : IsClosedProjection T X A) : IsAnalytic T X A := by
  obtain ⟨C, hC, rfl⟩ := hA
  exact analytic_projection hP.1 baire_isTopology (closed_analytic (polish_product hP baire_polish) hC)

/-- **Source:** Jech, Lemma 11.6(i) iff (iv), p.142.
**Statement:** A subset of a Polish space is analytic exactly when it is a closed projection with Baire witnesses.
**Proof:** For a nonempty analytic image use the actual reversed continuous graph;
for the empty case use the empty closed relation. The converse is the preceding projection theorem.
**Formalization:** Gives both directions with every empty case explicit; the other Borel-image
equivalences will follow after the countable closed-projection operations are proved. -/
theorem analytic_iff_closedProjection {T X A : V} (hP : IsPolishSpace T X) :
    IsAnalytic T X A ↔ IsClosedProjection T X A := by
  constructor
  · intro hA
    rcases hA.2 with he | ⟨f, hf, hr⟩
    · refine ⟨empty, (productTopology_isTopology hP.1 baire_isTopology).closed_empty, ?_⟩
      rw [he, firstProjectionSet_empty]
    · exact ⟨Jech.Chapter01.inverse f,
        continuous_inverseGraph_closed baire_isTopology hP.1 (polish_hausdorff hP) hf,
        hr.symm.trans (firstProjectionSet_inverseGraph hf.1).symm⟩
  · exact closedProjection_analytic hP

end Jech.Chapter11
