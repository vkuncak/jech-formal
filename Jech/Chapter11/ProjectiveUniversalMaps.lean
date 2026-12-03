import Jech.Chapter11.BaireProductBridge
import Jech.Chapter11.ProjectivePreimages

/-!
# Coding an existential witness while retaining the parameter

The universal projective construction needs three Baire points with
different jobs. The point $x$ is tested for membership, $y$ chooses a
set from a universal family, and $a$ witnesses the projection. Let
$h:\mathcal N^2\to\mathcal N$ be the verified interleaving
homeomorphism. The coordinate map is

$$((x,y),a)\longmapsto (h(x,a),y).$$

For a supplied set $U\subseteq\mathcal N^2$, define its next
universal candidate by

$$ (x,y)\in U^+\quad\Longleftrightarrow\quad
\exists a\in\mathcal N\; (h(x,a),y)\notin U. $$

This is the literal formula (11.13). First take the inverse image of
the complement of $U$ under the coordinate map; then project out $a$.
The resulting set is an internal subset of Baire square.

Here is the reason the formula encodes the intended projection. If
$B\subseteq\mathcal N^2$ is a witness relation, let
$C=\mathcal N\setminus h(B)$. Suppose the $y$-section of $U$ is
$C$. Then $(h(x,a),y)\notin U$ says that $h(x,a)$ belongs to
$h(B)$, which is equivalent to $(x,a)\in B$ because $h$ is
injective. Thus the $y$-section of $U^+$ is precisely the projection
of $B$. The following checked identity isolates this coding argument
from the descriptive-level calculation.

<details class="proof" markdown="1">
<summary>Proof of the coordinate and section identities</summary>

Every coordinate of the displayed map is a composition of product
projections and the interleaving homeomorphism, so the map is
continuous. Evaluate its graph at an actual triple to obtain the
membership formula for $U^+$. For the section identity, a point of the
projection supplies its existing witness $a$; its image lies in
$h(B)$, hence outside the coded complement section. Conversely, a
witness for the new section puts $h(x,a)$ outside that complement.
It therefore belongs to $h(B)$, and injectivity of the actual graph
recovers membership of $(x,a)$ in $B$. No family of witnesses is
selected in either direction.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

private theorem projective_coordinate_graph_eq {A B f : V} (hf : IsFunctionFrom f A B)
    (F : V → V) (hF : ∀ x, x ∈ˢ A → F x = value f x) : graph A F = f := by
  apply function_ext (graph_isFunction A F) hf.1 ((dom_graph A F).trans hf.2.1.symm)
  intro x hx
  have hxA := dom_graph A F ▸ hx
  rw [value_graph_on A F hxA]
  exact hF x hxA

/-- **Source:** Jech, the coordinate change in equation (11.13), p.145.
**Definition:** Pair the tested point with its witness, interleave them, and retain the set parameter.
**Rationale:** Separates the existential witness from the parameter coding a section.
**Formalization:** The graph has the actual nested-product domain of three Baire points. -/
noncomputable def projectiveWitnessMap : V :=
  graph (prod (prod baireSpace baireSpace) baireSpace)
    (fun p => kpair (value baireInterleaveMap (kpair (pairFirst (pairFirst p)) (pairSecond p)))
      (pairSecond (pairFirst p)))

/-- **Source:** Jech, carrier checks for equation (11.13), p.145.
**Statement:** The coordinate witness map is a function from Baire triples to Baire square.
**Proof:** Its interleaved pair and unchanged parameter both belong to Baire space.
**Formalization:** Includes the exact graph domain and range bound. -/
theorem projectiveWitnessMap_function :
    IsFunctionFrom (projectiveWitnessMap : V)
      (prod (prod baireSpace baireSpace) baireSpace) (prod baireSpace baireSpace) := by
  apply graph_isFunctionFrom
  intro p hp
  have hh := prod_coordinates hp
  have hxy := prod_coordinates hh.1
  exact kpair_mem_prod.mpr ⟨function_value_mem baireInterleave_product_homeomorphism.1.1
    (kpair_mem_prod.mpr ⟨hxy.1, hh.2.1⟩), hxy.2.1⟩

/-- **Source:** Jech, exact tuple formula in equation (11.13), p.145.
**Statement:** The witness graph evaluates a triple by interleaving its first and third coordinates.
**Proof:** Evaluate the graph and simplify the nested ordered pairs.
**Formalization:** All three Baire membership hypotheses are explicit. -/
theorem value_projectiveWitnessMap {x y a : V}
    (hx : x ∈ˢ (baireSpace : V)) (hy : y ∈ˢ (baireSpace : V))
    (ha : a ∈ˢ (baireSpace : V)) :
    value (projectiveWitnessMap : V) (kpair (kpair x y) a) =
      kpair (value baireInterleaveMap (kpair x a)) y := by
  rw [projectiveWitnessMap, value_graph_on _ _
    (kpair_mem_prod.mpr ⟨kpair_mem_prod.mpr ⟨hx, hy⟩, ha⟩)]
  simp only [pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, continuity of the coordinate change in Lemma 11.8, p.145.
**Statement:** The actual witness graph is continuous for the nested rectangle product topologies.
**Proof:** Its coordinates are compositions of the first and second projections and interleaving.
**Formalization:** Explicitly proves the coordinate-graph identities used by product continuity. -/
theorem projectiveWitnessMap_continuous :
    IsContinuousFrom (projectiveWitnessMap : V)
      (prod (prod baireSpace baireSpace) baireSpace)
      (productTopology
        (productTopology baireTopology baireSpace baireTopology baireSpace)
        (prod baireSpace baireSpace) baireTopology baireSpace)
      (prod baireSpace baireSpace)
      (productTopology baireTopology baireSpace baireTopology baireSpace) := by
  let N : V := baireSpace
  let P := prod N N
  let D := prod P N
  let T : V := productTopology baireTopology N baireTopology N
  let R : V := productTopology T P baireTopology N
  have hT : IsTopologyOn T P := productTopology_isTopology baire_isTopology baire_isTopology
  have hR : IsTopologyOn R D := productTopology_isTopology hT baire_isTopology
  have hfirst := (firstProjection_continuous baire_isTopology baire_isTopology).comp
    (firstProjection_continuous hT baire_isTopology)
  have hlast := secondProjection_continuous hT baire_isTopology
  have hmiddle := (secondProjection_continuous baire_isTopology baire_isTopology).comp
    (firstProjection_continuous hT baire_isTopology)
  let q := graph D (fun p => kpair (pairFirst (pairFirst p)) (pairSecond p))
  have hq : IsFunctionFrom q D P := graph_isFunctionFrom (fun p hp =>
    kpair_mem_prod.mpr ⟨(prod_coordinates (prod_coordinates hp).1).1,
      (prod_coordinates hp).2.1⟩)
  have hqc : IsContinuousFrom q D R P T := by
    apply continuous_product_of_coordinates hR hq
    · have he : graph D (fun p => pairFirst (value q p)) =
          compose (firstProjection N N) (firstProjection P N) := by
        apply projective_coordinate_graph_eq hfirst.1
        intro p hp
        dsimp only [q]
        rw [value_graph_on _ _ hp, pairFirst_kpair,
          value_compose_from (firstProjection_function N N) (firstProjection_function P N) hp,
          firstProjection, firstProjection, value_graph_on _ _ hp,
          value_graph_on _ _ (prod_coordinates hp).1]
      exact he.symm ▸ hfirst
    · have he : graph D (fun p => pairSecond (value q p)) = secondProjection P N := by
        apply projective_coordinate_graph_eq hlast.1
        intro p hp
        dsimp only [q]
        rw [value_graph_on _ _ hp, pairSecond_kpair, secondProjection,
          value_graph_on _ _ hp]
      exact he.symm ▸ hlast
  have hcode := baireInterleave_product_homeomorphism.2.1.comp hqc
  apply continuous_product_of_coordinates hR projectiveWitnessMap_function
  · have he : graph D (fun p => pairFirst (value (projectiveWitnessMap : V) p)) =
        compose baireInterleaveMap q := by
      apply projective_coordinate_graph_eq hcode.1
      intro p hp
      rw [projectiveWitnessMap, value_graph_on _ _ hp, pairFirst_kpair,
        value_compose_from baireInterleave_product_homeomorphism.1.1 hq hp]
      dsimp only [q]
      rw [value_graph_on _ _ hp]
    exact he.symm ▸ hcode
  · have he : graph D (fun p => pairSecond (value (projectiveWitnessMap : V) p)) =
        compose (secondProjection N N) (firstProjection P N) := by
      apply projective_coordinate_graph_eq hmiddle.1
      intro p hp
      rw [projectiveWitnessMap, value_graph_on _ _ hp, pairSecond_kpair,
        value_compose_from (secondProjection_function N N) (firstProjection_function P N) hp,
        firstProjection, value_graph_on _ _ hp, secondProjection,
        value_graph_on _ _ (prod_coordinates hp).1]
    exact he.symm ▸ hmiddle

/-- **Source:** Jech, equation (11.13), p.145.
**Definition:** Project the inverse image of the preceding universal set's complement under the witness map.
**Rationale:** One operation changes a universal open or projective family into its next Sigma family.
**Formalization:** Uses an actual complement, inverse-image set, and first projection. -/
noncomputable def projectiveUniversalStep (U : V) : V :=
  firstProjectionSet (prod baireSpace baireSpace) baireSpace
    (inverseImage projectiveWitnessMap (diff (prod baireSpace baireSpace) U))

/-- **Source:** Jech, the literal membership equivalence in equation (11.13), p.145.
**Statement:** A pair lies in the next universal candidate exactly when some Baire witness fails the preceding test.
**Proof:** Expand projection and inverse-image membership and evaluate the triple graph.
**Formalization:** Retains both point and parameter carrier bounds. -/
theorem mem_projectiveUniversalStep {U x y : V} :
    kpair x y ∈ˢ projectiveUniversalStep U ↔
      x ∈ˢ (baireSpace : V) ∧ y ∈ˢ (baireSpace : V) ∧
        ∃ a, a ∈ˢ (baireSpace : V) ∧ ¬ kpair (value baireInterleaveMap (kpair x a)) y ∈ˢ U := by
  constructor
  · intro hp
    obtain ⟨hxy, a, ha, hp⟩ := mem_firstProjectionSet.mp hp
    have hcoords := kpair_mem_prod.mp hxy
    have hv := ((preimage_mem_iff projectiveWitnessMap_function).mp hp).2
    rw [value_projectiveWitnessMap hcoords.1 hcoords.2 ha] at hv
    exact ⟨hcoords.1, hcoords.2, a, ha, (mem_diff.mp hv).2⟩
  · rintro ⟨hx, hy, a, ha, hnot⟩
    refine mem_firstProjectionSet.mpr ⟨kpair_mem_prod.mpr ⟨hx, hy⟩, a, ha,
      (preimage_mem_iff projectiveWitnessMap_function).mpr ⟨?_, ?_⟩⟩
    · exact kpair_mem_prod.mpr ⟨kpair_mem_prod.mpr ⟨hx, hy⟩, ha⟩
    · rw [value_projectiveWitnessMap hx hy ha]
      exact mem_diff.mpr ⟨kpair_mem_prod.mpr
        ⟨function_value_mem baireInterleave_product_homeomorphism.1.1
          (kpair_mem_prod.mpr ⟨hx, ha⟩), hy⟩, hnot⟩

/-- **Source:** Jech, equations (11.13)–(11.14), p.145.
**Statement:** Coding the complement of a relation's interleaved image makes the next section equal its projection.
**Proof:** Membership in the coded complement is negated, and interleaving injectivity recovers the original relation.
**Formalization:** The arbitrary relation is an actual subset of Baire square; no descriptive hypothesis is hidden. -/
theorem projectiveUniversalStep_section {U B y : V}
    (hB : B ⊆ˢ prod (baireSpace : V) baireSpace) (hy : y ∈ˢ (baireSpace : V))
    (hcode : diff baireSpace (image (value baireInterleaveMap) B) =
      horizontalSection baireSpace U y) :
    firstProjectionSet baireSpace baireSpace B =
      horizontalSection baireSpace (projectiveUniversalStep U) y := by
  classical
  have hh := baireInterleave_product_homeomorphism (V := V)
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxN, a, ha, hxa⟩ := mem_firstProjectionSet.mp hx
    refine mem_horizontalSection.mpr ⟨hxN,
      mem_projectiveUniversalStep.mpr ⟨hxN, hy, a, ha, ?_⟩⟩
    intro htest
    have hvN := function_value_mem hh.1.1 (kpair_mem_prod.mpr ⟨hxN, ha⟩)
    have hc : value baireInterleaveMap (kpair x a) ∈ˢ
        diff baireSpace (image (value baireInterleaveMap) B) :=
      hcode.symm ▸ mem_horizontalSection.mpr ⟨hvN, htest⟩
    exact (mem_diff.mp hc).2 (mem_image.mpr ⟨kpair x a, hxa, rfl⟩)
  · intro hx
    obtain ⟨_, hp⟩ := mem_horizontalSection.mp hx
    obtain ⟨hxN, _, a, ha, hnot⟩ := mem_projectiveUniversalStep.mp hp
    have hxaN := kpair_mem_prod.mpr ⟨hxN, ha⟩
    have hvN := function_value_mem hh.1.1 hxaN
    have hvI : value baireInterleaveMap (kpair x a) ∈ˢ image (value baireInterleaveMap) B := by
      apply Classical.byContradiction
      intro hn
      have hc : value baireInterleaveMap (kpair x a) ∈ˢ horizontalSection baireSpace U y :=
        hcode ▸ mem_diff.mpr ⟨hvN, hn⟩
      exact hnot (mem_horizontalSection.mp hc).2
    have hpre := (preimage_mem_iff hh.1.1).mpr ⟨hxaN, hvI⟩
    rw [injection_preimage_image ⟨hh.1.1, hh.1.2.1⟩ hB] at hpre
    exact mem_firstProjectionSet.mpr ⟨hxN, a, ha, hpre⟩

end Jech.Chapter11
