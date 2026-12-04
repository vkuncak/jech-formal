import Jech.Chapter11.AnalyticSets
import Jech.Chapter11.BaireUnionParameters

/-!
# Countable operations on closed projections

## Combining existential witnesses

Suppose $A_n$ is the projection of a closed relation
$F_n\subseteq X\times\mathcal N$. Membership in the union asks
for one index and one witness. Membership in the intersection asks
for a witness at every index:

$$x\in\bigcup_n A_n\quad\Longleftrightarrow\quad
  \exists c\ (x,c_{(0)})\in F_{c_{(1)}(0)},$$

$$x\in\bigcap_n A_n\quad\Longleftrightarrow\quad
  \exists c\ \forall n\ (x,c_{(n)})\in F_n.$$

The second equivalence uses Countable Choice to select the sequence
of witnesses for one fixed point. The explicit Baire flattening map
then codes that sequence as a single parameter. For the first
equivalence, only the one supplied component and its witness need
to be coded.

## Why the combined witness relations are closed

For an intersection, each condition is a continuous inverse image
of one closed relation; intersecting these closed sets is closed.
For a union, failure of its displayed condition can be checked
locally. Keep the selected natural index fixed, which is an open
condition on the parameter, and use the open complement of the
selected closed relation after decoding row zero. Their intersection
is an open neighborhood of the failed condition. Thus the whole
complement is open.

<details class="proof" markdown="1">
<summary>Proof of the countable closure statements</summary>

The row-preimage membership calculation proves the intersection
formula directly. A point satisfying every projected condition has
a nonempty bounded set of Baire witnesses at each index; Countable
Choice produces their actual row family. Flattening recovers all
chosen witnesses simultaneously.

For the union, code the selected index and its one witness using
the preceding module. Conversely, any combined parameter supplies
its natural index and row-zero witness. The open-index calculation
proves closedness of this single witness relation even though a
countable union of the original closed relations need not be closed.

Finally, when only the projected sets have been supplied, Countable
Choice selects their closed relations from the actual power set of
$X\times\mathcal N$. Applying the two constructions proves that
closed projections, and therefore analytic subsets of a Polish
space, are closed under both countable operations.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, closed relation for a countable intersection in Lemma 11.6, p.143.
**Definition:** Intersect the row pullbacks of the supplied witness relations.
**Rationale:** A combined parameter must satisfy every component's closed condition.
**Formalization:** The actual range family of an omega graph is intersected relative to the product carrier. -/
noncomputable def closedProjectionIntersection (X F : V) : V :=
  familyInter (prod X baireSpace)
    (ran (graph omega (fun n => inverseImage (parameterRowMap X n) (value F n))))

/-- **Source:** Jech, exact intersection-witness formula in Lemma 11.6, p.143.
**Statement:** A pair lies in the combined relation exactly when every decoded row witnesses its corresponding relation.
**Proof:** Expand the relative family intersection and the row preimages.
**Formalization:** Both product carrier bounds remain explicit. -/
theorem kpair_mem_closedProjectionIntersection {X F x c : V} :
    kpair x c ∈ˢ closedProjectionIntersection X F ↔
      x ∈ˢ X ∧ c ∈ˢ (baireSpace : V) ∧
        ∀ n, n ∈ˢ (omega : V) → kpair x (baireRow c n) ∈ˢ value F n := by
  rw [closedProjectionIntersection, ran_graph_eq_image, mem_familyInter]
  constructor
  · rintro ⟨hp, hall⟩
    obtain ⟨hx, hc⟩ := kpair_mem_prod.mp hp
    refine ⟨hx, hc, ?_⟩
    intro n hn
    exact ((kpair_mem_parameterRow_preimage hn).mp
      (hall _ (mem_image.mpr ⟨n, hn, rfl⟩))).2.2
  · rintro ⟨hx, hc, hall⟩
    refine ⟨kpair_mem_prod.mpr ⟨hx, hc⟩, ?_⟩
    intro B hB
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hB
    exact (kpair_mem_parameterRow_preimage hn).mpr ⟨hx, hc, hall n hn⟩

/-- **Source:** Jech, closedness of the intersection witness relation, p.143.
**Statement:** A natural family of closed relations gives a closed combined intersection relation.
**Proof:** Each row pullback is closed by continuity, and arbitrary relative intersections preserve closedness.
**Formalization:** The family is an actual function into the actual closed-set family. -/
theorem closedProjectionIntersection_closed {T X F : V} (hT : IsTopologyOn T X)
    (hF : IsFunctionFrom F omega
      (closedSets (productTopology T X baireTopology baireSpace) (prod X baireSpace))) :
    IsClosed (productTopology T X baireTopology baireSpace) (prod X baireSpace)
      (closedProjectionIntersection X F) := by
  apply (productTopology_isTopology hT baire_isTopology).closed_familyInter
  intro B hB
  rw [ran_graph_eq_image] at hB
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hB
  exact (parameterRowMap_continuous hT hn).closed_preimage
    (mem_closedSets.mp (function_value_mem hF hn))

/-- **Source:** Jech, countable intersection of projections in Lemma 11.6, p.143.
**Statement:** The combined closed-intersection relation projects exactly
to the relative intersection of the represented sequence.
**Proof:** Read each row in one direction; select one Baire witness at each
index and flatten the resulting row family in the other.
**Formalization:** Exact internal projection equality, with CountableChoice
explicitly used for the pointwise countable witness family. -/
theorem closedProjectionIntersection_projection (hCC : CountableChoice V) {X F A : V}
    (hA : IsFunction A) (hdom : dom A = omega)
    (hrep : ∀ n, n ∈ˢ (omega : V) → value A n = firstProjectionSet X baireSpace (value F n)) :
    firstProjectionSet X baireSpace (closedProjectionIntersection X F) = familyInter X (ran A) := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxX, c, hc, hp⟩ := mem_firstProjectionSet.mp hx
    have hall := (kpair_mem_closedProjectionIntersection.mp hp).2.2
    refine mem_familyInter.mpr ⟨hxX, ?_⟩
    intro B hB
    obtain ⟨n, hnB⟩ := mem_ran.mp hB
    have hn : n ∈ˢ (omega : V) := hdom ▸ mem_dom.mpr ⟨B, hnB⟩
    have hxAn : x ∈ˢ value A n := (hrep n hn).symm ▸
      mem_firstProjectionSet.mpr ⟨hxX, baireRow c n, baireRow_mem hc hn, hall n hn⟩
    exact (value_eq_of_pair hA hnB) ▸ hxAn
  · intro hx
    obtain ⟨hxX, hall⟩ := mem_familyInter.mp hx
    obtain ⟨G, hG, hw⟩ := hCC.select baireSpace
      (fun n y => kpair x y ∈ˢ value F n) (by
        intro n hn
        have hxAn := hall _ (value_mem_ran hA (hdom.symm ▸ hn))
        rw [hrep n hn] at hxAn
        exact (mem_firstProjectionSet.mp hxAn).2)
    refine mem_firstProjectionSet.mpr ⟨hxX, baireCodeRows G, baireCodeRows_mem hG,
      kpair_mem_closedProjectionIntersection.mpr ⟨hxX, baireCodeRows_mem hG, ?_⟩⟩
    intro n hn
    rw [baireRow_code hG]
    exact hw n hn

/-- **Source:** Jech, closed relation for a countable union in Lemma 11.6, p.143.
**Definition:** Use row zero as the witness and row one's zeroth entry as its selected relation index.
**Rationale:** One parameter codes both existential quantifiers in union membership.
**Formalization:** Separation constructs the single actual product relation. -/
noncomputable def closedProjectionUnion (X F : V) : V :=
  sep (prod X baireSpace) (fun p =>
    kpair (pairFirst p) (baireRow (pairSecond p) empty) ∈ˢ value F (baireUnionIndex (pairSecond p)))

/-- **Source:** Jech, exact union-witness formula in Lemma 11.6, p.143.
**Statement:** A pair belongs to the union relation exactly when its selected component accepts its row-zero witness.
**Proof:** Decode the separated product pair.
**Formalization:** Retains the point and Baire parameter bounds. -/
theorem kpair_mem_closedProjectionUnion {X F x c : V} :
    kpair x c ∈ˢ closedProjectionUnion X F ↔
      x ∈ˢ X ∧ c ∈ˢ (baireSpace : V) ∧
        kpair x (baireRow c empty) ∈ˢ value F (baireUnionIndex c) := by
  rw [closedProjectionUnion, mem_sep, kpair_mem_prod, pairFirst_kpair, pairSecond_kpair]
  exact and_assoc

/-- **Source:** Jech, closedness of the union witness relation in Lemma 11.6, p.143.
**Statement:** The selected-index union relation is closed when each original witness relation is closed.
**Proof:** At a missing pair, fix its selected index on an open fibre and
pull back the open complement of that component's relation through row zero.
**Formalization:** Constructs the actual local open neighborhood of each complement point. -/
theorem closedProjectionUnion_closed {T X F : V} (hT : IsTopologyOn T X)
    (hF : IsFunctionFrom F omega
      (closedSets (productTopology T X baireTopology baireSpace) (prod X baireSpace))) :
    IsClosed (productTopology T X baireTopology baireSpace) (prod X baireSpace)
      (closedProjectionUnion X F) := by
  have hprod := productTopology_isTopology hT (baire_isTopology (V := V))
  refine ⟨sep_subset, ?_⟩
  apply hprod.open_of_local
  intro p hp
  obtain ⟨hpX, hpnot⟩ := mem_diff.mp hp
  obtain ⟨x, hx, c, hc, rfl⟩ := mem_prod.mp hpX
  let n := baireUnionIndex c
  have hn : n ∈ˢ (omega : V) := baireUnionIndex_mem hc
  let U := inverseImage (parameterRowMap X empty) (diff (prod X baireSpace) (value F n))
  let W := prod X (baireUnionIndexCell n)
  have hU : U ∈ˢ productTopology T X baireTopology baireSpace :=
    (parameterRowMap_continuous hT empty_mem_omega).2 _
      (mem_closedSets.mp (function_value_mem hF hn)).2
  have hW : W ∈ˢ productTopology T X baireTopology baireSpace :=
    product_rectangle_open hT baire_isTopology hT.whole_mem (baireUnionIndexCell_open hn)
  refine ⟨inter U W, hprod.inter_mem hU hW, ?_, ?_⟩
  · apply mem_inter.mpr
    constructor
    · apply (kpair_mem_parameterRow_preimage empty_mem_omega).mpr
      refine ⟨hx, hc, mem_diff.mpr ⟨kpair_mem_prod.mpr
        ⟨hx, baireRow_mem hc empty_mem_omega⟩, ?_⟩⟩
      intro hpair
      exact hpnot (kpair_mem_closedProjectionUnion.mpr ⟨hx, hc, hpair⟩)
    · exact kpair_mem_prod.mpr ⟨hx, mem_baireUnionIndexCell.mpr ⟨hc, rfl⟩⟩
  · intro q hq
    obtain ⟨hqU, hqW⟩ := mem_inter.mp hq
    obtain ⟨z, hz, d, hd, he⟩ := mem_prod.mp hqW
    rw [he] at hqU ⊢
    obtain ⟨hdN, hdindex⟩ := mem_baireUnionIndexCell.mp hd
    have hpD := ((kpair_mem_parameterRow_preimage empty_mem_omega).mp hqU).2.2
    refine mem_diff.mpr ⟨kpair_mem_prod.mpr ⟨hz, hdN⟩, ?_⟩
    intro hpair
    have hinside := (kpair_mem_closedProjectionUnion.mp hpair).2.2
    rw [hdindex] at hinside
    exact (mem_diff.mp hpD).2 hinside

/-- **Source:** Jech, countable union of projections in Lemma 11.6, p.143.
**Statement:** The selected-index relation projects exactly to the union of the represented sequence.
**Proof:** Extract its index and row-zero witness; conversely encode the
one supplied component and witness using the explicit union parameter.
**Formalization:** This equality for already supplied witness relations needs no CountableChoice premise. -/
theorem closedProjectionUnion_projection {X F A : V} (hA : IsFunction A)
    (hdom : dom A = omega)
    (hrep : ∀ n, n ∈ˢ (omega : V) → value A n = firstProjectionSet X baireSpace (value F n)) :
    firstProjectionSet X baireSpace (closedProjectionUnion X F) = sUnion (ran A) := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxX, c, hc, hp⟩ := mem_firstProjectionSet.mp hx
    have hinside := (kpair_mem_closedProjectionUnion.mp hp).2.2
    have hn := baireUnionIndex_mem hc
    apply (mem_sequenceSup hA).mpr
    refine ⟨baireUnionIndex c, hdom.symm ▸ hn, ?_⟩
    rw [hrep _ hn]
    exact mem_firstProjectionSet.mpr
      ⟨hxX, baireRow c empty, baireRow_mem hc empty_mem_omega, hinside⟩
  · intro hx
    obtain ⟨n, hnD, hxn⟩ := (mem_sequenceSup hA).mp hx
    have hn := hdom ▸ hnD
    rw [hrep n hn] at hxn
    obtain ⟨hxX, a, ha, hxa⟩ := mem_firstProjectionSet.mp hxn
    refine mem_firstProjectionSet.mpr ⟨hxX, baireUnionCode n a, baireUnionCode_mem hn ha,
      kpair_mem_closedProjectionUnion.mpr ⟨hxX, baireUnionCode_mem hn ha, ?_⟩⟩
    rw [baireUnionCode_firstRow hn ha, baireUnionCode_index hn ha]
    exact hxa

/-- **Source:** Jech, closure of closed projections under countable union, pp.142–143.
**Statement:** A natural sequence of closed projections has a closed projection as its union.
**Proof:** Use CountableChoice to select actual closed witness relations,
then apply the explicit selected-index construction and its projection equality.
**Formalization:** The selecting bound is the actual closed-set family of the product. -/
theorem closedProjection_countable_union (hCC : CountableChoice V) {T X A : V}
    (hT : IsTopologyOn T X) (hA : IsFunction A) (hdom : dom A = omega)
    (hclosed : ∀ n, n ∈ˢ (omega : V) → IsClosedProjection T X (value A n)) :
    IsClosedProjection T X (sUnion (ran A)) := by
  obtain ⟨F, hF, hrep⟩ := hCC.select
    (closedSets (productTopology T X baireTopology baireSpace) (prod X baireSpace))
    (fun n C => value A n = firstProjectionSet X baireSpace C) (by
      intro n hn
      obtain ⟨C, hC, he⟩ := hclosed n hn
      exact ⟨C, mem_closedSets.mpr hC, he⟩)
  exact ⟨closedProjectionUnion X F, closedProjectionUnion_closed hT hF,
    (closedProjectionUnion_projection hA hdom hrep).symm⟩

/-- **Source:** Jech, closure of closed projections under countable intersection, pp.142–143.
**Statement:** A natural sequence of closed projections has a closed projection as its relative intersection.
**Proof:** Select the closed relations and combine their row conditions;
CountableChoice also supplies the pointwise sequence of witnesses.
**Formalization:** Both selections are bounded countable selections with the same explicit premise. -/
theorem closedProjection_countable_intersection (hCC : CountableChoice V) {T X A : V}
    (hT : IsTopologyOn T X) (hA : IsFunction A) (hdom : dom A = omega)
    (hclosed : ∀ n, n ∈ˢ (omega : V) → IsClosedProjection T X (value A n)) :
    IsClosedProjection T X (familyInter X (ran A)) := by
  obtain ⟨F, hF, hrep⟩ := hCC.select
    (closedSets (productTopology T X baireTopology baireSpace) (prod X baireSpace))
    (fun n C => value A n = firstProjectionSet X baireSpace C) (by
      intro n hn
      obtain ⟨C, hC, he⟩ := hclosed n hn
      exact ⟨C, mem_closedSets.mpr hC, he⟩)
  exact ⟨closedProjectionIntersection X F, closedProjectionIntersection_closed hT hF,
    (closedProjectionIntersection_projection hCC hA hdom hrep).symm⟩

/-- **Source:** Jech, countable-union closure of analytic sets, pp.142–143.
**Statement:** The union of a natural sequence of analytic subsets of a Polish space is analytic.
**Proof:** Convert each analytic component to a closed projection, combine
the witness relations, and use the closed-projection characterization again.
**Formalization:** The input is an actual function into the actual analytic family. -/
theorem analytic_countable_union (hCC : CountableChoice V) {T X A : V}
    (hP : IsPolishSpace T X) (hA : IsFunctionFrom A omega (analyticSets T X)) :
    IsAnalytic T X (sUnion (ran A)) :=
  closedProjection_analytic hP (closedProjection_countable_union hCC hP.1 hA.1 hA.2.1
    (fun _ hn => (analytic_iff_closedProjection hP).mp
      (mem_analyticSets.mp (function_value_mem hA hn))))

/-- **Source:** Jech, countable-intersection closure of analytic sets, pp.142–143.
**Statement:** The relative intersection of a natural sequence of analytic subsets of a Polish space is analytic.
**Proof:** Use the corresponding countable closed-projection construction.
**Formalization:** Intersections remain relative to the stated Polish carrier. -/
theorem analytic_countable_intersection (hCC : CountableChoice V) {T X A : V}
    (hP : IsPolishSpace T X) (hA : IsFunctionFrom A omega (analyticSets T X)) :
    IsAnalytic T X (familyInter X (ran A)) :=
  closedProjection_analytic hP (closedProjection_countable_intersection hCC hP.1 hA.1 hA.2.1
    (fun _ hn => (analytic_iff_closedProjection hP).mp
      (mem_analyticSets.mp (function_value_mem hA hn))))

end Jech.Chapter11
