import Jech.Chapter04.BaireSpace
import Jech.Chapter02.BoundedGraphs
import Jech.Chapter02.FiniteOrdinalMultiplication
import Jech.Chapter04.Integers

/-!
# Products of Baire space

## Finite observations define the product topology

An infinite sequence is observed one coordinate at a time. A point in
a product of sequence spaces has two coordinate indices: the factor
and the position inside that factor. A basic product neighborhood
specifies finitely many of these natural values. These descriptions
are internal finite sets of pairs, so the neighborhood family and its
generated topology are actual sets.

We first verify this finite-observation construction in a reusable
form. For a carrier $X$, an index set $I$, and observations $E(x,i)$,
the basic neighborhoods impose finitely many equations $E(x,i)=a$,
where $i\in I$ and $a\in\omega$. Inconsistent equations simply give
an empty basic set. The empty collection of equations gives $X$, and
combining two finite collections gives the intersection of their
basic sets.

For Baire space these neighborhoods generate exactly the existing
prefix-cylinder topology. Fixing a finite prefix imposes finitely
many coordinate equations. Conversely, a condition on one coordinate
is open because a sufficiently long prefix preserves that value.

<details class="proof" markdown="1">
<summary>Proof of the finite-observation topology and its continuity criterion</summary>

Finite unions of constraint sets remain finite, giving the basis
intersection axiom. A topology contains all finite-observation basic
sets precisely when it contains each single-coordinate value set:
finite intersections give the forward implication, and a singleton
constraint gives the reverse implication. Arbitrary unions then give
the whole generated topology.

It follows that a map into an observation space is continuous exactly
when the preimage of each single-coordinate value set is open. The
preimage of any finite constraint set is a finite intersection of such
preimages. This criterion will prove continuity of the concrete
coordinate rearrangements in both directions.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, product topologies in Exercise 4.17, p.45.
**Definition:** A coordinate cell prescribes one observed natural value.
**Rationale:** These are the elementary open conditions in a discrete-coordinate product.
**Formalization:** Separation bounds every cell by the actual point carrier. -/
noncomputable def observationCell (X : V) (E : V → V → V) (i a : V) : V :=
  sep X (fun x => E x i = a)

/-- **Source:** Jech, Chapter 4, coordinate conditions for Exercise 4.17, p.45.
**Statement:** Cell membership is carrier membership and the prescribed
observation equation. **Proof:** Expand Separation.
**Formalization:** No values outside the point carrier are constrained. -/
theorem mem_observationCell {X i a x : V} {E : V → V → V} :
    x ∈ˢ observationCell X E i a ↔ x ∈ˢ X ∧ E x i = a := mem_sep

/-- **Source:** Jech, Chapter 4, finite product neighborhoods in Exercise 4.17,
p.45. **Definition:** An observation cylinder imposes every equation
in a finite constraint set. **Rationale:** Finite conjunction is the product-neighborhood rule.
**Formalization:** The definition is a carrier-relative internal intersection. -/
noncomputable def observationCylinder (X : V) (E : V → V → V) (C : V) : V :=
  familyInter X (image (fun p => observationCell X E (pairFirst p) (pairSecond p)) C)

/-- **Source:** Jech, Chapter 4, finite product neighborhoods in Exercise 4.17,
p.45. **Statement:** A point lies in the cylinder exactly when it satisfies
every constraint. **Proof:** Expand the intersection, image, and cell memberships.
**Formalization:** The constraint collection is an actual internal set. -/
theorem mem_observationCylinder {X C x : V} {E : V → V → V} :
    x ∈ˢ observationCylinder X E C ↔
      x ∈ˢ X ∧ ∀ p, p ∈ˢ C → E x (pairFirst p) = pairSecond p := by
  constructor
  · intro hx
    have h := mem_familyInter.mp hx
    exact ⟨h.1, fun p hp => (mem_observationCell.mp
      (h.2 _ (mem_image.mpr ⟨p, hp, rfl⟩))).2⟩
  · rintro ⟨hx, h⟩
    refine mem_familyInter.mpr ⟨hx, ?_⟩
    intro A hA
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hA
    exact mem_observationCell.mpr ⟨hx, h p hp⟩

/-- **Source:** Jech, Chapter 4, product basis for Exercise 4.17, p.45.
**Definition:** The observation basis consists of the cylinders of all
finite constraints in the index-by-natural product.
**Rationale:** This imposes only finitely many discrete-coordinate requirements.
**Formalization:** Replacement over the existing internal finite-subset carrier forms the basis. -/
noncomputable def observationBasis (X I : V) (E : V → V → V) : V :=
  image (observationCylinder X E) (finiteSubsets (prod I omega))

/-- **Source:** Jech, Chapter 4, product basis for Exercise 4.17, p.45.
**Statement:** Finite-observation cylinders satisfy the basis axioms.
**Proof:** Empty constraints cover every point, and union of finite
constraints gives a common refinement of two cylinders.
**Formalization:** Empty and inconsistent cylinders are admitted without affecting the basis laws. -/
theorem observationBasis_family (X I : V) (E : V → V → V) :
    IsBasisFamily (observationBasis X I E) X := by
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨C, _, rfl⟩ := mem_image.mp hU
    exact mem_power.mpr (familyInter_subset _ _)
  · intro x hx
    refine ⟨observationCylinder X E empty,
      mem_image.mpr ⟨empty, mem_finiteSubsets.mpr ⟨empty_subset _, empty_finiteSet⟩, rfl⟩, ?_⟩
    exact mem_observationCylinder.mpr ⟨hx, fun p hp => (not_mem_empty p hp).elim⟩
  · intro U hU W hW x hx
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hU
    obtain ⟨D, hD, rfl⟩ := mem_image.mp hW
    have hc := mem_finiteSubsets.mp hC
    have hd := mem_finiteSubsets.mp hD
    have hxC := mem_observationCylinder.mp (mem_inter.mp hx).1
    have hxD := mem_observationCylinder.mp (mem_inter.mp hx).2
    have hCD : binUnion C D ∈ˢ finiteSubsets (prod I omega) :=
      mem_finiteSubsets.mpr ⟨fun p hp => (mem_binUnion.mp hp).elim (hc.1 p) (hd.1 p),
        finiteSet_binUnion hc.2 hd.2⟩
    refine ⟨observationCylinder X E (binUnion C D), mem_image.mpr ⟨_, hCD, rfl⟩, ?_, ?_⟩
    · exact mem_observationCylinder.mpr ⟨hxC.1,
        fun p hp => (mem_binUnion.mp hp).elim (hxC.2 p) (hxD.2 p)⟩
    · intro y hy
      have hy' := mem_observationCylinder.mp hy
      exact mem_inter.mpr ⟨mem_observationCylinder.mpr ⟨hy'.1,
        fun p hp => hy'.2 p (mem_binUnion.mpr (Or.inl hp))⟩,
        mem_observationCylinder.mpr ⟨hy'.1,
        fun p hp => hy'.2 p (mem_binUnion.mpr (Or.inr hp))⟩⟩

/-- **Source:** Jech, Chapter 4, product topology in Exercise 4.17, p.45.
**Definition:** The observation topology is generated by finite-coordinate conditions.
**Rationale:** It is the least topology permitting all single-coordinate observations.
**Formalization:** The generated topology is an internal bounded family of subsets. -/
noncomputable def observationTopology (X I : V) (E : V → V → V) : V :=
  topologyFromBasis X (observationBasis X I E)

/-- **Source:** Jech, Chapter 4, product topology in Exercise 4.17, p.45.
**Statement:** The observation topology satisfies all topology axioms on its carrier.
**Proof:** Apply basis generation to the verified finite-observation basis.
**Formalization:** No topology axioms are assumed of the coordinate description. -/
theorem observation_isTopology (X I : V) (E : V → V → V) :
    IsTopologyOn (observationTopology X I E) X :=
  topologyFromBasis_isTopology (observationBasis_family X I E)

/-- **Source:** Jech, Chapter 4, finite product neighborhoods in Exercise 4.17,
p.45. **Statement:** The finite-observation cylinders form a basis of their topology.
**Proof:** Apply the basis-generation theorem.
**Formalization:** The basis family is the explicit internal replacement image. -/
theorem observation_isBasis (X I : V) (E : V → V → V) :
    IsBasisOn (observationBasis X I E) (observationTopology X I E) X :=
  basis_topologyFromBasis (observationBasis_family X I E)

/-- **Source:** Jech, Chapter 4, single-coordinate product neighborhoods,
p.45. **Statement:** Every natural-valued coordinate cell is open in
the observation topology.
**Proof:** It is the cylinder of the corresponding singleton constraint.
**Formalization:** Both the index and prescribed value are in their specified carriers. -/
theorem observationCell_open {X I i a : V} {E : V → V → V}
    (hi : i ∈ˢ I) (ha : a ∈ˢ (omega : V)) :
    observationCell X E i a ∈ˢ observationTopology X I E := by
  have he : observationCylinder X E (sing (kpair i a)) = observationCell X E i a := by
    apply ext
    intro x
    constructor
    · intro hx
      have h := mem_observationCylinder.mp hx
      have hv := h.2 (kpair i a) (mem_sing.mpr rfl)
      exact mem_observationCell.mpr ⟨h.1, by simpa only [pairFirst_kpair, pairSecond_kpair] using hv⟩
    · intro hx
      have h := mem_observationCell.mp hx
      refine mem_observationCylinder.mpr ⟨h.1, ?_⟩
      intro p hp
      rw [mem_sing.mp hp, pairFirst_kpair, pairSecond_kpair]
      exact h.2
  rw [← he]
  exact (observation_isBasis X I E).1 _ (mem_image.mpr ⟨_, mem_finiteSubsets.mpr
    ⟨fun p hp => (mem_sing.mp hp).symm ▸ kpair_mem_prod.mpr ⟨hi, ha⟩,
      finiteSet_singleton _⟩, rfl⟩)

/-- **Source:** Jech, Chapter 4, product-topology characterization for
Exercise 4.17, p.45. **Statement:** Any topology containing all coordinate
cells contains the finite-observation topology.
**Proof:** Finite intersections give every basis cylinder, and local basis
neighborhoods give each generated open set.
**Formalization:** This is the least-topology universal property. -/
theorem observationTopology_minimal {X I T : V} {E : V → V → V}
    (hT : IsTopologyOn T X)
    (hcells : ∀ i, i ∈ˢ I → ∀ a, a ∈ˢ (omega : V) → observationCell X E i a ∈ˢ T) :
    observationTopology X I E ⊆ˢ T := by
  intro U hU
  apply hT.open_of_local
  intro x hx
  obtain ⟨W, hW, hxW, hWU⟩ := (observation_isBasis X I E).2.2 U hU x hx
  obtain ⟨C, hC, rfl⟩ := mem_image.mp hW
  have hc := mem_finiteSubsets.mp hC
  refine ⟨_, hT.finite_familyInter (finiteSet_image hc.2 _) ?_, hxW, hWU⟩
  intro A hA
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hA
  obtain ⟨i, hi, a, ha, rfl⟩ := mem_prod.mp (hc.1 p hp)
  rw [pairFirst_kpair, pairSecond_kpair]
  exact hcells i hi a ha

private theorem finite_graph_of_finite_domain {f A B : V}
    (hf : IsFunctionFrom f A B) (hA : FiniteSet A) : FiniteSet f := by
  have he : graph A (value f) = f := by
    apply function_ext (graph_isFunction _ _) hf.1
    · rw [dom_graph, hf.2.1]
    · intro i hi
      exact value_graph_on A (value f) (dom_graph A (value f) ▸ hi)
  rw [← he]
  exact finiteSet_image hA _

private theorem baire_observationCell_open {i a : V} (hi : i ∈ˢ (omega : V)) :
    observationCell baireSpace value i a ∈ˢ (baireTopology : V) := by
  apply baire_isTopology.open_of_local
  intro f hf
  have hf' := mem_observationCell.mp hf
  have hn := vsucc_mem_omega hi
  have hp := bairePrefix_function hf'.1 hn
  refine ⟨baireCylinder (bairePrefix f (vsucc i)),
    baireCylinder_open (bairePrefix_mem hf'.1 hn), bairePrefix_self_mem hf'.1, ?_⟩
  intro g hg
  have hg' := mem_baireCylinder.mp hg
  have hv := ((function_subset_iff hp.1 (mem_baireSpace.mp hg'.1).1).mp hg'.2).2
    i (hp.2.1.symm ▸ self_mem_vsucc i)
  rw [bairePrefix_value hf'.1 hn (self_mem_vsucc i)] at hv
  exact mem_observationCell.mpr ⟨hg'.1, hv.symm.trans hf'.2⟩

private theorem baireCylinder_eq_observation {s : V}
    (hs : s ∈ˢ finiteSequences (omega : V)) :
    baireCylinder s = observationCylinder baireSpace value s := by
  obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp hs
  apply ext
  intro f
  constructor
  · intro hf
    have h := mem_baireCylinder.mp hf
    refine mem_observationCylinder.mpr ⟨h.1, ?_⟩
    intro p hp
    obtain ⟨i, y, rfl⟩ := hsn.1.1 p hp
    rw [pairFirst_kpair, pairSecond_kpair]
    exact value_eq_of_pair (mem_baireSpace.mp h.1).1 (h.2 _ hp)
  · intro hf
    have h := mem_observationCylinder.mp hf
    refine mem_baireCylinder.mpr ⟨h.1, ?_⟩
    intro p hp
    obtain ⟨i, y, rfl⟩ := hsn.1.1 p hp
    have he := h.2 (kpair i y) hp
    rw [pairFirst_kpair, pairSecond_kpair] at he
    have hi := ordinal_omega.transitive _ _ hn (hsn.2.1 ▸ mem_dom.mpr ⟨y, hp⟩)
    rw [← he]
    exact pair_value_mem (mem_baireSpace.mp h.1).1 ((mem_baireSpace.mp h.1).2.1.symm ▸ hi)

/-- **Source:** Jech, Chapter 4, Baire cylinders and Exercise 4.17, pp.42,45.
**Statement:** The Baire topology equals the finite-coordinate observation topology.
**Proof:** Each coordinate condition is open in a long enough prefix
cylinder, and each finite prefix is a finite collection of coordinate constraints.
**Formalization:** Proves equality with the already constructed Baire topology. -/
theorem baireTopology_eq_observation :
    (baireTopology : V) = observationTopology baireSpace omega value := by
  apply Subset.antisymm
  · intro U hU
    apply (observation_isTopology baireSpace omega value).open_of_local
    intro f hf
    obtain ⟨W, hW, hfW, hWU⟩ := baire_isBasis.2.2 U hU f hf
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hW
    obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp hs
    have hsf : s ∈ˢ finiteSubsets (prod (omega : V) omega) := by
      refine mem_finiteSubsets.mpr ⟨?_, finite_graph_of_finite_domain hsn (natural_finiteSet hn)⟩
      intro p hp
      obtain ⟨i, hi, y, hy, rfl⟩ := mem_prod.mp (function_subset_prod hsn p hp)
      exact kpair_mem_prod.mpr ⟨ordinal_omega.transitive _ _ hn hi, hy⟩
    have hO := (observation_isBasis baireSpace omega value).1 _ (mem_image.mpr ⟨s, hsf, rfl⟩)
    rw [← baireCylinder_eq_observation hs] at hO
    exact ⟨_, hO, hfW, hWU⟩
  · exact observationTopology_minimal baire_isTopology (fun _ hi _ _ => baire_observationCell_open hi)

private theorem preimage_observationCylinder {f Y X : V}
    (hf : IsFunctionFrom f Y X) (E : V → V → V) (C : V) :
    inverseImage f (observationCylinder X E C) =
      familyInter Y (image (fun p => inverseImage f
        (observationCell X E (pairFirst p) (pairSecond p))) C) := by
  apply ext
  intro y
  constructor
  · intro hy
    have h := (preimage_mem_iff hf).mp hy
    have hc := mem_observationCylinder.mp h.2
    refine mem_familyInter.mpr ⟨h.1, ?_⟩
    intro A hA
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hA
    exact (preimage_mem_iff hf).mpr ⟨h.1, mem_observationCell.mpr ⟨hc.1, hc.2 p hp⟩⟩
  · intro hy
    have h := mem_familyInter.mp hy
    refine (preimage_mem_iff hf).mpr ⟨h.1, mem_observationCylinder.mpr
      ⟨function_value_mem hf h.1, ?_⟩⟩
    intro p hp
    exact (mem_observationCell.mp ((preimage_mem_iff hf).mp
      (h.2 _ (mem_image.mpr ⟨p, hp, rfl⟩))).2).2

/-- **Source:** Jech, Chapter 4, continuity of coordinate rearrangements in
Exercise 4.17, p.45. **Statement:** A map into an observation topology is
continuous exactly when every coordinate-cell preimage is open.
**Proof:** Finite intersections handle basic cylinders, and their local
refinements handle arbitrary target-open sets.
**Formalization:** The function has the exact internal source and target carriers. -/
theorem continuous_to_observation_iff {f Y TY X I : V} {E : V → V → V}
    (hTY : IsTopologyOn TY Y) (hf : IsFunctionFrom f Y X) :
    IsContinuousFrom f Y TY X (observationTopology X I E) ↔
      ∀ i, i ∈ˢ I → ∀ a, a ∈ˢ (omega : V) →
        inverseImage f (observationCell X E i a) ∈ˢ TY := by
  constructor
  · intro h i hi a ha
    exact h.2 _ (observationCell_open hi ha)
  · intro hcells
    refine ⟨hf, ?_⟩
    intro U hU
    apply hTY.open_of_local
    intro y hy
    have hy' := (preimage_mem_iff hf).mp hy
    obtain ⟨W, hW, hyW, hWU⟩ := (observation_isBasis X I E).2.2 U hU _ hy'.2
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hW
    have hc := mem_finiteSubsets.mp hC
    refine ⟨inverseImage f (observationCylinder X E C), ?_,
      (preimage_mem_iff hf).mpr ⟨hy'.1, hyW⟩, ?_⟩
    · rw [preimage_observationCylinder hf]
      apply hTY.finite_familyInter (finiteSet_image hc.2 _)
      intro A hA
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hA
      obtain ⟨i, hi, a, ha, rfl⟩ := mem_prod.mp (hc.1 p hp)
      rw [pairFirst_kpair, pairSecond_kpair]
      exact hcells i hi a ha
    · intro z hz
      have hz' := (preimage_mem_iff hf).mp hz
      exact (preimage_mem_iff hf).mpr ⟨hz'.1, hWU _ hz'.2⟩

/-- **Source:** Jech, Chapter 4, coordinate rearrangements in Exercise 4.17,
p.45. **Statement:** A map that reads each target observation from a
specified source coordinate is continuous for the observation topologies.
**Proof:** Each coordinate-cell preimage is the corresponding source cell.
**Formalization:** Coordinate reassignment is explicit and maps indices to the correct internal carrier. -/
theorem observation_graph_continuous {X I Y J : V} {E D : V → V → V}
    (F K : V → V) (hF : ∀ x, x ∈ˢ X → F x ∈ˢ Y)
    (hK : ∀ j, j ∈ˢ J → K j ∈ˢ I)
    (hread : ∀ x, x ∈ˢ X → ∀ j, j ∈ˢ J → D (F x) j = E x (K j)) :
    IsContinuousFrom (graph X F) X (observationTopology X I E)
      Y (observationTopology Y J D) := by
  have hf := graph_isFunctionFrom hF
  apply (continuous_to_observation_iff (observation_isTopology X I E) hf).mpr
  intro j hj a ha
  have he : inverseImage (graph X F) (observationCell Y D j a) = observationCell X E (K j) a := by
    apply ext
    intro x
    constructor
    · intro hx
      have h := (preimage_mem_iff hf).mp hx
      have hv := (mem_observationCell.mp h.2).2
      rw [value_graph_on _ _ h.1, hread x h.1 j hj] at hv
      exact mem_observationCell.mpr ⟨h.1, hv⟩
    · intro hx
      have h := mem_observationCell.mp hx
      refine (preimage_mem_iff hf).mpr ⟨h.1, ?_⟩
      rw [value_graph_on _ _ h.1]
      exact mem_observationCell.mpr ⟨hF x h.1, (hread x h.1 j hj).trans h.2⟩
  rw [he]
  exact observationCell_open (hK j hj) ha

/-!
## A product of Baire spaces really has the product topology

For an index set $I$, the carrier ${}^I\mathcal N$ is the internal
function set. Its observations are the values $F(i)(j)$, indexed by
$(i,j)\in I\times\omega$. The resulting finite-observation topology
is the product topology: each projection $F\mapsto F(i)$ is continuous,
and a map into the product is continuous exactly when every component
is continuous. We prove this universal property, so the topology is
identified independently of the later coding bijections.

If $e:I\times\omega\to\omega$ is a bijection, a single sequence $f$
can be rearranged into rows by

$$\operatorname{reshape}(f)(i)(j)=f(e(i,j)).$$

The inverse reads the row and column encoded by $e^{-1}(n)$. Both maps
are continuous because every output coordinate reads just one input
coordinate. Their inverse equations use only the two inverse equations
for the specified internal index bijection.

<details class="proof" markdown="1">
<summary>Proof of the coordinate-product and rearrangement claims</summary>

A component's coordinate-cell preimage is exactly the product cell
with the paired index. The finite-observation continuity criterion
therefore gives the product universal property in both directions.

The reshape and flatten assignments are graphs on their exact source
index sets. All their values have the required carrier membership.
Evaluating them successively cancels the index bijection and its
inverse, after which function extensionality gives the original graph.
Thus their assignment graphs are internal bijections. Coordinate
reading proves continuity in each direction, giving homeomorphisms.

</details>
-/

/-- **Source:** Jech, Chapter 4, product carrier in Exercise 4.17, p.45.
**Definition:** The I-indexed Baire power is the internal function set
from I into Baire space. **Rationale:** Its values are the factor points.
**Formalization:** Both the outer function and all its sequence values are actual sets. -/
noncomputable def bairePower (I : V) : V := functionSet I baireSpace

/-- **Source:** Jech, Chapter 4, product coordinates in Exercise 4.17, p.45.
**Definition:** Read the natural value in the specified row and column.
**Rationale:** Paired indices describe finite observations of a product point.
**Formalization:** Both evaluations are of internal function graphs. -/
noncomputable def bairePowerObservation (F p : V) : V :=
  value (value F (pairFirst p)) (pairSecond p)

/-- **Source:** Jech, Chapter 4, product topology in Exercise 4.17, p.45.
**Definition:** The Baire-power topology allows finitely many prescribed
row-and-column values. **Rationale:** Each factor carries the established cylinder topology.
**Formalization:** The component universal property below verifies that this is the product topology. -/
noncomputable def bairePowerTopology (I : V) : V :=
  observationTopology (bairePower I) (prod I omega) bairePowerObservation

/-- **Source:** Jech, Chapter 4, product topology in Exercise 4.17, p.45.
**Statement:** The constructed Baire-power topology is a topology on its actual carrier.
**Proof:** Specialize the finite-observation topology theorem.
**Formalization:** Valid for arbitrary internal index sets, including empty. -/
theorem bairePower_isTopology (I : V) : IsTopologyOn (bairePowerTopology I) (bairePower I) :=
  observation_isTopology _ _ _

/-- **Source:** Jech, Chapter 4, product projections in Exercise 4.17, p.45.
**Definition:** The projection graph evaluates a product point at one factor index.
**Rationale:** These maps determine the product topology.
**Formalization:** The projection is an actual graph on the internal product carrier. -/
noncomputable def bairePowerProjection (I i : V) : V :=
  graph (bairePower I) (fun F => value F i)

/-- **Source:** Jech, Chapter 4, product topology in Exercise 4.17, p.45.
**Statement:** Each Baire-power factor projection is continuous.
**Proof:** Its jth observation reads the product coordinate (i,j).
**Formalization:** The target is the original cylinder topology, using its proved observation equivalence. -/
theorem bairePowerProjection_continuous {I i : V} (hi : i ∈ˢ I) :
    IsContinuousFrom (bairePowerProjection I i) (bairePower I) (bairePowerTopology I)
      baireSpace baireTopology := by
  rw [baireTopology_eq_observation]
  apply observation_graph_continuous (fun F => value F i) (fun j => kpair i j)
  · intro F hF
    exact function_value_mem (mem_functionSet.mp hF) hi
  · intro j hj
    exact kpair_mem_prod.mpr ⟨hi, hj⟩
  · intro F _ j _
    simp only [bairePowerObservation, pairFirst_kpair, pairSecond_kpair]

private theorem component_preimage_cell {f Y I i j a : V}
    (hf : IsFunctionFrom f Y (bairePower I)) (hi : i ∈ˢ I) :
    inverseImage (graph Y (fun y => value (value f y) i)) (observationCell baireSpace value j a) =
      inverseImage f (observationCell (bairePower I) bairePowerObservation (kpair i j) a) := by
  have hc : IsFunctionFrom (graph Y (fun y => value (value f y) i)) Y baireSpace :=
    graph_isFunctionFrom (fun y hy => function_value_mem (mem_functionSet.mp (function_value_mem hf hy)) hi)
  apply ext
  intro y
  constructor
  · intro hy
    have h := (preimage_mem_iff hc).mp hy
    have hv := (mem_observationCell.mp h.2).2
    rw [value_graph_on _ _ h.1] at hv
    exact (preimage_mem_iff hf).mpr ⟨h.1, mem_observationCell.mpr ⟨function_value_mem hf h.1,
      by simpa only [bairePowerObservation, pairFirst_kpair, pairSecond_kpair] using hv⟩⟩
  · intro hy
    have h := (preimage_mem_iff hf).mp hy
    have hv := (mem_observationCell.mp h.2).2
    refine (preimage_mem_iff hc).mpr ⟨h.1, ?_⟩
    rw [value_graph_on _ _ h.1]
    exact mem_observationCell.mpr ⟨function_value_mem (mem_functionSet.mp (function_value_mem hf h.1)) hi,
      by simpa only [bairePowerObservation, pairFirst_kpair, pairSecond_kpair] using hv⟩

/-- **Source:** Jech, Chapter 4, product topology underlying Exercise 4.17,
p.45. **Statement:** A map into the Baire power is continuous exactly
when all its factor components are continuous into Baire space.
**Proof:** A component-coordinate condition is precisely a product
condition with the paired factor and position indices.
**Formalization:** Establishes the standard product universal property with actual component graphs. -/
theorem continuous_to_bairePower_iff {f Y TY I : V} (hTY : IsTopologyOn TY Y)
    (hf : IsFunctionFrom f Y (bairePower I)) :
    IsContinuousFrom f Y TY (bairePower I) (bairePowerTopology I) ↔
      ∀ i, i ∈ˢ I → IsContinuousFrom (graph Y (fun y => value (value f y) i))
        Y TY baireSpace baireTopology := by
  constructor
  · intro h i hi
    rw [baireTopology_eq_observation]
    have hc : IsFunctionFrom (graph Y (fun y => value (value f y) i)) Y baireSpace :=
      graph_isFunctionFrom (fun y hy => function_value_mem (mem_functionSet.mp (function_value_mem hf hy)) hi)
    apply (continuous_to_observation_iff hTY hc).mpr
    intro j hj a ha
    rw [component_preimage_cell hf hi]
    exact (continuous_to_observation_iff hTY hf).mp h (kpair i j) (kpair_mem_prod.mpr ⟨hi, hj⟩) a ha
  · intro h
    apply (continuous_to_observation_iff hTY hf).mpr
    intro p hp a ha
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_prod.mp hp
    have hc := h i hi
    rw [baireTopology_eq_observation] at hc
    have hopen := (continuous_to_observation_iff hTY hc.1).mp hc j hj a ha
    rwa [component_preimage_cell hf hi] at hopen

/-- **Source:** Jech, Chapter 4, rearrangement in Exercise 4.17, p.45.
**Definition:** Reshape one Baire sequence into I-indexed rows using the
specified coordinate code. **Rationale:** Row i, column j reads the input at e(i,j).
**Formalization:** Nested graphs build both the row sequences and the outer function. -/
noncomputable def baireReshape (I e f : V) : V :=
  graph I (fun i => graph omega (fun j => value f (value e (kpair i j))))

/-- **Source:** Jech, Chapter 4, rearrangement inverse in Exercise 4.17, p.45.
**Definition:** Flatten a family of rows by decoding each natural index
through the inverse coordinate bijection.
**Rationale:** The inverse identifies which row and column supplies each output value.
**Formalization:** The flattened sequence is an actual graph on omega. -/
noncomputable def baireFlatten (_I e F : V) : V :=
  graph omega (fun n => bairePowerObservation F (value (Jech.Chapter01.inverse e) n))

/-- **Source:** Jech, Chapter 4, coordinate equation in Exercise 4.17, p.45.
**Statement:** A reshaped point has the advertised row-and-column value.
**Proof:** Evaluate its two nested graphs.
**Formalization:** Both indices are restricted to their exact domains. -/
theorem baireReshape_value (e f : V) {I i j : V} (hi : i ∈ˢ I) (hj : j ∈ˢ (omega : V)) :
    bairePowerObservation (baireReshape I e f) (kpair i j) = value f (value e (kpair i j)) := by
  unfold bairePowerObservation baireReshape
  rw [pairFirst_kpair, pairSecond_kpair, value_graph_on _ _ hi, value_graph_on _ _ hj]

/-- **Source:** Jech, Chapter 4, inverse coordinate equation in Exercise 4.17,
p.45. **Statement:** Flattening reads the row and column given by the decoded index.
**Proof:** Evaluate the defining omega graph.
**Formalization:** The value is asserted only at natural positions. -/
theorem baireFlatten_value (I e F : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    value (baireFlatten I e F) n = bairePowerObservation F (value (Jech.Chapter01.inverse e) n) :=
  value_graph_on _ _ hn

/-- **Source:** Jech, Chapter 4, reshaping map in Exercise 4.17, p.45.
**Statement:** An index bijection turns each Baire point into a correctly typed family of Baire rows.
**Proof:** Every coded coordinate is natural, so both graph levels take values in their target carriers.
**Formalization:** Verifies the exact internal function-space membership. -/
theorem baireReshape_mem {I e f : V} (he : IsBijectionFrom e (prod I omega) omega)
    (hf : f ∈ˢ (baireSpace : V)) : baireReshape I e f ∈ˢ bairePower I := by
  apply mem_functionSet.mpr
  apply graph_isFunctionFrom
  intro i hi
  apply mem_baireSpace.mpr
  apply graph_isFunctionFrom
  intro j hj
  exact function_value_mem (mem_baireSpace.mp hf) (function_value_mem he.1 (kpair_mem_prod.mpr ⟨hi, hj⟩))

/-- **Source:** Jech, Chapter 4, flattening map in Exercise 4.17, p.45.
**Statement:** Flattening an I-indexed family through an index bijection gives a Baire point.
**Proof:** Decode each index into a valid row and natural column, then evaluate the corresponding row.
**Formalization:** Uses the actual inverse graph of the specified bijection. -/
theorem baireFlatten_mem {I e F : V} (he : IsBijectionFrom e (prod I omega) omega)
    (hF : F ∈ˢ bairePower I) : baireFlatten I e F ∈ˢ (baireSpace : V) := by
  apply mem_baireSpace.mpr
  apply graph_isFunctionFrom
  intro n hn
  obtain ⟨i, hi, j, hj, heq⟩ := mem_prod.mp (function_value_mem (inverse_isBijectionFrom he).1 hn)
  change bairePowerObservation F (value (Jech.Chapter01.inverse e) n) ∈ˢ (omega : V)
  rw [heq, bairePowerObservation, pairFirst_kpair, pairSecond_kpair]
  exact function_value_mem (mem_baireSpace.mp (function_value_mem (mem_functionSet.mp hF) hi)) hj

private theorem graph_eq_by_values {A B f : V} (hf : IsFunctionFrom f A B)
    (F : V → V) (hF : ∀ x, x ∈ˢ A → F x = value f x) : graph A F = f := by
  apply function_ext (graph_isFunction A F) hf.1 ((dom_graph A F).trans hf.2.1.symm)
  intro x hx
  have hxA := dom_graph A F ▸ hx
  rw [value_graph_on A F hxA]
  exact hF x hxA

/-- **Source:** Jech, Chapter 4, inverse rearrangements in Exercise 4.17, p.45.
**Statement:** Flattening a reshaped Baire point recovers the original point.
**Proof:** The decoded pair is re-encoded to the original natural index.
**Formalization:** Function extensionality identifies the two actual omega graphs. -/
theorem baireFlatten_reshape {I e f : V} (he : IsBijectionFrom e (prod I omega) omega)
    (hf : f ∈ˢ (baireSpace : V)) : baireFlatten I e (baireReshape I e f) = f := by
  apply graph_eq_by_values (mem_baireSpace.mp hf)
  intro n hn
  obtain ⟨i, hi, j, hj, hpair⟩ := mem_prod.mp (function_value_mem (inverse_isBijectionFrom he).1 hn)
  change bairePowerObservation (baireReshape I e f) (value (Jech.Chapter01.inverse e) n) = value f n
  rw [hpair, baireReshape_value e f hi hj, ← hpair, bijection_value_inverse he hn]

/-- **Source:** Jech, Chapter 4, inverse rearrangements in Exercise 4.17, p.45.
**Statement:** Reshaping a flattened family recovers every original row.
**Proof:** Decode the code of each row-column pair and use graph extensionality twice.
**Formalization:** The equality is between complete internal function graphs. -/
theorem baireReshape_flatten {I e F : V} (he : IsBijectionFrom e (prod I omega) omega)
    (hF : F ∈ˢ bairePower I) : baireReshape I e (baireFlatten I e F) = F := by
  apply graph_eq_by_values (mem_functionSet.mp hF)
  intro i hi
  apply graph_eq_by_values (mem_baireSpace.mp (function_value_mem (mem_functionSet.mp hF) hi))
  intro j hj
  rw [baireFlatten_value I e F (function_value_mem he.1 (kpair_mem_prod.mpr ⟨hi, hj⟩)),
    bijection_inverse_value he (kpair_mem_prod.mpr ⟨hi, hj⟩)]
  simp only [bairePowerObservation, pairFirst_kpair, pairSecond_kpair]

private theorem graph_homeomorphism_of_inverses {X TX Y TY : V} (F G : V → V)
    (hF : ∀ x, x ∈ˢ X → F x ∈ˢ Y) (hG : ∀ y, y ∈ˢ Y → G y ∈ˢ X)
    (hGF : ∀ x, x ∈ˢ X → G (F x) = x) (hFG : ∀ y, y ∈ˢ Y → F (G y) = y)
    (hFc : IsContinuousFrom (graph X F) X TX Y TY)
    (hGc : IsContinuousFrom (graph Y G) Y TY X TX) :
    IsHomeomorphismFrom (graph X F) X TX Y TY := by
  have hb : IsBijectionFrom (graph X F) X Y := graph_isBijectionFrom hF
    (fun x y hx hy he => (hGF x hx).symm.trans ((congrArg G he).trans (hGF y hy)))
    (fun y hy => ⟨G y, hG y hy, hFG y hy⟩)
  have hinv : Jech.Chapter01.inverse (graph X F) = graph Y G := by
    have hi := (inverse_isBijectionFrom hb).1
    apply function_ext hi.1 (graph_isFunction Y G) (hi.2.1.trans (dom_graph Y G).symm)
    intro y hy
    have hyY := hi.2.1 ▸ hy
    rw [value_graph_on Y G hyY]
    exact value_eq_of_pair hi.1 (kpair_mem_inverse.mpr
      (kpair_mem_graph.mpr ⟨hG y hyY, (hFG y hyY).symm⟩))
  exact ⟨hb, hFc, hinv.symm ▸ hGc⟩

/-- **Source:** Jech, Chapter 4, homeomorphisms in Exercise 4.17, p.45.
**Statement:** A bijection between I times omega and omega gives inverse
homeomorphisms between Baire space and its I-indexed power.
**Proof:** The explicit reshape and flatten assignments are inverse;
each output coordinate reads a specified input coordinate, proving continuity both ways.
**Formalization:** Both homeomorphisms are actual assignment graphs on the stated carriers. -/
theorem bairePower_homeomorphisms {I e : V} (he : IsBijectionFrom e (prod I omega) omega) :
    IsHomeomorphismFrom (graph baireSpace (baireReshape I e))
      baireSpace baireTopology (bairePower I) (bairePowerTopology I) ∧
    IsHomeomorphismFrom (graph (bairePower I) (baireFlatten I e))
      (bairePower I) (bairePowerTopology I) baireSpace baireTopology := by
  have hF : ∀ f, f ∈ˢ (baireSpace : V) → baireReshape I e f ∈ˢ bairePower I :=
    fun _ hf => baireReshape_mem he hf
  have hG : ∀ F, F ∈ˢ bairePower I → baireFlatten I e F ∈ˢ (baireSpace : V) :=
    fun _ hF => baireFlatten_mem he hF
  have hFc : IsContinuousFrom (graph baireSpace (baireReshape I e))
      baireSpace baireTopology (bairePower I) (bairePowerTopology I) := by
    rw [baireTopology_eq_observation]
    apply observation_graph_continuous _ (value e) hF (fun p hp => function_value_mem he.1 hp)
    intro f _ p hp
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_prod.mp hp
    exact baireReshape_value e f hi hj
  have hGc : IsContinuousFrom (graph (bairePower I) (baireFlatten I e))
      (bairePower I) (bairePowerTopology I) baireSpace baireTopology := by
    rw [baireTopology_eq_observation]
    apply observation_graph_continuous _ (value (Jech.Chapter01.inverse e)) hG
      (fun n hn => function_value_mem (inverse_isBijectionFrom he).1 hn)
    intro F _ n hn
    exact baireFlatten_value I e F hn
  exact ⟨graph_homeomorphism_of_inverses _ _ hF hG
    (fun _ hf => baireFlatten_reshape he hf) (fun _ hF => baireReshape_flatten he hF) hFc hGc,
    graph_homeomorphism_of_inverses _ _ hG hF
      (fun _ hF => baireReshape_flatten he hF) (fun _ hf => baireFlatten_reshape he hf) hGc hFc⟩

/-!
## Two rows and even–odd indexing

For two factors use the coordinate code $(i,n)\mapsto 2n+i$
for $i\in\{0,1\}$, using arithmetic on finite ordinals.
Division by two gives a unique remainder and quotient in the specified
carriers, so the preimage of a natural index under this code is a
singleton. Its unique pair supplies the row and position.
-/

private noncomputable def parityNatural (x : V) : V := by
  classical
  exact if x ∈ˢ (omega : V) then x else empty

private theorem parityNatural_mem (x : V) : parityNatural x ∈ˢ (omega : V) := by
  classical
  unfold parityNatural
  split
  · assumption
  · exact empty_mem_omega

private theorem parityNatural_eq {x : V} (hx : x ∈ˢ (omega : V)) : parityNatural x = x := by
  classical
  exact ite_eq_left hx

private theorem parityTwo_mem : (vsucc (vsucc empty) : V) ∈ˢ (omega : V) :=
  vsucc_mem_omega (vsucc_mem_omega empty_mem_omega)

private theorem parityTwo_ne_empty : (vsucc (vsucc empty) : V) ≠ empty :=
  ne_empty_of_mem (self_mem_vsucc (vsucc empty))

/-- **Source:** Jech, Chapter 4, explicit coordinate coding for Exercise 4.17(i),
p.45. **Definition:** Encode row i and position n as the natural 2n+i.
**Rationale:** Row zero occupies even positions and row one occupies odd positions.
**Formalization:** Ordinal product and sum act on the internal coordinates, with zero as the default for a nonnatural coordinate. -/
noncomputable def parityIndex (p : V) : V :=
  ordinalAdd (ordinalMul (vsucc (vsucc empty)) (parityNatural (pairSecond p)))
    (parityNatural (pairFirst p))

private theorem parityIndex_mem (p : V) : parityIndex p ∈ˢ (omega : V) :=
  ordinalAdd_mem_omega (ordinalMul_mem_omega parityTwo_mem (parityNatural_mem _)) (parityNatural_mem _)

private theorem parityIndex_kpair {i n : V} (hi : i ∈ˢ (vsucc (vsucc empty) : V))
    (hn : n ∈ˢ (omega : V)) :
    parityIndex (kpair i n) = ordinalAdd (ordinalMul (vsucc (vsucc empty)) n) i := by
  rw [parityIndex, pairFirst_kpair, pairSecond_kpair, parityNatural_eq hn,
    parityNatural_eq (omega_transitive _ _ parityTwo_mem hi)]

private theorem parityIndex_injective {p q : V}
    (hp : p ∈ˢ prod (vsucc (vsucc empty)) (omega : V))
    (hq : q ∈ˢ prod (vsucc (vsucc empty)) (omega : V)) (he : parityIndex p = parityIndex q) :
    p = q := by
  obtain ⟨i, hi, n, hn, rfl⟩ := mem_prod.mp hp
  obtain ⟨j, hj, m, hm, rfl⟩ := mem_prod.mp hq
  obtain ⟨_, _, _, _, _, huniq⟩ :=
    finiteOrdinal_division parityTwo_mem parityTwo_ne_empty (parityIndex_mem (kpair i n))
  have h₁ := huniq n i hn hi (parityIndex_kpair hi hn)
  have h₂ := huniq m j hm hj (he.trans (parityIndex_kpair hj hm))
  rw [h₁.2.trans h₂.2.symm, h₁.1.trans h₂.1.symm]

private theorem parityIndex_surjective {n : V} (hn : n ∈ˢ (omega : V)) :
    ∃ p, p ∈ˢ prod (vsucc (vsucc empty)) (omega : V) ∧ parityIndex p = n := by
  obtain ⟨q, i, hq, hi, he, _⟩ := finiteOrdinal_division parityTwo_mem parityTwo_ne_empty hn
  exact ⟨kpair i q, kpair_mem_prod.mpr ⟨hi, hq⟩, (parityIndex_kpair hi hq).trans he.symm⟩

/-- **Source:** Jech, Chapter 4, inverse coordinate coding for Exercise 4.17(i),
p.45. **Definition:** Decode a natural index to the unique pair whose parity code has that index.
**Rationale:** Its first coordinate is the remainder and its second the quotient on division by two.
**Formalization:** Separate the fiber from the internal product and take its union, with the zero pair as the default outside omega. -/
noncomputable def parityDecode (n : V) : V := by
  classical
  exact if n ∈ˢ (omega : V) then
    sUnion (sep (prod (vsucc (vsucc empty)) omega) (fun p => parityIndex p = n))
    else kpair empty empty

/-- **Source:** Jech, Chapter 4, even–odd coordinate coding, p.45.
**Statement:** Decoding the code of a two-by-natural pair recovers both coordinates.
**Proof:** Uniqueness of quotient and remainder makes the fiber the singleton of the given pair.
**Formalization:** The union of the singleton is that exact internal pair. -/
theorem parityDecode_index {p : V} (hp : p ∈ˢ prod (vsucc (vsucc empty)) (omega : V)) :
    parityDecode (parityIndex p) = p := by
  classical
  have he : sep (prod (vsucc (vsucc empty)) omega) (fun q => parityIndex q = parityIndex p) = sing p := by
    apply ext
    intro q
    constructor
    · intro hq
      exact mem_sing.mpr (parityIndex_injective (mem_sep.mp hq).1 hp (mem_sep.mp hq).2)
    · intro hq
      obtain rfl := mem_sing.mp hq
      exact mem_sep.mpr ⟨hp, rfl⟩
  rw [parityDecode, ite_eq_left (parityIndex_mem p), he, sUnion_sing]

/-- **Source:** Jech, Chapter 4, even–odd coordinate coding, p.45.
**Statement:** The decoded index belongs to two times omega.
**Proof:** The coded preimage of a natural belongs to the product and the zero pair also lies there.
**Formalization:** The decoder retains the same codomain for its default value. -/
theorem parityDecode_mem (n : V) : parityDecode n ∈ˢ prod (vsucc (vsucc empty)) (omega : V) := by
  classical
  by_cases hn : n ∈ˢ (omega : V)
  · obtain ⟨p, hp, rfl⟩ := parityIndex_surjective hn
    rwa [parityDecode_index hp]
  · rw [parityDecode, ite_eq_right hn]
    exact kpair_mem_prod.mpr ⟨mem_vsucc.mpr (Or.inl (self_mem_vsucc empty)), empty_mem_omega⟩

/-- **Source:** Jech, Chapter 4, even–odd coordinate coding, p.45.
**Statement:** Encoding a decoded natural index recovers it.
**Proof:** Ordinal division gives a preimage pair and decoding recovers that pair.
**Formalization:** The original input is required to be an internal natural. -/
theorem parityIndex_decode {n : V} (hn : n ∈ˢ (omega : V)) : parityIndex (parityDecode n) = n := by
  obtain ⟨p, hp, rfl⟩ := parityIndex_surjective hn
  rw [parityDecode_index hp]

/-- **Source:** Jech, Chapter 4, explicit index bijection for Exercise 4.17(i),
p.45. **Definition:** The parity map is the graph of the even–odd coordinate code.
**Rationale:** It indexes every position of both Baire factors exactly once.
**Formalization:** Separation bounds the graph by the product of its source and target carriers. -/
noncomputable def parityIndexMap : V := boundedGraph (prod (vsucc (vsucc empty)) omega) omega parityIndex

/-- **Source:** Jech, Chapter 4, explicit index bijection for Exercise 4.17(i),
p.45. **Statement:** The even–odd code is an internal bijection from two times omega onto omega.
**Proof:** Finite ordinal division gives one and only one pair for each natural index.
**Formalization:** Supplies the precise graph used by the binary product homeomorphism. -/
theorem parityIndexMap_bijection : IsBijectionFrom (parityIndexMap : V) (prod (vsucc (vsucc empty)) omega) omega := by
  have hf := boundedGraph_isFunctionFrom (A := prod (vsucc (vsucc empty)) (omega : V))
    (fun p _ => parityIndex_mem p)
  refine ⟨hf, ?_, Subset.antisymm hf.2.2 ?_⟩
  · intro p q n hp hq
    obtain ⟨hpA, _, hpN⟩ := kpair_mem_boundedGraph.mp hp
    obtain ⟨hqA, _, hqN⟩ := kpair_mem_boundedGraph.mp hq
    exact parityIndex_injective hpA hqA (hpN.symm.trans hqN)
  · intro n hn
    obtain ⟨p, hp, he⟩ := parityIndex_surjective hn
    exact mem_ran.mpr ⟨p, kpair_mem_boundedGraph.mpr ⟨hp, hn, he.symm⟩⟩

private theorem naturalValue_eq_zero_of_not_mem {n : V} (hn : ¬ n ∈ˢ (omega : V)) :
    naturalValue n = 0 := by
  classical
  have he : ¬ ∃ k : Nat, n = vnat k := fun ⟨k, hk⟩ => hn (hk.symm ▸ vnat_mem_omega k)
  rw [naturalValue, dite_eq_right he]

private theorem parityNatural_eq_numeral (n : V) : parityNatural n = vnat (naturalValue n) := by
  classical
  by_cases hn : n ∈ˢ (omega : V)
  · exact (parityNatural_eq hn).trans (vnat_naturalValue hn).symm
  · rw [parityNatural, ite_eq_right hn, naturalValue_eq_zero_of_not_mem hn]
    rfl

/-- **Source:** Jech, Chapter 4, even–odd coordinate coding, p.45.
**Statement:** The ordinal parity code agrees exactly with the numeral formula, including default coordinates.
**Proof:** Interpret both coordinates as numerals and apply the product and sum comparison theorems.
**Formalization:** Records equality with the earlier host-natural formula for every set input. -/
theorem parityIndex_eq_numeral (p : V) :
    parityIndex p = vnat (2 * naturalValue (pairSecond p) + naturalValue (pairFirst p)) := by
  unfold parityIndex
  rw [parityNatural_eq_numeral, parityNatural_eq_numeral]
  change ordinalAdd (ordinalMul (vnat 2 : V) (vnat (naturalValue (pairSecond p))))
    (vnat (naturalValue (pairFirst p))) = _
  rw [ordinalMul_vnat, ordinalAdd_vnat]

/-- **Source:** Jech, Chapter 4, even–odd coordinate coding, p.45.
**Statement:** The ordinal decoder agrees exactly with remainder and quotient on numerals, including the zero default.
**Proof:** The numeral pair is in the domain and re-encodes to the original natural by the division identity.
**Formalization:** Records equality with the earlier host-natural decoder for every set input. -/
theorem parityDecode_eq_numeral (n : V) :
    parityDecode n = kpair (vnat (naturalValue n % 2)) (vnat (naturalValue n / 2)) := by
  classical
  by_cases hn : n ∈ˢ (omega : V)
  · have hp : kpair (vnat (naturalValue n % 2)) (vnat (naturalValue n / 2)) ∈ˢ
        prod (vsucc (vsucc empty)) (omega : V) :=
      kpair_mem_prod.mpr ⟨finiteOrdinal_mem_iff.mpr (Nat.mod_lt _ (by decide)), vnat_mem_omega _⟩
    have he : parityIndex (kpair (vnat (naturalValue n % 2))
        (vnat (naturalValue n / 2))) = n := by
      rw [parityIndex_eq_numeral, pairFirst_kpair, pairSecond_kpair, naturalValue_vnat,
        naturalValue_vnat, Nat.div_add_mod]
      exact vnat_naturalValue hn
    exact (congrArg parityDecode he).symm.trans (parityDecode_index hp)
  · rw [parityDecode, ite_eq_right hn, naturalValue_eq_zero_of_not_mem hn]
    rfl

/-- **Source:** Jech, Chapter 4, binary product in Exercise 4.17(i), p.45.
**Definition:** Select the first Baire factor at tag zero and the second
factor at tag one. **Rationale:** This identifies ordered pairs with two-row families.
**Formalization:** The default at other tags is irrelevant to the two-element index carrier. -/
noncomputable def baireSquareFactor (p i : V) : V := by
  classical
  exact if i = empty then pairFirst p else pairSecond p

/-- **Source:** Jech, Chapter 4, binary-product projections, p.45.
**Statement:** Tag zero selects the first factor.
**Proof:** Evaluate the successful zero branch.
**Formalization:** This is an exact internal-coordinate identity. -/
theorem baireSquareFactor_zero (p : V) : baireSquareFactor p empty = pairFirst p := by
  classical
  unfold baireSquareFactor
  rw [ite_eq_left rfl]

/-- **Source:** Jech, Chapter 4, binary-product projections, p.45.
**Statement:** Tag one selects the second factor.
**Proof:** The natural ordinal one differs from zero.
**Formalization:** This is an exact internal-coordinate identity. -/
theorem baireSquareFactor_one (p : V) : baireSquareFactor p (vsucc empty) = pairSecond p := by
  classical
  unfold baireSquareFactor
  rw [ite_eq_right (vsucc_ne_empty empty)]

/-- **Source:** Jech, Chapter 4, binary-product coordinates, p.45.
**Definition:** Read the specified natural entry of the specified factor.
**Rationale:** The paired index records factor and position.
**Formalization:** The observation evaluates an actual Baire graph. -/
noncomputable def baireSquareObservation (p q : V) : V :=
  value (baireSquareFactor p (pairFirst q)) (pairSecond q)

/-- **Source:** Jech, Chapter 4, product topology in Exercise 4.17(i), p.45.
**Definition:** The square topology permits finitely many coordinate
conditions on the two Baire factors.
**Rationale:** It is the binary instance of the finite-observation product construction.
**Formalization:** The factorwise continuity theorem below identifies the standard product topology. -/
noncomputable def baireSquareTopology : V :=
  observationTopology (prod baireSpace baireSpace) (prod (vsucc (vsucc empty)) omega) baireSquareObservation

/-- **Source:** Jech, Chapter 4, binary-product topology, p.45.
**Statement:** The square topology is a topology on the actual Cartesian product.
**Proof:** Specialize the observation-topology theorem.
**Formalization:** Both factors carry the already constructed Baire carrier. -/
theorem baireSquare_isTopology :
    IsTopologyOn (baireSquareTopology : V) (prod baireSpace baireSpace) :=
  observation_isTopology _ _ _

private theorem baireSquareFactor_mem {p : V} (hp : p ∈ˢ prod (baireSpace : V) baireSpace) (i : V) :
    baireSquareFactor p i ∈ˢ (baireSpace : V) := by
  classical
  obtain ⟨f, hf, g, hg, rfl⟩ := mem_prod.mp hp
  unfold baireSquareFactor
  by_cases hi : i = empty
  · rw [ite_eq_left hi, pairFirst_kpair]
    exact hf
  · rw [ite_eq_right hi, pairSecond_kpair]
    exact hg

private theorem square_component_preimage_cell {f Y i j a : V}
    (hf : IsFunctionFrom f Y (prod baireSpace baireSpace)) :
    inverseImage (graph Y (fun y => baireSquareFactor (value f y) i))
        (observationCell baireSpace value j a) =
      inverseImage f (observationCell (prod baireSpace baireSpace) baireSquareObservation (kpair i j) a) := by
  have hc : IsFunctionFrom (graph Y (fun y => baireSquareFactor (value f y) i)) Y baireSpace :=
    graph_isFunctionFrom (fun y hy => baireSquareFactor_mem (function_value_mem hf hy) i)
  apply ext
  intro y
  constructor
  · intro hy
    have h := (preimage_mem_iff hc).mp hy
    have hv := (mem_observationCell.mp h.2).2
    rw [value_graph_on _ _ h.1] at hv
    exact (preimage_mem_iff hf).mpr ⟨h.1, mem_observationCell.mpr ⟨function_value_mem hf h.1,
      by simpa only [baireSquareObservation, pairFirst_kpair, pairSecond_kpair] using hv⟩⟩
  · intro hy
    have h := (preimage_mem_iff hf).mp hy
    have hv := (mem_observationCell.mp h.2).2
    refine (preimage_mem_iff hc).mpr ⟨h.1, ?_⟩
    rw [value_graph_on _ _ h.1]
    exact mem_observationCell.mpr ⟨baireSquareFactor_mem (function_value_mem hf h.1) i,
      by simpa only [baireSquareObservation, pairFirst_kpair, pairSecond_kpair] using hv⟩

/-- **Source:** Jech, Chapter 4, binary-product topology underlying
Exercise 4.17(i), p.45. **Statement:** A map into the Baire square is
continuous exactly when its two factor maps are continuous.
**Proof:** Coordinate cells correspond to the paired factor and position indices.
**Formalization:** Quantification over internal two means precisely the first and second projections. -/
theorem continuous_to_baireSquare_iff {f Y TY : V} (hTY : IsTopologyOn TY Y)
    (hf : IsFunctionFrom f Y (prod baireSpace baireSpace)) :
    IsContinuousFrom f Y TY (prod baireSpace baireSpace) baireSquareTopology ↔
      ∀ i, i ∈ˢ (vsucc (vsucc empty) : V) → IsContinuousFrom
        (graph Y (fun y => baireSquareFactor (value f y) i)) Y TY baireSpace baireTopology := by
  constructor
  · intro h i hi
    rw [baireTopology_eq_observation]
    have hc : IsFunctionFrom (graph Y (fun y => baireSquareFactor (value f y) i)) Y baireSpace :=
      graph_isFunctionFrom (fun y hy => baireSquareFactor_mem (function_value_mem hf hy) i)
    apply (continuous_to_observation_iff hTY hc).mpr
    intro j hj a ha
    rw [square_component_preimage_cell hf]
    exact (continuous_to_observation_iff hTY hf).mp h (kpair i j) (kpair_mem_prod.mpr ⟨hi, hj⟩) a ha
  · intro h
    apply (continuous_to_observation_iff hTY hf).mpr
    intro p hp a ha
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_prod.mp hp
    have hc := h i hi
    rw [baireTopology_eq_observation] at hc
    have hopen := (continuous_to_observation_iff hTY hc.1).mp hc j hj a ha
    rwa [square_component_preimage_cell hf] at hopen

/-- **Source:** Jech, Chapter 4, ordered pairs as two-row families, p.45.
**Definition:** Turn an ordered pair of Baire points into a function on two.
**Rationale:** This permits the same reshape/flatten construction as for arbitrary products.
**Formalization:** The row family is an actual graph with domain the internal natural two. -/
noncomputable def baireSquareRows (p : V) : V := graph (vsucc (vsucc empty)) (baireSquareFactor p)

/-- **Source:** Jech, Chapter 4, two-row families as ordered pairs, p.45.
**Definition:** Recover the pair of rows at zero and one.
**Rationale:** These are the only two factor indices.
**Formalization:** Uses the internal Kuratowski pair and internal graph evaluation. -/
noncomputable def baireRowsSquare (F : V) : V := kpair (value F empty) (value F (vsucc empty))

/-- **Source:** Jech, Chapter 4, two-row representation, p.45.
**Statement:** A pair of Baire points gives a two-indexed Baire family.
**Proof:** Its selected factor is a Baire point at either tag.
**Formalization:** Verifies the outer function-space carrier membership. -/
theorem baireSquareRows_mem {p : V} (hp : p ∈ˢ prod (baireSpace : V) baireSpace) :
    baireSquareRows p ∈ˢ bairePower (vsucc (vsucc empty)) :=
  mem_functionSet.mpr (graph_isFunctionFrom (fun i _ => baireSquareFactor_mem hp i))

/-- **Source:** Jech, Chapter 4, two-row representation, p.45.
**Statement:** A two-indexed Baire family gives a pair of Baire points.
**Proof:** Evaluate the family at zero and one.
**Formalization:** Both factor indices are proved members of internal two. -/
theorem baireRowsSquare_mem {F : V} (hF : F ∈ˢ bairePower (vsucc (vsucc empty))) :
    baireRowsSquare F ∈ˢ prod (baireSpace : V) baireSpace :=
  kpair_mem_prod.mpr ⟨function_value_mem (mem_functionSet.mp hF) (mem_two_iff.mpr (Or.inl rfl)),
    function_value_mem (mem_functionSet.mp hF) (mem_two_iff.mpr (Or.inr rfl))⟩

/-- **Source:** Jech, Chapter 4, two-row inverse identities, p.45.
**Statement:** Recovering the pair after forming its row family returns the original pair.
**Proof:** The zero and one graph values are its two coordinates.
**Formalization:** The pair belongs to the actual Cartesian-product carrier. -/
theorem baireRowsSquare_rows {p : V} (hp : p ∈ˢ prod (baireSpace : V) baireSpace) :
    baireRowsSquare (baireSquareRows p) = p := by
  obtain ⟨f, _, g, _, rfl⟩ := mem_prod.mp hp
  unfold baireRowsSquare baireSquareRows
  rw [value_graph_on _ _ (mem_two_iff.mpr (Or.inl rfl)),
    value_graph_on _ _ (mem_two_iff.mpr (Or.inr rfl)),
    baireSquareFactor_zero, baireSquareFactor_one, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, two-row inverse identities, p.45.
**Statement:** Re-forming the row family of a recovered pair returns the original two-row function.
**Proof:** Compare its values at the two possible indices.
**Formalization:** Function extensionality gives equality of the internal graphs. -/
theorem baireSquareRows_square {F : V} (hF : F ∈ˢ bairePower (vsucc (vsucc empty))) :
    baireSquareRows (baireRowsSquare F) = F := by
  apply graph_eq_by_values (mem_functionSet.mp hF)
  intro i hi
  rcases mem_two_iff.mp hi with rfl | rfl
  · rw [baireSquareFactor_zero, baireRowsSquare, pairFirst_kpair]
  · rw [baireSquareFactor_one, baireRowsSquare, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, two-row coordinate agreement, p.45.
**Statement:** Forming the row family preserves each factor-position observation.
**Proof:** Evaluate the graph at its factor index.
**Formalization:** The paired index lies in two times omega. -/
theorem bairePowerObservation_rows (p : V) {q : V} (hq : q ∈ˢ prod (vsucc (vsucc empty)) (omega : V)) :
    bairePowerObservation (baireSquareRows p) q = baireSquareObservation p q := by
  obtain ⟨i, hi, j, _, rfl⟩ := mem_prod.mp hq
  unfold bairePowerObservation baireSquareObservation baireSquareRows
  rw [pairFirst_kpair, pairSecond_kpair, value_graph_on _ _ hi]

/-- **Source:** Jech, Chapter 4, two-row coordinate agreement, p.45.
**Statement:** Recovering the ordered pair preserves every row-column observation.
**Proof:** Split the factor index into zero and one.
**Formalization:** The identity holds without imposing values outside the two-row domain. -/
theorem baireSquareObservation_square (F : V) {q : V} (hq : q ∈ˢ prod (vsucc (vsucc empty)) (omega : V)) :
    baireSquareObservation (baireRowsSquare F) q = bairePowerObservation F q := by
  obtain ⟨i, hi, j, _, rfl⟩ := mem_prod.mp hq
  unfold baireSquareObservation bairePowerObservation
  rw [pairFirst_kpair, pairSecond_kpair]
  rcases mem_two_iff.mp hi with rfl | rfl
  · rw [baireSquareFactor_zero, baireRowsSquare, pairFirst_kpair]
  · rw [baireSquareFactor_one, baireRowsSquare, pairSecond_kpair]

/-!
## Exercise 4.17(i) — interleaving two Baire points

**Statement.** Show that $\mathcal N\times\mathcal N$ is homeomorphic
to $\mathcal N$.

The map interleaves the two sequences: the first supplies positions
$0,2,4,\ldots$, and the second supplies positions $1,3,5,\ldots$.
Its inverse separates even and odd positions. Both directions preserve
finite observations, so the bijection is a homeomorphism for the
verified binary product topology.

<details class="proof" markdown="1">
<summary>Solution</summary>

Represent the ordered pair as a two-row function and flatten it with
the proved parity index bijection. Conversely reshape a Baire point
using that bijection and recover the two rows as an ordered pair.
The two previously proved inverse identities cancel the row conversion
and the coordinate rearrangement. For continuity, an output coordinate
reads the source coordinate selected by the parity decoder; in the
reverse direction a row-column coordinate reads its parity code.
Thus every coordinate-cell preimage is open in both directions.

</details>
-/

/-- **Source:** Jech, Chapter 4, explicit map in Exercise 4.17(i), p.45.
**Definition:** Interleave a pair of Baire points by parity-index flattening of its rows.
**Rationale:** The first factor supplies even coordinates and the second supplies odd ones.
**Formalization:** The output is an actual graph on omega. -/
noncomputable def baireInterleave (p : V) : V :=
  baireFlatten (vsucc (vsucc empty)) parityIndexMap (baireSquareRows p)

/-- **Source:** Jech, Chapter 4, inverse map in Exercise 4.17(i), p.45.
**Definition:** Split a Baire point into the pair of its parity-indexed rows.
**Rationale:** This recovers the even and odd subsequences.
**Formalization:** Reshaping constructs the rows before forming their internal ordered pair. -/
noncomputable def baireDeinterleave (f : V) : V :=
  baireRowsSquare (baireReshape (vsucc (vsucc empty)) parityIndexMap f)

/-- **Source:** Jech, Chapter 4, explicit interleaving coordinate law,
Exercise 4.17(i), p.45. **Statement:** At the code of row i and position n,
the interleaved point reads precisely that factor's nth value.
**Proof:** The inverse parity map decodes the encoded pair, then row evaluation returns the original value.
**Formalization:** Together with parityIndex's definition this is the exact even–odd formula. -/
theorem baireInterleave_coordinate (p : V) {i n : V}
    (hi : i ∈ˢ (vsucc (vsucc empty) : V)) (hn : n ∈ˢ (omega : V)) :
    value (baireInterleave p) (parityIndex (kpair i n)) = value (baireSquareFactor p i) n := by
  have hp := kpair_mem_prod.mpr ⟨hi, hn⟩
  have hcode : value (parityIndexMap : V) (kpair i n) = parityIndex (kpair i n) :=
    value_boundedGraph hp (parityIndex_mem _)
  rw [baireInterleave, ← hcode,
    baireFlatten_value _ _ _ (function_value_mem (parityIndexMap_bijection (V := V)).1 hp),
    bijection_inverse_value (parityIndexMap_bijection (V := V)) hp,
    bairePowerObservation_rows p hp, baireSquareObservation, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, explicit homeomorphism in Exercise 4.17(i),
p.45. **Definition:** The binary-product homeomorphism is the graph of interleaving.
**Rationale:** It gives the source's equivalence by a specified coordinate formula.
**Formalization:** The graph has the actual Cartesian product as its source carrier. -/
noncomputable def baireInterleaveMap : V := graph (prod baireSpace baireSpace) baireInterleave

/-- **Source:** Jech, Chapter 4, Exercise 4.17(i), p.45.
**Statement:** The interleaving graph is a homeomorphism from the Baire square to Baire space.
**Proof:** Parity decoding gives the explicit inverse; the coordinate-reading
criterion proves continuity of each assignment graph.
**Formalization:** The square topology has the proved standard product universal property. -/
theorem baireInterleaveMap_homeomorphism :
    IsHomeomorphismFrom (baireInterleaveMap : V) (prod baireSpace baireSpace)
      baireSquareTopology baireSpace baireTopology := by
  have he := parityIndexMap_bijection (V := V)
  have hF : ∀ p, p ∈ˢ prod (baireSpace : V) baireSpace → baireInterleave p ∈ˢ (baireSpace : V) :=
    fun _ hp => baireFlatten_mem he (baireSquareRows_mem hp)
  have hG : ∀ f, f ∈ˢ (baireSpace : V) → baireDeinterleave f ∈ˢ prod (baireSpace : V) baireSpace :=
    fun _ hf => baireRowsSquare_mem (baireReshape_mem he hf)
  have hGF : ∀ p, p ∈ˢ prod (baireSpace : V) baireSpace → baireDeinterleave (baireInterleave p) = p := by
    intro p hp
    unfold baireDeinterleave baireInterleave
    rw [baireReshape_flatten he (baireSquareRows_mem hp), baireRowsSquare_rows hp]
  have hFG : ∀ f, f ∈ˢ (baireSpace : V) → baireInterleave (baireDeinterleave f) = f := by
    intro f hf
    unfold baireInterleave baireDeinterleave
    rw [baireSquareRows_square (baireReshape_mem he hf), baireFlatten_reshape he hf]
  have hFc : IsContinuousFrom (graph (prod (baireSpace : V) baireSpace) baireInterleave)
      (prod baireSpace baireSpace) baireSquareTopology baireSpace baireTopology := by
    rw [baireTopology_eq_observation]
    apply observation_graph_continuous _ (value (Jech.Chapter01.inverse parityIndexMap)) hF
      (fun n hn => function_value_mem (inverse_isBijectionFrom he).1 hn)
    intro p _ n hn
    rw [baireInterleave, baireFlatten_value _ _ _ hn]
    exact bairePowerObservation_rows p (function_value_mem (inverse_isBijectionFrom he).1 hn)
  have hGc : IsContinuousFrom (graph (baireSpace : V) baireDeinterleave)
      baireSpace baireTopology (prod baireSpace baireSpace) baireSquareTopology := by
    rw [baireTopology_eq_observation]
    apply observation_graph_continuous _ (value parityIndexMap) hG
      (fun p hp => function_value_mem he.1 hp)
    intro f _ p hp
    rw [baireDeinterleave, baireSquareObservation_square _ hp]
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_prod.mp hp
    exact baireReshape_value _ _ hi hj
  exact graph_homeomorphism_of_inverses _ _ hF hG hGF hFG hFc hGc

/-- **Source:** Jech, Chapter 4, Exercise 4.17(i), p.45.
**Statement:** The binary product of Baire space is homeomorphic to Baire space.
**Proof:** Use the explicitly constructed parity-interleaving graph.
**Formalization:** Both topologies and the inverse continuity proof are included. -/
theorem baire_square_homeomorphic :
    Homeomorphic (prod (baireSpace : V) baireSpace) baireSquareTopology baireSpace baireTopology :=
  ⟨baireInterleaveMap, baireInterleaveMap_homeomorphism⟩

/-!
## Exercise 4.17(ii) — countably many Baire factors

**Statement.** Show that $\mathcal N^\omega$ is homeomorphic to
$\mathcal N$.

The canonical bijection $\Gamma:\omega\times\omega\to\omega$
constructed in Chapter 3 supplies the coordinate code. Flattening an
array reads its $(i,j)$ entry at position $\Gamma(i,j)$; reshaping
reverses the same indexing. The topology is the product topology just
characterized by its component projections.

<details class="proof" markdown="1">
<summary>Solution</summary>

The natural-square case of the canonical-pairing theorem proves that
$\Gamma$ has exact range omega. Apply the general reshape/flatten
homeomorphism theorem with $I=\omega$ and this specified bijection.
Each finite target condition becomes finitely many conditions on
entries of the array, and the inverse has the same property.

</details>
-/

/-- **Source:** Jech, Chapter 4, Exercise 4.17(ii), p.45.
**Definition:** The countable-power homeomorphism flattens rows using the
canonical natural-pair enumeration from Chapter 3.
**Rationale:** Its coordinate rule is fixed, rather than selected from an existence assertion.
**Formalization:** The map is an actual graph on the internal countable Baire-power carrier. -/
noncomputable def baireCountablePowerMap : V :=
  graph (bairePower omega) (baireFlatten omega (canonicalGammaMap omega))

/-- **Source:** Jech, Chapter 4, Exercise 4.17(ii), p.45.
**Statement:** The canonical flattening graph is a homeomorphism from
the countable product of Baire space to Baire space.
**Proof:** The canonical omega-square code is a bijection, so apply the
proved coordinate rearrangement theorem.
**Formalization:** Includes the actual product topology and continuity of the inverse graph. -/
theorem baireCountablePowerMap_homeomorphism :
    IsHomeomorphismFrom (baireCountablePowerMap : V) (bairePower omega)
      (bairePowerTopology omega) baireSpace baireTopology := by
  have he := (canonicalGammaMap_isomorphism (ordinal_omega (V := V))).1
  rw [canonicalSquareType_omega] at he
  exact (bairePower_homeomorphisms he).2

/-- **Source:** Jech, Chapter 4, Exercise 4.17(ii), p.45.
**Statement:** The countable Baire product is homeomorphic to Baire space.
**Proof:** Use the specified canonical flattening graph.
**Formalization:** This is the source's topological equivalence with both internal carriers displayed. -/
theorem baire_countablePower_homeomorphic :
    Homeomorphic (bairePower (omega : V)) (bairePowerTopology omega) baireSpace baireTopology :=
  ⟨baireCountablePowerMap, baireCountablePowerMap_homeomorphism⟩

end Jech.Chapter04
