import Jech.Chapter08.SmallSubsetBasis

/-!
# Projection and lifting of stationary families

## Changing the ambient set

Suppose $A\subseteq B$ and $|A|\ge\kappa$. A point
$x\in P_\kappa(B)$ projects to $x\cap A\in P_\kappa(A)$.
For a family $X$ of points over $B$, write
$X\mathbin{\upharpoonright}A=\{x\cap A:x\in X\}$.
For a family $Y$ over $A$, its **lifting** to $B$ consists
of all small $x\subseteq B$ whose intersection with $A$
belongs to $Y$.

**Theorem 8.27 (Menas).** Projecting a stationary family from
$B$ to $A$ preserves stationarity. Lifting a stationary family
from $A$ to $B$ also preserves stationarity.

The two directions rest on different club facts. Lifting a
club gives a club directly. A projected club need not itself
be presented as closed by the definition; what the argument
provides is a club contained in its projection. The finite-support
basis and least closure hulls supply this second fact.

<details class="proof" markdown="1">
<summary>Projection, lifting, and the closure-hull identity</summary>

To extend a small $x\subseteq B$ into the lift of a club
$C$ over $A$, extend $x\cap A$ to some $y\in C$ and take
$x\cup y$. Its projection is exactly $y$. Increasing unions
commute with intersection with $A$, so the lift is closed.
Meeting this lifted club proves the stationary projection claim.

For the converse, take a closure-point club $C_f$ contained
in a given club over $B$. For a finite $e\subseteq A$, let
$g(e)$ be the intersection with $A$ of the least $f$-closed
set containing $e$. Then

$$C_f\mathbin{\upharpoonright}A=C_g.$$

One inclusion follows from leastness of the hull. For the other,
if $y\in C_g$, form the $f$-hull of $y$. Every point of this
hull comes from the hull of a finite subset of $y$. Its
intersection with $A$ is therefore already in $y$, by the
$g$-closure of $y$. Thus the hull projects to exactly $y$.
The club $C_g$ lies in the original club's projection. Meeting
it with a stationary family over $A$ proves that the lift meets
every club over $B$.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, projection of small-subset families, p.102.
**Definition:** Project a family to A by taking the intersections of all its members with A.
**Rationale:** This is the source's ambient-set restriction operation on families of points.
**Formalization:** Replacement forms the actual family of intersections. -/
noncomputable def smallSubsetProjection (A S : V) : V := image (fun x => inter x A) S

/-- **Source:** Jech, Chapter 8, lifting of small-subset families, p.102.
**Definition:** Lift S from A to B by retaining the small subsets of B whose intersection with A is in S.
**Rationale:** Lifting tests only the portion of a point lying in the smaller ambient set.
**Formalization:** Separation is performed inside the exact canonical P_kappa(B) carrier. -/
noncomputable def smallSubsetLift (hAC : AxiomOfChoice V) (k A B S : V) : V :=
  sep (smallCardinalSubsets hAC B k) (fun x => inter x A ∈ˢ S)

/-- **Source:** Jech, Chapter 8, projection membership, p.102.
**Statement:** A projected point is the intersection with A of an actual member of the original family.
**Proof:** Expand Replacement-image membership.
**Formalization:** Retains an explicit original-point witness. -/
theorem mem_smallSubsetProjection {A S y : V} :
    y ∈ˢ smallSubsetProjection A S ↔ ∃ x, x ∈ˢ S ∧ y = inter x A := mem_image

/-- **Source:** Jech, Chapter 8, lifting membership, p.102.
**Statement:** A lifted point is small over B and projects to a member of S.
**Proof:** Expand Separation.
**Formalization:** Both parts of the membership condition are explicit. -/
theorem mem_smallSubsetLift (hAC : AxiomOfChoice V) {k A B S x : V} :
    x ∈ˢ smallSubsetLift hAC k A B S ↔ x ∈ˢ smallCardinalSubsets hAC B k ∧ inter x A ∈ˢ S := mem_sep

/-- **Source:** Jech, Chapter 8, carrier bounds for projection, p.102.
**Statement:** Intersecting a small point with any set gives a small point over that set.
**Proof:** The intersection is included in the original point, so its cardinality cannot increase.
**Formalization:** Requires only cardinal ordinalhood and the original smallness bound. -/
theorem smallSubset_inter_mem (hAC : AxiomOfChoice V) {k A B x : V}
    (hk : IsCardinal k) (hx : x ∈ˢ smallCardinalSubsets hAC B k) :
    inter x A ∈ˢ smallCardinalSubsets hAC A k := by
  refine (mem_smallCardinalSubsets hAC).mpr ⟨inter_subset_right _ _, ?_⟩
  have hxk := ((mem_smallCardinalSubsets hAC).mp hx).2
  have hle := cardinality_mono hAC (inter_subset_left x A)
  rcases ((cardinality_isCardinal hAC (inter x A)).ordinal.subset_iff
    (cardinality_isCardinal hAC x).ordinal).mp hle with he | hm
  · exact he.symm ▸ hxk
  · exact hk.ordinal.transitive _ _ hxk hm

/-- **Source:** Jech, Chapter 8, changing the ambient bound of a small point, p.102.
**Statement:** A small subset of A remains small over every ambient B containing A.
**Proof:** Only the carrier inclusion changes; its cardinality bound stays the same.
**Formalization:** Uses the same actual point and the same cardinality representative. -/
theorem smallSubset_mem_larger (hAC : AxiomOfChoice V) {k A B x : V}
    (hAB : A ⊆ˢ B) (hx : x ∈ˢ smallCardinalSubsets hAC A k) :
    x ∈ˢ smallCardinalSubsets hAC B k := by
  have h := (mem_smallCardinalSubsets hAC).mp hx
  exact (mem_smallCardinalSubsets hAC).mpr ⟨Subset.trans h.1 hAB, h.2⟩

private theorem smallProjection_chain_inter {a s A : V} (hs : IsFunctionOn s a) :
    sequenceSup (graph a (fun i => inter (value s i) A)) = inter (sequenceSup s) A := by
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨i, hi, hzi⟩ := (mem_sequenceSup (graph_isFunction a _)).mp hz
    rw [dom_graph] at hi
    rw [value_graph_on a _ hi] at hzi
    exact mem_inter.mpr ⟨(mem_sequenceSup hs.1).mpr
      ⟨i, hs.2.symm ▸ hi, (mem_inter.mp hzi).1⟩, (mem_inter.mp hzi).2⟩
  · intro hz
    have hz' := mem_inter.mp hz
    obtain ⟨i, hi, hzi⟩ := (mem_sequenceSup hs.1).mp hz'.1
    have hia := hs.2 ▸ hi
    apply (mem_sequenceSup (graph_isFunction a _)).mpr
    refine ⟨i, (dom_graph a _).symm ▸ hia, ?_⟩
    rw [value_graph_on a _ hia]
    exact mem_inter.mpr ⟨hzi, hz'.2⟩

/-- **Source:** Jech, Chapter 8, club lifting in Theorem 8.27(i), p.102.
**Statement:** Lifting a club from A to B gives a club when A is included in B and has size at least k.
**Proof:** Increasing unions commute with intersection; above a point x, extend its projection to a club point y and use x union y.
**Formalization:** Proves closedness and unboundedness of the actual lifted carrier, including exact projection of the extension. -/
theorem smallSubsetLift_isClub (hAC : AxiomOfChoice V) {k A B C : V}
    (hk : IsRegularCardinal k) (hlarge : CardinalLE k A) (hAB : A ⊆ˢ B)
    (hC : IsClubOnSmallSubsets hAC k A C) :
    IsClubOnSmallSubsets hAC k B (smallSubsetLift hAC k A B C) := by
  have hlargeB := hlarge.trans (cardinalLE_of_subset hAB)
  refine ⟨⟨sep_subset, ?_⟩, ?_⟩
  · intro a s ha han hak hs hm
    have hsP : IsFunctionFrom s a (smallCardinalSubsets hAC B k) :=
      ⟨hs.1, hs.2.1, Subset.trans hs.2.2 sep_subset⟩
    refine (mem_smallSubsetLift hAC).mpr
      ⟨smallSubsets_sequenceUnion_mem hAC hk hlargeB ha hak hsP, ?_⟩
    let t := graph a (fun i => inter (value s i) A)
    have ht : IsFunctionFrom t a C := graph_isFunctionFrom
      (fun i hi => ((mem_smallSubsetLift hAC).mp (function_value_mem hs hi)).2)
    have htm : IsInclusionIncreasing t a := by
      intro i hi j hj hij
      rw [show value t i = inter (value s i) A from value_graph_on a _ hi,
        show value t j = inter (value s j) A from value_graph_on a _ hj]
      intro z hz
      exact mem_inter.mpr ⟨hm i hi j hj hij z (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩
    have hc := hC.chain_union ha han hak ht htm
    rw [show sequenceSup t = inter (sequenceSup s) A from smallProjection_chain_inter ⟨hs.1, hs.2.1⟩] at hc
    exact hc
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hC.unbounded (inter x A) (smallSubset_inter_mem hAC hk.1 hx)
    have hyA := ((mem_smallCardinalSubsets hAC).mp (hC.subset y hy)).1
    have hzP := (smallCardinalSubsets_kappaComplete hAC hk hlargeB).union_mem hx
      (smallSubset_mem_larger hAC hAB (hC.subset y hy))
    have he : inter (binUnion x y) A = y := by
      apply ext
      intro z
      constructor
      · intro hz
        have hz' := mem_inter.mp hz
        rcases mem_binUnion.mp hz'.1 with hzx | hzy
        · exact hxy z (mem_inter.mpr ⟨hzx, hz'.2⟩)
        · exact hzy
      · intro hz
        exact mem_inter.mpr ⟨mem_binUnion.mpr (Or.inr hz), hyA z hz⟩
    exact ⟨binUnion x y, (mem_smallSubsetLift hAC).mpr ⟨hzP, he.symm ▸ hy⟩,
      subset_binUnion_left _ _⟩

/-- **Source:** Jech, Chapter 8, Theorem 8.27(i), p.102.
**Statement:** Projecting a stationary small-subset family to a smaller ambient set of size at least k preserves stationarity.
**Proof:** Lift each club over A to a club over B, meet it with the original stationary family, and project the meeting point.
**Formalization:** Supplies an actual projected point and verifies the small-subset carrier bound. -/
theorem theorem_8_27_i (hAC : AxiomOfChoice V) {k A B S : V}
    (hk : IsRegularCardinal k) (hlarge : CardinalLE k A) (hAB : A ⊆ˢ B)
    (hS : IsStationaryOnSmallSubsets hAC k B S) :
    IsStationaryOnSmallSubsets hAC k A (smallSubsetProjection A S) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_smallSubsetProjection.mp hy
    exact smallSubset_inter_mem hAC hk.1 (hS.subset x hx)
  · intro C hC
    obtain ⟨x, hxS, hxC⟩ := hS.meets _ (smallSubsetLift_isClub hAC hk hlarge hAB hC)
    exact ⟨inter x A, mem_smallSubsetProjection.mpr ⟨x, hxS, rfl⟩,
      ((mem_smallSubsetLift hAC).mp hxC).2⟩

/-- **Source:** Jech, Chapter 8, projected closure operation in Theorem 8.27(ii), p.102.
**Definition:** On a finite subset of A, take its least f-closure hull and intersect that hull with A.
**Rationale:** This operation describes exactly the projections of f-closed points.
**Formalization:** The operation is an actual graph on the existing finite-subset carrier. -/
noncomputable def projectedClosureOperation (A f : V) : V :=
  graph (finiteSubsets A) (fun e => inter (finiteClosureHull f e) A)

/-- **Source:** Jech, Chapter 8, evaluation of the projected operation, p.102.
**Statement:** The value of the projected operation at a finite support is its hull intersected with A.
**Proof:** Evaluate the defining graph at a domain member.
**Formalization:** Retains the exact support-domain condition. -/
theorem value_projectedClosureOperation {A f e : V} (he : e ∈ˢ finiteSubsets A) :
    value (projectedClosureOperation A f) e = inter (finiteClosureHull f e) A :=
  value_graph_on (finiteSubsets A) _ he

/-- **Source:** Jech, Chapter 8, smallness of the projected closure operation, p.102.
**Statement:** The projected operation is a function from finite subsets of A to P_kappa(A).
**Proof:** A finite support is small over B, its least f-hull is small over B, and intersection preserves smallness.
**Formalization:** Checks the actual graph's full codomain rather than assuming hulls remain small. -/
theorem projectedClosureOperation_isFunctionFrom (hAC : AxiomOfChoice V) {k A B f : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hlarge : CardinalLE k A) (hAB : A ⊆ˢ B)
    (hf : IsFunctionFrom f (finiteSubsets B) (smallCardinalSubsets hAC B k)) :
    IsFunctionFrom (projectedClosureOperation A f) (finiteSubsets A) (smallCardinalSubsets hAC A k) := by
  apply graph_isFunctionFrom
  intro e he
  have heP := smallSubset_mem_larger hAC hAB (finiteSubset_mem_smallSubsets hAC hk he)
  have hh := finiteClosureHull_mem hAC hk hu (hlarge.trans (cardinalLE_of_subset hAB)) hf heP
  exact smallSubset_inter_mem hAC hk.1 ((mem_smallSubsetClosurePoints hAC).mp hh).1

/-- **Source:** Jech, Chapter 8, exact closure-point projection identity in Theorem 8.27, p.102.
**Statement:** The projection of C_f to A is exactly the closure-point family of the operation formed from finite-seed f-hulls.
**Proof:** Leastness proves one direction; the finite-support decomposition of the hull of a projected-closed point proves the reverse direction.
**Formalization:** Proves the literal equality of the source's two actual internal families, including empty supports. -/
theorem smallSubsetClosurePoints_projection (hAC : AxiomOfChoice V) {k A B f : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hlarge : CardinalLE k A) (hAB : A ⊆ˢ B)
    (hf : IsFunctionFrom f (finiteSubsets B) (smallCardinalSubsets hAC B k)) :
    smallSubsetProjection A (smallSubsetClosurePoints hAC k B f) =
      smallSubsetClosurePoints hAC k A (projectedClosureOperation A f) := by
  have hlargeB := hlarge.trans (cardinalLE_of_subset hAB)
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_smallSubsetProjection.mp hy
    have hx' := (mem_smallSubsetClosurePoints hAC).mp hx
    refine (mem_smallSubsetClosurePoints hAC).mpr ⟨smallSubset_inter_mem hAC hk.1 hx'.1, ?_⟩
    intro e he
    have he' := mem_finiteSubsets.mp he
    have heA : e ∈ˢ finiteSubsets A := mem_finiteSubsets.mpr
      ⟨Subset.trans he'.1 (inter_subset_right _ _), he'.2⟩
    rw [value_projectedClosureOperation heA]
    have hH := finiteClosureHull_least (Subset.trans he'.1 (inter_subset_left _ _)) hx'.2
    intro z hz
    exact mem_inter.mpr ⟨hH z (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩
  · intro hy
    have hy' := (mem_smallSubsetClosurePoints hAC).mp hy
    have hyA := ((mem_smallCardinalSubsets hAC).mp hy'.1).1
    have hyB := smallSubset_mem_larger hAC hAB hy'.1
    have hh := finiteClosureHull_mem hAC hk hu hlargeB hf hyB
    refine mem_smallSubsetProjection.mpr ⟨finiteClosureHull f y, hh, ?_⟩
    apply ext
    intro z
    constructor
    · intro hz
      exact mem_inter.mpr ⟨subset_finiteClosureHull f y z hz, hyA z hz⟩
    · intro hz
      have hz' := mem_inter.mp hz
      rw [finiteClosureHull_finite_supports hAC hk hu hlargeB hf hyB] at hz'
      obtain ⟨w, hw, hzw⟩ := mem_sUnion.mp hz'.1
      obtain ⟨e, he, rfl⟩ := mem_image.mp hw
      have he' := mem_finiteSubsets.mp he
      have heA : e ∈ˢ finiteSubsets A := mem_finiteSubsets.mpr ⟨Subset.trans he'.1 hyA, he'.2⟩
      have hc := hy'.2 e he
      rw [value_projectedClosureOperation heA] at hc
      exact hc z (mem_inter.mpr ⟨hzw, hz'.2⟩)

/-- **Source:** Jech, Chapter 8, club projection step in Theorem 8.27(ii), p.102.
**Statement:** The projection of a club over B contains a club over A.
**Proof:** Refine the club to C_f, then use the exact projection identity to identify a contained C_g.
**Formalization:** Returns the actual contained club and its inclusion into the original projected family. -/
theorem smallSubsetProjection_containsClub (hAC : AxiomOfChoice V) {k A B C : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hlarge : CardinalLE k A) (hAB : A ⊆ˢ B)
    (hC : IsClubOnSmallSubsets hAC k B C) :
    ∃ D, IsClubOnSmallSubsets hAC k A D ∧ D ⊆ˢ smallSubsetProjection A C := by
  obtain ⟨f, hf, hfC, _⟩ := lemma_8_26 hAC hk hu (hlarge.trans (cardinalLE_of_subset hAB)) hC
  refine ⟨smallSubsetClosurePoints hAC k A (projectedClosureOperation A f),
    smallSubsetClosurePoints_isClub hAC hk hu hlarge
      (projectedClosureOperation_isFunctionFrom hAC hk hu hlarge hAB hf), ?_⟩
  intro y hy
  rw [← smallSubsetClosurePoints_projection hAC hk hu hlarge hAB hf] at hy
  obtain ⟨x, hx, he⟩ := mem_smallSubsetProjection.mp hy
  exact mem_smallSubsetProjection.mpr ⟨x, hfC x hx, he⟩

/-- **Source:** Jech, Chapter 8, Theorem 8.27(ii), p.102.
**Statement:** Lifting a stationary small-subset family from A to B preserves stationarity.
**Proof:** Project each club over B to a family containing a club over A, meet that contained club with the stationary source, and retain an original projected-point witness.
**Formalization:** Proves club meeting for the actual lifted carrier using the full closure-basis theorem. -/
theorem theorem_8_27_ii (hAC : AxiomOfChoice V) {k A B S : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hlarge : CardinalLE k A) (hAB : A ⊆ˢ B)
    (hS : IsStationaryOnSmallSubsets hAC k A S) :
    IsStationaryOnSmallSubsets hAC k B (smallSubsetLift hAC k A B S) := by
  refine ⟨sep_subset, ?_⟩
  intro C hC
  obtain ⟨D, hD, hDC⟩ := smallSubsetProjection_containsClub hAC hk hu hlarge hAB hC
  obtain ⟨y, hyS, hyD⟩ := hS.meets D hD
  obtain ⟨x, hxC, he⟩ := mem_smallSubsetProjection.mp (hDC y hyD)
  exact ⟨x, (mem_smallSubsetLift hAC).mpr ⟨hC.subset x hxC, he ▸ hyS⟩, hxC⟩

end Jech.Chapter08
