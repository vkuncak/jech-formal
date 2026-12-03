import Jech.Chapter04.Topology
import Jech.Chapter04.DedekindCompletion
import Jech.Chapter03.OrdinalSelections

/-!
# Intervals, countable bases, and the countable chain condition

## The open sets of an ordered line

An open interval consists of the carrier points strictly between two
endpoints. In an order without endpoints, these intervals cover the whole
carrier. The intersection of two intervals containing a point contains
another such interval: keep the larger left endpoint and the smaller right
endpoint. The resulting interval family therefore generates a topology.
A set is open precisely when it contains an interval around each of its points.

If a subset $D$ is order-dense, the endpoints can be chosen in $D$.
Starting with an interval around $x$, choose a point of $D$ between its
left endpoint and $x$, and another between $x$ and its right endpoint.
This produces a smaller interval whose endpoints lie in $D$. Thus the
intervals with endpoints in $D$ form a basis for the same topology.
When $D$ is at most countable, so is this basis, because it is an image
of $D\times D$.

<details class="proof" markdown="1">
<summary>Proof of the interval basis assertions</summary>

For coverage, choose a dense-subset point below and above the given point;
these exist by density and the absence of endpoints. For intersection
refinement, both candidate left endpoints are below the given point and
both right endpoints are above it. Their larger and smaller choices still
surround the point, and the resulting interval is contained in both original
intervals. Every interval is a carrier subset, so the basis is bounded by
the carrier power set. The topology construction from the preceding section
now applies.

The pointwise shrinking argument proves that restricting endpoints to the
dense subset does not change the open sets. A nonempty open set contains
an interval, which meets $D$ by order density. Hence the same $D$ is dense
in the topological sense as well.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, open intervals, pp.39–40.
**Definition:** The open interval between two endpoints consists of carrier
points strictly above the first and strictly below the second.
**Rationale:** Carrier restriction keeps every interval an internal bounded set.
**Formalization:** The definition also permits empty or reversed endpoint pairs. -/
noncomputable def orderInterval (r : V → V → Prop) (P a b : V) : V :=
  sep P (fun x => r a x ∧ r x b)

/-- **Source:** Jech, Chapter 4, open intervals, pp.39–40.
**Statement:** Interval membership is carrier membership and the two strict inequalities.
**Proof:** Apply Separation membership.
**Formalization:** No relation laws are required for this identity. -/
theorem mem_orderInterval {r : V → V → Prop} {P a b x : V} :
    x ∈ˢ orderInterval r P a b ↔ x ∈ˢ P ∧ r a x ∧ r x b := mem_sep

/-- **Source:** Jech, Chapter 4, rational-endpoint basis, p.40.
**Definition:** The interval basis with endpoints in D is the image of D squared
under the assignment sending an endpoint pair to its open interval.
**Rationale:** Different endpoint pairs may name the same interval without ambiguity.
**Formalization:** The interval family itself is an internal set. -/
noncomputable def intervalBasis (r : V → V → Prop) (P D : V) : V :=
  image (fun p => orderInterval r P (pairFirst p) (pairSecond p)) (prod D D)

/-- **Source:** Jech, Chapter 4, interval basis, p.40.
**Statement:** A basic interval is exactly an interval with both endpoints in D.
**Proof:** Decode its endpoint pair in the defining image.
**Formalization:** The endpoint witnesses are elements of the given internal set. -/
theorem mem_intervalBasis {r : V → V → Prop} {P D U : V} :
    U ∈ˢ intervalBasis r P D ↔ ∃ a, a ∈ˢ D ∧ ∃ b, b ∈ˢ D ∧ U = orderInterval r P a b := by
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := mem_image.mp h
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hp
    exact ⟨a, ha, b, hb, by simpa only [pairFirst_kpair, pairSecond_kpair] using he⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact mem_image.mpr ⟨kpair a b, kpair_mem_prod.mpr ⟨ha, hb⟩,
      by rw [pairFirst_kpair, pairSecond_kpair]⟩

/-- **Source:** Jech, Chapter 4, intersecting intervals, p.40.
**Statement:** Two basic intervals containing a point admit a basic interval
around that point contained in their intersection.
**Proof:** Keep the larger left endpoint and the smaller right endpoint.
**Formalization:** The selected endpoints are among the original four. -/
theorem intervalBasis_intersection {r : V → V → Prop} {P D U W x : V}
    (hP : IsLinearOrderOn r P) (hDP : D ⊆ˢ P)
    (hU : U ∈ˢ intervalBasis r P D) (hW : W ∈ˢ intervalBasis r P D)
    (hx : x ∈ˢ inter U W) :
    ∃ I, I ∈ˢ intervalBasis r P D ∧ x ∈ˢ I ∧ I ⊆ˢ inter U W := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_intervalBasis.mp hU
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_intervalBasis.mp hW
  obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
  obtain ⟨hxP, hax, hxb⟩ := mem_orderInterval.mp hx1
  obtain ⟨_, hcx, hxd⟩ := mem_orderInterval.mp hx2
  have hleft : ∃ l, l ∈ˢ D ∧ r l x ∧ (a = l ∨ r a l) ∧ (c = l ∨ r c l) := by
    rcases hP.trichotomy (hDP a ha) (hDP c hc) with h | h | h
    · exact ⟨c, hc, hcx, Or.inr h, Or.inl rfl⟩
    · exact ⟨c, hc, hcx, Or.inl h, Or.inl rfl⟩
    · exact ⟨a, ha, hax, Or.inl rfl, Or.inr h⟩
  have hright : ∃ u, u ∈ˢ D ∧ r x u ∧ (u = b ∨ r u b) ∧ (u = d ∨ r u d) := by
    rcases hP.trichotomy (hDP b hb) (hDP d hd) with h | h | h
    · exact ⟨b, hb, hxb, Or.inl rfl, Or.inr h⟩
    · exact ⟨b, hb, hxb, Or.inl rfl, Or.inl h⟩
    · exact ⟨d, hd, hxd, Or.inr h, Or.inl rfl⟩
  obtain ⟨l, hl, hlx, hal, hcl⟩ := hleft
  obtain ⟨u, hu, hxu, hub, hud⟩ := hright
  refine ⟨orderInterval r P l u, mem_intervalBasis.mpr ⟨l, hl, u, hu, rfl⟩,
    mem_orderInterval.mpr ⟨hxP, hlx, hxu⟩, ?_⟩
  intro z hz
  obtain ⟨hzP, hlz, hzu⟩ := mem_orderInterval.mp hz
  have haz : r a z := hal.elim (fun he => he ▸ hlz)
    (fun h => hP.trans (hDP a ha) (hDP l hl) hzP h hlz)
  have hcz : r c z := hcl.elim (fun he => he ▸ hlz)
    (fun h => hP.trans (hDP c hc) (hDP l hl) hzP h hlz)
  have hzb : r z b := hub.elim (fun he => he ▸ hzu)
    (fun h => hP.trans hzP (hDP u hu) (hDP b hb) hzu h)
  have hzd : r z d := hud.elim (fun he => he ▸ hzu)
    (fun h => hP.trans hzP (hDP u hu) (hDP d hd) hzu h)
  exact mem_inter.mpr ⟨mem_orderInterval.mpr ⟨hzP, haz, hzb⟩,
    mem_orderInterval.mpr ⟨hzP, hcz, hzd⟩⟩

/-- **Source:** Jech, Chapter 4, interval bases, p.40.
**Statement:** Intervals with endpoints in a dense subset form a basis family
in an endpoint-free linear order.
**Proof:** Density supplies surrounding endpoints; intersection refinement
uses the preceding maximum/minimum construction.
**Formalization:** All three bounded basis-family requirements are proved. -/
theorem intervalBasis_isBasisFamily {r : V → V → Prop} {P D : V}
    (hP : IsLinearOrderOn r P) (hno : HasNoEndpoints r P)
    (hD : IsDenseSubset r P D) : IsBasisFamily (intervalBasis r P D) P := by
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨a, _, b, _, rfl⟩ := mem_intervalBasis.mp hU
    exact mem_power.mpr sep_subset
  · intro x hx
    obtain ⟨a, ha, hax⟩ := hD.below hno hx
    obtain ⟨b, hb, hxb⟩ := hD.above hno hx
    exact ⟨orderInterval r P a b, mem_intervalBasis.mpr ⟨a, ha, b, hb, rfl⟩,
      mem_orderInterval.mpr ⟨hx, hax, hxb⟩⟩
  · intro U hU W hW x hx
    exact intervalBasis_intersection hP hD.1 hU hW hx

/-- **Source:** Jech, Chapter 4, the topology of the real line, p.40.
**Definition:** The order topology here is generated by the family of all
open intervals with carrier endpoints.
**Rationale:** Endpoint-free orders have interval neighborhoods at every point.
**Formalization:** Results using this presentation state the no-endpoint premise. -/
noncomputable def orderTopology (r : V → V → Prop) (P : V) : V :=
  topologyFromBasis P (intervalBasis r P P)

/-- **Source:** Jech, Chapter 4, interval topology, p.40.
**Statement:** An endpoint-free dense order has the indicated internal topology.
**Proof:** The carrier is dense in itself, so its interval family is a basis.
**Formalization:** The topology axioms follow from the checked basis theorem. -/
theorem orderTopology_isTopology {r : V → V → Prop} {P : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P) :
    IsTopologyOn (orderTopology r P) P := by
  apply topologyFromBasis_isTopology
  exact intervalBasis_isBasisFamily hP.toIsLinearOrderOn hno
    ⟨Subset.refl _, fun _ ha _ hb hab => hP.between ha hb hab⟩

/-- **Source:** Jech, Chapter 4, intervals as neighborhoods, p.40.
**Statement:** The carrier-endpoint intervals form a basis for the order topology.
**Proof:** Apply the generated-topology basis theorem.
**Formalization:** The basis consists of actual interval subsets. -/
theorem intervals_basis_orderTopology {r : V → V → Prop} {P : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P) :
    IsBasisOn (intervalBasis r P P) (orderTopology r P) P :=
  basis_topologyFromBasis (intervalBasis_isBasisFamily hP.toIsLinearOrderOn hno
    ⟨Subset.refl _, fun _ ha _ hb hab => hP.between ha hb hab⟩)

/-- **Source:** Jech, Chapter 4, rational-endpoint refinement, p.40.
**Statement:** Restricting interval endpoints to a dense subset still gives
a basis for the full order topology.
**Proof:** Shrink a carrier interval on both sides of the given point using density.
**Formalization:** No enumeration of the dense subset is needed for this assertion. -/
theorem dense_intervals_basis {r : V → V → Prop} {P D : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P)
    (hD : IsDenseSubset r P D) :
    IsBasisOn (intervalBasis r P D) (orderTopology r P) P := by
  have hB := intervals_basis_orderTopology hP hno
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_intervalBasis.mp hU
    exact hB.1 _ (mem_intervalBasis.mpr ⟨a, hD.1 a ha, b, hD.1 b hb, rfl⟩)
  · intro U hU
    obtain ⟨a, _, b, _, rfl⟩ := mem_intervalBasis.mp hU
    exact mem_power.mpr sep_subset
  · intro U hU x hx
    obtain ⟨W, hW, hxW, hWU⟩ := hB.2.2 U hU x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_intervalBasis.mp hW
    obtain ⟨hxP, hax, hxb⟩ := mem_orderInterval.mp hxW
    obtain ⟨l, hl, hal, hlx⟩ := hD.2 a ha x hxP hax
    obtain ⟨u, hu, hxu, hub⟩ := hD.2 x hxP b hb hxb
    refine ⟨orderInterval r P l u, mem_intervalBasis.mpr ⟨l, hl, u, hu, rfl⟩,
      mem_orderInterval.mpr ⟨hxP, hlx, hxu⟩, ?_⟩
    intro z hz
    obtain ⟨hzP, hlz, hzu⟩ := mem_orderInterval.mp hz
    exact hWU z (mem_orderInterval.mpr ⟨hzP,
      hP.trans ha (hD.1 l hl) hzP hal hlz,
      hP.trans hzP (hD.1 u hu) hb hzu hub⟩)

/-- **Source:** Jech, Chapter 4, rational-interval topology, p.40.
**Statement:** The dense-endpoint basis generates exactly the original order topology.
**Proof:** Apply uniqueness of the topology determined by a basis.
**Formalization:** Equality is between two internal families of subsets. -/
theorem orderTopology_eq_dense_basis {r : V → V → Prop} {P D : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P)
    (hD : IsDenseSubset r P D) :
    orderTopology r P = topologyFromBasis P (intervalBasis r P D) :=
  (topology_eq_from_basis (orderTopology_isTopology hP hno) (dense_intervals_basis hP hno hD)).symm

/-- **Source:** Jech, Chapter 4, countability of the rational interval basis, p.40.
**Statement:** The intervals with endpoints in an at most countable set
form an at most countable family.
**Proof:** Their family is an image of the countable endpoint-pair carrier.
**Formalization:** Empty intervals and duplicate names cause no difficulty. -/
theorem intervalBasis_atMostCountable (r : V → V → Prop) (P : V) {D : V}
    (hD : AtMostCountable D) : AtMostCountable (intervalBasis r P D) :=
  atMostCountable_image (atMostCountable_prod hD hD) _

/-- **Source:** Jech, Chapter 4, countable basis of the real line, p.40.
**Statement:** A dense endpoint-free order with an at most countable dense
subset has a second-countable order topology.
**Proof:** Its dense-endpoint interval basis is at most countable.
**Formalization:** Uses the explicit dense subset, not a choice from basic neighborhoods. -/
theorem orderTopology_secondCountable {r : V → V → Prop} {P D : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P)
    (hD : IsDenseSubset r P D) (hc : AtMostCountable D) :
    IsSecondCountable (orderTopology r P) P :=
  ⟨intervalBasis r P D, dense_intervals_basis hP hno hD, intervalBasis_atMostCountable r P hc⟩

/-- **Source:** Jech, Chapter 4, order and topological density, pp.39–40.
**Statement:** An order-dense subset is topologically dense in the order topology.
**Proof:** Refine a nonempty open set to an interval and use order density.
**Formalization:** Nonempty open sets are witnessed individually. -/
theorem orderDense_topologicallyDense {r : V → V → Prop} {P D : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P)
    (hD : IsDenseSubset r P D) : IsTopologicallyDense (orderTopology r P) P D := by
  classical
  refine ⟨hD.1, ?_⟩
  intro U hU hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨W, hW, hxW, hWU⟩ := (intervals_basis_orderTopology hP hno).2.2 U hU x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_intervalBasis.mp hW
  obtain ⟨hxP, hax, hxb⟩ := mem_orderInterval.mp hxW
  obtain ⟨d, hd, had, hdb⟩ := hD.2 a ha b hb (hP.trans ha hxP hb hax hxb)
  exact ⟨d, hWU d (mem_orderInterval.mpr ⟨hD.1 d hd, had, hdb⟩), hd⟩

/-- **Source:** Jech, Chapter 4, separability of the real line, p.40.
**Statement:** An at most countable order-dense subset witnesses separability.
**Proof:** The previous theorem makes it topologically dense.
**Formalization:** Preserves the supplied internal dense set. -/
theorem orderTopology_separable {r : V → V → Prop} {P D : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P)
    (hD : IsDenseSubset r P D) (hc : AtMostCountable D) :
    IsSeparable (orderTopology r P) P :=
  ⟨D, orderDense_topologicallyDense hP hno hD, hc⟩


/-!
## Disjoint intervals and Suslin's question

Suppose a linearly ordered set has a countable dense subset. A family
of pairwise disjoint nonempty open intervals is at most countable.
The reason is that each interval must use a different member of the
dense subset. To make that observation a specified function, label
the dense subset by natural numbers and assign each interval the
least label it contains.

<details class="proof" markdown="1">
<summary>Proof of the countable chain condition</summary>

For each member of the disjoint family, consider the natural labels
of its points from the dense subset. This is a nonempty set of natural
numbers, hence has a least member. Two family members with the same
least label contain the same labelled point, since the labelling is
injective. Pairwise disjointness then makes the two members equal.
The least-label assignment is therefore an internal injection of the
family into omega.

The argument applies to any disjoint family of sets meeting a fixed
at most countable set. In a separable topological space every nonempty
open set meets its dense subset, so the corresponding topological
countable chain condition follows as well.

</details>

The **countable chain condition** for an ordered line requires every
pairwise disjoint family of nonempty intervals to be at most countable.
The real line has this property because its rational points are dense.
**Suslin's problem** asks whether the other order properties of the real
line, together with this chain condition, already characterize its order:
is every nonempty complete dense linear order without endpoints satisfying
the countable chain condition isomorphic to the real order?

The source explains that this question is independent of the usual axioms
of set theory. Here the assertion is given a precise internal formulation.
Its truth or falsity is not an axiom of the development, and the source's
independence discussion is not counted as a proved model construction.
-/

/-- **Source:** Jech, Chapter 4, least rational label in the ccc argument, p.39.
**Statement:** A disjoint family meeting a fixed at most countable set is
at most countable.
**Proof:** Inject the meeting set into omega and assign each family member
the least label of a point it contains. A shared label gives a shared point.
**Formalization:** Replacement collects uniquely determined least labels;
no simultaneous arbitrary point selection is used. -/
theorem disjoint_family_meeting_countable {D S : V} (hD : AtMostCountable D)
    (hdis : PairwiseDisjoint S)
    (hmeet : ∀ A, A ∈ˢ S → ∃ x, x ∈ˢ D ∧ x ∈ˢ A) : AtMostCountable S := by
  classical
  obtain ⟨e, he⟩ := hD.cardinalLE
  let code := fun A => ordinalLeast omega (fun n => ∃ x, x ∈ˢ D ∧ x ∈ˢ A ∧ value e x = n)
  have hc : ∀ A, A ∈ˢ S → code A ∈ˢ (omega : V) ∧
      ∃ x, x ∈ˢ D ∧ x ∈ˢ A ∧ value e x = code A := by
    intro A hA
    obtain ⟨x, hxD, hxA⟩ := hmeet A hA
    have hs := ordinalLeast_spec ordinal_omega
      (fun n => ∃ x, x ∈ˢ D ∧ x ∈ˢ A ∧ value e x = n)
      ⟨value e x, function_value_mem he.1 hxD, x, hxD, hxA, rfl⟩
    exact ⟨hs.1, hs.2.1⟩
  apply atMostCountable_iff_cardinalLE_omega.mpr
  refine ⟨graph S code, graph_isInjectionFrom (fun A hA => (hc A hA).1) ?_⟩
  intro A B hA hB heq
  obtain ⟨x, hxD, hxA, hx⟩ := (hc A hA).2
  obtain ⟨y, hyD, hyB, hy⟩ := (hc B hB).2
  have hxy := he.value_injective hxD hyD (hx.trans (heq.trans hy.symm))
  subst y
  apply Classical.byContradiction
  intro hne
  exact hdis A B hA hB hne x hxA hyB

/-- **Source:** Jech, Chapter 4, countable chain condition, p.39.
**Definition:** Every disjoint internal family of nonempty open sets is at most countable.
**Rationale:** This is the topological form of the interval condition.
**Formalization:** The open family is bounded by the given internal topology. -/
def HasTopologicalCountableChainCondition (T : V) : Prop :=
  ∀ S, S ⊆ˢ T → PairwiseDisjoint S → (∀ U, U ∈ˢ S → U ≠ empty) → AtMostCountable S

/-- **Source:** Jech, Chapter 4, countable chain condition, p.39.
**Statement:** A separable space satisfies the topological countable chain condition.
**Proof:** Every nonempty open member meets the given countable dense set.
**Formalization:** Does not presume that a countable basis supplies a selected dense set. -/
theorem separable_countableChainCondition {T X : V} (hs : IsSeparable T X) :
    HasTopologicalCountableChainCondition T := by
  obtain ⟨D, hD, hc⟩ := hs
  intro S hST hdis hne
  apply disjoint_family_meeting_countable hc hdis
  intro U hU
  obtain ⟨x, hxU, hxD⟩ := hD.2 U (hST U hU) (hne U hU)
  exact ⟨x, hxD, hxU⟩

/-- **Source:** Jech, Chapter 4, Suslin's problem, p.39.
**Definition:** An ordered carrier satisfies ccc when every disjoint family
of nonempty intervals is at most countable.
**Rationale:** This is the source's proposed substitute for a countable dense subset.
**Formalization:** The family consists of actual subsets, so multiple endpoint names
for the same interval do not create artificial multiplicity. -/
def HasCountableChainCondition (r : V → V → Prop) (P : V) : Prop :=
  ∀ S, S ⊆ˢ intervalBasis r P P → PairwiseDisjoint S →
    (∀ U, U ∈ˢ S → U ≠ empty) → AtMostCountable S

/-- **Source:** Jech, Chapter 4, countable dense set implies ccc, p.39.
**Statement:** An endpoint-free dense order with an at most countable dense
subset satisfies the interval countable chain condition.
**Proof:** Its topology is separable and its intervals are open.
**Formalization:** The least-label proof works even when the dense set is finite. -/
theorem orderDense_countableChainCondition {r : V → V → Prop} {P D : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P)
    (hD : IsDenseSubset r P D) (hc : AtMostCountable D) :
    HasCountableChainCondition r P := by
  intro S hS hdis hne
  apply separable_countableChainCondition (orderTopology_separable hP hno hD hc) S
    (fun U hU => (intervals_basis_orderTopology hP hno).1 U (hS U hU)) hdis hne

/-- **Source:** Jech, Chapter 4, the topology of R, p.40.
**Definition:** The real topology is the interval topology on the actual
rational-cut real carrier.
**Rationale:** This is the order presentation of the source's usual real topology.
**Formalization:** Equality with the arithmetic metric topology is a separate bridge. -/
noncomputable def realTopology : V := orderTopology RealLT realSet

/-- **Source:** Jech, Chapter 4, topology of R, p.40.
**Statement:** The real interval family defines a topology on the real carrier.
**Proof:** The rational-cut real order is dense and has no endpoints.
**Formalization:** Supplies the topology laws for the defined internal object. -/
theorem real_topology : IsTopologyOn (realTopology : V) realSet :=
  orderTopology_isTopology real_dense real_noEndpoints

/-- **Source:** Jech, Chapter 4, rational interval basis, p.40.
**Statement:** Real intervals with rational-image endpoints form a basis.
**Proof:** The principal rational cuts are order-dense in the completion.
**Formalization:** Endpoints are actual real cuts representing rationals. -/
theorem rational_intervals_basis :
    IsBasisOn (intervalBasis RealLT (realSet : V) rationalRealImage) realTopology realSet :=
  dense_intervals_basis real_dense real_noEndpoints rationalRealImage_dense

/-- **Source:** Jech, Chapter 4, countable basis of R, p.40.
**Statement:** The real interval topology is second countable.
**Proof:** Its rational-endpoint interval basis is an image of a countable square.
**Formalization:** Uses the checked countability of the internal rational image. -/
theorem real_secondCountable : IsSecondCountable (realTopology : V) realSet :=
  orderTopology_secondCountable real_dense real_noEndpoints rationalRealImage_dense
    (Or.inr rationalRealImage_countable)

/-- **Source:** Jech, Chapter 4, separability of R, p.40.
**Statement:** The real interval topology has the rational-image set as a countable dense subset.
**Proof:** Translate the already proved order density into topological density.
**Formalization:** The subset witness is explicit. -/
theorem real_separable : IsSeparable (realTopology : V) realSet :=
  orderTopology_separable real_dense real_noEndpoints rationalRealImage_dense
    (Or.inr rationalRealImage_countable)

/-- **Source:** Jech, Chapter 4, real countable chain condition, p.39.
**Statement:** Every disjoint family of nonempty real intervals is at most countable.
**Proof:** Use the countable dense principal rational cuts.
**Formalization:** This proves the source's real instance of ccc. -/
theorem real_countableChainCondition : HasCountableChainCondition (RealLT (V := V)) realSet :=
  orderDense_countableChainCondition real_dense real_noEndpoints rationalRealImage_dense
    (Or.inr rationalRealImage_countable)

/-- **Source:** Jech, Chapter 4, Suslin's problem, p.39.
**Definition:** Suslin's hypothesis asserts that every nonempty complete dense
endpoint-free internal linear order satisfying ccc is isomorphic to the real order.
**Rationale:** The predicate records the question without asserting its answer.
**Formalization:** Order relations are actual internal graphs on their carriers;
no independence theorem or extra axiom is introduced. -/
def SuslinHypothesis : Prop :=
  ∀ P R : V, IsRelationOn R P →
    IsCompleteOrderOn (fun x y => kpair x y ∈ˢ R) P →
    IsDenseOrderOn (fun x y => kpair x y ∈ˢ R) P →
    HasNoEndpoints (fun x y => kpair x y ∈ˢ R) P →
    (∃ p, p ∈ˢ P) → HasCountableChainCondition (fun x y => kpair x y ∈ˢ R) P →
    OrderIsomorphic (fun x y => kpair x y ∈ˢ R) RealLT P realSet


/-- **Source:** Jech, Chapter 4, closed subsets of the real line, p.40.
**Statement:** Singletons are closed in the topology of a dense order without endpoints.
**Proof:** At any other point, choose an interval on the appropriate side
of the removed point; it avoids the singleton.
**Formalization:** This is the T1 property needed by derived-set arguments. -/
theorem orderTopology_singleton_closed {r : V → V → Prop} {P x : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P) (hx : x ∈ˢ P) :
    IsClosed (orderTopology r P) P (sing x) := by
  refine ⟨fun y hy => mem_sing.mp hy ▸ hx, mem_topologyFromBasis.mpr ⟨sep_subset, ?_⟩⟩
  intro y hy
  obtain ⟨hyP, hyx⟩ := mem_diff.mp hy
  rcases hP.trichotomy hyP hx with h | h | h
  · obtain ⟨a, ha, hay⟩ := hno.below y hyP
    refine ⟨orderInterval r P a x, mem_intervalBasis.mpr ⟨a, ha, x, hx, rfl⟩,
      mem_orderInterval.mpr ⟨hyP, hay, h⟩, ?_⟩
    intro z hz
    obtain ⟨hzP, _, hzx⟩ := mem_orderInterval.mp hz
    refine mem_diff.mpr ⟨hzP, ?_⟩
    intro he
    exact hP.irrefl hx (mem_sing.mp he ▸ hzx)
  · exact False.elim (hyx (mem_sing.mpr h))
  · obtain ⟨b, hb, hyb⟩ := hno.above y hyP
    refine ⟨orderInterval r P x b, mem_intervalBasis.mpr ⟨x, hx, b, hb, rfl⟩,
      mem_orderInterval.mpr ⟨hyP, h, hyb⟩, ?_⟩
    intro z hz
    obtain ⟨hzP, hxz, _⟩ := mem_orderInterval.mp hz
    refine mem_diff.mpr ⟨hzP, ?_⟩
    intro he
    exact hP.irrefl hx (mem_sing.mp he ▸ hxz)

/-- **Source:** Jech, Chapter 4, closed singletons in R, p.40.
**Statement:** Every real singleton is closed in the internal real topology.
**Proof:** Specialize the order-topology singleton theorem.
**Formalization:** Supplies the concrete T1 condition for the cut real line. -/
theorem real_singleton_closed {x : V} (hx : x ∈ˢ (realSet : V)) :
    IsClosed realTopology realSet (sing x) :=
  orderTopology_singleton_closed real_dense real_noEndpoints hx

end Jech.Chapter04
