import Jech.Chapter03.CardinalRelations
import Jech.Chapter02.GeometricOrders

/-!
# Dense orders and completeness

## Order properties of the real line

The next construction uses the order of the rationals rather than their
field operations. A **complete** linear order is one in which every
nonempty subset that has an upper bound has a least upper bound in the
carrier. The restriction to bounded sets matters: an order without a
greatest point cannot have a supremum for its whole carrier.

**Definition 4.2.** A linear order is **dense** if there is another point
strictly between every two comparable distinct points. A subset $D$ is
**dense in** the carrier $P$ if the intermediate point can always be
chosen from $D$. The second statement entails the first but additionally
specifies where the witnesses are found.

The book calls an order **unbounded** when it has neither a least nor
a greatest element. We use the name **without endpoints** to distinguish
this property from the boundedness of a particular subset. In a linear
order, it is equivalent to saying that every point has another point
strictly below it and another strictly above it. Whenever an inhabited
order is needed, that premise is stated separately: all three local
conditions are vacuous on an empty carrier.

<details class="proof" markdown="1">
<summary>Why the endpoint descriptions agree</summary>

A point with no smaller point must be least, by trichotomy: each other
point is equal to it or larger. Thus absence of a least element gives a
smaller point below every point. Reverse the comparison for greatest
elements. Conversely, a strictly smaller point contradicts leastness,
and a strictly larger point contradicts greatestness.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, Definition 4.2, p.38.
**Definition:** A dense linear order has a point strictly between any two
strictly ordered carrier members.
**Rationale:** The inherited linear-order laws specify the ambient comparison.
**Formalization:** Both carrier and intermediate witness are internal sets. -/
structure IsDenseOrderOn (r : V → V → Prop) (P : V) : Prop
    extends IsLinearOrderOn r P where
  /-- Every strict interval between carrier points contains a carrier point. -/
  between : ∀ {a b}, a ∈ˢ P → b ∈ˢ P → r a b → ∃ c, c ∈ˢ P ∧ r a c ∧ r c b

/-- **Source:** Jech, Chapter 4, unbounded-order convention, p.38.
**Definition:** Every carrier point has a strictly smaller and a strictly
larger carrier point. **Rationale:** In a linear order this says precisely
that neither endpoint exists. **Formalization:** Nonemptiness is independent. -/
structure HasNoEndpoints (r : V → V → Prop) (P : V) : Prop where
  /-- Each point has a point below it. -/
  below : ∀ a, a ∈ˢ P → ∃ b, b ∈ˢ P ∧ r b a
  /-- Each point has a point above it. -/
  above : ∀ a, a ∈ˢ P → ∃ b, b ∈ˢ P ∧ r a b

/-- **Source:** Jech, Chapter 4, Definition 4.2, p.38.
**Definition:** A dense subset is contained in the carrier and meets every
strict interval between its points. **Rationale:** Density is relative to
the full carrier, not merely to the subset's inherited order.
**Formalization:** The inclusion premise is part of the predicate. -/
def IsDenseSubset (r : V → V → Prop) (P D : V) : Prop :=
  D ⊆ˢ P ∧ ∀ a, a ∈ˢ P → ∀ b, b ∈ˢ P → r a b →
    ∃ d, d ∈ˢ D ∧ r a d ∧ r d b

/-- **Source:** Jech, Chapter 4, completeness before Definition 4.2, p.38.
**Definition:** A complete linear order has a supremum for every nonempty
subset with an upper bound in the carrier.
**Rationale:** This is conditional order completeness, not the existence
of an endpoint for the whole order.
**Formalization:** Reuses the exact internal upper-bound and supremum predicates. -/
structure IsCompleteOrderOn (r : V → V → Prop) (P : V) : Prop
    extends IsLinearOrderOn r P where
  /-- Each inhabited subset bounded above has an internal least upper bound. -/
  supremum : ∀ X, X ⊆ˢ P → (∃ x, x ∈ˢ X) →
    (∃ b, IsUpperBoundOf r P X b) → ∃ s, IsSupremumOf r P X s

/-- **Source:** Jech, Chapter 4, endpoint convention, p.38.
**Statement:** Having no endpoints is equivalent to having neither a least
nor a greatest member in a linear order.
**Proof:** Trichotomy converts a failure of a strict witness to an endpoint;
strict witnesses contradict the corresponding endpoint property.
**Formalization:** The equivalence also respects the empty-carrier convention. -/
theorem noEndpoints_iff {r : V → V → Prop} {P : V} (hP : IsLinearOrderOn r P) :
    HasNoEndpoints r P ↔
      (¬ ∃ a, IsLeastIn r P a) ∧ (¬ ∃ a, IsGreatestIn r P a) := by
  classical
  constructor
  · intro h
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨b, hb, hba⟩ := h.below a ha.1
      rcases ha.2 b hb with he | hab
      · subst b
        exact hP.irrefl ha.1 hba
      · exact hP.toIsStrictOrderOn.asymm ha.1 hb hab hba
    · rintro ⟨a, ha⟩
      obtain ⟨b, hb, hab⟩ := h.above a ha.1
      rcases ha.2 b hb with he | hba
      · subst b
        exact hP.irrefl ha.1 hab
      · exact hP.toIsStrictOrderOn.asymm ha.1 hb hab hba
  · rintro ⟨hl, hg⟩
    constructor
    · intro a ha
      apply Classical.byContradiction
      intro hnone
      apply hl
      refine ⟨a, ha, ?_⟩
      intro x hx
      rcases hP.trichotomy hx ha with hxa | he | hax
      · exact False.elim (hnone ⟨x, hx, hxa⟩)
      · exact Or.inl he
      · exact Or.inr hax
    · intro a ha
      apply Classical.byContradiction
      intro hnone
      apply hg
      refine ⟨a, ha, ?_⟩
      intro x hx
      rcases hP.trichotomy hx ha with hxa | he | hax
      · exact Or.inr hxa
      · exact Or.inl he
      · exact False.elim (hnone ⟨x, hx, hax⟩)

/-- **Source:** Jech, Chapter 4, Definition 4.2, p.38.
**Statement:** A linear order with a dense subset is itself dense.
**Proof:** A witness in the subset also belongs to the carrier.
**Formalization:** Does not assume the dense subset is countable. -/
theorem IsDenseSubset.denseOrder {r : V → V → Prop} {P D : V}
    (hD : IsDenseSubset r P D) (hP : IsLinearOrderOn r P) : IsDenseOrderOn r P := by
  refine ⟨hP, ?_⟩
  intro a b ha hb hab
  obtain ⟨d, hd, had, hdb⟩ := hD.2 a ha b hb hab
  exact ⟨d, hD.1 d hd, had, hdb⟩

/-- **Source:** Jech, Chapter 4, dense-suborder arguments in Theorem 4.3(ii),
p.38. **Statement:** In an order without endpoints, a dense subset has
an element below every carrier point.
**Proof:** First move down in the carrier, then choose a dense point in
that interval. **Formalization:** The witness is in the specified subset. -/
theorem IsDenseSubset.below {r : V → V → Prop} {P D a : V}
    (hD : IsDenseSubset r P D) (hno : HasNoEndpoints r P) (ha : a ∈ˢ P) :
    ∃ d, d ∈ˢ D ∧ r d a := by
  obtain ⟨b, hb, hba⟩ := hno.below a ha
  obtain ⟨d, hd, _, hda⟩ := hD.2 b hb a ha hba
  exact ⟨d, hd, hda⟩

/-- **Source:** Jech, Chapter 4, dense-suborder arguments in Theorem 4.3(ii),
p.38. **Statement:** In an order without endpoints, a dense subset has
an element above every carrier point.
**Proof:** First move up and then use density in the intervening interval.
**Formalization:** Supplies boundedness witnesses for completion extensions. -/
theorem IsDenseSubset.above {r : V → V → Prop} {P D a : V}
    (hD : IsDenseSubset r P D) (hno : HasNoEndpoints r P) (ha : a ∈ˢ P) :
    ∃ d, d ∈ˢ D ∧ r a d := by
  obtain ⟨b, hb, hab⟩ := hno.above a ha
  obtain ⟨d, hd, had, _⟩ := hD.2 a ha b hb hab
  exact ⟨d, hd, had⟩

/-- **Source:** Jech, Chapter 4, dense suborders in Theorems 4.3–4.4, pp.38–39.
**Statement:** A dense subset of a dense subset is dense in the full order.
**Proof:** Find two ordered points of the first dense subset inside the
original interval, then a point of the second subset between them.
**Formalization:** Density is composed with the stated inclusion bounds. -/
theorem IsDenseSubset.trans {r : V → V → Prop} {P D E : V}
    (hP : IsLinearOrderOn r P) (hD : IsDenseSubset r P D)
    (hE : IsDenseSubset r D E) : IsDenseSubset r P E := by
  refine ⟨fun x hx => hD.1 x (hE.1 x hx), ?_⟩
  intro a ha b hb hab
  obtain ⟨d, hd, had, hdb⟩ := hD.2 a ha b hb hab
  obtain ⟨e, he, hde, heb⟩ := hD.2 d (hD.1 d hd) b hb hdb
  obtain ⟨x, hx, hdx, hxe⟩ := hE.2 d hd e he hde
  have hxP := hD.1 x (hE.1 x hx)
  exact ⟨x, hx, hP.trans ha (hD.1 d hd) hxP had hdx,
    hP.trans hxP (hD.1 e he) hb hxe heb⟩

/-!
## Recovering a point from its dense predecessors

If $D$ is dense in an order without endpoints, every point $x$ is the
least upper bound of the members of $D$ strictly below it. The set is
nonempty, because there is a dense point below $x$. It is bounded above
by $x$. Any proposed smaller bound $b<x$ is defeated by a dense point
strictly between $b$ and $x$.

This observation is the reason a dense-suborder isomorphism can determine
an isomorphism of complete orders. It also exposes an omitted hypothesis
in the abbreviated statement of Theorem 4.3(ii): **the ambient orders
must have no endpoints**. Adding one or both infinite endpoints to the
real line leaves a countable dense suborder isomorphic to the rationals
and preserves conditional completeness. The printed proof correctly
assumes complete dense orders without endpoints; the formal statement
below will preserve that assumption.

<details class="proof" markdown="1">
<summary>Proof of the dense-predecessor characterization</summary>

Every dense predecessor lies below $x$, making $x$ an upper bound.
Compare another upper bound $b$ with $x$. Equality and $x<b$ are
acceptable. If $b<x$, density gives a member $d$ of $D$ with
$b<d<x$. The upper-bound assertion would put $d\leq b$, contradicting
strict order. Therefore $x$ is the least upper bound.

</details>
-/

/-- **Source:** Jech, Chapter 4, dense predecessors in Theorem 4.3(ii), p.38.
**Definition:** The dense lower section consists of the members of the
specified dense set strictly below the given point.
**Rationale:** Its supremum recovers that point in the ambient order.
**Formalization:** Separation produces an internal subset of the dense set. -/
noncomputable def denseLowerSection (r : V → V → Prop) (D x : V) : V :=
  sep D (fun d => r d x)

/-- **Source:** Jech, Chapter 4, dense predecessors in Theorem 4.3(ii), p.38.
**Statement:** Lower-section membership means membership in the dense
subset together with strict comparison to the point.
**Proof:** Apply the Separation membership law.
**Formalization:** Makes the exact represented set explicit. -/
theorem mem_denseLowerSection {r : V → V → Prop} {D x d : V} :
    d ∈ˢ denseLowerSection r D x ↔ d ∈ˢ D ∧ r d x := mem_sep

/-- **Source:** Jech, Chapter 4, supremum argument in Theorem 4.3(ii), p.38.
**Statement:** Every point is the supremum of its dense predecessors.
**Proof:** The point is an upper bound; a strictly smaller bound misses a
dense point between itself and the point.
**Formalization:** Density and the carrier linear order are explicit. -/
theorem denseLowerSection_supremum {r : V → V → Prop} {P D x : V}
    (hP : IsLinearOrderOn r P) (hD : IsDenseSubset r P D) (hx : x ∈ˢ P) :
    IsSupremumOf r P (denseLowerSection r D x) x := by
  refine ⟨⟨hx, fun _ hd => Or.inr (mem_denseLowerSection.mp hd).2⟩, ?_⟩
  intro b hb
  rcases hP.trichotomy hx hb.1 with hxb | he | hbx
  · exact Or.inr hxb
  · exact Or.inl he
  · obtain ⟨d, hd, hbd, hdx⟩ := hD.2 b hb.1 x hx hbx
    rcases hb.2 d (mem_denseLowerSection.mpr ⟨hd, hdx⟩) with he | hdb
    · subst d
      exact False.elim (hP.irrefl hb.1 hbd)
    · exact False.elim (hP.toIsStrictOrderOn.asymm hb.1 (hD.1 d hd) hbd hdb)

/-- **Source:** Jech, Chapter 4, internal embeddings in Theorem 4.4, p.39.
**Definition:** An order embedding is an internal injection preserving and
reflecting strict comparison on its source carrier.
**Rationale:** A completion initially contains the embedded image, not
necessarily the source elements literally.
**Formalization:** The graph is an internal set with explicit source and target. -/
def IsOrderEmbeddingFrom (r s : V → V → Prop) (P Q f : V) : Prop :=
  IsInjectionFrom f P Q ∧ ∀ x, x ∈ˢ P → ∀ y, y ∈ˢ P →
    (r x y ↔ s (value f x) (value f y))

/-- **Source:** Jech, Chapter 4, embedding image in Theorem 4.4, p.39.
**Statement:** An order embedding is an order isomorphism onto its range.
**Proof:** Its injection graph is bijective onto that range and retains
the same order equivalence.
**Formalization:** The exact internal range is the image carrier. -/
theorem IsOrderEmbeddingFrom.toRange {r s : V → V → Prop} {P Q f : V}
    (hf : IsOrderEmbeddingFrom r s P Q f) :
    IsOrderIsomorphism r s P (ran f) f := ⟨hf.1.toRange, hf.2⟩

/-!
## Transporting order properties along an isomorphism

Relabelling the points of an order preserves its order properties.
An isomorphism carries upper bounds and least upper bounds to the
corresponding bounds of the image set. Consequently it preserves
completeness, density, the absence of endpoints, and density of a
specified suborder. These facts justify identifying an abstract
completion with a literal extension only after a relabelling map has
actually been proved bijective and order-preserving.

<details class="proof" markdown="1">
<summary>Proof of the transport assertions</summary>

For an upper bound, map each of its comparisons through the isomorphism.
For leastness, pull any competing target bound back by the inverse map,
use leastness in the source, and map the resulting comparison forward.
For completeness, pull a nonempty bounded target subset back, take its
source supremum, and transport that supremum. Intermediate points and
points below or above are transported in the same way. Exact inverse
identities ensure that every target point is covered.

</details>
-/

/-- **Source:** Jech, Chapter 4, order transport in Theorems 4.3–4.4,
pp.38–39. **Statement:** An internal order isomorphism preserves and reflects
non-strict comparisons written as equality or strict comparison.
**Proof:** Use injectivity for equality and the comparison equivalence for
strict order. **Formalization:** Both points lie in the source carrier. -/
theorem orderIsomorphism_eq_or_lt_iff {r s : V → V → Prop} {P Q f x y : V}
    (hf : IsOrderIsomorphism r s P Q f) (hx : x ∈ˢ P) (hy : y ∈ˢ P) :
    (x = y ∨ r x y) ↔ (value f x = value f y ∨ s (value f x) (value f y)) := by
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr ((hf.2 x hx y hy).mp h)
  · rintro (he | h)
    · exact Or.inl (bijection_value_injective hf.1 hx hy he)
    · exact Or.inr ((hf.2 x hx y hy).mpr h)

/-- **Source:** Jech, Chapter 4, bound transport, pp.38–39.
**Statement:** An isomorphism maps an upper bound to an upper bound of the
image subset. **Proof:** Transfer every non-strict bound comparison.
**Formalization:** The image is an internal Replacement set. -/
theorem orderIsomorphism_upperBound_image {r s : V → V → Prop} {P Q f X b : V}
    (hf : IsOrderIsomorphism r s P Q f) (hX : X ⊆ˢ P)
    (hb : IsUpperBoundOf r P X b) :
    IsUpperBoundOf s Q (image (value f) X) (value f b) := by
  refine ⟨function_value_mem hf.1.1 hb.1, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact (orderIsomorphism_eq_or_lt_iff hf (hX x hx) hb.1).mp (hb.2 x hx)

/-- **Source:** Jech, Chapter 4, supremum transport, pp.38–39.
**Statement:** An isomorphism maps a supremum to the supremum of the image
subset. **Proof:** Map the upper-bound comparisons; pull a competing bound
back through the inverse map to establish leastness.
**Formalization:** Uses exact internal inverse-value equations. -/
theorem orderIsomorphism_supremum_image {r s : V → V → Prop} {P Q f X x : V}
    (hf : IsOrderIsomorphism r s P Q f) (hX : X ⊆ˢ P)
    (hx : IsSupremumOf r P X x) :
    IsSupremumOf s Q (image (value f) X) (value f x) := by
  refine ⟨orderIsomorphism_upperBound_image hf hX hx.1, ?_⟩
  intro b hb
  have hib := function_value_mem hf.inverse.1.1 hb.1
  have hbound : IsUpperBoundOf r P X (value (Jech.Chapter01.inverse f) b) := by
    refine ⟨hib, ?_⟩
    intro a ha
    apply (orderIsomorphism_eq_or_lt_iff hf (hX a ha) hib).mpr
    rw [bijection_value_inverse hf.1 hb.1]
    exact hb.2 _ (mem_image.mpr ⟨a, ha, rfl⟩)
  have h := (orderIsomorphism_eq_or_lt_iff hf hx.1.1 hib).mp (hx.2 _ hbound)
  rwa [bijection_value_inverse hf.1 hb.1] at h

private theorem image_inverse_image {r s : V → V → Prop} {P Q f X : V}
    (hf : IsOrderIsomorphism r s P Q f) (hX : X ⊆ˢ Q) :
    image (value f) (image (value (Jech.Chapter01.inverse f)) X) = X := by
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    rwa [bijection_value_inverse hf.1 (hX b hb)]
  · intro hy
    exact mem_image.mpr ⟨_, mem_image.mpr ⟨y, hy, rfl⟩,
      (bijection_value_inverse hf.1 (hX y hy)).symm⟩

/-- **Source:** Jech, Chapter 4, completeness under relabelling, pp.38–39.
**Statement:** An order isomorphic to a complete order is complete.
**Proof:** Pull back a bounded nonempty subset, take its source supremum,
and transport the resulting exact supremum to the target.
**Formalization:** All inverse images used here are internal replacement images. -/
theorem orderIsomorphism_complete_target {r s : V → V → Prop} {P Q f : V}
    (hf : IsOrderIsomorphism r s P Q f) (hP : IsCompleteOrderOn r P) :
    IsCompleteOrderOn s Q := by
  refine ⟨hf.linearOrder_target hP.toIsLinearOrderOn, ?_⟩
  intro X hX hne hb
  let Y := image (value (Jech.Chapter01.inverse f)) X
  have hYP : Y ⊆ˢ P := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    exact function_value_mem hf.inverse.1.1 (hX b hb)
  have hYi : ∃ a, a ∈ˢ Y := by
    obtain ⟨b, hb⟩ := hne
    exact ⟨_, mem_image.mpr ⟨b, hb, rfl⟩⟩
  obtain ⟨b, hb⟩ := hb
  have hYb := orderIsomorphism_upperBound_image hf.inverse hX hb
  obtain ⟨a, ha⟩ := hP.supremum Y hYP hYi ⟨_, hYb⟩
  have hs := orderIsomorphism_supremum_image hf hYP ha
  change IsSupremumOf s Q (image (value f)
    (image (value (Jech.Chapter01.inverse f)) X)) (value f a) at hs
  rw [image_inverse_image hf hX] at hs
  exact ⟨_, hs⟩

/-- **Source:** Jech, Chapter 4, endpoint transport, pp.38–39.
**Statement:** An order isomorphic to one without endpoints also has no
endpoints. **Proof:** Pull a point back, find a point below or above it,
and map forward.
**Formalization:** Does not infer nonemptiness from the endpoint condition. -/
theorem orderIsomorphism_noEndpoints_target {r s : V → V → Prop} {P Q f : V}
    (hf : IsOrderIsomorphism r s P Q f) (hno : HasNoEndpoints r P) :
    HasNoEndpoints s Q := by
  constructor
  · intro y hy
    have hx := function_value_mem hf.inverse.1.1 hy
    obtain ⟨a, ha, hax⟩ := hno.below _ hx
    refine ⟨value f a, function_value_mem hf.1.1 ha, ?_⟩
    have h := (hf.2 a ha _ hx).mp hax
    rwa [bijection_value_inverse hf.1 hy] at h
  · intro y hy
    have hx := function_value_mem hf.inverse.1.1 hy
    obtain ⟨a, ha, hxa⟩ := hno.above _ hx
    refine ⟨value f a, function_value_mem hf.1.1 ha, ?_⟩
    have h := (hf.2 _ hx a ha).mp hxa
    rwa [bijection_value_inverse hf.1 hy] at h

/-- **Source:** Jech, Chapter 4, dense-suborder transport, pp.38–39.
**Statement:** An isomorphism carries a dense subset to a dense subset of
the target order. **Proof:** Pull back the two interval endpoints, find a
dense intermediate point, and map it forward.
**Formalization:** The transported subset is the exact internal image. -/
theorem orderIsomorphism_denseSubset_image {r s : V → V → Prop} {P Q D f : V}
    (hf : IsOrderIsomorphism r s P Q f) (hD : IsDenseSubset r P D) :
    IsDenseSubset s Q (image (value f) D) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact function_value_mem hf.1.1 (hD.1 x hx)
  · intro a ha b hb hab
    have hai := function_value_mem hf.inverse.1.1 ha
    have hbi := function_value_mem hf.inverse.1.1 hb
    obtain ⟨d, hd, had, hdb⟩ := hD.2 _ hai _ hbi ((hf.inverse.2 a ha b hb).mp hab)
    refine ⟨value f d, mem_image.mpr ⟨d, hd, rfl⟩, ?_, ?_⟩
    · have h := (hf.2 _ hai d (hD.1 d hd)).mp had
      rwa [bijection_value_inverse hf.1 ha] at h
    · have h := (hf.2 d (hD.1 d hd) _ hbi).mp hdb
      rwa [bijection_value_inverse hf.1 hb] at h

end Jech.Chapter04
