import Jech.Chapter02.WellOrderComparison
import Jech.Chapter02.Ordinals

/-!
# Every well-order has an ordinal order type

We have two descriptions of ordered positions. A well-order arranges the
members of a given set, retaining their original names. An ordinal arranges
its members by membership, with each position equal to the set of all earlier
positions. The next result connects these descriptions.

**Theorem 2.12.** Every well-ordered set is order-isomorphic to exactly one
ordinal, equipped with its membership order. This ordinal is the **order
type** of the well-order.

For example, the names of the members of a three-element well-order do not
matter: the first, second, and third positions correspond to $0$, $1$, and
$2$, and the whole order has type $3$. The theorem says that the same
principle works for every well-ordered set, including infinite ones. It does
not say that every ordering is a well-order, or that a set acquires a
well-order merely by being a set.

The proof separates uniqueness from existence. Uniqueness follows from the
comparison already established for ordinals and the impossibility of an
isomorphism between a well-order and one of its proper initial segments.
For existence, assign to each position the ordinal describing everything
before it. Replacement gathers these assigned ordinals into one set. The
main work is to show that the assignment is available at every position and
that its range is itself an ordinal.

## Why an ordinal representative is unique

<details class="proof" markdown="1">
<summary>Proof of uniqueness</summary>

Suppose the ordinals $\alpha$ and $\beta$ are isomorphic. If they were
different, one would belong to the other. Assume, for instance, that
$\alpha\in\beta$. The initial segment of $\beta$ below $\alpha$ is
exactly $\alpha$, so the alleged isomorphism would identify $\beta$ with a
proper initial segment of itself. Lemma 2.7 rules this out. The case
$\beta\in\alpha$ is symmetric.

Consequently, if a well-order is isomorphic to two ordinals, composing one
isomorphism with the inverse of the other proves that those ordinals are
equal. This uniqueness concerns the ordinal itself, not merely the choice
of a map to it.

</details>
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 2, Theorem 2.12, p. 20, uniqueness argument.
**Statement:** Isomorphic ordinals are equal.
**Proof:** If one belongs to the other, it is a proper initial segment of
the other, contradicting Lemma 2.7.
**Formalization:** Both membership orders and the isomorphism graph use
the existing set universe. **Axiom note:** No global Regularity is used. -/
theorem ordinal_eq_of_isomorphic {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (h : OrderIsomorphic (fun x y : V => x ∈ˢ y) (fun x y : V => x ∈ˢ y) a b) :
    a = b := by
  rcases ha.trichotomy hb with hab | he | hba
  · have hproper := h.symm
    rw [← hb.initialSegment_eq hab] at hproper
    exact (not_isomorphic_initialSegment hb.wellOrder hab hproper).elim
  · exact he
  · rw [← ha.initialSegment_eq hba] at h
    exact (not_isomorphic_initialSegment ha.wellOrder hba h).elim

/-- **Source:** Jech, Chapter 2, proof of Theorem 2.12, p. 20.
**Definition:** A relation on a set has an ordinal representative when its
order is isomorphic to membership on some ordinal.
**Rationale:** The existence proof first applies this property to initial
segments. **Formalization:** The existential quantifies over internal sets
and internal isomorphism graphs. -/
def HasOrdinalType (r : V → V → Prop) (A : V) : Prop :=
  ∃ a, IsOrdinal a ∧ OrderIsomorphic r (fun x y : V => x ∈ˢ y) A a

/-- **Source:** Jech, Chapter 2, Theorem 2.12, p. 20.
**Statement:** Two ordinal representatives of the same relation are equal.
**Proof:** Compose the inverse of the first isomorphism with the second,
then apply equality of isomorphic ordinals.
**Formalization:** Uniqueness does not need a separate well-order premise
once the isomorphisms to ordinals have been supplied. -/
theorem ordinal_representative_unique {r : V → V → Prop} {A a b : V}
    (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hAa : OrderIsomorphic r (fun x y : V => x ∈ˢ y) A a)
    (hAb : OrderIsomorphic r (fun x y : V => x ∈ˢ y) A b) : a = b :=
  ordinal_eq_of_isomorphic ha hb (hAa.symm.trans hAb)

/-- **Source:** Jech, Chapter 2, Theorem 2.12 and its proof, p. 20.
**Definition:** The order type is the unique ordinal representative whenever
one exists; the empty set is a totalization outside that case.
**Rationale:** This allows the same assignment to be used while proving
that every initial segment has a representative.
**Formalization:** The meaningful laws below carry existence or well-order
hypotheses. **Axiom note:** Classical selection names a unique object; this
does not add a set-theoretic Axiom of Choice. -/
noncomputable def orderType (r : V → V → Prop) (A : V) : V :=
  by
    classical
    exact if h : HasOrdinalType r A then Classical.choose h else empty

/-- **Source:** Jech, Chapter 2, proof of Theorem 2.12, p. 20.
**Statement:** Whenever an ordinal representative exists, the chosen order
type is an ordinal and is isomorphic to the given order.
**Proof:** Unpack the selected existential witness.
**Formalization:** This preliminary specification is used in the existence
proof; the well-order form is established below. -/
theorem orderType_spec_of_exists {r : V → V → Prop} {A : V}
    (h : HasOrdinalType r A) :
    IsOrdinal (orderType r A) ∧
      OrderIsomorphic r (fun x y : V => x ∈ˢ y) A (orderType r A) := by
  classical
  unfold orderType
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- **Source:** Jech, Chapter 2, proof of Theorem 2.12, p. 20.
**Statement:** Any ordinal representative equals the chosen order type.
**Proof:** The supplied representative gives existence, and uniqueness
identifies it with the chosen witness.
**Formalization:** This law makes the provisional choice independent of
any implementation-level selection. -/
theorem orderType_eq_of_isomorphic {r : V → V → Prop} {A a : V}
    (ha : IsOrdinal a)
    (h : OrderIsomorphic r (fun x y : V => x ∈ˢ y) A a) : orderType r A = a := by
  have hs := orderType_spec_of_exists (show HasOrdinalType r A from ⟨a, ha, h⟩)
  exact ordinal_representative_unique hs.1 ha hs.2 h

/-!
## A position records the order before it

Write $A_x$ for the initial segment below $x$ in a well-order $A$. Suppose
an isomorphism $f$ sends $A_y$ to an ordinal $\beta$, and $x<y$. Restricting
$f$ to the part below $x$ gives an isomorphism from $A_x$ to the initial
segment of $\beta$ below $f(x)$. That ordinal initial segment is just
$f(x)$ itself. Hence

$$\operatorname{otp}(A_x)=f(x).$$

This identity explains the construction. The ordinal attached to $x$ is
its position in every longer initial segment for which a representation is
already available. The different local representations therefore agree;
they cannot assign incompatible ordinal names to the same position.

<details class="proof" markdown="1">
<summary>Proof of compatibility</summary>

The restriction of an isomorphism is an isomorphism between corresponding
initial segments. The segment below $x$ inside $A_y$ equals $A_x$, because
$x<y$ and the order is transitive. On the ordinal side, transitivity of
$\beta$ makes its segment below $f(x)$ equal to $f(x)$. Uniqueness of
ordinal representatives now gives the displayed equality.

</details>
-/

/-- **Source:** Jech, Chapter 2, proof of Theorem 2.12, p. 20, compatibility
of the initial-segment assignment.
**Statement:** In any ordinal representation of the segment below `y`, the
image of `x<y` is the order type of the segment below `x`.
**Proof:** Restrict the isomorphism, identify nested initial segments and
ordinal initial segments, and use uniqueness.
**Formalization:** Every restricted map remains a set-coded graph. -/
theorem initialSegment_orderType_eq_value {r : V → V → Prop} {A x y a f : V}
    (hA : IsWellOrderOn r A) (hy : y ∈ˢ A)
    (hx : x ∈ˢ initialSegment r A y) (ha : IsOrdinal a)
    (hf : IsOrderIsomorphism r (fun z w : V => z ∈ˢ w)
      (initialSegment r A y) a f) :
    orderType r (initialSegment r A x) = value f x := by
  have hv := function_value_mem hf.1.1 hx
  have hres := hf.restrict_initialSegment hx
  rw [initialSegment_nested hA.toLinearOrderOn.toIsStrictOrderOn hy hx,
    ha.initialSegment_eq hv] at hres
  exact orderType_eq_of_isomorphic (ha.mem hv)
    ⟨restrict f (initialSegment r A x), hres⟩

/-- **Source:** Jech, Chapter 2, proof of Theorem 2.12, p. 20, increasing
initial-segment assignment.
**Statement:** When the segment below `y` has an ordinal representative,
the type of every shorter segment belongs to its type.
**Proof:** In an ordinal representation of the longer segment, the shorter
segment's type is the image of its endpoint.
**Formalization:** The existence premise concerns only the longer segment. -/
theorem initialSegment_orderType_mem {r : V → V → Prop} {A x y : V}
    (hA : IsWellOrderOn r A) (hy : y ∈ˢ A) (hx : x ∈ˢ A) (hxy : r x y)
    (hex : HasOrdinalType r (initialSegment r A y)) :
    orderType r (initialSegment r A x) ∈ˢ orderType r (initialSegment r A y) := by
  obtain ⟨ha, f, hf⟩ := orderType_spec_of_exists hex
  have hxc := mem_initialSegment.mpr ⟨hx, hxy⟩
  rw [initialSegment_orderType_eq_value hA hy hxc ha hf]
  exact function_value_mem hf.1.1 hxc

/-!
## Gathering the earlier order types into one ordinal

Temporarily suppose that every initial segment of $A$ already has an
ordinal representative. Define

$$F(x)=\operatorname{otp}(A_x),\qquad
  T=\{F(x):x\in A\}.$$

Replacement makes $T$ a set. The compatibility identity shows that
$x<y$ implies $F(x)\in F(y)$. It also shows that there are no missing
positions: if $\gamma\in F(y)$, an isomorphism from $A_y$ onto $F(y)$
sends some $x<y$ to $\gamma$, and compatibility gives $F(x)=\gamma$.
Thus every member of a member of $T$ already belongs to $T$.

In other words, $T$ is a transitive set of ordinals. Our earlier ordinal
results therefore make $T$ an ordinal. Distinct positions have distinct
initial-segment types, and every member of $T$ occurs by construction, so
the graph of $F$ is the desired isomorphism from $A$ onto $T$.

<details class="proof" markdown="1">
<summary>Proof under the temporary assumption</summary>

If $F(x)=F(y)$, the two segments $A_x$ and $A_y$ are isomorphic to the
same ordinal. They are therefore isomorphic to each other, which forces
$x=y$ by the rigidity of initial segments. This proves injectivity.

To see that the assignment reflects as well as preserves order, suppose
$F(x)\in F(y)$. Trichotomy in $A$ leaves $x<y$, $x=y$, or $y<x$.
Equality would put an ordinal inside itself. The last alternative would
also give $F(y)\in F(x)$, contradicting asymmetry of ordinal membership.
Only $x<y$ remains.

Finally, every element of $T$ is an ordinal by the temporary assumption.
For $\gamma\in F(y)$, choose a preimage $x$ under an isomorphism from
$A_y$ onto $F(y)$. Restriction identifies $\gamma$ with $F(x)$, so
$\gamma\in T$. This proves transitivity of $T$ and finishes the ordinal
and isomorphism claims.

</details>
-/

/-- **Source:** Jech, Chapter 2, proof of Theorem 2.12, p. 20, the set `F(W)`.
**Definition:** Collect the order types of all initial segments of a carrier.
**Rationale:** Once those types are known to represent the segments, their
collection will represent the whole well-order.
**Formalization:** The image is an internal set. **Axiom note:** This is the
explicit Replacement step in the proof. -/
noncomputable def initialSegmentTypes (r : V → V → Prop) (A : V) : V :=
  image (fun x => orderType r (initialSegment r A x)) A

/-- **Source:** Jech, Chapter 2, proof of Theorem 2.12, p. 20.
**Statement:** A member of the collected types is the type of an initial
segment at some carrier member.
**Proof:** Apply the membership rule for Replacement images.
**Formalization:** The equality orientation follows `mem_image`. -/
theorem mem_initialSegmentTypes {r : V → V → Prop} {A a : V} :
    a ∈ˢ initialSegmentTypes r A ↔
      ∃ x, x ∈ˢ A ∧ a = orderType r (initialSegment r A x) := mem_image

/-- **Source:** Jech, Chapter 2, proof of Theorem 2.12, p. 20, the isomorphism.
**Definition:** The canonical order-type map sends a position to the ordinal
type of its predecessors.
**Rationale:** A position in an ordinal is exactly its initial segment.
**Formalization:** This map is the internal Replacement graph from Chapter 1,
not only a function in Lean's metatheory. -/
noncomputable def orderTypeMap (r : V → V → Prop) (A : V) : V :=
  graph A (fun x => orderType r (initialSegment r A x))

/-- **Source:** Jech, Chapter 2, proof of Theorem 2.12, p. 20.
**Statement:** At a carrier member, the order-type map evaluates to the type
of the initial segment below that member.
**Proof:** The defining pair belongs to the Replacement graph.
**Formalization:** Uses the existing set-theoretic function evaluation. -/
theorem value_orderTypeMap {r : V → V → Prop} {A x : V} (hx : x ∈ˢ A) :
    value (orderTypeMap r A) x = orderType r (initialSegment r A x) :=
  value_eq_of_pair (graph_isFunction A _)
    (kpair_mem_graph.mpr ⟨hx, rfl⟩)

/-- **Source:** Jech, Chapter 2, proof of Theorem 2.12, p. 20, injectivity.
**Statement:** If all initial segments have ordinal representatives, equal
initial-segment types imply equal endpoints.
**Proof:** Compose their ordinal isomorphisms and use uniqueness of a cut.
**Formalization:** All type hypotheses are restricted to the given carrier. -/
theorem initialSegment_orderType_injective {r : V → V → Prop} {A : V}
    (hA : IsWellOrderOn r A)
    (hex : ∀ x, x ∈ˢ A → HasOrdinalType r (initialSegment r A x))
    {x y : V} (hx : x ∈ˢ A) (hy : y ∈ˢ A)
    (he : orderType r (initialSegment r A x) = orderType r (initialSegment r A y)) :
    x = y := by
  have hix := (orderType_spec_of_exists (hex x hx)).2
  have hiy := (orderType_spec_of_exists (hex y hy)).2
  rw [he] at hix
  exact initialSegments_isomorphic_eq hA hx hy (hix.trans hiy.symm)

/-- **Source:** Jech, Chapter 2, proof of Theorem 2.12, p. 20, order reflection.
**Statement:** When all initial segments are represented, their types compare
by membership exactly when their endpoints compare in the well-order.
**Proof:** Preservation was proved by restriction; reverse comparison and
equality contradict ordinal asymmetry and irreflexivity.
**Formalization:** The relation is tested only at carrier members. -/
theorem initialSegment_orderType_mem_iff_of_exists {r : V → V → Prop} {A : V}
    (hA : IsWellOrderOn r A)
    (hex : ∀ x, x ∈ˢ A → HasOrdinalType r (initialSegment r A x))
    {x y : V} (hx : x ∈ˢ A) (hy : y ∈ˢ A) :
    r x y ↔
      orderType r (initialSegment r A x) ∈ˢ orderType r (initialSegment r A y) := by
  constructor
  · intro hxy
    exact initialSegment_orderType_mem hA hy hx hxy (hex y hy)
  · intro hmem
    rcases hA.trichotomy hx hy with hxy | he | hyx
    · exact hxy
    · subst y
      exact ((orderType_spec_of_exists (hex x hx)).1.not_mem_self hmem).elim
    · have hreverse := initialSegment_orderType_mem hA hx hy hyx (hex x hx)
      exact ((orderType_spec_of_exists (hex y hy)).1.mem_asymm hmem hreverse).elim

/-- **Source:** Jech, Chapter 2, proof of Theorem 2.12, p. 20, ordinal image.
**Statement:** If every initial segment has an ordinal representative, the
set of all their order types is an ordinal.
**Proof:** It consists of ordinals; every member of one of them is the image
of a predecessor and hence is another initial-segment type.
**Formalization:** Applies the proved characterization of transitive sets
of ordinals. **Axiom note:** Replacement supplies the image set; no global
Regularity or transfinite recursion theorem is used. -/
theorem initialSegmentTypes_isOrdinal {r : V → V → Prop} {A : V}
    (hA : IsWellOrderOn r A)
    (hex : ∀ x, x ∈ˢ A → HasOrdinalType r (initialSegment r A x)) :
    IsOrdinal (initialSegmentTypes r A) := by
  apply ordinal_of_transitive_of_members
  · intro b a hb hab
    obtain ⟨y, hy, rfl⟩ := mem_initialSegmentTypes.mp hb
    obtain ⟨ho, f, hf⟩ := orderType_spec_of_exists (hex y hy)
    have har : a ∈ˢ ran f := hf.1.2.2.symm ▸ hab
    obtain ⟨x, hxa⟩ := mem_ran.mp har
    have hxc : x ∈ˢ initialSegment r A y :=
      hf.1.1.2.1 ▸ mem_dom.mpr ⟨a, hxa⟩
    have he := initialSegment_orderType_eq_value hA hy hxc ho hf
    have hv := value_eq_of_pair hf.1.1.1 hxa
    exact mem_initialSegmentTypes.mpr
      ⟨x, (mem_initialSegment.mp hxc).1, (he.trans hv).symm⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_initialSegmentTypes.mp ha
    exact (orderType_spec_of_exists (hex x hx)).1

/-- **Source:** Jech, Chapter 2, proof of Theorem 2.12, p. 20, image isomorphism.
**Statement:** If all initial segments have ordinal representatives, their
order-type graph is an isomorphism onto the set of their types.
**Proof:** The graph is injective by uniqueness of cuts, is onto by its image
definition, and preserves and reflects comparisons by compatibility.
**Formalization:** Both the graph and its full range are sets in `V`. -/
theorem orderTypeMap_isomorphism_of_initialSegments {r : V → V → Prop} {A : V}
    (hA : IsWellOrderOn r A)
    (hex : ∀ x, x ∈ˢ A → HasOrdinalType r (initialSegment r A x)) :
    IsOrderIsomorphism r (fun x y : V => x ∈ˢ y)
      A (initialSegmentTypes r A) (orderTypeMap r A) := by
  refine ⟨graph_isBijectionFrom ?_ ?_ ?_, ?_⟩
  · intro x hx
    exact mem_initialSegmentTypes.mpr ⟨x, hx, rfl⟩
  · intro x y hx hy he
    exact initialSegment_orderType_injective hA hex hx hy he
  · intro a ha
    obtain ⟨x, hx, he⟩ := mem_initialSegmentTypes.mp ha
    exact ⟨x, hx, he.symm⟩
  · intro x hx y hy
    rw [value_orderTypeMap hx, value_orderTypeMap hy]
    exact initialSegment_orderType_mem_iff_of_exists hA hex hx hy

/-- **Source:** Jech, Chapter 2, proof of Theorem 2.12, p. 20, induction step.
**Statement:** A well-order has an ordinal representative if all its initial
segments have ordinal representatives.
**Proof:** Take the ordinal set of initial-segment types and its canonical
isomorphism graph.
**Formalization:** This lemma packages the Replacement construction without
assuming the conclusion of Theorem 2.12. -/
theorem hasOrdinalType_of_initialSegments {r : V → V → Prop} {A : V}
    (hA : IsWellOrderOn r A)
    (hex : ∀ x, x ∈ˢ A → HasOrdinalType r (initialSegment r A x)) :
    HasOrdinalType r A :=
  ⟨initialSegmentTypes r A, initialSegmentTypes_isOrdinal hA hex,
    orderTypeMap r A, orderTypeMap_isomorphism_of_initialSegments hA hex⟩

/-!
## Removing the temporary assumption

We now prove that every initial segment is represented. If some segment
were not, choose the least endpoint $x$ with that defect. Each predecessor
$y<x$ would have a represented segment. The initial segment below $y$
inside $A_x$ is exactly its initial segment inside $A$, so the construction
just proved applies to $A_x$ and produces the missing representative.
This is a contradiction.

Equivalently, we can use induction along the given well-order: the same
construction proves the property at $x$ from its truth at all predecessors.
Once every segment is represented, apply the construction once more to the
whole of $A$. Combining existence with the earlier uniqueness argument
proves Theorem 2.12.

<details class="proof" markdown="1">
<summary>Proof of Theorem 2.12</summary>

Let $P(x)$ say that $A_x$ is isomorphic to an ordinal. Assume $P(y)$ for
every $y<x$. The initial segments of $A_x$ are exactly those $A_y$ with
$y<x$, so all have ordinal representatives. The Replacement construction
therefore supplies an ordinal representative of $A_x$ and establishes
$P(x)$. Well-order induction gives $P(x)$ for every $x\in A$.

Apply the same construction to $A$ itself. Its representative is the set
of the ordinals representing its initial segments, and the position map
$x\mapsto\operatorname{otp}(A_x)$ is an isomorphism onto that ordinal.
If another ordinal represented $A$, the two ordinals would be isomorphic
and hence equal.

</details>

Notice the role of Replacement. The types attached to positions are not
assumed in advance to lie in a known bounding ordinal. Replacement collects
them because the input positions form a set and each has one uniquely
determined ordinal type. The resulting set is then proved to be an ordinal.
Thus the proof does not assume the existence of a set of all ordinals.
-/

/-- **Source:** Jech, Chapter 2, Theorem 2.12, p. 20, existence of all cut types.
**Statement:** Every initial segment of a well-order has an ordinal
representative.
**Proof:** Induct along the well-order, applying the Replacement construction
to each segment after all shorter segments have been represented.
**Formalization:** Nested initial segments are identified explicitly.
**Axiom note:** This uses well-order induction from least elements, not the
later transfinite recursion theorem or global Regularity. -/
theorem initialSegment_hasOrdinalType {r : V → V → Prop} {A : V}
    (hA : IsWellOrderOn r A) {x : V} (hx : x ∈ˢ A) :
    HasOrdinalType r (initialSegment r A x) := by
  apply hA.induction (fun y => HasOrdinalType r (initialSegment r A y)) ?_ hx
  intro y hy ih
  apply hasOrdinalType_of_initialSegments (hA.initialSegment y)
  intro z hz
  rw [initialSegment_nested hA.toLinearOrderOn.toIsStrictOrderOn hy hz]
  exact ih z (mem_initialSegment.mp hz).1 (mem_initialSegment.mp hz).2

/-- **Source:** Jech, Chapter 2, Theorem 2.12, p. 20, existence.
**Statement:** Every well-ordered set is isomorphic to an ordinal.
**Proof:** All initial segments have ordinal representatives, so collect
their types and apply the image-isomorphism construction.
**Formalization:** The conclusion includes an internal isomorphism graph. -/
theorem wellOrder_hasOrdinalType {r : V → V → Prop} {A : V}
    (hA : IsWellOrderOn r A) : HasOrdinalType r A :=
  hasOrdinalType_of_initialSegments hA (fun _ hx => initialSegment_hasOrdinalType hA hx)

/-- **Source:** Jech, Chapter 2, Theorem 2.12, p. 20.
**Statement:** Every well-ordered set is isomorphic to a unique ordinal.
**Proof:** The Replacement construction proves existence; ordinal comparison
and Lemma 2.7 prove uniqueness.
**Formalization:** This is the complete theorem, with existence and uniqueness
in a single statement. **Axiom note:** No global Regularity is invoked. -/
theorem wellOrder_unique_ordinal {r : V → V → Prop} {A : V}
    (hA : IsWellOrderOn r A) :
    ∃ a, (IsOrdinal a ∧ OrderIsomorphic r (fun x y : V => x ∈ˢ y) A a) ∧
      ∀ b, (IsOrdinal b ∧ OrderIsomorphic r (fun x y : V => x ∈ˢ y) A b) → b = a := by
  obtain ⟨a, ha, hi⟩ := wellOrder_hasOrdinalType hA
  refine ⟨a, ⟨ha, hi⟩, ?_⟩
  intro b hb
  exact ordinal_representative_unique hb.1 ha hb.2 hi

/-!
## Using the order type

The existence proof now justifies the notation $\operatorname{otp}(A,r)$
for every well-order $(A,r)$. It is an ordinal, and the canonical map sends
each $x\in A$ to the order type of the segment before $x$:

$$x\longmapsto\operatorname{otp}(A_x,r).$$

Its range is the whole ordinal $\operatorname{otp}(A,r)$. Thus the elements
of the order type correspond exactly to the initial segments of the given
well-order. In particular, a proper initial segment has a strictly smaller
ordinal type.

An ordinal already is its own order type. More generally, two well-ordered
sets are isomorphic exactly when their order types are equal. This is why
an ordinal can serve as a complete description of a well-order after its
element names have been forgotten.

<details class="proof" markdown="1">
<summary>Proof of the order-type laws</summary>

The construction represents $A$ by the set of its initial-segment types;
uniqueness identifies that set with the chosen order type. The same graph
therefore maps $A$ onto its order type. Its value at $x$ belongs to that
ordinal, proving that a proper initial segment has smaller type.

The identity isomorphism represents an ordinal by itself. If two orders
are isomorphic, compose that isomorphism with one of their ordinal
representations and apply uniqueness. Conversely, when their types agree,
compose the first representation with the inverse of the second. The
canonical graph is the only isomorphism to the type by Corollary 2.6.

</details>
-/

/-- **Source:** Jech, Chapter 2, Theorem 2.12, p. 20, order-type specification.
**Statement:** The order type of a well-order is an ordinal.
**Proof:** Apply the chosen-witness specification to the existence theorem.
**Formalization:** The well-order hypothesis removes the provisional case
in the total definition of `orderType`. -/
theorem orderType_isOrdinal {r : V → V → Prop} {A : V}
    (hA : IsWellOrderOn r A) : IsOrdinal (orderType r A) :=
  (orderType_spec_of_exists (wellOrder_hasOrdinalType hA)).1

/-- **Source:** Jech, Chapter 2, Theorem 2.12, p. 20, order-type specification.
**Statement:** A well-ordered set is isomorphic to its order type.
**Proof:** Apply the chosen-witness specification to the existence theorem.
**Formalization:** The witnessing isomorphism is an internal bijection graph. -/
theorem orderType_isomorphic {r : V → V → Prop} {A : V}
    (hA : IsWellOrderOn r A) :
    OrderIsomorphic r (fun x y : V => x ∈ˢ y) A (orderType r A) :=
  (orderType_spec_of_exists (wellOrder_hasOrdinalType hA)).2

/-- **Source:** Jech, Chapter 2, proof of Theorem 2.12, p. 20, the identity
between `F(W)` and the representing ordinal.
**Statement:** A well-order's type is the set of the types of its initial
segments.
**Proof:** The image construction gives an ordinal representative; uniqueness
identifies it with the order type.
**Formalization:** Both sides are internal sets, and the equality is extensional. -/
theorem orderType_eq_initialSegmentTypes {r : V → V → Prop} {A : V}
    (hA : IsWellOrderOn r A) : orderType r A = initialSegmentTypes r A := by
  have hex := fun x (hx : x ∈ˢ A) => initialSegment_hasOrdinalType hA hx
  exact orderType_eq_of_isomorphic (initialSegmentTypes_isOrdinal hA hex)
    ⟨orderTypeMap r A, orderTypeMap_isomorphism_of_initialSegments hA hex⟩

/-- **Source:** Jech, Chapter 2, proof of Theorem 2.12, p. 20, canonical graph.
**Statement:** The graph assigning each position its initial-segment type is
an isomorphism from a well-order onto its order type.
**Proof:** Identify the image ordinal in the construction with the order type.
**Formalization:** Exposes the specific graph, in addition to an existential
isomorphism statement. -/
theorem orderTypeMap_isomorphism {r : V → V → Prop} {A : V}
    (hA : IsWellOrderOn r A) :
    IsOrderIsomorphism r (fun x y : V => x ∈ˢ y)
      A (orderType r A) (orderTypeMap r A) := by
  rw [orderType_eq_initialSegmentTypes hA]
  exact orderTypeMap_isomorphism_of_initialSegments hA
    (fun _ hx => initialSegment_hasOrdinalType hA hx)

/-- **Source:** Jech, Chapter 2, Theorem 2.12, p. 20, initial-segment consequence.
**Statement:** The type of a proper initial segment belongs to the type of
the whole well-order.
**Proof:** It is the value of the canonical isomorphism at the endpoint.
**Formalization:** Strict ordinal comparison is internal membership. -/
theorem orderType_initialSegment_mem {r : V → V → Prop} {A x : V}
    (hA : IsWellOrderOn r A) (hx : x ∈ˢ A) :
    orderType r (initialSegment r A x) ∈ˢ orderType r A := by
  have hv := function_value_mem (orderTypeMap_isomorphism hA).1.1 hx
  rw [value_orderTypeMap hx] at hv
  exact hv

/-- **Source:** Jech, Chapter 2, Theorem 2.12, p. 20, order correspondence.
**Statement:** Initial-segment types compare by membership exactly as their
endpoints compare in the well-order.
**Proof:** Apply the earlier equivalence after proving all segments represented.
**Formalization:** No separate representability hypotheses remain. -/
theorem initialSegment_orderType_mem_iff {r : V → V → Prop} {A x y : V}
    (hA : IsWellOrderOn r A) (hx : x ∈ˢ A) (hy : y ∈ˢ A) :
    r x y ↔
      orderType r (initialSegment r A x) ∈ˢ orderType r (initialSegment r A y) :=
  initialSegment_orderType_mem_iff_of_exists hA
    (fun _ hz => initialSegment_hasOrdinalType hA hz) hx hy

/-- **Source:** Jech, Chapter 2, Theorem 2.12, p. 20, ordinal representation.
**Statement:** An ordinal equipped with membership has itself as its order type.
**Proof:** The identity is an isomorphism, so uniqueness identifies the type.
**Formalization:** Uses the internal identity graph already constructed. -/
theorem orderType_ordinal {a : V} (ha : IsOrdinal a) :
    orderType (fun x y : V => x ∈ˢ y) a = a :=
  orderType_eq_of_isomorphic ha (OrderIsomorphic.refl (fun x y : V => x ∈ˢ y) a)

/-- **Source:** Jech, Chapter 2, Theorem 2.12, p. 20, meaning of order type.
**Statement:** Two well-orders have equal order types exactly when they are
isomorphic.
**Proof:** Equal types allow composition through their common ordinal;
an isomorphism gives two ordinal representatives of the same order.
**Formalization:** The source and target relations may be different predicates. -/
theorem orderType_eq_iff_isomorphic {r s : V → V → Prop} {A B : V}
    (hA : IsWellOrderOn r A) (hB : IsWellOrderOn s B) :
    orderType r A = orderType s B ↔ OrderIsomorphic r s A B := by
  constructor
  · intro he
    have hAi := orderType_isomorphic hA
    rw [he] at hAi
    exact hAi.trans (orderType_isomorphic hB).symm
  · intro hi
    exact orderType_eq_of_isomorphic (orderType_isOrdinal hB)
      (hi.trans (orderType_isomorphic hB))

/-- **Source:** Jech, Chapter 2, Corollary 2.6 and Theorem 2.12, pp. 18, 20.
**Statement:** Every isomorphism from a well-order onto its order type is
the canonical order-type graph.
**Proof:** Apply uniqueness of isomorphisms between well-orders.
**Formalization:** The conclusion is equality of internal graph sets. -/
theorem orderTypeMap_unique {r : V → V → Prop} {A f : V}
    (hA : IsWellOrderOn r A)
    (hf : IsOrderIsomorphism r (fun x y : V => x ∈ˢ y) A (orderType r A) f) :
    f = orderTypeMap r A :=
  order_isomorphism_unique hA hf (orderTypeMap_isomorphism hA)

/-- **Source:** Jech, Chapter 2, Theorem 2.12, p. 20, set-coded relation form.
**Statement:** A set-coded well-order is isomorphic to a unique ordinal.
**Proof:** Apply the theorem to the membership predicate of its relation graph.
**Formalization:** Both the input relation and the witnessing isomorphisms are
sets; no metatheoretic ordering replaces the supplied graph. -/
theorem setWellOrder_unique_ordinal {R A : V} (hA : IsSetWellOrderOn R A) :
    ∃ a, (IsOrdinal a ∧
        OrderIsomorphic (RelationHolds R) (fun x y : V => x ∈ˢ y) A a) ∧
      ∀ b, (IsOrdinal b ∧
        OrderIsomorphic (RelationHolds R) (fun x y : V => x ∈ˢ y) A b) → b = a :=
  wellOrder_unique_ordinal hA.2

/-- **Source:** Jech, Chapter 2, Theorem 2.12, p. 20, set-coded canonical map.
**Statement:** The order type of a set-coded well-order is an ordinal, and
the canonical internal graph is an isomorphism onto it.
**Proof:** Apply the ordinal and canonical-map laws to the supplied relation.
**Formalization:** Gives a direct interface for later statements formulated
with relations as sets of ordered pairs. -/
theorem setWellOrder_orderTypeMap {R A : V} (hA : IsSetWellOrderOn R A) :
    IsOrdinal (orderType (RelationHolds R) A) ∧
      IsOrderIsomorphism (RelationHolds R) (fun x y : V => x ∈ˢ y)
        A (orderType (RelationHolds R) A) (orderTypeMap (RelationHolds R) A) :=
  ⟨orderType_isOrdinal hA.2, orderTypeMap_isomorphism hA.2⟩

end Jech.Chapter02
