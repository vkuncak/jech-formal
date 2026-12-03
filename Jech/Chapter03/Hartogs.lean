import Jech.Chapter03.InitialOrdinals

/-!
# Hartogs' ordinal and larger cardinals

## Bounding every ordinal that fits into a set

For a set $X$, ask which ordinals admit an injection into $X$. Every
smaller ordinal also fits whenever a larger one does, by restricting an
injection. We will prove that the ordinals that fit form a set, and that
this set is itself an ordinal. It is the **Hartogs ordinal** $h(X)$.

**Equation (3.11).** The ordinal $h(X)$ is the least ordinal admitting
no injection into $X$.

The construction works for every set $X$, without assuming that $X$
can be well-ordered. An injection of an ordinal into $X$ well-orders
its image, but need not order all of $X$. This distinction lets us
bound the well-orderable sizes occurring inside an arbitrary set.

### A set of possible well-orderings

A well-order of a subset of $X$ consists of two pieces of data:
its carrier $A\subseteq X$ and its relation $R\subseteq X\times X$.
The pair $(A,R)$ belongs to the set

$$\mathcal P(X)\times\mathcal P(X\times X).$$

Separation retains exactly those pairs for which $R$ well-orders $A$.
Replacement then collects their ordinal order types. This supplies a
set bound for every ordinal admitting an injection into $X$.

The carrier must be recorded as well as the relation. The empty strict
relation can well-order both the empty set and a singleton, whose order
types are different. Coding only the relation would lose that distinction.

The code decoders below recover uniquely determined pair coordinates.
The order type is also uniquely determined by the supplied well-order.
Thus this collection does not choose a well-order for each arbitrary
subset; it collects the types of all the well-orders already present
in the bounded set of codes.
-/

namespace Jech.Chapter03

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def orderCodeCarrier (p : V) : V := by
  classical
  exact if h : ∃ A R : V, p = kpair A R then Classical.choose h else empty

private noncomputable def orderCodeRelation (p : V) : V := by
  classical
  exact if h : ∃ A R : V, p = kpair A R then
    Classical.choose (Classical.choose_spec h) else empty

private theorem orderCodeCarrier_pair (A R : V) : orderCodeCarrier (kpair A R) = A := by
  classical
  have h : ∃ B S : V, kpair A R = kpair B S := ⟨A, R, rfl⟩
  rw [orderCodeCarrier, dite_eq_left h]
  exact (kpair_inj (Classical.choose_spec (Classical.choose_spec h))).1.symm

private theorem orderCodeRelation_pair (A R : V) : orderCodeRelation (kpair A R) = R := by
  classical
  have h : ∃ B S : V, kpair A R = kpair B S := ⟨A, R, rfl⟩
  rw [orderCodeRelation, dite_eq_left h]
  exact (kpair_inj (Classical.choose_spec (Classical.choose_spec h))).2.symm

/-- **Source:** Jech, Chapter 3, bounded well-orderings in the proof of
Lemma 3.4(i), p. 29. **Statement:** A relation on a subset of `X` is a
subset of the square of `X`.
**Proof:** Both coordinates of each relation pair lie in the smaller
carrier and hence in `X`. **Formalization:** Supplies the concrete
power-set bound for the relation codes. -/
theorem relationOn_subset_square {A R X : V} (hR : IsRelationOn R A)
    (hA : A ⊆ˢ X) : R ⊆ˢ prod X X := by
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp (hR p hp)
  exact kpair_mem_prod.mpr ⟨hA x hx, hA y hy⟩

/-- **Source:** Jech, Chapter 3, bounded well-orderings in the proof of
Lemma 3.4(i), p. 29. **Definition:** The well-order codes of `X` are pairs
of a subset carrier and a relation on its ambient square, restricted to
those for which the relation well-orders the carrier.
**Rationale:** Recording both coordinates distinguishes empty and singleton
orders. **Formalization:** Separation is bounded by an explicit product
of two power sets. -/
noncomputable def wellOrderCodes (X : V) : V :=
  sep (prod (power X) (power (prod X X)))
    (fun p => IsSetWellOrderOn (orderCodeRelation p) (orderCodeCarrier p))

/-- **Source:** Jech, Chapter 3, coded well-orderings in Lemma 3.4(i), p. 29.
**Statement:** Membership in the code set is exactly being a pair of a
subset carrier and a set-coded well-order on that carrier.
**Proof:** Decode product membership and the coordinate identities; in
the reverse direction the relation's square bound follows from its carrier.
**Formalization:** No candidate well-order is omitted from the bounded set. -/
theorem mem_wellOrderCodes {X p : V} : p ∈ˢ wellOrderCodes X ↔
    ∃ A R : V, A ⊆ˢ X ∧ IsSetWellOrderOn R A ∧ p = kpair A R := by
  constructor
  · intro hp
    obtain ⟨hpB, hWO⟩ := mem_sep.mp hp
    obtain ⟨A, hA, R, _, rfl⟩ := mem_prod.mp hpB
    rw [orderCodeCarrier_pair, orderCodeRelation_pair] at hWO
    exact ⟨A, R, mem_power.mp hA, hWO, rfl⟩
  · rintro ⟨A, R, hA, hWO, rfl⟩
    apply mem_sep.mpr
    refine ⟨kpair_mem_prod.mpr ⟨mem_power.mpr hA,
      mem_power.mpr (relationOn_subset_square hWO.1 hA)⟩, ?_⟩
    rw [orderCodeCarrier_pair, orderCodeRelation_pair]
    exact hWO

/-- **Source:** Jech, Chapter 3, order-type collection in Lemma 3.4(i),
p. 29. **Definition:** A code is assigned the order type of its decoded
relation on its decoded carrier.
**Rationale:** On the bounded well-order codes this assignment has the
unique ordinal order type required by the source argument.
**Formalization:** Values away from valid codes do not enter the image. -/
noncomputable def wellOrderCodeType (p : V) : V :=
  orderType (RelationHolds (orderCodeRelation p)) (orderCodeCarrier p)

/-- **Source:** Jech, Chapter 3, order-type collection in Lemma 3.4(i),
p. 29. **Statement:** The type assigned to a carrier/relation pair is
precisely the order type of that relation on that carrier.
**Proof:** Decode the two coordinates using ordered-pair injectivity.
**Formalization:** This verifies the representation used by Replacement. -/
theorem wellOrderCodeType_pair (A R : V) :
    wellOrderCodeType (kpair A R) = orderType (RelationHolds R) A := by
  rw [wellOrderCodeType, orderCodeCarrier_pair, orderCodeRelation_pair]

/-- **Source:** Jech, Chapter 3, equation (3.11) and proof of Lemma 3.4(i),
pp. 29–30. **Definition:** Hartogs' set is the Replacement image of all
bounded well-order codes under their ordinal order-type assignment.
**Rationale:** It collects exactly the ordinal types that can fit into `X`.
**Formalization:** Its set existence is established before proving ordinalhood
and least non-embeddability; no universe tower or well-ordering of `X` is used. -/
noncomputable def hartogs (X : V) : V := image wellOrderCodeType (wellOrderCodes X)

/-- **Source:** Jech, Chapter 3, bounded-order proof of equation (3.11),
p. 29. **Statement:** The Hartogs set consists exactly of order types of
set-coded well-orders on subsets of `X`.
**Proof:** Unpack the Replacement image and the exact code membership rule.
**Formalization:** Keeps the subset carrier, relation, and type witness explicit. -/
theorem mem_hartogs_iff_orderType {X a : V} : a ∈ˢ hartogs X ↔
    ∃ A R : V, A ⊆ˢ X ∧ IsSetWellOrderOn R A ∧ a = orderType (RelationHolds R) A := by
  constructor
  · intro ha
    obtain ⟨p, hp, he⟩ := mem_image.mp ha
    obtain ⟨A, R, hA, hR, rfl⟩ := mem_wellOrderCodes.mp hp
    rw [wellOrderCodeType_pair] at he
    exact ⟨A, R, hA, hR, he⟩
  · rintro ⟨A, R, hA, hR, he⟩
    refine mem_image.mpr ⟨kpair A R, mem_wellOrderCodes.mpr ⟨A, R, hA, hR, rfl⟩, ?_⟩
    rw [wellOrderCodeType_pair]
    exact he

/-!
## Exactly the ordinals that inject into the carrier

The bounded-code construction has the desired interpretation:

$$\alpha\in h(X)
\quad\Longleftrightarrow\quad
\alpha\text{ is an ordinal and }|\alpha|\leq|X|.$$

<details class="proof" markdown="1">
<summary>Proof of the interpretation</summary>

A coded well-order on $A\subseteq X$ has an internal isomorphism
from $A$ onto its order type. Invert that bijection and then include
$A$ in $X$. This injects the order type into $X$.

Conversely, suppose an ordinal $\alpha$ injects into $X$ through a
function $f$. The same graph is a bijection from $\alpha$ onto its
range $A\subseteq X$. Pull ordinal membership back along its inverse
to well-order $A$, and form the relation graph by Separation from
$A\times A$. The inverse of $f$ is an isomorphism from this
well-order onto $\alpha$, so uniqueness of ordinal order types makes
its type exactly $\alpha$. The carrier/relation pair is one of the
bounded codes, placing $\alpha$ in $h(X)$.

</details>
-/

/-- **Source:** Jech, Chapter 3, order types fitting into `X` in the proof
of Lemma 3.4(i), p. 29. **Statement:** Every member of the Hartogs set is
an ordinal admitting an injection into `X`.
**Proof:** Its coded well-order has an internal bijection to its type;
invert that map and compose with subset inclusion.
**Formalization:** The injection witness is a set-coded graph. -/
theorem hartogs_member_properties {X a : V} (ha : a ∈ˢ hartogs X) :
    IsOrdinal a ∧ CardinalLE a X := by
  obtain ⟨A, R, hA, hR, rfl⟩ := mem_hartogs_iff_orderType.mp ha
  have hi : EquinumerousSets A (orderType (RelationHolds R) A) :=
    ⟨orderTypeMap (RelationHolds R) A, (orderTypeMap_isomorphism hR.2).1⟩
  exact ⟨orderType_isOrdinal hR.2, hi.symm.cardinalLE.trans (cardinalLE_of_subset hA)⟩

/-- **Source:** Jech, Chapter 3, coding injected ordinals in the proof of
Lemma 3.4(i), p. 29. **Statement:** An ordinal injecting into `X` is the
order type of a set-coded well-order on a subset of `X`.
**Proof:** Use the injection's range as carrier and pull membership back
along its inverse bijection. **Formalization:** Explicitly constructs the
carrier and relation; no general Choice theorem is assumed. -/
theorem ordinal_injection_orderType {X a : V} (ha : IsOrdinal a)
    (hi : CardinalLE a X) :
    ∃ A R : V, A ⊆ˢ X ∧ IsSetWellOrderOn R A ∧ a = orderType (RelationHolds R) A := by
  obtain ⟨f, hf⟩ := hi
  let A := ran f
  let g := Jech.Chapter01.inverse f
  let r := fun x y : V => value g x ∈ˢ value g y
  have hg : IsBijectionFrom g A a := inverse_isBijectionFrom hf.toRange
  have hW : IsWellOrderOn r A := wellOrder_pullback ha.wellOrder hg
  let R := relationGraph r A
  have hR : IsSetWellOrderOn R A := hW.relationGraph
  have hiso : IsOrderIsomorphism (RelationHolds R) (fun x y : V => x ∈ˢ y) A a g := by
    refine ⟨hg, ?_⟩
    intro x hx y hy
    constructor
    · exact fun hxy => (relationHolds_graph.mp hxy).2.2
    · exact fun hxy => relationHolds_graph.mpr ⟨hx, hy, hxy⟩
  exact ⟨A, R, hf.1.2.2, hR, (orderType_eq_of_isomorphic ha ⟨g, hiso⟩).symm⟩

/-- **Source:** Jech, Chapter 3, equation (3.11), p. 29.
**Statement:** The Hartogs set consists exactly of ordinals admitting
internal injections into `X`.
**Proof:** Combine the forward order-type injection and the reverse
transported-order construction. **Formalization:** This is the exact
membership characterization of the bounded Replacement image. -/
theorem mem_hartogs_iff {X a : V} :
    a ∈ˢ hartogs X ↔ IsOrdinal a ∧ CardinalLE a X :=
  ⟨hartogs_member_properties, fun h =>
    mem_hartogs_iff_orderType.mpr (ordinal_injection_orderType h.1 h.2)⟩

/-!
## Why the first ordinal that fails to fit exists

The bounded collection of ordinals that fit into $X$ is itself an
ordinal. Its membership characterization then proves equation (3.11),
including leastness, and shows that this ordinal is a cardinal.

<details class="proof" markdown="1">
<summary>Proof of non-embeddability, leastness, and cardinalhood</summary>

If $\beta<\alpha$ and $\alpha$ injects into $X$, inclusion of
$\beta$ in $\alpha$ followed by that injection shows that $\beta$
also injects into $X$. Consequently $h(X)$ is transitive. Its members
are ordinals. A transitive set of ordinals is an ordinal, so $h(X)$
itself is an ordinal.

If $h(X)$ injected into $X$, the exact membership characterization
would give $h(X)\in h(X)$, contradicting ordinal irreflexivity.
Every smaller ordinal does inject, by the same characterization. Thus
$h(X)$ is exactly the least ordinal that fails to inject into $X$.

It is also a cardinal. If it were equinumerous with a smaller ordinal
$\beta$, that smaller ordinal would inject into $X$. Composing the
bijection with this injection would inject $h(X)$ into $X$, which
we just ruled out.

Only the already supplied orders on bounded carriers enter these
arguments. The proof uses neither a well-order of every set nor a
set-level choice of elements from arbitrary nonempty sets.

</details>
-/

/-- **Source:** Jech, Chapter 3, existence argument for equation (3.11),
p. 29. **Statement:** The Hartogs set is transitive.
**Proof:** Restrict an injection from an ordinal to any smaller ordinal.
**Formalization:** Composition with the internal inclusion graph proves
the needed weak cardinal comparison. -/
theorem hartogs_transitive (X : V) : TransitiveSet (hartogs X) := by
  intro a b ha hb
  obtain ⟨haO, hi⟩ := mem_hartogs_iff.mp ha
  exact mem_hartogs_iff.mpr ⟨haO.mem hb,
    (cardinalLE_of_subset (haO.subset_of_mem hb)).trans hi⟩

/-- **Source:** Jech, Chapter 3, existence of `h(X)` in equation (3.11),
p. 29. **Statement:** The Hartogs set is an ordinal.
**Proof:** It is a transitive set all of whose members are ordinals.
**Formalization:** Set existence comes from the bounded-code image, so
ordinalhood is proved rather than postulated. -/
theorem hartogs_ordinal (X : V) : IsOrdinal (hartogs X) :=
  ordinal_of_transitive_of_members (hartogs_transitive X)
    (fun _ ha => (mem_hartogs_iff.mp ha).1)

/-- **Source:** Jech, Chapter 3, equation (3.11), p. 29.
**Statement:** There is no internal injection from `h(X)` into `X`.
**Proof:** Such an injection would make the ordinal `h(X)` a member of
itself. **Formalization:** Uses ordinal irreflexivity, not global Regularity. -/
theorem hartogs_not_cardinalLE (X : V) : ¬ CardinalLE (hartogs X) X :=
  fun hi => (hartogs_ordinal X).not_mem_self
    (mem_hartogs_iff.mpr ⟨hartogs_ordinal X, hi⟩)

/-- **Source:** Jech, Chapter 3, leastness in equation (3.11), p. 29.
**Statement:** Every ordinal that cannot inject into `X` is at least `h(X)`.
**Proof:** A smaller ordinal belongs to `h(X)` and hence does inject;
ordinal comparison leaves only equality or a larger ordinal.
**Formalization:** Non-strict comparison is internal set inclusion. -/
theorem hartogs_minimal {X a : V} (ha : IsOrdinal a) (hnot : ¬ CardinalLE a X) :
    hartogs X ⊆ˢ a := by
  rcases (hartogs_ordinal X).trichotomy ha with hlt | he | hgt
  · exact ha.subset_of_mem hlt
  · exact he ▸ Subset.refl a
  · exact (hnot (mem_hartogs_iff.mp hgt).2).elim

/-- **Source:** Jech, Chapter 3, equation (3.11), p. 29.
**Statement:** The constructed set has the complete least-non-embeddable
ordinal specification. **Proof:** Combine ordinalhood, failure of injection,
and minimality. **Formalization:** Packages existence and the exact source
characterization for every internal set `X`. -/
theorem hartogs_spec (X : V) :
    IsOrdinal (hartogs X) ∧ ¬ CardinalLE (hartogs X) X ∧
      ∀ a, IsOrdinal a → ¬ CardinalLE a X → hartogs X ⊆ˢ a :=
  ⟨hartogs_ordinal X, hartogs_not_cardinalLE X, fun _ ha hn => hartogs_minimal ha hn⟩

/-- **Source:** Jech, Chapter 3, cardinal conclusion of Lemma 3.4(i),
pp. 29–30. **Statement:** The Hartogs ordinal of every set is a cardinal.
**Proof:** A bijection to a smaller ordinal would compose with that
ordinal's injection into `X`, contradicting Hartogs non-embeddability.
**Formalization:** Does not assume `X` itself is well-orderable. -/
theorem hartogs_cardinal (X : V) : IsCardinal (hartogs X) := by
  refine ⟨hartogs_ordinal X, ?_⟩
  intro b hb he
  exact hartogs_not_cardinalLE X (he.cardinalLE.trans (mem_hartogs_iff.mp hb).2)

/-!
### Consequences of the characterization

Hartogs' construction depends only on the size of $X$. More generally,
if $X$ injects into $Y$, then every ordinal injecting into $X$ also
injects into $Y$, so $h(X)\leq h(Y)$. Bijections therefore preserve
the Hartogs ordinal.

There is always at least one ordinal that fits: zero injects into every
set. Thus $h(X)>0$. For the empty set the answer is exactly one,
since the singleton ordinal cannot inject into the empty set.

**Lemma 3.4(i).** Above every ordinal there is a cardinal.

<details class="proof" markdown="1">
<summary>Proof of the larger-cardinal statement</summary>

To obtain it for an ordinal $\alpha$, take $h(\alpha)$. The identity
injects $\alpha$ into itself, so $\alpha<h(\alpha)$ by the exact
membership characterization. We have already proved that $h(\alpha)$
is a cardinal. In fact $|\alpha|<|h(\alpha)|$: inclusion gives an
injection in that direction, while a bijection would yield the forbidden
injection back into $\alpha$.

</details>
-/

/-- **Source:** Jech, Chapter 3, leastness in equation (3.11), p. 29.
**Statement:** An ordinal satisfying the same least-non-embeddability
specification equals the constructed Hartogs ordinal.
**Proof:** The two leastness assertions give opposite inclusions.
**Formalization:** Establishes uniqueness of the ordinal in the source definition. -/
theorem hartogs_eq_of_spec {X a : V} (ha : IsOrdinal a) (hn : ¬ CardinalLE a X)
    (hmin : ∀ b, IsOrdinal b → ¬ CardinalLE b X → a ⊆ˢ b) : a = hartogs X := by
  have h₁ := hmin _ (hartogs_ordinal X) (hartogs_not_cardinalLE X)
  have h₂ := hartogs_minimal ha hn
  apply ext
  intro x
  exact ⟨h₁ x, h₂ x⟩

/-- **Source:** Jech, Chapter 3, equation (3.11), p. 29.
**Statement:** An ordinal injects into `X` exactly when it is below `h(X)`.
**Proof:** Specialize the exact membership characterization to an ordinal.
**Formalization:** This is the converse direction of least non-embeddability. -/
theorem hartogs_injection_iff {X a : V} (ha : IsOrdinal a) :
    CardinalLE a X ↔ a ∈ˢ hartogs X :=
  ⟨fun hi => mem_hartogs_iff.mpr ⟨ha, hi⟩, fun hm => (mem_hartogs_iff.mp hm).2⟩

/-- **Source:** Jech, Chapter 3, boundary case of equation (3.11), p. 29.
**Statement:** Zero belongs to every Hartogs ordinal.
**Proof:** The empty set injects into every set by inclusion.
**Formalization:** In particular, every Hartogs ordinal is positive. -/
theorem empty_mem_hartogs (X : V) : (empty : V) ∈ˢ hartogs X :=
  mem_hartogs_iff.mpr ⟨ordinal_empty, cardinalLE_of_subset (empty_subset X)⟩

/-- **Source:** Jech, Chapter 3, boundary case of equation (3.11), p. 29.
**Statement:** Every Hartogs ordinal is nonzero.
**Proof:** It contains the empty ordinal.
**Formalization:** This holds even when the original carrier is empty. -/
theorem hartogs_ne_zero (X : V) : hartogs X ≠ empty :=
  ne_empty_of_mem (empty_mem_hartogs X)

/-- **Source:** Jech, Chapter 3, empty-carrier case of equation (3.11), p. 29.
**Statement:** The Hartogs ordinal of the empty set is one.
**Proof:** Zero injects into the empty set, but a function from one into
the empty set would have an impossible value at zero.
**Formalization:** Verifies the construction's empty-carrier boundary. -/
theorem hartogs_empty : hartogs (empty : V) = vsucc empty := by
  have hnot : ¬ CardinalLE (vsucc empty : V) empty := by
    rintro ⟨f, hf⟩
    exact not_mem_empty _ (function_value_mem hf.1 (self_mem_vsucc empty))
  have hupper := hartogs_minimal ordinal_empty.succ hnot
  have hlower : vsucc empty ⊆ˢ hartogs (empty : V) :=
    (hartogs_ordinal empty).succ_subset_iff.mpr (empty_mem_hartogs empty)
  apply ext
  intro x
  exact ⟨hupper x, hlower x⟩

/-- **Source:** Jech, Chapter 3, dependence on embeddable sizes in
equation (3.11), p. 29. **Statement:** An injection from `X` into `Y`
makes `h(X)` a subset of `h(Y)`.
**Proof:** Compose each ordinal's injection into `X` with the given one.
**Formalization:** Neither carrier needs a chosen well-order. -/
theorem hartogs_mono {X Y : V} (hXY : CardinalLE X Y) : hartogs X ⊆ˢ hartogs Y := by
  intro a ha
  obtain ⟨haO, hi⟩ := mem_hartogs_iff.mp ha
  exact mem_hartogs_iff.mpr ⟨haO, hi.trans hXY⟩

/-- **Source:** Jech, Chapter 3, size-invariance of equation (3.11), p. 29.
**Statement:** Equinumerous sets have the same Hartogs ordinal.
**Proof:** The two directions of the bijection give opposite inclusions
by Hartogs monotonicity. **Formalization:** This conclusion is equality
of the internal ordinal representatives. -/
theorem hartogs_congr {X Y : V} (he : EquinumerousSets X Y) : hartogs X = hartogs Y := by
  have h₁ := hartogs_mono he.cardinalLE
  have h₂ := hartogs_mono he.symm.cardinalLE
  apply ext
  intro a
  exact ⟨h₁ a, h₂ a⟩

/-- **Source:** Jech, Chapter 3, ordinal specialization in Lemma 3.4(i),
p. 30. **Statement:** Every ordinal belongs to its own Hartogs ordinal.
**Proof:** Its identity map is an injection into itself.
**Formalization:** This gives the required strict ordinal increase. -/
theorem ordinal_mem_hartogs {a : V} (ha : IsOrdinal a) : a ∈ˢ hartogs a :=
  mem_hartogs_iff.mpr ⟨ha, CardinalLE.refl a⟩

/-- **Source:** Jech, Chapter 3, final comparison in Lemma 3.4(i), p. 30.
**Statement:** An ordinal has strictly smaller cardinality than its
Hartogs ordinal. **Proof:** Ordinal inclusion gives one injection;
a bijection would give the forbidden injection in the other direction.
**Formalization:** The claim is specialized to an ordinal carrier; no
comparability of an arbitrary set with its Hartogs ordinal is asserted. -/
theorem ordinal_cardinalLT_hartogs {a : V} (ha : IsOrdinal a) :
    CardinalLT a (hartogs a) := by
  refine ⟨cardinalLE_of_subset ((hartogs_ordinal a).subset_of_mem (ordinal_mem_hartogs ha)), ?_⟩
  intro he
  exact hartogs_not_cardinalLE a he.symm.cardinalLE

/-- **Source:** Jech, Chapter 3, Lemma 3.4(i), pp. 29–30.
**Statement:** Above every ordinal there is a cardinal.
**Proof:** Its Hartogs ordinal is a cardinal and is strictly larger.
**Formalization:** Supplies an actual internal cardinal witness. -/
theorem cardinal_above {a : V} (ha : IsOrdinal a) : ∃ k, IsCardinal k ∧ a ∈ˢ k :=
  ⟨hartogs a, hartogs_cardinal a, ordinal_mem_hartogs ha⟩

/-!
## Suprema of sets of cardinals

**Lemma 3.4(ii).** If $X$ is a set of cardinals, then $\sup X$ is
a cardinal. As before, the supremum of a set of ordinals is its union.
The assertion includes $X=\varnothing$, whose supremum is zero.

<details class="proof" markdown="1">
<summary>Proof</summary>

Let $\alpha=\bigcup X$. It is an ordinal because all members of
$X$ are ordinals. Suppose a bijection mapped $\alpha$ onto a
smaller ordinal $\beta$. Membership of $\beta$ in the union gives
some $\kappa\in X$ with $\beta<\kappa$. Every member of $X$
is contained in its union, so include $\kappa$ into $\alpha$ and
then apply the proposed bijection. This injects the cardinal $\kappa$
into its smaller ordinal $\beta$, contradicting initiality and
Cantor–Bernstein.

When $X$ is empty, its union has no members, hence is zero. The same
cardinality conclusion applies; no nonempty-family hypothesis was used.

</details>
-/

/-- **Source:** Jech, Chapter 3, Lemma 3.4(ii), p. 30.
**Statement:** The supremum of any set of cardinals is a cardinal.
**Proof:** A bijection of the union to a smaller ordinal would inject one
cardinal in the family into a smaller ordinal, contradicting its initiality.
**Formalization:** The supremum is internal Union, and the empty family
is included without an extra hypothesis. -/
theorem cardinal_sup {X : V} (hX : ∀ k, k ∈ˢ X → IsCardinal k) :
    IsCardinal (sUnion X) := by
  have hO : IsOrdinal (sUnion X) := ordinal_union (fun k hk => (hX k hk).1)
  refine ⟨hO, ?_⟩
  intro b hb he
  obtain ⟨k, hk, hbk⟩ := mem_sUnion.mp hb
  have hkle : CardinalLE k b :=
    (cardinalLE_of_subset (subset_union_of_mem hk)).trans he.cardinalLE
  exact (hX k hk).not_cardinalLE_smaller hbk hkle

/-- **Source:** Jech, Chapter 3, empty-supremum convention in Lemma 3.4(ii),
p. 30. **Statement:** The supremum of the empty family is zero, and zero
is a cardinal. **Proof:** Union of the empty family has no members; apply
the general cardinal-supremum theorem to its vacuous hypothesis.
**Formalization:** Makes the boundary case explicit. -/
theorem cardinal_sup_empty : sUnion (empty : V) = empty ∧ IsCardinal (empty : V) := by
  have he : sUnion (empty : V) = empty := by
    apply eq_empty
    intro x hx
    obtain ⟨A, hA, _⟩ := mem_sUnion.mp hx
    exact not_mem_empty A hA
  refine ⟨he, ?_⟩
  rw [← he]
  exact cardinal_sup (fun k hk => (not_mem_empty k hk).elim)

/-!
## Cardinal successor

For an ordinal $\alpha$, its **cardinal successor** $\alpha^+$
is the least cardinal strictly greater than $\alpha$. Hartogs'
construction supplies it:

$$\alpha^+=h(\alpha).$$

This is a cardinal successor, whereas $\alpha+1$ is an ordinal
successor. The former moves to the next larger initial ordinal; the
latter appends just one position. Their definitions therefore have
different purposes even when their values coincide in finite cases.

<details class="proof" markdown="1">
<summary>Proof of existence and leastness of cardinal successor</summary>

We know that $h(\alpha)$ is a cardinal above $\alpha$. If
$\kappa$ is any cardinal with $\alpha<\kappa$, initiality of
$\kappa$ forbids an injection from $\kappa$ into $\alpha$.
The leastness of the Hartogs ordinal gives
$h(\alpha)\leq\kappa$. Thus it is the required least larger
cardinal.

This also gives a convenient characterization: for a cardinal
$\kappa$, the inequality $\alpha^+\leq\kappa$ is equivalent
to $\alpha<\kappa$. One direction is minimality; in the other,
compose $\alpha<\alpha^+$ with the assumed inclusion.

If two cardinals satisfy the least-larger property, each is included
in the other, so they are equal. Monotonicity follows because an ordinal
inclusion induces an injection and the Hartogs construction preserves
such comparisons.

</details>
-/

/-- **Source:** Jech, Chapter 3, cardinal successor after Lemma 3.4, p. 29.
**Definition:** The cardinal successor of an ordinal is its Hartogs ordinal.
**Rationale:** The following minimality theorem identifies it with the
least cardinal strictly above that ordinal.
**Formalization:** The operation is total on sets, while its ordinal-successor
specification explicitly assumes an ordinal input. -/
noncomputable def cardinalSuccessor (a : V) : V := hartogs a

/-- **Source:** Jech, Chapter 3, cardinal successor after Lemma 3.4, p. 29.
**Statement:** The constructed successor is a cardinal.
**Proof:** Every Hartogs ordinal is a cardinal.
**Formalization:** No well-orderability hypothesis is needed for this property. -/
theorem cardinalSuccessor_isCardinal (a : V) : IsCardinal (cardinalSuccessor a) :=
  hartogs_cardinal a

/-- **Source:** Jech, Chapter 3, cardinal successor after Lemma 3.4, p. 29.
**Statement:** An ordinal is strictly below its cardinal successor.
**Proof:** It injects into itself, so it belongs to its Hartogs ordinal.
**Formalization:** Strict ordinal comparison is internal membership. -/
theorem cardinalSuccessor_gt {a : V} (ha : IsOrdinal a) : a ∈ˢ cardinalSuccessor a :=
  ordinal_mem_hartogs ha

/-- **Source:** Jech, Chapter 3, leastness of cardinal successor, pp. 29–30.
**Statement:** The cardinal successor of `a` is at most every cardinal
strictly above `a`. **Proof:** Such a cardinal cannot inject into its
smaller ordinal `a`, so Hartogs minimality bounds the successor by it.
**Formalization:** Membership in the larger cardinal already implies
ordinalhood of `a`. -/
theorem cardinalSuccessor_minimal {a k : V} (hk : IsCardinal k) (ha : a ∈ˢ k) :
    cardinalSuccessor a ⊆ˢ k :=
  hartogs_minimal hk.1 (hk.not_cardinalLE_smaller ha)

/-- **Source:** Jech, Chapter 3, cardinal successor after Lemma 3.4, p. 29.
**Statement:** The successor is a cardinal strictly above the input ordinal
and below every other such cardinal.
**Proof:** Combine cardinalhood, strict increase, and minimality.
**Formalization:** Packages the exact least-greater-cardinal specification. -/
theorem cardinalSuccessor_spec {a : V} (ha : IsOrdinal a) :
    IsCardinal (cardinalSuccessor a) ∧ a ∈ˢ cardinalSuccessor a ∧
      ∀ k, IsCardinal k → a ∈ˢ k → cardinalSuccessor a ⊆ˢ k :=
  ⟨cardinalSuccessor_isCardinal a, cardinalSuccessor_gt ha,
    fun _ hk hak => cardinalSuccessor_minimal hk hak⟩

/-- **Source:** Jech, Chapter 3, least-greater-cardinal property, pp. 29–30.
**Statement:** A cardinal is at least the successor of an ordinal exactly
when it is strictly above that ordinal.
**Proof:** Minimality gives one direction, and membership of the ordinal
in its successor transfers through the proposed inclusion for the other.
**Formalization:** Distinguishes non-strict and strict ordinal comparisons. -/
theorem cardinalSuccessor_le_iff {a k : V} (ha : IsOrdinal a) (hk : IsCardinal k) :
    cardinalSuccessor a ⊆ˢ k ↔ a ∈ˢ k :=
  ⟨fun h => h a (cardinalSuccessor_gt ha), cardinalSuccessor_minimal hk⟩

/-- **Source:** Jech, Chapter 3, uniqueness of cardinal successor, pp. 29–30.
**Statement:** Any cardinal satisfying the least-larger-cardinal property
equals the constructed successor.
**Proof:** Its leastness bounds it by the constructed successor, whose
minimality gives the reverse inclusion.
**Formalization:** The conclusion is equality of the actual ordinal sets. -/
theorem cardinalSuccessor_unique {a k : V} (hk : IsCardinal k) (ha : a ∈ˢ k)
    (hmin : ∀ l, IsCardinal l → a ∈ˢ l → k ⊆ˢ l) : k = cardinalSuccessor a := by
  have h₁ := hmin _ (cardinalSuccessor_isCardinal a) (cardinalSuccessor_gt (hk.1.mem ha))
  have h₂ := cardinalSuccessor_minimal hk ha
  apply ext
  intro x
  exact ⟨h₁ x, h₂ x⟩

/-- **Source:** Jech, Chapter 3, cardinal successors and the increasing
aleph enumeration, p. 30. **Statement:** Inclusion of inputs gives
inclusion of their cardinal successors.
**Proof:** Inclusion injects, and Hartogs ordinals preserve injection
comparison. **Formalization:** The stronger set-indexed form includes
the intended ordinal monotonicity. -/
theorem cardinalSuccessor_mono {a b : V} (hab : a ⊆ˢ b) :
    cardinalSuccessor a ⊆ˢ cardinalSuccessor b :=
  hartogs_mono (cardinalLE_of_subset hab)

/-- **Source:** Jech, Chapter 3, strict size increase in Lemma 3.4(i), p. 30.
**Statement:** An ordinal has strictly smaller cardinality than its
cardinal successor. **Proof:** Apply the ordinal Hartogs comparison.
**Formalization:** Distinguishes cardinal strictness from the separately
proved ordinal-membership comparison. -/
theorem cardinalSuccessor_cardinalLT {a : V} (ha : IsOrdinal a) :
    CardinalLT a (cardinalSuccessor a) := ordinal_cardinalLT_hartogs ha

end Jech.Chapter03
