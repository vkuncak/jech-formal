import Jech.Chapter02.Orders
import Jech.Chapter01.Functions

/-!
# Comparing ordered sets by their structure

## An isomorphism preserves every comparison

Suppose $A$ and $B$ carry strict orders $<_A$ and $<_B$. An
**order-preserving map** $f:A\to B$ satisfies

$$x<_A y\quad\Longrightarrow\quad f(x)<_B f(y).$$

When the orders are linear, such a map is also called **increasing**.
Its values lie in $B$, and it has an output at every member of $A$.
These domain and codomain conditions matter when we later apply the
same map repeatedly.

An **order isomorphism** is a bijection whose forward and inverse maps
both preserve order. An equivalent formulation says that it preserves
and reflects strict comparison:

$$x<_A y\quad\Longleftrightarrow\quad f(x)<_B f(y).$$

Thus an isomorphism changes the names of the elements without changing
their ordered arrangement. An isomorphism from an ordered set to itself
is an **automorphism**.

The objects called functions here are the sets of ordered pairs developed
in Chapter 1. Even when an external assignment conveniently describes a
map, the witness of an isomorphism is its set-coded graph. Two maps are
equal when their graphs are equal; agreement on all inputs proves that
equality once their domains are fixed.
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01
universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 2, pp. 17–18, order-preserving functions.
**Definition:** A set-coded function from `A` to `B` preserves every strict
comparison of the specified relations.
**Rationale:** The graph's domain and codomain requirements are included.
**Formalization:** Predicate relations are interpreted only on their carriers. -/
def OrderPreserving (r s : V → V → Prop) (A B f : V) : Prop :=
  IsFunctionFrom f A B ∧
    ∀ x, x ∈ˢ A → ∀ y, y ∈ˢ A → r x y → s (value f x) (value f y)

/-- **Source:** Jech, Chapter 2, p. 18, order isomorphism.
**Definition:** An order isomorphism is a set-coded bijection that preserves and
reflects the strict relation.
**Rationale:** For a bijection this is equivalent to preserving order in both
directions, including its inverse.
**Formalization:** The equivalence with the printed inverse-map definition is
proved below; the map witness is an element of the original set universe. -/
def IsOrderIsomorphism (r s : V → V → Prop) (A B f : V) : Prop :=
  IsBijectionFrom f A B ∧
    ∀ x, x ∈ˢ A → ∀ y, y ∈ˢ A → (r x y ↔ s (value f x) (value f y))

/-- **Source:** Jech, Chapter 2, pp. 18–19, isomorphic ordered sets.
**Definition:** Two relation structures are order-isomorphic when an internal
graph witnesses an order isomorphism between their carriers.
**Rationale:** The existence predicate separates a structure comparison from
the chosen map that witnesses it.
**Formalization:** The order axioms are separate hypotheses in the theorems
which need them. -/
def OrderIsomorphic (r s : V → V → Prop) (A B : V) : Prop :=
  ∃ f : V, IsOrderIsomorphism r s A B f

/-- **Source:** Jech, Chapter 2, pp. 17–18, values of mappings.
**Statement:** A function from one set to another takes each domain member to
a member of the stated codomain.
**Proof:** Its value belongs to the graph range, which lies in the codomain.
**Formalization:** This is a carrier-oriented form of the Chapter 1 graph API. -/
theorem function_value_mem {f A B x : V} (hf : IsFunctionFrom f A B)
    (hx : x ∈ˢ A) : value f x ∈ˢ B :=
  hf.2.2 _ (value_mem_ran hf.1 (hf.2.1.symm ▸ hx))

/-- **Source:** Jech, Chapter 2, p. 18, bijective mappings.
**Statement:** Equal values of a bijection on its domain have equal inputs.
**Proof:** Both evaluation pairs occur in the graph, whose injectivity identifies
their first coordinates.
**Formalization:** Domain hypotheses exclude irrelevant totalized values. -/
theorem bijection_value_injective {f A B x y : V}
    (hf : IsBijectionFrom f A B) (hx : x ∈ˢ A) (hy : y ∈ˢ A)
    (he : value f x = value f y) : x = y := by
  have hpx := pair_value_mem hf.1.1 (hf.1.2.1.symm ▸ hx)
  have hpy := pair_value_mem hf.1.1 (hf.1.2.1.symm ▸ hy)
  rw [← he] at hpy
  exact hf.2.1 x y (value f x) hpx hpy

/-- **Source:** Jech, Chapter 2, p. 18, inverse maps.
**Statement:** Applying the inverse of a bijection after the original map
recovers each member of the original domain.
**Proof:** Reverse its evaluation pair.
**Formalization:** The inverse is the Chapter 1 set-coded inverse graph. -/
theorem bijection_inverse_value {f A B x : V}
    (hf : IsBijectionFrom f A B) (hx : x ∈ˢ A) :
    value (Jech.Chapter01.inverse f) (value f x) = x :=
  value_inverse_of_pair hf.2.1 (pair_value_mem hf.1.1 (hf.1.2.1.symm ▸ hx))

/-- **Source:** Jech, Chapter 2, p. 18, inverse maps.
**Statement:** A bijection applied after its inverse recovers every member of
its codomain.
**Proof:** Surjectivity supplies a graph pair with that output, and reversing
the pair identifies the inverse value.
**Formalization:** No choice of a preimage is retained as additional data. -/
theorem bijection_value_inverse {f A B y : V}
    (hf : IsBijectionFrom f A B) (hy : y ∈ˢ B) :
    value f (value (Jech.Chapter01.inverse f) y) = y := by
  obtain ⟨x, hxy⟩ := mem_ran.mp (hf.2.2.symm ▸ hy)
  rw [value_inverse_of_pair hf.2.1 hxy]
  exact value_eq_of_pair hf.1.1 hxy

/-- **Source:** Jech, Chapter 2, pp. 18, 25, composition of isomorphisms.
**Statement:** The composite of bijections from `A` to `B` and from `B` to `C`
is a bijection from `A` to `C`.
**Proof:** Shared final outputs identify intermediate values and then inputs;
two successive preimages prove surjectivity.
**Formalization:** `compose g f` applies `f` first. -/
theorem compose_isBijectionFrom {f g A B C : V}
    (hg : IsBijectionFrom g B C) (hf : IsBijectionFrom f A B) :
    IsBijectionFrom (compose g f) A C := by
  have hm := compose_isFunctionFrom hg.1 hf.1
  refine ⟨hm, ?_, Subset.antisymm hm.2.2 ?_⟩
  · intro x y z hx hy
    obtain ⟨a, hxa, haz⟩ := kpair_mem_compose.mp hx
    obtain ⟨b, hyb, hbz⟩ := kpair_mem_compose.mp hy
    obtain rfl := hg.2.1 a b z haz hbz
    exact hf.2.1 x y a hxa hyb
  · intro z hz
    obtain ⟨y, hyz⟩ := mem_ran.mp (hg.2.2.symm ▸ hz)
    have hy : y ∈ˢ B := hg.1.2.1 ▸ mem_dom.mpr ⟨z, hyz⟩
    obtain ⟨x, hxy⟩ := mem_ran.mp (hf.2.2.symm ▸ hy)
    exact mem_ran.mpr ⟨x, kpair_mem_compose.mpr ⟨y, hxy, hyz⟩⟩

/-- **Source:** Jech, Chapter 2, pp. 18, 25, composite maps.
**Statement:** A composite of functions with matching carriers evaluates by
successive evaluation.
**Proof:** The codomain condition supplies the range-domain compatibility
required by the Chapter 1 composition theorem.
**Formalization:** The input hypothesis is stated in the declared carrier. -/
theorem value_compose_from {f g A B C x : V}
    (hg : IsFunctionFrom g B C) (hf : IsFunctionFrom f A B) (hx : x ∈ˢ A) :
    value (compose g f) x = value g (value f x) :=
  value_compose hg.1 hf.1 (fun y hy => hg.2.1.symm ▸ hf.2.2 y hy)
    (hf.2.1.symm ▸ hx)

/-- **Source:** Jech, Chapter 2, pp. 18, 25, the identity isomorphism.
**Definition:** The identity graph on a carrier sends each member to itself.
**Rationale:** Its graph is the natural witness for reflexivity of isomorphism.
**Formalization:** This uses the Chapter 1 graph bridge, retaining an internal
set as the function witness. **Axiom note:** That bridge uses Replacement. -/
noncomputable def identityOrderMap (A : V) : V := graph A (fun x => x)

/-- **Source:** Jech, Chapter 2, pp. 18, 25, the identity map.
**Statement:** The identity graph takes each carrier member to itself.
**Proof:** Its defining pair belongs to the graph.
**Formalization:** No claim is made about an input outside the carrier. -/
theorem value_identityOrderMap {A x : V} (hx : x ∈ˢ A) :
    value (identityOrderMap A) x = x :=
  value_eq_of_pair (graph_isFunction A (fun y => y))
    (kpair_mem_graph.mpr ⟨hx, rfl⟩)

/-- **Source:** Jech, Chapter 2, p. 25, Exercise 2.1, identity witness.
**Statement:** The identity graph is a bijection on its carrier.
**Proof:** The identity assignment maps into the carrier, is injective, and
has each carrier member as its own preimage.
**Formalization:** All three properties are transported to the set-coded graph. -/
theorem identityOrderMap_bijective (A : V) :
    IsBijectionFrom (identityOrderMap A) A A :=
  graph_isBijectionFrom (fun _ hx => hx) (fun _ _ _ _ he => he)
    (fun y hy => ⟨y, hy, rfl⟩)

/-- **Source:** Jech, Chapter 2, p. 18, order isomorphisms.
**Statement:** An order isomorphism is order-preserving.
**Proof:** Take the forward direction of its comparison equivalence.
**Formalization:** The original set-coded graph is retained. -/
theorem IsOrderIsomorphism.orderPreserving {r s : V → V → Prop} {A B f : V}
    (hf : IsOrderIsomorphism r s A B f) : OrderPreserving r s A B f :=
  ⟨hf.1.1, fun x hx y hy hxy => (hf.2 x hx y hy).mp hxy⟩

/-- **Source:** Jech, Chapter 2, p. 18, order isomorphisms.
**Statement:** The inverse graph of an order isomorphism is an order
isomorphism in the reverse direction.
**Proof:** Apply the original comparison equivalence to inverse images, then
cancel the two inverse compositions.
**Formalization:** Bijection inversion is the Chapter 1 graph theorem. -/
theorem IsOrderIsomorphism.inverse {r s : V → V → Prop} {A B f : V}
    (hf : IsOrderIsomorphism r s A B f) :
    IsOrderIsomorphism s r B A (Jech.Chapter01.inverse f) := by
  have hi := inverse_isBijectionFrom hf.1
  refine ⟨hi, ?_⟩
  intro x hx y hy
  have h := (hf.2 (value (Jech.Chapter01.inverse f) x) (function_value_mem hi.1 hx)
    (value (Jech.Chapter01.inverse f) y) (function_value_mem hi.1 hy)).symm
  rw [bijection_value_inverse hf.1 hx, bijection_value_inverse hf.1 hy] at h
  exact h

/-- **Source:** Jech, Chapter 2, p. 18, definition of isomorphism.
**Statement:** For a bijection, preserving and reflecting order is equivalent
to order preservation by both the map and its inverse.
**Proof:** Reflection is inverse preservation after cancelling inverse values.
**Formalization:** This proves the equivalence of the formal predicate with
the book's forward-and-inverse formulation. -/
theorem isOrderIsomorphism_iff_preserves_both {r s : V → V → Prop} {A B f : V}
    (hf : IsBijectionFrom f A B) :
    IsOrderIsomorphism r s A B f ↔
      OrderPreserving r s A B f ∧ OrderPreserving s r B A (Jech.Chapter01.inverse f) := by
  constructor
  · intro h
    exact ⟨h.orderPreserving, h.inverse.orderPreserving⟩
  · rintro ⟨hforward, hbackward⟩
    refine ⟨hf, fun x hx y hy => ⟨hforward.2 x hx y hy, ?_⟩⟩
    intro hxy
    have h := hbackward.2 (value f x) (function_value_mem hf.1 hx)
      (value f y) (function_value_mem hf.1 hy) hxy
    rw [bijection_inverse_value hf hx, bijection_inverse_value hf hy] at h
    exact h

/-!
## Exercise 2.1: isomorphism is an equivalence relation

**Statement.** Show that being order-isomorphic is an equivalence relation
on the class of partially ordered sets. In particular, prove reflexivity,
symmetry, and transitivity using actual isomorphisms.

<details class="proof" markdown="1">
<summary>Solution</summary>

The identity map gives reflexivity. It is a bijection, and replacing an
element by itself leaves every comparison unchanged. If $f:A\to B$ is
an isomorphism, then its inverse is a bijection from $B$ to $A$ and
preserves exactly the reversed correspondence of comparisons; this gives
symmetry.

Finally, let $f:A\to B$ and $g:B\to C$ be isomorphisms. The composite
$g\circ f$ is a bijection, and for $x,y\in A$,

$$x<_A y\iff f(x)<_B f(y)\iff g(f(x))<_C g(f(y)).$$

It is therefore an isomorphism from $A$ to $C$. These constructions
operate on any chosen carriers. There is no need to collect all partially
ordered sets into a set; the equivalence assertion is about their class.

</details>
-/

/-- **Source:** Jech, Chapter 2, p. 25, Exercise 2.1, reflexivity witness.
**Statement:** The identity graph is an isomorphism of a relation structure
with itself.
**Proof:** Its values are unchanged, so comparison is unchanged.
**Formalization:** No order axioms are needed for this general identity fact. -/
theorem identityOrderMap_isomorphism (r : V → V → Prop) (A : V) :
    IsOrderIsomorphism r r A A (identityOrderMap A) := by
  refine ⟨identityOrderMap_bijective A, ?_⟩
  intro x hx y hy
  rw [value_identityOrderMap hx, value_identityOrderMap hy]

/-- **Source:** Jech, Chapter 2, p. 25, Exercise 2.1, transitivity witness.
**Statement:** A composite of order isomorphisms is an order isomorphism.
**Proof:** Compose the bijections and the two comparison equivalences.
**Formalization:** The result uses the Chapter 1 internal composite graph. -/
theorem IsOrderIsomorphism.compose {r s t : V → V → Prop} {A B C f g : V}
    (hg : IsOrderIsomorphism s t B C g) (hf : IsOrderIsomorphism r s A B f) :
    IsOrderIsomorphism r t A C (compose g f) := by
  refine ⟨compose_isBijectionFrom hg.1 hf.1, ?_⟩
  intro x hx y hy
  rw [value_compose_from hg.1.1 hf.1.1 hx, value_compose_from hg.1.1 hf.1.1 hy]
  exact (hf.2 x hx y hy).trans
    (hg.2 (value f x) (function_value_mem hf.1.1 hx)
      (value f y) (function_value_mem hf.1.1 hy))

/-- **Source:** Jech, Chapter 2, p. 25, Exercise 2.1, reflexivity.
**Statement:** Every relation structure is isomorphic to itself.
**Proof:** Use its identity graph.
**Formalization:** This in particular applies to every partially ordered set. -/
theorem OrderIsomorphic.refl (r : V → V → Prop) (A : V) :
    OrderIsomorphic r r A A := ⟨identityOrderMap A, identityOrderMap_isomorphism r A⟩

/-- **Source:** Jech, Chapter 2, p. 25, Exercise 2.1, symmetry.
**Statement:** If one structure is isomorphic to another, the second is
isomorphic to the first.
**Proof:** Invert a witnessing isomorphism.
**Formalization:** The witness remains a set-coded graph. -/
theorem OrderIsomorphic.symm {r s : V → V → Prop} {A B : V}
    (h : OrderIsomorphic r s A B) : OrderIsomorphic s r B A := by
  obtain ⟨f, hf⟩ := h
  exact ⟨Jech.Chapter01.inverse f, hf.inverse⟩

/-- **Source:** Jech, Chapter 2, p. 25, Exercise 2.1, transitivity.
**Statement:** Two successive isomorphisms give an isomorphism between the
first and last structures.
**Proof:** Compose the two witnessing graphs.
**Formalization:** The middle carrier and relation must match. -/
theorem OrderIsomorphic.trans {r s t : V → V → Prop} {A B C : V}
    (hAB : OrderIsomorphic r s A B) (hBC : OrderIsomorphic s t B C) :
    OrderIsomorphic r t A C := by
  obtain ⟨f, hf⟩ := hAB
  obtain ⟨g, hg⟩ := hBC
  exact ⟨compose g f, hg.compose hf⟩

/-!
## Increasing maps cannot move a point backward

A well-order has a first point in every nonempty collection of its
members. This rules out a phenomenon that occurs in other linear orders:
an increasing self-map cannot shift a point to an earlier position.

**Lemma 2.4.** If $W$ is well-ordered and $f:W\to W$ is increasing,
then $x\le f(x)$ for every $x\in W$.

<details class="proof" markdown="1">
<summary>Proof</summary>

Suppose some point moves backward. Separation forms the set

$$X=\{x\in W:f(x)<x\}.$$

Choose its least element $z$. Put $w=f(z)$. Then $w<z$, and
order preservation applied to that comparison gives
$f(w)<f(z)=w$. Thus $w$ is another member of $X$, earlier than its
least member $z$, a contradiction. No point moves backward. Linear
comparison now leaves exactly the possibilities $x=f(x)$ and $x<f(x)$.

</details>

The codomain condition $f[W]\subseteq W$ is used when taking $w=f(z)$:
it ensures that the next application of $f$ and the order comparisons
still take place inside the same well-order.
-/

/-- **Source:** Jech, Chapter 2, p. 18, Lemma 2.4, least-counterexample step.
**Statement:** An increasing self-map of a well-order never sends a member
strictly below itself.
**Proof:** The least backward-moving input would have an earlier
backward-moving image.
**Formalization:** Separation forms the counterexample set, and the explicit
well-order hypothesis supplies its least element. **Axiom note:** No global
Regularity principle is used. -/
theorem increasing_not_lt_self {r : V → V → Prop} {W f : V}
    (hW : IsWellOrderOn r W) (hf : OrderPreserving r r W W f)
    {x : V} (hx : x ∈ˢ W) : ¬ r (value f x) x := by
  intro hbad
  let X := sep W (fun z => r (value f z) z)
  have hX : ∃ z, z ∈ˢ X := ⟨x, mem_sep.mpr ⟨hx, hbad⟩⟩
  obtain ⟨z, hz, hleast⟩ := hW.least X sep_subset hX
  have hzW : z ∈ˢ W := (mem_sep.mp hz).1
  have hzbad : r (value f z) z := (mem_sep.mp hz).2
  have hwW : value f z ∈ˢ W := function_value_mem hf.1 hzW
  have hwbad : r (value f (value f z)) (value f z) :=
    hf.2 (value f z) hwW z hzW hzbad
  have hwX : value f z ∈ˢ X := mem_sep.mpr ⟨hwW, hwbad⟩
  rcases hleast (value f z) hwX with he | hzw
  · rw [he] at hzbad
    exact hW.irrefl hzW hzbad
  · exact hW.irrefl hzW (hW.trans hzW hwW hzW hzw hzbad)

/-- **Source:** Jech, Chapter 2, p. 18, Lemma 2.4.
**Statement:** Each member of a well-order is equal to or below its image
under an increasing self-map.
**Proof:** Linear comparison and the preceding least-counterexample argument
exclude the image being below the input.
**Formalization:** Nonstrict comparison is written as equality or strict
comparison, without introducing a second relation code. -/
theorem increasing_ge_self {r : V → V → Prop} {W f : V}
    (hW : IsWellOrderOn r W) (hf : OrderPreserving r r W W f)
    {x : V} (hx : x ∈ˢ W) : x = value f x ∨ r x (value f x) := by
  rcases hW.trichotomy hx (function_value_mem hf.1 hx) with h | he | h
  · exact Or.inr h
  · exact Or.inl he
  · exact False.elim (increasing_not_lt_self hW hf hx h)

/-!
## Well-orders have rigid isomorphisms

**Corollary 2.5.** The identity is the only automorphism of a well-order.

<details class="proof" markdown="1">
<summary>Proof</summary>

Apply Lemma 2.4 to an automorphism $f$ and to its inverse. The first
application gives $x\le f(x)$. Applying the inverse inequality at
$f(x)$ gives $f(x)\le f^{-1}(f(x))=x$. Both inequalities hold in a
strict linear order, so $f(x)=x$. Every graph pair is therefore an
identity pair, and every identity pair occurs because the domain is all
of $W$.

</details>

**Corollary 2.6.** If two well-ordered sets are isomorphic, the
isomorphism between them is unique.

<details class="proof" markdown="1">
<summary>Proof</summary>

If $f,g:A\to B$ are isomorphisms, then $g^{-1}\circ f$ is an
automorphism of $A$. By Corollary 2.5 it fixes every point. Applying $g$
to $g^{-1}(f(x))=x$ gives $f(x)=g(x)$. Both maps have the same domain,
so pointwise agreement proves equality of their set-coded graphs.

</details>

This rigidity explains why an order type can be a canonical description
of a well-ordered arrangement. Once two arrangements have been matched,
there is no further freedom to permute their points while preserving
the order.
-/

/-- **Source:** Jech, Chapter 2, p. 18, Corollary 2.5, pointwise form.
**Statement:** Every automorphism of a well-order fixes every carrier member.
**Proof:** The map and its inverse both satisfy Lemma 2.4; opposite strict
comparisons are impossible.
**Formalization:** Inverse cancellation is proved from graph pairs. -/
theorem order_automorphism_value {r : V → V → Prop} {W f : V}
    (hW : IsWellOrderOn r W) (hf : IsOrderIsomorphism r r W W f)
    {x : V} (hx : x ∈ˢ W) : value f x = x := by
  have hfx := function_value_mem hf.1.1 hx
  have hforward := increasing_ge_self hW hf.orderPreserving hx
  have hbackward := increasing_ge_self hW hf.inverse.orderPreserving hfx
  rw [bijection_inverse_value hf.1 hx] at hbackward
  rcases hforward with he | hlt
  · exact he.symm
  · rcases hbackward with he | hgt
    · exact he
    · exact False.elim (hW.irrefl hx (hW.trans hx hfx hx hlt hgt))

/-- **Source:** Jech, Chapter 2, p. 18, Corollary 2.5.
**Statement:** Every automorphism graph of a well-order equals its identity
graph.
**Proof:** The graphs have the same domain and agree at every input.
**Formalization:** This proves equality of sets, not only of external
evaluation functions. -/
theorem order_automorphism_eq_identity {r : V → V → Prop} {W f : V}
    (hW : IsWellOrderOn r W) (hf : IsOrderIsomorphism r r W W f) :
    f = identityOrderMap W := by
  apply function_ext hf.1.1.1 (graph_isFunction W (fun x => x))
  · exact hf.1.1.2.1.trans (dom_graph W (fun x => x)).symm
  · intro x hx
    have hxW : x ∈ˢ W := hf.1.1.2.1 ▸ hx
    change value f x = value (identityOrderMap W) x
    rw [value_identityOrderMap hxW]
    exact order_automorphism_value hW hf hxW

/-- **Source:** Jech, Chapter 2, p. 18, Corollary 2.6.
**Statement:** Two order isomorphisms from the same well-order into the same
ordered structure are equal.
**Proof:** Compose one map with the inverse of the other; rigidity makes the
composite the identity, and cancellation proves equal values.
**Formalization:** Only the source well-order is needed: the two isomorphism
hypotheses already transfer its structure to the target. -/
theorem order_isomorphism_unique {r s : V → V → Prop} {A B f g : V}
    (hA : IsWellOrderOn r A) (hf : IsOrderIsomorphism r s A B f)
    (hg : IsOrderIsomorphism r s A B g) : f = g := by
  apply function_ext hf.1.1.1 hg.1.1.1 (hf.1.1.2.1.trans hg.1.1.2.1.symm)
  intro x hx
  have hxA : x ∈ˢ A := hf.1.1.2.1 ▸ hx
  have hc := order_automorphism_value hA (hg.inverse.compose hf) hxA
  rw [value_compose_from (inverse_isBijectionFrom hg.1).1 hf.1.1 hxA] at hc
  have he := congrArg (value g) hc
  rw [bijection_value_inverse hg.1 (function_value_mem hf.1.1 hxA)] at he
  exact he

/-!
## A well-order cannot match a proper initial segment of itself

For $a\in W$, the **initial segment below $a$** is

$$W(a)=\{x\in W:x<a\}.$$

It inherits the order of $W$. It omits $a$ itself, so it is a proper
part of $W$.

**Lemma 2.7.** No well-ordered set is isomorphic to one of its own
initial segments.

<details class="proof" markdown="1">
<summary>Proof</summary>

Suppose $f:W\to W(a)$ were an isomorphism, where $a\in W$.
Every output is a member of $W$, so the same graph is an increasing
self-map of $W$. Lemma 2.4 says that $f(a)$ cannot lie below $a$.
But every member of its range $W(a)$ does lie below $a$. In particular
$f(a)<a$, a contradiction.

</details>

The cutting point must belong to $W$. An unrestricted downward-closed
subset may be all of $W$; the lemma concerns the proper segments cut
at actual members. This distinction will matter in the comparison
theorem, where exactly one of two well-orders is either fully matched
or exhausted before the other.
-/

/-- **Source:** Jech, Chapter 2, p. 18, Lemma 2.7.
**Statement:** A well-order is not isomorphic to its initial segment cut at
one of its members.
**Proof:** Such an isomorphism would be an increasing self-map taking the
cutting point to a strictly earlier point.
**Formalization:** The domain member hypothesis ensures that evaluation at
the cutting point is defined. -/
theorem not_isomorphic_initialSegment {r : V → V → Prop} {W a : V}
    (hW : IsWellOrderOn r W) (ha : a ∈ˢ W) :
    ¬ OrderIsomorphic r r W (initialSegment r W a) := by
  rintro ⟨f, hf⟩
  have hself : IsFunctionFrom f W W :=
    ⟨hf.1.1.1, hf.1.1.2.1, fun y hy => (mem_initialSegment.mp (hf.1.1.2.2 y hy)).1⟩
  have hpres : OrderPreserving r r W W f :=
    ⟨hself, fun x hx y hy hxy => (hf.2 x hx y hy).mp hxy⟩
  have hfa := function_value_mem hf.1.1 ha
  exact increasing_not_lt_self hW hpres ha (mem_initialSegment.mp hfa).2

end Jech.Chapter02
