import Jech.Chapter07.BooleanSubalgebras

/-!
# Maps preserving Boolean structure

## Homomorphisms, embeddings, and isomorphisms

Equation (7.12) calls a mapping $h:B\to C$ a **homomorphism** when
it sends zero to zero and one to one and preserves join, meet, and
complement. The map is an actual function graph with the stated
source domain. Its range is a subalgebra of the target: operations
on images are images of the corresponding operations on their
preimages.

A homomorphism preserves order, since it preserves the equation
$x\cdot y=x$ characterizing $x\le y$. If it is injective, the same
equation can be reflected back to the source. An **embedding** is
an injective homomorphism; viewed as a map onto its range, it is an
isomorphism with a subalgebra. An **isomorphism** onto the target is
a bijective homomorphism. An automorphism is an isomorphism of an
algebra with itself.

The source also relates isomorphisms to order. This requires an
important qualification: a **bijective** map that preserves and
reflects order is a Boolean isomorphism. Injective order reflection
alone is insufficient; an order embedding need not send the top
element to the target's top. We retain surjectivity in the order
criterion proved in the next module.

<details class="proof" markdown="1">
<summary>Images and order preservation</summary>

The source constants give preimages for the target constants. If
two elements lie in the range, choose their individual preimages
and apply join or meet there. Operation preservation makes the
result's image the required target operation. Complement closure
works with one preimage. Only finitely many existential witnesses
are used in each argument.

When $x\le y$, their meet is $x$. Applying the homomorphism gives
the same meet equation for their images. Conversely, for an injective
homomorphism, the meet equation for the images is an equality of
the images of $x\cdot y$ and $x$. Injectivity recovers the source
meet equation and therefore the source order.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

variable {B b0 b1 C c0 c1 : V}
variable {bj bm cj cm : V → V → V} {bn cn : V → V}

/-- **Source:** Jech, Chapter 7, equation (7.12), p.79.
**Definition:** A Boolean homomorphism is an internal function graph
preserving both constants and all three operations.
**Rationale:** It preserves every finite Boolean expression.
**Formalization:** The source and target algebra proofs specify the
actual carriers and operations; the map's domain is exactly the source. -/
structure IsBooleanHomomorphism
    (_hB : IsBooleanAlgebraOn B b0 b1 bj bm bn)
    (_hC : IsBooleanAlgebraOn C c0 c1 cj cm cn) (f : V) : Prop where
  function : IsFunctionFrom f B C
  map_zero : value f b0 = c0
  map_one : value f b1 = c1
  map_join : ∀ {x y}, x ∈ˢ B → y ∈ˢ B → value f (bj x y) = cj (value f x) (value f y)
  map_meet : ∀ {x y}, x ∈ˢ B → y ∈ˢ B → value f (bm x y) = cm (value f x) (value f y)
  map_neg : ∀ {x}, x ∈ˢ B → value f (bn x) = cn (value f x)

/-- **Source:** Jech, Chapter 7, embeddings, p.79.
**Definition:** A Boolean embedding is an injective homomorphism.
**Rationale:** Its image is a subalgebra isomorphic to the source.
**Formalization:** Injectivity is the existing property of the actual graph. -/
def IsBooleanEmbedding (hB : IsBooleanAlgebraOn B b0 b1 bj bm bn)
    (hC : IsBooleanAlgebraOn C c0 c1 cj cm cn) (f : V) : Prop :=
  IsBooleanHomomorphism hB hC f ∧ IsInjective f

/-- **Source:** Jech, Chapter 7, isomorphisms and automorphisms, p.79.
**Definition:** A Boolean isomorphism onto the target is a bijective
homomorphism. **Rationale:** Its inverse preserves the same structure.
**Formalization:** The existing internal bijection predicate includes
the exact range equality, not only injectivity. -/
def IsBooleanIsomorphism (hB : IsBooleanAlgebraOn B b0 b1 bj bm bn)
    (hC : IsBooleanAlgebraOn C c0 c1 cj cm cn) (f : V) : Prop :=
  IsBooleanHomomorphism hB hC f ∧ IsBijectionFrom f B C

variable {hB : IsBooleanAlgebraOn B b0 b1 bj bm bn}
variable {hC : IsBooleanAlgebraOn C c0 c1 cj cm cn}
variable {f : V}

/-- **Source:** Jech, Chapter 7, range of a homomorphism, p.79.
**Statement:** The actual range of a Boolean homomorphism is a
subalgebra of its target.
**Proof:** Lift the constants and each operation to preimages in the
source, then apply the preservation equations.
**Formalization:** All range witnesses are existing graph pairs; no
uniform choice of preimages is made. -/
theorem IsBooleanHomomorphism.range_subalgebra (hf : IsBooleanHomomorphism hB hC f) :
    IsBooleanSubalgebra (ran f) C c0 c1 cj cm cn := by
  have hv : ∀ x, x ∈ˢ B → value f x ∈ˢ ran f :=
    fun _ hx => value_mem_ran hf.function.1 (hf.function.2.1.symm ▸ hx)
  refine ⟨hf.function.2.2, hf.map_zero ▸ hv b0 hB.zero_mem,
    hf.map_one ▸ hv b1 hB.one_mem, ?_, ?_, ?_⟩
  · intro u v hu hv'
    obtain ⟨x, hx⟩ := mem_ran.mp hu
    obtain ⟨y, hy⟩ := mem_ran.mp hv'
    have hxB : x ∈ˢ B := hf.function.2.1 ▸ mem_dom.mpr ⟨u, hx⟩
    have hyB : y ∈ˢ B := hf.function.2.1 ▸ mem_dom.mpr ⟨v, hy⟩
    have h := hv (bj x y) (hB.join_closed hxB hyB)
    rw [hf.map_join hxB hyB, value_eq_of_pair hf.function.1 hx,
      value_eq_of_pair hf.function.1 hy] at h
    exact h
  · intro u v hu hv'
    obtain ⟨x, hx⟩ := mem_ran.mp hu
    obtain ⟨y, hy⟩ := mem_ran.mp hv'
    have hxB : x ∈ˢ B := hf.function.2.1 ▸ mem_dom.mpr ⟨u, hx⟩
    have hyB : y ∈ˢ B := hf.function.2.1 ▸ mem_dom.mpr ⟨v, hy⟩
    have h := hv (bm x y) (hB.meet_closed hxB hyB)
    rw [hf.map_meet hxB hyB, value_eq_of_pair hf.function.1 hx,
      value_eq_of_pair hf.function.1 hy] at h
    exact h
  · intro u hu
    obtain ⟨x, hx⟩ := mem_ran.mp hu
    have hxB : x ∈ˢ B := hf.function.2.1 ▸ mem_dom.mpr ⟨u, hx⟩
    have h := hv (bn x) (hB.neg_closed hxB)
    rw [hf.map_neg hxB, value_eq_of_pair hf.function.1 hx] at h
    exact h

/-- **Source:** Jech, Chapter 7, homomorphisms preserve order, p.79.
**Statement:** Boolean comparison is preserved by every homomorphism.
**Proof:** Apply meet preservation to the meet equation characterizing
the comparison. **Formalization:** The target memberships follow from
the actual function's range bound. -/
theorem IsBooleanHomomorphism.monotone (hf : IsBooleanHomomorphism hB hC f)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) (hxy : BooleanLE b0 bm bn x y) :
    BooleanLE c0 cm cn (value f x) (value f y) := by
  apply (hC.le_iff_meet_eq (function_value_mem hf.function hx) (function_value_mem hf.function hy)).mpr
  rw [← hf.map_meet hx hy, (hB.le_iff_meet_eq hx hy).mp hxy]

/-- **Source:** Jech, Chapter 7, embeddings reflect order, p.79.
**Statement:** An embedding preserves and reflects Boolean comparison.
**Proof:** In the reverse direction, reflect the target meet equation
through injectivity of the internal graph.
**Formalization:** This starts from operation preservation and does
not assume that an arbitrary order embedding is a homomorphism. -/
theorem IsBooleanEmbedding.order_iff (hf : IsBooleanEmbedding hB hC f)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    BooleanLE b0 bm bn x y ↔ BooleanLE c0 cm cn (value f x) (value f y) := by
  constructor
  · exact hf.1.monotone hx hy
  · intro h
    apply (hB.le_iff_meet_eq hx hy).mpr
    apply (show IsInjectionFrom f B C from ⟨hf.1.function, hf.2⟩).value_injective
      (hB.meet_closed hx hy) hx
    rw [hf.1.map_meet hx hy]
    exact (hC.le_iff_meet_eq (function_value_mem hf.1.function hx)
      (function_value_mem hf.1.function hy)).mp h

/-- **Source:** Jech, Chapter 7, image characterization of embeddings,
p.79. **Statement:** An embedding is an isomorphism from its source
onto the Boolean algebra carried by its actual range.
**Proof:** Retain all operation equations and use the injective graph
as a bijection onto its range.
**Formalization:** The range algebra is the previously proved subalgebra,
not a newly assumed algebra structure. -/
theorem IsBooleanEmbedding.toRange (hf : IsBooleanEmbedding hB hC f) :
    IsBooleanIsomorphism hB (hf.1.range_subalgebra.booleanAlgebra hC) f := by
  have hfunc : IsFunctionFrom f B (ran f) := ⟨hf.1.function.1, hf.1.function.2.1, Subset.refl _⟩
  exact ⟨⟨hfunc, hf.1.map_zero, hf.1.map_one, hf.1.map_join, hf.1.map_meet, hf.1.map_neg⟩,
    hfunc, hf.2, rfl⟩

/-- **Source:** Jech, Chapter 7, Boolean isomorphisms preserve the
partial order, p.79. **Statement:** Every Boolean isomorphism is an
order isomorphism for the induced strict orders.
**Proof:** Its embedding reflects non-strict comparison, and graph
injectivity reflects inequality.
**Formalization:** Uses the existing actual order-isomorphism predicate. -/
theorem IsBooleanIsomorphism.orderIsomorphism (hf : IsBooleanIsomorphism hB hC f) :
    IsOrderIsomorphism (BooleanLT b0 bm bn) (BooleanLT c0 cm cn) B C f := by
  refine ⟨hf.2, ?_⟩
  intro x hx y hy
  have he := (show IsBooleanEmbedding hB hC f from ⟨hf.1, hf.2.2.1⟩).order_iff hx hy
  constructor
  · intro h
    exact ⟨he.mp h.1, fun hv => h.2 (bijection_value_injective hf.2 hx hy hv)⟩
  · intro h
    exact ⟨he.mpr h.1, fun hxy => h.2 (congrArg (value f) hxy)⟩

end Jech.Chapter07
