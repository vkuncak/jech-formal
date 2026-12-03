import Jech.Chapter07.RelativeBooleanAlgebras
import Jech.Chapter07.BooleanIdealQuotients

/-!
# Factoring a homomorphism through its kernel

## Equal classes are exactly equal images

The connection between ideals and homomorphisms on page 80
has a precise graph form. Suppose $h:B\to C$ is an onto
Boolean homomorphism, and $I$ is its kernel. Then $B/I$ is
isomorphic to $C$ by the map $[x]\mapsto h(x)$.

There are two points to verify. First, this rule must be
independent of the representative. The quotient comparison
$[x]\le[y]$ means $x-y\in I$, and this is equivalent to
$h(x)\le h(y)$ because homomorphisms preserve differences.
Thus equal classes are exactly equal images. Second, the rule
must be an actual function on the actual set of classes. We
give it a representative-free definition: for a class $U$,
take the union of its image under the assignment $h$. All
members of this image are the same set $h(x)$, so that union
is exactly $h(x)$.

<details class="proof" markdown="1">
<summary>Proof of the internal quotient isomorphism</summary>

Preservation of meet and complement gives
$h(x-y)=h(x)-h(y)$. Membership of the difference in the kernel
therefore gives exactly the target comparison. Apply this in
both directions to obtain the equal-class/equal-image test.

For any nonempty class, all representative values agree, and
the representative itself belongs to its class. Hence the
union-of-image definition evaluates to that common value.
Its graph is injective by the equal-class test. Every target
member has a source preimage under the original onto graph,
and the class of that preimage maps to it, proving surjectivity.
The comparison test says the bijection preserves and reflects
order. The verified order criterion then proves every Boolean
operation law. No function choosing representatives is used.

</details>

## Exercise 7.23 — A relative algebra as an ideal quotient

**Statement.** For a nonzero $a$ in a Boolean algebra $B$,
prove that $B\mathbin{\upharpoonright}a$ is isomorphic to
$B/I$, where $I=\{x\in B:x\le-a\}$ is the principal
ideal below the complement of $a$.

The projection constructed earlier is exactly the homomorphism
needed here: it sends $x$ to $a\cdot x$, is onto the
relative algebra, and has this principal ideal as its kernel.
The isomorphism from the quotient to the relative algebra sends
$[x]$ to $a\cdot x$; its internal inverse gives the orientation
stated in the exercise.

<details class="proof" markdown="1">
<summary>Solution to Exercise 7.23</summary>

Because $a\ne0$, its complement is not one, so the principal
ideal below $-a$ is proper. The checked projection theorem
gives a Boolean homomorphism onto the relative algebra and the
exact kernel equality. Apply the quotient isomorphism just
proved, then invert its actual bijective graph for an
isomorphism from the relative algebra to the quotient.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]
variable {B b0 b1 C c0 c1 I : V}
variable {bj bm cj cm : V → V → V} {bn cn : V → V}
variable {hB : IsBooleanAlgebraOn B b0 b1 bj bm bn}
variable {hC : IsBooleanAlgebraOn C c0 c1 cj cm cn}

/-- **Source:** Jech, Chapter 7, differences under homomorphisms, pp.79–80.
**Statement:** A Boolean homomorphism preserves directed differences.
**Proof:** A difference is meet with complement, and both operations are preserved.
**Formalization:** Uses evaluations of the actual internal homomorphism graph. -/
theorem IsBooleanHomomorphism.map_difference {f x y : V}
    (hf : IsBooleanHomomorphism hB hC f) (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    value f (booleanDifference bm bn x y) = booleanDifference cm cn (value f x) (value f y) := by
  change value f (bm x (bn y)) = cm (value f x) (cn (value f y))
  rw [hf.map_meet hx (hB.neg_closed hy), hf.map_neg hy]

/-- **Source:** Jech, Chapter 7, quotient order and homomorphism kernel, p.80.
**Statement:** A source difference belongs to the kernel exactly when the first image is below the second.
**Proof:** Evaluate the difference and compare it with target zero.
**Formalization:** The equivalence uses the actual separated kernel carrier. -/
theorem IsBooleanHomomorphism.difference_mem_kernel_iff {f x y : V}
    (hf : IsBooleanHomomorphism hB hC f) (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    booleanDifference bm bn x y ∈ˢ booleanKernel B c0 f ↔
      BooleanLE c0 cm cn (value f x) (value f y) := by
  constructor
  · intro hd
    have he := (mem_sep.mp hd).2
    rw [hf.map_difference hx hy] at he
    exact he
  · intro hd
    exact mem_sep.mpr ⟨hB.difference_closed hx hy,
      (hf.map_difference hx hy).trans hd⟩

/-- **Source:** Jech, Chapter 7, members of an actual ideal quotient, p.80.
**Statement:** The class of every carrier member belongs to the ideal quotient.
**Proof:** Use that member as the defining class witness.
**Formalization:** Requires no representative selection or ideal law. -/
theorem booleanKernelClass_mem {x : V} (hx : x ∈ˢ B) :
    booleanIdealClass B I bj bm bn x ∈ˢ booleanIdealQuotient B I bj bm bn :=
  mem_quotient.mpr ⟨x, hx, rfl⟩

/-- **Source:** Jech, Chapter 7, order in the quotient by a kernel, p.80.
**Statement:** Comparison of kernel classes is exactly comparison of the homomorphism values.
**Proof:** Combine the quotient difference criterion with preservation of directed difference.
**Formalization:** The stated ideal must equal the actual graph kernel. -/
theorem IsBooleanIdeal.quotient_order_value_iff {f x y : V}
    (hI : IsBooleanIdeal hB I) (hf : IsBooleanHomomorphism hB hC f)
    (hker : booleanKernel B c0 f = I) (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    BooleanLE (booleanIdealClass B I bj bm bn b0)
      (booleanIdealMeet B I bj bm bn) (booleanIdealNeg B I bj bm bn)
      (booleanIdealClass B I bj bm bn x) (booleanIdealClass B I bj bm bn y) ↔
      BooleanLE c0 cm cn (value f x) (value f y) := by
  rw [hI.quotient_le_iff hx hy, ← hker]
  exact hf.difference_mem_kernel_iff hx hy

/-- **Source:** Jech, Chapter 7, well-defined quotient values, p.80.
**Statement:** Two kernel classes are equal exactly when their homomorphism values are equal.
**Proof:** Apply the comparison equivalence in both directions and antisymmetry in the two algebras.
**Formalization:** Gives the exact representative-independence criterion. -/
theorem IsBooleanIdeal.class_eq_iff_value {f x y : V}
    (hI : IsBooleanIdeal hB I) (hf : IsBooleanHomomorphism hB hC f)
    (hker : booleanKernel B c0 f = I) (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    booleanIdealClass B I bj bm bn x = booleanIdealClass B I bj bm bn y ↔
      value f x = value f y := by
  have hxQ : booleanIdealClass B I bj bm bn x ∈ˢ booleanIdealQuotient B I bj bm bn :=
    booleanKernelClass_mem hx
  have hyQ : booleanIdealClass B I bj bm bn y ∈ˢ booleanIdealQuotient B I bj bm bn :=
    booleanKernelClass_mem hy
  have hxC := function_value_mem hf.function hx
  have hyC := function_value_mem hf.function hy
  constructor
  · intro he
    apply hC.le_antisymm hxC hyC
    · apply (hI.quotient_order_value_iff hf hker hx hy).mp
      rw [he]
      exact hI.quotientAlgebra.le_refl hyQ
    · apply (hI.quotient_order_value_iff hf hker hy hx).mp
      rw [he]
      exact hI.quotientAlgebra.le_refl hyQ
  · intro he
    apply hI.quotientAlgebra.le_antisymm hxQ hyQ
    · apply (hI.quotient_order_value_iff hf hker hx hy).mpr
      rw [he]
      exact hC.le_refl hyC
    · apply (hI.quotient_order_value_iff hf hker hy hx).mpr
      rw [he]
      exact hC.le_refl hyC

/-- **Source:** Jech, Chapter 7, an internal map out of a kernel quotient, p.80.
**Definition:** Union the actual image of a class under the original function values.
**Rationale:** When those values agree, this union is their common value without selecting a representative.
**Formalization:** Total set-valued assignment; its class evaluation is proved next. -/
noncomputable def booleanClassImage (f U : V) : V := sUnion (image (value f) U)

/-- **Source:** Jech, Chapter 7, evaluation of the kernel factor map, p.80.
**Statement:** On the class of x the representative-free assignment equals the original value at x.
**Proof:** Every class member has the same value, and x itself belongs to its class.
**Formalization:** Uses union and image, with no representative-choice function. -/
theorem booleanClassImage_class {f x : V}
    (hI : IsBooleanIdeal hB I) (hf : IsBooleanHomomorphism hB hC f)
    (hker : booleanKernel B c0 f = I) (hx : x ∈ˢ B) :
    booleanClassImage f (booleanIdealClass B I bj bm bn x) = value f x := by
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨u, hu, hzu⟩ := mem_sUnion.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    have hyB := (mem_equivClass.mp hy).1
    have hclass : booleanIdealClass B I bj bm bn y = booleanIdealClass B I bj bm bn x :=
      equivClass_eq_of_related hI.congruence.equivalence hyB hx (mem_equivClass.mp hy).2
    have he := (hI.class_eq_iff_value hf hker hyB hx).mp hclass
    exact he ▸ hzu
  · intro hz
    exact mem_sUnion.mpr ⟨value f x, mem_image.mpr
      ⟨x, mem_own_equivClass hI.congruence.equivalence hx, rfl⟩, hz⟩

/-- **Source:** Jech, Chapter 7, the kernel quotient factor, p.80 and Exercise 7.23, p.87.
**Definition:** The internal graph of the representative-free assignment on the quotient carrier.
**Rationale:** Realizes the class-to-value rule as an actual function.
**Formalization:** All source classes are bounded by the constructed quotient set. -/
noncomputable def booleanQuotientFactor (B I : V) (join meet : V → V → V)
    (neg : V → V) (f : V) : V :=
  graph (booleanIdealQuotient B I join meet neg) (booleanClassImage f)

/-- **Source:** Jech, Chapter 7, values of the internal quotient factor, p.80.
**Statement:** The factor graph maps the class of x to the original homomorphism value at x.
**Proof:** Evaluate the graph on the class and use the class-image theorem.
**Formalization:** An equality of actual graph evaluations. -/
theorem booleanQuotientFactor_value {f x : V}
    (hI : IsBooleanIdeal hB I) (hf : IsBooleanHomomorphism hB hC f)
    (hker : booleanKernel B c0 f = I) (hx : x ∈ˢ B) :
    value (booleanQuotientFactor B I bj bm bn f) (booleanIdealClass B I bj bm bn x) = value f x := by
  change value (graph _ (booleanClassImage f)) _ = _
  rw [value_graph_on _ _ (booleanKernelClass_mem hx)]
  exact booleanClassImage_class hI hf hker hx

/-- **Source:** Jech, Chapter 7, the onto kernel quotient correspondence, p.80.
**Statement:** For an onto homomorphism, the actual quotient factor graph is a bijection to the target carrier.
**Proof:** Equal values mean equal classes; an original preimage supplies the class preimage of any target point.
**Formalization:** Proves injectivity and surjectivity of the actual graph, without Choice. -/
theorem booleanQuotientFactor_bijective {f : V}
    (hI : IsBooleanIdeal hB I) (hf : IsBooleanHomomorphism hB hC f)
    (hker : booleanKernel B c0 f = I) (honto : ran f = C) :
    IsBijectionFrom (booleanQuotientFactor B I bj bm bn f) (booleanIdealQuotient B I bj bm bn) C := by
  apply graph_isBijectionFrom
  · intro U hU
    obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hU
    change booleanClassImage f (booleanIdealClass B I bj bm bn x) ∈ˢ C
    rw [booleanClassImage_class hI hf hker hx]
    exact function_value_mem hf.function hx
  · intro U W hU hW he
    obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hU
    obtain ⟨y, hy, rfl⟩ := mem_quotient.mp hW
    change booleanClassImage f (booleanIdealClass B I bj bm bn x) =
      booleanClassImage f (booleanIdealClass B I bj bm bn y) at he
    rw [booleanClassImage_class hI hf hker hx, booleanClassImage_class hI hf hker hy] at he
    exact (hI.class_eq_iff_value hf hker hx hy).mpr he
  · intro y hy
    have hyr : y ∈ˢ ran f := honto.symm ▸ hy
    obtain ⟨x, hxy⟩ := mem_ran.mp hyr
    have hx : x ∈ˢ B := hf.function.2.1 ▸ mem_dom.mpr ⟨y, hxy⟩
    refine ⟨booleanIdealClass B I bj bm bn x, booleanKernelClass_mem hx, ?_⟩
    rw [booleanClassImage_class hI hf hker hx]
    exact value_eq_of_pair hf.function.1 hxy

/-- **Source:** Jech, Chapter 7, quotient by a homomorphism kernel, p.80; Exercise 7.23, p.87.
**Statement:** The kernel quotient of an onto Boolean homomorphism is isomorphic to its target by the actual factor graph.
**Proof:** The factor is bijective and its class comparison is exactly target comparison, so the order criterion supplies all Boolean laws.
**Formalization:** A fully constructed internal isomorphism with no chosen class representatives.
**Axiom note:** No additional Axiom of Choice is required. -/
theorem boolean_first_isomorphism {f : V}
    (hI : IsBooleanIdeal hB I) (hf : IsBooleanHomomorphism hB hC f)
    (hker : booleanKernel B c0 f = I) (honto : ran f = C) :
    IsBooleanIsomorphism hI.quotientAlgebra hC (booleanQuotientFactor B I bj bm bn f) := by
  apply boolean_order_bijection_isomorphism (booleanQuotientFactor_bijective hI hf hker honto)
  intro U hU W hW
  obtain ⟨x, hx, rfl⟩ := mem_quotient.mp hU
  obtain ⟨y, hy, rfl⟩ := mem_quotient.mp hW
  change BooleanLE (booleanIdealClass B I bj bm bn b0)
    (booleanIdealMeet B I bj bm bn) (booleanIdealNeg B I bj bm bn)
    (booleanIdealClass B I bj bm bn x) (booleanIdealClass B I bj bm bn y) ↔
    BooleanLE c0 cm cn
      (value (booleanQuotientFactor B I bj bm bn f) (booleanIdealClass B I bj bm bn x))
      (value (booleanQuotientFactor B I bj bm bn f) (booleanIdealClass B I bj bm bn y))
  rw [booleanQuotientFactor_value hI hf hker hx, booleanQuotientFactor_value hI hf hker hy]
  exact hI.quotient_order_value_iff hf hker hx hy

/-- **Source:** Jech, Chapter 7, the proper principal ideal in Exercise 7.23, p.87.
**Statement:** The complement of a positive element generates a proper principal ideal.
**Proof:** If the complement were one, complementing again would make the original element zero.
**Formalization:** Supplies the exact ideal used in the relative-algebra quotient. -/
theorem relativeBoolean_kernelIdeal {a : V} (ha : a ∈ˢ B) (hne : a ≠ b0) :
    IsBooleanIdeal hB (booleanPrincipalIdeal B b0 bm bn (bn a)) := by
  apply booleanPrincipalIdeal_isIdeal hB (hB.neg_closed ha)
  intro he
  have hh := congrArg bn he
  rw [hB.neg_neg ha, hB.neg_one] at hh
  exact hne hh

/-- **Source:** Jech, Chapter 7, Exercise 7.23, p.87.
**Statement:** The principal-ideal quotient maps isomorphically onto the relative algebra,
with class x sent to a meet x.
**Proof:** Apply the first-isomorphism construction to the already proved onto relative projection and its exact kernel.
**Formalization:** Gives the specified internal graph and all operation laws. -/
theorem relativeBoolean_quotient_isomorphism {a : V} (ha : a ∈ˢ B) (hne : a ≠ b0) :
    IsBooleanIsomorphism (relativeBoolean_kernelIdeal (hB := hB) ha hne).quotientAlgebra
      (relativeBooleanAlgebra_isBoolean (hB := hB) ha hne)
      (booleanQuotientFactor B (booleanPrincipalIdeal B b0 bm bn (bn a)) bj bm bn
        (relativeBooleanProjection hB a)) := by
  have hp := relativeBooleanProjection_homomorphism (hB := hB) ha hne
  exact boolean_first_isomorphism (relativeBoolean_kernelIdeal ha hne) hp.1
    (relativeBooleanProjection_kernel ha) hp.2.2

/-- **Source:** Jech, Chapter 7, Exercise 7.23, p.87.
**Statement:** The relative algebra is isomorphic to the quotient by the principal ideal below the complement of its unit.
**Proof:** Invert the actual quotient-to-relative isomorphism just constructed.
**Formalization:** States the source orientation with an actual internal inverse graph.
**Axiom note:** No representative selection or additional Choice premise is used. -/
theorem exercise_7_23 {a : V} (ha : a ∈ˢ B) (hne : a ≠ b0) :
    ∃ f, IsBooleanIsomorphism (relativeBooleanAlgebra_isBoolean (hB := hB) ha hne)
      (relativeBoolean_kernelIdeal (hB := hB) ha hne).quotientAlgebra f :=
  ⟨Jech.Chapter01.inverse
    (booleanQuotientFactor B (booleanPrincipalIdeal B b0 bm bn (bn a)) bj bm bn
      (relativeBooleanProjection hB a)), (relativeBoolean_quotient_isomorphism ha hne).inverse⟩

end Jech.Chapter07
