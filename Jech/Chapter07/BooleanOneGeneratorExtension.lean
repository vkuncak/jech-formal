import Jech.Chapter07.BooleanExtensionBounds

/-!
# Extending a homomorphism by one generator

## Exercise 7.29

**Statement.** Let $A$ be a subalgebra of a Boolean algebra
$B$, let $u\in B$, and let $A(u)$ be the subalgebra generated
by $A\cup\{u\}$. If $h:A\to C$ is a homomorphism and $C$
is complete, prove that $h$ extends to a homomorphism
$h^+:A(u)\to C$.

Choose the admissible value $v$ constructed in the preceding
section. The extension is determined by

$$h^+\bigl((a\cdot u)+(b\cdot(-u))\bigr)
  =(h(a)\cdot v)+(h(b)\cdot(-v)).$$

The preceding independence theorem says that the right side
depends only on the element on the left. We therefore construct
the value from **all** its coefficient pairs. Their target values
form a singleton, and the union of that singleton is its unique
member. This produces an actual internal function graph without
selecting a preferred presentation for every element.

<details class="proof" markdown="1">
<summary>Solution</summary>

Exercise 7.19 supplies at least one presentation for each element
of $A(u)$. Independence of presentation makes all target values
equal. Thus the graph has exactly the required source domain
and takes its values in $C$.

An old element $a$ has presentation $[a,a]_u$, so its new value
is $[h(a),h(a)]_v=h(a)$. The new generator has presentation
$[1,0]_u$, whose value is $[1,0]_v=v$. In particular zero and
one retain their required values.

Joining, meeting, or complementing source presentations performs
the corresponding operation on the old coefficients. Apply the
original homomorphism to those coefficients, then use the same
two-piece identities in $C$. These equations prove preservation
of all three operations. Equality on the old domain gives actual
inclusion of the old graph in the extension graph.

Completeness was used to find $v$; the construction with a supplied
admissible $v$ needs no further completeness or internal Choice.
The next extension theorem will use Choice explicitly to pass
from one new generator to the entire ambient algebra.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {A B b0 b1 C c0 c1 : V}
variable {bj bm cj cm : V → V → V} {bn cn : V → V}
variable {hB : IsBooleanAlgebraOn B b0 b1 bj bm bn}
variable {hC : IsBooleanAlgebraOn C c0 c1 cj cm cn}

/-- **Source:** Jech, Chapter 7, representative-independent construction in Exercise 7.29, p.88.
**Definition:** Union the set of target expressions from all old-coefficient pairs presenting x.
**Rationale:** Independence makes that set a singleton when x is in the extension carrier.
**Formalization:** Uses bounded Separation, image, and union instead of a representative-selection function. -/
noncomputable def booleanAdjoinValue (A : V)
    (bj bm : V → V → V) (bn : V → V)
    (cj cm : V → V → V) (cn : V → V) (f u v x : V) : V :=
  sUnion (image (fun p => booleanBlend cj cm cn v (value f (pairFirst p)) (value f (pairSecond p)))
    (sep (prod A A) (fun p => x = booleanBlend bj bm bn u (pairFirst p) (pairSecond p))))

/-- **Source:** Jech, Chapter 7, the value formula in Exercise 7.29, p.88.
**Statement:** The presentation-independent assignment has exactly the prescribed value on every normal form.
**Proof:** Every presenting pair yields the same target value; the supplied pair proves that value occurs.
**Formalization:** A direct extensional calculation of the actual set assignment. -/
theorem booleanAdjoinValue_blend
    (hA : IsBooleanSubalgebra A B b0 b1 bj bm bn) {f u v a b : V}
    (hf : IsBooleanHomomorphism (hA.booleanAlgebra hB) hC f)
    (hu : u ∈ˢ B) (hv : IsAdmissibleBooleanImage hB hC A f u v)
    (ha : a ∈ˢ A) (hb : b ∈ˢ A) :
    booleanAdjoinValue A bj bm bn cj cm cn f u v (booleanBlend bj bm bn u a b) =
      booleanBlend cj cm cn v (value f a) (value f b) := by
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨y, hy, hzy⟩ := mem_sUnion.mp hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    have hh := mem_sep.mp hp
    obtain ⟨c, hc, d, hd, he⟩ := mem_prod.mp hh.1
    subst p
    simp only [pairFirst_kpair, pairSecond_kpair] at hh hzy
    have he := hv.blend_wellDefined hA hf hu ha hb hc hd hh.2
    exact he.symm ▸ hzy
  · intro hz
    refine mem_sUnion.mpr ⟨booleanBlend cj cm cn v (value f a) (value f b), ?_, hz⟩
    refine mem_image.mpr ⟨kpair a b, ?_, ?_⟩
    · exact mem_sep.mpr ⟨kpair_mem_prod.mpr ⟨ha, hb⟩, by rw [pairFirst_kpair, pairSecond_kpair]⟩
    · rw [pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 7, the actual extension map in Exercise 7.29, p.88.
**Definition:** The graph of the unique presentation-independent target assignment on the adjoined carrier.
**Rationale:** Realizes the extension as an internal function, not a map on syntactic coefficient pairs.
**Formalization:** Its domain is the actual two-piece image proved equal to A(u). -/
noncomputable def booleanOneGeneratorExtension (A : V)
    (bj bm : V → V → V) (bn : V → V)
    (cj cm : V → V → V) (cn : V → V) (f u v : V) : V :=
  graph (booleanAdjoin A bj bm bn u) (booleanAdjoinValue A bj bm bn cj cm cn f u v)

/-- **Source:** Jech, Chapter 7, graph evaluation in Exercise 7.29, p.88.
**Statement:** The extension graph evaluates a normal form by applying h to its coefficients and replacing u by v.
**Proof:** Evaluate its graph and use presentation independence.
**Formalization:** This is an actual internal value equation. -/
theorem booleanOneGeneratorExtension_value
    (hA : IsBooleanSubalgebra A B b0 b1 bj bm bn) {f u v a b : V}
    (hf : IsBooleanHomomorphism (hA.booleanAlgebra hB) hC f)
    (hu : u ∈ˢ B) (hv : IsAdmissibleBooleanImage hB hC A f u v)
    (ha : a ∈ˢ A) (hb : b ∈ˢ A) :
    value (booleanOneGeneratorExtension A bj bm bn cj cm cn f u v) (booleanBlend bj bm bn u a b) =
      booleanBlend cj cm cn v (value f a) (value f b) := by
  change value (Jech.Chapter01.graph _ _) _ = _
  rw [value_graph_on _ _ (mem_booleanAdjoin.mpr ⟨a, ha, b, hb, rfl⟩)]
  exact booleanAdjoinValue_blend hA hf hu hv ha hb

/-- **Source:** Jech, Chapter 7, function typing of the extension in Exercise 7.29, p.88.
**Statement:** The constructed graph is a function from the entire adjoined algebra to C.
**Proof:** Every source element has a presentation, whose target expression belongs to C.
**Formalization:** Proves the exact internal domain and target range bound. -/
theorem booleanOneGeneratorExtension_function
    (hA : IsBooleanSubalgebra A B b0 b1 bj bm bn) {f u v : V}
    (hf : IsBooleanHomomorphism (hA.booleanAlgebra hB) hC f)
    (hu : u ∈ˢ B) (hv : IsAdmissibleBooleanImage hB hC A f u v) :
    IsFunctionFrom (booleanOneGeneratorExtension A bj bm bn cj cm cn f u v)
      (booleanAdjoin A bj bm bn u) C := by
  apply graph_isFunctionFrom
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_booleanAdjoin.mp hx
  rw [booleanAdjoinValue_blend hA hf hu hv ha hb]
  exact hC.blend_closed hv.1 (function_value_mem hf.function ha) (function_value_mem hf.function hb)

/-- **Source:** Jech, Chapter 7, agreement with the old homomorphism in Exercise 7.29, p.88.
**Statement:** The extension retains the old value at every old-algebra element.
**Proof:** Present the element using itself in both coordinates.
**Formalization:** Equality is of actual graph evaluations on the original domain. -/
theorem booleanOneGeneratorExtension_old
    (hA : IsBooleanSubalgebra A B b0 b1 bj bm bn) {f u v a : V}
    (hf : IsBooleanHomomorphism (hA.booleanAlgebra hB) hC f)
    (hu : u ∈ˢ B) (hv : IsAdmissibleBooleanImage hB hC A f u v) (ha : a ∈ˢ A) :
    value (booleanOneGeneratorExtension A bj bm bn cj cm cn f u v) a = value f a := by
  have h := booleanOneGeneratorExtension_value hA hf hu hv ha ha
  simpa only [hB.blend_self hu (hA.subset a ha), hC.blend_self hv.1 (function_value_mem hf.function ha)] using h

/-- **Source:** Jech, Chapter 7, value of the adjoined generator in Exercise 7.29, p.88.
**Statement:** The extension sends the new generator to the supplied admissible value.
**Proof:** Use coefficients one and zero and the original constant equations.
**Formalization:** Includes the cases where the generator already belongs to the old algebra. -/
theorem booleanOneGeneratorExtension_new
    (hA : IsBooleanSubalgebra A B b0 b1 bj bm bn) {f u v : V}
    (hf : IsBooleanHomomorphism (hA.booleanAlgebra hB) hC f)
    (hu : u ∈ˢ B) (hv : IsAdmissibleBooleanImage hB hC A f u v) :
    value (booleanOneGeneratorExtension A bj bm bn cj cm cn f u v) u = v := by
  have h := booleanOneGeneratorExtension_value hA hf hu hv hA.one_mem hA.zero_mem
  simpa only [booleanBlend, hB.meet_one hu, hB.meet_zero (hB.neg_closed hu), hB.join_zero hu,
    hf.map_one, hf.map_zero, hC.meet_one hv.1, hC.meet_zero (hC.neg_closed hv.1), hC.join_zero hv.1] using h

/-- **Source:** Jech, Chapter 7, preservation of Boolean structure in Exercise 7.29, p.88.
**Statement:** Every admissible new image gives a Boolean homomorphism on the adjoined carrier.
**Proof:** The two-piece operation formulas reduce each equation to the corresponding equation of the original homomorphism.
**Formalization:** Verifies the exact domain, both constants, join, meet, and complement on the constructed graph. -/
theorem booleanOneGeneratorExtension_homomorphism
    (hA : IsBooleanSubalgebra A B b0 b1 bj bm bn) {f u v : V}
    (hf : IsBooleanHomomorphism (hA.booleanAlgebra hB) hC f)
    (hu : u ∈ˢ B) (hv : IsAdmissibleBooleanImage hB hC A f u v) :
    IsBooleanHomomorphism ((booleanAdjoin_isSubalgebra (hB := hB) hA hu).booleanAlgebra hB) hC
      (booleanOneGeneratorExtension A bj bm bn cj cm cn f u v) := by
  refine ⟨booleanOneGeneratorExtension_function hA hf hu hv, ?_, ?_, ?_, ?_, ?_⟩
  · rw [booleanOneGeneratorExtension_old hA hf hu hv hA.zero_mem, hf.map_zero]
  · rw [booleanOneGeneratorExtension_old hA hf hu hv hA.one_mem, hf.map_one]
  · intro x y hx hy
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_booleanAdjoin.mp hx
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_booleanAdjoin.mp hy
    rw [hB.blend_join hu (hA.subset a ha) (hA.subset b hb) (hA.subset c hc) (hA.subset d hd),
      booleanOneGeneratorExtension_value hA hf hu hv (hA.join_closed ha hc) (hA.join_closed hb hd),
      hf.map_join ha hc, hf.map_join hb hd,
      booleanOneGeneratorExtension_value hA hf hu hv ha hb,
      booleanOneGeneratorExtension_value hA hf hu hv hc hd]
    exact (hC.blend_join hv.1 (function_value_mem hf.function ha) (function_value_mem hf.function hb)
      (function_value_mem hf.function hc) (function_value_mem hf.function hd)).symm
  · intro x y hx hy
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_booleanAdjoin.mp hx
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_booleanAdjoin.mp hy
    rw [hB.blend_meet hu (hA.subset a ha) (hA.subset b hb) (hA.subset c hc) (hA.subset d hd),
      booleanOneGeneratorExtension_value hA hf hu hv (hA.meet_closed ha hc) (hA.meet_closed hb hd),
      hf.map_meet ha hc, hf.map_meet hb hd,
      booleanOneGeneratorExtension_value hA hf hu hv ha hb,
      booleanOneGeneratorExtension_value hA hf hu hv hc hd]
    exact (hC.blend_meet hv.1 (function_value_mem hf.function ha) (function_value_mem hf.function hb)
      (function_value_mem hf.function hc) (function_value_mem hf.function hd)).symm
  · intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_booleanAdjoin.mp hx
    rw [hB.blend_neg hu (hA.subset a ha) (hA.subset b hb),
      booleanOneGeneratorExtension_value hA hf hu hv (hA.neg_closed ha) (hA.neg_closed hb),
      hf.map_neg ha, hf.map_neg hb, booleanOneGeneratorExtension_value hA hf hu hv ha hb]
    exact (hC.blend_neg hv.1 (function_value_mem hf.function ha) (function_value_mem hf.function hb)).symm

/-- **Source:** Jech, Chapter 7, graph-level extension in Exercise 7.29, p.88.
**Statement:** The old homomorphism graph is a subset of the constructed extension graph.
**Proof:** Its domain is included and every old value is retained.
**Formalization:** Uses actual function inclusion, suitable for later chains of extensions. -/
theorem booleanOneGeneratorExtension_extends
    (hA : IsBooleanSubalgebra A B b0 b1 bj bm bn) {f u v : V}
    (hf : IsBooleanHomomorphism (hA.booleanAlgebra hB) hC f)
    (hu : u ∈ˢ B) (hv : IsAdmissibleBooleanImage hB hC A f u v) :
    f ⊆ˢ booleanOneGeneratorExtension A bj bm bn cj cm cn f u v := by
  have hg := booleanOneGeneratorExtension_function hA hf hu hv
  apply (function_subset_iff hf.function.1 hg.1).mpr
  rw [hf.function.2.1, hg.2.1]
  exact ⟨subset_booleanAdjoin (hB := hB) hA hu,
    fun a ha => (booleanOneGeneratorExtension_old hA hf hu hv ha).symm⟩

/-- **Source:** Jech, Chapter 7, Exercise 7.29, p.88.
**Statement:** A homomorphism into a complete Boolean algebra extends to the algebra generated after adjoining one element.
**Proof:** Use the lower-image supremum as an admissible value and the proved representative-independent graph.
**Formalization:** The conclusion is an actual homomorphism graph on the source's generated carrier, extending the original graph.
**Axiom note:** No internal Axiom of Choice is needed for this one-generator construction. -/
theorem exercise_7_29
    (hA : IsBooleanSubalgebra A B b0 b1 bj bm bn) {f u : V}
    (hf : IsBooleanHomomorphism (hA.booleanAlgebra hB) hC f)
    (hu : u ∈ˢ B) (hc : IsCompleteBooleanAlgebra hC) :
    ∃ g, IsBooleanHomomorphism
      ((generatedBooleanSubalgebra_isSubalgebra hB (binUnion A (sing u))).booleanAlgebra hB) hC g ∧
      f ⊆ˢ g := by
  let v := booleanSum hC (booleanExtensionLower hB A f u)
  have hv : IsAdmissibleBooleanImage hB hC A f u v := (booleanExtensionBounds hA hf hu hc).1
  refine ⟨booleanOneGeneratorExtension A bj bm bn cj cm cn f u v, ?_,
    booleanOneGeneratorExtension_extends hA hf hu hv⟩
  have hh := booleanOneGeneratorExtension_homomorphism hA hf hu hv
  simpa only [generatedBooleanSubalgebra_adjoin (hB := hB) hA hu] using hh

end Jech.Chapter07
