import Jech.Chapter05.LinearFunctionals

/-!
# Extending a functional by one vector

## A prescribed new value determines the extension

Let $W$ be a subspace and let $v\notin W$. Every vector of
$W+\mathbb Rv$ has a unique representation $w+a v$ with
$w\in W$. Consequently, prescribing any real value $c$ at
$v$ determines exactly one linear extension:

$$g(w+a v)=f(w)+a c.$$

This formula is implemented as a Replacement image of
$W\times\mathbb R$. Each pair produces a vector together with
its proposed value. Uniqueness of the representation makes
this set single-valued, and every vector of the extended
subspace occurs as an input. Thus the result is an actual
function graph before any domination requirement is considered.

The remaining analytic part of Hahn–Banach will choose a
suitable value $c$. The algebraic construction here works for
every real $c$ and uses no Choice principle.

<details class="proof" markdown="1">
<summary>Proof of representation uniqueness and linear extension</summary>

If $w+a v=u+b v$, then $(a-b)v=u-w$ belongs to $W$.
If $a-b\ne0$, multiplying by its inverse would put $v$ in
$W$, a contradiction. Hence $a=b$ and cancellation gives
$w=u$. Proposed graph values at the same input are therefore
equal.

Adding two represented vectors adds their old parts and their
coefficients. The displayed value formula, linearity of $f$,
and real distributivity show that the new graph preserves
addition. Multiplying a represented vector by a scalar
multiplies both parts and gives scalar preservation. Coefficient
zero recovers every old graph pair, so the new functional
extends the old one.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {E v0 : V} {addE smul : V → V → V} {negE : V → V}
variable {hE : IsRealVectorSpaceOn E v0 addE negE smul}

/-- **Source:** Jech, Chapter 5, uniqueness in the one-vector Hahn–Banach step, p.50.
**Statement:** If the new vector is outside a subspace, its coefficient and the old-vector part in a one-vector representation are unique.
**Proof:** A nonzero coefficient difference would recover the new vector inside the subspace.
**Formalization:** The typed calculation projects back to equality of actual internal vectors and scalars.
**Axiom note:** No Choice principle is used. -/
theorem real_onePoint_coordinates_unique {W v w z a b : V}
    (hW : IsVectorSubspace hE W) (hv : v ∈ˢ E) (hn : ¬ v ∈ˢ W)
    (hw : w ∈ˢ W) (hz : z ∈ˢ W) (ha : a ∈ˢ realSet) (hb : b ∈ˢ realSet)
    (he : addE w (smul a v) = addE z (smul b v)) : w = z ∧ a = b := by
  classical
  let v' : RealVectorPoint hE := ⟨v, hv⟩
  let w' : RealVectorPoint hE := ⟨w, hW.subset w hw⟩
  let z' : RealVectorPoint hE := ⟨z, hW.subset z hz⟩
  let a' : RealFieldPoint V := ⟨a, ha⟩
  let b' : RealFieldPoint V := ⟨b, hb⟩
  have he' : w' + RealVectorPoint.scale hE a' v' =
      z' + RealVectorPoint.scale hE b' v' := RealVectorPoint.ext hE he
  have hd : RealVectorPoint.scale hE (a' - b') v' = z' - w' := by
    rw [RealVectorPoint.sub_scale]
    grind
  have hab : a' = b' := by
    by_cases hne : a' = b'
    · exact hne
    exfalso
    have hdne : a' - b' ≠ 0 := by grind
    have hmem : (RealVectorPoint.scale hE (a' - b')⁻¹ (z' - w')).val ∈ˢ W :=
      hW.smul_mem ((a' - b')⁻¹).mem (hW.add_mem hz (hW.neg_mem hw))
    have hid : RealVectorPoint.scale hE (a' - b')⁻¹ (z' - w') = v' := by
      rw [← hd, RealVectorPoint.inv_scale_scale hE hdne]
    rw [hid] at hmem
    exact hn hmem
  have hwz : w' = z' := by
    rw [hab] at he'
    exact (Lean.Grind.AddCommGroup.add_left_inj _).mp he'
  exact ⟨congrArg RealVectorPoint.val hwz, congrArg OrderedFieldPoint.val hab⟩

/-- **Source:** Jech, Chapter 5, actual one-vector extension graph for Hahn–Banach, p.50.
**Definition:** Each old vector and real coefficient contributes its represented vector paired with the proposed extended value.
**Rationale:** Produces the graph by Replacement before proving it is a function.
**Formalization:** The source is the actual product of the old subspace and the constructed real carrier. -/
noncomputable def linearOnePointGraph
    (_hE : IsRealVectorSpaceOn E v0 addE negE smul) (W v f c : V) : V :=
  image (fun q => kpair (addE (pairFirst q) (smul (pairSecond q) v))
    (realAdd (value f (pairFirst q)) (realMul (pairSecond q) c))) (prod W realSet)

/-- **Source:** Jech, Chapter 5, membership in the constructed one-vector graph, p.50.
**Statement:** A pair is in the graph exactly when it has the displayed old-vector and coefficient representation.
**Proof:** Decode the product and image definitions, using injectivity of ordered pairs.
**Formalization:** Both input and output equalities are explicit. -/
theorem mem_linearOnePointGraph {W v f c x y : V} :
    kpair x y ∈ˢ linearOnePointGraph hE W v f c ↔
      ∃ w, w ∈ˢ W ∧ ∃ a, a ∈ˢ realSet ∧
        x = addE w (smul a v) ∧ y = realAdd (value f w) (realMul a c) := by
  constructor
  · intro hh
    obtain ⟨q, hq, he⟩ := mem_image.mp hh
    obtain ⟨w, hw, a, ha, rfl⟩ := mem_prod.mp hq
    rw [pairFirst_kpair, pairSecond_kpair] at he
    exact ⟨w, hw, a, ha, kpair_inj he⟩
  · rintro ⟨w, hw, a, ha, rfl, rfl⟩
    exact mem_image.mpr ⟨kpair w a, mem_prod.mpr ⟨w, hw, a, ha, rfl⟩,
      by rw [pairFirst_kpair, pairSecond_kpair]⟩

/-- **Source:** Jech, Chapter 5, single-valuedness of the one-vector extension, p.50.
**Statement:** The constructed graph is a real-valued function on the exact one-vector span.
**Proof:** Coordinate uniqueness proves single-valuedness; representation existence fixes the domain, and real arithmetic bounds the range.
**Formalization:** All three parts of the internal function predicate are checked.
**Axiom note:** No selection of representations is needed. -/
theorem linearOnePointGraph_function {W v f c : V}
    (hW : IsVectorSubspace hE W) (hv : v ∈ˢ E) (hn : ¬ v ∈ˢ W)
    (hf : IsFunctionFrom f W realSet) (hc : c ∈ˢ realSet) :
    IsFunctionFrom (linearOnePointGraph hE W v f c) (onePointVectorSpan hE W v) realSet := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro q hq
    obtain ⟨t, _, rfl⟩ := mem_image.mp hq
    exact ⟨_, _, rfl⟩
  · intro x y z hxy hxz
    obtain ⟨w, hw, a, ha, hew, hey⟩ := mem_linearOnePointGraph.mp hxy
    obtain ⟨u, hu, b, hb, heu, hez⟩ := mem_linearOnePointGraph.mp hxz
    obtain ⟨hwu, hab⟩ := real_onePoint_coordinates_unique hW hv hn hw hu ha hb
      (hew.symm.trans heu)
    rw [hey, hez, hwu, hab]
  · apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := mem_dom.mp hx
      obtain ⟨w, hw, a, ha, he, _⟩ := mem_linearOnePointGraph.mp hy
      exact mem_onePointVectorSpan.mpr ⟨w, hw, a, ha, he⟩
    · intro hx
      obtain ⟨w, hw, a, ha, rfl⟩ := mem_onePointVectorSpan.mp hx
      exact mem_dom.mpr ⟨_, mem_linearOnePointGraph.mpr ⟨w, hw, a, ha, rfl, rfl⟩⟩
  · intro y hy
    obtain ⟨x, hxy⟩ := mem_ran.mp hy
    obtain ⟨w, hw, a, ha, _, rfl⟩ := mem_linearOnePointGraph.mp hxy
    exact realAdd_mem_realSet (function_value_mem hf hw) (realMul_mem_realSet ha hc)

/-- **Source:** Jech, Chapter 5, evaluation of the one-vector extension, p.50.
**Statement:** At a represented vector, the new function has the prescribed linear value.
**Proof:** Exhibit its graph pair and apply single-valued graph evaluation.
**Formalization:** The equation is about the actual graph's value operation. -/
theorem linearOnePointGraph_value {W v f c w a : V}
    (hW : IsVectorSubspace hE W) (hv : v ∈ˢ E) (hn : ¬ v ∈ˢ W)
    (hf : IsFunctionFrom f W realSet) (hc : c ∈ˢ realSet)
    (hw : w ∈ˢ W) (ha : a ∈ˢ realSet) :
    value (linearOnePointGraph hE W v f c) (addE w (smul a v)) =
      realAdd (value f w) (realMul a c) :=
  value_eq_of_pair (linearOnePointGraph_function hW hv hn hf hc).1
    (mem_linearOnePointGraph.mpr ⟨w, hw, a, ha, rfl, rfl⟩)

/-- **Source:** Jech, Chapter 5, preservation of the old functional graph, p.50.
**Statement:** The one-vector graph extends the original functional.
**Proof:** Give each old vector coefficient zero in its new representation.
**Formalization:** Extension means literal inclusion of the two internal graphs. -/
theorem linearOnePointGraph_extends {W v f c : V}
    (hW : IsVectorSubspace hE W) (hv : v ∈ˢ E) (hn : ¬ v ∈ˢ W)
    (hf : IsFunctionFrom f W realSet) (hc : c ∈ˢ realSet) :
    f ⊆ˢ linearOnePointGraph hE W v f c := by
  apply (function_subset_iff hf.1 (linearOnePointGraph_function hW hv hn hf hc).1).mpr
  refine ⟨?_, ?_⟩
  · rw [hf.2.1, (linearOnePointGraph_function hW hv hn hf hc).2.1]
    exact subset_onePointVectorSpan hW hv
  · intro w hw
    have hwW := hf.2.1 ▸ hw
    have he := linearOnePointGraph_value hW hv hn hf hc hwW real_zero_one_mem.1
    rw [hE.zero_smul hv, hE.add_zero (hW.subset w hwW),
      realZero_mul hc, realAdd_zero (function_value_mem hf hwW)] at he
    exact he.symm

/-- **Source:** Jech, Chapter 5, algebraic one-vector Hahn–Banach extension, p.50.
**Statement:** Prescribing a real value on a new vector gives a linear functional on the whole one-vector span.
**Proof:** Use the explicit value formula; regroup represented sums and scalar multiples and apply real distributivity.
**Formalization:** Linearity is proved for the constructed graph, not assumed of an extension.
**Axiom note:** This algebraic step uses no internal Choice. -/
theorem linearOnePointGraph_linear {W v f c : V}
    (hf : IsRealLinearFunctional hE W f) (hv : v ∈ˢ E) (hn : ¬ v ∈ˢ W)
    (hc : c ∈ˢ realSet) :
    IsRealLinearFunctional hE (onePointVectorSpan hE W v) (linearOnePointGraph hE W v f c) := by
  refine ⟨onePointVectorSpan_isSubspace hf.subspace hv,
    linearOnePointGraph_function hf.subspace hv hn hf.function hc, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨w, hw, a, ha, rfl⟩ := mem_onePointVectorSpan.mp hx
    obtain ⟨z, hz, b, hb, rfl⟩ := mem_onePointVectorSpan.mp hy
    rw [hE.add_interchange (hf.subspace.subset w hw) (hE.smul_closed ha hv)
      (hf.subspace.subset z hz) (hE.smul_closed hb hv), ← hE.add_smul ha hb hv,
      linearOnePointGraph_value hf.subspace hv hn hf.function hc
        (hf.subspace.add_mem hw hz) (realAdd_mem_realSet ha hb),
      linearOnePointGraph_value hf.subspace hv hn hf.function hc hw ha,
      linearOnePointGraph_value hf.subspace hv hn hf.function hc hz hb, hf.map_add hw hz]
    let fw : RealFieldPoint V := ⟨value f w, function_value_mem hf.function hw⟩
    let fz : RealFieldPoint V := ⟨value f z, function_value_mem hf.function hz⟩
    let a' : RealFieldPoint V := ⟨a, ha⟩
    let b' : RealFieldPoint V := ⟨b, hb⟩
    let c' : RealFieldPoint V := ⟨c, hc⟩
    have he : (fw + fz) + (a' + b') * c' = (fw + a' * c') + (fz + b' * c') := by grind
    exact congrArg OrderedFieldPoint.val he
  · intro a x ha hx
    obtain ⟨w, hw, b, hb, rfl⟩ := mem_onePointVectorSpan.mp hx
    rw [hE.smul_add ha (hf.subspace.subset w hw) (hE.smul_closed hb hv),
      ← hE.mul_smul ha hb hv,
      linearOnePointGraph_value hf.subspace hv hn hf.function hc
        (hf.subspace.smul_mem ha hw) (realMul_mem_realSet ha hb),
      linearOnePointGraph_value hf.subspace hv hn hf.function hc hw hb,
      hf.map_smul ha hw,
      realMul_add ha (function_value_mem hf.function hw) (realMul_mem_realSet hb hc),
      realMul_assoc ha hb hc]

end Jech.Chapter05
