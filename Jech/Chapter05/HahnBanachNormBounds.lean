import Jech.Chapter05.HahnBanach
import Jech.Chapter04.RealMetric

/-!
# Preserving a norm bound

## From a symmetric bound to an absolute-value estimate

A **seminorm** is a nonnegative real-valued function satisfying
the triangle inequality and absolute homogeneity:

$$N(x+y)\leq N(x)+N(y),\qquad N(a x)=|a|N(x).$$

A **norm** additionally satisfies $N(x)=0$ only at the zero
vector. The extension argument works for seminorms as well.
For a nonnegative real $C$, suppose

$$|f(x)|\leq C N(x)\qquad(x\in W).$$

The function $p(x)=C N(x)$ is sublinear. Apply the real
Hahn–Banach theorem with this bound. Its conclusion initially
gives $g(x)\leq C N(x)$. Applying the same inequality to $-x$,
and using $g(-x)=-g(x)$ and $N(-x)=N(x)$, gives the other sign.
Together these are exactly $|g(x)|\leq C N(x)$.

<details class="proof" markdown="1">
<summary>Proof of preservation of a given norm bound</summary>

For a nonnegative scalar, its absolute value is itself, so
seminorm homogeneity supplies sublinear homogeneity. The
triangle inequality supplies subadditivity. Multiplication
by the nonnegative constant $C$ preserves the order inequality
and commutes with scalar multiplication, giving sublinearity
of the actual graph $x\mapsto C N(x)$.

The old absolute-value bound implies the one-sided domination
required by Hahn–Banach. Its actual extension graph remains
linear and extends the old graph. The two sign inequalities
then imply the requested absolute-value estimate by the
proved characterization of real absolute value.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {E v0 : V} {addE smul : V → V → V} {negE : V → V}
variable {hE : IsRealVectorSpaceOn E v0 addE negE smul}

/-- **Source:** Jech, Chapter 5, seminorm formulation of the named Hahn–Banach theorem, p.50.
**Definition:** A real seminorm is an internal nonnegative function satisfying the triangle inequality and absolute homogeneity.
**Rationale:** Includes norms while making the weaker sufficient hypotheses visible.
**Formalization:** The norm values and all operations use the constructed real cut carrier. -/
structure IsRealSeminormOn
    (hE : IsRealVectorSpaceOn E v0 addE negE smul) (N : V) : Prop where
  function : IsFunctionFrom N E realSet
  nonnegative : ∀ {x}, x ∈ˢ E → realZero ⊆ˢ value N x
  triangle : ∀ {x y}, x ∈ˢ E → y ∈ˢ E →
    value N (addE x y) ⊆ˢ realAdd (value N x) (value N y)
  homogeneous : ∀ {a x}, a ∈ˢ realSet → x ∈ˢ E →
    value N (smul a x) = realMul (realAbs a) (value N x)

/-- **Source:** Jech, Chapter 5, normed-space form of Hahn–Banach, p.50.
**Definition:** A norm is a seminorm whose zero values occur exactly at the zero vector.
**Rationale:** States the standard normed-vector-space boundary of the stronger seminorm theorem.
**Formalization:** Definiteness is an explicit predicate on the same internal function graph. -/
structure IsRealNormOn
    (hE : IsRealVectorSpaceOn E v0 addE negE smul) (N : V) : Prop
    extends IsRealSeminormOn hE N where
  zero_iff : ∀ {x}, x ∈ˢ E → (value N x = realZero ↔ x = v0)

/-- **Source:** Jech, Chapter 5, sublinear function supplied by a seminorm, p.50.
**Statement:** Every seminorm is sublinear.
**Proof:** Use its triangle inequality and simplify absolute value for nonnegative scalars.
**Formalization:** Both predicates concern the identical internal function graph. -/
theorem IsRealSeminormOn.sublinear {N : V} (hN : IsRealSeminormOn hE N) :
    IsSublinearOn hE N := by
  refine ⟨hN.function, hN.triangle, ?_⟩
  intro a x ha ha0 hx
  rw [hN.homogeneous ha hx, realAbs_of_nonneg ha0]

/-- **Source:** Jech, Chapter 5, sign symmetry of a seminorm, p.50.
**Statement:** Opposite vectors have equal seminorm values.
**Proof:** Apply absolute homogeneity with scalar negative one.
**Formalization:** Derives symmetry rather than adding it as an extra axiom. -/
theorem IsRealSeminormOn.value_neg {N x : V} (hN : IsRealSeminormOn hE N) (hx : x ∈ˢ E) :
    value N (negE x) = value N x := by
  have hh := hN.homogeneous (realNeg_mem_realSet real_zero_one_mem.2) hx
  rw [hE.neg_smul real_zero_one_mem.2 hx, hE.one_smul hx,
    realAbs_neg real_zero_one_mem.2, realAbs_of_nonneg realZero_lt_one.1,
    real_isField.one_mul (function_value_mem hN.function hx)] at hh
  exact hh

/-- **Source:** Jech, Chapter 5, scalar multiple of the Hahn–Banach bound, p.50.
**Definition:** The actual graph whose value at x is C times the old bound at x.
**Rationale:** Represents the analytic bound used for norm preservation.
**Formalization:** Replacement forms this graph on exactly the original vector carrier. -/
noncomputable def scalarBoundGraph (E C p : V) : V :=
  graph E (fun x => realMul C (value p x))

/-- **Source:** Jech, Chapter 5, evaluation of the scaled bound, p.50.
**Statement:** The scaled graph evaluates to the specified product at every vector.
**Proof:** Evaluate the Replacement graph on its domain.
**Formalization:** This is an exact graph-value identity. -/
theorem scalarBoundGraph_value {C p x : V} (hx : x ∈ˢ E) :
    value (scalarBoundGraph E C p) x = realMul C (value p x) :=
  value_graph_on E _ hx

/-- **Source:** Jech, Chapter 5, sublinearity of a nonnegative multiple, p.50.
**Statement:** A nonnegative real multiple of a sublinear bound is sublinear.
**Proof:** Multiply subadditivity by the nonnegative constant and commute the two scalar factors in homogeneity.
**Formalization:** All laws are proved for the actual scaled graph. -/
theorem scalarBoundGraph_sublinear {C p : V} (hp : IsSublinearOn hE p)
    (hC : C ∈ˢ realSet) (hC0 : realZero ⊆ˢ C) :
    IsSublinearOn hE (scalarBoundGraph E C p) := by
  refine ⟨graph_isFunctionFrom (fun x hx => realMul_mem_realSet hC
    (function_value_mem hp.function hx)), ?_, ?_⟩
  · intro x y hx hy
    rw [scalarBoundGraph_value (hE.add_closed hx hy),
      scalarBoundGraph_value hx, scalarBoundGraph_value hy]
    let c' : RealFieldPoint V := ⟨C, hC⟩
    let px : RealFieldPoint V := ⟨value p x, function_value_mem hp.function hx⟩
    let py : RealFieldPoint V := ⟨value p y, function_value_mem hp.function hy⟩
    let pxy : RealFieldPoint V := ⟨value p (addE x y),
      function_value_mem hp.function (hE.add_closed hx hy)⟩
    have hh : pxy ≤ px + py := (realFieldPoint_le_iff _ _).mpr (hp.subadd hx hy)
    have hc0 : 0 ≤ c' := (realFieldPoint_le_iff _ _).mpr hC0
    have hm := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hh hc0
    have he : c' * pxy ≤ c' * px + c' * py := by grind
    exact (realFieldPoint_le_iff _ _).mp he
  · intro a x ha ha0 hx
    rw [scalarBoundGraph_value (hE.smul_closed ha hx), scalarBoundGraph_value hx,
      hp.homogeneous ha ha0 hx, ← realMul_assoc hC ha (function_value_mem hp.function hx),
      realMul_comm hC ha, realMul_assoc ha hC (function_value_mem hp.function hx)]

/-- **Source:** Jech, Chapter 5, bounded functional in the norm-preserving Hahn–Banach theorem, p.50.
**Definition:** C is a bound when the magnitude of each functional value is at most C times the seminorm of its input.
**Rationale:** Gives the usual uniform bound without assuming an operator-norm construction.
**Formalization:** Nonnegativity and real-carrier membership of C are supplied separately by the theorems. -/
def FunctionalNormBound (f N W C : V) : Prop :=
  ∀ x, x ∈ˢ W → realAbs (value f x) ⊆ˢ realMul C (value N x)

/-- **Source:** Jech, Chapter 5, norm-bound form of the Hahn–Banach Extension Theorem, p.50.
**Statement:** Under AC, every real linear functional bounded by C times a seminorm extends to the whole space with that same bound.
**Proof:** Apply the proved dominated-extension theorem to the nonnegative multiple of the seminorm and use the resulting inequality at both x and negative x.
**Formalization:** The output is an actual extending linear graph and the absolute-value estimate is verified on every vector.
**Axiom note:** AC is explicit through the previously proved real Hahn–Banach theorem. -/
theorem hahnBanach_seminorm_bound {W f N C : V} (hAC : AxiomOfChoice V)
    (hf : IsRealLinearFunctional hE W f) (hN : IsRealSeminormOn hE N)
    (hC : C ∈ˢ realSet) (hC0 : realZero ⊆ˢ C)
    (hbound : FunctionalNormBound f N W C) :
    ∃ g, IsRealLinearFunctional hE E g ∧ f ⊆ˢ g ∧ FunctionalNormBound g N E C := by
  have hp := scalarBoundGraph_sublinear hN.sublinear hC hC0
  have hd : FunctionalDominatedOn f (scalarBoundGraph E C N) W := by
    intro x hx
    rw [scalarBoundGraph_value (hf.subspace.subset x hx)]
    exact Subset.trans (real_le_abs (function_value_mem hf.function hx)) (hbound x hx)
  obtain ⟨g, hg, hfg, hgd⟩ := hahnBanach_real hAC hf hp hd
  refine ⟨g, hg, hfg, ?_⟩
  intro x hx
  apply (realAbs_le_iff (function_value_mem hg.function hx)).mpr
  have hpos := hgd x hx
  rw [scalarBoundGraph_value hx] at hpos
  have hneg := hgd (negE x) (hE.neg_closed hx)
  rw [scalarBoundGraph_value (hE.neg_closed hx), hN.value_neg hx] at hneg
  have hval := congrArg OrderedFieldPoint.val
    (hg.point_neg (⟨x, hx⟩ : RealVectorPoint hE) hx)
  change value g (negE x) = realNeg (value g x) at hval
  rw [hval] at hneg
  exact ⟨hpos, hneg⟩

/-- **Source:** Jech, Chapter 5, the usual normed-space specialization of Hahn–Banach, p.50.
**Statement:** A real linear functional on a normed subspace extends with any given nonnegative norm bound unchanged.
**Proof:** Apply the stronger seminorm version to the norm's underlying seminorm.
**Formalization:** The norm's definiteness and the original domain remain explicit in the hypotheses. -/
theorem hahnBanach_norm_bound {W f N C : V} (hAC : AxiomOfChoice V)
    (hf : IsRealLinearFunctional hE W f) (hN : IsRealNormOn hE N)
    (hC : C ∈ˢ realSet) (hC0 : realZero ⊆ˢ C)
    (hbound : FunctionalNormBound f N W C) :
    ∃ g, IsRealLinearFunctional hE E g ∧ f ⊆ˢ g ∧ FunctionalNormBound g N E C :=
  hahnBanach_seminorm_bound hAC hf hN.toIsRealSeminormOn hC hC0 hbound

end Jech.Chapter05
