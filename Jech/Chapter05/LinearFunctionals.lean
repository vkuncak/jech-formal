import Jech.Chapter05.RealVectorSpaces

/-!
# Linear functionals and sublinear bounds

## What Hahn–Banach will extend

A **real linear functional on a subspace** is an actual function
graph from that subspace to the constructed real line. It
preserves addition and scalar multiplication. In particular
it takes zero to zero and negatives to negatives.

A **sublinear function** $p:E\to\mathbb R$ satisfies

$$p(x+y)\leq p(x)+p(y),\qquad p(a x)=a p(x)\quad(a\geq0).$$

Only nonnegative homogeneity is required. The function need not
be linear, symmetric, or nonnegative everywhere. A functional
$f$ is **dominated by** $p$ when $f(x)\leq p(x)$ throughout
its domain.

The real version of the Hahn–Banach theorem says that a
dominated linear functional on any subspace extends to a
dominated linear functional on the whole space. Both the
original and the resulting function are internal set-coded
graphs. The next sections prove the extension; the definitions
here do not include its existence.

<details class="proof" markdown="1">
<summary>Proof of the elementary value laws</summary>

Apply scalar preservation with scalar zero to obtain $f(0)=0$.
Apply additivity to $-x+x=0$ to obtain $f(-x)=-f(x)$.
For a sublinear function, nonnegative homogeneity with scalar
zero similarly gives $p(0)=0$. The point versions of the laws
are the same equalities and inequalities, transported through
the injective value projections. Non-strict comparison of real
points is exactly inclusion of their underlying cuts.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {E v0 : V} {addE smul : V → V → V} {negE : V → V}
variable {hE : IsRealVectorSpaceOn E v0 addE negE smul}

/-- **Source:** Jech, Chapter 5, real comparison in the Hahn–Banach application, p.50.
**Statement:** Comparison of typed reals is exactly inclusion of their underlying rational cuts.
**Proof:** Combine the typed order bridge with the cut inclusion characterization.
**Formalization:** This connects all auxiliary inequalities to the actual internal real order. -/
theorem realFieldPoint_le_iff (a b : RealFieldPoint V) :
    a ≤ b ↔ a.val ⊆ˢ b.val :=
  (OrderedFieldPoint.le_iff_val real_orderedField a b).trans cut_le_iff

/-- **Source:** Jech, Chapter 5, linear functionals in the named Hahn–Banach theorem, p.50.
**Definition:** An internal real linear functional is a real-valued function graph on a subspace preserving sums and all scalar multiples.
**Rationale:** These are the hypotheses that the extension must preserve.
**Formalization:** Domain and codomain are exact internal carriers, and the subspace closure is part of the predicate. -/
structure IsRealLinearFunctional
    (hE : IsRealVectorSpaceOn E v0 addE negE smul) (W f : V) : Prop where
  subspace : IsVectorSubspace hE W
  function : IsFunctionFrom f W realSet
  map_add : ∀ {x y}, x ∈ˢ W → y ∈ˢ W →
    value f (addE x y) = realAdd (value f x) (value f y)
  map_smul : ∀ {a x}, a ∈ˢ realSet → x ∈ˢ W →
    value f (smul a x) = realMul a (value f x)

/-- **Source:** Jech, Chapter 5, sublinear bound in the real Hahn–Banach theorem, p.50.
**Definition:** A sublinear function is an internal real-valued function graph that is subadditive and homogeneous for nonnegative real scalars.
**Rationale:** This is the standard dominated-extension formulation of the named theorem.
**Formalization:** No symmetry, positivity of every value, or extension principle is assumed. -/
structure IsSublinearOn
    (hE : IsRealVectorSpaceOn E v0 addE negE smul) (p : V) : Prop where
  function : IsFunctionFrom p E realSet
  subadd : ∀ {x y}, x ∈ˢ E → y ∈ˢ E →
    value p (addE x y) ⊆ˢ realAdd (value p x) (value p y)
  homogeneous : ∀ {a x}, a ∈ˢ realSet → realZero ⊆ˢ a → x ∈ˢ E →
    value p (smul a x) = realMul a (value p x)

/-- **Source:** Jech, Chapter 5, domination in the real Hahn–Banach theorem, p.50.
**Definition:** A graph is dominated on a carrier if each of its values is at most the corresponding bound.
**Rationale:** Separates the order requirement from linearity.
**Formalization:** Cut inclusion is the already proved non-strict real order. -/
def FunctionalDominatedOn (f p W : V) : Prop :=
  ∀ x, x ∈ˢ W → value f x ⊆ˢ value p x

namespace IsRealLinearFunctional

variable {W f : V} (hf : IsRealLinearFunctional hE W f)
include hf

/-- **Source:** Jech, Chapter 5, zero value of a linear functional, p.50.
**Statement:** A linear functional takes the zero vector to the zero real.
**Proof:** Apply scalar preservation with scalar zero.
**Formalization:** Zero belongs to the certified internal domain. -/
theorem value_zero : value f v0 = realZero := by
  have hh := hf.map_smul real_zero_one_mem.1 hf.subspace.zero_mem
  rw [hE.zero_smul hE.zero_mem,
    realZero_mul (function_value_mem hf.function hf.subspace.zero_mem)] at hh
  exact hh

/-- **Source:** Jech, Chapter 5, exact values of a linear functional, p.50.
**Definition:** A functional value at a typed domain vector is the corresponding typed real.
**Rationale:** Allows field algebra while retaining the actual graph evaluation.
**Formalization:** The membership certificate follows from the internal function predicate. -/
noncomputable def point (x : RealVectorPoint hE) (hx : x.val ∈ˢ W) : RealFieldPoint V :=
  ⟨value f x.val, function_value_mem hf.function hx⟩

/-- **Source:** Jech, Chapter 5, additive value identity for Hahn–Banach, p.50.
**Statement:** The typed functional value of a sum is the sum of the typed values.
**Proof:** Project and use internal additivity.
**Formalization:** The sum is in the domain by its subspace proof. -/
theorem point_add (x y : RealVectorPoint hE) (hx : x.val ∈ˢ W) (hy : y.val ∈ˢ W) :
    hf.point (x + y) (hf.subspace.add_mem hx hy) = hf.point x hx + hf.point y hy :=
  OrderedFieldPoint.ext real_orderedField (hf.map_add hx hy)

/-- **Source:** Jech, Chapter 5, scalar value identity for Hahn–Banach, p.50.
**Statement:** A scalar multiple is carried to the same scalar multiple of the functional value.
**Proof:** Project and use internal scalar preservation.
**Formalization:** The scalar is a point of the constructed real carrier. -/
theorem point_scale (a : RealFieldPoint V) (x : RealVectorPoint hE) (hx : x.val ∈ˢ W) :
    hf.point (RealVectorPoint.scale hE a x) (hf.subspace.smul_mem a.mem hx) =
      a * hf.point x hx :=
  OrderedFieldPoint.ext real_orderedField (hf.map_smul a.mem hx)

/-- **Source:** Jech, Chapter 5, typed zero value of a functional, p.50.
**Statement:** The value at the zero point is zero.
**Proof:** Project the internal zero-value identity.
**Formalization:** This is a consequence of linearity, not a new field of the predicate. -/
theorem point_zero : hf.point 0 hf.subspace.zero_mem = 0 :=
  OrderedFieldPoint.ext real_orderedField hf.value_zero

/-- **Source:** Jech, Chapter 5, negative values of a linear functional, p.50.
**Statement:** The functional takes a negative vector to the negative real value.
**Proof:** Add the values at the two opposite vectors and cancel.
**Formalization:** The calculation is transported back through exact typed views. -/
theorem point_neg (x : RealVectorPoint hE) (hx : x.val ∈ˢ W) :
    hf.point (-x) (hf.subspace.neg_mem hx) = -(hf.point x hx) := by
  have hh := hf.point_add (-x) x (hf.subspace.neg_mem hx) hx
  have hv : -x + x = 0 := Lean.Grind.AddCommGroup.neg_add_cancel x
  have hh0 : hf.point (-x + x) (hf.subspace.add_mem (hf.subspace.neg_mem hx) hx) = 0 := by
    apply OrderedFieldPoint.ext real_orderedField
    change value f (-x + x).val = realZero
    rw [hv]
    exact hf.value_zero
  rw [hh0] at hh
  grind

end IsRealLinearFunctional

namespace IsSublinearOn

variable {p : V} (hp : IsSublinearOn hE p)
include hp

/-- **Source:** Jech, Chapter 5, zero value of a sublinear bound, p.50.
**Statement:** The sublinear bound takes zero to zero.
**Proof:** Apply nonnegative homogeneity with scalar zero.
**Formalization:** Uses the stated homogeneity even in the zero-scalar case. -/
theorem value_zero : value p v0 = realZero := by
  have hh := hp.homogeneous real_zero_one_mem.1 (Subset.refl realZero) hE.zero_mem
  rw [hE.zero_smul hE.zero_mem,
    realZero_mul (function_value_mem hp.function hE.zero_mem)] at hh
  exact hh

/-- **Source:** Jech, Chapter 5, typed values of a sublinear bound, p.50.
**Definition:** Evaluate the actual bound graph and attach its real-carrier certificate.
**Rationale:** Makes the following inequalities faithful real-field calculations.
**Formalization:** The input is still a member of the original internal vector set. -/
noncomputable def point (x : RealVectorPoint hE) : RealFieldPoint V :=
  ⟨value p x.val, function_value_mem hp.function x.mem⟩

/-- **Source:** Jech, Chapter 5, typed subadditivity in Hahn–Banach, p.50.
**Statement:** The bound at a sum is at most the sum of its bounds.
**Proof:** Convert the internal cut inclusion to typed comparison.
**Formalization:** No stronger bound than the original subadditivity assumption is used. -/
theorem point_subadd (x y : RealVectorPoint hE) :
    hp.point (x + y) ≤ hp.point x + hp.point y :=
  (realFieldPoint_le_iff _ _).mpr (hp.subadd x.mem y.mem)

/-- **Source:** Jech, Chapter 5, typed nonnegative homogeneity, p.50.
**Statement:** Scaling by a nonnegative real scales the sublinear value by that real.
**Proof:** Translate nonnegative comparison to cut inclusion and apply homogeneity.
**Formalization:** The sign hypothesis remains explicit. -/
theorem point_scale (a : RealFieldPoint V) (ha : 0 ≤ a) (x : RealVectorPoint hE) :
    hp.point (RealVectorPoint.scale hE a x) = a * hp.point x :=
  OrderedFieldPoint.ext real_orderedField
    (hp.homogeneous a.mem ((realFieldPoint_le_iff _ _).mp ha) x.mem)

/-- **Source:** Jech, Chapter 5, typed zero of a sublinear bound, p.50.
**Statement:** The value of the bound at the zero point is zero.
**Proof:** Project the internal zero-value identity.
**Formalization:** The value is derived from homogeneity. -/
theorem point_zero : hp.point 0 = 0 :=
  OrderedFieldPoint.ext real_orderedField hp.value_zero

end IsSublinearOn

end Jech.Chapter05
