import Jech.Chapter05.AdjoinRingQuotient
import Jech.Chapter05.FieldPolynomials

/-!
# Adjoining a root

An irreducible polynomial $p$ over $K$ defines a field $K[X]/(p)$.
The constant classes embed the old field, and the class of $X$
is a root of $p$. Every element of the extension is represented by
a finite list of coefficients from $K$.

If another extension contains a root of the same polynomial, evaluation
at that root identifies representatives that differ by a multiple of $p$.
It therefore extends the coefficient map to a field embedding from the
quotient. The values on constants and the distinguished root determine the
embedding uniquely.
-/

namespace Jech.Chapter05.FieldPolynomial

open Lean.Grind

universe u v

variable {K : Type u} [Field K] {p : FieldPolynomial K}

/-- **Source:** Jech, Chapter 5, single-root extension for the algebraic-closure application, p. 50.
**Definition:** The field to be obtained from an irreducible polynomial by quotienting by its multiples.
**Rationale:** The defining congruence identifies precisely differences divisible by the modulus.
**Formalization:** This represents the operations and roots before transport to the internal set carrier. -/
def AdjoinRoot (_hp : Irreducible p) : Type u := PrincipalQuotient p

namespace AdjoinRoot

variable (hp : Irreducible p)

private noncomputable def laws : FieldLaws (AdjoinRoot hp) :=
  PrincipalQuotient.fieldLaws p (irreducible_not_dvd_one hp) fun _ h =>
    bezout_of_irreducible hp h

/-- **Source:** Jech, Chapter 5, single-root extension, p. 50.
**Definition:** The quotient field operations.
**Proof idea:** An irreducible modulus leaves one nonzero. Bézout gives a
multiplicative inverse for each nonzero residue.
**Formalization:** All operations come from the principal quotient and its verified inverse law. -/
@[instance_reducible] noncomputable def instField : Field (AdjoinRoot hp) := (laws hp).toField

attribute [instance] instField

/-- **Source:** Jech, Chapter 5, single-root extension, p. 50.
**Definition:** The class of a polynomial in the field of residues.
**Rationale:** The projection sends a polynomial to its residue in the extension.
**Formalization:** The defining modulus is fixed by the irreducibility premise. -/
def mk (q : FieldPolynomial K) : AdjoinRoot hp := PrincipalQuotient.mk p q

/-- **Source:** Jech, Chapter 5, single-root extension, p. 50.
**Statement:** The quotient projection preserves the ring operations.
**Proof idea:** Each quotient operation acts on representatives.
**Formalization:** The field unit agrees with the residue of the original unit polynomial. -/
theorem mk_isFieldMap : FieldMap (mk hp) where
  map_zero := rfl
  map_one := (laws hp).toField_one.symm
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_neg _ := rfl

/-- **Source:** Jech, Chapter 5, single-root extension, p. 50.
**Statement:** Every residue admits a polynomial representative.
**Proof idea:** Use the surjectivity of the ordinary quotient projection.
**Formalization:** The representative type is the polynomial ring over the indicated base field. -/
theorem mk_surjective : Function.Surjective (mk hp) := PrincipalQuotient.mk_surjective p

/-- **Source:** Jech, Chapter 5, single-root extension, p. 50.
**Definition:** The canonical coefficient embedding sends a scalar to the class of its constant polynomial.
**Rationale:** Constants are the original scalar operations inside the extension.
**Formalization:** The function composes the constant-polynomial map with the quotient projection. -/
def of (a : K) : AdjoinRoot hp := mk hp (C a)

/-- **Source:** Jech, Chapter 5, single-root extension, p. 50.
**Statement:** The coefficient embedding preserves the field operations.
**Proof idea:** Compose the constant polynomial map with the quotient projection.
**Formalization:** The preservation result includes the original zero and unit. -/
theorem of_isFieldMap : FieldMap (of hp) :=
  (mk_isFieldMap hp).comp C_isFieldMap

/-- **Source:** Jech, Chapter 5, single-root extension, p. 50.
**Statement:** Distinct scalar coefficients have distinct classes.
**Proof idea:** A unital morphism from a field has zero kernel.
**Formalization:** Injectivity follows from the field laws and unit preservation. -/
theorem of_injective : Function.Injective (of hp) := (of_isFieldMap hp).injective

/-- **Source:** Jech, Chapter 5, single-root extension, p. 50.
**Definition:** The distinguished root is the class of the variable.
**Rationale:** The class of the variable is the new evaluation point.
**Formalization:** The root equation is checked below against the original modulus. -/
def root : AdjoinRoot hp := mk hp X

/-- **Source:** Jech, Chapter 5, single-root extension, p. 50.
**Definition:** The element represented by a finite coefficient list.
**Rationale:** This gives a set of codes for transporting the field to an internal carrier.
**Formalization:** Lists code polynomials in ascending degree order. -/
def ofList (l : List K) : AdjoinRoot hp := mk hp (FieldPolynomial.ofList l)

/-- **Source:** Jech, Chapter 5, single-root extension, p. 50.
**Statement:** Finite coefficient lists represent all elements of the extension.
**Proof idea:** Both the polynomial coding and the quotient projection are surjective.
**Formalization:** An internal carrier can therefore use the set of all finite coefficient sequences. -/
theorem ofList_surjective : Function.Surjective (ofList hp) :=
  (mk_surjective hp).comp FieldPolynomial.ofList_surjective

/-- **Source:** Jech, Chapter 5, single-root extension, p. 50.
**Statement:** Evaluating a polynomial at the distinguished root gives its residue class.
**Proof idea:** Both maps agree on constants and on the variable, and finite coefficient lists generate the polynomials.
**Formalization:** The argument works with arbitrary coefficient representatives, including zero. -/
theorem evalMap_of_root (q : FieldPolynomial K) : evalMap (of hp) (root hp) q = mk hp q := by
  obtain ⟨l, rfl⟩ := FieldPolynomial.ofList_surjective q
  have he := evalMap_isFieldMap (root hp) (of_isFieldMap hp)
  have hm := mk_isFieldMap hp
  induction l with
  | nil => rw [ofList_nil, he.map_zero, hm.map_zero]
  | cons a l ih =>
      rw [ofList_cons, he.map_add, he.map_mul, evalMap_C _ (of_isFieldMap hp),
          evalMap_X _ (of_isFieldMap hp),
          hm.map_add, hm.map_mul, ih]
      rfl

/-- **Source:** Jech, Chapter 5, single-root extension, p. 50.
**Statement:** The modulus polynomial vanishes at the distinguished root.
**Proof idea:** The defining polynomial is zero in its quotient.
**Formalization:** The multiplier witnessing divisibility of the modulus by itself is one. -/
theorem root_equation : evalMap (of hp) (root hp) p = 0 := by
  rw [evalMap_of_root]
  exact (PrincipalQuotient.mk_eq_mk_zero_iff p p).2 ⟨1, (Semiring.mul_one p).symm⟩

/-- **Source:** Jech, Chapter 5, single-root extension, p. 50.
**Statement:** If the modulus has no root in the coefficient field, its distinguished
root is outside the embedded coefficient field.
**Proof idea:** Evaluating at an embedded coefficient is the image of evaluating
in the coefficient field. An embedding cannot kill a nonzero value.
**Formalization:** The no-root premise uses the identity embedding of the coefficient field. -/
theorem root_ne_of_of_no_root (hn : ∀ a : K, evalMap id a p ≠ 0) (a : K) :
    root hp ≠ of hp a := by
  intro he
  have hm := map_evalMap a (of_isFieldMap hp) FieldMap.id p
  rw [show of hp ∘ id = of hp from rfl, ← he, root_equation hp] at hm
  apply hn a
  apply of_injective hp
  exact hm.trans (of_isFieldMap hp).map_zero.symm

section Lift

variable {L : Type v} [Field L] {f : K → L}

/-- **Source:** Jech, Chapter 5, adjoining a root for the algebraic-closure application, p. 50.
**Definition:** Extend the coefficient map to the quotient by evaluation at a root of the modulus.
**Proof idea:** The given evaluation kills every multiple of the modulus.
**Formalization:** The resulting function agrees with polynomial evaluation on each quotient class. -/
noncomputable def lift (hf : FieldMap f) {x : L} (hx : evalMap f x p = 0) : AdjoinRoot hp → L :=
  PrincipalQuotient.lift p (evalMap_isFieldMap x hf) hx

/-- **Source:** Jech, Chapter 5, single-root extension, p. 50.
**Statement:** The extension evaluates a representative polynomial at the prescribed root.
**Proof idea:** This is the representative equation of quotient elimination.
**Formalization:** The coefficient map and chosen evaluation point remain explicit arguments. -/
theorem lift_mk (hf : FieldMap f) {x : L} (hx : evalMap f x p = 0) (q : FieldPolynomial K) :
    lift hp hf hx (mk hp q) = evalMap f x q := rfl

/-- **Source:** Jech, Chapter 5, single-root extension, p. 50.
**Statement:** Evaluation at a root defines a field map from the quotient.
**Proof idea:** Check each equation on representatives, where it is an equation for polynomial evaluation.
**Formalization:** Operations on representatives are respected before passing to the quotient. -/
theorem lift_isFieldMap (hf : FieldMap f) {x : L} (hx : evalMap f x p = 0) :
    FieldMap (lift hp hf hx) where
  map_zero := by rw [← (mk_isFieldMap hp).map_zero, lift_mk, (evalMap_isFieldMap x hf).map_zero]
  map_one := by rw [← (mk_isFieldMap hp).map_one, lift_mk, (evalMap_isFieldMap x hf).map_one]
  map_add a b := by
    obtain ⟨a, rfl⟩ := mk_surjective hp a
    obtain ⟨b, rfl⟩ := mk_surjective hp b
    rw [← (mk_isFieldMap hp).map_add, lift_mk, lift_mk, lift_mk, (evalMap_isFieldMap x hf).map_add]
  map_mul a b := by
    obtain ⟨a, rfl⟩ := mk_surjective hp a
    obtain ⟨b, rfl⟩ := mk_surjective hp b
    rw [← (mk_isFieldMap hp).map_mul, lift_mk, lift_mk, lift_mk, (evalMap_isFieldMap x hf).map_mul]
  map_neg a := by
    obtain ⟨a, rfl⟩ := mk_surjective hp a
    rw [← (mk_isFieldMap hp).map_neg, lift_mk, lift_mk, (evalMap_isFieldMap x hf).map_neg]

/-- **Source:** Jech, Chapter 5, single-root extension, p. 50.
**Statement:** The extended field map is injective.
**Proof idea:** A unital map of fields is injective.
**Formalization:** The injection includes the prescribed coefficient images. -/
theorem lift_injective (hf : FieldMap f) {x : L} (hx : evalMap f x p = 0) :
    Function.Injective (lift hp hf hx) := (lift_isFieldMap hp hf hx).injective

/-- **Source:** Jech, Chapter 5, single-root extension, p. 50.
**Statement:** The field map from the quotient extends the given map on coefficients.
**Proof idea:** The evaluation of a constant polynomial is its coefficient image.
**Formalization:** The resulting equation is the base-field compatibility in the universal property. -/
theorem lift_of (hf : FieldMap f) {x : L} (hx : evalMap f x p = 0) (a : K) :
    lift hp hf hx (of hp a) = f a := by
  rw [of, lift_mk, evalMap_C _ hf]

/-- **Source:** Jech, Chapter 5, single-root extension, p. 50.
**Statement:** The field map sends its distinguished root to the chosen root.
**Proof idea:** The evaluation of the variable is the evaluation argument.
**Formalization:** The fixed root of the target polynomial is the resulting image. -/
theorem lift_root (hf : FieldMap f) {x : L} (hx : evalMap f x p = 0) :
    lift hp hf hx (root hp) = x := by
  rw [root, lift_mk, evalMap_X _ hf]

/-- **Source:** Jech, Chapter 5, universal property of adjoining one root, p. 50.
**Statement:** The prescribed values on coefficients and the distinguished root determine
a unique field map out of the extension.
**Proof idea:** The quotient is generated by finite polynomial expressions in these elements.
**Formalization:** Equality of the functions follows by induction on their coefficient-list representatives. -/
theorem lift_unique (hf : FieldMap f) {x : L} (hx : evalMap f x p = 0)
    {g : AdjoinRoot hp → L} (hg : FieldMap g)
    (hgof : ∀ a, g (of hp a) = f a) (hgroot : g (root hp) = x) :
    g = lift hp hf hx := by
  funext z
  obtain ⟨l, rfl⟩ := ofList_surjective hp z
  have hm := mk_isFieldMap hp
  have hl := lift_isFieldMap hp hf hx
  induction l with
  | nil => simp only [ofList, ofList_nil, hm.map_zero, hg.map_zero, hl.map_zero]
  | cons a l ih =>
      change g (mk hp (FieldPolynomial.ofList (a :: l))) =
        lift hp hf hx (mk hp (FieldPolynomial.ofList (a :: l)))
      rw [ofList_cons, hm.map_add, hm.map_mul, hg.map_add, hg.map_mul, hl.map_add, hl.map_mul]
      change g (of hp a) + g (root hp) * g (ofList hp l) =
        lift hp hf hx (of hp a) + lift hp hf hx (root hp) * lift hp hf hx (ofList hp l)
      rw [hgof, hgroot, lift_of, lift_root, ih]

end Lift

end AdjoinRoot
end Jech.Chapter05.FieldPolynomial
