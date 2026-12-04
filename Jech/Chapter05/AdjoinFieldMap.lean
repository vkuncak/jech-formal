import Lean

/-!
# Maps used in adjoining roots

A map of fields, and the evaluation map on a polynomial ring, preserve
zero, one, addition, multiplication, and negation. The same equations
therefore apply when evaluation is factored through a quotient ring.
-/

namespace Jech.Chapter05

open Lean.Grind

universe u v w

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** A map preserving the constants and operations of commutative rings.
**Rationale:** The common interface for coefficient embeddings and evaluation.
**Formalization:** Only the operations common to fields and polynomial rings enter the predicate. -/
structure FieldMap {K : Type u} {L : Type v} [CommRing K] [CommRing L]
    (f : K → L) : Prop where
  map_zero : f 0 = 0
  map_one : f 1 = 1
  map_add : ∀ a b, f (a + b) = f a + f b
  map_mul : ∀ a b, f (a * b) = f a * f b
  map_neg : ∀ a, f (-a) = -f a

namespace FieldMap

variable {K : Type u} {L : Type v} {M : Type w}
variable [CommRing K] [CommRing L] [CommRing M]
variable {f : K → L} {g : L → M}

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The identity preserves all ring operations.
**Proof idea:** All five equations are reflexive.
**Formalization:** The same coefficient field is used on both sides. -/
theorem id : FieldMap (id : K → K) :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Composing operation-preserving maps preserves the operations.
**Proof idea:** Apply the two preservation equalities in succession.
**Formalization:** The domain, middle ring, and codomain have independent universes. -/
theorem comp (hg : FieldMap g) (hf : FieldMap f) : FieldMap (g ∘ f) where
  map_zero := by simp [Function.comp_apply, hf.map_zero, hg.map_zero]
  map_one := by simp [Function.comp_apply, hf.map_one, hg.map_one]
  map_add a b := by simp [Function.comp_apply, hf.map_add, hg.map_add]
  map_mul a b := by simp [Function.comp_apply, hf.map_mul, hg.map_mul]
  map_neg a := by simp [Function.comp_apply, hf.map_neg, hg.map_neg]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Operation-preserving maps preserve subtraction.
**Proof idea:** Subtraction is addition of the negative.
**Formalization:** The ring law expands subtraction in the source and target. -/
theorem map_sub (hf : FieldMap f) (a b : K) : f (a - b) = f a - f b := by
  simp only [Ring.sub_eq_add_neg, hf.map_add, hf.map_neg]

end FieldMap

namespace FieldMap

variable {K : Type u} {L : Type v} [Field K] [Field L] {f : K → L}

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** An operation-preserving map from a field to a field is injective.
**Proof idea:** A nonzero element mapping to zero would force its product
with its inverse, hence one, to map to zero.
**Formalization:** Apply the unit-preservation equation to the product identity. -/
theorem injective (hf : FieldMap f) : Function.Injective f := by
  intro a b hab
  apply Classical.byContradiction
  intro hne
  have hd : a - b ≠ 0 := by
    intro hz
    exact hne (by grind)
  have hzero : f (a - b) = 0 := by
    rw [hf.map_sub, hab]
    grind
  have hunit := congrArg f (Field.mul_inv_cancel hd)
  rw [hf.map_mul, hzero, Semiring.zero_mul, hf.map_one] at hunit
  exact Field.zero_ne_one hunit

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** An operation-preserving field map also preserves inverses.
**Proof idea:** In the nonzero case the image of an inverse multiplies
with the image to one. At zero use the two zero conventions.
**Formalization:** The zero case uses the chosen total inverse operation. -/
theorem map_inv (hf : FieldMap f) (a : K) : f a⁻¹ = (f a)⁻¹ := by
  by_cases ha : a = 0
  · simp [ha, Field.inv_zero, hf.map_zero]
  apply Field.eq_inv_of_mul_eq_one
  rw [CommRing.mul_comm, ← hf.map_mul, Field.mul_inv_cancel ha, hf.map_one]

end FieldMap

end Jech.Chapter05
