import Jech.Chapter05.AdjoinFieldMap
import Jech.Chapter05.FieldLaws

/-!
# Quotient by the multiples of a polynomial

In a commutative ring, working modulo one element means identifying two
representatives when their difference is a multiple of that element.
The arithmetic operations respect the relation. An operation-preserving
map that sends the modulus to zero factors through the quotient.
-/

namespace Jech.Chapter05

open Lean.Grind

universe u v

section Principal

variable {R : Type u} [CommRing R]

private def principalSetoid (p : R) : Setoid R where
  r a b := ∃ r, a - b = p * r
  iseqv := {
    refl a := ⟨0, by grind⟩
    symm := by
      rintro a b ⟨r, hr⟩
      exact ⟨-r, by calc
        b - a = -(a - b) := by grind
        _ = p * -r := by rw [hr, Ring.mul_neg]⟩
    trans := by
      rintro a b c ⟨r, hr⟩ ⟨s, hs⟩
      exact ⟨r + s, by calc
        a - c = (a - b) + (b - c) := by grind
        _ = p * (r + s) := by rw [hr, hs, Semiring.left_distrib]⟩
  }

/-- **Source:** Jech, Chapter 5, adjoining a root in the algebraic-closure application, p. 50.
**Definition:** Quotient of a commutative ring by the multiples of a fixed element.
**Rationale:** Multiples form an equivalence by their closure under zero, addition, and negation.
**Formalization:** The quotient is used as an auxiliary type of representatives; an
actual internal set of extension elements is obtained from set-coded polynomial representatives. -/
def PrincipalQuotient (p : R) : Type u := Quotient (principalSetoid p)

namespace PrincipalQuotient

variable (p : R)

/-- **Source:** Jech, Chapter 5, adjoining a root, p. 50.
**Definition:** The class of a given representative in the quotient.
**Rationale:** Every representative determines its residue class.
**Formalization:** The constructor uses the principal equivalence relation. -/
def mk (a : R) : PrincipalQuotient p := Quotient.mk (principalSetoid p) a

/-- **Source:** Jech, Chapter 5, adjoining a root, p. 50.
**Statement:** Every quotient element has a representative.
**Proof idea:** Eliminate the quotient to a representative.
**Formalization:** This statement requires only a commutative base ring. -/
theorem mk_surjective : Function.Surjective (mk p) :=
  fun x => Quotient.inductionOn x (fun a => ⟨a, rfl⟩)

/-- **Source:** Jech, Chapter 5, adjoining a root, p. 50.
**Statement:** Two residues are equal exactly when their difference is a multiple of the modulus.
**Proof idea:** Apply soundness and exactness of the quotient to the defining relation.
**Formalization:** The class equality exposes an explicit multiplier witness. -/
theorem mk_eq_mk_iff (a b : R) : mk p a = mk p b ↔ ∃ r, a - b = p * r :=
  ⟨Quotient.exact, fun h => @Quotient.sound _ (principalSetoid p) a b h⟩

/-- **Source:** Jech, Chapter 5, adjoining a root, p. 50.
**Statement:** The residue of an element is zero exactly when the modulus divides it.
**Proof idea:** Apply the class equality criterion with second representative zero.
**Formalization:** The difference from the zero representative simplifies to the element itself. -/
theorem mk_eq_mk_zero_iff (a : R) : mk p a = mk p 0 ↔ ∃ r, a = p * r := by
  rw [mk_eq_mk_iff]
  simp [Ring.sub_eq_add_neg, AddCommGroup.neg_zero, Semiring.add_zero]

/-- **Source:** Jech, Chapter 5, adjoining a root, p. 50.
**Definition:** Add two residues by adding representatives.
**Proof idea:** The sum of two multiples of the modulus is a multiple.
**Formalization:** The operation uses two-variable quotient elimination. -/
def add (a b : PrincipalQuotient p) : PrincipalQuotient p :=
  Quotient.liftOn₂ a b (fun x y => mk p (x + y)) (by
    rintro x y x' y' ⟨r, hr⟩ ⟨s, hs⟩
    apply (mk_eq_mk_iff p _ _).2
    refine ⟨r + s, ?_⟩
    calc
      x + y - (x' + y') = (x - x') + (y - y') := by grind
      _ = p * (r + s) := by rw [hr, hs, Semiring.left_distrib])

/-- **Source:** Jech, Chapter 5, adjoining a root, p. 50.
**Definition:** Multiply two residues by multiplying representatives.
**Proof idea:** Expand the difference of the products into two multiples of the modulus.
**Formalization:** The two multiplier witnesses give a multiplier for the product difference. -/
def mul (a b : PrincipalQuotient p) : PrincipalQuotient p :=
  Quotient.liftOn₂ a b (fun x y => mk p (x * y)) (by
    rintro x y x' y' ⟨r, hr⟩ ⟨s, hs⟩
    apply (mk_eq_mk_iff p _ _).2
    refine ⟨r * y + x' * s, ?_⟩
    calc
      x * y - x' * y' = (x - x') * y + x' * (y - y') := by grind
      _ = p * (r * y + x' * s) := by rw [hr, hs]; grind)

/-- **Source:** Jech, Chapter 5, adjoining a root, p. 50.
**Definition:** Negate a residue by negating its representative.
**Proof idea:** The negative of a multiple of the modulus is a multiple.
**Formalization:** The multiplier witness is negated at the same time as the representatives. -/
def neg (a : PrincipalQuotient p) : PrincipalQuotient p :=
  Quotient.liftOn a (fun x => mk p (-x)) (by
    rintro x y ⟨r, hr⟩
    apply (mk_eq_mk_iff p _ _).2
    refine ⟨-r, ?_⟩
    calc
      -x - -y = -(x - y) := by grind
      _ = p * -r := by rw [hr, Ring.mul_neg])

/-- **Source:** Jech, Chapter 5, adjoining a root, p. 50.
**Definition:** Factor an operation-preserving map sending the modulus to zero through its quotient.
**Proof idea:** The map kills multiples of the modulus and hence kills differences of equivalent representatives.
**Formalization:** The vanishing equation for the modulus is an explicit premise. -/
def lift {L : Type v} [CommRing L] {f : R → L} (hf : FieldMap f) (hp : f p = 0)
    (a : PrincipalQuotient p) : L :=
  Quotient.liftOn a f (by
    rintro x y ⟨r, hr⟩
    apply AddCommGroup.sub_eq_zero_iff.mp
    rw [← hf.map_sub, hr, hf.map_mul, hp, Semiring.zero_mul])

/-- **Source:** Jech, Chapter 5, adjoining a root, p. 50.
**Statement:** Factoring a map through the quotient agrees with the original map on representatives.
**Proof idea:** This is the defining equation of quotient elimination.
**Formalization:** The equality holds for every representative, regardless of its degree. -/
theorem lift_mk {L : Type v} [CommRing L] {f : R → L} (hf : FieldMap f) (hp : f p = 0) (a : R) :
    lift p hf hp (mk p a) = f a := rfl

/-- **Source:** Jech, Chapter 5, adjoining a root, p. 50.
**Statement:** Bézout identities modulo the defining element give inverses for every nonzero residue.
**Proof idea:** The term divisible by the modulus vanishes, leaving the inverse identity.
**Formalization:** The construction uses a Bézout coefficient as the inverse representative. -/
theorem exists_inverse
    (hbezout : ∀ a : R, (¬ ∃ r, a = p * r) → ∃ s t, s * a + t * p = 1)
    (x : PrincipalQuotient p) (hx : x ≠ mk p 0) : ∃ y, mul p x y = mk p 1 := by
  obtain ⟨a, rfl⟩ := mk_surjective p x
  have hndiv : ¬ ∃ r, a = p * r := fun h => hx ((mk_eq_mk_zero_iff p a).2 h)
  obtain ⟨s, t, h⟩ := hbezout a hndiv
  refine ⟨mk p s, (mk_eq_mk_iff p (a * s) 1).2 ⟨-t, ?_⟩⟩
  rw [← h]
  grind

private noncomputable def inv
    (hbezout : ∀ a : R, (¬ ∃ r, a = p * r) → ∃ s t, s * a + t * p = 1)
    (a : PrincipalQuotient p) : PrincipalQuotient p := by
  classical
  exact if ha : a = mk p 0 then mk p 0 else Classical.choose (exists_inverse p hbezout a ha)

/-- **Source:** Jech, Chapter 5, adjoining a root, p. 50.
**Definition:** The field structure on the principal quotient when one survives
and every nonzero representative satisfies a Bézout identity.
**Proof idea:** The ring laws descend from the representative operations.
For inverses use the preceding Bézout construction and totalize inverse at zero.
**Formalization:** The auxiliary Lean field structure is later transported to an internal carrier. -/
noncomputable def fieldLaws
    (hproper : ¬ ∃ r, (1 : R) = p * r)
    (hbezout : ∀ a : R, (¬ ∃ r, a = p * r) → ∃ s t, s * a + t * p = 1) :
    FieldLaws (PrincipalQuotient p) where
  zero := mk p 0
  one := mk p 1
  add := add p
  mul := mul p
  neg := neg p
  inv := by classical exact inv p hbezout
  add_zero a := Quotient.inductionOn a fun x => congrArg (mk p) (Semiring.add_zero x)
  add_comm a b := Quotient.inductionOn₂ a b fun x y => congrArg (mk p) (Semiring.add_comm x y)
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => congrArg (mk p) (Semiring.add_assoc x y z)
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => congrArg (mk p) (Semiring.mul_assoc x y z)
  mul_one a := Quotient.inductionOn a fun x => congrArg (mk p) (Semiring.mul_one x)
  mul_comm a b := Quotient.inductionOn₂ a b fun x y => congrArg (mk p) (CommRing.mul_comm x y)
  mul_add a b c := Quotient.inductionOn₃ a b c fun x y z => congrArg (mk p) (Semiring.left_distrib x y z)
  zero_mul a := Quotient.inductionOn a fun x => congrArg (mk p) (Semiring.zero_mul x)
  add_neg a := Quotient.inductionOn a fun x => congrArg (mk p) (by grind)
  zero_ne_one := fun h => hproper ((mk_eq_mk_zero_iff p 1).1 h.symm)
  inv_zero := by classical simp [inv]
  mul_inv_cancel {a} ha := by
    classical
    change mul p a (inv p hbezout a) = mk p 1
    rw [inv, dite_eq_right ha]
    exact Classical.choose_spec (exists_inverse p hbezout a ha)

end PrincipalQuotient
end Principal
end Jech.Chapter05
