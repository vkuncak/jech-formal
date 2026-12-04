import Jech.Chapter01.Tuples
import Jech.Chapter02.FiniteTuples
import Jech.Chapter02.CantorNormalFormBridge

/-!
# Comparison with the earlier tuple interface

At the arity named by a Lean natural number, evaluation of the coded
indices gives the earlier finite family of coordinates. The actual
tuple and product sets coincide under this correspondence.
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 1, p. 7, left-associated ordered tuples.
**Statement:** The graph tuple at a named finite arity agrees with the
earlier tuple of the values at those indices.
**Proof:** Compare the two successor equations. Both append the value
at the same last index to an equal prefix.
**Formalization:** This comparison is equality of the encoded sets. -/
theorem tupleGraph_vnat (n : Nat) (f : V) :
    tupleGraph (vnat n) f = tuple n (fun i => value f (vnat i.val)) := by
  induction n with
  | zero => exact tupleGraph_zero f
  | succ n ih =>
    rw [show (vnat (n + 1) : V) = vsucc (vnat n) from rfl, tupleGraph_succ (vnat_mem_omega n), ih]
    rfl

/-- **Source:** Jech, Chapter 1, p. 10, finite Cartesian products.
**Statement:** The graph product at a named finite arity agrees with the
earlier product of the factors at those indices.
**Proof:** Both successor equations combine the equal prefix products
with the same last factor.
**Formalization:** The result identifies the actual product sets. -/
theorem nfoldProdGraph_vnat (n : Nat) (A : V) :
    nfoldProdGraph (vnat n) A = nfoldProd n (fun i => value A (vnat i.val)) := by
  induction n with
  | zero => exact nfoldProdGraph_zero A
  | succ n ih =>
    rw [show (vnat (n + 1) : V) = vsucc (vnat n) from rfl, nfoldProdGraph_succ (vnat_mem_omega n), ih]
    rfl

/-- **Source:** Jech, Chapter 1, p. 7, families of coordinates of finite tuples.
**Definition:** Encode the values of an earlier finite coordinate family
by an actual graph on the corresponding finite ordinal.
**Rationale:** This supplies graph coordinates to the internal tuple construction.
**Formalization:** The external assignment outside the arity is immaterial
because the domain of the code bounds every recorded index. -/
noncomputable def tupleCoordinatesGraph (n : Nat) (f : Fin (n + 1) → V) : V := by
  classical
  exact codeFiniteFunction (n + 1) (fun i => if hi : i < n + 1 then f ⟨i, hi⟩ else empty)

/-- **Source:** Jech, Chapter 1, p. 7, families of coordinates of finite tuples.
**Statement:** The coordinate code is a sequence of the stated positive length.
**Proof:** Apply the exact domain and functionality of finite-assignment codes.
**Formalization:** The arity is a successor in the internal naturals. -/
theorem tupleCoordinatesGraph_sequence (n : Nat) (f : Fin (n + 1) → V) :
    IsSequence (tupleCoordinatesGraph n f) (vsucc (vnat n)) := by
  exact codeFiniteFunction_sequence _ _

/-- **Source:** Jech, Chapter 1, p. 7, families of coordinates of finite tuples.
**Statement:** The value of the code at any named position is the given coordinate.
**Proof:** Evaluate the finite-assignment code at a member of its domain.
**Formalization:** The named position belongs to the internal arity. -/
theorem tupleCoordinatesGraph_value (n : Nat) (f : Fin (n + 1) → V) (i : Fin (n + 1)) :
    value (tupleCoordinatesGraph n f) (vnat i.val) = f i := by
  classical
  unfold tupleCoordinatesGraph
  rw [codeFiniteFunction_value _ _ i.isLt, dite_eq_left i.isLt]

/-- **Source:** Jech, Chapter 1, p. 7, left-associated ordered tuples.
**Statement:** Encoding a finite coordinate family as a graph preserves
its tuple exactly.
**Proof:** Use agreement at a named arity and evaluate the encoded family.
**Formalization:** Both sides are the same set, including at arity one. -/
theorem tupleGraph_coordinates (n : Nat) (f : Fin (n + 1) → V) :
    tupleGraph (vnat n) (tupleCoordinatesGraph n f) = tuple n f := by
  rw [tupleGraph_vnat]
  exact congrArg (tuple n) (funext (tupleCoordinatesGraph_value n f))

/-- **Source:** Jech, Chapter 1, p. 10, finite Cartesian products.
**Statement:** Encoding a finite factor family as a graph preserves
its Cartesian product exactly.
**Proof:** Use agreement at a named arity and evaluate the encoded factors.
**Formalization:** The equality concerns the product sets themselves. -/
theorem nfoldProdGraph_coordinates (n : Nat) (A : Fin (n + 1) → V) :
    nfoldProdGraph (vnat n) (tupleCoordinatesGraph n A) = nfoldProd n A := by
  rw [nfoldProdGraph_vnat]
  exact congrArg (nfoldProd n) (funext (tupleCoordinatesGraph_value n A))

end Jech.Chapter02
