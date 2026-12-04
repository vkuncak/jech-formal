import Jech.Chapter05.FieldVectorSpaces

/-!
# Fields coded by graphs

A field code is one set. Its coordinates are the carrier, zero, one,
and the graphs of addition, multiplication, negation, and reciprocal.
For instance, the product of two field elements is the value of the
multiplication graph at their ordered pair. Each operation graph has
exactly its indicated domain. The field laws concern only members of
the carrier, where the graph values are defined.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

namespace FieldGraph

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** Encode the carrier, zero, one, and four operation graphs of a field.
**Rationale:** One set records all the field data.
**Formalization:** An ordered tuple is a nested Kuratowski pair. -/
noncomputable def encode (K z o a m n i : V) : V :=
  kpair K (kpair z (kpair o (kpair a (kpair m (kpair n i)))))

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** The carrier coordinate of the field code.
**Rationale:** It bounds the input and output of the operation graphs.
**Formalization:** This is the first projection of the tuple. -/
noncomputable def carrier (F : V) : V := pairFirst F

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** The additive identity coordinate of the field code.
**Rationale:** This point is the zero of the coded field.
**Formalization:** It is distinct from the empty set unless the code uses that set for zero. -/
noncomputable def zero (F : V) : V := pairFirst (pairSecond F)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** The multiplicative identity coordinate of the field code.
**Rationale:** This point is the one of the coded field.
**Formalization:** The code records one independently of its operation graphs. -/
noncomputable def one (F : V) : V := pairFirst (pairSecond (pairSecond F))

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** The addition graph coordinate of the field code.
**Rationale:** A graph on pairs records binary addition.
**Formalization:** The graph's intended domain is the square of the carrier. -/
noncomputable def addGraph (F : V) : V := pairFirst (pairSecond (pairSecond (pairSecond F)))

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** The multiplication graph coordinate of the field code.
**Rationale:** A graph on pairs records binary multiplication.
**Formalization:** The graph's intended domain is the square of the carrier. -/
noncomputable def mulGraph (F : V) : V := pairFirst (pairSecond (pairSecond (pairSecond (pairSecond F))))

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** The negation graph coordinate of the field code.
**Rationale:** The additive inverse operation is unary.
**Formalization:** Its intended domain is the carrier itself. -/
noncomputable def negGraph (F : V) : V :=
  pairFirst (pairSecond (pairSecond (pairSecond (pairSecond (pairSecond F)))))

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** The reciprocal graph coordinate of the field code.
**Rationale:** The multiplicative inverse is totalized at zero.
**Formalization:** Its intended domain is the whole carrier. -/
noncomputable def invGraph (F : V) : V :=
  pairSecond (pairSecond (pairSecond (pairSecond (pairSecond (pairSecond F)))))

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The carrier of an encoded tuple is the given carrier.
**Proof:** The first projection reads the first entry of the pair.
**Formalization:** This equation does not require any field laws. -/
@[simp] theorem carrier_encode (K z o a m n i : V) :
    carrier (encode K z o a m n i) = K := by
  simp [carrier, encode, pairFirst_kpair]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The zero of an encoded tuple is the given zero.
**Proof:** The pair projections read the second entry of the tuple.
**Formalization:** This is an equality of sets. -/
@[simp] theorem zero_encode (K z o a m n i : V) :
    zero (encode K z o a m n i) = z := by
  simp [zero, encode, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The one of an encoded tuple is the given one.
**Proof:** The pair projections read the third entry of the tuple.
**Formalization:** This is an equality of sets. -/
@[simp] theorem one_encode (K z o a m n i : V) :
    one (encode K z o a m n i) = o := by
  simp [one, encode, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The addition graph of an encoded tuple is the given graph.
**Proof:** The pair projections read the fourth entry of the tuple.
**Formalization:** The equality holds for the whole operation graph. -/
@[simp] theorem addGraph_encode (K z o a m n i : V) :
    addGraph (encode K z o a m n i) = a := by
  simp [addGraph, encode, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The multiplication graph of an encoded tuple is the given graph.
**Proof:** The pair projections read the fifth entry of the tuple.
**Formalization:** The equality holds for the whole operation graph. -/
@[simp] theorem mulGraph_encode (K z o a m n i : V) :
    mulGraph (encode K z o a m n i) = m := by
  simp [mulGraph, encode, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The negation graph of an encoded tuple is the given graph.
**Proof:** The pair projections read the sixth entry of the tuple.
**Formalization:** The equality holds for the whole operation graph. -/
@[simp] theorem negGraph_encode (K z o a m n i : V) :
    negGraph (encode K z o a m n i) = n := by
  simp [negGraph, encode, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The reciprocal graph of an encoded tuple is the given graph.
**Proof:** The second projection of the last pair reads the last entry.
**Formalization:** The equality holds for the whole operation graph. -/
@[simp] theorem invGraph_encode (K z o a m n i : V) :
    invGraph (encode K z o a m n i) = i := by
  simp [invGraph, encode, pairSecond_kpair]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** Add two sets by evaluating the addition graph of a code.
**Rationale:** The two inputs arrive as an ordered pair.
**Formalization:** The field laws restrict this operation to carrier members. -/
noncomputable def add (F x y : V) : V := value (addGraph F) (kpair x y)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** Multiply two sets by evaluating the multiplication graph of a code.
**Rationale:** The two inputs arrive as an ordered pair.
**Formalization:** The field laws restrict this operation to carrier members. -/
noncomputable def mul (F x y : V) : V := value (mulGraph F) (kpair x y)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** Apply the negation graph of a field code.
**Rationale:** The graph value is the additive inverse.
**Formalization:** At carrier members this is exact graph evaluation. -/
noncomputable def neg (F x : V) : V := value (negGraph F) x

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** Apply the reciprocal graph of a field code.
**Rationale:** The graph value is the reciprocal, including the given zero convention.
**Formalization:** At carrier members this is exact graph evaluation. -/
noncomputable def inv (F x : V) : V := value (invGraph F) x

end FieldGraph

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** An actual field code has the prescribed tuple shape, total operation
graphs on its carrier, and field laws under graph evaluation.
**Rationale:** The tuple and graphs are the data from which extensions are built.
**Formalization:** The inherited field predicate asserts laws of the set-valued
operations obtained by evaluating the four listed graphs. -/
structure IsFieldGraph (F : V) : Prop
    extends IsFieldOn (FieldGraph.carrier F) (FieldGraph.zero F) (FieldGraph.one F)
      (FieldGraph.add F) (FieldGraph.mul F) (FieldGraph.neg F) (FieldGraph.inv F) where
  exactCode :
    FieldGraph.encode (FieldGraph.carrier F) (FieldGraph.zero F) (FieldGraph.one F)
      (FieldGraph.addGraph F) (FieldGraph.mulGraph F) (FieldGraph.negGraph F) (FieldGraph.invGraph F) = F
  add_isFunction : IsFunctionFrom (FieldGraph.addGraph F)
    (prod (FieldGraph.carrier F) (FieldGraph.carrier F)) (FieldGraph.carrier F)
  mul_isFunction : IsFunctionFrom (FieldGraph.mulGraph F)
    (prod (FieldGraph.carrier F) (FieldGraph.carrier F)) (FieldGraph.carrier F)
  neg_isFunction : IsFunctionFrom (FieldGraph.negGraph F) (FieldGraph.carrier F) (FieldGraph.carrier F)
  inv_isFunction : IsFunctionFrom (FieldGraph.invGraph F) (FieldGraph.carrier F) (FieldGraph.carrier F)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Graphs of the indicated domains and ranges that satisfy the field
laws on evaluation give a valid field code.
**Proof:** Evaluate each projection of the encoded tuple.
**Formalization:** This constructor keeps the original graphs rather than forming new ones. -/
theorem FieldGraph.isFieldGraph_encode {K z o a m n i : V}
    (h : IsFieldOn K z o (fun x y => value a (kpair x y))
      (fun x y => value m (kpair x y)) (value n) (value i))
    (ha : IsFunctionFrom a (prod K K) K) (hm : IsFunctionFrom m (prod K K) K)
    (hn : IsFunctionFrom n K K) (hi : IsFunctionFrom i K K) :
    IsFieldGraph (FieldGraph.encode K z o a m n i) where
  toIsFieldOn := by
    change IsFieldOn (FieldGraph.carrier _) (FieldGraph.zero _) (FieldGraph.one _)
      (FieldGraph.add (FieldGraph.encode K z o a m n i)) (FieldGraph.mul (FieldGraph.encode K z o a m n i))
      (FieldGraph.neg (FieldGraph.encode K z o a m n i)) (FieldGraph.inv (FieldGraph.encode K z o a m n i))
    unfold FieldGraph.add FieldGraph.mul FieldGraph.neg FieldGraph.inv
    simpa only [FieldGraph.carrier_encode, FieldGraph.zero_encode, FieldGraph.one_encode,
      FieldGraph.addGraph_encode, FieldGraph.mulGraph_encode, FieldGraph.negGraph_encode,
      FieldGraph.invGraph_encode] using h
  exactCode := by simp
  add_isFunction := by simpa using ha
  mul_isFunction := by simpa using hm
  neg_isFunction := by simpa using hn
  inv_isFunction := by simpa using hi

end Jech.Chapter05
