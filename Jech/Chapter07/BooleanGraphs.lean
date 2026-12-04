import Jech.Chapter07.BooleanAlgebras

/-!
# Boolean algebras coded by graphs

A Boolean algebra code is one set containing a carrier, two distinguished
elements, and the three operation graphs. Join and meet have the carrier
square as exact domain. Complement has the carrier as exact domain. The
laws of Definition 7.9 apply to the values of these graphs on members of
the carrier.
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

namespace BooleanGraph

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Definition:** Encode a carrier, zero, unit, and three Boolean operation graphs.
**Rationale:** A single set can be used as the algebra in further constructions.
**Formalization:** A nested Kuratowski pair records all six coordinates. -/
noncomputable def encode (B z o j m n : V) : V :=
  kpair B (kpair z (kpair o (kpair j (kpair m n))))

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Definition:** The underlying set of a Boolean algebra code.
**Rationale:** This coordinate bounds all the displayed operations.
**Formalization:** It is the first projection of the tuple. -/
noncomputable def carrier (B : V) : V := pairFirst B

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Definition:** The zero coordinate of the code.
**Rationale:** The code includes the least element of the algebra.
**Formalization:** The coordinate is an element of the internal carrier. -/
noncomputable def zero (B : V) : V := pairFirst (pairSecond B)

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Definition:** The unit coordinate of the code.
**Rationale:** The code includes the greatest element of the algebra.
**Formalization:** The coordinate is independent of the three graph coordinates. -/
noncomputable def one (B : V) : V := pairFirst (pairSecond (pairSecond B))

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Definition:** The join graph coordinate of the code.
**Rationale:** Join takes two elements of the algebra.
**Formalization:** The graph takes their ordered pair as input. -/
noncomputable def joinGraph (B : V) : V := pairFirst (pairSecond (pairSecond (pairSecond B)))

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Definition:** The meet graph coordinate of the code.
**Rationale:** Meet takes two elements of the algebra.
**Formalization:** The graph takes their ordered pair as input. -/
noncomputable def meetGraph (B : V) : V :=
  pairFirst (pairSecond (pairSecond (pairSecond (pairSecond B))))

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Definition:** The complement graph coordinate of the code.
**Rationale:** Complement takes one element of the algebra.
**Formalization:** The graph has the carrier as exact domain for a valid code. -/
noncomputable def negGraph (B : V) : V :=
  pairSecond (pairSecond (pairSecond (pairSecond (pairSecond B))))

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Statement:** Projecting the carrier of an assembled code recovers the given set.
**Proof:** Evaluate the first projection of a Kuratowski pair.
**Formalization:** This projection law applies to any six sets. -/
@[simp] theorem carrier_encode (B z o j m n : V) : carrier (encode B z o j m n) = B := by
  simp [carrier, encode, pairFirst_kpair]

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Statement:** Projecting zero recovers the given second coordinate.
**Proof:** Apply the two pair projection laws.
**Formalization:** The equality holds in the set universe. -/
@[simp] theorem zero_encode (B z o j m n : V) : zero (encode B z o j m n) = z := by
  simp [zero, encode, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Statement:** Projecting the unit recovers the given third coordinate.
**Proof:** Apply the pair projection laws to the nested tuple.
**Formalization:** The equality holds in the set universe. -/
@[simp] theorem one_encode (B z o j m n : V) : one (encode B z o j m n) = o := by
  simp [one, encode, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Statement:** Projecting the join graph recovers the given fourth coordinate.
**Proof:** Apply the pair projection laws to the nested tuple.
**Formalization:** The equality identifies the full operation graph. -/
@[simp] theorem joinGraph_encode (B z o j m n : V) : joinGraph (encode B z o j m n) = j := by
  simp [joinGraph, encode, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Statement:** Projecting the meet graph recovers the given fifth coordinate.
**Proof:** Apply the pair projection laws to the nested tuple.
**Formalization:** The equality identifies the full operation graph. -/
@[simp] theorem meetGraph_encode (B z o j m n : V) : meetGraph (encode B z o j m n) = m := by
  simp [meetGraph, encode, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Statement:** Projecting the complement graph recovers the given last coordinate.
**Proof:** Apply the second projection repeatedly.
**Formalization:** The equality identifies the full operation graph. -/
@[simp] theorem negGraph_encode (B z o j m n : V) : negGraph (encode B z o j m n) = n := by
  simp [negGraph, encode, pairSecond_kpair]

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Definition:** Join is evaluation of the join graph at the ordered pair of inputs.
**Rationale:** A binary graph operation is an internal unary function on pairs.
**Formalization:** A pair of carrier members belongs to the graph's domain. -/
noncomputable def join (B x y : V) : V := value (joinGraph B) (kpair x y)

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Definition:** Meet is evaluation of the meet graph at the ordered pair of inputs.
**Rationale:** A binary graph operation is an internal unary function on pairs.
**Formalization:** A pair of carrier members belongs to the graph's domain. -/
noncomputable def meet (B x y : V) : V := value (meetGraph B) (kpair x y)

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Definition:** Complement is evaluation of the complement graph.
**Rationale:** A complement depends on only one carrier member.
**Formalization:** The member itself is the input of the internal function. -/
noncomputable def neg (B x : V) : V := value (negGraph B) x

end BooleanGraph

/-- **Source:** Jech, Chapter 7, Definition 7.9 and equation (7.9), p. 78.
**Definition:** A Boolean algebra code has the indicated tuple shape and exact
operation domains and satisfies the Boolean laws on graph evaluation.
**Rationale:** All of the algebra data used in later constructions are sets.
**Formalization:** The evaluated operations satisfy the existing axioms on
carrier members, and each graph has its own exact function predicate. -/
structure IsBooleanGraph (B : V) : Prop
    extends IsBooleanAlgebraOn (BooleanGraph.carrier B) (BooleanGraph.zero B) (BooleanGraph.one B)
      (BooleanGraph.join B) (BooleanGraph.meet B) (BooleanGraph.neg B) where
  exactCode :
    BooleanGraph.encode (BooleanGraph.carrier B) (BooleanGraph.zero B) (BooleanGraph.one B)
      (BooleanGraph.joinGraph B) (BooleanGraph.meetGraph B) (BooleanGraph.negGraph B) = B
  join_isFunction : IsFunctionFrom (BooleanGraph.joinGraph B)
    (prod (BooleanGraph.carrier B) (BooleanGraph.carrier B)) (BooleanGraph.carrier B)
  meet_isFunction : IsFunctionFrom (BooleanGraph.meetGraph B)
    (prod (BooleanGraph.carrier B) (BooleanGraph.carrier B)) (BooleanGraph.carrier B)
  neg_isFunction : IsFunctionFrom (BooleanGraph.negGraph B)
    (BooleanGraph.carrier B) (BooleanGraph.carrier B)

/-- **Source:** Jech, Chapter 7, Definition 7.9 and equation (7.9), p. 78.
**Statement:** Exact operation graphs satisfying the Boolean laws on evaluation
assemble into a valid code.
**Proof:** Project each coordinate of the tuple and read the same operation graph.
**Formalization:** The constructor retains the supplied graphs as set coordinates. -/
theorem BooleanGraph.isBooleanGraph_encode {B z o j m n : V}
    (h : IsBooleanAlgebraOn B z o (fun x y => value j (kpair x y))
      (fun x y => value m (kpair x y)) (value n))
    (hj : IsFunctionFrom j (prod B B) B) (hm : IsFunctionFrom m (prod B B) B)
    (hn : IsFunctionFrom n B B) : IsBooleanGraph (BooleanGraph.encode B z o j m n) where
  toIsBooleanAlgebraOn := by
    unfold BooleanGraph.join BooleanGraph.meet BooleanGraph.neg
    simpa only [BooleanGraph.carrier_encode, BooleanGraph.zero_encode, BooleanGraph.one_encode,
      BooleanGraph.joinGraph_encode, BooleanGraph.meetGraph_encode, BooleanGraph.negGraph_encode] using h
  exactCode := by simp
  join_isFunction := by simpa using hj
  meet_isFunction := by simpa using hm
  neg_isFunction := by simpa using hn

end Jech.Chapter07
