import Jech.Chapter05.FieldGraphs

/-!
# Vector spaces as sets of operation graphs

A vector-space code records a scalar field code, a vector carrier, a zero
vector, and graphs for addition, negation, and scalar action. Addition
has two vector inputs, while scalar action has a scalar input and a
vector input. The function domains express this difference.

The vector-space laws apply to the values of those graphs on the
specified domains. An already defined vector space on internal carriers
supplies such a code by taking its three operation graphs.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

namespace VectorSpaceGraph

/-- **Source:** Jech, Chapter 5, vector-space basis application of Zorn, p. 50.
**Definition:** Encode the field, carrier, zero, and three vector operation graphs.
**Rationale:** One set supplies all the data of the vector space.
**Formalization:** The coordinates form a tuple of nested ordered pairs. -/
noncomputable def encode (F E z a n s : V) : V :=
  kpair F (kpair E (kpair z (kpair a (kpair n s))))

/-- **Source:** Jech, Chapter 5, vector-space basis application of Zorn, p. 50.
**Definition:** Read the scalar field code from the first coordinate.
**Rationale:** The action graph uses the carrier of this field.
**Formalization:** The coordinate is itself a set-coded field. -/
noncomputable def scalarField (S : V) : V := pairFirst S

/-- **Source:** Jech, Chapter 5, vector-space basis application of Zorn, p. 50.
**Definition:** Read the vector carrier from the second coordinate.
**Rationale:** This set bounds the inputs and outputs of the vector operations.
**Formalization:** It is distinct data from the scalar carrier. -/
noncomputable def carrier (S : V) : V := pairFirst (pairSecond S)

/-- **Source:** Jech, Chapter 5, vector-space basis application of Zorn, p. 50.
**Definition:** Read the zero vector from the third coordinate.
**Rationale:** The additive identity is a specified vector.
**Formalization:** The code records it separately from scalar zero. -/
noncomputable def zero (S : V) : V := pairFirst (pairSecond (pairSecond S))

/-- **Source:** Jech, Chapter 5, vector-space basis application of Zorn, p. 50.
**Definition:** Read the vector addition graph.
**Rationale:** Its inputs are ordered pairs of vectors.
**Formalization:** This coordinate is a set of graph pairs. -/
noncomputable def addGraph (S : V) : V := pairFirst (pairSecond (pairSecond (pairSecond S)))

/-- **Source:** Jech, Chapter 5, vector-space basis application of Zorn, p. 50.
**Definition:** Read the vector negation graph.
**Rationale:** Negation has one vector input.
**Formalization:** This coordinate is the graph of the unary operation. -/
noncomputable def negGraph (S : V) : V :=
  pairFirst (pairSecond (pairSecond (pairSecond (pairSecond S))))

/-- **Source:** Jech, Chapter 5, vector-space basis application of Zorn, p. 50.
**Definition:** Read the scalar action graph.
**Rationale:** Each input consists of a scalar and a vector.
**Formalization:** The action graph is the last coordinate. -/
noncomputable def smulGraph (S : V) : V :=
  pairSecond (pairSecond (pairSecond (pairSecond (pairSecond S))))

/-- **Source:** Jech, Chapter 5, vector-space basis application of Zorn, p. 50.
**Statement:** The scalar coordinate of an encoded tuple is the given field.
**Proof:** Evaluate the first pair projection.
**Formalization:** The equation holds for the whole field code. -/
@[simp] theorem scalarField_encode (F E z a n s : V) : scalarField (encode F E z a n s) = F := by
  simp only [scalarField, encode, pairFirst_kpair]

/-- **Source:** Jech, Chapter 5, vector-space basis application of Zorn, p. 50.
**Statement:** The carrier coordinate of an encoded tuple is the given vector set.
**Proof:** Evaluate the nested pair projections.
**Formalization:** The equation holds without a validity hypothesis. -/
@[simp] theorem carrier_encode (F E z a n s : V) : carrier (encode F E z a n s) = E := by
  simp only [carrier, encode, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 5, vector-space basis application of Zorn, p. 50.
**Statement:** The zero coordinate of an encoded tuple is the given zero vector.
**Proof:** Evaluate the nested pair projections.
**Formalization:** This is an equality of internal sets. -/
@[simp] theorem zero_encode (F E z a n s : V) : zero (encode F E z a n s) = z := by
  simp only [zero, encode, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 5, vector-space basis application of Zorn, p. 50.
**Statement:** The addition coordinate of an encoded tuple is the given addition graph.
**Proof:** Evaluate the nested pair projections.
**Formalization:** The equality concerns the whole graph. -/
@[simp] theorem addGraph_encode (F E z a n s : V) : addGraph (encode F E z a n s) = a := by
  simp only [addGraph, encode, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 5, vector-space basis application of Zorn, p. 50.
**Statement:** The negation coordinate of an encoded tuple is the given negation graph.
**Proof:** Evaluate the nested pair projections.
**Formalization:** The equality concerns the whole graph. -/
@[simp] theorem negGraph_encode (F E z a n s : V) : negGraph (encode F E z a n s) = n := by
  simp only [negGraph, encode, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 5, vector-space basis application of Zorn, p. 50.
**Statement:** The action coordinate of an encoded tuple is the given scalar action graph.
**Proof:** Evaluate the nested second projections.
**Formalization:** The equality concerns the whole graph. -/
@[simp] theorem smulGraph_encode (F E z a n s : V) : smulGraph (encode F E z a n s) = s := by
  simp only [smulGraph, encode, pairSecond_kpair]

/-- **Source:** Jech, Chapter 5, vector-space basis application of Zorn, p. 50.
**Definition:** Add vectors by evaluating the addition graph at their ordered pair.
**Rationale:** Each pair of vectors has its prescribed sum.
**Formalization:** The expression is an evaluation of an internal function. -/
noncomputable def add (S x y : V) : V := value (addGraph S) (kpair x y)

/-- **Source:** Jech, Chapter 5, vector-space basis application of Zorn, p. 50.
**Definition:** Negate a vector by evaluating the negation graph.
**Rationale:** The value is the additive inverse.
**Formalization:** The expression is an evaluation of an internal function. -/
noncomputable def neg (S x : V) : V := value (negGraph S) x

/-- **Source:** Jech, Chapter 5, vector-space basis application of Zorn, p. 50.
**Definition:** Act by a scalar by evaluating the action graph at the scalar/vector pair.
**Rationale:** The order of the entries specifies the inputs to the action.
**Formalization:** The expression is an evaluation of an internal function. -/
noncomputable def smul (S a x : V) : V := value (smulGraph S) (kpair a x)

end VectorSpaceGraph

open VectorSpaceGraph

/-- **Source:** Jech, Chapter 5, vector-space basis application of Zorn, p. 50.
**Definition:** A valid vector-space code has the specified tuple shape, a valid
scalar field code, and correctly typed operation graphs satisfying the vector-space laws.
**Rationale:** Every input and output is checked on the actual internal carriers.
**Formalization:** The vector-space laws use the evaluated graph operations. -/
structure IsVectorSpaceGraph (S : V) : Prop where
  scalars : IsFieldGraph (scalarField S)
  exactCode : encode (scalarField S) (carrier S) (zero S) (addGraph S) (negGraph S) (smulGraph S) = S
  add_isFunction : IsFunctionFrom (addGraph S) (prod (carrier S) (carrier S)) (carrier S)
  neg_isFunction : IsFunctionFrom (negGraph S) (carrier S) (carrier S)
  smul_isFunction : IsFunctionFrom (smulGraph S) (prod (FieldGraph.carrier (scalarField S)) (carrier S)) (carrier S)
  toIsVectorSpaceOn : IsVectorSpaceOn scalars.toIsFieldOn (carrier S) (zero S) (add S) (neg S) (smul S)

namespace VectorSpaceGraph

/-- **Source:** Jech, Chapter 5, vector-space basis application of Zorn, p. 50.
**Statement:** A field and three correctly typed graphs satisfying the vector-space laws give a valid vector-space code.
**Proof:** The coordinate equations recover the given data and its laws.
**Formalization:** The encoded tuple retains the supplied graphs exactly. -/
theorem isVectorSpaceGraph_encode {F E z a n s : V} (hF : IsFieldGraph F)
    (ha : IsFunctionFrom a (prod E E) E) (hn : IsFunctionFrom n E E)
    (hs : IsFunctionFrom s (prod (FieldGraph.carrier F) E) E)
    (h : IsVectorSpaceOn hF.toIsFieldOn E z
      (fun x y => value a (kpair x y)) (value n) (fun c x => value s (kpair c x))) :
    IsVectorSpaceGraph (encode F E z a n s) where
  scalars := by simpa using hF
  exactCode := by simp
  add_isFunction := by simpa using ha
  neg_isFunction := by simpa using hn
  smul_isFunction := by simpa using hs
  toIsVectorSpaceOn := by
    unfold add neg smul
    simpa only [scalarField_encode, carrier_encode, zero_encode, addGraph_encode,
      negGraph_encode, smulGraph_encode] using h

/-- **Source:** Jech, Chapter 5, the internal operation graphs in the basis application, p. 50.
**Definition:** Encode existing vector operations by taking their function graphs on the declared carriers.
**Rationale:** This supplies a single tuple for operations formerly specified as assignments.
**Formalization:** It uses the same operation graphs provided by the vector-space laws. -/
noncomputable def ofOperations (F E z : V) (a : V → V → V) (n : V → V) (s : V → V → V) : V :=
  encode F E z (booleanBinaryGraph E a) (graph E n) (scalarActionGraph (FieldGraph.carrier F) E s)

section Operations

variable {F E z : V} {a : V → V → V} {n : V → V} {s : V → V → V}

/-- **Source:** Jech, Chapter 5, the internal operation graphs in the basis application, p. 50.
**Statement:** The coded addition of two vectors agrees with the original addition.
**Proof:** Evaluate the graph on their pair.
**Formalization:** The comparison applies on the declared square of the carrier. -/
theorem add_ofOperations {x y : V} (hx : x ∈ˢ E) (hy : y ∈ˢ E) :
    add (ofOperations F E z a n s) x y = a x y := by
  simpa only [add, ofOperations, addGraph_encode] using booleanBinaryGraph_value a hx hy

/-- **Source:** Jech, Chapter 5, the internal operation graphs in the basis application, p. 50.
**Statement:** The coded negation of a vector agrees with the original negation.
**Proof:** Evaluate the graph on the vector.
**Formalization:** The comparison applies on the declared vector carrier. -/
theorem neg_ofOperations {x : V} (hx : x ∈ˢ E) :
    neg (ofOperations F E z a n s) x = n x := by
  simpa only [neg, ofOperations, negGraph_encode] using value_graph_on E n hx

/-- **Source:** Jech, Chapter 5, the internal operation graphs in the basis application, p. 50.
**Statement:** The coded action of a scalar on a vector agrees with the original action.
**Proof:** Evaluate the graph on the scalar/vector pair and read its coordinates.
**Formalization:** The two input membership hypotheses refer to the two coded carriers. -/
theorem smul_ofOperations {c x : V} (hc : c ∈ˢ FieldGraph.carrier F) (hx : x ∈ˢ E) :
    smul (ofOperations F E z a n s) c x = s c x := by
  simp only [smul, ofOperations, smulGraph_encode, scalarActionGraph,
    value_graph_on _ _ (kpair_mem_prod.mpr ⟨hc, hx⟩), pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 5, the internal operation graphs in the basis application, p. 50.
**Statement:** A vector space over a coded field has a valid code with the same vector operations.
**Proof:** Type the restricted graphs by the vector-space closure laws and carry every identity through graph evaluation.
**Formalization:** The field code is retained and the three vector graphs are exactly those of the supplied operations. -/
theorem isVectorSpaceGraph_ofOperations (hF : IsFieldGraph F)
    (h : IsVectorSpaceOn hF.toIsFieldOn E z a n s) :
    IsVectorSpaceGraph (ofOperations F E z a n s) := by
  let S := ofOperations F E z a n s
  have hAdd {x y : V} (hx : x ∈ˢ E) (hy : y ∈ˢ E) : add S x y = a x y := add_ofOperations hx hy
  have hNeg {x : V} (hx : x ∈ˢ E) : neg S x = n x := neg_ofOperations hx
  have hSmul {c x : V} (hc : c ∈ˢ FieldGraph.carrier F) (hx : x ∈ˢ E) :
      smul S c x = s c x := smul_ofOperations hc hx
  have hLaws : IsVectorSpaceOn hF.toIsFieldOn E z (add S) (neg S) (smul S) := {
    zero_mem := h.zero_mem
    add_closed hx hy := by rw [hAdd hx hy]; exact h.add_closed hx hy
    neg_closed hx := by rw [hNeg hx]; exact h.neg_closed hx
    smul_closed hc hx := by rw [hSmul hc hx]; exact h.smul_closed hc hx
    add_assoc hx hy hy' := by
      rw [hAdd hx hy, hAdd (h.add_closed hx hy) hy', hAdd hy hy', hAdd hx (h.add_closed hy hy')]
      exact h.add_assoc hx hy hy'
    add_comm hx hy := by rw [hAdd hx hy, hAdd hy hx]; exact h.add_comm hx hy
    add_zero hx := by rw [hAdd hx h.zero_mem]; exact h.add_zero hx
    add_neg hx := by rw [hNeg hx, hAdd hx (h.neg_closed hx)]; exact h.add_neg hx
    one_smul hx := by rw [hSmul hF.one_mem hx]; exact h.one_smul hx
    mul_smul hc hd hx := by
      rw [hSmul (hF.mul_closed hc hd) hx, hSmul hd hx, hSmul hc (h.smul_closed hd hx)]
      exact h.mul_smul hc hd hx
    smul_add hc hx hy := by
      rw [hAdd hx hy, hSmul hc (h.add_closed hx hy), hSmul hc hx, hSmul hc hy,
        hAdd (h.smul_closed hc hx) (h.smul_closed hc hy)]
      exact h.smul_add hc hx hy
    add_smul hc hd hx := by
      rw [hSmul (hF.add_closed hc hd) hx, hSmul hc hx, hSmul hd hx,
        hAdd (h.smul_closed hc hx) (h.smul_closed hd hx)]
      exact h.add_smul hc hd hx
  }
  exact isVectorSpaceGraph_encode hF h.operationGraphs.1 h.operationGraphs.2.1 h.operationGraphs.2.2
    (by
      change IsVectorSpaceOn hF.toIsFieldOn E z
        (fun x y => add S x y) (fun x => neg S x) (fun c x => smul S c x) at hLaws
      simpa only [S, ofOperations, add, neg, smul, addGraph_encode, negGraph_encode,
        smulGraph_encode] using hLaws)

end Operations

/-- **Source:** Jech, Chapter 5, the internal operation graphs in the basis application, p. 50.
**Statement:** Encoding the evaluated operations of a valid code recovers that code.
**Proof:** The newly formed graphs have the same domains and every value agrees.
**Formalization:** Function extensionality gives equality of the operation graphs themselves. -/
theorem ofOperations_evaluated_eq {S : V} (hS : IsVectorSpaceGraph S) :
    ofOperations (scalarField S) (carrier S) (zero S) (add S) (neg S) (smul S) = S := by
  have h := hS.toIsVectorSpaceOn.operationGraphs
  have ha : booleanBinaryGraph (carrier S) (add S) = addGraph S := by
    apply function_ext h.1.1 hS.add_isFunction.1 (h.1.2.1.trans hS.add_isFunction.2.1.symm)
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp (h.1.2.1 ▸ hp)
    exact booleanBinaryGraph_value (add S) hx hy
  have hn : graph (carrier S) (neg S) = negGraph S := by
    apply function_ext h.2.1.1 hS.neg_isFunction.1 (h.2.1.2.1.trans hS.neg_isFunction.2.1.symm)
    intro x hx
    exact value_graph_on _ _ (h.2.1.2.1 ▸ hx)
  have hs : scalarActionGraph (FieldGraph.carrier (scalarField S)) (carrier S) (smul S) =
      smulGraph S := by
    apply function_ext h.2.2.1 hS.smul_isFunction.1 (h.2.2.2.1.trans hS.smul_isFunction.2.1.symm)
    intro p hp
    obtain ⟨a, ha, x, hx, rfl⟩ := mem_prod.mp (h.2.2.2.1 ▸ hp)
    rw [scalarActionGraph, value_graph_on _ _ (kpair_mem_prod.mpr ⟨ha, hx⟩),
      pairFirst_kpair, pairSecond_kpair]
    rfl
  rw [ofOperations, ha, hn, hs]
  exact hS.exactCode

end VectorSpaceGraph
end Jech.Chapter05
