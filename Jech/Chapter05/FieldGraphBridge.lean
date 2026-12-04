import Jech.Chapter05.FieldGraphs
import Jech.Chapter05.InternalFields

/-!
# Comparing field codes with the typed field view

A field code makes its carrier and operation graphs explicit. The typed view
takes a carrier member with its membership proof and evaluates the same graphs
for its operations. This view lets the existing algebra apply to the coded field.

Starting with a typed view, form the four operation graphs on its exact
carrier. Starting with a code and going through the typed view returns
the identical code. Field operations in the other direction agree on
all carrier members.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter07 Lean.Grind

universe u
variable {V : Type u} [SetTheory V]

namespace IsFieldGraph

variable {F : V} (hF : IsFieldGraph F)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** View the members of a field code as a typed field.
**Rationale:** On the actual carrier, its operations come from graph evaluation.
**Formalization:** This uses the previously proved adapter for the elementary field laws. -/
noncomputable def toInternalField : InternalField V := InternalField.ofIsFieldOn hF.toIsFieldOn

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The typed field view has the carrier specified by the code.
**Proof:** Carrier membership was used in forming the subtype.
**Formalization:** The carriers agree as sets. -/
@[simp] theorem toInternalField_carrier :
    hF.toInternalField.carrier = FieldGraph.carrier F := rfl

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The zero of the typed field is the code's zero.
**Proof:** The adapter takes the given zero for the numeral zero.
**Formalization:** This is equality of the underlying carrier members. -/
@[simp] theorem toInternalField_zero :
    (0 : hF.toInternalField.Point).val = FieldGraph.zero F := rfl

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The one of the typed field is the code's one.
**Proof:** The adapter proves that its numeral one is the chosen multiplicative unit.
**Formalization:** This is equality of the underlying carrier members. -/
@[simp] theorem toInternalField_one :
    (1 : hF.toInternalField.Point).val = FieldGraph.one F := by
  exact congrArg Subtype.val (FieldLaws.toField_one _)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Typed addition evaluates the addition graph.
**Proof:** The adapter applies the internal operation to the two underlying members.
**Formalization:** No comparison of off-carrier values is needed. -/
@[simp] theorem toInternalField_add (a b : hF.toInternalField.Point) :
    (a + b).val = FieldGraph.add F a.val b.val := rfl

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Typed multiplication evaluates the multiplication graph.
**Proof:** The adapter applies the internal operation to the two underlying members.
**Formalization:** The input pair is in the domain of the multiplication graph. -/
@[simp] theorem toInternalField_mul (a b : hF.toInternalField.Point) :
    (a * b).val = FieldGraph.mul F a.val b.val := rfl

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Typed negation evaluates the negation graph.
**Proof:** The adapter applies negation to the underlying member.
**Formalization:** The result is the same internal set. -/
@[simp] theorem toInternalField_neg (a : hF.toInternalField.Point) :
    (-a).val = FieldGraph.neg F a.val := rfl

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Typed reciprocal evaluates the reciprocal graph.
**Proof:** The adapter applies reciprocal to the underlying member.
**Formalization:** The equality also holds at the field's zero. -/
@[simp] theorem toInternalField_inv (a : hF.toInternalField.Point) :
    a⁻¹.val = FieldGraph.inv F a.val := rfl

end IsFieldGraph

namespace InternalField

variable (F : InternalField V)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** Form the code of a typed internal field from its carrier and operation graphs.
**Rationale:** The graphs retain exactly the operations on carrier members.
**Formalization:** The original zero and one are included as coordinates. -/
noncomputable def toFieldGraph : V :=
  FieldGraph.encode F.carrier (0 : F.Point).val (1 : F.Point).val
    (booleanBinaryGraph F.carrier F.add) (booleanBinaryGraph F.carrier F.mul)
    (graph F.carrier F.neg) (graph F.carrier F.inv)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The code preserves the carrier of the typed field.
**Proof:** The first projection reads the given carrier.
**Formalization:** This is an equality of sets. -/
@[simp] theorem toFieldGraph_carrier : FieldGraph.carrier F.toFieldGraph = F.carrier := by
  simp [toFieldGraph]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The code's zero is the zero of the typed field.
**Proof:** The tuple contains the original additive identity.
**Formalization:** Equality is on the underlying set of the point. -/
@[simp] theorem toFieldGraph_zero : FieldGraph.zero F.toFieldGraph = (0 : F.Point).val := by
  simp [toFieldGraph]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The code's one is the one of the typed field.
**Proof:** The tuple contains the original multiplicative identity.
**Formalization:** Equality is on the underlying set of the point. -/
@[simp] theorem toFieldGraph_one : FieldGraph.one F.toFieldGraph = (1 : F.Point).val := by
  simp [toFieldGraph]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The addition graph gives the typed field's addition on members.
**Proof:** Evaluate the graph at the ordered pair of the arguments.
**Formalization:** Carrier membership places the pair in the graph's domain. -/
theorem toFieldGraph_add {x y : V} (hx : x ∈ˢ F.carrier) (hy : y ∈ˢ F.carrier) :
    FieldGraph.add F.toFieldGraph x y = F.add x y := by
  simpa [FieldGraph.add, toFieldGraph] using booleanBinaryGraph_value F.add hx hy

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The multiplication graph gives the typed field's multiplication on members.
**Proof:** Evaluate the graph at the ordered pair of the arguments.
**Formalization:** Carrier membership places the pair in the graph's domain. -/
theorem toFieldGraph_mul {x y : V} (hx : x ∈ˢ F.carrier) (hy : y ∈ˢ F.carrier) :
    FieldGraph.mul F.toFieldGraph x y = F.mul x y := by
  simpa [FieldGraph.mul, toFieldGraph] using booleanBinaryGraph_value F.mul hx hy

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The negation graph gives the typed field's negation on members.
**Proof:** Evaluate the graph at the argument.
**Formalization:** The domain is the whole carrier. -/
theorem toFieldGraph_neg {x : V} (hx : x ∈ˢ F.carrier) :
    FieldGraph.neg F.toFieldGraph x = F.neg x := by
  simpa [FieldGraph.neg, toFieldGraph] using value_graph_on _ F.neg hx

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The reciprocal graph gives the typed field's reciprocal on members.
**Proof:** Evaluate the graph at the argument.
**Formalization:** The domain includes zero. -/
theorem toFieldGraph_inv {x : V} (hx : x ∈ˢ F.carrier) :
    FieldGraph.inv F.toFieldGraph x = F.inv x := by
  simpa [FieldGraph.inv, toFieldGraph] using value_graph_on _ F.inv hx

private theorem isFieldOn_of_onCarrier {K z o : V}
    {a m a' m' : V → V → V} {n i n' i' : V → V}
    (h : IsFieldOn K z o a m n i)
    (ha : ∀ {x y : V}, x ∈ˢ K → y ∈ˢ K → a' x y = a x y)
    (hm : ∀ {x y : V}, x ∈ˢ K → y ∈ˢ K → m' x y = m x y)
    (hn : ∀ {x : V}, x ∈ˢ K → n' x = n x)
    (hi : ∀ {x : V}, x ∈ˢ K → i' x = i x) :
    IsFieldOn K z o a' m' n' i' where
  zero_mem := h.zero_mem
  one_mem := h.one_mem
  zero_ne_one := h.zero_ne_one
  add_closed hx hy := by rw [ha hx hy]; exact h.add_closed hx hy
  mul_closed hx hy := by rw [hm hx hy]; exact h.mul_closed hx hy
  neg_closed hx := by rw [hn hx]; exact h.neg_closed hx
  inv_closed hx := by rw [hi hx]; exact h.inv_closed hx
  add_comm hx hy := by rw [ha hx hy, ha hy hx]; exact h.add_comm hx hy
  add_assoc hx hy hz := by
    rw [ha hx hy, ha hy hz, ha (h.add_closed hx hy) hz, ha hx (h.add_closed hy hz)]
    exact h.add_assoc hx hy hz
  add_zero hx := by rw [ha hx h.zero_mem]; exact h.add_zero hx
  zero_add hx := by rw [ha h.zero_mem hx]; exact h.zero_add hx
  add_neg hx := by rw [hn hx, ha hx (h.neg_closed hx)]; exact h.add_neg hx
  mul_comm hx hy := by rw [hm hx hy, hm hy hx]; exact h.mul_comm hx hy
  mul_assoc hx hy hz := by
    rw [hm hx hy, hm hy hz, hm (h.mul_closed hx hy) hz, hm hx (h.mul_closed hy hz)]
    exact h.mul_assoc hx hy hz
  mul_one hx := by rw [hm hx h.one_mem]; exact h.mul_one hx
  one_mul hx := by rw [hm h.one_mem hx]; exact h.one_mul hx
  mul_zero hx := by rw [hm hx h.zero_mem]; exact h.mul_zero hx
  zero_mul hx := by rw [hm h.zero_mem hx]; exact h.zero_mul hx
  mul_add hx hy hz := by
    rw [ha hy hz, hm hx (h.add_closed hy hz), hm hx hy, hm hx hz,
      ha (h.mul_closed hx hy) (h.mul_closed hx hz)]
    exact h.mul_add hx hy hz
  add_mul hx hy hz := by
    rw [ha hx hy, hm (h.add_closed hx hy) hz, hm hx hz, hm hy hz,
      ha (h.mul_closed hx hz) (h.mul_closed hy hz)]
    exact h.add_mul hx hy hz
  inv_zero := by rw [hi h.zero_mem]; exact h.inv_zero
  mul_inv_cancel hx hnz := by
    rw [hi hx, hm hx (h.inv_closed hx)]
    exact h.mul_inv_cancel hx hnz

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The code built from a typed internal field satisfies the graph field laws.
**Proof:** Each graph is a total function on its indicated domain and agrees there
with the original field operation, which already satisfies the field laws.
**Formalization:** The original carrier and both constants are retained. -/
theorem toFieldGraph_isFieldGraph : IsFieldGraph F.toFieldGraph := by
  obtain ⟨ha, hm, hn, hi⟩ := F.isFieldOn.operationGraphs
  apply FieldGraph.isFieldGraph_encode _ ha hm hn hi
  exact isFieldOn_of_onCarrier F.isFieldOn (fun hx hy => booleanBinaryGraph_value F.add hx hy)
    (fun hx hy => booleanBinaryGraph_value F.mul hx hy)
    (fun hx => value_graph_on _ _ hx) (fun hx => value_graph_on _ _ hx)

end InternalField

namespace IsFieldGraph

variable {F : V}

private theorem sameBinaryGraph {K g : V} {op : V → V → V}
    (hg : IsFunctionFrom g (prod K K) K)
    (h : ∀ x y, x ∈ˢ K → y ∈ˢ K → op x y = value g (kpair x y)) :
    booleanBinaryGraph K op = g := by
  apply function_ext (graph_isFunction _ _) hg.1 ((dom_graph _ _).trans hg.2.1.symm)
  intro p hp
  change p ∈ˢ dom (graph (prod K K) (fun q => op (pairFirst q) (pairSecond q))) at hp
  rw [dom_graph] at hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
  exact (booleanBinaryGraph_value op hx hy).trans (h x y hx hy)

private theorem sameUnaryGraph {K g : V} {op : V → V}
    (hg : IsFunctionFrom g K K) (h : ∀ x, x ∈ˢ K → op x = value g x) :
    graph K op = g := by
  apply function_ext (graph_isFunction _ _) hg.1 ((dom_graph _ _).trans hg.2.1.symm)
  intro x hx
  rw [dom_graph] at hx
  exact (value_graph_on _ _ hx).trans (h x hx)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Encoding the typed field read from a field code recovers the original code.
**Proof:** The carrier and constants are unchanged. Each operation graph has the original
domain and the original values there, so function extensionality yields equality of graphs.
**Formalization:** Equality is of the full internal set encoding. -/
@[simp] theorem toInternalField_toFieldGraph (hF : IsFieldGraph F) :
    hF.toInternalField.toFieldGraph = F := by
  let G := hF.toInternalField
  have ha : booleanBinaryGraph (FieldGraph.carrier F) G.add = FieldGraph.addGraph F := by
    apply sameBinaryGraph hF.add_isFunction
    intro x y hx hy
    unfold InternalField.add
    rw [G.point_of_mem hx, G.point_of_mem hy]
    exact hF.toInternalField_add _ _
  have hm : booleanBinaryGraph (FieldGraph.carrier F) G.mul = FieldGraph.mulGraph F := by
    apply sameBinaryGraph hF.mul_isFunction
    intro x y hx hy
    unfold InternalField.mul
    rw [G.point_of_mem hx, G.point_of_mem hy]
    exact hF.toInternalField_mul _ _
  have hn : graph (FieldGraph.carrier F) G.neg = FieldGraph.negGraph F := by
    apply sameUnaryGraph hF.neg_isFunction
    intro x hx
    unfold InternalField.neg
    rw [G.point_of_mem hx]
    exact hF.toInternalField_neg _
  have hi : graph (FieldGraph.carrier F) G.inv = FieldGraph.invGraph F := by
    apply sameUnaryGraph hF.inv_isFunction
    intro x hx
    unfold InternalField.inv
    rw [G.point_of_mem hx]
    exact hF.toInternalField_inv _
  unfold InternalField.toFieldGraph
  change FieldGraph.encode (FieldGraph.carrier F) (0 : G.Point).val (1 : G.Point).val
    (booleanBinaryGraph (FieldGraph.carrier F) G.add) (booleanBinaryGraph (FieldGraph.carrier F) G.mul)
    (graph (FieldGraph.carrier F) G.neg) (graph (FieldGraph.carrier F) G.inv) = F
  rw [ha, hm, hn, hi]
  exact (congrArg (fun o => FieldGraph.encode (FieldGraph.carrier F) (FieldGraph.zero F) o
    (FieldGraph.addGraph F) (FieldGraph.mulGraph F) (FieldGraph.negGraph F) (FieldGraph.invGraph F))
      hF.toInternalField_one).trans hF.exactCode

end IsFieldGraph
end Jech.Chapter05
