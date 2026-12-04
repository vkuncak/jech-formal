import Jech.Chapter07.BooleanGraphs

/-!
# Comparing Boolean operation presentations

A carrier-closed operation determines an internal graph on that carrier.
The comparison identifies its values on the exact domain. Starting
with a valid Boolean algebra code, this construction recovers all
three original graphs, so it also recovers the entire code.
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

namespace BooleanGraph

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Definition:** Encode operations given on a carrier using their restricted graphs.
**Rationale:** This provides a comparison to the earlier Boolean-algebra presentation.
**Formalization:** Replacement uses the carrier square for join and meet, and
the carrier for complement. -/
noncomputable def ofOperations (B z o : V) (j m : V → V → V) (n : V → V) : V :=
  encode B z o (booleanBinaryGraph B j) (booleanBinaryGraph B m) (graph B n)

variable {B z o : V} {j m : V → V → V} {n : V → V}

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Statement:** Encoding operations preserves the carrier.
**Proof:** Read the first coordinate of the constructed tuple.
**Formalization:** The carrier equality holds independently of the operations. -/
@[simp] theorem carrier_ofOperations : carrier (ofOperations B z o j m n) = B := by
  simp [ofOperations]

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Statement:** Encoding operations retains their designated zero.
**Proof:** Read the second coordinate of the tuple.
**Formalization:** This is an equality of internal sets. -/
@[simp] theorem zero_ofOperations : zero (ofOperations B z o j m n) = z := by
  simp [ofOperations]

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Statement:** Encoding operations retains their designated unit.
**Proof:** Read the third coordinate of the tuple.
**Formalization:** This is an equality of internal sets. -/
@[simp] theorem one_ofOperations : one (ofOperations B z o j m n) = o := by
  simp [ofOperations]

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Statement:** Graph join agrees with the original join on carrier members.
**Proof:** Evaluate the restricted binary graph at the input pair.
**Formalization:** The comparison concerns the graph's actual domain. -/
theorem join_ofOperations {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    join (ofOperations B z o j m n) x y = j x y := by
  simpa [join, ofOperations] using booleanBinaryGraph_value j hx hy

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Statement:** Graph meet agrees with the original meet on carrier members.
**Proof:** Evaluate the restricted binary graph at the input pair.
**Formalization:** The comparison concerns the graph's actual domain. -/
theorem meet_ofOperations {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    meet (ofOperations B z o j m n) x y = m x y := by
  simpa [meet, ofOperations] using booleanBinaryGraph_value m hx hy

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Statement:** Graph complement agrees with the original complement on the carrier.
**Proof:** The graph evaluates to the given operation on its source set.
**Formalization:** The exact domain allows evaluating at each carrier member. -/
theorem neg_ofOperations {x : V} (hx : x ∈ˢ B) :
    neg (ofOperations B z o j m n) x = n x := by
  simpa [neg, ofOperations] using value_graph_on B n hx

end BooleanGraph

/-- **Source:** Jech, Chapter 7, Definition 7.9 and equation (7.9), p. 78.
**Statement:** Operations that agree on the carrier satisfy the same Boolean laws.
**Proof:** Rewrite the operations from the inside out using closure at each step.
**Formalization:** This allows replacing operation assignments by exact graph evaluations. -/
theorem IsBooleanAlgebraOn.congr_operations {B z o : V}
    {j m j' m' : V → V → V} {n n' : V → V}
    (h : IsBooleanAlgebraOn B z o j m n)
    (hj : ∀ {x y : V}, x ∈ˢ B → y ∈ˢ B → j' x y = j x y)
    (hm : ∀ {x y : V}, x ∈ˢ B → y ∈ˢ B → m' x y = m x y)
    (hn : ∀ {x : V}, x ∈ˢ B → n' x = n x) : IsBooleanAlgebraOn B z o j' m' n' where
  zero_mem := h.zero_mem
  one_mem := h.one_mem
  zero_ne_one := h.zero_ne_one
  join_closed hx hy := hj hx hy ▸ h.join_closed hx hy
  meet_closed hx hy := hm hx hy ▸ h.meet_closed hx hy
  neg_closed hx := hn hx ▸ h.neg_closed hx
  join_comm hx hy := by
    rw [hj hx hy, hj hy hx, h.join_comm hx hy]
  meet_comm hx hy := by
    rw [hm hx hy, hm hy hx, h.meet_comm hx hy]
  join_assoc hx hy hz := by
    rw [hj hx hy, hj hy hz, hj (h.join_closed hx hy) hz, hj hx (h.join_closed hy hz),
      h.join_assoc hx hy hz]
  meet_assoc hx hy hz := by
    rw [hm hx hy, hm hy hz, hm (h.meet_closed hx hy) hz, hm hx (h.meet_closed hy hz),
      h.meet_assoc hx hy hz]
  meet_join_distrib hx hy hz := by
    rw [hj hy hz, hm hx hy, hm hx hz, hm hx (h.join_closed hy hz),
      hj (h.meet_closed hx hy) (h.meet_closed hx hz), h.meet_join_distrib hx hy hz]
  join_meet_distrib hx hy hz := by
    rw [hm hy hz, hj hx hy, hj hx hz, hj hx (h.meet_closed hy hz),
      hm (h.join_closed hx hy) (h.join_closed hx hz), h.join_meet_distrib hx hy hz]
  meet_join_absorb hx hy := by
    rw [hj hx hy, hm hx (h.join_closed hx hy), h.meet_join_absorb hx hy]
  join_meet_absorb hx hy := by
    rw [hm hx hy, hj hx (h.meet_closed hx hy), h.join_meet_absorb hx hy]
  join_neg hx := by
    rw [hn hx, hj hx (h.neg_closed hx), h.join_neg hx]
  meet_neg hx := by
    rw [hn hx, hm hx (h.neg_closed hx), h.meet_neg hx]

/-- **Source:** Jech, Chapter 7, Definition 7.9 and equation (7.9), p. 78.
**Statement:** Encoding the operations of a Boolean algebra gives a valid code.
**Proof:** Use the exact operation graphs already constructed for the algebra
and transfer the laws by agreement on carrier members.
**Formalization:** The operation encoding retains the original carrier and constants. -/
theorem IsBooleanAlgebraOn.toBooleanGraph {B z o : V} {j m : V → V → V} {n : V → V}
    (h : IsBooleanAlgebraOn B z o j m n) : IsBooleanGraph (BooleanGraph.ofOperations B z o j m n) := by
  obtain ⟨hj, hm, hn⟩ := h.operationGraphs
  apply BooleanGraph.isBooleanGraph_encode _ hj hm hn
  exact h.congr_operations (booleanBinaryGraph_value j)
    (booleanBinaryGraph_value m) (value_graph_on B n)

private theorem binaryGraph_of_values {B g : V} (hg : IsFunctionFrom g (prod B B) B) :
    booleanBinaryGraph B (fun x y => value g (kpair x y)) = g := by
  apply function_ext (graph_isFunction _ _) hg.1 ((dom_graph _ _).trans hg.2.1.symm)
  intro p hp
  change p ∈ˢ dom (graph (prod B B) _) at hp
  rw [dom_graph] at hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
  exact booleanBinaryGraph_value (fun x y => value g (kpair x y)) hx hy

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Statement:** Encoding the evaluated operations of a valid code recovers that code.
**Proof:** Each reconstructed graph has the original domain and agrees there
with the original graph. Function extensionality identifies the coordinates.
**Formalization:** The round trip proves equality of the internal tuples. -/
theorem IsBooleanGraph.ofOperations_eq {B : V} (h : IsBooleanGraph B) :
    BooleanGraph.ofOperations (BooleanGraph.carrier B) (BooleanGraph.zero B) (BooleanGraph.one B)
      (BooleanGraph.join B) (BooleanGraph.meet B) (BooleanGraph.neg B) = B := by
  have hn : graph (BooleanGraph.carrier B) (BooleanGraph.neg B) = BooleanGraph.negGraph B := by
    apply function_ext (graph_isFunction _ _) h.neg_isFunction.1
      ((dom_graph _ _).trans h.neg_isFunction.2.1.symm)
    intro x hx
    rw [dom_graph] at hx
    exact value_graph_on _ _ hx
  unfold BooleanGraph.ofOperations BooleanGraph.join BooleanGraph.meet
  rw [binaryGraph_of_values h.join_isFunction, binaryGraph_of_values h.meet_isFunction, hn]
  exact h.exactCode

/-- **Source:** Jech, Chapter 7, the set algebra example following (7.9), p. 78.
**Definition:** The Boolean graph code of an algebra of subsets.
**Rationale:** Set union, intersection and relative complement give the operations.
**Formalization:** The constants are the empty set and the entire underlying set. -/
noncomputable def BooleanGraph.ofSetAlgebra (A S : V) : V :=
  BooleanGraph.ofOperations A empty S binUnion inter (diff S)

/-- **Source:** Jech, Chapter 7, the set algebra example following (7.9), p. 78.
**Statement:** A set algebra on a nonempty underlying set gives a valid Boolean graph code.
**Proof:** Apply the Boolean laws for set algebras and encode their operations.
**Formalization:** The original set algebra is the carrier. -/
theorem BooleanGraph.isBooleanGraph_ofSetAlgebra {A S : V}
    (hA : IsSetAlgebra A S) (hS : S ≠ empty) : IsBooleanGraph (BooleanGraph.ofSetAlgebra A S) :=
  (setAlgebra_isBoolean hA hS).toBooleanGraph

end Jech.Chapter07
