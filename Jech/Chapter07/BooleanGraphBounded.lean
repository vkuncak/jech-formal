import Jech.Chapter02.BoundedGraphs
import Jech.Chapter07.BooleanGraphBridge

/-!
# Bounded Boolean operation graphs

Closure in a Boolean algebra supplies a codomain bound for each
operation graph. The graphs can therefore be constructed by Separation
from products of the input and output carriers. On each exact domain
they coincide with the graphs formed by Replacement.
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

namespace BooleanGraph

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Definition:** Encode Boolean operations by bounded Separation graphs.
**Rationale:** The carrier of the algebra supplies a bound for the values of
each operation.
**Formalization:** The binary graphs are separated from a product of three
carrier coordinates and the unary graph from the square of the carrier. -/
noncomputable def ofBoundedOperations (B z o : V) (j m : V → V → V) (n : V → V) : V :=
  encode B z o
    (boundedGraph (prod B B) B (fun p => j (pairFirst p) (pairSecond p)))
    (boundedGraph (prod B B) B (fun p => m (pairFirst p) (pairSecond p)))
    (boundedGraph B B n)

private theorem boundedBinary_eq {B : V} {op : V → V → V}
    (h : ∀ {x y}, x ∈ˢ B → y ∈ˢ B → op x y ∈ˢ B) :
    boundedGraph (prod B B) B (fun p => op (pairFirst p) (pairSecond p)) = booleanBinaryGraph B op := by
  apply boundedGraph_eq_graph
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
  simpa only [pairFirst_kpair, pairSecond_kpair] using h hx hy

/-- **Source:** Jech, Chapter 7, Definition 7.9, p. 78.
**Statement:** Boolean operation assignments yield the same code under both graph constructions.
**Proof:** Use carrier closure to identify each bounded graph with the corresponding
Replacement graph.
**Formalization:** This equality fixes the actual algebra operations at once. -/
theorem ofBoundedOperations_eq {B z o : V} {j m : V → V → V} {n : V → V}
    (hB : IsBooleanAlgebraOn B z o j m n) :
    ofBoundedOperations B z o j m n = ofOperations B z o j m n := by
  unfold ofBoundedOperations ofOperations
  rw [boundedBinary_eq hB.join_closed, boundedBinary_eq hB.meet_closed,
    boundedGraph_eq_graph (fun _ hx => hB.neg_closed hx)]

/-- **Source:** Jech, Chapter 7, Definition 7.9 and equation (7.9), p. 78.
**Statement:** The bounded encoding of a Boolean algebra is a valid code.
**Proof:** Identify the bounded graphs with the exact operation graphs of the
given algebra.
**Formalization:** The assembled code contains the original carrier and constants. -/
theorem isBooleanGraph_ofBoundedOperations {B z o : V} {j m : V → V → V} {n : V → V}
    (hB : IsBooleanAlgebraOn B z o j m n) : IsBooleanGraph (ofBoundedOperations B z o j m n) :=
  (ofBoundedOperations_eq hB).symm ▸ hB.toBooleanGraph

end BooleanGraph
end Jech.Chapter07
