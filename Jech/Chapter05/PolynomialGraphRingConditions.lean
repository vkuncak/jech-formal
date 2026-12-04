import Jech.Chapter05.FieldGraphAdjoinRoot

/-!
# The polynomial operation graphs form a ring

The polynomial arithmetic is already defined on the normalized graph
carrier. Evaluating the addition, multiplication and inverse graphs
recovers that arithmetic on every input in their specified domains.
-/

namespace Jech.Chapter05.FieldGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private theorem ringLaws_of_agreement {A z one : V} {add mul add' mul' : V → V → V}
    {neg neg' : V → V} (h : IsCommutativeRingOn A z one add mul neg)
    (ha : ∀ {x y}, x ∈ˢ A → y ∈ˢ A → add' x y = add x y)
    (hm : ∀ {x y}, x ∈ˢ A → y ∈ˢ A → mul' x y = mul x y)
    (hn : ∀ {x}, x ∈ˢ A → neg' x = neg x) : IsCommutativeRingOn A z one add' mul' neg' where
  zero_mem := h.zero_mem
  one_mem := h.one_mem
  zero_ne_one := h.zero_ne_one
  add_closed hx hy := by rw [ha hx hy]; exact h.add_closed hx hy
  mul_closed hx hy := by rw [hm hx hy]; exact h.mul_closed hx hy
  neg_closed hx := by rw [hn hx]; exact h.neg_closed hx
  add_comm hx hy := by rw [ha hx hy, ha hy hx]; exact h.add_comm hx hy
  add_assoc hx hy hz := by
    rw [ha hx hy, ha (h.add_closed hx hy) hz, ha hy hz, ha hx (h.add_closed hy hz)]
    exact h.add_assoc hx hy hz
  add_zero hx := by rw [ha hx h.zero_mem]; exact h.add_zero hx
  zero_add hx := by rw [ha h.zero_mem hx]; exact h.zero_add hx
  add_neg hx := by rw [hn hx, ha hx (h.neg_closed hx)]; exact h.add_neg hx
  mul_comm hx hy := by rw [hm hx hy, hm hy hx]; exact h.mul_comm hx hy
  mul_assoc hx hy hz := by
    rw [hm hx hy, hm (h.mul_closed hx hy) hz, hm hy hz, hm hx (h.mul_closed hy hz)]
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

/-- **Source:** Jech, Chapter 5, polynomial quotient construction, p. 50.
**Statement:** The normalized polynomial carrier and its exact operation
graphs satisfy the ring hypotheses used for the principal quotient.
**Proof:** The graphs have the full polynomial carrier as their input
bound and evaluate there to the operations of the proved commutative ring.
**Formalization:** The ring hypotheses are expressed using the evaluations
of the internal operation graphs. -/
theorem polynomialRingConditions {F : V} (hF : IsFieldGraph F) :
    PrincipalGraph.RingConditions (polynomialCarrier F) empty (polynomialOne F)
      (polynomialAddGraph F) (polynomialMulGraph F) (polynomialNegGraph F) where
  laws := ringLaws_of_agreement (polynomialRing_laws hF)
    polynomialAddGraph_value polynomialMulGraph_value polynomialNegGraph_value
  add_isFunction := by
    apply graph_isFunctionFrom
    intro q hq
    obtain ⟨p, hp, s, hs, rfl⟩ := mem_prod.mp hq
    rw [pairFirst_kpair, pairSecond_kpair]
    exact (polynomialRing_laws hF).add_closed hp hs
  mul_isFunction := by
    apply graph_isFunctionFrom
    intro q hq
    obtain ⟨p, hp, s, hs, rfl⟩ := mem_prod.mp hq
    rw [pairFirst_kpair, pairSecond_kpair]
    exact (polynomialRing_laws hF).mul_closed hp hs
  neg_isFunction := by
    apply graph_isFunctionFrom
    intro p hp
    exact (polynomialRing_laws hF).neg_closed hp

end Jech.Chapter05.FieldGraph
