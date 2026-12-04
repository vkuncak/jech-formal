import Jech.Chapter04.RealOrdinalCutsBridge
import Jech.Chapter04.RealOrdinalReciprocalLaws
import Jech.Chapter04.RealMultiplication

/-!
# Comparison of products and reciprocals of real cuts

The ordinal rational carrier equals the earlier rational carrier, and
its order, products and reciprocals agree on that carrier. The two
positive cut formulas therefore select the same lower sets. The
signed formulas make the same sign decisions and preserve this
agreement. The ordered-field laws also follow from the ordinal cut arithmetic.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem ordinal_code_mem (p : Rat) : (rationalCode p : V) ∈ˢ rationalOrdinalSet := by
  rw [rationalOrdinalSet_eq_rationalSet]
  exact rationalCode_mem p

private theorem ordinal_code_lt_iff (p q : Rat) :
    RationalOrdinalLT (rationalCode p : V) (rationalCode q) ↔ p < q :=
  (rationalOrdinalLT_iff (rationalCode_mem p) (rationalCode_mem q)).trans (rationalCode_lt_iff p q)

/-- **Source:** Jech, Chapter 4, positive multiplication of cuts, pp. 37–39.
**Statement:** The ordinal rational positive product equals the existing positive product.
**Proof:** Translate rational witnesses in both directions using the carrier, order and
multiplication comparisons.
**Formalization:** Extensionality identifies the complete lower sets. -/
theorem realOrdinalPosMul_eq (x y : V) : realOrdinalPosMul x y = realPosMul x y := by
  apply ext
  intro q
  constructor
  · intro hq
    obtain ⟨hqR, hp⟩ := mem_realOrdinalPosMul.mp hq
    rw [rationalOrdinalSet_eq_rationalSet] at hqR
    obtain ⟨r, rfl⟩ := mem_rationalSet.mp hqR
    apply mem_realPosMul.mpr
    rcases hp with hn | ⟨a, b, ha, hb, hap, hax, hbp, hby, hr⟩
    · exact Or.inl ((ordinal_code_lt_iff r 0).mp hn)
    · rw [rationalOrdinalSet_eq_rationalSet] at ha hb
      obtain ⟨a, rfl⟩ := mem_rationalSet.mp ha
      obtain ⟨b, rfl⟩ := mem_rationalSet.mp hb
      rw [rationalOrdinalMul_code] at hr
      exact Or.inr ⟨a, b, (ordinal_code_lt_iff 0 a).mp hap, hax,
        (ordinal_code_lt_iff 0 b).mp hbp, hby, (ordinal_code_lt_iff r (a * b)).mp hr⟩
  · intro hq
    have hqR : q ∈ˢ (rationalSet : V) := (mem_sep.mp hq).1
    obtain ⟨r, rfl⟩ := mem_rationalSet.mp hqR
    apply mem_realOrdinalPosMul.mpr
    refine ⟨ordinal_code_mem r, ?_⟩
    rcases mem_realPosMul.mp hq with hn | ⟨a, b, hap, hax, hbp, hby, hr⟩
    · exact Or.inl ((ordinal_code_lt_iff r 0).mpr hn)
    · refine Or.inr ⟨rationalCode a, rationalCode b, ordinal_code_mem a, ordinal_code_mem b,
        (ordinal_code_lt_iff 0 a).mpr hap, hax, (ordinal_code_lt_iff 0 b).mpr hbp, hby, ?_⟩
      rw [rationalOrdinalMul_code]
      exact (ordinal_code_lt_iff r (a * b)).mpr hr

/-- **Source:** Jech, Chapter 4, signed scaling of cuts, pp. 37–39.
**Statement:** Ordinal rational signed scaling gives the earlier scaling cut.
**Proof:** Both inclusion tests see the same zero cut, and positive products
and negatives agree in the two constructions.
**Formalization:** The comparison applies to every pair of input sets. -/
theorem realOrdinalScale_eq (x y : V) : realOrdinalScale x y = realScale x y := by
  classical
  simp only [realOrdinalScale, realScale, realOrdinalZero_eq, realOrdinalPosMul_eq, realOrdinalNeg_eq]

/-- **Source:** Jech, Chapter 4, multiplication of real cuts, pp. 37–39.
**Statement:** The ordinal rational signed product equals the earlier product of real cuts.
**Proof:** The sign branches coincide because their zero cuts coincide, and
both scaling and negation agree.
**Formalization:** Equality holds for the entire output cut on each input pair. -/
theorem realOrdinalMul_eq (x y : V) : realOrdinalMul x y = realMul x y := by
  classical
  simp only [realOrdinalMul, realMul, realOrdinalZero_eq, realOrdinalScale_eq, realOrdinalNeg_eq]

/-- **Source:** Jech, Chapter 4, positive reciprocal of a cut, pp. 37–39.
**Statement:** The ordinal rational positive reciprocal equals the earlier positive reciprocal.
**Proof:** Translate the excluded positive rational bounds using the carrier,
order and reciprocal comparisons.
**Formalization:** Each membership test selects the same points of the common rational carrier. -/
theorem realOrdinalPosInv_eq (x : V) : realOrdinalPosInv x = realPosInv x := by
  apply ext
  intro q
  constructor
  · intro hq
    obtain ⟨hqR, hp⟩ := mem_realOrdinalPosInv.mp hq
    rw [rationalOrdinalSet_eq_rationalSet] at hqR
    obtain ⟨r, rfl⟩ := mem_rationalSet.mp hqR
    apply mem_realPosInv.mpr
    rcases hp with hn | ⟨a, ha, hap, hax, hr⟩
    · exact Or.inl ((ordinal_code_lt_iff r 0).mp hn)
    · rw [rationalOrdinalSet_eq_rationalSet] at ha
      obtain ⟨a, rfl⟩ := mem_rationalSet.mp ha
      rw [rationalOrdinalInv_code] at hr
      exact Or.inr ⟨a, (ordinal_code_lt_iff 0 a).mp hap, hax, (ordinal_code_lt_iff r a⁻¹).mp hr⟩
  · intro hq
    have hqR : q ∈ˢ (rationalSet : V) := (mem_sep.mp hq).1
    obtain ⟨r, rfl⟩ := mem_rationalSet.mp hqR
    apply mem_realOrdinalPosInv.mpr
    refine ⟨ordinal_code_mem r, ?_⟩
    rcases mem_realPosInv.mp hq with hn | ⟨a, hap, hax, hr⟩
    · exact Or.inl ((ordinal_code_lt_iff r 0).mpr hn)
    · refine Or.inr ⟨rationalCode a, ordinal_code_mem a, (ordinal_code_lt_iff 0 a).mpr hap, hax, ?_⟩
      rw [rationalOrdinalInv_code]
      exact (ordinal_code_lt_iff r a⁻¹).mpr hr

/-- **Source:** Jech, Chapter 4, total reciprocal of real cuts, pp. 37–39.
**Statement:** The ordinal rational reciprocal equals the earlier reciprocal.
**Proof:** Proper inclusion chooses the same sign branches and the positive
reciprocal and negation agree.
**Formalization:** The equality retains the zero reciprocal convention. -/
theorem realOrdinalInv_eq (x : V) : realOrdinalInv x = realInv x := by
  classical
  simp only [realOrdinalInv, realInv, realOrdinalZero_eq, RealLT, realOrdinalPosInv_eq, realOrdinalNeg_eq]
  by_cases hpos : CutLT realZero x <;> by_cases hneg : CutLT x realZero <;> simp [hpos, hneg]

/-- **Source:** Jech, Chapter 4, real division, pp. 37–39.
**Statement:** The ordinal rational quotient equals the earlier real quotient.
**Proof:** Apply the equality of product cuts and reciprocal cuts.
**Formalization:** Division agrees as an operation on the existing cut carrier. -/
theorem realOrdinalDiv_eq (x y : V) : realOrdinalDiv x y = realDiv x y := by
  rw [realOrdinalDiv, realDiv, realOrdinalMul_eq, realOrdinalInv_eq]

/-- **Source:** Jech, Chapter 4, real ordered-field axioms, pp. 37–39.
**Statement:** The ordinal rational Dedekind cuts form an ordered field under their cut operations.
**Proof:** Assemble the additive group laws, signed product identities, reciprocal cancellation,
and order laws for proper inclusion.
**Formalization:** Every field operation is defined on cuts of the ordinal rational carrier. -/
theorem realOrdinal_orderedField :
    IsOrderedFieldOn CutLT (realOrdinalSet : V) realOrdinalZero realOrdinalOne
      realOrdinalAdd realOrdinalMul realOrdinalNeg realOrdinalInv where
  toIsLinearOrderOn := realOrdinalSet_complete.toIsLinearOrderOn
  zero_mem := realOrdinalZero_mem
  one_mem := realOrdinalOne_mem
  add_closed := realOrdinalAdd_mem
  mul_closed := realOrdinalMul_mem_realOrdinalSet
  neg_closed := realOrdinalNeg_mem
  inv_closed := realOrdinalInv_mem
  add_assoc _ _ _ := realOrdinalAdd_assoc _ _ _
  add_comm _ _ := realOrdinalAdd_comm _ _
  add_zero := realOrdinalAdd_zero
  neg_add_cancel := realOrdinalNeg_add_cancel
  mul_assoc := realOrdinalMul_assoc
  mul_comm := realOrdinalMul_comm
  mul_one := realOrdinalMul_one
  mul_add := realOrdinalMul_add
  inv_zero := realOrdinalInv_zero
  mul_inv_cancel := realOrdinalMul_inv_cancel
  zero_lt_one := realOrdinalZero_lt_one
  add_lt_add_left := realOrdinalAdd_lt_add_left
  mul_pos := realOrdinalMul_pos

/-- **Source:** Jech, Chapter 4, real multiplication, pp. 37–39.
**Statement:** The positive product of two real cuts is a real cut.
**Proof:** Identify the positive product with the established cut and apply its closure theorem.
**Formalization:** Both inputs and the output lie in the ordinal rational real carrier. -/
theorem realOrdinalPosMul_mem {x y : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hy : y ∈ˢ (realOrdinalSet : V)) : realOrdinalPosMul x y ∈ˢ (realOrdinalSet : V) := by
  rw [realOrdinalSet_eq_realSet] at hx hy ⊢
  rw [realOrdinalPosMul_eq]
  exact realPosMul_mem_realSet hx hy

/-- **Source:** Jech, Chapter 4, real reciprocal, pp. 37–39.
**Statement:** The positive reciprocal of a strictly positive real cut is a real cut.
**Proof:** The carrier, zero cut and positive reciprocal agree with the existing ones.
**Formalization:** Strict positivity supplies the premise needed for boundedness. -/
theorem realOrdinalPosInv_mem {x : V} (hx : x ∈ˢ (realOrdinalSet : V))
    (hp : CutLT realOrdinalZero x) : realOrdinalPosInv x ∈ˢ (realOrdinalSet : V) := by
  rw [realOrdinalSet_eq_realSet] at hx ⊢
  rw [realOrdinalZero_eq] at hp
  rw [realOrdinalPosInv_eq]
  exact realPosInv_mem_realSet hx hp

/-- **Source:** Jech, Chapter 4, internal multiplication in the real field, pp. 37–39.
**Statement:** The bounded ordinal rational multiplication graph is the earlier multiplication graph.
**Proof:** Products agree on the real carrier and stay in it, so the bounded
graph agrees with the Replacement graph.
**Formalization:** Equality is of the actual internal functions on ordered pairs. -/
theorem realOrdinalMulGraph_eq :
    (realOrdinalMulGraph : V) =
      graph (prod realSet realSet) (fun p => realMul (pairFirst p) (pairSecond p)) := by
  unfold realOrdinalMulGraph
  rw [realOrdinalSet_eq_realSet]
  simp only [realOrdinalMul_eq]
  apply boundedGraph_eq_graph
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
  rw [pairFirst_kpair, pairSecond_kpair]
  exact realMul_mem_realSet hx hy

/-- **Source:** Jech, Chapter 4, internal reciprocal in the real field, pp. 37–39.
**Statement:** The bounded ordinal rational reciprocal graph equals the earlier reciprocal graph.
**Proof:** The reciprocal cuts agree and belong to the common real carrier.
**Formalization:** Both constructions give the same internal function. -/
theorem realOrdinalInvGraph_eq : (realOrdinalInvGraph : V) = graph realSet realInv := by
  unfold realOrdinalInvGraph
  rw [realOrdinalSet_eq_realSet]
  have hinv : (realOrdinalInv : V → V) = realInv := funext realOrdinalInv_eq
  rw [hinv]
  exact boundedGraph_eq_graph (fun _ hx => realInv_mem_realSet hx)

/-- **Source:** Jech, Chapter 4, internal multiplication in the real field, pp. 37–39.
**Statement:** The bounded multiplication graph is an exact function on the real square.
**Proof:** Use equality of the real carriers and of the multiplication graphs.
**Formalization:** This supplies the exact domain and codomain bound needed to use the graph. -/
theorem realOrdinalMulGraph_isFunctionFrom : IsFunctionFrom (realOrdinalMulGraph : V)
    (prod realOrdinalSet realOrdinalSet) realOrdinalSet := by
  rw [realOrdinalSet_eq_realSet, realOrdinalMulGraph_eq]
  exact realMul_graph

/-- **Source:** Jech, Chapter 4, internal reciprocal in the real field, pp. 37–39.
**Statement:** The bounded reciprocal graph is an exact function on the real carrier.
**Proof:** Use equality of the real carriers and of the reciprocal graphs.
**Formalization:** The graph includes the totalized zero case. -/
theorem realOrdinalInvGraph_isFunctionFrom : IsFunctionFrom (realOrdinalInvGraph : V) realOrdinalSet realOrdinalSet := by
  rw [realOrdinalSet_eq_realSet, realOrdinalInvGraph_eq]
  exact realInv_graph

end Jech.Chapter04
