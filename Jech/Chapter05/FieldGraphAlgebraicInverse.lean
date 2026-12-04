import Jech.Chapter05.FieldGraphAlgebraicity
import Jech.Chapter05.PolynomialGraphMinimal

/-!
# Inverses of algebraic elements

A subset of an extension field that contains the base and is closed
under addition and multiplication also contains the reciprocal of
each of its algebraic elements. The least-length equation for a
nonzero element has nonzero constant coefficient. Its tail gives an
explicit expression for the reciprocal.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, algebraic extensions, p. 50.
**Statement:** A subset containing the base image and closed under addition
and multiplication contains the value of every base polynomial at each of
its elements.
**Proof:** Induct on the normalized graph by its constant-tail decomposition.
**Formalization:** All values use the given embedding and internal evaluation. -/
theorem polynomialGraphEvaluate_mem_of_subring {K F e W x p : V}
    (hK : IsFieldGraph K) (hF : IsFieldGraph F) (he : IsFieldGraphEmbedding K F e)
    (hW : W ⊆ˢ FieldGraph.carrier F)
    (hbase : ∀ a, a ∈ˢ FieldGraph.carrier K → value e a ∈ˢ W)
    (hadd : ∀ {a b}, a ∈ˢ W → b ∈ˢ W → FieldGraph.add F a b ∈ˢ W)
    (hmul : ∀ {a b}, a ∈ˢ W → b ∈ˢ W → FieldGraph.mul F a b ∈ˢ W)
    (hx : x ∈ˢ W) (hp : IsPolynomialCode (FieldGraph.carrier K) (FieldGraph.zero K) p) :
    polynomialGraphEvaluate F e x p ∈ˢ W := by
  have hxF := hW x hx
  apply FieldGraph.polynomial_induction hK (fun q => polynomialGraphEvaluate F e x q ∈ˢ W) _ _ hp
  · rw [polynomialGraphEvaluate_zero hF he hxF, ← he.map_zero]
    exact hbase _ hK.zero_mem
  · intro a t ha ht ih
    have hc : IsPolynomialCode (FieldGraph.carrier K) (FieldGraph.zero K)
        (polynomialGraphConstant (FieldGraph.carrier K) (FieldGraph.zero K) a) :=
      polynomialGraphConstant_isPolynomialCode ha
    have hs := polynomialGraphMulVariable_isPolynomialCode hK.zero_mem ht
    rw [polynomialGraphEvaluate_add hK hF he hxF hc hs,
      polynomialGraphEvaluate_constant hK hF he hxF ha,
      polynomialGraphEvaluate_mulVariable hK hF he hxF ht]
    exact hadd (hbase a ha) (hmul hx ih)

private theorem fieldAdd_left_cancel {F a b c : V} (hF : IsFieldGraph F)
    (ha : a ∈ˢ FieldGraph.carrier F) (hb : b ∈ˢ FieldGraph.carrier F)
    (hc : c ∈ˢ FieldGraph.carrier F)
    (heq : FieldGraph.add F a b = FieldGraph.add F a c) : b = c := by
  have hn := hF.neg_closed ha
  have hneg := (hF.add_comm hn ha).trans (hF.add_neg ha)
  have h := congrArg (FieldGraph.add F (FieldGraph.neg F a)) heq
  rw [← hF.add_assoc hn ha hb, ← hF.add_assoc hn ha hc, hneg,
    hF.zero_add hb, hF.zero_add hc] at h
  exact h

/-- **Source:** Jech, Chapter 5, algebraic extensions, p. 50.
**Statement:** A subset of an extension that contains the base image and is
closed under addition and multiplication contains the inverse of each of
its algebraic elements.
**Proof:** The tail of a least-length equation for a nonzero element cannot
also annihilate it. The nonzero constant coefficient can then be inverted
in the base to express the reciprocal as a scalar multiple of the tail value.
**Formalization:** Both the polynomial and its shorter tail are actual
normalized coefficient graphs. -/
theorem fieldGraph_inverse_mem_of_algebraic {K F e W x : V}
    (hK : IsFieldGraph K) (hF : IsFieldGraph F) (he : IsFieldGraphEmbedding K F e)
    (hW : W ⊆ˢ FieldGraph.carrier F)
    (hbase : ∀ a, a ∈ˢ FieldGraph.carrier K → value e a ∈ˢ W)
    (hadd : ∀ {a b}, a ∈ˢ W → b ∈ˢ W → FieldGraph.add F a b ∈ˢ W)
    (hmul : ∀ {a b}, a ∈ˢ W → b ∈ˢ W → FieldGraph.mul F a b ∈ˢ W)
    (hx : x ∈ˢ W) (halg : IsFieldGraphAlgebraicElement K F e x) :
    FieldGraph.inv F x ∈ˢ W := by
  classical
  have hz : FieldGraph.zero F ∈ˢ W := he.map_zero ▸ hbase _ hK.zero_mem
  by_cases hxz : x = FieldGraph.zero F
  · rw [hxz, hF.inv_zero]
    exact hz
  have hxF := hW x hx
  obtain ⟨q, hq, hqn, hqz⟩ := halg
  obtain ⟨p, hp, _, hpos, hpz, hmin⟩ :=
    exists_minimum_polynomialGraphAnnihilator hK hF he hxF
      ⟨q, mem_polynomialGraphSet.mp hq, hqn, hqz⟩
  obtain ⟨n, hn, hd⟩ := natural_is_successor hp.domain.1 (ne_empty_of_mem hpos)
  let t := FieldGraph.polynomialTail K n p
  have ht := FieldGraph.polynomialTail_isPolynomialCode hK hp hn hd
  have htd : dom t = n := FieldGraph.dom_polynomialTail hK hp n
  have htn : t ≠ empty := by
    have hnz : n ≠ empty := by
      intro hnz
      rw [hd, hnz] at hpos
      exact not_mem_self _ hpos
    intro hte
    apply hnz
    rw [← htd, hte]
    apply ext
    intro i
    exact ⟨fun hi => (not_mem_empty _ (mem_dom.mp hi).choose_spec).elim,
      fun hi => (not_mem_empty _ hi).elim⟩
  have htlt : dom t ∈ˢ dom p := by
    rw [htd, hd]
    exact self_mem_vsucc n
  let a := polynomialGraphCoefficient (FieldGraph.zero K) p empty
  have ha : a ∈ˢ FieldGraph.carrier K := polynomialGraphCoefficient_mem hK.zero_mem hp empty
  have hconst : IsPolynomialCode (FieldGraph.carrier K) (FieldGraph.zero K)
      (polynomialGraphConstant (FieldGraph.carrier K) (FieldGraph.zero K) a) :=
    polynomialGraphConstant_isPolynomialCode ha
  have hshift := polynomialGraphMulVariable_isPolynomialCode hK.zero_mem ht
  let b := polynomialGraphEvaluate F e x t
  have hb : b ∈ˢ W := polynomialGraphEvaluate_mem_of_subring hK hF he hW hbase hadd hmul hx ht
  have hbF := hW b hb
  have hprod := hF.mul_closed hxF hbF
  have heq : FieldGraph.add F (value e a) (FieldGraph.mul F x b) = FieldGraph.zero F := by
    have heq := congrArg (polynomialGraphEvaluate F e x)
      (FieldGraph.polynomial_eq_constant_add_shift_tail hK hp hn hd)
    change polynomialGraphEvaluate F e x p = polynomialGraphEvaluate F e x
      (FieldGraph.polynomialAdd K (polynomialGraphConstant (FieldGraph.carrier K) (FieldGraph.zero K) a)
        (polynomialGraphMulVariable (FieldGraph.carrier K) (FieldGraph.zero K) t)) at heq
    rw [polynomialGraphEvaluate_add hK hF he hxF hconst hshift,
      polynomialGraphEvaluate_constant hK hF he hxF ha,
      polynomialGraphEvaluate_mulVariable hK hF he hxF ht, hpz] at heq
    exact heq.symm
  have haz : a ≠ FieldGraph.zero K := by
    intro haz
    have hpz' := heq
    rw [haz, he.map_zero, hF.zero_add hprod] at hpz'
    have htz := (fieldGraph_mul_eq_zero hF hxF hbF hpz').resolve_left hxz
    rcases hmin t ht htn htz with h | h
    · exact not_mem_self _ (h ▸ htlt)
    · exact (ordinal_natural hp.domain.1).mem_asymm htlt h
  let ai := FieldGraph.inv K a
  let c := FieldGraph.neg K ai
  have hai := hK.inv_closed ha
  have hc : c ∈ˢ FieldGraph.carrier K := hK.neg_closed hai
  have hum : FieldGraph.mul K ai a = FieldGraph.one K :=
    (hK.mul_comm hai ha).trans (hK.mul_inv_cancel ha haz)
  have hcoef : FieldGraph.add K (FieldGraph.mul K c a) (FieldGraph.one K) = FieldGraph.zero K := by
    have h := congrArg (fun d => FieldGraph.mul K d a) ((hK.add_comm hc hai).trans (hK.add_neg hai))
    change FieldGraph.mul K (FieldGraph.add K c ai) a = FieldGraph.mul K (FieldGraph.zero K) a at h
    rw [hK.add_mul hc hai ha, hK.zero_mul ha, hum] at h
    exact h
  have hcoef' : FieldGraph.add F (FieldGraph.mul F (value e c) (value e a)) (FieldGraph.one F) =
      FieldGraph.zero F := by
    have h := congrArg (value e) hcoef
    change value e (FieldGraph.add K (FieldGraph.mul K c a) (FieldGraph.one K)) =
      value e (FieldGraph.zero K) at h
    rw [he.map_add (hK.mul_closed hc ha) hK.one_mem, he.map_mul hc ha, he.map_one, he.map_zero] at h
    exact h
  have hce := he.value_mem hc
  have hae := he.value_mem ha
  have hscaled : FieldGraph.add F (FieldGraph.mul F (value e c) (value e a))
      (FieldGraph.mul F (value e c) (FieldGraph.mul F x b)) = FieldGraph.zero F := by
    have h := congrArg (FieldGraph.mul F (value e c)) heq
    rw [hF.mul_add hce hae hprod, hF.mul_zero hce] at h
    exact h
  have hunit := fieldAdd_left_cancel hF (hF.mul_closed hce hae)
    (hF.mul_closed hce hprod) hF.one_mem (hscaled.trans hcoef'.symm)
  let candidate := FieldGraph.mul F (value e c) b
  have hcandidate : candidate ∈ˢ W := hmul (hbase c hc) hb
  have hcandidateF := hW candidate hcandidate
  have hxunit : FieldGraph.mul F x candidate = FieldGraph.one F := by
    calc
      FieldGraph.mul F x candidate = FieldGraph.mul F (FieldGraph.mul F x (value e c)) b :=
        (hF.mul_assoc hxF hce hbF).symm
      _ = FieldGraph.mul F (FieldGraph.mul F (value e c) x) b := by rw [hF.mul_comm hxF hce]
      _ = FieldGraph.mul F (value e c) (FieldGraph.mul F x b) := hF.mul_assoc hce hxF hbF
      _ = FieldGraph.one F := hunit
  have hix := hF.inv_closed hxF
  have hinv : FieldGraph.mul F (FieldGraph.inv F x) x = FieldGraph.one F :=
    (hF.mul_comm hix hxF).trans (hF.mul_inv_cancel hxF hxz)
  have hinv_eq : FieldGraph.inv F x = candidate := by
    calc
      FieldGraph.inv F x = FieldGraph.mul F (FieldGraph.inv F x) (FieldGraph.one F) :=
        (hF.mul_one hix).symm
      _ = FieldGraph.mul F (FieldGraph.inv F x) (FieldGraph.mul F x candidate) := by rw [hxunit]
      _ = FieldGraph.mul F (FieldGraph.mul F (FieldGraph.inv F x) x) candidate :=
        (hF.mul_assoc hix hxF hcandidateF).symm
      _ = candidate := by rw [hinv, hF.one_mul hcandidateF]
  exact hinv_eq.symm ▸ hcandidate

end Jech.Chapter05
