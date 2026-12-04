import Jech.Chapter05.FieldGraphAdjoinRoot
import Jech.Chapter05.PolynomialGraphEvaluationMultiplicative

/-!
# Evaluation in the set of residues

A polynomial of successor length decomposes as a constant plus the
variable times its tail. This gives two proofs by induction on the
internal ordinal length. Evaluation at the variable residue recovers
each class, and two field embeddings out of the quotient agree if
they agree on the coefficients and this residue.
-/

namespace Jech.Chapter05.FieldGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** The variable polynomial is the shift of the constant one polynomial.
**Proof:** Compare the coefficients at zero and at every successor index.
**Formalization:** Both sides are normalized graphs on the internal ordinals. -/
theorem polynomialVariable_eq_shift {F : V} (hF : IsFieldGraph F) :
    polynomialVariable F = polynomialGraphMulVariable (carrier F) (zero F) (polynomialOne F) := by
  classical
  have h1 := polynomialOne_isPolynomialCode hF
  apply polynomialGraph_ext (mem_polynomialGraphSet.mp (polynomialVariable_mem hF))
    (polynomialGraphMulVariable_isPolynomialCode hF.zero_mem h1)
  intro i hi
  unfold polynomialVariable
  rw [polynomialGraphCoefficient_monomial hF.zero_mem hF.one_mem (vsucc_mem_omega empty_mem_omega)]
  by_cases h0 : i = empty
  · subst i
    rw [ite_eq_right (Ne.symm (vsucc_ne_empty _)), polynomialGraphMulVariable_coefficient_zero hF.zero_mem h1]
  · obtain ⟨j, hj, rfl⟩ := natural_is_successor hi h0
    rw [polynomialGraphMulVariable_coefficient_succ hF.zero_mem h1 hj, coefficient_polynomialOne hF]
    by_cases h : j = empty
    · simp [h]
    · have hne : vsucc j ≠ vsucc (empty : V) := by
        intro he
        have hs := congrArg sUnion he
        rw [(ordinal_natural hj).union_succ, ordinal_empty.union_succ] at hs
        exact h hs
      rw [ite_eq_right hne, ite_eq_right h]

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** Multiplying a polynomial by the variable shifts its coefficient graph.
**Proof:** Express the variable as the shift of one and apply multiplication's shift law.
**Formalization:** The argument takes place on the internal polynomial carrier. -/
theorem polynomialMul_variable_left {F q : V} (hF : IsFieldGraph F)
    (hq : q ∈ˢ polynomialCarrier F) :
    polynomialMul F (polynomialVariable F) q =
      polynomialGraphMulVariable (carrier F) (zero F) q := by
  have hc := mem_polynomialGraphSet.mp hq
  rw [polynomialMul_comm hF (mem_polynomialGraphSet.mp (polynomialVariable_mem hF)) hc,
    polynomialVariable_eq_shift hF, polynomialMul_shift_right hF hc (polynomialOne_isPolynomialCode hF),
    polynomialMul_one_right hF hc]

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** The variable evaluates to the argument of evaluation.
**Proof:** Shifting the constant polynomial one multiplies its value by the argument.
**Formalization:** Horner evaluation and the coefficient embedding are the existing internal graphs. -/
theorem polynomialGraphEvaluate_variable {F G e x : V} (hF : IsFieldGraph F)
    (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding F G e) (hx : x ∈ˢ carrier G) :
    polynomialGraphEvaluate G e x (polynomialVariable F) = x := by
  rw [polynomialVariable_eq_shift hF, polynomialGraphEvaluate_mulVariable hF hG he hx
    (polynomialOne_isPolynomialCode hF)]
  unfold polynomialOne
  rw [polynomialGraphEvaluate_constant hF hG he hx hF.one_mem, he.map_one, hG.mul_one hx]

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** Addition in the field code sends the two displayed polynomial residues to the residue of their sum.
**Proof:** Read the induced addition graph and then its representative formula.
**Formalization:** The operation is on the actual set of classes. -/
theorem adjoinRoot_add_residue {F p a b : V} (h : PolynomialAdjoinData F p)
    (ha : a ∈ˢ polynomialCarrier F) (hb : b ∈ˢ polynomialCarrier F) :
    add (adjoinRoot F p) (adjoinResidue F p a) (adjoinResidue F p b) =
      adjoinResidue F p (polynomialAdd F a b) := by
  rw [← polynomialAddGraph_value ha hb]
  simpa [adjoinRoot, PrincipalGraph.fieldCode, adjoinResidue, FieldGraph.add] using
    PrincipalGraph.add_residue h.ring h.modulus_mem ha hb

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** Multiplication in the field code sends two residues to the residue of their product.
**Proof:** The graph on classes computes the original polynomial product.
**Formalization:** Source polynomials and target residues are both sets. -/
theorem adjoinRoot_mul_residue {F p a b : V} (h : PolynomialAdjoinData F p)
    (ha : a ∈ˢ polynomialCarrier F) (hb : b ∈ˢ polynomialCarrier F) :
    mul (adjoinRoot F p) (adjoinResidue F p a) (adjoinResidue F p b) =
      adjoinResidue F p (polynomialMul F a b) := by
  rw [← polynomialMulGraph_value ha hb]
  simpa [adjoinRoot, PrincipalGraph.fieldCode, adjoinResidue, FieldGraph.mul] using
    PrincipalGraph.mul_residue h.ring h.modulus_mem ha hb

private theorem evaluation_tail {F G e x q n : V} (hF : IsFieldGraph F)
    (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding F G e) (hx : x ∈ˢ carrier G)
    (hq : IsPolynomialCode (carrier F) (zero F) q)
    (hn : n ∈ˢ (omega : V)) (hdom : dom q = vsucc n) :
    polynomialGraphEvaluate G e x q =
      add G (value e (polynomialGraphCoefficient (zero F) q empty))
        (mul G x (polynomialGraphEvaluate G e x (polynomialTail F n q))) := by
  classical
  have htail := polynomialTail_isPolynomialCode hF hq hn hdom
  have hdt := dom_polynomialTail hF hq n
  have hzero : empty ∈ˢ dom q :=
    hdom.symm ▸ (ordinal_natural hn).succ.zero_mem_iff.mpr (vsucc_ne_empty n)
  rw [polynomialGraphCoefficient, ite_eq_left hzero]
  apply polynomialGraphEvaluate_cons hG hx he.isInjectionFrom.1 htail.domain.1
    hq.domain.2 htail.domain.2 (hdom.trans (congrArg vsucc hdt.symm))
  intro i hi
  have hi' : i ∈ˢ n := hdt ▸ hi
  have hiω := omega_transitive n i hn hi'
  have hs := (ordinal_natural hn).succ_subset_iff.mpr hi'
  have hsi : vsucc i ∈ˢ dom q := by
    rcases ((ordinal_natural hiω).succ.subset_iff (ordinal_natural hn)).mp hs with heq | hlt
    · exact hdom.symm ▸ mem_vsucc.mpr (Or.inr heq)
    · exact hdom.symm ▸ mem_vsucc.mpr (Or.inl hlt)
  rw [polynomialTail, value_boundedGraph (F := fun j => polynomialGraphCoefficient (zero F) q (vsucc j)) hi'
    (polynomialGraphCoefficient_mem hF.zero_mem hq _), polynomialGraphCoefficient, ite_eq_left hsi]

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** Evaluating at the distinguished root gives the residue of a polynomial.
**Proof:** Drop the constant term and apply the claim to the tail, then use the residue
equations for adding and for multiplying by the variable.
**Formalization:** The induction variable is the domain of the internal coefficient graph. -/
theorem adjoinRoot_evaluate {F p q : V} (hF : IsFieldGraph F) (h : PolynomialAdjoinData F p)
    (hq : q ∈ˢ polynomialCarrier F) :
    polynomialGraphEvaluate (adjoinRoot F p) (adjoinRootBase F p) (adjoinedRoot F p) q =
      adjoinResidue F p q := by
  let Q := adjoinRoot F p
  let r := adjoinedRoot F p
  let eval := polynomialGraphEvaluate Q (adjoinRootBase F p) r
  have hQ := adjoinRoot_isFieldGraph h
  have hbase := adjoinRootBase_isEmbedding hF h
  have hr : r ∈ˢ carrier Q := adjoinedRoot_mem hF
  have run (n : V) (hn : n ∈ˢ (omega : V)) :
      ∀ t, IsPolynomialCode (carrier F) (zero F) t → dom t = n → eval t = adjoinResidue F p t := by
    apply natural_induction
      (fun n => ∀ t, IsPolynomialCode (carrier F) (zero F) t → dom t = n → eval t = adjoinResidue F p t)
      _ _ hn
    · intro t ht hdom
      rw [ht.eq_empty_of_dom hdom]
      change polynomialGraphEvaluate Q (adjoinRootBase F p) r empty = adjoinResidue F p empty
      rw [polynomialGraphEvaluate_zero hQ hbase hr]
      simp [adjoinRoot, PrincipalGraph.fieldCode, adjoinResidue]
    · intro n hn ih t ht hd
      let a := polynomialGraphCoefficient (zero F) t empty
      let c := polynomialGraphConstant (carrier F) (zero F) a
      let s := polynomialTail F n t
      have ha : a ∈ˢ carrier F := polynomialGraphCoefficient_mem hF.zero_mem ht _
      have hc : c ∈ˢ polynomialCarrier F :=
        mem_polynomialGraphSet.mpr (polynomialGraphConstant_isPolynomialCode ha)
      have hs := polynomialTail_isPolynomialCode hF ht hn hd
      have hs' : s ∈ˢ polynomialCarrier F := mem_polynomialGraphSet.mpr hs
      have hxs : polynomialMul F (polynomialVariable F) s ∈ˢ polynomialCarrier F :=
        mem_polynomialGraphSet.mpr (polynomialMul_isPolynomialCode hF
          (mem_polynomialGraphSet.mp (polynomialVariable_mem hF)) hs)
      calc
        eval t = add Q (value (adjoinRootBase F p) a) (mul Q r (eval s)) :=
          evaluation_tail hF hQ hbase hr ht hn hd
        _ = add Q (adjoinResidue F p c)
            (mul Q (adjoinResidue F p (polynomialVariable F)) (adjoinResidue F p s)) := by
          rw [adjoinRootBase_value ha, ih s hs (dom_polynomialTail hF ht n)]
          rfl
        _ = adjoinResidue F p (polynomialAdd F c (polynomialMul F (polynomialVariable F) s)) := by
          rw [adjoinRoot_mul_residue h (polynomialVariable_mem hF) hs', adjoinRoot_add_residue h hc hxs]
        _ = adjoinResidue F p t := by
          rw [polynomialMul_variable_left hF hs']
          exact congrArg (adjoinResidue F p) (polynomial_eq_constant_add_shift_tail hF ht hn hd).symm
  exact run (dom q) (mem_polynomialGraphSet.mp hq).domain.1 q (mem_polynomialGraphSet.mp hq) rfl

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** The original modulus vanishes at the distinguished root.
**Proof:** Its evaluation is its residue, which is zero modulo the modulus.
**Formalization:** The evaluation uses the native coefficient embedding and native Horner graph. -/
theorem adjoinedRoot_equation {F p : V} (hF : IsFieldGraph F) (h : PolynomialAdjoinData F p) :
    polynomialGraphEvaluate (adjoinRoot F p) (adjoinRootBase F p) (adjoinedRoot F p) p =
      zero (adjoinRoot F p) :=
  (adjoinRoot_evaluate hF h h.modulus_mem).trans (adjoinRoot_modulus_zero h)


/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** Evaluation at a field element gives a ring map on the polynomial graphs.
**Proof:** Take the internal constant, addition, and multiplication evaluation laws.
**Formalization:** The map itself is the graph of the already defined Horner construction. -/
theorem polynomialEvaluationGraph_isRingMap {F G e x : V} (hF : IsFieldGraph F)
    (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding F G e) (hx : x ∈ˢ carrier G) :
    IsPolynomialRingGraphMap F G (polynomialEvaluationGraph F G e x) where
  function := polynomialEvaluationGraph_isFunction hG he hx
  map_zero := (polynomialEvaluationGraph_value
    (mem_polynomialGraphSet.mpr (polynomialGraphZero_isPolynomialCode _ _))).trans
    (polynomialGraphEvaluate_zero hG he hx)
  map_one := by
    rw [polynomialEvaluationGraph_value (mem_polynomialGraphSet.mpr (polynomialOne_isPolynomialCode hF))]
    unfold polynomialOne
    rw [polynomialGraphEvaluate_constant hF hG he hx hF.one_mem, he.map_one]
  map_add ha hb := by
    have hA := mem_polynomialGraphSet.mp ha
    have hB := mem_polynomialGraphSet.mp hb
    rw [polynomialEvaluationGraph_value (mem_polynomialGraphSet.mpr (polynomialAdd_isPolynomialCode hF hA hB)),
      polynomialEvaluationGraph_value ha, polynomialEvaluationGraph_value hb]
    exact polynomialGraphEvaluate_add hF hG he hx hA hB
  map_mul ha hb := by
    have hA := mem_polynomialGraphSet.mp ha
    have hB := mem_polynomialGraphSet.mp hb
    rw [polynomialEvaluationGraph_value (mem_polynomialGraphSet.mpr (polynomialMul_isPolynomialCode hF hA hB)),
      polynomialEvaluationGraph_value ha, polynomialEvaluationGraph_value hb]
    exact polynomialGraphEvaluate_mul hF hG he hx hA hB

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** Evaluation at a root of the modulus gives a field embedding
that agrees with the base embedding and takes the adjoined root to the chosen one.
**Proof:** The evaluation graph factors through the quotient. Check the
two prescribed values by the constant and variable evaluation formulas.
**Formalization:** The extended embedding is an internal graph. -/
theorem adjoinRootLift_atRoot {F p G e x : V} (hF : IsFieldGraph F) (h : PolynomialAdjoinData F p)
    (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding F G e) (hx : x ∈ˢ carrier G)
    (hroot : polynomialGraphEvaluate G e x p = zero G) :
    let f := adjoinRootLift F p G (polynomialEvaluationGraph F G e x)
    IsFieldGraphEmbedding (adjoinRoot F p) G f ∧
    (∀ a, a ∈ˢ carrier F → value f (value (adjoinRootBase F p) a) = value e a) ∧
    value f (adjoinedRoot F p) = x := by
  have hf := polynomialEvaluationGraph_isRingMap hF hG he hx
  have hzero := (polynomialEvaluationGraph_value h.modulus_mem).trans hroot
  refine ⟨adjoinRootLift_isEmbedding h hG hf hzero, ?_, ?_⟩
  · intro a ha
    rw [adjoinRootLift_base h hG hf hzero ha,
      polynomialEvaluationGraph_value (mem_polynomialGraphSet.mpr (polynomialGraphConstant_isPolynomialCode ha)),
      polynomialGraphEvaluate_constant hF hG he hx ha]
  · rw [adjoinRootLift_root hF h hG hf hzero,
      polynomialEvaluationGraph_value (polynomialVariable_mem hF),
      polynomialGraphEvaluate_variable hF hG he hx]

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** Field embeddings out of the single-root quotient that agree on
the base and on the distinguished root are equal.
**Proof:** Induct on polynomial expressions in the variable and constants.
Every residue is represented by some polynomial in those generators.
**Formalization:** The result is equality of the embedding graphs as sets. -/
theorem adjoinRootEmbedding_ext {F p G g j : V} (hF : IsFieldGraph F) (h : PolynomialAdjoinData F p)
    (hg : IsFieldGraphEmbedding (adjoinRoot F p) G g)
    (hj : IsFieldGraphEmbedding (adjoinRoot F p) G j)
    (hbase : ∀ a, a ∈ˢ carrier F →
      value g (value (adjoinRootBase F p) a) = value j (value (adjoinRootBase F p) a))
    (hroot : value g (adjoinedRoot F p) = value j (adjoinedRoot F p)) :
    g = j := by
  apply hg.ext hj
  intro x hx
  obtain ⟨q, hq, hx⟩ : ∃ q, q ∈ˢ polynomialCarrier F ∧ x = adjoinResidue F p q :=
    mem_quotient.mp (by simpa [adjoinRoot, PrincipalGraph.fieldCode, PrincipalGraph.carrier] using hx)
  rw [hx]
  apply polynomial_induction hF
    (fun q => value g (adjoinResidue F p q) = value j (adjoinResidue F p q)) _ _
    (mem_polynomialGraphSet.mp hq)
  · have hz : adjoinResidue F p empty = zero (adjoinRoot F p) := by
      simp [adjoinRoot, PrincipalGraph.fieldCode, adjoinResidue]
    rw [hz, hg.map_zero, hj.map_zero]
  · intro a t ha ht ih
    let c := polynomialGraphConstant (carrier F) (zero F) a
    let xt := polynomialMul F (polynomialVariable F) t
    have hC : c ∈ˢ polynomialCarrier F :=
      mem_polynomialGraphSet.mpr (polynomialGraphConstant_isPolynomialCode ha)
    have hT : t ∈ˢ polynomialCarrier F := mem_polynomialGraphSet.mpr ht
    have hXt : xt ∈ˢ polynomialCarrier F :=
      mem_polynomialGraphSet.mpr (polynomialMul_isPolynomialCode hF
        (mem_polynomialGraphSet.mp (polynomialVariable_mem hF)) ht)
    have hgeq := hbase a ha
    rw [adjoinRootBase_value ha] at hgeq
    change value g (adjoinResidue F p (polynomialAdd F c
      (polynomialGraphMulVariable (carrier F) (zero F) t))) =
      value j (adjoinResidue F p (polynomialAdd F c
        (polynomialGraphMulVariable (carrier F) (zero F) t)))
    have hvar := adjoinResidue_mem (p := p) (polynomialVariable_mem hF)
    change value g (adjoinResidue F p (polynomialVariable F)) =
      value j (adjoinResidue F p (polynomialVariable F)) at hroot
    rw [← polynomialMul_variable_left hF hT, ← adjoinRoot_add_residue h hC hXt,
      hg.map_add (adjoinResidue_mem hC) (adjoinResidue_mem hXt),
      hj.map_add (adjoinResidue_mem hC) (adjoinResidue_mem hXt),
      hgeq, ← adjoinRoot_mul_residue h (polynomialVariable_mem hF) hT,
      hg.map_mul hvar (adjoinResidue_mem hT),
      hj.map_mul hvar (adjoinResidue_mem hT), hroot, ih]

end Jech.Chapter05.FieldGraph
