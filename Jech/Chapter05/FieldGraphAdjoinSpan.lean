import Jech.Chapter05.FieldGraphAdjoinEvaluation
import Jech.Chapter05.FieldGraphAlgebraicity
import Jech.Chapter05.FieldGraphFiniteSpans
import Jech.Chapter05.PolynomialGraphDivision

/-!
# The finite span of a simple extension

Division by the defining polynomial reduces each residue to one whose
degree is smaller. Its value at the adjoined root is therefore a linear
combination of the powers of exponents below the modulus's degree.
We use one fixed internal sequence of powers for the whole field, padding
each representative's coefficients with zeros up to the required length.
-/

namespace Jech.Chapter05.FieldGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
universe u
variable {V : Type u} [SetTheory V]

private theorem remainder_domain_subset {A z p r : V}
    (hp : IsPolynomialCode A z p) (hpne : p ≠ empty)
    (hsmall : r = empty ∨ dom r ∈ˢ dom p) :
    dom r ⊆ˢ polynomialGraphDegree p := by
  have ⟨hd, hpdom⟩ := hp.degree_spec hpne
  rcases hsmall with rfl | hsmall
  · intro i hi
    obtain ⟨v, hv⟩ := mem_dom.mp hi
    exact (not_mem_empty _ hv).elim
  · rcases mem_vsucc.mp (hpdom ▸ hsmall) with hi | heq
    · exact (ordinal_natural hd).subset_of_mem hi
    · exact heq.symm ▸ Subset.refl _

/-- **Source:** Jech, Chapter 5, p. 50, algebraicity after adjoining one root.
**Statement:** Every residue admits a representative whose coefficient domain is
contained in the degree of the modulus.
**Proof:** Divide by the modulus and use principal congruence to keep only the remainder.
**Formalization:** The bound and both representatives are internal sets. -/
theorem adjoinResidue_has_small_representative {F p a : V} (hF : IsFieldGraph F)
    (h : PolynomialAdjoinData F p) (hpne : p ≠ empty) (ha : a ∈ˢ polynomialCarrier F) :
    ∃ r, r ∈ˢ polynomialCarrier F ∧ dom r ⊆ˢ polynomialGraphDegree p ∧
      adjoinResidue F p r = adjoinResidue F p a := by
  have hp := mem_polynomialGraphSet.mp h.modulus_mem
  obtain ⟨b, hb, r, hr, he, hsmall⟩ :=
    exists_polynomialDivision hF (mem_polynomialGraphSet.mp ha) hp hpne
  let P := polynomialCarrier F
  let A := polynomialAddGraph F
  let M := polynomialMulGraph F
  have hbm : b ∈ˢ P := mem_polynomialGraphSet.mpr hb
  have hrm : r ∈ˢ P := mem_polynomialGraphSet.mpr hr
  have hmul : polynomialMul F p b ∈ˢ P :=
    mem_polynomialGraphSet.mpr (polynomialMul_isPolynomialCode hF hp hb)
  have hrel : kpair a r ∈ˢ PrincipalGraph.relation P A M p := by
    refine PrincipalGraph.mem_relation.mpr ⟨⟨ha, hrm⟩, b, hbm, ?_⟩
    change a = value (polynomialAddGraph F) (kpair r (value (polynomialMulGraph F) (kpair p b)))
    rw [polynomialMulGraph_value h.modulus_mem hbm, polynomialAddGraph_value hrm hmul,
      polynomialAdd_comm hF hr (mem_polynomialGraphSet.mp hmul),
      polynomialMul_comm hF hp hb]
    exact he
  exact ⟨r, hrm, remainder_domain_subset hp hpne hsmall, (equivClass_eq_of_related
    (PrincipalGraph.isEquivalenceOn h.ring.laws h.modulus_mem) ha hrm hrel).symm⟩

private noncomputable def paddedRemainder (F q n : V) : V :=
  boundedGraph n (carrier F) (polynomialGraphCoefficient (zero F) q)

private theorem paddedRemainder_isFunction {F q n : V} (hF : IsFieldGraph F)
    (hq : IsPolynomialCode (carrier F) (zero F) q) :
    IsFunctionFrom (paddedRemainder F q n) n (carrier F) :=
  boundedGraph_isFunctionFrom (fun i _ => polynomialGraphCoefficient_mem hF.zero_mem hq i)

private theorem padding_evaluate {F G e x q n : V} (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    (he : IsFieldGraphEmbedding F G e) (hx : x ∈ˢ carrier G)
    (hq : IsPolynomialCode (carrier F) (zero F) q) (hn : n ∈ˢ (omega : V)) (hqn : dom q ⊆ˢ n) :
    polynomialGraphEvaluate G e x (paddedRemainder F q n) =
      polynomialGraphEvaluate G e x q := by
  classical
  have hpad := paddedRemainder_isFunction (n := n) hF hq
  apply polynomialGraphEvaluate_congr_coefficients hF hG he hx
    (mem_finiteSequences.mpr ⟨n, hn, hpad⟩) hq.1
  intro i _
  by_cases hi : i ∈ˢ n
  · rw [polynomialGraphCoefficient, hpad.2.1, ite_eq_left hi, paddedRemainder,
      value_boundedGraph hi (polynomialGraphCoefficient_mem hF.zero_mem hq i)]
  · have hiq : ¬ i ∈ˢ dom q := fun hiq => hi (hqn i hiq)
    simp only [polynomialGraphCoefficient, hpad.2.1, hi, hiq, ite_false]

/-- **Source:** Jech, Chapter 5, p. 50, algebraicity after adjoining one root.
**Statement:** A polynomial whose domain is contained in a finite bound evaluates in the span of the powers below that bound.
**Proof:** Pad its coefficients with zero to the bound, then evaluate the linear combination.
**Formalization:** The padded coefficients and the powers are both internal graphs. -/
theorem polynomialGraphEvaluate_in_span_of_domain_subset {F G e x q n : V}
    (hF : IsFieldGraph F) (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding F G e)
    (hx : x ∈ˢ carrier G) (hq : IsPolynomialCode (carrier F) (zero F) q)
    (hn : n ∈ˢ (omega : V)) (hqn : dom q ⊆ˢ n) :
    InFieldGraphSpan F G e (fieldGraphPowerSequence G x n) (polynomialGraphEvaluate G e x q) := by
  let c := paddedRemainder F q n
  let s := fieldGraphPowerSequence G x n
  have hc : IsFunctionFrom c n (carrier F) := paddedRemainder_isFunction hF hq
  have hs := fieldGraphPowerSequence_isFunctionFrom hG hx hn
  change ∃ c, IsFunctionFrom c (dom s) (carrier F) ∧
    fieldGraphLinearCombination G e s c (dom s) = polynomialGraphEvaluate G e x q
  rw [hs.2.1]
  refine ⟨c, hc, ?_⟩
  have hev := polynomialGraphEvaluate_eq_linearCombination hG he hx (hc.2.1.symm ▸ hn)
    (hc.2.1.symm ▸ hc)
  rw [hc.2.1] at hev
  exact hev.symm.trans (padding_evaluate hF hG he hx hq hn hqn)

/-- **Source:** Jech, Chapter 5, p. 50, algebraic field extensions.
**Statement:** At a root of a nonzero polynomial, every polynomial value lies in the span of powers below the annihilator's degree.
**Proof:** Divide by the annihilator and evaluate. The product term vanishes, and the remainder lies below the bound.
**Formalization:** Division and the span witness both use internal coefficient graphs. -/
theorem polynomialGraphEvaluate_in_reduced_span {F G e x q p : V}
    (hF : IsFieldGraph F) (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding F G e)
    (hx : x ∈ˢ carrier G) (hq : IsPolynomialCode (carrier F) (zero F) q)
    (hp : IsPolynomialCode (carrier F) (zero F) p) (hpne : p ≠ empty)
    (hroot : polynomialGraphEvaluate G e x p = zero G) :
    InFieldGraphSpan F G e (fieldGraphPowerSequence G x (polynomialGraphDegree p))
      (polynomialGraphEvaluate G e x q) := by
  obtain ⟨b, hb, r, hr, heq, hsmall⟩ := exists_polynomialDivision hF hq hp hpne
  have hbp := polynomialMul_isPolynomialCode hF hb hp
  have hvb := polynomialGraphEvaluate_mem hG hx he.isInjectionFrom.1 hb.domain.1 hb.domain.2
  have hvr := polynomialGraphEvaluate_mem hG hx he.isInjectionFrom.1 hr.domain.1 hr.domain.2
  have heval : polynomialGraphEvaluate G e x q = polynomialGraphEvaluate G e x r := by
    rw [heq, polynomialGraphEvaluate_add hF hG he hx hbp hr,
      polynomialGraphEvaluate_mul hF hG he hx hb hp, hroot, hG.mul_zero hvb, hG.zero_add hvr]
  rw [heval]
  exact polynomialGraphEvaluate_in_span_of_domain_subset hF hG he hx hr
    (hp.degree_spec hpne).1 (remainder_domain_subset hp hpne hsmall)

/-- **Source:** Jech, Chapter 5, p. 50, algebraicity after adjoining one root.
**Statement:** Every point of the quotient lies in the span of the graph
of powers below the modulus's degree.
**Proof:** Every point is the value of a representative at the root. Apply the lower-degree span theorem.
**Formalization:** The power graph, the coefficient graph, and every value are internal sets. -/
theorem adjoinRoot_in_span {F p x : V} (hF : IsFieldGraph F) (h : PolynomialAdjoinData F p)
    (hpne : p ≠ empty) (hx : x ∈ˢ carrier (adjoinRoot F p)) :
    InFieldGraphSpan F (adjoinRoot F p) (adjoinRootBase F p)
      (fieldGraphPowerSequence (adjoinRoot F p) (adjoinedRoot F p) (polynomialGraphDegree p)) x := by
  have ⟨a, ha, hxa⟩ : ∃ a, a ∈ˢ polynomialCarrier F ∧ x = adjoinResidue F p a :=
    mem_quotient.mp (by simpa [adjoinRoot, PrincipalGraph.fieldCode, PrincipalGraph.carrier] using hx)
  change x = adjoinResidue F p a at hxa
  rw [hxa, ← adjoinRoot_evaluate hF h ha]
  exact polynomialGraphEvaluate_in_reduced_span hF (adjoinRoot_isFieldGraph h)
    (adjoinRootBase_isEmbedding hF h) (adjoinedRoot_mem hF)
    (mem_polynomialGraphSet.mp ha) (mem_polynomialGraphSet.mp h.modulus_mem) hpne
    (adjoinedRoot_equation hF h)

/-- **Source:** Jech, Chapter 5, p. 50, adjoining a root.
**Statement:** If the modulus has no root in the base field, the distinguished root is outside the embedded base.
**Proof:** Evaluation commutes with the base embedding. If the root came from
the base, injectivity would force the modulus to vanish at its preimage.
**Formalization:** Both the root evaluation and the base map are internal graphs. -/
theorem adjoinedRoot_ne_base {F p a : V} (hF : IsFieldGraph F) (h : PolynomialAdjoinData F p)
    (hrootless : ∀ a, a ∈ˢ carrier F → polynomialGraphEvaluate F (fieldGraphIdentity F) a p ≠ zero F)
    (ha : a ∈ˢ carrier F) :
    adjoinedRoot F p ≠ value (adjoinRootBase F p) a := by
  intro heq
  have hQ := adjoinRoot_isFieldGraph h
  have hbase := adjoinRootBase_isEmbedding hF h
  have hp := (mem_polynomialGraphSet.mp h.modulus_mem).domain
  have he := polynomialGraphEvaluate_map hF hQ hbase ha (fieldGraphIdentity_embedding hF).isInjectionFrom.1
    hbase.isInjectionFrom.1 (fun i hi => by rw [fieldGraphIdentity_value hi]) hp.1 hp.2
  rw [← heq, adjoinedRoot_equation hF h, ← hbase.map_zero] at he
  exact hrootless a ha (hbase.isInjectionFrom.value_injective
    (polynomialGraphEvaluate_mem hF ha (fieldGraphIdentity_embedding hF).isInjectionFrom.1 hp.1 hp.2)
    hF.zero_mem he)

end Jech.Chapter05.FieldGraph
