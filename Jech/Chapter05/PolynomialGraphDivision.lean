import Jech.Chapter05.PolynomialGraphDegree
import Jech.Chapter05.PolynomialGraphMultiplication

/-!
# Division with remainder on coefficient graphs

For a nonzero divisor, cancel the dividend's leading coefficient by
subtracting the product of the divisor and a suitable monomial. The
monomial's index is the difference of the degrees and its coefficient
is the quotient of their leading coefficients. Normalization then
places the new coefficient graph on a strictly smaller domain.
Induction on the domain gives the quotient and remainder.
-/

namespace Jech.Chapter05.FieldGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]
variable {F p d : V}

local notation "K" => carrier F
local notation "z" => zero F
local notation "Code" => IsPolynomialCode K z
local notation "coef" => polynomialGraphCoefficient z

private theorem leadingIndex_sub_of_dom_sub (hp : Code p) (hd : Code d)
    (hpne : p ≠ empty) (hdne : d ≠ empty) (hsub : dom d ⊆ˢ dom p) :
    polynomialGraphDegree d ⊆ˢ polynomialGraphDegree p := by
  obtain ⟨_, hpdom⟩ := hp.degree_spec hpne
  obtain ⟨_, hddom⟩ := hd.degree_spec hdne
  have hin : polynomialGraphDegree d ∈ˢ vsucc (polynomialGraphDegree p) :=
    hpdom ▸ hsub _ (hddom.symm ▸ self_mem_vsucc _)
  rcases mem_vsucc.mp hin with hi | hi
  · exact (ordinal_natural (hp.degree_spec hpne).1).subset_of_mem hi
  · exact hi ▸ Subset.refl _

private theorem cancelLeadingMonomial (hF : IsFieldGraph F) (hp : Code p) (hd : Code d)
    (hpne : p ≠ empty) (hdne : d ≠ empty) (hsub : dom d ⊆ˢ dom p) :
    ∃ t, Code t ∧ dom (polynomialMul F t d) = dom p ∧
      coef (polynomialMul F t d) (polynomialGraphDegree p) = coef p (polynomialGraphDegree p) := by
  classical
  let a := polynomialGraphDegree p
  let b := polynomialGraphDegree d
  obtain ⟨ha, hpa⟩ := hp.degree_spec hpne
  obtain ⟨hb, hdb⟩ := hd.degree_spec hdne
  have haO := ordinal_natural ha
  have hbO := ordinal_natural hb
  obtain ⟨j, hjO, hsum, _⟩ := ordinalAdd_remainder hbO haO
    (leadingIndex_sub_of_dom_sub hp hd hpne hdne hsub)
  have hjsub := ordinalAdd_right_subset hbO hjO
  rw [hsum] at hjsub
  have hj : j ∈ˢ (omega : V) := by
    rcases (hjO.subset_iff haO).mp hjsub with he | hlt
    · exact he.symm ▸ ha
    · exact omega_transitive _ _ ha hlt
  have hja : ordinalAdd j b = a := (ordinalAdd_comm_finite hj hb).trans hsum
  have hca := polynomialGraphCoefficient_mem hF.zero_mem hp a
  have hcb := polynomialGraphCoefficient_mem hF.zero_mem hd b
  have hbne := hd.coefficient_degree_ne hdne
  let c := mul F (coef p a) (inv F (coef d b))
  have hc : c ∈ˢ K := hF.mul_closed hca (hF.inv_closed hcb)
  have hcancel : mul F c (coef d b) = coef p a := by
    unfold c
    rw [hF.mul_assoc hca (hF.inv_closed hcb) hcb, hF.mul_comm (hF.inv_closed hcb) hcb,
      hF.mul_inv_cancel hcb hbne, hF.mul_one hca]
  have hcne : c ≠ z := by
    intro he
    rw [he, hF.zero_mul hcb] at hcancel
    exact hp.coefficient_degree_ne hpne hcancel.symm
  let t := polynomialGraphMonomial K z c j
  have ht : Code t := polynomialGraphMonomial_isPolynomialCode hF.zero_mem hc hj
  have htdom := polynomialGraphMonomial_dom hF.zero_mem hc hj hcne
  refine ⟨t, ht, ((dom_polynomialMul_of_successor hF ht hd hj hb htdom hdb).trans
    (congrArg vsucc hja)).trans hpa.symm, ?_⟩
  have hcj : coef t j = c := by
    rw [show t = polynomialGraphMonomial K z c j from rfl,
      polynomialGraphCoefficient_monomial hF.zero_mem hc hj, ite_eq_left rfl]
  have hzero : ∀ i, i ∈ˢ (omega : V) → i ≠ j → coef t i = z := by
    intro i _ hi
    rw [show t = polynomialGraphMonomial K z c j from rfl,
      polynomialGraphCoefficient_monomial hF.zero_mem hc hj, ite_eq_right hi]
  change coef (polynomialMul F t d) a = coef p a
  rw [← hja, coefficient_polynomialMul_single_left hF ht hd hj hb hcj hzero, hja]
  exact hcancel

private theorem residualDomain (hF : IsFieldGraph F) {u : V}
    (hp : Code p) (hu : Code u) (hpne : p ≠ empty) (hdom : dom u = dom p)
    (hlead : coef u (polynomialGraphDegree p) = coef p (polynomialGraphDegree p)) :
    dom (polynomialAdd F p (polynomialNeg F u)) ∈ˢ dom p := by
  classical
  obtain ⟨ha, hpa⟩ := hp.degree_spec hpne
  let a := polynomialGraphDegree p
  have hneg := polynomialNeg_isPolynomialCode hF hu
  have hcode := polynomialAdd_isPolynomialCode hF hp hneg
  rw [hpa]
  have hsub := hcode.dom_subset_of_coefficients ha (fun i _ hout => by
    rw [coefficient_polynomialAdd hF hp hneg, coefficient_polynomialNeg hF hu]
    by_cases hi : i = a
    · rw [hi, hlead]
      exact hF.add_neg (polynomialGraphCoefficient_mem hF.zero_mem hp a)
    · have hip : ¬ i ∈ˢ dom p := fun h => (mem_vsucc.mp (hpa ▸ h)).elim hout hi
      have hiu : ¬ i ∈ˢ dom u := fun h => hip (hdom ▸ h)
      rw [polynomialGraphCoefficient, ite_eq_right hip,
        show coef u i = z from by rw [polynomialGraphCoefficient, ite_eq_right hiu]]
      exact hF.add_neg hF.zero_mem)
  rcases ((ordinal_natural hcode.domain.1).subset_iff (ordinal_natural ha)).mp hsub with h | h
  · exact mem_vsucc.mpr (Or.inr h)
  · exact mem_vsucc.mpr (Or.inl h)

/-- **Source:** Jech, Chapter 5, polynomial division for root adjunction,
p. 50. **Statement:** Division by a nonzero normalized graph polynomial
yields graph polynomials $q,r$ with $p=qd+r$ and with $r$ zero or of
strictly smaller domain than the divisor. **Proof:** If division has
not finished, subtract a monomial multiple of the divisor to cancel
the leading coefficient and apply well-order induction to the reduced
domain. **Formalization:** The quotient, remainder, and induction
measure are all sets in the same universe. -/
theorem exists_polynomialDivision (hF : IsFieldGraph F) (hp : Code p) (hd : Code d)
    (hdne : d ≠ empty) : ∃ q, Code q ∧ ∃ r, Code r ∧
      p = polynomialAdd F (polynomialMul F q d) r ∧ (r = empty ∨ dom r ∈ˢ dom d) := by
  classical
  let P (n : V) : Prop := ∀ p, Code p → dom p = n → ∃ q, Code q ∧ ∃ r, Code r ∧
    p = polynomialAdd F (polynomialMul F q d) r ∧ (r = empty ∨ dom r ∈ˢ dom d)
  suffices hall : ∀ n, n ∈ˢ (omega : V) → P n by
    exact hall _ hp.domain.1 p hp rfl
  intro n hn
  apply (ordinal_omega (V := V)).wellOrder.induction P _ hn
  intro _ hn ih p hp hpn
  have h0 := polynomialGraphZero_isPolynomialCode K z
  by_cases hsmall : p = empty ∨ dom p ∈ˢ dom d
  · refine ⟨empty, h0, p, hp, ?_, hsmall⟩
    rw [polynomialMul_zero_left hF hd, polynomialAdd_comm hF h0 hp, polynomialAdd_zero hF hp]
  have hpne : p ≠ empty := fun h => hsmall (Or.inl h)
  have hsub : dom d ⊆ˢ dom p := by
    rcases (ordinal_natural hd.domain.1).trichotomy (ordinal_natural hp.domain.1) with h | h | h
    · exact (ordinal_natural hp.domain.1).subset_of_mem h
    · exact h.symm ▸ Subset.refl _
    · exact (hsmall (Or.inr h)).elim
  obtain ⟨t, ht, hdom, hlead⟩ := cancelLeadingMonomial hF hp hd hpne hdne hsub
  let u := polynomialMul F t d
  let p' := polynomialAdd F p (polynomialNeg F u)
  have hu : Code u := polynomialMul_isPolynomialCode hF ht hd
  have hneg := polynomialNeg_isPolynomialCode hF hu
  have hp' : Code p' := polynomialAdd_isPolynomialCode hF hp hneg
  have hlt : dom p' ∈ˢ dom p := residualDomain hF hp hu hpne hdom hlead
  obtain ⟨q, hq, r, hr, he, hltr⟩ := ih (dom p') hp'.domain.1 (hpn ▸ hlt) p' hp' rfl
  refine ⟨polynomialAdd F t q, polynomialAdd_isPolynomialCode hF ht hq, r, hr, ?_, hltr⟩
  have hqd := polynomialMul_isPolynomialCode hF hq hd
  have hreassemble : polynomialAdd F p' u = p := by
    unfold p'
    rw [polynomialAdd_assoc hF hp hneg hu, polynomialAdd_comm hF hneg hu,
      polynomialAdd_neg hF hu, polynomialAdd_zero hF hp]
  calc
    p = polynomialAdd F p' u := hreassemble.symm
    _ = polynomialAdd F (polynomialAdd F (polynomialMul F q d) r) u := by rw [he]
    _ = polynomialAdd F (polynomialAdd F u (polynomialMul F q d)) r := by
      rw [polynomialAdd_comm hF (polynomialAdd_isPolynomialCode hF hqd hr) hu,
        polynomialAdd_assoc hF hu hqd hr]
    _ = polynomialAdd F (polynomialMul F (polynomialAdd F t q) d) r := by
      rw [polynomialMul_add_left hF ht hq hd]

end Jech.Chapter05.FieldGraph
