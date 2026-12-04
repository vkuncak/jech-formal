import Jech.Chapter05.PolynomialGraphDivision
import Jech.Chapter05.PolynomialGraphMinimal

/-!
# Bézout identities for an irreducible graph polynomial

Among the nonzero combinations of two polynomials, choose one on a
least coefficient domain. Division shows that it divides both
polynomials, since each remainder is another combination. If one
generator is irreducible and does not divide the other, the minimal
combination is a nonzero constant. Scaling by its inverse gives a
combination equal to one.
-/

namespace Jech.Chapter05.FieldGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

section Combinations

variable {A z o x y c d k : V} {plus times : V → V → V} {minus : V → V}

private def Combination (A : V) (plus times : V → V → V) (x y c : V) : Prop :=
  ∃ s, s ∈ˢ A ∧ ∃ t, t ∈ˢ A ∧ c = plus (times x s) (times y t)

private theorem combination_left (h : IsCommutativeRingOn A z o plus times minus)
    (hx : x ∈ˢ A) (hy : y ∈ˢ A) : Combination A plus times x y x := by
  refine ⟨o, h.one_mem, z, h.zero_mem, ?_⟩
  rw [h.mul_one hx, h.mul_zero hy, h.add_zero hx]

private theorem combination_right (h : IsCommutativeRingOn A z o plus times minus)
    (hx : x ∈ˢ A) (hy : y ∈ˢ A) : Combination A plus times x y y := by
  refine ⟨z, h.zero_mem, o, h.one_mem, ?_⟩
  rw [h.mul_zero hx, h.mul_one hy, h.zero_add hy]

private theorem combination_add (h : IsCommutativeRingOn A z o plus times minus)
    (hx : x ∈ˢ A) (hy : y ∈ˢ A) (hc : Combination A plus times x y c)
    (hd : Combination A plus times x y d) : Combination A plus times x y (plus c d) := by
  obtain ⟨s, hs, t, ht, rfl⟩ := hc
  obtain ⟨u, hu, v, hv, rfl⟩ := hd
  have hxs := h.mul_closed hx hs
  have hyt := h.mul_closed hy ht
  have hxu := h.mul_closed hx hu
  have hyv := h.mul_closed hy hv
  refine ⟨plus s u, h.add_closed hs hu, plus t v, h.add_closed ht hv, ?_⟩
  rw [h.mul_add hx hs hu, h.mul_add hy ht hv, h.add_assoc hxs hyt (h.add_closed hxu hyv),
    ← h.add_assoc hyt hxu hyv, h.add_comm hyt hxu, h.add_assoc hxu hyt hyv,
    ← h.add_assoc hxs hxu (h.add_closed hyt hyv)]

private theorem combination_mul (h : IsCommutativeRingOn A z o plus times minus)
    (hx : x ∈ˢ A) (hy : y ∈ˢ A) (hc : Combination A plus times x y c)
    (hk : k ∈ˢ A) : Combination A plus times x y (times c k) := by
  obtain ⟨s, hs, t, ht, rfl⟩ := hc
  refine ⟨times s k, h.mul_closed hs hk, times t k, h.mul_closed ht hk, ?_⟩
  rw [h.add_mul (h.mul_closed hx hs) (h.mul_closed hy ht) hk,
    h.mul_assoc hx hs hk, h.mul_assoc hy ht hk]

private theorem combination_neg (h : IsCommutativeRingOn A z o plus times minus)
    (hx : x ∈ˢ A) (hy : y ∈ˢ A) (hc : c ∈ˢ A) (hc' : Combination A plus times x y c) :
    Combination A plus times x y (minus c) := by
  have hm := h.neg_closed h.one_mem
  have hcm := h.mul_closed hc hm
  have hz : plus c (times c (minus o)) = z := by
    calc
      plus c (times c (minus o)) = plus (times c o) (times c (minus o)) :=
        congrArg (fun v => plus v (times c (minus o))) (h.mul_one hc).symm
      _ = z := by rw [← h.mul_add hc h.one_mem hm, h.add_neg h.one_mem, h.mul_zero hc]
  have he : minus c = times c (minus o) := by
    calc
      minus c = plus (minus c) (plus c (times c (minus o))) := by
        rw [hz, h.add_zero (h.neg_closed hc)]
      _ = times c (minus o) := by
        rw [← h.add_assoc (h.neg_closed hc) hc hcm, h.add_comm (h.neg_closed hc) hc,
          h.add_neg hc, h.zero_add hcm]
  rw [he]
  exact combination_mul h hx hy hc' hm

end Combinations

variable {F a d : V}

local notation "K" => carrier F
local notation "z" => zero F
local notation "Code" => IsPolynomialCode K z
local notation "P" => polynomialGraphSet K z
local notation "C" => Combination P (polynomialAdd F) (polynomialMul F)
local notation "coef" => polynomialGraphCoefficient z

/-- **Source:** Jech, Chapter 5, field polynomial arithmetic, p. 50.
**Statement:** Every nonzero constant polynomial graph has a
multiplicative inverse. **Proof:** Use the reciprocal of its sole
coefficient and the single-contribution convolution formula.
**Formalization:** Both polynomials are actual normalized graphs. -/
theorem polynomialMul_inv_of_constant (hF : IsFieldGraph F) (ha : Code a)
    (hane : a ≠ empty) (hconstant : ¬ vsucc (empty : V) ∈ˢ dom a) :
    ∃ b, Code b ∧ polynomialMul F a b = polynomialOne F := by
  classical
  have hdom := polynomialGraph_dom_eq_one_of_nonzero_of_nonpositive ha hane hconstant
  have h0a := hdom.symm ▸ self_mem_vsucc (empty : V)
  let c := coef a empty
  have hc := polynomialGraphCoefficient_mem hF.zero_mem ha empty
  have hcne : c ≠ z := by
    unfold c
    rw [polynomialGraphCoefficient, ite_eq_left h0a]
    exact ha.2 _ empty_mem_omega hdom
  let b := polynomialGraphConstant K z (inv F c)
  have hbc := hF.inv_closed hc
  have hb : Code b := polynomialGraphConstant_isPolynomialCode hbc
  have hzero : ∀ i, i ∈ˢ (omega : V) → i ≠ empty → coef a i = z := by
    intro i _ hi
    rw [polynomialGraphCoefficient, hdom, ite_eq_right (fun h =>
      (mem_vsucc.mp h).elim (not_mem_empty i) hi)]
  refine ⟨b, hb, ?_⟩
  apply polynomialGraph_ext (polynomialMul_isPolynomialCode hF ha hb) (polynomialOne_isPolynomialCode hF)
  intro i hi
  have he := coefficient_polynomialMul_single_left hF ha hb empty_mem_omega hi (a := c) rfl hzero
  rw [ordinalAdd_zero_left (ordinal_natural hi)] at he
  rw [he, coefficient_polynomialOne hF, show coef b i = _ from polynomialGraphCoefficient_constant hbc i]
  by_cases h : i = empty
  · simp only [ite_eq_left h]
    exact hF.mul_inv_cancel hc hcne
  · simp only [ite_eq_right h]
    exact hF.mul_zero hc

private theorem minimalCombination_divides (hF : IsFieldGraph F)
    (hR : IsCommutativeRingOn P empty (polynomialOne F) (polynomialAdd F)
      (polynomialMul F) (polynomialNeg F))
    (ha : Code a) (hd : Code d) {c x : V} (hc : Code c) (hcne : c ≠ empty)
    (hc' : C a d c) (hx : Code x) (hx' : C a d x)
    (hmin : ∀ r, Code r → C a d r → dom r ∈ˢ dom c → r = empty) :
    ∃ q, Code q ∧ x = polynomialMul F c q := by
  obtain ⟨q, hq, r, hr, he, hsmall⟩ := exists_polynomialDivision hF hx hc hcne
  have hA := mem_polynomialGraphSet.mpr ha
  have hD := mem_polynomialGraphSet.mpr hd
  have hQ := mem_polynomialGraphSet.mpr hq
  have hRr := mem_polynomialGraphSet.mpr hr
  have hM := hR.mul_closed hQ (mem_polynomialGraphSet.mpr hc)
  have hneg := hR.neg_closed hM
  have hmul : C a d (polynomialMul F q c) := by
    rw [polynomialMul_comm hF hq hc]
    exact combination_mul hR hA hD hc' hQ
  have hsub : r = polynomialAdd F x (polynomialNeg F (polynomialMul F q c)) := by
    rw [he, hR.add_comm hM hRr, hR.add_assoc hRr hM hneg, hR.add_neg hM, hR.add_zero hRr]
  have hr' : C a d r := hsub.symm ▸ combination_add hR hA hD hx'
    (combination_neg hR hA hD hM hmul)
  have hr0 : r = empty := hsmall.elim id (hmin r hr hr')
  refine ⟨q, hq, ?_⟩
  rw [he, hr0, polynomialAdd_zero hF (polynomialMul_isPolynomialCode hF hq hc),
    polynomialMul_comm hF hq hc]

/-- **Source:** Jech, Chapter 5, field construction for the algebraic-closure
application, p. 50. **Statement:** A polynomial and an irreducible
modulus that does not divide it admit a Bézout identity.
**Proof:** A nonzero combination on a least domain divides both. If it
were nonconstant, its cofactor in the irreducible modulus would be a
unit, contradicting nondivisibility. Invert the resulting constant.
**Formalization:** The set of domains is separated from $\omega$. -/
theorem polynomialBezout_of_irreducible (hF : IsFieldGraph F)
    (hd : IsIrreduciblePolynomialCode F d) (ha : Code a)
    (hnot : ¬ ∃ q, Code q ∧ a = polynomialMul F d q) :
    ∃ s, Code s ∧ ∃ t, Code t ∧
      polynomialAdd F (polynomialMul F a s) (polynomialMul F d t) = polynomialOne F := by
  have hR := polynomialRing_laws hF
  have hA := mem_polynomialGraphSet.mpr ha
  have hD := mem_polynomialGraphSet.mpr hd.1
  have hdne : d ≠ empty := by
    rintro rfl
    obtain ⟨v, hv⟩ := mem_dom.mp hd.2.1
    exact not_mem_empty _ hv
  let S := sep (omega : V) (fun n => ∃ c, Code c ∧ c ≠ empty ∧ dom c = n ∧ C a d c)
  have hS : ∃ n, n ∈ˢ S := ⟨dom d, mem_sep.mpr ⟨hd.1.domain.1, d, hd.1, hdne, rfl,
    combination_right hR hA hD⟩⟩
  obtain ⟨n, hn, hmin⟩ := omega_subset_has_minimal (X := S) sep_subset hS
  obtain ⟨c, hc, hcne, hcn, hc'⟩ := (mem_sep.mp hn).2
  have hmin' : ∀ r, Code r → C a d r → dom r ∈ˢ dom c → r = empty := by
    intro r hr hr' hrlt
    apply Classical.byContradiction
    intro hrne
    exact hmin _ (mem_sep.mpr ⟨hr.domain.1, r, hr, hrne, rfl, hr'⟩) (hcn ▸ hrlt)
  obtain ⟨q, hq, haq⟩ := minimalCombination_divides hF hR ha hd.1 hc hcne hc' ha
    (combination_left hR hA hD) hmin'
  obtain ⟨v, hv, hdv⟩ := minimalCombination_divides hF hR ha hd.1 hc hcne hc' hd.1
    (combination_right hR hA hD) hmin'
  have hconstant : ¬ vsucc (empty : V) ∈ˢ dom c := by
    rcases hd.2.2 c v hc hv hdv with h | h
    · exact h
    · have hvne : v ≠ empty := by
        rintro rfl
        exact hdne (hdv.trans (polynomialMul_zero_right hF hc))
      obtain ⟨b, hb, hunit⟩ := polynomialMul_inv_of_constant hF hv hvne h
      have hcd : c = polynomialMul F d b := by
        rw [hdv, polynomialMul_assoc hF hc hv hb, hunit, polynomialMul_one_right hF hc]
      exact (hnot ⟨polynomialMul F b q, polynomialMul_isPolynomialCode hF hb hq, by
        rw [haq, hcd, polynomialMul_assoc hF hd.1 hb hq]⟩).elim
  obtain ⟨b, hb, hunit⟩ := polynomialMul_inv_of_constant hF hc hcne hconstant
  have hcomb : C a d (polynomialOne F) := hunit ▸
    combination_mul hR hA hD hc' (mem_polynomialGraphSet.mpr hb)
  obtain ⟨s, hs, t, ht, he⟩ := hcomb
  exact ⟨s, mem_polynomialGraphSet.mp hs, t, mem_polynomialGraphSet.mp ht, he.symm⟩

/-- **Source:** Jech, Chapter 5, field construction for root adjunction,
p. 50. **Statement:** A polynomial of positive degree cannot divide one.
**Proof:** Multiplication by a nonzero factor adds its degree, so the
product is still nonconstant. **Formalization:** The domain comparison
and the test for positive degree use internal finite ordinals. -/
theorem polynomialOne_not_multiple (hF : IsFieldGraph F) (hd : Code d)
    (hpos : vsucc (empty : V) ∈ˢ dom d) :
    ¬ ∃ q, Code q ∧ polynomialOne F = polynomialMul F d q := by
  classical
  rintro ⟨q, hq, he⟩
  have hR := polynomialRing_laws hF
  have hqne : q ≠ empty := by
    rintro rfl
    exact hR.zero_ne_one (he.trans (polynomialMul_zero_right hF hd)).symm
  have hdne : d ≠ empty := by
    rintro rfl
    obtain ⟨v, hv⟩ := mem_dom.mp hpos
    exact not_mem_empty _ hv
  obtain ⟨ha, hda⟩ := hd.degree_spec hdne
  obtain ⟨hb, hqb⟩ := hq.degree_spec hqne
  have haO := ordinal_natural ha
  have hbO := ordinal_natural hb
  have hdsub := ordinalAdd_left_subset haO hbO
  have hlt : polynomialGraphDegree d ∈ˢ vsucc (ordinalAdd (polynomialGraphDegree d) (polynomialGraphDegree q)) := by
    rcases (haO.subset_iff (ordinal_add haO hbO)).mp hdsub with h | h
    · exact mem_vsucc.mpr (Or.inr h)
    · exact mem_vsucc.mpr (Or.inl h)
  have hsub := (ordinal_add haO hbO).succ.succ_subset_iff.mpr hlt
  have hone : vsucc (empty : V) ∈ˢ dom (polynomialOne F) :=
    (congrArg dom he).symm ▸ (dom_polynomialMul_of_successor hF hd hq ha hb hda hqb).symm ▸
      hsub _ (hda ▸ hpos)
  have honeSub := (polynomialOne_isPolynomialCode hF).dom_subset_of_coefficients
    (vsucc_mem_omega empty_mem_omega) (fun i _ hi => by
      have hne : i ≠ empty := fun h => hi (h.symm ▸ self_mem_vsucc empty)
      rw [coefficient_polynomialOne hF, ite_eq_right hne])
  exact not_mem_self _ (honeSub _ hone)

end Jech.Chapter05.FieldGraph
