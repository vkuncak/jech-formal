import Jech.Chapter05.PolynomialGraphDivision
import Jech.Chapter05.FieldGraphEmbeddings
import Jech.Chapter05.PolynomialGraphEvaluationMultiplicative

/-!
# Least-degree equations

Suppose a point satisfies a nonzero polynomial equation over a
coded subfield. A nonzero constant cannot vanish under an embedding.
The equations therefore have positive degrees, and their coefficient
lengths form a nonempty class of members of $\omega$. Their least
length gives an irreducible annihilator. Division by this chosen
polynomial shows why it divides every annihilator.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private abbrev Code (F : V) := IsPolynomialCode (FieldGraph.carrier F) (FieldGraph.zero F)

/-- **Source:** Jech, Chapter 5, polynomial equations for the algebraic-closure application, p. 50.
**Definition:** An irreducible polynomial code is nonconstant and admits
no factorization into two nonconstant codes.
**Rationale:** Over a field, nonzero constants are the units.
**Formalization:** Positive degree means the index one belongs to the
coefficient domain. Both factors use the actual multiplication of codes. -/
def IsIrreduciblePolynomialCode (F p : V) : Prop :=
  Code F p ∧ vsucc (empty : V) ∈ˢ dom p ∧
    ∀ a b, Code F a → Code F b → p = FieldGraph.polynomialMul F a b →
      ¬ vsucc (empty : V) ∈ˢ dom a ∨ ¬ vsucc (empty : V) ∈ˢ dom b

private theorem empty_dom_eq : dom (empty : V) = empty := by
  apply ext
  intro a
  constructor
  · intro h
    obtain ⟨b, hb⟩ := mem_dom.mp h
    exact (not_mem_empty _ hb).elim
  · exact fun h => (not_mem_empty a h).elim

/-- **Source:** Jech, Chapter 5, polynomial equations for the algebraic-closure application, p. 50.
**Statement:** The empty normalized polynomial evaluates to the target zero.
**Proof:** Its coefficient domain is empty.
**Formalization:** Evaluation uses the actual Horner history. -/
theorem polynomialGraphEvaluate_empty {F G e x : V}
    (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding F G e)
    (hx : x ∈ˢ FieldGraph.carrier G) :
    polynomialGraphEvaluate G e x empty = FieldGraph.zero G :=
  polynomialGraphEvaluate_zero_length hG hx he.isInjectionFrom.1
    (polynomialGraphZero_isPolynomialCode (FieldGraph.carrier F) (FieldGraph.zero F)).domain.2
    empty_dom_eq

/-- **Source:** Jech, Chapter 5, polynomial degrees in the algebraic-closure application, p. 50.
**Statement:** A nonzero polynomial without positive degree has just one
coefficient position.
**Proof:** A nonzero domain has a predecessor. A positive predecessor
would place the index one in the domain.
**Formalization:** The unique one-position domain is the successor of the empty ordinal. -/
theorem polynomialGraph_dom_eq_one_of_nonzero_of_nonpositive {F p : V}
    (hp : Code F p) (hne : p ≠ empty) (hn : ¬ vsucc (empty : V) ∈ˢ dom p) :
    dom p = vsucc (empty : V) := by
  have hneDom : dom p ≠ empty := by
    intro hd
    apply hne
    have hzero := (polynomialGraphZero_isPolynomialCode (FieldGraph.carrier F) (FieldGraph.zero F)).domain.2
    apply function_ext hp.domain.2.1 hzero.1 (hd.trans empty_dom_eq.symm)
    intro i hi
    exact (not_mem_empty _ (hd ▸ hi)).elim
  obtain ⟨d, hd, hdom⟩ := natural_is_successor hp.domain.1 hneDom
  suffices h : d = empty by rw [hdom, h]
  apply Classical.byContradiction
  intro hd0
  have hdo := ordinal_natural hd
  have hs : vsucc (empty : V) ⊆ˢ d := hdo.succ_subset_iff.mpr (hdo.zero_mem_iff.mpr hd0)
  rcases ((ordinal_empty (V := V)).succ.subset_iff hdo).mp hs with he | he
  · exact hn (hdom.symm ▸ mem_vsucc.mpr (Or.inr he))
  · exact hn (hdom.symm ▸ mem_vsucc.mpr (Or.inl he))

/-- **Source:** Jech, Chapter 5, polynomial equations for the algebraic-closure application, p. 50.
**Statement:** A nonzero polynomial annihilating an element over an
embedded field has positive degree.
**Proof:** A nonzero constant has just one coefficient, and its Horner
value is the image of that coefficient. Injectivity keeps it nonzero.
**Formalization:** The argument reads the one-term evaluation directly
from the internal history. -/
theorem polynomialGraphEvaluate_positive_of_ne_empty {F G e x p : V}
    (hF : IsFieldGraph F) (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding F G e)
    (hx : x ∈ˢ FieldGraph.carrier G) (hp : Code F p) (hpne : p ≠ empty)
    (hz : polynomialGraphEvaluate G e x p = FieldGraph.zero G) :
    vsucc (empty : V) ∈ˢ dom p := by
  apply Classical.byContradiction
  intro hn
  have hd := polynomialGraph_dom_eq_one_of_nonzero_of_nonpositive hp hpne hn
  have h0 : empty ∈ˢ dom p := hd.symm ▸ self_mem_vsucc empty
  obtain ⟨hfinite, hf⟩ := hp.domain
  have hrev : value (finiteOrdinalReversal (dom p)) empty = empty := by
    have h := (finiteOrdinalReversal_value hfinite h0).1
    rw [hd] at h
    rcases mem_vsucc.mp h with h | h
    · exact (not_mem_empty _ h).elim
    · simpa only [hd] using h
  have hc := function_value_mem hf h0
  have hv : polynomialGraphEvaluate G e x p = value e (value p empty) := by
    unfold polynomialGraphEvaluate
    conv => lhs; rw [hd]
    rw [polynomialGraphHornerHistory_succ hG hx he.isInjectionFrom.1 hfinite hf h0,
      polynomialGraphHornerHistory_zero hG hx he.isInjectionFrom.1 hfinite hf,
      hrev, hG.mul_zero hx, hG.add_zero (he.value_mem hc)]
  have hec : value p empty = FieldGraph.zero F :=
    he.isInjectionFrom.value_injective hc hF.zero_mem (hv.symm.trans (hz.trans he.map_zero.symm))
  exact hp.2 empty empty_mem_omega hd hec

/-- **Source:** Jech, Chapter 5, field arithmetic in root adjunction, p. 50.
**Statement:** If a product of two field elements is zero, one factor is zero.
**Proof:** If the first factor is nonzero, multiply by its reciprocal.
**Formalization:** The operations are evaluated in the field's set-coded graphs. -/
theorem fieldGraph_mul_eq_zero {F a b : V} (hF : IsFieldGraph F)
    (ha : a ∈ˢ FieldGraph.carrier F) (hb : b ∈ˢ FieldGraph.carrier F)
    (h : FieldGraph.mul F a b = FieldGraph.zero F) :
    a = FieldGraph.zero F ∨ b = FieldGraph.zero F := by
  classical
  by_cases he : a = FieldGraph.zero F
  · exact Or.inl he
  · apply Or.inr
    have hi := hF.inv_closed ha
    have hunit : FieldGraph.mul F (FieldGraph.inv F a) a = FieldGraph.one F :=
      (hF.mul_comm hi ha).trans (hF.mul_inv_cancel ha he)
    calc
      b = FieldGraph.mul F (FieldGraph.one F) b := (hF.one_mul hb).symm
      _ = FieldGraph.mul F (FieldGraph.mul F (FieldGraph.inv F a) a) b := by rw [hunit]
      _ = FieldGraph.mul F (FieldGraph.inv F a) (FieldGraph.mul F a b) := hF.mul_assoc hi ha hb
      _ = FieldGraph.zero F := by rw [h, hF.mul_zero hi]

/-- **Source:** Jech, Chapter 5, polynomial equations for the algebraic-closure application, p. 50.
**Statement:** Among the nonzero polynomial graphs annihilating a point,
one has minimum coefficient length.
**Proof:** Take the least natural satisfying the annihilator property.
**Formalization:** The length is an internal ordinal. Leastness is
retained as an explicit comparison with every other nonzero equation. -/
theorem exists_minimum_polynomialGraphAnnihilator {F G e x : V}
    (hF : IsFieldGraph F) (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding F G e)
    (hx : x ∈ˢ FieldGraph.carrier G)
    (hex : ∃ p, Code F p ∧ p ≠ empty ∧ polynomialGraphEvaluate G e x p = FieldGraph.zero G) :
    ∃ p, Code F p ∧ p ≠ empty ∧ vsucc (empty : V) ∈ˢ dom p ∧
      polynomialGraphEvaluate G e x p = FieldGraph.zero G ∧
      ∀ q, Code F q → q ≠ empty → polynomialGraphEvaluate G e x q = FieldGraph.zero G →
        dom q = dom p ∨ dom p ∈ˢ dom q := by
  let P (n : V) := ∃ p, Code F p ∧ p ≠ empty ∧
    polynomialGraphEvaluate G e x p = FieldGraph.zero G ∧ dom p = n
  have hn : ∃ n, n ∈ˢ (omega : V) ∧ P n := by
    obtain ⟨p, hp, hpne, hpz⟩ := hex
    exact ⟨dom p, hp.domain.1, p, hp, hpne, hpz, rfl⟩
  obtain ⟨m, _, ⟨p, hp, hpne, hpz, hdom⟩, hleast⟩ :=
    (ordinal_omega (V := V)).wellOrder.least_of_predicate P hn
  refine ⟨p, hp, hpne, polynomialGraphEvaluate_positive_of_ne_empty hF hG he hx hp hpne hpz, hpz, ?_⟩
  intro q hq hqne hqz
  rw [hdom]
  exact hleast _ hq.domain.1 ⟨q, hq, hqne, hqz, rfl⟩

private theorem pos_degree_ne_empty {p : V} (hp : vsucc (empty : V) ∈ˢ dom p) : p ≠ empty := by
  intro he
  rw [he, empty_dom_eq] at hp
  exact not_mem_empty _ hp

private theorem no_shorter_annihilator {F G e x p q : V} (hp : Code F p)
    (hmin : ∀ q, Code F q → q ≠ empty → polynomialGraphEvaluate G e x q = FieldGraph.zero G →
      dom q = dom p ∨ dom p ∈ˢ dom q)
    (hq : Code F q) (hqne : q ≠ empty) (hqz : polynomialGraphEvaluate G e x q = FieldGraph.zero G)
    (hlt : dom q ∈ˢ dom p) : False := by
  rcases hmin q hq hqne hqz with h | h
  · exact not_mem_self _ (h ▸ hlt)
  · exact (ordinal_natural hp.domain.1).mem_asymm hlt h

private theorem irreducible_of_minimum_polynomialGraphAnnihilator {F G e x p : V}
    (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding F G e) (hx : x ∈ˢ FieldGraph.carrier G)
    (hp : Code F p) (hppos : vsucc (empty : V) ∈ˢ dom p)
    (hpz : polynomialGraphEvaluate G e x p = FieldGraph.zero G)
    (hmin : ∀ q, Code F q → q ≠ empty → polynomialGraphEvaluate G e x q = FieldGraph.zero G →
      dom q = dom p ∨ dom p ∈ˢ dom q)
    (hprod : ∀ a b, Code F a → Code F b → vsucc (empty : V) ∈ˢ dom a →
      vsucc (empty : V) ∈ˢ dom b →
      dom a ∈ˢ dom (FieldGraph.polynomialMul F a b) ∧ dom b ∈ˢ dom (FieldGraph.polynomialMul F a b))
    (heval : ∀ a b, Code F a → Code F b →
      polynomialGraphEvaluate G e x (FieldGraph.polynomialMul F a b) =
        FieldGraph.mul G (polynomialGraphEvaluate G e x a) (polynomialGraphEvaluate G e x b)) :
    IsIrreduciblePolynomialCode F p := by
  refine ⟨hp, hppos, ?_⟩
  intro a b ha hb hab
  apply Classical.byContradiction
  intro hn
  have ha' : vsucc (empty : V) ∈ˢ dom a := Classical.byContradiction fun h => hn (Or.inl h)
  have hb' : vsucc (empty : V) ∈ˢ dom b := Classical.byContradiction fun h => hn (Or.inr h)
  obtain ⟨has, hbs⟩ := hprod a b ha hb ha' hb'
  rw [← hab] at has hbs
  rw [hab, heval a b ha hb] at hpz
  have hvalue (c : V) (hc : Code F c) := polynomialGraphEvaluate_mem hG hx he.isInjectionFrom.1
    hc.domain.1 hc.domain.2
  rcases fieldGraph_mul_eq_zero hG (hvalue a ha) (hvalue b hb) hpz with haz | hbz
  · exact no_shorter_annihilator hp hmin ha (pos_degree_ne_empty ha') haz has
  · exact no_shorter_annihilator hp hmin hb (pos_degree_ne_empty hb') hbz hbs

private theorem both_domains_lt_product {F a b : V} (hF : IsFieldGraph F)
    (ha : Code F a) (hb : Code F b) (ha1 : vsucc (empty : V) ∈ˢ dom a)
    (hb1 : vsucc (empty : V) ∈ˢ dom b) :
    dom a ∈ˢ dom (FieldGraph.polynomialMul F a b) ∧
      dom b ∈ˢ dom (FieldGraph.polynomialMul F a b) := by
  obtain ⟨haω, had⟩ := ha.degree_spec (pos_degree_ne_empty ha1)
  obtain ⟨hbω, hbd⟩ := hb.degree_spec (pos_degree_ne_empty hb1)
  let A := polynomialGraphDegree a
  let B := polynomialGraphDegree b
  have hA : A ≠ empty := by
    intro h
    have h' : polynomialGraphDegree a = empty := h
    rw [had, h'] at ha1
    exact not_mem_self _ ha1
  have hB : B ≠ empty := by
    intro h
    have h' : polynomialGraphDegree b = empty := h
    rw [hbd, h'] at hb1
    exact not_mem_self _ hb1
  have hAo := ordinal_natural haω
  have hBo := ordinal_natural hbω
  have ho := ordinal_natural (ordinalAdd_mem_omega haω hbω)
  have hleft : A ∈ˢ ordinalAdd A B := ordinalAdd_lt_of_ne_zero hAo hBo hB
  have hright : B ∈ˢ ordinalAdd A B := by
    rw [ordinalAdd_comm_finite haω hbω]
    exact ordinalAdd_lt_of_ne_zero hBo hAo hA
  have hs {i : V} (hi : i ∈ˢ ordinalAdd A B) : vsucc i ∈ˢ vsucc (ordinalAdd A B) := by
    have hsub := ho.succ_subset_iff.mpr hi
    rcases (((ho.mem hi).succ.subset_iff ho).mp hsub) with he | he
    · exact mem_vsucc.mpr (Or.inr he)
    · exact mem_vsucc.mpr (Or.inl he)
  rw [FieldGraph.dom_polynomialMul_of_successor hF ha hb haω hbω had hbd, had, hbd]
  exact ⟨hs hleft, hs hright⟩

/-- **Source:** Jech, Chapter 5, polynomial equations for the algebraic-closure application, p. 50.
**Statement:** An algebraic element has an irreducible annihilator that
divides every other equation of the element, using the evaluation laws.
**Proof:** Take the nonzero annihilator of least degree. A proper factor
would yield a shorter equation. Division of another equation by the
chosen one leaves a shorter remainder, which must vanish identically.
**Formalization:** All polynomials, including each quotient and remainder,
are normalized coefficient graphs. -/
theorem exists_polynomialGraph_minimalAnnihilator_of_evaluation_laws {F G e x : V}
    (hF : IsFieldGraph F) (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding F G e)
    (hx : x ∈ˢ FieldGraph.carrier G)
    (hadd : ∀ a b, Code F a → Code F b →
      polynomialGraphEvaluate G e x (FieldGraph.polynomialAdd F a b) =
        FieldGraph.add G (polynomialGraphEvaluate G e x a) (polynomialGraphEvaluate G e x b))
    (hmul : ∀ a b, Code F a → Code F b →
      polynomialGraphEvaluate G e x (FieldGraph.polynomialMul F a b) =
        FieldGraph.mul G (polynomialGraphEvaluate G e x a) (polynomialGraphEvaluate G e x b))
    (hex : ∃ p, Code F p ∧ p ≠ empty ∧ polynomialGraphEvaluate G e x p = FieldGraph.zero G) :
    ∃ p, IsIrreduciblePolynomialCode F p ∧ polynomialGraphEvaluate G e x p = FieldGraph.zero G ∧
      ∀ a, Code F a → polynomialGraphEvaluate G e x a = FieldGraph.zero G →
        ∃ q, Code F q ∧ a = FieldGraph.polynomialMul F q p := by
  obtain ⟨p, hp, hpne, hpos, hpz, hmin⟩ := exists_minimum_polynomialGraphAnnihilator hF hG he hx hex
  refine ⟨p, irreducible_of_minimum_polynomialGraphAnnihilator hG he hx hp hpos hpz hmin
    (fun _ _ ha hb ha' hb' => both_domains_lt_product hF ha hb ha' hb') hmul, hpz, ?_⟩
  intro a ha haz
  obtain ⟨q, hq, r, hr, heq, hrsmall⟩ := FieldGraph.exists_polynomialDivision hF ha hp hpne
  have hqp := FieldGraph.polynomialMul_isPolynomialCode hF hq hp
  have hqv := polynomialGraphEvaluate_mem hG hx he.isInjectionFrom.1 hq.domain.1 hq.domain.2
  have hrv := polynomialGraphEvaluate_mem hG hx he.isInjectionFrom.1 hr.domain.1 hr.domain.2
  have hrz := congrArg (polynomialGraphEvaluate G e x) heq
  rw [haz, hadd _ _ hqp hr, hmul _ _ hq hp, hpz, hG.mul_zero hqv, hG.zero_add hrv] at hrz
  have hr0 : r = empty := by
    rcases hrsmall with h | h
    · exact h
    · apply Classical.byContradiction
      intro hne
      exact no_shorter_annihilator hp hmin hr hne hrz.symm h
  refine ⟨q, hq, ?_⟩
  rw [heq, hr0, FieldGraph.polynomialAdd_zero hF hqp]

/-- **Source:** Jech, Chapter 5, factorization in the algebraic-closure application, p. 50.
**Statement:** Every nonconstant polynomial graph has an irreducible
factor, using associativity of polynomial multiplication.
**Proof:** Choose a positive-degree divisor of least length. Factoring
that divisor into two nonconstant polynomials would give a shorter
positive-degree divisor of the original polynomial.
**Formalization:** The irreducible divisor and its cofactor are actual
normalized polynomial graphs. -/
theorem exists_irreducible_polynomialGraph_factor_of_mul_assoc {F p : V}
    (hF : IsFieldGraph F) (hp : Code F p) (hp1 : vsucc (empty : V) ∈ˢ dom p)
    (hassoc : ∀ a b c, Code F a → Code F b → Code F c →
      FieldGraph.polynomialMul F (FieldGraph.polynomialMul F a b) c =
        FieldGraph.polynomialMul F a (FieldGraph.polynomialMul F b c)) :
    ∃ q t, IsIrreduciblePolynomialCode F q ∧ Code F t ∧ p = FieldGraph.polynomialMul F q t := by
  let P (n : V) := ∃ q t, Code F q ∧ Code F t ∧ vsucc (empty : V) ∈ˢ dom q ∧
    dom q = n ∧ p = FieldGraph.polynomialMul F q t
  have hP : ∃ n, n ∈ˢ (omega : V) ∧ P n := by
    refine ⟨dom p, hp.domain.1, p, FieldGraph.polynomialOne F, hp, FieldGraph.polynomialOne_isPolynomialCode hF,
      hp1, rfl, ?_⟩
    exact (FieldGraph.polynomialMul_one_right hF hp).symm
  obtain ⟨n, _, ⟨q, t, hq, ht, hq1, hqn, he⟩, hmin⟩ :=
    (ordinal_omega (V := V)).wellOrder.least_of_predicate P hP
  refine ⟨q, t, ⟨hq, hq1, ?_⟩, ht, he⟩
  intro a b ha hb hab
  apply Classical.byContradiction
  intro hn
  have ha1 : vsucc (empty : V) ∈ˢ dom a := Classical.byContradiction fun h => hn (Or.inl h)
  have hb1 : vsucc (empty : V) ∈ˢ dom b := Classical.byContradiction fun h => hn (Or.inr h)
  have hlt := (both_domains_lt_product hF ha hb ha1 hb1).1
  rw [← hab, hqn] at hlt
  have hv : P (dom a) := by
    refine ⟨a, FieldGraph.polynomialMul F b t, ha, FieldGraph.polynomialMul_isPolynomialCode hF hb ht,
      ha1, rfl, ?_⟩
    rw [he, hab, hassoc a b t ha hb ht]
  rcases hmin (dom a) ha.domain.1 hv with h | h
  · exact not_mem_self _ (h ▸ hlt)
  · exact ((ordinal_natural (hqn ▸ hq.domain.1)).mem_asymm hlt h)

/-- **Source:** Jech, Chapter 5, polynomial equations for the algebraic-closure application, p. 50.
**Statement:** Every algebraic point has an irreducible annihilator
that divides all its polynomial equations.
**Proof:** Apply least-degree selection and internal division, using the
verified addition and multiplication laws for graph evaluation.
**Formalization:** The annihilator, every tested equation, and each
quotient are normalized coefficient graphs. -/
theorem exists_polynomialGraph_minimalAnnihilator {F G e x : V}
    (hF : IsFieldGraph F) (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding F G e)
    (hx : x ∈ˢ FieldGraph.carrier G)
    (hex : ∃ p, Code F p ∧ p ≠ empty ∧ polynomialGraphEvaluate G e x p = FieldGraph.zero G) :
    ∃ p, IsIrreduciblePolynomialCode F p ∧ polynomialGraphEvaluate G e x p = FieldGraph.zero G ∧
      ∀ a, Code F a → polynomialGraphEvaluate G e x a = FieldGraph.zero G →
        ∃ q, Code F q ∧ a = FieldGraph.polynomialMul F q p :=
  exists_polynomialGraph_minimalAnnihilator_of_evaluation_laws hF hG he hx
    (fun _ _ => polynomialGraphEvaluate_add hF hG he hx)
    (fun _ _ => polynomialGraphEvaluate_mul hF hG he hx) hex

/-- **Source:** Jech, Chapter 5, factorization in the algebraic-closure application, p. 50.
**Statement:** Every nonconstant polynomial code has an irreducible factor.
**Proof:** Apply minimum divisor length to the verified associative
multiplication of coefficient graphs.
**Formalization:** The conclusion retains a normalized cofactor. -/
theorem exists_irreducible_polynomialGraph_factor {F p : V}
    (hF : IsFieldGraph F) (hp : Code F p) (hp1 : vsucc (empty : V) ∈ˢ dom p) :
    ∃ q t, IsIrreduciblePolynomialCode F q ∧ Code F t ∧ p = FieldGraph.polynomialMul F q t :=
  exists_irreducible_polynomialGraph_factor_of_mul_assoc hF hp hp1
    (fun _ _ _ => FieldGraph.polynomialMul_assoc hF)

end Jech.Chapter05
