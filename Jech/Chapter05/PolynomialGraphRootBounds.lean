import Jech.Chapter05.PolynomialGraphMinimal
import Jech.Chapter05.InitialSegmentBounds
import Jech.Chapter05.PolynomialGraphTransportEvaluation

/-!
# Root bounds for coefficient graphs

The linear graph with constant term the negative of $a$ and leading
coefficient one evaluates to $x-a$. Consequently division at a root
$a$ leaves zero remainder. Every other root of the polynomial is then
a root of the quotient, so induction on the coefficient domain bounds
the original root set by a finite set.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private abbrev Code (F : V) := IsPolynomialCode (FieldGraph.carrier F) (FieldGraph.zero F)

private theorem dom_empty_graph : dom (empty : V) = empty := by
  apply ext
  intro i
  constructor
  · intro hi
    obtain ⟨a, ha⟩ := mem_dom.mp hi
    exact (not_mem_empty _ ha).elim
  · exact fun hi => (not_mem_empty i hi).elim

private theorem mem_one_eq_zero {i : V} (hi : i ∈ˢ vsucc (empty : V)) : i = empty := by
  rcases mem_vsucc.mp hi with h | h
  · exact (not_mem_empty _ h).elim
  · exact h

/-- **Source:** Jech, Chapter 5, linear polynomial division for the algebraic-closure application, p. 50.
**Definition:** The coefficient graph of the linear polynomial $X-a$.
**Rationale:** Its constant coefficient is the additive inverse of $a$
and its leading coefficient is one.
**Formalization:** It is a bounded graph on the actual two-element ordinal. -/
noncomputable def polynomialGraphLinear (F a : V) : V := by
  classical
  exact boundedGraph (vsucc (vsucc (empty : V))) (FieldGraph.carrier F)
    (fun i => if i = empty then FieldGraph.neg F a else FieldGraph.one F)

private theorem linear_function {F a : V} (hF : IsFieldGraph F) (ha : a ∈ˢ FieldGraph.carrier F) :
    IsFunctionFrom (polynomialGraphLinear F a) (vsucc (vsucc (empty : V))) (FieldGraph.carrier F) := by
  classical
  apply boundedGraph_isFunctionFrom
  intro i _
  by_cases h : i = empty
  · simp only [ite_eq_left h]
    exact hF.neg_closed ha
  · simp only [ite_eq_right h]
    exact hF.one_mem

/-- **Source:** Jech, Chapter 5, linear polynomial division for the algebraic-closure application, p. 50.
**Statement:** The linear graph has exactly the two expected coefficient indices.
**Proof:** Its bounded graph has an output for each of those indices.
**Formalization:** The domain is the successor of the one-element ordinal. -/
theorem dom_polynomialGraphLinear {F a : V} (hF : IsFieldGraph F) (ha : a ∈ˢ FieldGraph.carrier F) :
    dom (polynomialGraphLinear F a) = vsucc (vsucc (empty : V)) :=
  (linear_function hF ha).2.1

private theorem value_linear_zero {F a : V} (hF : IsFieldGraph F) (ha : a ∈ˢ FieldGraph.carrier F) :
    value (polynomialGraphLinear F a) empty = FieldGraph.neg F a := by
  classical
  simpa [polynomialGraphLinear] using
    (value_boundedGraph (F := fun i => if i = empty then FieldGraph.neg F a else FieldGraph.one F)
      (A := vsucc (vsucc (empty : V))) (B := FieldGraph.carrier F)
      (mem_vsucc.mpr (Or.inl (self_mem_vsucc (empty : V))))
      (by simpa using hF.neg_closed ha))

private theorem value_linear_one {F a : V} (hF : IsFieldGraph F) :
    value (polynomialGraphLinear F a) (vsucc empty) = FieldGraph.one F := by
  classical
  have hne : vsucc (empty : V) ≠ empty := ne_empty_of_mem (self_mem_vsucc empty)
  simpa only [polynomialGraphLinear, ite_eq_right hne] using
    (value_boundedGraph (F := fun i => if i = empty then FieldGraph.neg F a else FieldGraph.one F)
      (A := vsucc (vsucc (empty : V))) (B := FieldGraph.carrier F) (self_mem_vsucc (vsucc empty))
      (by rw [ite_eq_right hne]; exact hF.one_mem))

/-- **Source:** Jech, Chapter 5, linear polynomial division for the algebraic-closure application, p. 50.
**Statement:** The graph of $X-a$ is a normalized polynomial code.
**Proof:** Its second coefficient is the nonzero field unit.
**Formalization:** The coefficients and their exact domain belong to the original universe. -/
theorem polynomialGraphLinear_isPolynomialCode {F a : V}
    (hF : IsFieldGraph F) (ha : a ∈ˢ FieldGraph.carrier F) :
    Code F (polynomialGraphLinear F a) := by
  have hone := vsucc_mem_omega (empty_mem_omega (V := V))
  have hfn := linear_function hF ha
  refine ⟨mem_finiteSequences.mpr ⟨_, vsucc_mem_omega hone, hfn⟩, ?_⟩
  intro m hm hdom
  have he := hdom.symm.trans hfn.2.1
  have hi : m = vsucc (empty : V) := by
    rw [← (ordinal_natural hm).union_succ, he, (ordinal_natural hone).union_succ]
  rw [hi, value_linear_one hF]
  exact hF.zero_ne_one.symm

/-- **Source:** Jech, Chapter 5, linear polynomial division for the algebraic-closure application, p. 50.
**Statement:** Evaluating $X-a$ in its coefficient field gives the sum
of the point and the negative of $a$.
**Proof:** Two steps of the internal Horner recurrence give the expression.
**Formalization:** The identity coefficient embedding and both finite
histories are actual set-coded maps. -/
theorem polynomialGraphEvaluate_linear {F a x : V} (hF : IsFieldGraph F)
    (ha : a ∈ˢ FieldGraph.carrier F) (hx : x ∈ˢ FieldGraph.carrier F) :
    polynomialGraphEvaluate F (fieldGraphIdentity F) x (polynomialGraphLinear F a) =
      FieldGraph.add F (FieldGraph.neg F a) x := by
  let q := boundedGraph (vsucc (empty : V)) (FieldGraph.carrier F) (fun _ => FieldGraph.one F)
  have hq : IsFunctionFrom q (vsucc (empty : V)) (FieldGraph.carrier F) :=
    boundedGraph_isFunctionFrom (fun _ _ => hF.one_mem)
  have hq' : IsFunctionFrom q (dom q) (FieldGraph.carrier F) := hq.2.1.symm ▸ hq
  have hqn : dom q ∈ˢ (omega : V) := hq.2.1.symm ▸ vsucc_mem_omega empty_mem_omega
  have hqe : value q empty = FieldGraph.one F := value_boundedGraph (self_mem_vsucc empty) hF.one_mem
  have he := (fieldGraphIdentity_embedding hF).isInjectionFrom.1
  have hzero := (polynomialGraphZero_isPolynomialCode (FieldGraph.carrier F) (FieldGraph.zero F)).domain.2
  have hvq : polynomialGraphEvaluate F (fieldGraphIdentity F) x q = FieldGraph.one F := by
    have hdom : dom q = vsucc (dom (empty : V)) := by rw [dom_empty_graph, hq.2.1]
    have ht : ∀ i, i ∈ˢ dom (empty : V) → value q (vsucc i) = value empty i := by
      intro i hi
      exact (not_mem_empty i (dom_empty_graph (V := V) ▸ hi)).elim
    rw [polynomialGraphEvaluate_cons hF hx he ((dom_empty_graph (V := V)).symm ▸ empty_mem_omega) hq' hzero hdom ht,
      hqe, fieldGraphIdentity_value hF.one_mem, polynomialGraphEvaluate_zero_length hF hx he hzero dom_empty_graph,
      hF.mul_zero hx, hF.add_zero hF.one_mem]
  have hdom : dom (polynomialGraphLinear F a) = vsucc (dom q) := by
    rw [dom_polynomialGraphLinear hF ha, hq.2.1]
  have ht (i : V) (hi : i ∈ˢ dom q) : value (polynomialGraphLinear F a) (vsucc i) = value q i := by
    have hi0 : i = empty := mem_one_eq_zero (hq.2.1 ▸ hi)
    rw [hi0, value_linear_one (a := a) hF, hqe]
  rw [polynomialGraphEvaluate_cons hF hx he hqn (polynomialGraphLinear_isPolynomialCode hF ha).domain.2
    hq' hdom ht, value_linear_zero hF ha, fieldGraphIdentity_value (hF.neg_closed ha),
    hvq, hF.mul_one hx]

private theorem linear_root_iff {F a x : V} (hF : IsFieldGraph F)
    (ha : a ∈ˢ FieldGraph.carrier F) (hx : x ∈ˢ FieldGraph.carrier F) :
    polynomialGraphEvaluate F (fieldGraphIdentity F) x (polynomialGraphLinear F a) =
      FieldGraph.zero F ↔ x = a := by
  rw [polynomialGraphEvaluate_linear hF ha hx]
  constructor
  · intro h
    have he := congrArg (FieldGraph.add F a) h
    rw [← hF.add_assoc ha (hF.neg_closed ha) hx, hF.add_neg ha, hF.zero_add hx, hF.add_zero ha] at he
    exact he
  · rintro rfl
    rw [hF.add_comm (hF.neg_closed ha) ha, hF.add_neg ha]

/-- **Source:** Jech, Chapter 5, root bound in the algebraic-closure application, p. 50.
**Statement:** The root set of a nonzero polynomial graph injects
into its degree, using the evaluation laws.
**Proof:** At a root, divide by its linear polynomial. Evaluation makes
the remainder vanish there, and its smaller domain forces it to be
zero. Other roots inject into the degree of the quotient by induction.
Adjoining the one root adds at most one index.
**Formalization:** Roots are separated from the internal carrier.
The divisor, quotient, cardinal injection, and induction bound are set codes. -/
theorem polynomialGraph_roots_cardinalLE_degree_of_evaluation_laws {F p : V} (hF : IsFieldGraph F)
    (hp : Code F p) (hpne : p ≠ empty)
    (hadd : ∀ x, x ∈ˢ FieldGraph.carrier F → ∀ p q, Code F p → Code F q →
      polynomialGraphEvaluate F (fieldGraphIdentity F) x (FieldGraph.polynomialAdd F p q) =
        FieldGraph.add F (polynomialGraphEvaluate F (fieldGraphIdentity F) x p)
          (polynomialGraphEvaluate F (fieldGraphIdentity F) x q))
    (hmul : ∀ x, x ∈ˢ FieldGraph.carrier F → ∀ p q, Code F p → Code F q →
      polynomialGraphEvaluate F (fieldGraphIdentity F) x (FieldGraph.polynomialMul F p q) =
        FieldGraph.mul F (polynomialGraphEvaluate F (fieldGraphIdentity F) x p)
          (polynomialGraphEvaluate F (fieldGraphIdentity F) x q)) :
    CardinalLE (sep (FieldGraph.carrier F) (fun x =>
      polynomialGraphEvaluate F (fieldGraphIdentity F) x p = FieldGraph.zero F))
      (polynomialGraphDegree p) := by
  classical
  let eval (x p : V) := polynomialGraphEvaluate F (fieldGraphIdentity F) x p
  let roots (p : V) := sep (FieldGraph.carrier F) (fun x => eval x p = FieldGraph.zero F)
  have hID := fieldGraphIdentity_embedding hF
  have hEvalMem (x p : V) (hx : x ∈ˢ FieldGraph.carrier F) (hp : Code F p) :
      eval x p ∈ˢ FieldGraph.carrier F :=
    polynomialGraphEvaluate_mem hF hx hID.isInjectionFrom.1 hp.domain.1 hp.domain.2
  let P (n : V) := ∀ p, Code F p → p ≠ empty → dom p = n →
    CardinalLE (roots p) (polynomialGraphDegree p)
  suffices hall : ∀ n, n ∈ˢ (omega : V) → P n from hall _ hp.domain.1 p hp hpne rfl
  intro n hn
  apply (ordinal_omega (V := V)).wellOrder.induction P _ hn
  intro _ _ ih p hp hpne hpn
  by_cases hex : ∃ a, a ∈ˢ roots p
  · obtain ⟨a, ha⟩ := hex
    obtain ⟨haF, haz⟩ := mem_sep.mp ha
    let d := polynomialGraphLinear F a
    have hd := polynomialGraphLinear_isPolynomialCode hF haF
    have hdom := dom_polynomialGraphLinear hF haF
    have hone := vsucc_mem_omega (empty_mem_omega (V := V))
    have hdne : d ≠ empty := by
      intro h
      change dom d = vsucc (vsucc (empty : V)) at hdom
      rw [h, dom_empty_graph] at hdom
      exact vsucc_ne_empty _ hdom.symm
    obtain ⟨q, hq, r, hr, heq, hrsmall⟩ := FieldGraph.exists_polynomialDivision hF hp hd hdne
    have hqd := FieldGraph.polynomialMul_isPolynomialCode hF hq hd
    have hdz : eval a d = FieldGraph.zero F := (linear_root_iff hF haF haF).mpr rfl
    have hrz := congrArg (eval a) heq
    change eval a p = eval a (FieldGraph.polynomialAdd F (FieldGraph.polynomialMul F q d) r) at hrz
    have heAdd : eval a (FieldGraph.polynomialAdd F (FieldGraph.polynomialMul F q d) r) =
        FieldGraph.add F (eval a (FieldGraph.polynomialMul F q d)) (eval a r) :=
      hadd a haF (FieldGraph.polynomialMul F q d) r hqd hr
    have heMul : eval a (FieldGraph.polynomialMul F q d) =
        FieldGraph.mul F (eval a q) (eval a d) :=
      hmul a haF q d hq hd
    rw [haz, heAdd, heMul, hdz,
      hF.mul_zero (hEvalMem a q haF hq), hF.zero_add (hEvalMem a r haF hr)] at hrz
    have hr0 : r = empty := by
      rcases hrsmall with h | h
      · exact h
      · apply Classical.byContradiction
        intro hne
        have hpos := polynomialGraphEvaluate_positive_of_ne_empty hF hF hID haF hr hne hrz.symm
        rcases mem_vsucc.mp (hdom ▸ h) with hlt | he
        · exact not_mem_self _ ((ordinal_natural hone).transitive _ _ hlt hpos)
        · exact not_mem_self _ (he ▸ hpos)
    have hfactor : p = FieldGraph.polynomialMul F q d := by
      rw [heq, hr0, FieldGraph.polynomialAdd_zero hF hqd]
    have hqne : q ≠ empty := by
      intro he
      exact hpne (by rw [hfactor, he, FieldGraph.polynomialMul_zero_left hF hd])
    obtain ⟨hqω, hqdom⟩ := hq.degree_spec hqne
    have hqlt : dom q ∈ˢ dom p := by
      rw [hfactor, FieldGraph.dom_polynomialMul_of_successor hF hq hd hqω hone hqdom hdom,
        ordinalAdd_one, hqdom]
      exact self_mem_vsucc _
    have hqle := ih (dom q) hq.domain.1 (hpn ▸ hqlt) q hq hqne rfl
    have hpdeg : polynomialGraphDegree p = vsucc (polynomialGraphDegree q) := by
      unfold polynomialGraphDegree
      rw [hfactor, FieldGraph.dom_polynomialMul_of_successor hF hq hd hqω hone hqdom hdom,
        ordinalAdd_one, (ordinal_natural hqω).succ.union_succ]
      rfl
    rw [hpdeg]
    apply CardinalLE.trans (B := binUnion (roots q) (sing a)) (cardinalLE_of_subset ?_)
      (cardinalLE_adjoin_ordinal (ordinal_natural hqω) hqle a)
    intro x hx
    obtain ⟨hxF, hxz⟩ := mem_sep.mp hx
    have heval := congrArg (eval x) hfactor
    change eval x p = eval x (FieldGraph.polynomialMul F q d) at heval
    have heMul : eval x (FieldGraph.polynomialMul F q d) =
        FieldGraph.mul F (eval x q) (eval x d) := hmul x hxF q d hq hd
    rw [hxz, heMul] at heval
    rcases fieldGraph_mul_eq_zero hF (hEvalMem x q hxF hq) (hEvalMem x d hxF hd) heval.symm with h | h
    · exact mem_binUnion.mpr (Or.inl (mem_sep.mpr ⟨hxF, h⟩))
    · exact mem_binUnion.mpr (Or.inr (mem_sing.mpr ((linear_root_iff hF haF hxF).mp h)))
  · have he : roots p = empty := by
      apply ext
      intro x
      exact ⟨fun hx => (hex ⟨x, hx⟩).elim, fun hx => (not_mem_empty _ hx).elim⟩
    rw [he]
    exact cardinalLE_of_subset (empty_subset _)

/-- **Source:** Jech, Chapter 5, root bound in the algebraic-closure application, p. 50.
**Statement:** A nonzero polynomial graph has finitely many roots in
its coefficient field, using the evaluation laws.
**Proof:** Apply the root injection into the degree and transfer
Tarski finiteness along the inverse graph.
**Formalization:** The finite bound is a member of omega. -/
theorem polynomialGraph_roots_finite_of_evaluation_laws {F p : V} (hF : IsFieldGraph F)
    (hp : Code F p) (hpne : p ≠ empty)
    (hadd : ∀ x, x ∈ˢ FieldGraph.carrier F → ∀ p q, Code F p → Code F q →
      polynomialGraphEvaluate F (fieldGraphIdentity F) x (FieldGraph.polynomialAdd F p q) =
        FieldGraph.add F (polynomialGraphEvaluate F (fieldGraphIdentity F) x p)
          (polynomialGraphEvaluate F (fieldGraphIdentity F) x q))
    (hmul : ∀ x, x ∈ˢ FieldGraph.carrier F → ∀ p q, Code F p → Code F q →
      polynomialGraphEvaluate F (fieldGraphIdentity F) x (FieldGraph.polynomialMul F p q) =
        FieldGraph.mul F (polynomialGraphEvaluate F (fieldGraphIdentity F) x p)
          (polynomialGraphEvaluate F (fieldGraphIdentity F) x q)) :
    FiniteSet (sep (FieldGraph.carrier F) (fun x =>
      polynomialGraphEvaluate F (fieldGraphIdentity F) x p = FieldGraph.zero F)) := by
  obtain ⟨f, hf⟩ := polynomialGraph_roots_cardinalLE_degree_of_evaluation_laws hF hp hpne hadd hmul
  apply finiteSet_iff_tFinite.mpr
  apply tFinite_of_cover (tFinite_of_mem_omega (hp.degree_spec hpne).1) (value (inverse f))
  intro x hx
  exact ⟨value f x, function_value_mem hf.1 hx,
    value_inverse_of_pair hf.2 (pair_value_mem hf.1.1 (hf.1.2.1.symm ▸ hx))⟩

/-- **Source:** Jech, Chapter 5, root bound in the algebraic-closure application, p. 50.
**Statement:** A nonzero coefficient graph has finitely many roots in
any field into which the coefficient field embeds.
**Proof:** Transport coefficients along the embedding. It preserves
nonzeroness and evaluation, so use the root bound in the target field.
**Formalization:** The transported polynomial and the root set are
internal sets. -/
theorem polynomialGraph_roots_finite {F G e p : V}
    (hF : IsFieldGraph F) (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding F G e)
    (hp : Code F p) (hpne : p ≠ empty) :
    FiniteSet (sep (FieldGraph.carrier G) (fun x =>
      polynomialGraphEvaluate G e x p = FieldGraph.zero G)) := by
  let q := polynomialGraphMap e p
  have hq : Code G q := polynomialGraphMap_code hF he hp
  have hqne : q ≠ empty := polynomialGraphMap_ne_empty he hp hpne
  have hi := fieldGraphIdentity_embedding hG
  have hfin := polynomialGraph_roots_finite_of_evaluation_laws hG hq hqne
    (fun _ hx _ _ => polynomialGraphEvaluate_add hG hG hi hx)
    (fun _ hx _ _ => polynomialGraphEvaluate_mul hG hG hi hx)
  apply finiteSet_subset hfin
  intro x hx
  obtain ⟨hxG, hz⟩ := mem_sep.mp hx
  exact mem_sep.mpr ⟨hxG, (polynomialGraphEvaluate_mapCoefficients_identity hG he hxG hp).trans hz⟩

/-- **Source:** Jech, Chapter 5, size bound in the algebraic-closure application, p. 50.
**Statement:** An algebraic extension injects into the product of the base
polynomial codes with omega.
**Proof:** Every nonzero polynomial has a finite root fiber. The existing
finite-fiber labeling theorem assigns a polynomial and an internal index
to each algebraic point.
**Formalization:** The bound uses normalized coefficient graphs as codes.
**Axiom note:** The explicit Choice hypothesis supplies the family of labels. -/
theorem fieldGraphAlgebraic_cardinalLE {K F e : V}
    (hAC : AxiomOfChoice V) (hK : IsFieldGraph K) (hF : IsFieldGraph F)
    (he : IsFieldGraphEmbedding K F e) (ha : IsFieldGraphAlgebraic K F e) :
    CardinalLE (FieldGraph.carrier F)
      (prod (polynomialGraphSet (FieldGraph.carrier K) (FieldGraph.zero K)) omega) :=
  fieldGraphAlgebraic_cardinalLE_of_finiteRoots hAC ha
    (fun _ hp hpne => polynomialGraph_roots_finite hK hF he (mem_polynomialGraphSet.mp hp) hpne)

/-- **Source:** Jech, Chapter 5, size bound in the algebraic-closure application, p. 50.
**Statement:** The product of all finite base-field sequences with omega
also bounds the carrier of an algebraic extension.
**Proof:** Include the polynomial codes into the finite sequences and
compose the injection with the product inclusion.
**Formalization:** This form of the bound is a set available before
constructing the extension. -/
theorem fieldGraphAlgebraic_cardinalLE_finiteSequences {K F e : V}
    (hAC : AxiomOfChoice V) (hK : IsFieldGraph K) (hF : IsFieldGraph F)
    (he : IsFieldGraphEmbedding K F e) (ha : IsFieldGraphAlgebraic K F e) :
    CardinalLE (FieldGraph.carrier F) (prod (finiteSequences (FieldGraph.carrier K)) omega) := by
  refine (fieldGraphAlgebraic_cardinalLE hAC hK hF he ha).trans (cardinalLE_of_subset ?_)
  intro z hz
  obtain ⟨p, hp, n, hn, rfl⟩ := mem_prod.mp hz
  exact kpair_mem_prod.mpr ⟨(mem_polynomialGraphSet.mp hp).1, hn⟩

end Jech.Chapter05
