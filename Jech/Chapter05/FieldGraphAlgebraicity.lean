import Jech.Chapter05.FieldGraphEmbeddings
import Jech.Chapter05.FieldGraphExtensionPoset
import Jech.Chapter05.FiniteFiberBounds
import Jech.Chapter05.PolynomialGraphEvaluation

/-!
# Algebraicity in graph-coded fields

A point is algebraic if an actual nonzero finite coefficient graph
annihilates it through the given embedding. A field is algebraically
closed if every polynomial of positive degree has a root. Since
coefficient graphs are normalized, positive degree means that the
successor of the empty ordinal belongs to the coefficient domain.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** The identity embedding graph of an internal field code.
**Rationale:** Evaluation in the coefficient field itself uses this graph.
**Formalization:** Each graph pair repeats the same internal carrier member. -/
noncomputable def fieldGraphIdentity (F : V) : V :=
  Jech.Chapter01.graph (FieldGraph.carrier F) id

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The identity graph on an included carrier embeds its field
in the larger field.
**Proof:** Use agreement of the field operations on the smaller carrier.
**Formalization:** No separate assignment is inferred outside the smaller carrier. -/
theorem IsFieldGraphInclusion.identity_embedding {F G : V}
    (h : IsFieldGraphInclusion F G) (hF : IsFieldGraph F) (hG : IsFieldGraph G) :
    IsFieldGraphEmbedding F G (fieldGraphIdentity F) :=
  IsFieldGraphEmbedding.of_inclusion hF h.carrier h.zero_eq h.one_eq
    (h.add_eq hF hG) (h.mul_eq hF hG) (h.neg_eq hF hG) (h.inv_eq hF hG)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The identity graph embeds a field in itself.
**Proof:** Apply the embedding criterion to a reflexive inclusion.
**Formalization:** The graph has exact domain the field's carrier. -/
theorem fieldGraphIdentity_embedding {F : V} (hF : IsFieldGraph F) :
    IsFieldGraphEmbedding F F (fieldGraphIdentity F) :=
  (IsFieldGraphInclusion.refl F).identity_embedding hF hF

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The identity graph fixes members of the field carrier.
**Proof:** Evaluate the graph of the identity assignment on its domain.
**Formalization:** Outside the carrier this formula makes no claim. -/
theorem fieldGraphIdentity_value {F x : V} (hx : x ∈ˢ FieldGraph.carrier F) :
    value (fieldGraphIdentity F) x = x :=
  value_graph_on _ id hx

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** Algebraicity of a point over a base field means that a
nonzero polynomial code over the base vanishes at the point.
**Rationale:** Coefficients are mapped through the specified embedding graph.
**Formalization:** The empty normalized coefficient graph represents zero. -/
def IsFieldGraphAlgebraicElement (K F e x : V) : Prop :=
  ∃ p, p ∈ˢ polynomialGraphSet (FieldGraph.carrier K) (FieldGraph.zero K) ∧ p ≠ empty ∧
    polynomialGraphEvaluate F e x p = FieldGraph.zero F

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** An extension is algebraic when every point of its carrier
is algebraic over its base.
**Rationale:** The specified embedding records which copy of the base is used.
**Formalization:** Quantification is over the actual target-field set. -/
def IsFieldGraphAlgebraic (K F e : V) : Prop :=
  ∀ x, x ∈ˢ FieldGraph.carrier F → IsFieldGraphAlgebraicElement K F e x

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** An internal field is algebraically closed if every
normalized polynomial graph of positive degree has a root in it.
**Rationale:** The polynomial is evaluated using the field's identity graph.
**Formalization:** Positive degree means the internal index one is in the domain. -/
def IsFieldGraphAlgebraicallyClosed (F : V) : Prop :=
  ∀ p, p ∈ˢ polynomialGraphSet (FieldGraph.carrier F) (FieldGraph.zero F) →
    vsucc (empty : V) ∈ˢ dom p →
      ∃ x, x ∈ˢ FieldGraph.carrier F ∧
        polynomialGraphEvaluate F (fieldGraphIdentity F) x p = FieldGraph.zero F

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** An algebraic closure is an algebraic extension by an
algebraically closed field.
**Rationale:** The base is identified by a specified field embedding.
**Formalization:** The embedding and both field codes are set data. -/
structure IsFieldGraphAlgebraicClosure (K F e : V) : Prop where
  embedding : IsFieldGraphEmbedding K F e
  algebraic : IsFieldGraphAlgebraic K F e
  closed : IsFieldGraphAlgebraicallyClosed F

private theorem evaluate_map_aux {F G f e e' A B x p q : V}
    (hF : IsFieldGraph F) (hG : IsFieldGraph G) (hf : IsFieldGraphEmbedding F G f)
    (hx : x ∈ˢ FieldGraph.carrier F) (he : IsFunctionFrom e A (FieldGraph.carrier F))
    (he' : IsFunctionFrom e' B (FieldGraph.carrier G))
    (hn : dom p ∈ˢ (omega : V)) (hp : IsFunctionFrom p (dom p) A)
    (hq : IsFunctionFrom q (dom q) B) (hlen : dom q = dom p)
    (hcoeff : ∀ i, i ∈ˢ dom p →
      value e' (value q i) = value f (value e (value p i))) :
    value f (polynomialGraphEvaluate F e x p) =
      polynomialGraphEvaluate G e' (value f x) q := by
  have hx' := hf.value_mem hx
  have hqn : dom q ∈ˢ (omega : V) := hlen.symm ▸ hn
  let s := polynomialGraphHornerHistory F e x p
  let t := polynomialGraphHornerHistory G e' (value f x) q
  have hs := polynomialGraphHornerHistory_isFunctionFrom hF hx he hn hp
  have hall (i : V) (hi : i ∈ˢ (omega : V)) : i ∈ˢ vsucc (dom p) →
      value f (value s i) = value t i := by
    apply natural_induction (fun i => i ∈ˢ vsucc (dom p) → value f (value s i) = value t i) ?_ ?_ hi
    · intro _
      change value f (value (polynomialGraphHornerHistory F e x p) empty) =
        value (polynomialGraphHornerHistory G e' (value f x) q) empty
      rw [polynomialGraphHornerHistory_zero hF hx he hn hp,
        polynomialGraphHornerHistory_zero hG hx' he' hqn hq, hf.map_zero]
    · intro j _ ih hj
      have hj' : j ∈ˢ vsucc (dom p) :=
        (ordinal_natural (vsucc_mem_omega hn)).transitive _ _ hj (self_mem_vsucc j)
      have hdom : j ∈ˢ dom p := by
        rcases mem_vsucc.mp hj' with h | h
        · exact h
        · exact (not_mem_self _ (h ▸ hj)).elim
      have hdomq : j ∈ˢ dom q := hlen.symm ▸ hdom
      have hi := (finiteOrdinalReversal_value hn hdom).1
      have hc : value p (value (finiteOrdinalReversal (dom p)) j) ∈ˢ A :=
        function_value_mem hp hi
      have hv := function_value_mem hs hj'
      change value f (value (polynomialGraphHornerHistory F e x p) (vsucc j)) =
        value (polynomialGraphHornerHistory G e' (value f x) q) (vsucc j)
      rw [polynomialGraphHornerHistory_succ hF hx he hn hp hdom,
        polynomialGraphHornerHistory_succ hG hx' he' hqn hq hdomq,
        hf.map_add (function_value_mem he hc) (hF.mul_closed hx hv), hf.map_mul hx hv,
        ih hj', hlen, hcoeff _ hi]
  unfold polynomialGraphEvaluate
  rw [hlen]
  exact hall (dom p) hn (self_mem_vsucc _)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** An embedding commutes with polynomial evaluation when the
coefficient maps agree after composition.
**Proof:** Induct through the finite Horner graph, using preservation of
zero, addition, and multiplication.
**Formalization:** Each stage index, coefficient, and partial value is
read from an actual graph. -/
theorem polynomialGraphEvaluate_map {F G f e e' A x p : V}
    (hF : IsFieldGraph F) (hG : IsFieldGraph G) (hf : IsFieldGraphEmbedding F G f)
    (hx : x ∈ˢ FieldGraph.carrier F) (he : IsFunctionFrom e A (FieldGraph.carrier F))
    (he' : IsFunctionFrom e' A (FieldGraph.carrier G))
    (hcomp : ∀ a, a ∈ˢ A → value e' a = value f (value e a))
    (hn : dom p ∈ˢ (omega : V)) (hp : IsFunctionFrom p (dom p) A) :
    value f (polynomialGraphEvaluate F e x p) =
      polynomialGraphEvaluate G e' (value f x) p :=
  evaluate_map_aux hF hG hf hx he he' hn hp hp rfl
    (fun _ hi => hcomp _ (function_value_mem hp hi))

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Two coefficient graphs of the same length evaluate equally
if their mapped entries agree.
**Proof:** Apply preservation of Horner evaluation with the identity embedding.
**Formalization:** The domains and agreed entries belong to the actual graphs. -/
theorem polynomialGraphEvaluate_congr {F e e' A B x p q : V}
    (hF : IsFieldGraph F) (hx : x ∈ˢ FieldGraph.carrier F)
    (he : IsFunctionFrom e A (FieldGraph.carrier F))
    (he' : IsFunctionFrom e' B (FieldGraph.carrier F))
    (hn : dom p ∈ˢ (omega : V)) (hp : IsFunctionFrom p (dom p) A)
    (hq : IsFunctionFrom q (dom q) B) (hlen : dom q = dom p)
    (hcoeff : ∀ i, i ∈ˢ dom p → value e' (value q i) = value e (value p i)) :
    polynomialGraphEvaluate F e x p = polynomialGraphEvaluate F e' x q := by
  have h := evaluate_map_aux hF hF (fieldGraphIdentity_embedding hF) hx he he' hn hp hq hlen
    (fun i hi => (hcoeff i hi).trans (fieldGraphIdentity_value
      (function_value_mem he (function_value_mem hp hi))).symm)
  rwa [fieldGraphIdentity_value hx, fieldGraphIdentity_value
    (polynomialGraphEvaluate_mem hF hx he hn hp)] at h

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Embeddings preserve algebraicity over the base when the
base embedding is composed with them.
**Proof:** The same coefficient graph evaluates to the image of the old zero.
**Formalization:** The new base map is the internal composition of graphs. -/
theorem IsFieldGraphAlgebraicElement.map {K F G e f x : V}
    (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    (he : IsFieldGraphEmbedding K F e) (hf : IsFieldGraphEmbedding F G f)
    (hx : x ∈ˢ FieldGraph.carrier F) (ha : IsFieldGraphAlgebraicElement K F e x) :
    IsFieldGraphAlgebraicElement K G (compose f e) (value f x) := by
  obtain ⟨p, hp, hne, hroot⟩ := ha
  have hd := (mem_polynomialGraphSet.mp hp).domain
  refine ⟨p, hp, hne, ?_⟩
  rw [← polynomialGraphEvaluate_map hF hG hf hx he.isInjectionFrom.1 (hf.comp he).isInjectionFrom.1
    (fun _ ha => hf.value_comp he ha) hd.1 hd.2, hroot, hf.map_zero]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Algebraicity with respect to a literal inclusion persists
when that inclusion is enlarged.
**Proof:** The larger field agrees on all operations of the old one, so
the evaluation of the same witness remains zero.
**Formalization:** Each base embedding is its identity graph on the base. -/
theorem IsFieldGraphAlgebraicElement.of_inclusion {K F G x : V}
    (hK : IsFieldGraph K) (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    (hKF : IsFieldGraphInclusion K F) (hFG : IsFieldGraphInclusion F G)
    (hx : x ∈ˢ FieldGraph.carrier F)
    (ha : IsFieldGraphAlgebraicElement K F (fieldGraphIdentity K) x) :
    IsFieldGraphAlgebraicElement K G (fieldGraphIdentity K) x := by
  obtain ⟨p, hp, hne, hroot⟩ := ha
  have hd := (mem_polynomialGraphSet.mp hp).domain
  let e := hKF.identity_embedding hK hF
  let e' := (hKF.trans hFG).identity_embedding hK hG
  let f := hFG.identity_embedding hF hG
  have hcomp (a : V) (ha : a ∈ˢ FieldGraph.carrier K) :
      value (fieldGraphIdentity K) a = value (fieldGraphIdentity F) (value (fieldGraphIdentity K) a) :=
    (fieldGraphIdentity_value (e.value_mem ha)).symm
  have h := polynomialGraphEvaluate_map hF hG f hx e.isInjectionFrom.1 e'.isInjectionFrom.1
    hcomp hd.1 hd.2
  rw [hroot, f.map_zero, fieldGraphIdentity_value hx] at h
  exact ⟨p, hp, hne, h.symm⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Every image of a base point is algebraic over that base.
**Proof:** The coefficient graph with entries minus the point and one
evaluates to zero at the embedded point.
**Formalization:** All three finite graphs used to calculate the value are
bounded graphs on internal ordinals. -/
theorem fieldGraphImage_isAlgebraicElement {K F e a : V}
    (hK : IsFieldGraph K) (hF : IsFieldGraph F) (he : IsFieldGraphEmbedding K F e)
    (ha : a ∈ˢ FieldGraph.carrier K) :
    IsFieldGraphAlgebraicElement K F e (value e a) := by
  classical
  let K₀ := FieldGraph.carrier K
  let n₁ := vsucc (empty : V)
  let n₂ := vsucc n₁
  let coef (i : V) := if i = empty then FieldGraph.neg K a else FieldGraph.one K
  let p := boundedGraph n₂ K₀ coef
  let q := boundedGraph n₁ K₀ (fun _ => FieldGraph.one K)
  let r := boundedGraph (empty : V) K₀ (fun _ => FieldGraph.one K)
  have h₁ : n₁ ∈ˢ (omega : V) := vsucc_mem_omega empty_mem_omega
  have h₂ : n₂ ∈ˢ (omega : V) := vsucc_mem_omega h₁
  have hempty₁ : (empty : V) ∈ˢ n₁ := self_mem_vsucc _
  have hempty₂ : (empty : V) ∈ˢ n₂ := mem_vsucc.mpr (Or.inl hempty₁)
  have hlast : n₁ ∈ˢ n₂ := self_mem_vsucc _
  have h₁ne : n₁ ≠ empty := vsucc_ne_empty _
  have hfp : IsFunctionFrom p n₂ K₀ := by
    apply boundedGraph_isFunctionFrom
    intro i _
    by_cases hi : i = empty
    · simpa [coef, hi] using hK.neg_closed ha
    · simpa [coef, hi] using hK.one_mem
  have hfq : IsFunctionFrom q n₁ K₀ :=
    boundedGraph_isFunctionFrom (fun _ _ => hK.one_mem)
  have hfr : IsFunctionFrom r empty K₀ :=
    boundedGraph_isFunctionFrom (fun _ _ => hK.one_mem)
  have hpdom : dom p = n₂ := hfp.2.1
  have hqdom : dom q = n₁ := hfq.2.1
  have hrdom : dom r = empty := hfr.2.1
  have hfirstP : value p (empty : V) = FieldGraph.neg K a := by
    have h := value_boundedGraph (F := coef) hempty₂ (by simpa [coef] using hK.neg_closed ha)
    simpa only [coef, ite_true] using h
  have hlastP : value p n₁ = FieldGraph.one K := by
    have h := value_boundedGraph (F := coef) hlast (by simpa [coef, h₁ne] using hK.one_mem)
    simpa only [coef, ite_eq_right h₁ne] using h
  have hfirstQ : value q (empty : V) = FieldGraph.one K :=
    value_boundedGraph hempty₁ hK.one_mem
  have hcode : IsPolynomialCode K₀ (FieldGraph.zero K) p := by
    refine ⟨mem_finiteSequences.mpr ⟨n₂, h₂, hfp⟩, ?_⟩
    intro m _ hm
    have hmn : m = n₁ := by
      have hh : m ∈ˢ n₂ := hpdom ▸ (hm.symm ▸ self_mem_vsucc m)
      rcases mem_vsucc.mp hh with h | h
      · have hme : m = empty := by
          rcases mem_vsucc.mp h with hn | h
          · exact (not_mem_empty _ hn).elim
          · exact h
        have hf : n₂ = n₁ := by simpa only [hpdom, hme] using hm
        exact (not_mem_self _ (hf ▸ hlast)).elim
      · exact h
    rw [hmn, hlastP]
    exact hK.zero_ne_one.symm
  have hpne : p ≠ empty := by
    intro h
    have hh := pair_value_mem hfp.1 (hpdom.symm ▸ hempty₂)
    rw [h] at hh
    exact not_mem_empty _ hh
  have hx := he.value_mem ha
  have qr : dom q = vsucc (dom r) := by rw [hqdom, hrdom]
  have pq : dom p = vsucc (dom q) := by rw [hpdom, hqdom]
  have hpd : IsFunctionFrom p (dom p) K₀ := hpdom.symm ▸ hfp
  have hqd : IsFunctionFrom q (dom q) K₀ := hqdom.symm ▸ hfq
  have hrd : IsFunctionFrom r (dom r) K₀ := hrdom.symm ▸ hfr
  have hEvalR := polynomialGraphEvaluate_zero_length hF hx he.isInjectionFrom.1 hrd hrdom
  have hEvalQ : polynomialGraphEvaluate F e (value e a) q = FieldGraph.one F := by
    have htail (i : V) (hi : i ∈ˢ dom r) : value q (vsucc i) = value r i :=
      (not_mem_empty _ (hrdom ▸ hi)).elim
    rw [polynomialGraphEvaluate_cons hF hx he.isInjectionFrom.1 (hrdom.symm ▸ empty_mem_omega)
      hqd hrd qr htail, hfirstQ, he.map_one, hEvalR, hF.mul_zero hx, hF.add_zero hF.one_mem]
  have hEvalP : polynomialGraphEvaluate F e (value e a) p = FieldGraph.zero F := by
    have htail (i : V) (hi : i ∈ˢ dom q) : value p (vsucc i) = value q i := by
      have he : i = empty := by
        rcases mem_vsucc.mp (hqdom ▸ hi) with h | h
        · exact (not_mem_empty _ h).elim
        · exact h
      rw [he, hlastP, hfirstQ]
    rw [polynomialGraphEvaluate_cons hF hx he.isInjectionFrom.1 (hqdom.symm ▸ h₁)
      hpd hqd pq htail, hfirstP, he.map_neg ha, hEvalQ, hF.mul_one hx,
      hF.add_comm (hF.neg_closed hx) hx, hF.add_neg hx]
  exact ⟨p, mem_polynomialGraphSet.mpr hcode, hpne, hEvalP⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Each field is algebraic over itself via its identity graph.
**Proof:** Use the linear polynomial at each point.
**Formalization:** Evaluation of the identity graph fixes the carrier point. -/
theorem fieldGraphIdentity_isAlgebraic {F : V} (hF : IsFieldGraph F) :
    IsFieldGraphAlgebraic F F (fieldGraphIdentity F) := by
  intro x hx
  simpa only [fieldGraphIdentity_value hx] using
    fieldGraphImage_isAlgebraicElement hF hF (fieldGraphIdentity_embedding hF) hx

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** If nonzero polynomial graphs have finite root sets in an
algebraic extension, its carrier injects into the base's polynomial set
times omega.
**Proof:** Cover the extension by the fibers of the root relation and
use the finite-fiber coding theorem.
**Formalization:** Both the witness relation and the resulting injection
are graphs in the set universe.
**Axiom note:** Explicit Choice selects labels and finite-fiber injections. -/
theorem fieldGraphAlgebraic_cardinalLE_of_finiteRoots {K F e : V}
    (hAC : AxiomOfChoice V) (ha : IsFieldGraphAlgebraic K F e)
    (hFinite : ∀ p, p ∈ˢ polynomialGraphSet (FieldGraph.carrier K) (FieldGraph.zero K) →
      p ≠ empty →
        FiniteSet (sep (FieldGraph.carrier F) (fun x =>
          polynomialGraphEvaluate F e x p = FieldGraph.zero F))) :
    CardinalLE (FieldGraph.carrier F)
      (prod (polynomialGraphSet (FieldGraph.carrier K) (FieldGraph.zero K)) omega) := by
  let P := polynomialGraphSet (FieldGraph.carrier K) (FieldGraph.zero K)
  let E := FieldGraph.carrier F
  let R := sep (prod P E) (fun pair => pairFirst pair ≠ empty ∧
    polynomialGraphEvaluate F e (pairSecond pair) (pairFirst pair) = FieldGraph.zero F)
  have rel {p x : V} : kpair p x ∈ˢ R ↔
      p ∈ˢ P ∧ x ∈ˢ E ∧ p ≠ empty ∧ polynomialGraphEvaluate F e x p = FieldGraph.zero F := by
    simp only [R, mem_sep, kpair_mem_prod, pairFirst_kpair, pairSecond_kpair, and_assoc]
  apply cardinalLE_product_omega_of_finiteFibers (R := R) hAC
  · intro x hx
    obtain ⟨p, hp, hpne, hroot⟩ := ha x hx
    exact ⟨p, hp, rel.mpr ⟨hp, hx, hpne, hroot⟩⟩
  · intro p hp
    classical
    by_cases hn : p = empty
    · have eq : relationFiber E R p = empty := by
        apply ext
        intro x
        constructor
        · intro hx
          exact ((rel.mp (mem_relationFiber.mp hx).2).2.2.1 hn).elim
        · intro hx
          exact (not_mem_empty _ hx).elim
      rw [eq]
      exact empty_finiteSet
    · have eq : relationFiber E R p =
        sep E (fun x => polynomialGraphEvaluate F e x p = FieldGraph.zero F) := by
        apply ext
        intro x
        simp only [mem_relationFiber, mem_sep, rel]
        exact ⟨fun h => ⟨h.1, h.2.2.2.2⟩, fun h => ⟨h.1, hp, h.1, hn, h.2⟩⟩
      rw [eq]
      exact hFinite p hp hn

end Jech.Chapter05
