import Jech.Chapter05.FieldGraphSpanDependence
import Jech.Chapter05.PolynomialGraphEvaluationLaws
import Jech.Chapter02.FiniteOrdinalArithmetic

/-!
# Linear dependence in a finite graph span

To obtain a dependence, remove the first generator from the spanning
sequence. Write each vector as a multiple of that generator plus a
vector in the smaller span. Apply induction on two disjoint blocks
to cancel the smaller-span terms. If the first relation still has a
nonzero component at the removed generator, combine the two relations
to cancel that component. Their disjoint supports keep the combined
relation nonzero. At each stage the required block size doubles.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem projections_mem_prod {X Y p : V} (hp : p ∈ˢ prod X Y) :
    pairFirst p ∈ˢ X ∧ pairSecond p ∈ˢ Y := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
  rw [pairFirst_kpair, pairSecond_kpair]
  exact ⟨hx, hy⟩

private theorem member_in_span_empty {K F e s x : V} (hF : IsFieldGraph F)
    (hs : dom s = empty) (hx : InFieldGraphSpan K F e s x) : x = FieldGraph.zero F := by
  obtain ⟨c, _, he⟩ := hx
  rw [hs, fieldGraphLinearCombination, fieldGraphFiniteSum_zero hF] at he
  exact he.symm

private def SupportedRelation (K F e v n m length c : V) : Prop :=
  IsFunctionFrom c n (FieldGraph.carrier K) ∧
    (∀ i, i ∈ˢ n → i ∈ˢ m ∨ ¬ i ∈ˢ ordinalAdd m length → value c i = FieldGraph.zero K) ∧
    (∃ i, i ∈ˢ n ∧ value c i ≠ FieldGraph.zero K) ∧
    fieldGraphLinearCombination F e v c n = FieldGraph.zero F

private theorem existence_supportedRelation_empty {K F e s v n m : V}
    (hK : IsFieldGraph K) (hF : IsFieldGraph F) (he : IsFieldGraphEmbedding K F e)
    (hs : dom s = empty) (hn : n ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V))
    (hbound : ordinalAdd m (vsucc empty) ⊆ˢ n)
    (hspan : ∀ i, i ∈ˢ n → InFieldGraphSpan K F e s (value v i)) :
    ∃ c, SupportedRelation K F e v n m (vsucc empty) c := by
  classical
  let a (i : V) := if i = m then FieldGraph.one K else FieldGraph.zero K
  let c := boundedGraph n (FieldGraph.carrier K) a
  have ha : ∀ i, a i ∈ˢ FieldGraph.carrier K := by
    intro i
    by_cases h : i = m <;> simp [a, h, hK.one_mem, hK.zero_mem]
  have hc : IsFunctionFrom c n (FieldGraph.carrier K) :=
    boundedGraph_isFunctionFrom (fun i _ => ha i)
  have hmend : m ∈ˢ ordinalAdd m (vsucc empty) := by
    rw [ordinalAdd_one]
    exact self_mem_vsucc m
  have hmn := hbound _ hmend
  refine ⟨c, hc, ?_, ⟨m, hmn, ?_⟩, ?_⟩
  · intro i hi hout
    have hne : i ≠ m := by
      rintro rfl
      exact hout.elim (natural_not_mem_self hm) (fun h => h hmend)
    rw [value_boundedGraph hi (ha i), show a i = FieldGraph.zero K from by simp [a, hne]]
  · rw [value_boundedGraph hmn (ha m), show a m = FieldGraph.one K from by simp [a]]
    exact hK.zero_ne_one.symm
  · exact fieldGraphLinearCombination_zero_of_generators hF he hn hc
      (fun i hi => member_in_span_empty hF hs (hspan i hi))

private theorem split_span_family (hAC : AxiomOfChoice V) {K F e s v n k : V}
    (hF : IsFieldGraph F) (he : IsFieldGraphEmbedding K F e) (hk : k ∈ˢ (omega : V))
    (hs : IsFunctionFrom s (vsucc k) (FieldGraph.carrier F))
    (hspan : ∀ i, i ∈ˢ n → InFieldGraphSpan K F e s (value v i)) :
    let tail := boundedGraph k (FieldGraph.carrier F) (fun j => value s (vsucc j))
    ∃ a, IsFunctionFrom a n (FieldGraph.carrier K) ∧
      ∃ w, IsFunctionFrom w n (FieldGraph.carrier F) ∧
        (∀ i, i ∈ˢ n → InFieldGraphSpan K F e tail (value w i)) ∧
        ∀ i, i ∈ˢ n → value v i = FieldGraph.add F
          (FieldGraph.mul F (value e (value a i)) (value s empty)) (value w i) := by
  let tail := boundedGraph k (FieldGraph.carrier F) (fun j => value s (vsucc j))
  let eligible (i u : V) := InFieldGraphSpan K F e tail (pairSecond u) ∧
    value v i = FieldGraph.add F (FieldGraph.mul F (value e (pairFirst u)) (value s empty))
      (pairSecond u)
  obtain ⟨pairs, hpairs, heligible⟩ := hAC.select n (prod (FieldGraph.carrier K) (FieldGraph.carrier F))
    eligible (by
      intro i hi
      obtain ⟨a, w, ha, hw, hs', heq⟩ := fieldGraphSplitSpan hF he hk hs.2.1 hs (hspan i hi)
      refine ⟨kpair a w, kpair_mem_prod.mpr ⟨ha, hw⟩, ?_⟩
      simpa [eligible, pairFirst_kpair, pairSecond_kpair] using And.intro hs' heq)
  let av (i : V) := pairFirst (value pairs i)
  let wv (i : V) := pairSecond (value pairs i)
  have ha (i : V) (hi : i ∈ˢ n) : av i ∈ˢ FieldGraph.carrier K :=
    (projections_mem_prod (function_value_mem hpairs hi)).1
  have hw (i : V) (hi : i ∈ˢ n) : wv i ∈ˢ FieldGraph.carrier F :=
    (projections_mem_prod (function_value_mem hpairs hi)).2
  refine ⟨boundedGraph n (FieldGraph.carrier K) av, boundedGraph_isFunctionFrom ha,
    boundedGraph n (FieldGraph.carrier F) wv, boundedGraph_isFunctionFrom hw, ?_, ?_⟩
  · intro i hi
    rw [value_boundedGraph hi (hw i hi)]
    exact (heligible i hi).1
  · intro i hi
    rw [value_boundedGraph hi (ha i hi), value_boundedGraph hi (hw i hi)]
    exact (heligible i hi).2

private theorem tail_index {i k : V} (hk : k ∈ˢ (omega : V)) (hi : i ∈ˢ k) :
    vsucc i ∈ˢ vsucc k := by
  have ho := ordinal_natural hk
  rcases ((ho.mem hi).succ.subset_iff ho).mp (ho.succ_subset_iff.mpr hi) with h | h
  · exact mem_vsucc.mpr (Or.inr h)
  · exact mem_vsucc.mpr (Or.inl h)

private theorem mul_nonzero {F a b : V} (hF : IsFieldGraph F)
    (ha : a ∈ˢ FieldGraph.carrier F) (hb : b ∈ˢ FieldGraph.carrier F)
    (ha0 : a ≠ FieldGraph.zero F) (hb0 : b ≠ FieldGraph.zero F) :
    FieldGraph.mul F a b ≠ FieldGraph.zero F := by
  intro h
  have hi := hF.inv_closed hb
  have he := hF.mul_assoc ha hb hi
  rw [h, hF.zero_mul hi, hF.mul_inv_cancel hb hb0, hF.mul_one ha] at he
  exact ha0 he.symm

private theorem combine_relations {K F e n m length v s a w c d : V}
    (hK : IsFieldGraph K) (hF : IsFieldGraph F) (he : IsFieldGraphEmbedding K F e)
    (hn : n ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V)) (hl : length ∈ˢ (omega : V))
    (hs : s ∈ˢ FieldGraph.carrier F) (hv : IsFunctionFrom v n (FieldGraph.carrier F))
    (ha : IsFunctionFrom a n (FieldGraph.carrier K)) (hw : IsFunctionFrom w n (FieldGraph.carrier F))
    (hdecomp : ∀ i, i ∈ˢ n → value v i = FieldGraph.add F
      (FieldGraph.mul F (value e (value a i)) s) (value w i))
    (hc : SupportedRelation K F e w n m length c)
    (hd : SupportedRelation K F e w n (ordinalAdd m length) length d) :
    ∃ u, SupportedRelation K F e v n m (ordinalAdd length length) u := by
  classical
  let L := ordinalAdd m length
  let E := ordinalAdd L length
  have hL := ordinalAdd_mem_omega hm hl
  have hEE : ordinalAdd m (ordinalAdd length length) = E :=
    ordinalAdd_assoc (ordinal_natural hm) (ordinal_natural hl) (ordinal_natural hl)
  have hmL : m ⊆ˢ L := ordinalAdd_left_subset (ordinal_natural hm) (ordinal_natural hl)
  have hLE : L ⊆ˢ E := ordinalAdd_left_subset (ordinal_natural hL) (ordinal_natural hl)
  obtain ⟨hc, hcz, hcw, hcr⟩ := hc
  obtain ⟨hd, hdz, hdw, hdr⟩ := hd
  let ident := fieldGraphIdentity K
  have hident := fieldGraphIdentity_embedding hK
  let A := fieldGraphLinearCombination K ident a c n
  let B := fieldGraphLinearCombination K ident a d n
  have hA : A ∈ˢ FieldGraph.carrier K := fieldGraphLinearCombination_mem hK hident hn
    (fun _ hi => function_value_mem ha hi) (fun _ hi => function_value_mem hc hi)
  have hB : B ∈ˢ FieldGraph.carrier K := fieldGraphLinearCombination_mem hK hident hn
    (fun _ hi => function_value_mem ha hi) (fun _ hi => function_value_mem hd hi)
  have hcV : fieldGraphLinearCombination F e v c n = FieldGraph.mul F (value e A) s := by
    rw [fieldGraphLinearCombination_head_decomposition hK hF he hn hs hc ha hv hw hdecomp,
      hcr, hF.add_zero (hF.mul_closed (he.value_mem hA) hs)]
  have hdV : fieldGraphLinearCombination F e v d n = FieldGraph.mul F (value e B) s := by
    rw [fieldGraphLinearCombination_head_decomposition hK hF he hn hs hd ha hv hw hdecomp,
      hdr, hF.add_zero (hF.mul_closed (he.value_mem hB) hs)]
  by_cases hAz : A = FieldGraph.zero K
  · refine ⟨c, hc, ?_, hcw, ?_⟩
    · intro i hi hiout
      rw [hEE] at hiout
      exact hcz i hi (hiout.imp id (fun h h' => h (hLE _ h')))
    · rw [hcV, hAz, he.map_zero, hF.zero_mul hs]
  · let v' (i : V) := FieldGraph.add K (FieldGraph.mul K A (value d i))
        (FieldGraph.mul K (FieldGraph.neg K B) (value c i))
    let u := boundedGraph n (FieldGraph.carrier K) v'
    have hnegB := hK.neg_closed hB
    have hu (i : V) (hi : i ∈ˢ n) : v' i ∈ˢ FieldGraph.carrier K := hK.add_closed
      (hK.mul_closed hA (function_value_mem hd hi))
      (hK.mul_closed hnegB (function_value_mem hc hi))
    have huf : IsFunctionFrom u n (FieldGraph.carrier K) := boundedGraph_isFunctionFrom hu
    have huval (i : V) (hi : i ∈ˢ n) : value u i = v' i := value_boundedGraph hi (hu i hi)
    refine ⟨u, huf, ?_, ?_, ?_⟩
    · intro i hi hiout
      rw [hEE] at hiout
      have hcz' := hcz i hi (hiout.imp id (fun h h' => h (hLE _ h')))
      have hdz' := hdz i hi (hiout.imp (hmL i) id)
      rw [huval i hi]
      unfold v'
      rw [hcz', hdz', hK.mul_zero hA, hK.mul_zero hnegB, hK.add_zero hK.zero_mem]
    · obtain ⟨i, hi, hne⟩ := hdw
      have hiL : ¬ i ∈ˢ L := fun h => hne (hdz i hi (Or.inl h))
      refine ⟨i, hi, ?_⟩
      rw [huval i hi]
      unfold v'
      rw [hcz i hi (Or.inr hiL), hK.mul_zero hnegB, hK.add_zero (hK.mul_closed hA (function_value_mem hd hi))]
      exact mul_nonzero hK hA (function_value_mem hd hi) hAz hne
    · have heA := he.value_mem hA
      have heB := he.value_mem hB
      have heNB := he.value_mem hnegB
      rw [fieldGraphLinearCombination_mix hK hF he hn hv hc hd huf hA hnegB huval, hcV, hdV,
        ← hF.mul_assoc heA heB hs, ← hF.mul_assoc heNB heA hs, hF.mul_comm heNB heA,
        ← hF.add_mul (hF.mul_closed heA heB) (hF.mul_closed heA heNB) hs,
        ← hF.mul_add heA heB heNB, he.map_neg hB, hF.add_neg heB, hF.mul_zero heA, hF.zero_mul hs]

private theorem existence_supportedRelation {K F e : V} (hAC : AxiomOfChoice V)
    (hK : IsFieldGraph K) (hF : IsFieldGraph F) (he : IsFieldGraphEmbedding K F e)
    {k : V} (hk : k ∈ˢ (omega : V)) : ∃ length, length ∈ˢ (omega : V) ∧
      ∀ s v n m, IsFunctionFrom s k (FieldGraph.carrier F) → n ∈ˢ (omega : V) → m ∈ˢ (omega : V) →
        ordinalAdd m length ⊆ˢ n → IsFunctionFrom v n (FieldGraph.carrier F) →
        (∀ i, i ∈ˢ n → InFieldGraphSpan K F e s (value v i)) →
        ∃ c, SupportedRelation K F e v n m length c := by
  let P (k : V) : Prop := ∃ length, length ∈ˢ (omega : V) ∧
    ∀ s v n m, IsFunctionFrom s k (FieldGraph.carrier F) → n ∈ˢ (omega : V) → m ∈ˢ (omega : V) →
      ordinalAdd m length ⊆ˢ n → IsFunctionFrom v n (FieldGraph.carrier F) →
      (∀ i, i ∈ˢ n → InFieldGraphSpan K F e s (value v i)) →
      ∃ c, SupportedRelation K F e v n m length c
  apply natural_induction P _ _ hk
  · refine ⟨vsucc empty, vsucc_mem_omega empty_mem_omega, ?_⟩
    intro s v n m hs hn hm hb _ hsp
    exact existence_supportedRelation_empty hK hF he hs.2.1 hn hm hb hsp
  · intro k hk ih
    obtain ⟨length, hl, hSmall⟩ := ih
    refine ⟨ordinalAdd length length, ordinalAdd_mem_omega hl hl, ?_⟩
    intro s v n m hs hn hm hb hv hsp
    let tail := boundedGraph k (FieldGraph.carrier F) (fun j => value s (vsucc j))
    let L := ordinalAdd m length
    have hL := ordinalAdd_mem_omega hm hl
    have heq : ordinalAdd m (ordinalAdd length length) = ordinalAdd L length :=
      ordinalAdd_assoc (ordinal_natural hm) (ordinal_natural hl) (ordinal_natural hl)
    rw [heq] at hb
    have hbL := Subset.trans (ordinalAdd_left_subset (ordinal_natural hL) (ordinal_natural hl)) hb
    have htail : IsFunctionFrom tail k (FieldGraph.carrier F) :=
      boundedGraph_isFunctionFrom (fun _ hi => function_value_mem hs (tail_index hk hi))
    have hz := (ordinal_natural (vsucc_mem_omega hk)).zero_mem_iff.mpr
      (ne_empty_of_mem (self_mem_vsucc k))
    obtain ⟨a, ha, w, hw, hspan, hdecomp⟩ := split_span_family hAC hF he hk hs hsp
    obtain ⟨c, hc⟩ := hSmall tail w n m htail hn hm hbL hw hspan
    obtain ⟨d, hd⟩ := hSmall tail w n L htail hn hL hb hw hspan
    exact combine_relations hK hF he hn hm hl (function_value_mem hs hz) hv ha hw hdecomp hc hd

/-- **Source:** Jech, Chapter 5, finite-dimensional field arithmetic,
p. 50. **Statement:** If the values of an omega-sequence lie in the
span of a finite generator graph, then some finite restriction admits a
nonzero linear dependence. **Proof:** Eliminate one generator at a time
using relations on disjoint blocks of indices. **Formalization:** The
coefficients and their index bound form an actual finite function.
**Axiom note:** The explicit Choice hypothesis selects a decomposition
at each index of a finite block. -/
theorem fieldGraphFiniteSpan_dependence (hAC : AxiomOfChoice V) {K F e s v : V}
    (hK : IsFieldGraph K) (hF : IsFieldGraph F) (he : IsFieldGraphEmbedding K F e)
    (hsn : dom s ∈ˢ (omega : V)) (hs : IsFunctionFrom s (dom s) (FieldGraph.carrier F))
    (hv : IsFunctionFrom v omega (FieldGraph.carrier F))
    (hspan : ∀ i, i ∈ˢ (omega : V) → InFieldGraphSpan K F e s (value v i)) :
    ∃ n, n ∈ˢ (omega : V) ∧ ∃ c, IsFunctionFrom c n (FieldGraph.carrier K) ∧
      (∃ i, i ∈ˢ n ∧ value c i ≠ FieldGraph.zero K) ∧
      fieldGraphLinearCombination F e (restrict v n) c n = FieldGraph.zero F := by
  obtain ⟨n, hn, hb⟩ := existence_supportedRelation hAC hK hF he hsn
  have hsub := (ordinal_omega (V := V)).subset_of_mem hn
  have hv' := functionFrom_restrict_of_subset hv hsub
  have hsp' : ∀ i, i ∈ˢ n → InFieldGraphSpan K F e s (value (restrict v n) i) := by
    intro i hi
    rw [value_restrict hv.1 (hv.2.1.symm ▸ hsub _ hi) hi]
    exact hspan i (hsub _ hi)
  obtain ⟨c, hc, _, hne, hsum⟩ := hb s (restrict v n) n empty hs hn empty_mem_omega
    (by rw [ordinalAdd_zero_left (ordinal_natural hn)]; exact Subset.refl _) hv' hsp'
  exact ⟨n, hn, c, hc, hne, hsum⟩

/-- **Source:** Jech, Chapter 5, the algebraic-closure application, p. 50.
**Statement:** If the powers of an element lie in a fixed finite span,
it is algebraic. **Proof:** A nonzero dependence of the powers is an
annihilating coefficient sequence. Normalize that sequence to get a
nonzero polynomial code with the same value.
**Formalization:** The power, coefficient, and polynomial graphs use
internal ordinal indices. **Axiom note:** The dependence proof uses
the explicit Choice premise for bounded selections. -/
theorem IsFieldGraphAlgebraicElement.of_powers_in_span {K F e x s : V}
    (hAC : AxiomOfChoice V) (hK : IsFieldGraph K) (hF : IsFieldGraph F)
    (he : IsFieldGraphEmbedding K F e) (hx : x ∈ˢ FieldGraph.carrier F)
    (hsn : dom s ∈ˢ (omega : V)) (hs : IsFunctionFrom s (dom s) (FieldGraph.carrier F))
    (hspan : ∀ i, i ∈ˢ (omega : V) → InFieldGraphSpan K F e s (fieldGraphPower F x i)) :
    IsFieldGraphAlgebraicElement K F e x := by
  classical
  let v := boundedGraph (omega : V) (FieldGraph.carrier F) (fieldGraphPower F x)
  have hv : IsFunctionFrom v omega (FieldGraph.carrier F) :=
    boundedGraph_isFunctionFrom (fun _ hi => fieldGraphPower_mem hF hx hi)
  have hvval (i : V) (hi : i ∈ˢ (omega : V)) : value v i = fieldGraphPower F x i :=
    value_boundedGraph hi (fieldGraphPower_mem hF hx hi)
  obtain ⟨n, hn, c, hc, ⟨i, hi, hne⟩, hsum⟩ := fieldGraphFiniteSpan_dependence hAC hK hF he hsn hs hv
    (fun j hj => hvval j hj ▸ hspan j hj)
  have hrestrict := functionFrom_restrict_of_subset hv ((ordinal_omega (V := V)).subset_of_mem hn)
  have hpower := fieldGraphPowerSequence_isFunctionFrom hF hx hn
  have hgraph : restrict v n = fieldGraphPowerSequence F x n := by
    apply function_ext hrestrict.1 hpower.1 (hrestrict.2.1.trans hpower.2.1.symm)
    intro j hj
    have hjn := hrestrict.2.1 ▸ hj
    have hjw := omega_transitive _ _ hn hjn
    rw [value_restrict hv.1 (hv.2.1.symm ▸ hjw) hjn, hvval j hjw,
      fieldGraphPowerSequence_value hF hx hn hjn]
  let p := polynomialGraphNormalize (FieldGraph.zero K) c
  have hcfinite := mem_finiteSequences.mpr ⟨n, hn, hc⟩
  refine ⟨p, mem_polynomialGraphSet.mpr (polynomialGraphNormalize_isPolynomialCode hcfinite), ?_, ?_⟩
  · intro heq
    have hcoef := polynomialGraphCoefficient_normalize
      (z := FieldGraph.zero K) hcfinite i
    rw [show polynomialGraphNormalize (FieldGraph.zero K) c = empty from heq,
      polynomialGraphCoefficient_zero, polynomialGraphCoefficient, hc.2.1, ite_eq_left hi] at hcoef
    exact hne hcoef.symm
  · rw [show p = polynomialGraphNormalize (FieldGraph.zero K) c from rfl,
      polynomialGraphEvaluate_normalize hK hF he hx hcfinite,
      polynomialGraphEvaluate_eq_linearCombination hF he hx (hc.2.1.symm ▸ hn) (hc.2.1.symm ▸ hc),
      hc.2.1, ← hgraph]
    exact hsum

end Jech.Chapter05
