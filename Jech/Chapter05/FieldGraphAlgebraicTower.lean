import Jech.Chapter03.Dedekind
import Jech.Chapter05.FieldGraphSetSpans
import Jech.Chapter05.FieldGraphPolynomialSpans
import Jech.Chapter05.FieldGraphAlgebraicInverse
import Jech.Chapter05.FieldGraphSubfields
import Jech.Chapter05.FieldGraphLinearDependence

/-!
# Transitivity of algebraic field extensions

A finite family of algebraic elements is contained in a field whose
underlying set is a finite span over the base. The same span bounds
the coefficients in a polynomial relation over the intermediate field.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem finite_range {s n A : V} (hs : IsFunctionFrom s n A)
    (hn : n ∈ˢ (omega : V)) : FiniteSet (ran s) := by
  apply finiteSet_of_cover (natural_finiteSet hn) (value s)
  intro y hy
  obtain ⟨i, hi⟩ := mem_ran.mp hy
  exact ⟨i, hs.2.1 ▸ mem_dom.mpr ⟨y, hi⟩, value_eq_of_pair hs.1 hi⟩

private theorem power_add {F a i j : V} (hF : IsFieldGraph F)
    (ha : a ∈ˢ FieldGraph.carrier F) (hi : i ∈ˢ (omega : V))
    (hj : j ∈ˢ (omega : V)) :
    fieldGraphPower F a (ordinalAdd i j) =
      FieldGraph.mul F (fieldGraphPower F a i) (fieldGraphPower F a j) := by
  have hp (n : V) (hn : n ∈ˢ (omega : V)) := fieldGraphPower_mem hF ha hn
  refine natural_induction (fun j => fieldGraphPower F a (ordinalAdd i j) =
    FieldGraph.mul F (fieldGraphPower F a i) (fieldGraphPower F a j)) ?_ ?_ hj
  · rw [ordinalAdd_zero, fieldGraphPower_zero hF ha, hF.mul_one (hp i hi)]
  · intro j hj ih
    rw [ordinalAdd_succ i (ordinal_natural hj), fieldGraphPower_succ hF ha (ordinalAdd_mem_omega hi hj),
      fieldGraphPower_succ hF ha hj, ih, ← hF.mul_assoc ha (hp i hi) (hp j hj),
      hF.mul_comm ha (hp i hi), hF.mul_assoc (hp i hi) ha (hp j hj)]

private theorem product_generator_bound {F A B : V} (hF : IsFieldGraph F)
    (hA : A ⊆ˢ FieldGraph.carrier F) (hB : B ⊆ˢ FieldGraph.carrier F) :
    fieldGraphProductGenerators F A B ⊆ˢ FieldGraph.carrier F := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_fieldGraphProductGenerators.mp hx
  exact hF.mul_closed (hA a ha) (hB b hb)

private theorem product_generator_finite {F A B : V} (hA : FiniteSet A) (hB : FiniteSet B) :
    FiniteSet (fieldGraphProductGenerators F A B) :=
  finiteSet_image (finiteSet_prod hA hB) _

private structure IsUnitalSpan (K F e S : V) : Prop where
  one_mem : FieldGraph.one F ∈ˢ fieldGraphSpan K F e S
  mul_mem : ∀ {a b}, a ∈ˢ fieldGraphSpan K F e S → b ∈ˢ fieldGraphSpan K F e S →
    FieldGraph.mul F a b ∈ˢ fieldGraphSpan K F e S

private theorem single_unital_span {K F e a : V} (hK : IsFieldGraph K) (hF : IsFieldGraph F)
    (he : IsFieldGraphEmbedding K F e) (ha : a ∈ˢ FieldGraph.carrier F)
    (halg : IsFieldGraphAlgebraicElement K F e a) :
    ∃ S, FiniteSet S ∧ S ⊆ˢ FieldGraph.carrier F ∧ IsUnitalSpan K F e S ∧
      a ∈ˢ fieldGraphSpan K F e S := by
  obtain ⟨p, hp, hpne, hpzero⟩ := halg
  have hp := mem_polynomialGraphSet.mp hp
  let d := polynomialGraphDegree p
  let s := fieldGraphPowerSequence F a d
  let S := ran s
  have hd : d ∈ˢ (omega : V) := (hp.degree_spec hpne).1
  have hs := fieldGraphPowerSequence_isFunctionFrom hF ha hd
  have hS : S ⊆ˢ FieldGraph.carrier F := hs.2.2
  have hpower (i : V) (hi : i ∈ˢ (omega : V)) :
      fieldGraphPower F a i ∈ˢ fieldGraphSpan K F e S :=
    InFieldGraphSpan.mem_setSpan hF he (hs.2.1.symm ▸ hd)
      ⟨hs.1, rfl, hs.2.2⟩ (fieldGraphPower_in_span_of_algebraic hK hF he ha hp hpne hpzero hi)
  have hone : FieldGraph.one F ∈ˢ fieldGraphSpan K F e S :=
    fieldGraphPower_zero hF ha ▸ hpower empty empty_mem_omega
  have hmul : ∀ {x y}, x ∈ˢ fieldGraphSpan K F e S → y ∈ˢ fieldGraphSpan K F e S →
      FieldGraph.mul F x y ∈ˢ fieldGraphSpan K F e S := by
    intro x y hx hy
    refine fieldGraphSpan_mul_mem_of_generators hF he hS hS
      (fieldGraphSpan_linearClosed hF he S) ?_ hx hy
    intro x hx y hy
    obtain ⟨i, hi⟩ := mem_ran.mp hx
    obtain ⟨j, hj⟩ := mem_ran.mp hy
    have hi' : i ∈ˢ d := hs.2.1 ▸ mem_dom.mpr ⟨x, hi⟩
    have hj' : j ∈ˢ d := hs.2.1 ▸ mem_dom.mpr ⟨y, hj⟩
    have hin := omega_transitive _ _ hd hi'
    have hjn := omega_transitive _ _ hd hj'
    rw [← value_eq_of_pair hs.1 hi, ← value_eq_of_pair hs.1 hj,
      fieldGraphPowerSequence_value hF ha hd hi', fieldGraphPowerSequence_value hF ha hd hj',
      ← power_add hF ha hin hjn]
    exact hpower _ (ordinalAdd_mem_omega hin hjn)
  refine ⟨S, finite_range hs hd, hS, ⟨hone, hmul⟩, ?_⟩
  have h := hpower (vsucc empty) (vsucc_mem_omega empty_mem_omega)
  rwa [fieldGraphPower_succ hF ha empty_mem_omega, fieldGraphPower_zero hF ha, hF.mul_one ha] at h

private theorem product_shuffle {F a b c d : V} (hF : IsFieldGraph F)
    (ha : a ∈ˢ FieldGraph.carrier F) (hb : b ∈ˢ FieldGraph.carrier F)
    (hc : c ∈ˢ FieldGraph.carrier F) (hd : d ∈ˢ FieldGraph.carrier F) :
    FieldGraph.mul F (FieldGraph.mul F a b) (FieldGraph.mul F c d) =
      FieldGraph.mul F (FieldGraph.mul F a c) (FieldGraph.mul F b d) := by
  rw [hF.mul_assoc ha hb (hF.mul_closed hc hd), ← hF.mul_assoc hb hc hd,
      hF.mul_comm hb hc, hF.mul_assoc hc hb hd, hF.mul_assoc ha hc (hF.mul_closed hb hd)]

private theorem product_unital_span {K F e A B : V} (hF : IsFieldGraph F)
    (he : IsFieldGraphEmbedding K F e)
    (hA : A ⊆ˢ FieldGraph.carrier F) (hB : B ⊆ˢ FieldGraph.carrier F)
    (hAr : IsUnitalSpan K F e A) (hBr : IsUnitalSpan K F e B) :
    IsUnitalSpan K F e (fieldGraphProductGenerators F A B) ∧
      fieldGraphSpan K F e A ⊆ˢ fieldGraphSpan K F e (fieldGraphProductGenerators F A B) ∧
      fieldGraphSpan K F e B ⊆ˢ fieldGraphSpan K F e (fieldGraphProductGenerators F A B) := by
  have hleft : fieldGraphSpan K F e A ⊆ˢ fieldGraphSpan K F e (fieldGraphProductGenerators F A B) := by
    intro x hx
    have h := fieldGraphSpan_mul_mem hF he hA hB hx hBr.one_mem
    rwa [hF.mul_one (mem_fieldGraphSpan.mp hx).1] at h
  have hright : fieldGraphSpan K F e B ⊆ˢ fieldGraphSpan K F e (fieldGraphProductGenerators F A B) := by
    intro x hx
    have h := fieldGraphSpan_mul_mem hF he hA hB hAr.one_mem hx
    rwa [hF.one_mul (mem_fieldGraphSpan.mp hx).1] at h
  refine ⟨⟨hleft _ hAr.one_mem, ?_⟩, hleft, hright⟩
  intro x y hx hy
  have hprod := product_generator_bound hF hA hB
  refine fieldGraphSpan_mul_mem_of_generators hF he hprod hprod
    (fieldGraphSpan_linearClosed hF he _) ?_ hx hy
  intro x hx y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_fieldGraphProductGenerators.mp hx
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_fieldGraphProductGenerators.mp hy
  rw [product_shuffle hF (hA a ha) (hB b hb) (hA c hc) (hB d hd)]
  exact fieldGraphSpan_mul_mem hF he hA hB
    (hAr.mul_mem (subset_fieldGraphSpan hA _ ha) (subset_fieldGraphSpan hA _ hc))
    (hBr.mul_mem (subset_fieldGraphSpan hB _ hb) (subset_fieldGraphSpan hB _ hd))

private theorem finite_unital_span {K F e T : V} (hK : IsFieldGraph K) (hF : IsFieldGraph F)
    (he : IsFieldGraphEmbedding K F e) (halg : IsFieldGraphAlgebraic K F e) (hT : FiniteSet T)
    (hsub : T ⊆ˢ FieldGraph.carrier F) :
    ∃ S, FiniteSet S ∧ S ⊆ˢ FieldGraph.carrier F ∧ IsUnitalSpan K F e S ∧ T ⊆ˢ fieldGraphSpan K F e S := by
  apply finiteSet_induction (fun T => T ⊆ˢ FieldGraph.carrier F →
    ∃ S, FiniteSet S ∧ S ⊆ˢ FieldGraph.carrier F ∧ IsUnitalSpan K F e S ∧ T ⊆ˢ fieldGraphSpan K F e S)
    ?_ ?_ hT hsub
  · intro _
    have hm : sing (FieldGraph.one F) ⊆ˢ FieldGraph.carrier F := by
      intro a ha
      exact (mem_sing.mp ha).symm ▸ hF.one_mem
    have hone := subset_fieldGraphSpan (K := K) (e := e) hm _ (mem_sing.mpr rfl)
    refine ⟨_, finiteSet_singleton _, hm, ⟨hone, ?_⟩, ?_⟩
    · intro a b ha hb
      refine fieldGraphSpan_mul_mem_of_generators hF he hm hm
        (fieldGraphSpan_linearClosed hF he _) ?_ ha hb
      intro a ha b hb
      rw [mem_sing.mp ha, mem_sing.mp hb, hF.mul_one hF.one_mem]
      exact hone
    · intro a ha
      exact (not_mem_empty a ha).elim
  · intro A a _ ih h
    have ha := h a (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)))
    obtain ⟨S, hSf, hSb, hSr, hAs⟩ := ih (fun x hx => h x (mem_binUnion.mpr (Or.inl hx)))
    obtain ⟨R, hRf, hRb, hRr, haR⟩ := single_unital_span hK hF he ha (halg a ha)
    obtain ⟨hm, hleft, hright⟩ := product_unital_span hF he hSb hRb hSr hRr
    refine ⟨_, product_generator_finite hSf hRf, product_generator_bound hF hSb hRb, hm, ?_⟩
    intro x hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact hleft x (hAs x hx)
    · exact (mem_sing.mp hx).symm ▸ hright a haR

private theorem mul_neg_one {F a : V} (hF : IsFieldGraph F)
    (ha : a ∈ˢ FieldGraph.carrier F) :
    FieldGraph.mul F (FieldGraph.neg F (FieldGraph.one F)) a = FieldGraph.neg F a := by
  have hone := hF.one_mem
  have hno := hF.neg_closed hone
  have hna := hF.neg_closed ha
  have hma := hF.mul_closed hno ha
  have hadd := congrArg (FieldGraph.mul F a) (hF.add_neg hone)
  rw [hF.mul_add ha hone hno, hF.mul_one ha, hF.mul_comm ha hno, hF.mul_zero ha] at hadd
  have h := congrArg (FieldGraph.add F (FieldGraph.neg F a)) (hadd.trans (hF.add_neg ha).symm)
  rw [← hF.add_assoc hna ha hma, ← hF.add_assoc hna ha hna,
    hF.add_comm hna ha, hF.add_neg ha, hF.zero_add hma, hF.zero_add hna] at h
  exact h

private theorem span_subfield {K F e S : V} (hK : IsFieldGraph K) (hF : IsFieldGraph F)
    (he : IsFieldGraphEmbedding K F e) (ha : IsFieldGraphAlgebraic K F e)
    (hS : IsUnitalSpan K F e S) : FieldGraph.Subcarrier F (fieldGraphSpan K F e S) := by
  let W := fieldGraphSpan K F e S
  have hW : IsFieldGraphLinearClosed K F e W := fieldGraphSpan_linearClosed hF he S
  have hb (a : V) (ha : a ∈ˢ FieldGraph.carrier K) : value e a ∈ˢ W := by
    have h := hW.scale_mem ha hS.one_mem
    rwa [hF.mul_one (he.value_mem ha)] at h
  refine ⟨hW.subset, hW.zero_mem, hS.one_mem, hW.add_mem, hS.mul_mem, ?_, ?_⟩
  · intro a ha
    have hm := hW.scale_mem (hK.neg_closed hK.one_mem) ha
    rwa [he.map_neg hK.one_mem, he.map_one, mul_neg_one hF (hW.subset a ha)] at hm
  · intro a h
    exact fieldGraph_inverse_mem_of_algebraic hK hF he hW.subset hb hW.add_mem hS.mul_mem h
      (ha a (hW.subset a h))

private theorem directImage_carrier {F G g T : V} (hg : IsFieldGraphEmbedding F G g)
    (hT : T ⊆ˢ FieldGraph.carrier F) : directImage g T ⊆ˢ FieldGraph.carrier G := by
  intro b hb
  obtain ⟨a, ha, hab⟩ := mem_directImage.mp hb
  rw [← value_eq_of_pair hg.function hab]
  exact hg.value_mem (hT a ha)

private theorem restrict_polynomial {F W p : V}
    (hp : IsPolynomialCode (FieldGraph.carrier F) (FieldGraph.zero F) p)
    (hW : ran p ⊆ˢ W) :
    IsPolynomialCode (FieldGraph.carrier (FieldGraph.restrictCarrier F W))
      (FieldGraph.zero (FieldGraph.restrictCarrier F W)) p := by
  rw [FieldGraph.restrictCarrier_carrier, FieldGraph.restrictCarrier_zero]
  exact ⟨mem_finiteSequences.mpr ⟨dom p, hp.domain.1, ⟨hp.domain.2.1, rfl, hW⟩⟩, hp.2⟩

private theorem scale_product_span {K F G e g S T a y : V} (hF : IsFieldGraph F)
    (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding K F e)
    (hg : IsFieldGraphEmbedding F G g) (hS : S ⊆ˢ FieldGraph.carrier F)
    (hT : T ⊆ˢ FieldGraph.carrier G) (hSr : IsUnitalSpan K F e S)
    (ha : a ∈ˢ fieldGraphSpan K F e S)
    (hy : y ∈ˢ fieldGraphSpan K G (compose g e) (fieldGraphProductGenerators G (directImage g S) T)) :
    FieldGraph.mul G (value g a) y ∈ˢ
      fieldGraphSpan K G (compose g e) (fieldGraphProductGenerators G (directImage g S) T) := by
  let E := fieldGraphProductGenerators G (directImage g S) T
  have hge := hg.comp he
  have hSg := directImage_carrier hg hS
  have hE := product_generator_bound hG hSg hT
  have haF := (mem_fieldGraphSpan.mp ha).1
  have hbG := hg.value_mem haF
  have hsing : sing (value g a) ⊆ˢ FieldGraph.carrier G :=
    fun b hb => (mem_sing.mp hb).symm ▸ hbG
  refine fieldGraphSpan_mul_mem_of_generators hG hge hsing hE
    (fieldGraphSpan_linearClosed hG hge E) ?_
    (subset_fieldGraphSpan hsing _ (mem_sing.mpr rfl)) hy
  intro b hb z hz
  rw [mem_sing.mp hb]
  obtain ⟨c, hc, t, ht, rfl⟩ := mem_fieldGraphProductGenerators.mp hz
  obtain ⟨s, hs, hsc⟩ := mem_directImage.mp hc
  have hmap := fieldGraphSpan_map hF he hg hS (hSr.mul_mem ha (subset_fieldGraphSpan hS s hs))
  rw [hg.map_mul haF (hS s hs), value_eq_of_pair hg.function hsc] at hmap
  rw [← hG.mul_assoc hbG (hSg c hc) (hT t ht)]
  exact fieldGraphSpan_mul_mem hG hge hSg hT hmap (subset_fieldGraphSpan hT t ht)

private theorem lift_tower_span {K F G e g S T x : V} (hF : IsFieldGraph F)
    (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding K F e)
    (hg : IsFieldGraphEmbedding F G g) (hS : S ⊆ˢ FieldGraph.carrier F)
    (hT : T ⊆ˢ FieldGraph.carrier G) (hSr : IsUnitalSpan K F e S)
    (hi : IsFieldGraphEmbedding (FieldGraph.restrictCarrier F (fieldGraphSpan K F e S)) F
      (graph (fieldGraphSpan K F e S) id))
    (hx : x ∈ˢ fieldGraphSpan (FieldGraph.restrictCarrier F (fieldGraphSpan K F e S)) G
      (compose g (graph (fieldGraphSpan K F e S) id)) T) :
    x ∈ˢ fieldGraphSpan K G (compose g e) (fieldGraphProductGenerators G (directImage g S) T) := by
  let W := fieldGraphSpan K F e S
  let D := FieldGraph.restrictCarrier F W
  let E := fieldGraphProductGenerators G (directImage g S) T
  let U := fieldGraphSpan K G (compose g e) E
  have hge := hg.comp he
  have hU := fieldGraphSpan_linearClosed hG hge E
  have hD : IsFieldGraphLinearClosed D G (compose g (graph W id)) U := by
    refine ⟨hU.subset, hU.zero_mem, hU.add_mem, ?_⟩
    intro a y ha hy
    have haW : a ∈ˢ W := by simpa only [D, FieldGraph.restrictCarrier_carrier] using ha
    rw [hg.value_comp hi ha, value_graph_on W id haW, id]
    exact scale_product_span hF hG he hg hS hT hSr haW hy
  have hTU : T ⊆ˢ U := by
    intro t ht
    have hone := fieldGraphSpan_map hF he hg hS hSr.one_mem
    rw [hg.map_one] at hone
    have hmul := fieldGraphSpan_mul_mem hG hge (directImage_carrier hg hS) hT hone
      (subset_fieldGraphSpan hT t ht)
    rwa [hG.one_mul (hT t ht)] at hmul
  exact fieldGraphSpan_minimal hD hTU x hx

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** A composite of two algebraic field embeddings is algebraic.
**Proof:** The finitely many coefficients in an equation for a point
generate a finite-span subfield over the base. The equation bounds the
powers of the point over that subfield, so their products with a finite
set of generators for the subfield bound them over the original base.
Finite linear dependence gives the required equation over that base.
**Formalization:** Field carriers, coefficients, products of generators,
exponents, and the final dependence all use internal sets and graphs. -/
theorem IsFieldGraphAlgebraic.comp {K F G e g : V} (hAC : AxiomOfChoice V)
    (hK : IsFieldGraph K) (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    (he : IsFieldGraphEmbedding K F e) (hg : IsFieldGraphEmbedding F G g)
    (ha : IsFieldGraphAlgebraic K F e) (hb : IsFieldGraphAlgebraic F G g) :
    IsFieldGraphAlgebraic K G (compose g e) := by
  intro x hx
  obtain ⟨p, hp, hpne, hpzero⟩ := hb x hx
  have hp := mem_polynomialGraphSet.mp hp
  obtain ⟨S, hSf, hS, hSr, hcoeff⟩ := finite_unital_span hK hF he ha
    (finite_range hp.domain.2 hp.domain.1) hp.domain.2.2.2
  let W := fieldGraphSpan K F e S
  let D := FieldGraph.restrictCarrier F W
  let j := compose g (graph W id)
  have hW : FieldGraph.Subcarrier F W := span_subfield hK hF he ha hSr
  have hD : IsFieldGraph D := hW.isFieldGraph_restrictCarrier hF
  have hi := hW.inclusion_restrictCarrier hF
  have hj : IsFieldGraphEmbedding D G j := hg.comp hi
  have hpD := restrict_polynomial hp hcoeff
  have hpzeroD : polynomialGraphEvaluate G j x p = FieldGraph.zero G := by
    rw [← hpzero]
    symm
    refine polynomialGraphEvaluate_congr hG hx hg.isInjectionFrom.1 hj.isInjectionFrom.1
      hp.domain.1 hp.domain.2 hpD.domain.2 rfl ?_
    intro i hin
    have hpi : value p i ∈ˢ W := hcoeff _ (mem_ran.mpr ⟨i, pair_value_mem hp.domain.2.1 hin⟩)
    have hpiD : value p i ∈ˢ FieldGraph.carrier D := by
      simpa only [D, FieldGraph.restrictCarrier_carrier] using hpi
    rw [hg.value_comp hi hpiD, value_graph_on W id hpi, id]
  let d := polynomialGraphDegree p
  let s := fieldGraphPowerSequence G x d
  let T := ran s
  let E := fieldGraphProductGenerators G (directImage g S) T
  have hd : d ∈ˢ (omega : V) := (hp.degree_spec hpne).1
  have hs := fieldGraphPowerSequence_isFunctionFrom hG hx hd
  have hT : T ⊆ˢ FieldGraph.carrier G := hs.2.2
  have hEf : FiniteSet E := product_generator_finite (finiteSet_directImage hg.function hSf)
    (finite_range hs hd)
  have hE : E ⊆ˢ FieldGraph.carrier G := product_generator_bound hG (directImage_carrier hg hS) hT
  obtain ⟨n, hn, t, ht⟩ := hEf
  have htn : dom t ∈ˢ (omega : V) := ht.1.2.1.symm ▸ hn
  have htf : IsFunctionFrom t (dom t) (FieldGraph.carrier G) :=
    ⟨ht.1.1, rfl, fun a ha => hE a (ht.2.2 ▸ ha)⟩
  refine IsFieldGraphAlgebraicElement.of_powers_in_span hAC hK hG (hg.comp he) hx htn htf ?_
  intro k hk
  apply mem_fieldGraphSpan_in_combination hK hG (hg.comp he) htn htf
  rw [ht.2.2]
  apply lift_tower_span hF hG he hg hS hT hSr hi
  exact InFieldGraphSpan.mem_setSpan hG hj (hs.2.1.symm ▸ hd) ⟨hs.1, rfl, hs.2.2⟩
    (fieldGraphPower_in_span_of_algebraic hD hG hj hx hpD hpne hpzeroD hk)

end Jech.Chapter05
