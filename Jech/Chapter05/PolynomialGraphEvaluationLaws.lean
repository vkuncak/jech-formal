import Jech.Chapter02.FiniteOrdinalArithmetic
import Jech.Chapter05.FieldGraphEmbeddings
import Jech.Chapter05.PolynomialGraphArithmetic
import Jech.Chapter05.PolynomialGraphEvaluation
import Jech.Chapter05.PolynomialGraphShift

/-!
# Laws of internal polynomial evaluation

Adding a trailing zero to a finite coefficient graph adds one initial
Horner step. That step takes zero to zero, so the final value is unchanged.
This allows coefficient graphs to be compared after extending them to a
common finite domain. The same argument shows that normalization does
not change polynomial evaluation.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem finiteCoefficients_domain {K p : V} (hp : p ∈ˢ finiteSequences K) :
    dom p ∈ˢ (omega : V) ∧ IsFunctionFrom p (dom p) K := by
  obtain ⟨n, hn, hf⟩ := mem_finiteSequences.mp hp
  rw [hf.2.1]
  exact ⟨hn, hf⟩

private theorem successor_mem_successor_iff {n i : V} (hn : IsOrdinal n) (hi : IsOrdinal i) :
    vsucc i ∈ˢ vsucc n ↔ i ∈ˢ n := by
  rw [mem_vsucc, or_comm, ← hi.succ.subset_iff hn, hn.succ_subset_iff]

private theorem reversal_succ_zero {n : V} (hn : n ∈ˢ (omega : V)) :
    value (finiteOrdinalReversal (vsucc n)) empty = n := by
  apply value_eq_of_pair (finiteOrdinalReversal_isFunctionFrom (vsucc_mem_omega hn)).1
  refine kpair_mem_finiteOrdinalReversal.mpr
    ⟨(ordinal_natural hn).succ.zero_mem_iff.mpr (vsucc_ne_empty n), self_mem_vsucc n, ?_⟩
  rw [ordinalAdd_zero_left (ordinal_natural hn), (ordinal_natural hn).union_succ]

private theorem reversal_succ_step {n i : V} (hn : n ∈ˢ (omega : V)) (hi : i ∈ˢ n) :
    value (finiteOrdinalReversal (vsucc n)) (vsucc i) =
      value (finiteOrdinalReversal n) i := by
  have ⟨hj, he⟩ := finiteOrdinalReversal_value hn hi
  have hjn : value (finiteOrdinalReversal n) i ∈ˢ (omega : V) := omega_transitive n _ hn hj
  obtain ⟨m, hm, rfl⟩ := natural_is_successor hn (ne_empty_of_mem hi)
  apply value_eq_of_pair (finiteOrdinalReversal_isFunctionFrom (vsucc_mem_omega hn)).1
  refine kpair_mem_finiteOrdinalReversal.mpr
    ⟨(successor_mem_successor_iff (ordinal_natural hn) ((ordinal_natural hn).mem hi)).mpr hi,
      mem_vsucc.mpr (Or.inl hj), ?_⟩
  rw [ordinalAdd_succ_left_finite _ hjn, he, (ordinal_natural hm).union_succ,
    (ordinal_natural hn).union_succ]

private theorem evaluation_append_zero {G e x p q K z : V}
    (hG : IsFieldGraph G) (hx : x ∈ˢ FieldGraph.carrier G)
    (he : IsFunctionFrom e K (FieldGraph.carrier G)) (hez : value e z = FieldGraph.zero G)
    (hp : p ∈ˢ finiteSequences K) (hq : q ∈ˢ finiteSequences K)
    (hd : dom q = vsucc (dom p)) (ht : value q (dom p) = z)
    (hold : ∀ i, i ∈ˢ dom p → value q i = value p i) :
    polynomialGraphEvaluate G e x q = polynomialGraphEvaluate G e x p := by
  have ⟨hpn, hpF⟩ := finiteCoefficients_domain hp
  have ⟨hqn, hqF⟩ := finiteCoefficients_domain hq
  let P (i : V) := i ∈ˢ vsucc (dom p) →
    value (polynomialGraphHornerHistory G e x q) (vsucc i) =
      value (polynomialGraphHornerHistory G e x p) i
  have hbase : P empty := by
    intro _
    have hZero : (empty : V) ∈ˢ dom q :=
      hd.symm ▸ (ordinal_natural hpn).succ.zero_mem_iff.mpr (vsucc_ne_empty (dom p))
    rw [polynomialGraphHornerHistory_succ hG hx he hqn hqF hZero, hd, reversal_succ_zero hpn, ht, hez,
      polynomialGraphHornerHistory_zero hG hx he hqn hqF, hG.mul_zero hx,
      hG.add_zero hG.zero_mem, polynomialGraphHornerHistory_zero hG hx he hpn hpF]
  have hstep (i : V) (hi : i ∈ˢ (omega : V)) (ih : P i) : P (vsucc i) := by
    intro his
    have hip := (successor_mem_successor_iff (ordinal_natural hpn) (ordinal_natural hi)).mp his
    have hin : vsucc i ∈ˢ dom q := hd.symm ▸ his
    rw [polynomialGraphHornerHistory_succ hG hx he hqn hqF hin,
      polynomialGraphHornerHistory_succ hG hx he hpn hpF hip, hd, reversal_succ_step hpn hip,
      hold _ (finiteOrdinalReversal_value hpn hip).1, ih (mem_vsucc.mpr (Or.inl hip))]
  have heval := (natural_induction P hbase hstep hpn) (self_mem_vsucc _)
  unfold polynomialGraphEvaluate
  rw [hd]
  exact heval

private theorem paddedCoefficient_mem {K z p : V} (hz : z ∈ˢ K)
    (hp : IsFunctionFrom p (dom p) K) (i : V) : polynomialGraphCoefficient z p i ∈ˢ K := by
  classical
  unfold polynomialGraphCoefficient
  split
  · rename_i hi
    exact function_value_mem hp hi
  · exact hz

private noncomputable def padCoefficients (K z p n : V) : V :=
  boundedGraph n K (polynomialGraphCoefficient z p)

private theorem padCoefficients_function {K z p n : V} (hz : z ∈ˢ K)
    (hp : IsFunctionFrom p (dom p) K) : IsFunctionFrom (padCoefficients K z p n) n K :=
  boundedGraph_isFunctionFrom (fun i _ => paddedCoefficient_mem hz hp i)

private theorem padCoefficients_finite {K z p n : V} (hz : z ∈ˢ K)
    (hp : IsFunctionFrom p (dom p) K) (hn : n ∈ˢ (omega : V)) :
    padCoefficients K z p n ∈ˢ finiteSequences K :=
  mem_finiteSequences.mpr ⟨n, hn, padCoefficients_function hz hp⟩

private theorem padCoefficients_value {K z p n i : V} (hz : z ∈ˢ K)
    (hp : IsFunctionFrom p (dom p) K) (hi : i ∈ˢ n) :
    value (padCoefficients K z p n) i = polynomialGraphCoefficient z p i :=
  value_boundedGraph hi (paddedCoefficient_mem hz hp i)

private theorem padCoefficients_same_domain {K z p n : V} (hz : z ∈ˢ K)
    (hp : IsFunctionFrom p (dom p) K) (hd : n = dom p) : padCoefficients K z p n = p := by
  have hpad : IsFunctionFrom (padCoefficients K z p n) n K := padCoefficients_function hz hp
  apply function_ext hpad.1 hp.1 (hpad.2.1.trans hd)
  intro i hi
  have hin : i ∈ˢ n := hpad.2.1 ▸ hi
  rw [padCoefficients_value hz hp hin]
  classical
  rw [polynomialGraphCoefficient, ite_eq_left (hd ▸ hin)]

private theorem evaluation_pad {G e x K z n : V}
    (hG : IsFieldGraph G) (hx : x ∈ˢ FieldGraph.carrier G)
    (he : IsFunctionFrom e K (FieldGraph.carrier G)) (hez : value e z = FieldGraph.zero G)
    (hz : z ∈ˢ K) (hn : n ∈ˢ (omega : V)) :
    ∀ p : V, p ∈ˢ finiteSequences K → dom p ⊆ˢ n →
      polynomialGraphEvaluate G e x (padCoefficients K z p n) = polynomialGraphEvaluate G e x p := by
  apply natural_induction (fun d => ∀ p : V, p ∈ˢ finiteSequences K → dom p ⊆ˢ d →
    polynomialGraphEvaluate G e x (padCoefficients K z p d) = polynomialGraphEvaluate G e x p) _ _ hn
  · intro p hp hsub
    have hd : (empty : V) = dom p := Subset.antisymm (empty_subset _) hsub
    rw [padCoefficients_same_domain hz (finiteCoefficients_domain hp).2 hd]
  · intro d hd ih p hp hsub
    have ⟨hpn, hpF⟩ := finiteCoefficients_domain hp
    rcases ((ordinal_natural hpn).subset_iff (ordinal_natural hd).succ).mp hsub with hDom | hlt
    · rw [padCoefficients_same_domain hz hpF hDom.symm]
    · have hPd : dom p ⊆ˢ d := by
        rcases mem_vsucc.mp hlt with hlt | hEq
        · exact (ordinal_natural hd).subset_of_mem hlt
        · rw [hEq]; exact Subset.refl d
      let short := padCoefficients K z p d
      let long := padCoefficients K z p (vsucc d)
      have hs : IsFunctionFrom short d K := padCoefficients_function hz hpF
      have hl : IsFunctionFrom long (vsucc d) K := padCoefficients_function hz hpF
      have hDom : dom long = vsucc (dom short) := by rw [hl.2.1, hs.2.1]
      have hTrail : value long (dom short) = z := by
        rw [hs.2.1, padCoefficients_value hz hpF (self_mem_vsucc d)]
        classical
        rw [polynomialGraphCoefficient, ite_eq_right (fun hm => not_mem_self d (hPd _ hm))]
      have hOld (i : V) (hi : i ∈ˢ dom short) : value long i = value short i := by
        have hid : i ∈ˢ d := hs.2.1 ▸ hi
        rw [padCoefficients_value hz hpF (mem_vsucc.mpr (Or.inl hid)), padCoefficients_value hz hpF hid]
      exact (evaluation_append_zero hG hx he hez (padCoefficients_finite hz hpF hd)
        (padCoefficients_finite hz hpF (vsucc_mem_omega hd)) hDom hTrail hOld).trans (ih p hp hPd)

private theorem common_natural_bound {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    ∃ n, n ∈ˢ (omega : V) ∧ a ⊆ˢ n ∧ b ⊆ˢ n := by
  rcases (ordinal_natural ha).trichotomy (ordinal_natural hb) with h | rfl | h
  · exact ⟨b, hb, (ordinal_natural hb).subset_of_mem h, Subset.refl b⟩
  · exact ⟨a, ha, Subset.refl a, Subset.refl a⟩
  · exact ⟨a, ha, Subset.refl a, (ordinal_natural ha).subset_of_mem h⟩

/-- **Source:** Jech, Chapter 5, polynomial evaluation for root adjunction, p. 50.
**Statement:** Evaluation is the same for two finite graphs with equal padded coefficients.
**Proof:** Extend both graphs with zeroes to a common finite length. The extended
graphs are equal and the extra zeroes do not change the value.
**Formalization:** All padding and evaluation histories are internal graphs. -/
theorem polynomialGraphEvaluate_congr_coefficients {F G e x p q : V}
    (hF : IsFieldGraph F) (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding F G e)
    (hx : x ∈ˢ FieldGraph.carrier G)
    (hp : p ∈ˢ finiteSequences (FieldGraph.carrier F))
    (hq : q ∈ˢ finiteSequences (FieldGraph.carrier F))
    (hcoeff : ∀ i, i ∈ˢ (omega : V) →
      polynomialGraphCoefficient (FieldGraph.zero F) p i =
      polynomialGraphCoefficient (FieldGraph.zero F) q i) :
    polynomialGraphEvaluate G e x p = polynomialGraphEvaluate G e x q := by
  have ⟨hpn, hpF⟩ := finiteCoefficients_domain hp
  have ⟨hqn, hqF⟩ := finiteCoefficients_domain hq
  obtain ⟨n, hn, hpn', hqn'⟩ := common_natural_bound hpn hqn
  let p' := padCoefficients (FieldGraph.carrier F) (FieldGraph.zero F) p n
  let q' := padCoefficients (FieldGraph.carrier F) (FieldGraph.zero F) q n
  have hpf : IsFunctionFrom p' n (FieldGraph.carrier F) := padCoefficients_function hF.zero_mem hpF
  have hqf : IsFunctionFrom q' n (FieldGraph.carrier F) := padCoefficients_function hF.zero_mem hqF
  have hEq : p' = q' := by
    apply function_ext hpf.1 hqf.1 (hpf.2.1.trans hqf.2.1.symm)
    intro i hi
    have hin : i ∈ˢ n := hpf.2.1 ▸ hi
    exact (padCoefficients_value hF.zero_mem hpF hin).trans
      ((hcoeff i (omega_transitive n i hn hin)).trans (padCoefficients_value hF.zero_mem hqF hin).symm)
  rw [← evaluation_pad hG hx he.isInjectionFrom.1 he.map_zero hF.zero_mem hn p hp hpn',
    ← evaluation_pad hG hx he.isInjectionFrom.1 he.map_zero hF.zero_mem hn q hq hqn']
  exact congrArg (polynomialGraphEvaluate G e x) hEq

/-- **Source:** Jech, Chapter 5, polynomial evaluation for root adjunction, p. 50.
**Statement:** Normalization does not change a finite coefficient graph's value.
**Proof:** Normalization preserves all padded coefficients.
**Formalization:** The equality compares evaluations of two internal graphs. -/
theorem polynomialGraphEvaluate_normalize {F G e x p : V}
    (hF : IsFieldGraph F) (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding F G e)
    (hx : x ∈ˢ FieldGraph.carrier G) (hp : p ∈ˢ finiteSequences (FieldGraph.carrier F)) :
    polynomialGraphEvaluate G e x (polynomialGraphNormalize (FieldGraph.zero F) p) =
      polynomialGraphEvaluate G e x p :=
  polynomialGraphEvaluate_congr_coefficients hF hG he hx
    (polynomialGraphNormalize_isPolynomialCode hp).1 hp
    (fun i _ => polynomialGraphCoefficient_normalize hp i)

private theorem empty_domain : dom (empty : V) = empty := by
  apply ext
  intro i
  constructor
  · intro hi
    obtain ⟨x, hx⟩ := mem_dom.mp hi
    exact (not_mem_empty (kpair i x) hx).elim
  · exact fun hi => (not_mem_empty i hi).elim

/-- **Source:** Jech, Chapter 5, polynomial evaluation for root adjunction, p. 50.
**Statement:** The zero polynomial evaluates to the target field's zero.
**Proof:** The zero graph has empty domain.
**Formalization:** The empty set is the zero polynomial code and the result
is the zero of the target field. -/
theorem polynomialGraphEvaluate_zero {F G e x : V} (hG : IsFieldGraph G)
    (he : IsFieldGraphEmbedding F G e) (hx : x ∈ˢ FieldGraph.carrier G) :
    polynomialGraphEvaluate G e x empty = FieldGraph.zero G :=
  polynomialGraphEvaluate_zero_length hG hx he.isInjectionFrom.1
    (polynomialGraphZero_isPolynomialCode (FieldGraph.carrier F) (FieldGraph.zero F)).domain.2
    empty_domain

private noncomputable def prependCoefficient (a p i : V) : V := by
  classical
  exact if i = empty then a else value p (sUnion i)

private noncomputable def prependGraph (K a p : V) : V :=
  boundedGraph (vsucc (dom p)) K (prependCoefficient a p)

private theorem prependCoefficient_mem {K a p i : V} (ha : a ∈ˢ K)
    (hpn : dom p ∈ˢ (omega : V)) (hp : IsFunctionFrom p (dom p) K)
    (hi : i ∈ˢ vsucc (dom p)) : prependCoefficient a p i ∈ˢ K := by
  classical
  by_cases h : i = empty
  · rw [prependCoefficient, ite_eq_left h]
    exact ha
  · rw [prependCoefficient, ite_eq_right h]
    have hin := omega_transitive _ i (vsucc_mem_omega hpn) hi
    obtain ⟨j, hj, rfl⟩ := natural_is_successor hin h
    rw [(ordinal_natural hj).union_succ]
    exact function_value_mem hp ((successor_mem_successor_iff
      (ordinal_natural hpn) (ordinal_natural hj)).mp hi)

private theorem prependGraph_function {K a p : V} (ha : a ∈ˢ K)
    (hpn : dom p ∈ˢ (omega : V)) (hp : IsFunctionFrom p (dom p) K) :
    IsFunctionFrom (prependGraph K a p) (vsucc (dom p)) K :=
  boundedGraph_isFunctionFrom (fun _ => prependCoefficient_mem ha hpn hp)

private theorem prependGraph_value_zero {K a p : V} (ha : a ∈ˢ K)
    (hpn : dom p ∈ˢ (omega : V)) : value (prependGraph K a p) empty = a := by
  classical
  have hi : (empty : V) ∈ˢ vsucc (dom p) :=
    (ordinal_natural hpn).succ.zero_mem_iff.mpr (vsucc_ne_empty (dom p))
  have he : prependCoefficient a p empty = a := by simp [prependCoefficient]
  exact (value_boundedGraph hi (he.symm ▸ ha)).trans he

private theorem prependGraph_value_succ {K a p i : V} (ha : a ∈ˢ K)
    (hpn : dom p ∈ˢ (omega : V)) (hp : IsFunctionFrom p (dom p) K) (hi : i ∈ˢ dom p) :
    value (prependGraph K a p) (vsucc i) = value p i := by
  classical
  have hio := (ordinal_natural hpn).mem hi
  have his := (successor_mem_successor_iff (ordinal_natural hpn) hio).mpr hi
  rw [prependGraph, value_boundedGraph his (prependCoefficient_mem ha hpn hp his),
    prependCoefficient, ite_eq_right (vsucc_ne_empty i), hio.union_succ]

private theorem evaluation_prepend {G e x K a p : V}
    (hG : IsFieldGraph G) (he : IsFunctionFrom e K (FieldGraph.carrier G))
    (hx : x ∈ˢ FieldGraph.carrier G) (ha : a ∈ˢ K) (hp : p ∈ˢ finiteSequences K) :
    polynomialGraphEvaluate G e x (prependGraph K a p) =
      FieldGraph.add G (value e a) (FieldGraph.mul G x (polynomialGraphEvaluate G e x p)) := by
  have ⟨hpn, hpF⟩ := finiteCoefficients_domain hp
  have hpre := prependGraph_function ha hpn hpF
  have heval := polynomialGraphEvaluate_cons hG hx he hpn (hpre.2.1.symm ▸ hpre) hpF
    hpre.2.1 (fun i hi => prependGraph_value_succ ha hpn hpF hi)
  rw [prependGraph_value_zero ha hpn] at heval
  exact heval

/-- **Source:** Jech, Chapter 5, polynomial evaluation for root adjunction, p. 50.
**Statement:** A constant polynomial evaluates to the image of its coefficient.
**Proof:** Represent the constant by the one-position graph, evaluate it by the
Horner equation, and compare padded coefficients with the normalized constant.
**Formalization:** Both constant zero and nonzero constants use the same evaluation theorem. -/
theorem polynomialGraphEvaluate_constant {F G e x a : V}
    (hF : IsFieldGraph F) (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding F G e)
    (hx : x ∈ˢ FieldGraph.carrier G) (ha : a ∈ˢ FieldGraph.carrier F) :
    polynomialGraphEvaluate G e x (polynomialGraphConstant (FieldGraph.carrier F) (FieldGraph.zero F) a) =
      value e a := by
  classical
  let K := FieldGraph.carrier F
  let z := FieldGraph.zero F
  let p := prependGraph K a empty
  have h0 := polynomialGraphZero_isPolynomialCode K z
  have hpre := prependGraph_function ha h0.domain.1 h0.domain.2
  have hp : p ∈ˢ finiteSequences K :=
    mem_finiteSequences.mpr ⟨vsucc (dom (empty : V)), vsucc_mem_omega h0.domain.1, hpre⟩
  have hcoeff (i : V) (_ : i ∈ˢ (omega : V)) :
      polynomialGraphCoefficient z (polynomialGraphConstant K z a) i =
        polynomialGraphCoefficient z p i := by
    rw [polynomialGraphCoefficient_constant ha]
    by_cases hi : i = empty
    · subst i
      have hm : (empty : V) ∈ˢ dom p := by
        rw [hpre.2.1, empty_domain]
        exact self_mem_vsucc empty
      rw [ite_eq_left rfl, polynomialGraphCoefficient, ite_eq_left hm, prependGraph_value_zero ha h0.domain.1]
    · have hm : ¬ i ∈ˢ dom p := by
        rw [hpre.2.1, empty_domain, mem_vsucc]
        exact fun h => h.elim (not_mem_empty i) hi
      rw [ite_eq_right hi, polynomialGraphCoefficient, ite_eq_right hm]
  calc
    polynomialGraphEvaluate G e x (polynomialGraphConstant K z a) =
      polynomialGraphEvaluate G e x p :=
        polynomialGraphEvaluate_congr_coefficients hF hG he hx
          (polynomialGraphConstant_isPolynomialCode ha).1 hp hcoeff
    _ = value e a := by
      rw [evaluation_prepend hG he.isInjectionFrom.1 hx ha h0.1,
        polynomialGraphEvaluate_zero hG he hx, hG.mul_zero hx,
        hG.add_zero (he.value_mem ha)]

/-- **Source:** Jech, Chapter 5, polynomial evaluation for root adjunction, p. 50.
**Statement:** Multiplication by the polynomial variable evaluates as multiplication
by the target point.
**Proof:** Prepend a zero to the original coefficient graph. Its padded coefficients
agree with the shifted normalized code, and the Horner equation supplies the product.
**Formalization:** Prepending to the empty graph also gives the correct padded code. -/
theorem polynomialGraphEvaluate_mulVariable {F G e x p : V}
    (hF : IsFieldGraph F) (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding F G e)
    (hx : x ∈ˢ FieldGraph.carrier G)
    (hp : IsPolynomialCode (FieldGraph.carrier F) (FieldGraph.zero F) p) :
    polynomialGraphEvaluate G e x (polynomialGraphMulVariable (FieldGraph.carrier F) (FieldGraph.zero F) p) =
      FieldGraph.mul G x (polynomialGraphEvaluate G e x p) := by
  classical
  let K := FieldGraph.carrier F
  let z := FieldGraph.zero F
  let q := prependGraph K z p
  have hpre := prependGraph_function hF.zero_mem hp.domain.1 hp.domain.2
  have hq : q ∈ˢ finiteSequences K :=
    mem_finiteSequences.mpr ⟨vsucc (dom p), vsucc_mem_omega hp.domain.1, hpre⟩
  have hcoeff (i : V) (hi : i ∈ˢ (omega : V)) :
      polynomialGraphCoefficient z (polynomialGraphMulVariable K z p) i =
        polynomialGraphCoefficient z q i := by
    by_cases his : i = empty
    · subst i
      have hm : (empty : V) ∈ˢ dom q :=
        hpre.2.1.symm ▸ (ordinal_natural hp.domain.1).succ.zero_mem_iff.mpr (vsucc_ne_empty _)
      rw [polynomialGraphMulVariable_coefficient_zero hF.zero_mem hp,
        polynomialGraphCoefficient, ite_eq_left hm, prependGraph_value_zero hF.zero_mem hp.domain.1]
    · obtain ⟨j, hj, rfl⟩ := natural_is_successor hi his
      rw [polynomialGraphMulVariable_coefficient_succ hF.zero_mem hp hj]
      by_cases hjp : j ∈ˢ dom p
      · have hjs : vsucc j ∈ˢ dom q := hpre.2.1.symm ▸ (successor_mem_successor_iff
          (ordinal_natural hp.domain.1) (ordinal_natural hj)).mpr hjp
        rw [polynomialGraphCoefficient, ite_eq_left hjp, polynomialGraphCoefficient, ite_eq_left hjs,
          prependGraph_value_succ hF.zero_mem hp.domain.1 hp.domain.2 hjp]
      · have hjs : ¬ vsucc j ∈ˢ dom q := fun hm => hjp ((successor_mem_successor_iff
          (ordinal_natural hp.domain.1) (ordinal_natural hj)).mp (hpre.2.1 ▸ hm))
        rw [polynomialGraphCoefficient, ite_eq_right hjp, polynomialGraphCoefficient, ite_eq_right hjs]
  calc
    polynomialGraphEvaluate G e x (polynomialGraphMulVariable K z p) =
      polynomialGraphEvaluate G e x q :=
        polynomialGraphEvaluate_congr_coefficients hF hG he hx
          (polynomialGraphMulVariable_isPolynomialCode hF.zero_mem hp).1 hq hcoeff
    _ = _ := by
      rw [evaluation_prepend hG he.isInjectionFrom.1 hx hF.zero_mem hp.1, he.map_zero,
        hG.zero_add (hG.mul_closed hx (polynomialGraphEvaluate_mem hG hx he.isInjectionFrom.1
          hp.domain.1 hp.domain.2))]

private theorem add_swap_middle {G a b c d : V} (hG : IsFieldGraph G)
    (ha : a ∈ˢ FieldGraph.carrier G) (hb : b ∈ˢ FieldGraph.carrier G)
    (hc : c ∈ˢ FieldGraph.carrier G) (hd : d ∈ˢ FieldGraph.carrier G) :
    FieldGraph.add G (FieldGraph.add G a b) (FieldGraph.add G c d) =
      FieldGraph.add G (FieldGraph.add G a c) (FieldGraph.add G b d) := by
  have hbc : FieldGraph.add G b (FieldGraph.add G c d) =
      FieldGraph.add G c (FieldGraph.add G b d) := by
    rw [← hG.add_assoc hb hc hd, hG.add_comm hb hc, hG.add_assoc hc hb hd]
  rw [hG.add_assoc ha hb (hG.add_closed hc hd), hbc, ← hG.add_assoc ha hc (hG.add_closed hb hd)]

private theorem evaluation_add_same_length {F G e x p q r n : V}
    (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding F G e) (hx : x ∈ˢ FieldGraph.carrier G)
    (hn : n ∈ˢ (omega : V)) (hp : IsFunctionFrom p n (FieldGraph.carrier F))
    (hq : IsFunctionFrom q n (FieldGraph.carrier F)) (hr : IsFunctionFrom r n (FieldGraph.carrier F))
    (hcoeff : ∀ i, i ∈ˢ n → value r i = FieldGraph.add F (value p i) (value q i)) :
    polynomialGraphEvaluate G e x r =
      FieldGraph.add G (polynomialGraphEvaluate G e x p) (polynomialGraphEvaluate G e x q) := by
  have hpF : IsFunctionFrom p (dom p) (FieldGraph.carrier F) := hp.2.1.symm ▸ hp
  have hqF : IsFunctionFrom q (dom q) (FieldGraph.carrier F) := hq.2.1.symm ▸ hq
  have hrF : IsFunctionFrom r (dom r) (FieldGraph.carrier F) := hr.2.1.symm ▸ hr
  have hpn : dom p ∈ˢ (omega : V) := hp.2.1.symm ▸ hn
  have hqn : dom q ∈ˢ (omega : V) := hq.2.1.symm ▸ hn
  have hrn : dom r ∈ˢ (omega : V) := hr.2.1.symm ▸ hn
  have heF := he.isInjectionFrom.1
  let P (i : V) := i ∈ˢ vsucc n → value (polynomialGraphHornerHistory G e x r) i =
    FieldGraph.add G (value (polynomialGraphHornerHistory G e x p) i)
      (value (polynomialGraphHornerHistory G e x q) i)
  have hbase : P empty := by
    intro _
    rw [polynomialGraphHornerHistory_zero hG hx heF hpn hpF,
      polynomialGraphHornerHistory_zero hG hx heF hqn hqF,
      polynomialGraphHornerHistory_zero hG hx heF hrn hrF, hG.add_zero hG.zero_mem]
  have hstep (i : V) (hi : i ∈ˢ (omega : V)) (ih : P i) : P (vsucc i) := by
    intro his
    have hin := (successor_mem_successor_iff (ordinal_natural hn) (ordinal_natural hi)).mp his
    have hir := mem_vsucc.mpr (Or.inl hin)
    have hpHistory := polynomialGraphHornerHistory_isFunctionFrom hG hx heF hpn hpF
    have hqHistory := polynomialGraphHornerHistory_isFunctionFrom hG hx heF hqn hqF
    have hpy := function_value_mem hpHistory (hp.2.1.symm ▸ hir)
    have hqy := function_value_mem hqHistory (hq.2.1.symm ▸ hir)
    have hj := (finiteOrdinalReversal_value hn hin).1
    have hpj := function_value_mem hp hj
    have hqj := function_value_mem hq hj
    rw [polynomialGraphHornerHistory_succ hG hx heF hpn hpF (hp.2.1.symm ▸ hin),
      polynomialGraphHornerHistory_succ hG hx heF hqn hqF (hq.2.1.symm ▸ hin),
      polynomialGraphHornerHistory_succ hG hx heF hrn hrF (hr.2.1.symm ▸ hin),
      hp.2.1, hq.2.1, hr.2.1, hcoeff _ hj, he.map_add hpj hqj, ih hir, hG.mul_add hx hpy hqy]
    exact add_swap_middle hG (he.value_mem hpj) (he.value_mem hqj)
      (hG.mul_closed hx hpy) (hG.mul_closed hx hqy)
  have hend := (natural_induction P hbase hstep hn) (self_mem_vsucc n)
  simpa only [polynomialGraphEvaluate, hp.2.1, hq.2.1, hr.2.1] using hend

/-- **Source:** Jech, Chapter 5, polynomial evaluation for root adjunction, p. 50.
**Statement:** Evaluation carries a polynomial sum to the sum of the two values.
**Proof:** Pad the three graphs to a common length and induct on their
simultaneous Horner histories using distributivity at every position.
**Formalization:** The sums of coefficients and values are applications of internal
operation graphs, and all stages are indexed by finite ordinals. -/
theorem polynomialGraphEvaluate_add {F G e x p q : V}
    (hF : IsFieldGraph F) (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding F G e)
    (hx : x ∈ˢ FieldGraph.carrier G)
    (hp : IsPolynomialCode (FieldGraph.carrier F) (FieldGraph.zero F) p)
    (hq : IsPolynomialCode (FieldGraph.carrier F) (FieldGraph.zero F) q) :
    polynomialGraphEvaluate G e x (FieldGraph.polynomialAdd F p q) =
      FieldGraph.add G (polynomialGraphEvaluate G e x p) (polynomialGraphEvaluate G e x q) := by
  let r := FieldGraph.polynomialAdd F p q
  have hr := FieldGraph.polynomialAdd_isPolynomialCode hF hp hq
  obtain ⟨m, hm, hpm, hqm⟩ := common_natural_bound hp.domain.1 hq.domain.1
  obtain ⟨n, hn, hmn, hrn⟩ := common_natural_bound hm hr.domain.1
  have heF := he.isInjectionFrom.1
  have hz := hF.zero_mem
  rw [show FieldGraph.polynomialAdd F p q = r from rfl,
    ← evaluation_pad hG hx heF he.map_zero hz hn p hp.1 (Subset.trans hpm hmn),
    ← evaluation_pad hG hx heF he.map_zero hz hn q hq.1 (Subset.trans hqm hmn),
    ← evaluation_pad hG hx heF he.map_zero hz hn r hr.1 hrn]
  apply evaluation_add_same_length hG he hx hn
    (padCoefficients_function hz hp.domain.2) (padCoefficients_function hz hq.domain.2)
    (padCoefficients_function hz hr.domain.2)
  intro i hi
  rw [padCoefficients_value hz hp.domain.2 hi, padCoefficients_value hz hq.domain.2 hi,
    padCoefficients_value hz hr.domain.2 hi]
  exact FieldGraph.coefficient_polynomialAdd hF hp hq i

/-- **Source:** Jech, Chapter 5, polynomial evaluation for root adjunction, p. 50.
**Statement:** Evaluation carries a polynomial's negative to the negative of its value.
**Proof:** Evaluate the polynomial and its negative in their zero sum and use
uniqueness of an additive inverse in the target field.
**Formalization:** The equality uses the target's internal negation graph. -/
theorem polynomialGraphEvaluate_neg {F G e x p : V}
    (hF : IsFieldGraph F) (hG : IsFieldGraph G) (he : IsFieldGraphEmbedding F G e)
    (hx : x ∈ˢ FieldGraph.carrier G)
    (hp : IsPolynomialCode (FieldGraph.carrier F) (FieldGraph.zero F) p) :
    polynomialGraphEvaluate G e x (FieldGraph.polynomialNeg F p) =
      FieldGraph.neg G (polynomialGraphEvaluate G e x p) := by
  have hn := FieldGraph.polynomialNeg_isPolynomialCode hF hp
  have hs := (polynomialGraphEvaluate_add hF hG he hx hp hn).symm
  rw [FieldGraph.polynomialAdd_neg hF hp, polynomialGraphEvaluate_zero hG he hx] at hs
  have ha := polynomialGraphEvaluate_mem hG hx he.isInjectionFrom.1 hp.domain.1 hp.domain.2
  have hb := polynomialGraphEvaluate_mem hG hx he.isInjectionFrom.1 hn.domain.1 hn.domain.2
  have ha' := hG.neg_closed ha
  have hh := congrArg (FieldGraph.add G (FieldGraph.neg G (polynomialGraphEvaluate G e x p))) hs
  rw [← hG.add_assoc ha' ha hb, hG.add_comm ha' ha, hG.add_neg ha,
    hG.zero_add hb, hG.add_zero ha'] at hh
  exact hh

end Jech.Chapter05
