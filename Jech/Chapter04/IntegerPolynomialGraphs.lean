import Jech.Chapter04.RealOrdinalOrderedField
import Jech.Chapter04.RationalOrdinalPrincipalCuts
import Jech.Chapter04.RealOrdinalSignedProducts
import Jech.Chapter05.PolynomialGraphRootBounds

/-!
# Integer coefficient graph evaluation

Embed each integer as a rational with denominator one and then take its
principal cut. A reverse traversal of the finite coefficient graph
updates the Horner accumulator using the real field's operation graphs.
For the root bound, map the coefficients into the real field, then drop
trailing zeroes. A nonzero integer coefficient remains nonzero in the
real field, and normalization retains the value at every real argument.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, ordered fields, pp. 37–39.
**Definition:** Forget the order graph of an ordered field code.
**Rationale:** The remaining coordinate is precisely the field tuple.
**Formalization:** This keeps the original carrier and all four operation graphs. -/
noncomputable def OrderedFieldGraph.forgetOrder (F : V) : V := pairFirst F

/-- **Source:** Jech, Chapter 4, ordered fields, pp. 37–39.
**Statement:** Forgetting order gives a valid field graph.
**Proof:** The field laws follow from the ordered field laws. The
zero-product identity follows by distributing across zero plus zero
and cancelling one summand. The constant inequality follows from order.
**Formalization:** Reading the retained graph coordinates preserves the operations. -/
theorem IsOrderedFieldGraph.forgetOrder {F : V} (h : IsOrderedFieldGraph F) :
    IsFieldGraph (OrderedFieldGraph.forgetOrder F) := by
  open OrderedFieldGraph in
  have hmulzero {x : V} (hx : x ∈ˢ carrier F) : mul F x (zero F) = zero F := by
    have hm := h.mul_closed hx h.zero_mem
    have hn := h.neg_closed hm
    have hd := h.mul_add hx h.zero_mem h.zero_mem
    rw [h.add_zero h.zero_mem] at hd
    have he := congrArg (add F (neg F (mul F x (zero F)))) hd
    rw [← h.add_assoc hn hm hm, h.neg_add_cancel hm,
      h.add_comm h.zero_mem hm, h.add_zero hm] at he
    exact he.symm
  open OrderedFieldGraph in
  have hRing : IsFieldOn (carrier F) (zero F) (one F) (add F) (mul F) (neg F) (inv F) := {
    zero_mem := h.zero_mem
    one_mem := h.one_mem
    zero_ne_one := fun he => h.irrefl h.zero_mem (he.symm ▸ h.zero_lt_one)
    add_closed := h.add_closed
    mul_closed := h.mul_closed
    neg_closed := h.neg_closed
    add_comm := h.add_comm
    add_assoc := h.add_assoc
    add_zero := h.add_zero
    zero_add := fun hx => (h.add_comm h.zero_mem hx).trans (h.add_zero hx)
    add_neg := fun hx => (h.add_comm hx (h.neg_closed hx)).trans (h.neg_add_cancel hx)
    mul_comm := h.mul_comm
    mul_assoc := h.mul_assoc
    mul_one := h.mul_one
    one_mul := fun hx => (h.mul_comm h.one_mem hx).trans (h.mul_one hx)
    mul_zero := hmulzero
    zero_mul := fun hx => (h.mul_comm h.zero_mem hx).trans (hmulzero hx)
    mul_add := h.mul_add
    add_mul := by
      intro x y z hx hy hz
      rw [h.mul_comm (h.add_closed hx hy) hz, h.mul_add hz hx hy, h.mul_comm hz hx, h.mul_comm hz hy]
    inv_closed := h.inv_closed
    inv_zero := h.inv_zero
    mul_inv_cancel := h.mul_inv_cancel }
  have he := congrArg pairFirst h.exactCode
  rw [OrderedFieldGraph.encode, pairFirst_kpair] at he
  rw [OrderedFieldGraph.forgetOrder, ← he]
  exact FieldGraph.isFieldGraph_encode hRing h.add_isFunction h.mul_isFunction h.neg_isFunction h.inv_isFunction

/-- **Source:** Jech, Chapter 4, real arithmetic in Exercise 4.3, p. 44.
**Definition:** The graph algebra of the constructed real field.
**Rationale:** Horner evaluation needs only the algebraic operations of the ordered field.
**Formalization:** This retains the established Dedekind-cut carrier and its operation graphs. -/
noncomputable def realFieldGraph : V := OrderedFieldGraph.forgetOrder realOrdinalOrderedFieldGraph

/-- **Source:** Jech, Chapter 4, real arithmetic in Exercise 4.3, p. 44.
**Statement:** The real graph is a field with the cut carrier and the established zero.
**Proof:** Forgetting order preserves field structure and its algebraic coordinates.
**Formalization:** These are the carrier and zero used by integer polynomial evaluation. -/
theorem realFieldGraph_valid : IsFieldGraph (realFieldGraph : V) :=
  realOrdinalOrderedFieldGraph_valid.forgetOrder

/-- **Source:** Jech, Chapter 4, real arithmetic in Exercise 4.3, p. 44.
**Statement:** The real field graph records the ordinal rational cut carrier and zero.
**Proof:** The field code retains those two coordinates of the ordered field.
**Formalization:** The carrier and zero are the internal ordinal rational cuts. -/
theorem realFieldGraph_ordinal_coordinates :
    FieldGraph.carrier (realFieldGraph : V) = realOrdinalSet ∧
      FieldGraph.zero (realFieldGraph : V) = realOrdinalZero :=
  ⟨realOrdinalOrderedFieldGraph_coordinates.1, realOrdinalOrderedFieldGraph_coordinates.2.1⟩

/-- **Source:** Jech, Chapter 4, real arithmetic in Exercise 4.3, p. 44.
**Statement:** The field graph records the original real carrier and zero.
**Proof:** The ordinal rational cut carrier and zero agree with the original cuts.
**Formalization:** The equalities compare the actual sets. -/
theorem realFieldGraph_coordinates :
    FieldGraph.carrier (realFieldGraph : V) = realSet ∧ FieldGraph.zero (realFieldGraph : V) = realZero :=
  ⟨realFieldGraph_ordinal_coordinates.1.trans realOrdinalSet_eq_realSet,
    realFieldGraph_ordinal_coordinates.2.trans realOrdinalZero_eq⟩

/-- **Source:** Jech, Chapter 4, real arithmetic in Exercise 4.3, p. 44.
**Statement:** Evaluating the addition and multiplication graphs gives the
ordinal rational cut operations.
**Proof:** Read the retained operation coordinates and evaluate both
bounded graphs, whose values are in the cut carrier.
**Formalization:** The comparison is on members of the native cut carrier. -/
theorem realFieldGraph_ordinal_operations {x y : V} (hx : x ∈ˢ realOrdinalSet)
    (hy : y ∈ˢ realOrdinalSet) :
    FieldGraph.add realFieldGraph x y = realOrdinalAdd x y ∧ FieldGraph.mul realFieldGraph x y = realOrdinalMul x y :=
  ⟨(realOrdinalOrderedFieldGraph_operations hx hy).1, (realOrdinalOrderedFieldGraph_operations hx hy).2.1⟩

/-- **Source:** Jech, Chapter 4, real arithmetic in Exercise 4.3, p. 44.
**Statement:** The field graph operations agree with the original cut operations.
**Proof:** Use the pointwise equality of the two arithmetic constructions.
**Formalization:** The comparison is an equality on original real carrier members. -/
theorem realFieldGraph_operations {x y : V} (hx : x ∈ˢ realSet) (hy : y ∈ˢ realSet) :
    FieldGraph.add realFieldGraph x y = realAdd x y ∧ FieldGraph.mul realFieldGraph x y = realMul x y := by
  obtain ⟨ha, hm⟩ := realFieldGraph_ordinal_operations
    ((realOrdinalSet_eq_realSet (V := V)).symm ▸ hx) ((realOrdinalSet_eq_realSet (V := V)).symm ▸ hy)
  exact ⟨ha.trans (realOrdinalAdd_eq x y), hm.trans (realOrdinalMul_eq x y)⟩

/-- **Source:** Jech, Chapter 4, integer coefficients in Exercise 4.3, p. 44.
**Definition:** Map each tagged integer to the principal cut of the fraction
with that numerator and denominator one.
**Rationale:** This is the integer coefficient map into the real field.
**Formalization:** Replacement constructs the graph using the actual integer carrier. -/
noncomputable def integerRealGraph : V := integerOrdinalRealGraph

private theorem rationalInt_pair {a : V} (ha : a ∈ˢ integerSet) :
    rationalInt a = kpair a (vsucc empty) := by
  obtain ⟨b, rfl⟩ := mem_integerSet.mp ha
  rw [rationalInt_code, rationalCode, Rat.num_intCast, Rat.den_intCast]
  rfl

/-- **Source:** Jech, Chapter 4, integer coefficients in Exercise 4.3, p. 44.
**Statement:** The graph map evaluates at an integer to its rational principal cut.
**Proof:** Read the graph value, then identify the unit-denominator rational code.
**Formalization:** The cut map is the one used to construct the real carrier. -/
theorem integerRealGraph_value {a : V} (ha : a ∈ˢ integerSet) :
    value integerRealGraph a = rationalReal (rationalInt a) := by
  change value integerOrdinalRealGraph a = _
  rw [integerOrdinalRealGraph_value ha, ← rationalInt_pair ha]
  apply rationalOrdinalReal_eq_rationalReal
  have h := function_value_mem rationalInt_isInjectionFrom.1 ha
  rwa [value_graph_on _ _ ha] at h

/-- **Source:** Jech, Chapter 4, integer coefficients in Exercise 4.3, p. 44.
**Statement:** The integer-to-real coefficient graph is injective into the original real carrier.
**Proof:** It is the injection into ordinal rational cuts, and the cut carriers agree.
**Formalization:** The coefficient map is an internal function. -/
theorem integerRealGraph_isInjectionFrom :
    IsInjectionFrom (integerRealGraph : V) integerSet realSet :=
  (realOrdinalSet_eq_realSet (V := V)) ▸ integerOrdinalRealGraph_isInjectionFrom

/-- **Source:** Jech, Chapter 4, integer coefficients in Exercise 4.3, p. 44.
**Statement:** The coefficient graph maps the internal integer zero to the original real zero.
**Proof:** The native principal cut of integer zero agrees with real zero.
**Formalization:** Both descriptions use the unit-denominator fraction. -/
theorem integerRealGraph_zero : value (integerRealGraph : V) integerZero = realZero :=
  integerOrdinalRealGraph_zero.trans realOrdinalZero_eq

/-- **Source:** Jech, Chapter 4, integer polynomial evaluation, p. 44.
**Definition:** Evaluate a finite integer coefficient graph from its highest
index down to zero by Horner recursion.
**Rationale:** This is the coefficient polynomial evaluated in the real field.
**Formalization:** The step and its history are internal graphs. -/
noncomputable def integerPolynomialGraphEval (p x : V) : V :=
  polynomialGraphEvaluate realFieldGraph integerRealGraph x p

private theorem integerRealGraph_function :
    IsFunctionFrom (integerRealGraph : V) integerSet (FieldGraph.carrier realFieldGraph) :=
  (realFieldGraph_ordinal_coordinates (V := V)).1.symm ▸ integerOrdinalRealGraph_isInjectionFrom.1

/-- **Source:** Jech, Chapter 4, integer polynomial evaluation, p. 44.
**Statement:** Evaluation of an integer coefficient graph at a real point
returns a real.
**Proof:** Each step of the bounded Horner history stays in the real field.
**Formalization:** The coefficient graph is a member of the internal sequence carrier. -/
theorem integerPolynomialGraphEval_mem_ordinal {p x : V} (hp : p ∈ˢ finiteSequences integerSet)
    (hx : x ∈ˢ realOrdinalSet) : integerPolynomialGraphEval p x ∈ˢ realOrdinalSet := by
  obtain ⟨n, hn, hpf⟩ := mem_finiteSequences.mp hp
  exact (realFieldGraph_ordinal_coordinates (V := V)).1 ▸ polynomialGraphEvaluate_mem realFieldGraph_valid
    ((realFieldGraph_ordinal_coordinates (V := V)).1.symm ▸ hx) integerRealGraph_function
    (hpf.2.1.symm ▸ hn) (hpf.2.1.symm ▸ hpf)

private theorem integerCoefficients_function {p : V} (hp : p ∈ˢ finiteSequences integerSet) :
    dom p ∈ˢ (omega : V) ∧ IsFunctionFrom p (dom p) integerSet := by
  obtain ⟨n, hn, hpf⟩ := mem_finiteSequences.mp hp
  exact ⟨hpf.2.1.symm ▸ hn, hpf.2.1.symm ▸ hpf⟩

/-- **Source:** Jech, Chapter 4, integer polynomial evaluation, p. 44.
**Statement:** The empty coefficient graph evaluates to real zero.
**Proof:** The bounded Horner history has only its initial stage.
**Formalization:** This equation includes all valid empty coefficient graphs. -/
theorem integerPolynomialGraphEval_zero_length_ordinal {p x : V} (hp : p ∈ˢ finiteSequences integerSet)
    (hx : x ∈ˢ realOrdinalSet) (hdom : dom p = empty) : integerPolynomialGraphEval p x = realOrdinalZero :=
  (polynomialGraphEvaluate_zero_length realFieldGraph_valid ((realFieldGraph_ordinal_coordinates (V := V)).1.symm ▸ hx)
    integerRealGraph_function (integerCoefficients_function hp).2 hdom).trans (realFieldGraph_ordinal_coordinates (V := V)).2

/-- **Source:** Jech, Chapter 4, integer polynomial evaluation, p. 44.
**Statement:** Evaluation of a coefficient followed by a tail is its real
image plus the argument times the tail's value.
**Proof:** Reverse traversal visits the tail before the first coefficient.
**Formalization:** The assumptions identify the tail by actual finite indices. -/
theorem integerPolynomialGraphEval_cons_ordinal {p q x : V}
    (hp : p ∈ˢ finiteSequences integerSet) (hq : q ∈ˢ finiteSequences integerSet)
    (hx : x ∈ˢ realOrdinalSet) (hdom : dom p = vsucc (dom q))
    (htail : ∀ i, i ∈ˢ dom q → value p (vsucc i) = value q i) :
    integerPolynomialGraphEval p x = realOrdinalAdd (value integerRealGraph (value p empty))
      (realOrdinalMul x (integerPolynomialGraphEval q x)) := by
  have hqn := integerCoefficients_function hq
  have hpn := integerCoefficients_function hp
  have he := polynomialGraphEvaluate_cons realFieldGraph_valid
    ((realFieldGraph_ordinal_coordinates (V := V)).1.symm ▸ hx) integerRealGraph_function hqn.1 hpn.2 hqn.2 hdom htail
  change integerPolynomialGraphEval p x = _ at he
  rw [← show integerPolynomialGraphEval q x = polynomialGraphEvaluate realFieldGraph integerRealGraph x q from rfl] at he
  have hqval := integerPolynomialGraphEval_mem_ordinal hq hx
  have hz : empty ∈ˢ dom p := by
    rw [hdom]
    rcases (ordinal_empty : IsOrdinal (empty : V)).trichotomy (ordinal_natural hqn.1) with e | e | e
    · exact mem_vsucc.mpr (Or.inl e)
    · exact mem_vsucc.mpr (Or.inr e)
    · exact (not_mem_empty _ e).elim
  have hzval : value integerRealGraph (value p empty) ∈ˢ realOrdinalSet :=
    function_value_mem integerOrdinalRealGraph_isInjectionFrom.1 (function_value_mem hpn.2 hz)
  have hmul := (realFieldGraph_ordinal_operations hx hqval).2
  rw [hmul, (realFieldGraph_ordinal_operations hzval (realOrdinalMul_mem_realOrdinalSet hx hqval)).1] at he
  exact he

/-- **Source:** Jech, Chapter 4, finite roots in Exercise 4.3, p. 44.
**Statement:** An integer coefficient graph with a nonzero coefficient has
a finite set of real zeros.
**Proof:** Send coefficients injectively into the real field, then remove
trailing zeroes. The resulting nonzero polynomial has the same zeros
and the finite root bound applies to it.
**Formalization:** The mapped and normalized polynomials are actual coefficient graphs. -/
theorem integerPolynomialGraphRoots_finite_ordinal {p : V} (hp : p ∈ˢ finiteSequences integerSet)
    (hnonzero : ∃ a, a ∈ˢ ran p ∧ a ≠ sumLeft empty) :
    FiniteSet (sep realOrdinalSet (fun x => integerPolynomialGraphEval p x = realOrdinalZero)) := by
  let F : V := realFieldGraph
  let q := compose integerRealGraph p
  let r := polynomialGraphNormalize (FieldGraph.zero F) q
  have hpf := integerCoefficients_function hp
  have hqf : IsFunctionFrom q (dom p) (FieldGraph.carrier F) :=
    compose_isFunctionFrom integerRealGraph_function hpf.2
  have hq : q ∈ˢ finiteSequences (FieldGraph.carrier F) :=
    mem_finiteSequences.mpr ⟨dom p, hpf.1, hqf⟩
  have hr := polynomialGraphNormalize_isPolynomialCode (z := FieldGraph.zero F) hq
  obtain ⟨a, har, ha⟩ := hnonzero
  obtain ⟨i, hi⟩ := mem_ran.mp har
  have hid : i ∈ˢ dom p := mem_dom.mpr ⟨a, hi⟩
  have hiq : i ∈ˢ dom q := hqf.2.1.symm ▸ hid
  have ham := hpf.2.2.2 a har
  have hai : value q i = value integerRealGraph a := by
    rw [value_compose integerRealGraph_function.1 hpf.2.1
      (fun y hy => (integerRealGraph_function (V := V)).2.1.symm ▸ hpf.2.2.2 y hy) hid,
      value_eq_of_pair hpf.2.1 hi]
  have hrne : r ≠ empty := by
    intro he
    have hc := polynomialGraphCoefficient_normalize (z := FieldGraph.zero F) hq i
    change polynomialGraphCoefficient (FieldGraph.zero F) r i = _ at hc
    rw [he, polynomialGraphCoefficient_zero] at hc
    have hlookup : polynomialGraphCoefficient (FieldGraph.zero F) q i = value q i := by
      classical
      simp [polynomialGraphCoefficient, hiq]
    rw [hlookup, hai, show FieldGraph.zero F = realOrdinalZero from (realFieldGraph_ordinal_coordinates (V := V)).2,
      ← integerOrdinalRealGraph_zero] at hc
    exact ha (integerOrdinalRealGraph_isInjectionFrom.value_injective ham (sumLeft_mem empty_mem_omega) hc.symm)
  have hF : IsFieldGraph F := realFieldGraph_valid
  have hI := fieldGraphIdentity_embedding hF
  refine finiteSet_subset (polynomialGraph_roots_finite hF hF hI hr hrne) ?_
  intro x hx
  obtain ⟨hxr, hxzero⟩ := mem_sep.mp hx
  have hxF : x ∈ˢ FieldGraph.carrier F := (realFieldGraph_ordinal_coordinates (V := V)).1.symm ▸ hxr
  refine mem_sep.mpr ⟨hxF, ?_⟩
  rw [polynomialGraphEvaluate_normalize hF hF hI hxF hq]
  have he := polynomialGraphEvaluate_congr hF hxF integerRealGraph_function hI.isInjectionFrom.1
    hpf.1 hpf.2 (hqf.2.1.symm ▸ hqf) hqf.2.1 (by
      intro i hid
      have hiq := hqf.2.1.symm ▸ hid
      rw [fieldGraphIdentity_value (function_value_mem (hqf.2.1.symm ▸ hqf) hiq),
        value_compose integerRealGraph_function.1 hpf.2.1
          (fun y hy => (integerRealGraph_function (V := V)).2.1.symm ▸ hpf.2.2.2 y hy) hid])
  rw [← he]
  exact hxzero.trans (realFieldGraph_ordinal_coordinates (V := V)).2.symm

/-- **Source:** Jech, Chapter 4, linear equations for rationals in Exercise 4.3, p. 44.
**Statement:** Two integer coefficients give a graph whose evaluation is the
constant term plus the argument times the linear coefficient.
**Proof:** Construct the graph on the first two finite ordinals and use two
Horner steps, starting at zero.
**Formalization:** The second coefficient belongs to the range of the graph. -/
theorem exists_integerPolynomialGraph_linear {a b : V} (ha : a ∈ˢ integerSet)
    (hb : b ∈ˢ integerSet) :
    ∃ p, p ∈ˢ finiteSequences integerSet ∧ b ∈ˢ ran p ∧
      ∀ x, x ∈ˢ realOrdinalSet → integerPolynomialGraphEval p x =
        realOrdinalAdd (value integerRealGraph a) (realOrdinalMul x (value integerRealGraph b)) := by
  classical
  let u : V := vsucc empty
  let p := graph (vsucc u) (fun i => if i = empty then a else b)
  let q := graph u (fun _ => b)
  let z := graph (empty : V) (fun _ => b)
  have hu : u ∈ˢ (omega : V) := vsucc_mem_omega empty_mem_omega
  have hd : dom p = vsucc u := dom_graph _ _
  have hq : dom q = u := dom_graph _ _
  have hz : dom z = empty := dom_graph _ _
  have hup : u ∈ˢ vsucc u := self_mem_vsucc _
  have h0u : empty ∈ˢ u := self_mem_vsucc _
  have h0p : empty ∈ˢ vsucc u := mem_vsucc.mpr (Or.inl h0u)
  have hune : u ≠ empty := ne_empty_of_mem h0u
  have hpoint : value p u = b := by
    change value (graph (vsucc u) (fun i => if i = empty then a else b)) u = b
    rw [value_graph_on _ _ hup, ite_eq_right hune]
  have hhead : value p empty = a := by
    change value (graph (vsucc u) (fun i => if i = empty then a else b)) empty = a
    rw [value_graph_on _ _ h0p, ite_eq_left rfl]
  have hqval : value q empty = b := value_graph_on _ _ h0u
  have hpf : IsFunctionFrom p (vsucc u) integerSet := by
    apply graph_isFunctionFrom
    intro i _
    split <;> assumption
  have hp : p ∈ˢ finiteSequences integerSet :=
    mem_finiteSequences.mpr ⟨vsucc u, vsucc_mem_omega hu, hpf⟩
  have hqm : q ∈ˢ finiteSequences integerSet :=
    mem_finiteSequences.mpr ⟨u, hu, graph_isFunctionFrom (fun _ _ => hb)⟩
  have hzm : z ∈ˢ finiteSequences integerSet :=
    mem_finiteSequences.mpr ⟨empty, empty_mem_omega, graph_isFunctionFrom (fun _ _ => hb)⟩
  refine ⟨p, hp, ?_, ?_⟩
  · rw [← hpoint]
    exact value_mem_ran hpf.1 (hd.symm ▸ hup)
  · intro x hx
    have hp_tail : ∀ i, i ∈ˢ dom q → value p (vsucc i) = value q i := by
      intro i hi
      rcases mem_vsucc.mp (hq ▸ hi) with hi | rfl
      · exact (not_mem_empty _ hi).elim
      · exact hpoint.trans hqval.symm
    have hq_tail : ∀ i, i ∈ˢ dom z → value q (vsucc i) = value z i :=
      fun i hi => (not_mem_empty i (hz ▸ hi)).elim
    have hbval : value integerRealGraph b ∈ˢ realOrdinalSet :=
      function_value_mem integerOrdinalRealGraph_isInjectionFrom.1 hb
    rw [integerPolynomialGraphEval_cons_ordinal hp hqm hx (hd.trans (congrArg vsucc hq.symm)) hp_tail,
      integerPolynomialGraphEval_cons_ordinal hqm hzm hx (hq.trans (congrArg vsucc hz.symm)) hq_tail,
      integerPolynomialGraphEval_zero_length_ordinal hzm hx hz, hhead, hqval, realOrdinalMul_zero hx,
      realOrdinalAdd_zero hbval]

/-- **Source:** Jech, Chapter 4, integer polynomial evaluation, p. 44.
**Statement:** Polynomial evaluation at an original real point lies in the
original real carrier.
**Proof:** Apply native evaluation closure and identify the cut carriers.
**Formalization:** This transfers membership between equal internal sets. -/
theorem integerPolynomialGraphEval_mem {p x : V} (hp : p ∈ˢ finiteSequences integerSet)
    (hx : x ∈ˢ realSet) : integerPolynomialGraphEval p x ∈ˢ realSet :=
  (realOrdinalSet_eq_realSet (V := V)) ▸
    integerPolynomialGraphEval_mem_ordinal hp ((realOrdinalSet_eq_realSet (V := V)).symm ▸ hx)

/-- **Source:** Jech, Chapter 4, integer polynomial evaluation, p. 44.
**Statement:** An empty coefficient graph evaluates to the original real zero.
**Proof:** Apply the native zero-length law and identify the zero cuts.
**Formalization:** This is equality of the two recorded zero sets. -/
theorem integerPolynomialGraphEval_zero_length {p x : V} (hp : p ∈ˢ finiteSequences integerSet)
    (hx : x ∈ˢ realSet) (hdom : dom p = empty) : integerPolynomialGraphEval p x = realZero :=
  (integerPolynomialGraphEval_zero_length_ordinal hp
    ((realOrdinalSet_eq_realSet (V := V)).symm ▸ hx) hdom).trans realOrdinalZero_eq

/-- **Source:** Jech, Chapter 4, integer polynomial evaluation, p. 44.
**Statement:** The native Horner step agrees with a step in the original cut operations.
**Proof:** Use the native head-tail equation and the operation comparisons.
**Formalization:** The coefficients, tail, and evaluation are internal graphs. -/
theorem integerPolynomialGraphEval_cons {p q x : V}
    (hp : p ∈ˢ finiteSequences integerSet) (hq : q ∈ˢ finiteSequences integerSet)
    (hx : x ∈ˢ realSet) (hdom : dom p = vsucc (dom q))
    (htail : ∀ i, i ∈ˢ dom q → value p (vsucc i) = value q i) :
    integerPolynomialGraphEval p x = realAdd (value integerRealGraph (value p empty))
      (realMul x (integerPolynomialGraphEval q x)) := by
  have h := integerPolynomialGraphEval_cons_ordinal hp hq
    ((realOrdinalSet_eq_realSet (V := V)).symm ▸ hx) hdom htail
  rwa [realOrdinalAdd_eq, realOrdinalMul_eq] at h

/-- **Source:** Jech, Chapter 4, finite roots in Exercise 4.3, p. 44.
**Statement:** The original real carrier contains finitely many zeros of
each nonzero integer coefficient graph.
**Proof:** The native root set is finite, and the two cut carriers and zeros agree.
**Formalization:** The two root sets are equal by their defining Separation conditions. -/
theorem integerPolynomialGraphRoots_finite {p : V} (hp : p ∈ˢ finiteSequences integerSet)
    (hnonzero : ∃ a, a ∈ˢ ran p ∧ a ≠ integerZero) :
    FiniteSet (sep realSet (fun x => integerPolynomialGraphEval p x = realZero)) := by
  have h := integerPolynomialGraphRoots_finite_ordinal hp hnonzero
  rwa [realOrdinalSet_eq_realSet, realOrdinalZero_eq] at h

end Jech.Chapter04
