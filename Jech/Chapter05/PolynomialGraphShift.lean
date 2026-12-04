import Jech.Chapter05.PolynomialGraphs

/-!
# Multiplication by the polynomial variable

Multiplication by the variable places the zero coefficient at index zero
and moves each old coefficient to its successor index. We select this
new graph from the product of the new ordinal domain and the coefficient
carrier. The empty coefficient graph represents zero and stays empty.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u

variable {V : Type u} [SetTheory V]

private theorem shiftIndex_iff {d i : V} (hd : IsOrdinal d) (hi : IsOrdinal i) :
    vsucc i ∈ˢ vsucc d ↔ i ∈ˢ d := by
  rw [mem_vsucc, or_comm, ← hi.succ.subset_iff hd, hd.succ_subset_iff]

private noncomputable def shiftedValue (z p j : V) : V := by
  classical
  exact if j = empty then z else value p (sUnion j)

private noncomputable def shiftGraph (K z p : V) : V :=
  sep (prod (vsucc (dom p)) K) (fun q => pairSecond q = shiftedValue z p (pairFirst q))

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** Shift all stored coefficients one place and put zero at the
constant index, retaining the empty code for the zero polynomial.
**Rationale:** Shifting implements multiplication by the polynomial variable.
**Formalization:** The new graph is a Separation subset of the product of
an internal natural ordinal with the coefficient carrier. -/
noncomputable def polynomialGraphMulVariable (K z p : V) : V := by
  classical
  exact if dom p = empty then p else shiftGraph K z p

private theorem shiftedValue_mem {K z p : V} (hz : z ∈ˢ K)
    (hp : IsPolynomialCode K z p) {j : V} (hj : j ∈ˢ vsucc (dom p)) :
    shiftedValue z p j ∈ˢ K := by
  classical
  have ⟨hn, hf⟩ := hp.domain
  unfold shiftedValue
  by_cases hzero : j = empty
  · rw [ite_eq_left hzero]
    exact hz
  · rw [ite_eq_right hzero]
    have hjω := omega_transitive (vsucc (dom p)) j (vsucc_mem_omega hn) hj
    obtain ⟨i, hi, hji⟩ := natural_is_successor hjω hzero
    rw [hji, (ordinal_natural hi).union_succ]
    exact hf.2.2 _ (value_mem_ran hf.1
      ((shiftIndex_iff (ordinal_natural hn) (ordinal_natural hi)).mp (hji ▸ hj)))

private theorem kpair_mem_shiftGraph {K z p j a : V} :
    kpair j a ∈ˢ shiftGraph K z p ↔
      (j ∈ˢ vsucc (dom p) ∧ a ∈ˢ K) ∧ a = shiftedValue z p j := by
  simp only [shiftGraph, mem_sep, kpair_mem_prod, pairFirst_kpair, pairSecond_kpair]

private theorem kpair_shiftedValue_mem {K z p j : V} (hz : z ∈ˢ K)
    (hp : IsPolynomialCode K z p) (hj : j ∈ˢ vsucc (dom p)) :
    kpair j (shiftedValue z p j) ∈ˢ shiftGraph K z p :=
  kpair_mem_shiftGraph.mpr ⟨⟨hj, shiftedValue_mem hz hp hj⟩, rfl⟩

private theorem shiftGraph_isFunction {K z p : V} : IsFunction (shiftGraph K z p) := by
  constructor
  · intro q hq
    obtain ⟨j, _, a, _, he⟩ := mem_prod.mp (mem_sep.mp hq).1
    exact ⟨j, a, he⟩
  · intro _ _ _ hy hz
    exact (kpair_mem_shiftGraph.mp hy).2.trans (kpair_mem_shiftGraph.mp hz).2.symm

private theorem shiftGraph_isFunctionFrom {K z p : V} (hz : z ∈ˢ K)
    (hp : IsPolynomialCode K z p) :
    IsFunctionFrom (shiftGraph K z p) (vsucc (dom p)) K := by
  refine ⟨shiftGraph_isFunction, ?_, ?_⟩
  · apply ext
    intro j
    constructor
    · intro hj
      obtain ⟨a, ha⟩ := mem_dom.mp hj
      exact (kpair_mem_shiftGraph.mp ha).1.1
    · intro hj
      exact mem_dom.mpr ⟨_, kpair_shiftedValue_mem hz hp hj⟩
  · intro a ha
    obtain ⟨j, hj⟩ := mem_ran.mp ha
    exact (kpair_mem_shiftGraph.mp hj).1.2

private theorem shiftGraph_value_on {K z p j : V} (hz : z ∈ˢ K)
    (hp : IsPolynomialCode K z p) (hj : j ∈ˢ vsucc (dom p)) :
    value (shiftGraph K z p) j = shiftedValue z p j :=
  value_eq_of_pair shiftGraph_isFunction (kpair_shiftedValue_mem hz hp hj)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Multiplication by the variable preserves the normalized
finite coefficient graph.
**Proof:** Every shifted coefficient still belongs to the given carrier. For
a nonzero input graph, the last coefficient of the shift is the old last
coefficient, and therefore remains nonzero.
**Formalization:** The nonempty branch extends the exact natural ordinal
domain by one. The empty branch keeps the canonical zero graph. -/
theorem polynomialGraphMulVariable_isPolynomialCode {K z p : V} (hz : z ∈ˢ K)
    (hp : IsPolynomialCode K z p) : IsPolynomialCode K z (polynomialGraphMulVariable K z p) := by
  classical
  unfold polynomialGraphMulVariable
  by_cases hzero : dom p = empty
  · rw [ite_eq_left hzero]
    exact hp
  · rw [ite_eq_right hzero]
    have hdom := hp.domain.1
    refine ⟨mem_finiteSequences.mpr ⟨vsucc (dom p), vsucc_mem_omega hdom,
      shiftGraph_isFunctionFrom hz hp⟩, ?_⟩
    intro m hm he
    rw [(shiftGraph_isFunctionFrom hz hp).2.1] at he
    have hEq : m = dom p := by
      have hu := congrArg sUnion he
      rw [(ordinal_natural hdom).union_succ, (ordinal_natural hm).union_succ] at hu
      exact hu.symm
    subst m
    rw [shiftGraph_value_on hz hp (self_mem_vsucc (dom p))]
    unfold shiftedValue
    rw [ite_eq_right hzero]
    obtain ⟨i, hi, he⟩ := natural_is_successor hdom hzero
    have hu : sUnion (dom p) = i := by rw [he, (ordinal_natural hi).union_succ]
    rw [hu]
    exact hp.2 i hi he

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The constant coefficient vanishes after multiplication
by the variable.
**Proof:** An empty code reads as zero at every index. A shifted nonempty
code places zero at the initial index.
**Formalization:** Coefficient lookup pads out-of-domain indices with the
specified zero of the coefficient field. -/
theorem polynomialGraphMulVariable_coefficient_zero {K z p : V} (hz : z ∈ˢ K)
    (hp : IsPolynomialCode K z p) :
    polynomialGraphCoefficient z (polynomialGraphMulVariable K z p) empty = z := by
  classical
  unfold polynomialGraphMulVariable
  by_cases hzero : dom p = empty
  · rw [ite_eq_left hzero]
    simp only [polynomialGraphCoefficient, hzero, not_mem_empty, ite_false]
  · rw [ite_eq_right hzero]
    have hdom := hp.domain.1
    have hindex := ((ordinal_natural hdom).succ.zero_mem_iff).mpr (vsucc_ne_empty (dom p))
    simp only [polynomialGraphCoefficient, (shiftGraph_isFunctionFrom hz hp).2.1, hindex, ite_true]
    rw [shiftGraph_value_on hz hp hindex]
    simp only [shiftedValue, ite_true]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The coefficient at a successor index after multiplication
by the variable is the old coefficient at the predecessor.
**Proof:** The successor is in the new domain exactly when the index
was in the old one. In that case its union recovers the index itself.
**Formalization:** Both coefficients use padded lookup, so the identity
also holds at indices beyond the support and for the empty graph. -/
theorem polynomialGraphMulVariable_coefficient_succ {K z p i : V} (hz : z ∈ˢ K)
    (hp : IsPolynomialCode K z p) (hi : i ∈ˢ (omega : V)) :
    polynomialGraphCoefficient z (polynomialGraphMulVariable K z p) (vsucc i) =
      polynomialGraphCoefficient z p i := by
  classical
  unfold polynomialGraphMulVariable
  by_cases hzero : dom p = empty
  · rw [ite_eq_left hzero]
    simp only [polynomialGraphCoefficient, hzero, not_mem_empty, ite_false]
  · rw [ite_eq_right hzero]
    have hdom := hp.domain.1
    have hj := shiftIndex_iff (ordinal_natural hdom) (ordinal_natural hi)
    by_cases hin : i ∈ˢ dom p
    · simp only [polynomialGraphCoefficient, (shiftGraph_isFunctionFrom hz hp).2.1, hj, hin, ite_true]
      rw [shiftGraph_value_on hz hp (hj.mpr hin)]
      unfold shiftedValue
      rw [ite_eq_right (vsucc_ne_empty i), (ordinal_natural hi).union_succ]
    · simp only [polynomialGraphCoefficient, (shiftGraph_isFunctionFrom hz hp).2.1, hj, hin, ite_false]

end Jech.Chapter05
