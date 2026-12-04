import Jech.Chapter05.PolynomialGraphArithmetic

/-!
# Degree and monomials

For a nonzero normalized polynomial graph, the domain has a last
member. That index is its degree, and the coefficient there is nonzero.
The graph of a monomial is specified by putting one coefficient at one
index and zero elsewhere, then normalizing.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, polynomial degree in root adjunction,
p. 50. **Definition:** The degree is the union of the coefficient
domain. **Rationale:** In a nonzero normalized graph the domain is a
successor ordinal. **Formalization:** The zero graph has empty degree
by this totalized convention. -/
noncomputable def polynomialGraphDegree (p : V) : V := sUnion (dom p)

/-- **Source:** Jech, Chapter 5, polynomial degree in root adjunction,
p. 50. **Statement:** A normalized graph with no indices is the zero
polynomial. **Proof:** Every padded coefficient is zero.
**Formalization:** The zero polynomial is the empty graph. -/
theorem IsPolynomialCode.eq_empty_of_dom {K z p : V}
    (hp : IsPolynomialCode K z p) (hd : dom p = empty) : p = empty := by
  classical
  apply polynomialGraph_ext hp (polynomialGraphZero_isPolynomialCode K z)
  intro i _
  rw [polynomialGraphCoefficient_zero, polynomialGraphCoefficient, hd,
    ite_eq_right (not_mem_empty i)]

/-- **Source:** Jech, Chapter 5, polynomial degree in root adjunction,
p. 50. **Statement:** For a nonzero polynomial the degree is a finite
ordinal, and the domain is its successor. **Proof:** A nonempty finite
ordinal is a successor, and its union is its predecessor.
**Formalization:** The length and degree are both sets. -/
theorem IsPolynomialCode.degree_spec {K z p : V} (hp : IsPolynomialCode K z p)
    (hne : p ≠ empty) : polynomialGraphDegree p ∈ˢ (omega : V) ∧
      dom p = vsucc (polynomialGraphDegree p) := by
  obtain ⟨m, hm, hd⟩ := natural_is_successor hp.domain.1 (fun h => hne (hp.eq_empty_of_dom h))
  have hdegree : polynomialGraphDegree p = m := by
    unfold polynomialGraphDegree
    rw [hd, (ordinal_natural hm).union_succ]
  rw [hdegree]
  exact ⟨hm, hd⟩

/-- **Source:** Jech, Chapter 5, polynomial degree in root adjunction,
p. 50. **Statement:** The coefficient at the degree of a nonzero
normalized polynomial is nonzero. **Proof:** This is the defining
condition on the last coefficient. **Formalization:** The degree
belongs to the domain, so padding does not alter its value. -/
theorem IsPolynomialCode.coefficient_degree_ne {K z p : V}
    (hp : IsPolynomialCode K z p) (hne : p ≠ empty) :
    polynomialGraphCoefficient z p (polynomialGraphDegree p) ≠ z := by
  classical
  obtain ⟨hd, hdom⟩ := hp.degree_spec hne
  have hmem := hdom.symm ▸ self_mem_vsucc (polynomialGraphDegree p)
  rw [polynomialGraphCoefficient, ite_eq_left hmem]
  exact hp.2 _ hd hdom

/-- **Source:** Jech, Chapter 5, polynomial degree in root adjunction,
p. 50. **Statement:** If every coefficient at an index outside a given
finite ordinal is zero, the normalized domain is contained in that
ordinal. **Proof:** Otherwise the last coefficient is outside the
ordinal and is nonzero by normalization. **Formalization:** The bound
is expressed by inclusion of finite ordinals. -/
theorem IsPolynomialCode.dom_subset_of_coefficients {K z p n : V}
    (hp : IsPolynomialCode K z p) (hn : n ∈ˢ (omega : V))
    (hzero : ∀ i, i ∈ˢ (omega : V) → ¬ i ∈ˢ n → polynomialGraphCoefficient z p i = z) :
    dom p ⊆ˢ n := by
  have hnO := ordinal_natural hn
  have hpO := ordinal_natural hp.domain.1
  rcases hpO.trichotomy hnO with h | h | h
  · exact hnO.subset_of_mem h
  · exact h.symm ▸ Subset.refl n
  · have hne : p ≠ empty := by
      rintro rfl
      obtain ⟨y, hy⟩ := mem_dom.mp h
      exact not_mem_empty _ hy
    obtain ⟨hm, hd⟩ := hp.degree_spec hne
    have hlt := hd ▸ h
    have hnsub : n ⊆ˢ polynomialGraphDegree p := by
      rcases mem_vsucc.mp hlt with h | h
      · exact (ordinal_natural hm).subset_of_mem h
      · exact h ▸ Subset.refl _
    have hnot : ¬ polynomialGraphDegree p ∈ˢ n :=
      fun hm' => (ordinal_natural hm).not_mem_self (hnsub _ hm')
    exact (hp.coefficient_degree_ne hne (hzero _ hm hnot)).elim

private noncomputable def rawMonomial (K z a j : V) : V := by
  classical
  exact boundedGraph (vsucc j) K (fun i => if i = j then a else z)

private theorem rawMonomial_isFunctionFrom {K z a j : V} (hz : z ∈ˢ K) (ha : a ∈ˢ K) :
    IsFunctionFrom (rawMonomial K z a j) (vsucc j) K := by
  classical
  apply boundedGraph_isFunctionFrom
  intro i _
  by_cases h : i = j <;> simp [h, ha, hz]

private theorem rawMonomial_finite {K z a j : V} (hz : z ∈ˢ K) (ha : a ∈ˢ K)
    (hj : j ∈ˢ (omega : V)) : rawMonomial K z a j ∈ˢ finiteSequences K :=
  mem_finiteSequences.mpr ⟨vsucc j, vsucc_mem_omega hj, rawMonomial_isFunctionFrom hz ha⟩

/-- **Source:** Jech, Chapter 5, polynomial operations in root adjunction,
p. 50. **Definition:** Put a single prescribed coefficient at the given
index and zero at all other indices. **Rationale:** Normalization also
handles a zero prescribed coefficient. **Formalization:** A bounded
graph on the successor of the index supplies the sequence to normalize. -/
noncomputable def polynomialGraphMonomial (K z a j : V) : V :=
  polynomialGraphNormalize z (rawMonomial K z a j)

/-- **Source:** Jech, Chapter 5, polynomial operations in root adjunction,
p. 50. **Statement:** A monomial on a finite index is a polynomial code.
**Proof:** The raw graph is a sequence of carrier members, so its
normalization is valid. **Formalization:** The result is a set graph. -/
theorem polynomialGraphMonomial_isPolynomialCode {K z a j : V} (hz : z ∈ˢ K) (ha : a ∈ˢ K)
    (hj : j ∈ˢ (omega : V)) : IsPolynomialCode K z (polynomialGraphMonomial K z a j) :=
  polynomialGraphNormalize_isPolynomialCode (rawMonomial_finite hz ha hj)

/-- **Source:** Jech, Chapter 5, polynomial operations in root adjunction,
p. 50. **Statement:** A monomial has its prescribed coefficient at the
chosen index and zero elsewhere. **Proof:** Read the raw graph where
defined and apply padded lookup outside. **Formalization:** Normalizing
preserves every padded coefficient. -/
theorem polynomialGraphCoefficient_monomial {K z a j : V} (hz : z ∈ˢ K) (ha : a ∈ˢ K)
    (hj : j ∈ˢ (omega : V)) (i : V) [Decidable (i = j)] :
    polynomialGraphCoefficient z (polynomialGraphMonomial K z a j) i =
      if i = j then a else z := by
  classical
  rw [polynomialGraphMonomial, polynomialGraphCoefficient_normalize (rawMonomial_finite hz ha hj),
    polynomialGraphCoefficient, (rawMonomial_isFunctionFrom (j := j) hz ha).2.1]
  by_cases hi : i ∈ˢ vsucc j
  · rw [ite_eq_left hi]
    unfold rawMonomial
    have h := value_boundedGraph (F := fun t => if t = j then a else z) hi
      (B := K) (by by_cases he : i = j <;> simp [he, ha, hz])
    by_cases he : i = j <;> simpa [he] using h
  · have he : i ≠ j := fun hij => hi (hij.symm ▸ self_mem_vsucc j)
    rw [ite_eq_right hi, ite_eq_right he]

/-- **Source:** Jech, Chapter 5, polynomial operations in root adjunction,
p. 50. **Statement:** A monomial with nonzero coefficient has domain
the successor of its index. **Proof:** The coefficient is nonzero there,
and every coefficient outside the claimed domain is zero.
**Formalization:** Both inclusions are inclusions of finite ordinals. -/
theorem polynomialGraphMonomial_dom {K z a j : V} (hz : z ∈ˢ K) (ha : a ∈ˢ K)
    (hj : j ∈ˢ (omega : V)) (hne : a ≠ z) : dom (polynomialGraphMonomial K z a j) = vsucc j := by
  classical
  let m := polynomialGraphMonomial K z a j
  have hm : IsPolynomialCode K z m := polynomialGraphMonomial_isPolynomialCode hz ha hj
  have hjm : j ∈ˢ dom m := by
    apply Classical.byContradiction
    intro h
    have hcoeff : polynomialGraphCoefficient z m j = a := by
      rw [show m = polynomialGraphMonomial K z a j from rfl,
        polynomialGraphCoefficient_monomial hz ha hj, ite_eq_left rfl]
    rw [polynomialGraphCoefficient, ite_eq_right h] at hcoeff
    exact hne hcoeff.symm
  apply Subset.antisymm _ ((ordinal_natural hm.domain.1).succ_subset_iff.mpr hjm)
  apply hm.dom_subset_of_coefficients (vsucc_mem_omega hj)
  intro i _ hi
  have hij : i ≠ j := fun he => hi (he.symm ▸ self_mem_vsucc j)
  rw [polynomialGraphCoefficient_monomial hz ha hj, ite_eq_right hij]

end Jech.Chapter05
