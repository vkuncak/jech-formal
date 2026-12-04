import Jech.Chapter03.Countability

/-!
# Polynomials as finite coefficient graphs

A polynomial over an internal field is represented by a function with
domain a finite ordinal and values in the field carrier. The zero
polynomial has empty graph. For any other polynomial, the last
coefficient is nonzero. Removing trailing zeroes makes the graph
unique, so equality of coefficients gives equality of sets.

When evaluating a coefficient beyond the graph's domain, return the
field's zero. This convention lets us compare the coefficients of any
two polynomials on the common index set $\omega$.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** A normalized coefficient graph is a finite sequence in the
carrier whose last coefficient is nonzero whenever the domain is nonempty.
**Rationale:** A polynomial has exactly one graph after dropping trailing zeroes.
**Formalization:** The empty function is the zero code. A nonempty finite
domain is the successor of the ordinal indexing its last coefficient. -/
def IsPolynomialCode (K z p : V) : Prop :=
  p ∈ˢ finiteSequences K ∧
    ∀ m, m ∈ˢ (omega : V) → dom p = vsucc m → value p m ≠ z

/-- **Source:** Jech, Chapter 5, polynomial carrier for root adjunction, p. 50.
**Definition:** The set of all normalized polynomial codes over the carrier.
**Rationale:** All graphs are drawn from the single set of finite sequences.
**Formalization:** Separation enforces the nonzero last coefficient condition. -/
noncomputable def polynomialGraphSet (K z : V) : V :=
  sep (finiteSequences K) (IsPolynomialCode K z)

/-- **Source:** Jech, Chapter 5, polynomial carrier for root adjunction, p. 50.
**Statement:** The polynomial carrier consists exactly of normalized codes.
**Proof:** Unfold Separation and use the finite-sequence condition of the code.
**Formalization:** The membership equivalence is on the actual graph carrier. -/
theorem mem_polynomialGraphSet {K z p : V} :
    p ∈ˢ polynomialGraphSet K z ↔ IsPolynomialCode K z p :=
  ⟨fun h => (mem_sep.mp h).2, fun h => mem_sep.mpr ⟨h.1, h⟩⟩

/-- **Source:** Jech, Chapter 5, the coefficient operations of root adjunction, p. 50.
**Definition:** Read the value of the coefficient graph on its domain and
return zero elsewhere.
**Rationale:** Padding compares polynomials of different lengths at a common index.
**Formalization:** The index and the output are sets. -/
noncomputable def polynomialGraphCoefficient (z p i : V) : V := by
  classical
  exact if i ∈ˢ dom p then value p i else z

/-- **Source:** Jech, Chapter 5, finite coefficient graphs for root adjunction, p. 50.
**Statement:** A code's domain is in omega, and its graph is a function into the carrier.
**Proof:** Take the length witnessing membership in the finite-sequence carrier.
**Formalization:** The given graph supplies its own exact domain. -/
theorem IsPolynomialCode.domain {K z p : V} (hp : IsPolynomialCode K z p) :
    dom p ∈ˢ (omega : V) ∧ IsFunctionFrom p (dom p) K := by
  obtain ⟨n, hn, hf⟩ := mem_finiteSequences.mp hp.1
  rw [hf.2.1]
  exact ⟨hn, hf⟩

private theorem longer_code_has_nonzero_coefficient
    {K z p q : V} (hp : IsPolynomialCode K z p) (h : dom q ∈ˢ dom p) :
    ∃ i, i ∈ˢ (omega : V) ∧
      polynomialGraphCoefficient z p i ≠ polynomialGraphCoefficient z q i := by
  classical
  obtain ⟨i, hi, hpi⟩ := natural_is_successor hp.domain.1 (ne_empty_of_mem h)
  have hip : i ∈ˢ dom p := hpi.symm ▸ self_mem_vsucc i
  have hqi : dom q ⊆ˢ i := by
    rcases mem_vsucc.mp (hpi ▸ h) with hlt | he
    · exact (ordinal_natural hi).subset_of_mem hlt
    · exact he ▸ Subset.refl i
  have hiq : ¬ i ∈ˢ dom q := fun hmem => not_mem_self i (hqi i hmem)
  refine ⟨i, hi, ?_⟩
  simpa only [polynomialGraphCoefficient, ite_eq_left hip, ite_eq_right hiq] using hp.2 i hi hpi

/-- **Source:** Jech, Chapter 5, equality of polynomials for root adjunction, p. 50.
**Statement:** Normalized polynomial graphs with the same padded coefficients
on omega are equal.
**Proof idea:** A longer graph would have a nonzero coefficient at an
index where the shorter graph is zero. With equal domains, apply extensionality.
**Formalization:** Both the comparison of domains and the function equality
use internal sets. -/
theorem polynomialGraph_ext {K z p q : V}
    (hp : IsPolynomialCode K z p) (hq : IsPolynomialCode K z q)
    (he : ∀ i, i ∈ˢ (omega : V) →
      polynomialGraphCoefficient z p i = polynomialGraphCoefficient z q i) : p = q := by
  classical
  have hdp := hp.domain
  have hdq := hq.domain
  have hdom : dom p = dom q := by
    rcases (ordinal_natural hdp.1).trichotomy (ordinal_natural hdq.1) with h | h | h
    · obtain ⟨i, hi, hn⟩ := longer_code_has_nonzero_coefficient hq h
      exact (hn (he i hi).symm).elim
    · exact h
    · obtain ⟨i, hi, hn⟩ := longer_code_has_nonzero_coefficient hp h
      exact (hn (he i hi)).elim
  apply function_ext hdp.2.1 hdq.2.1 hdom
  intro i hip
  have hiq : i ∈ˢ dom q := hdom ▸ hip
  have hi := (ordinal_omega (V := V)).transitive _ i hdp.1 hip
  simpa only [polynomialGraphCoefficient, ite_eq_left hip, ite_eq_left hiq] using he i hi

/-- **Source:** Jech, Chapter 5, polynomial coefficients for root adjunction, p. 50.
**Statement:** Padding with a carrier element keeps every coefficient in the carrier.
**Proof:** Use the graph's range on its domain and the given zero elsewhere.
**Formalization:** The assertion applies to any set used as an index. -/
theorem polynomialGraphCoefficient_mem {K z p : V}
    (hz : z ∈ˢ K) (hp : IsPolynomialCode K z p) (i : V) :
    polynomialGraphCoefficient z p i ∈ˢ K := by
  classical
  by_cases hi : i ∈ˢ dom p
  · have hf := hp.domain.2
    rw [polynomialGraphCoefficient, ite_eq_left hi]
    exact hf.2.2 _ (value_mem_ran hf.1 hi)
  · rw [polynomialGraphCoefficient, ite_eq_right hi]
    exact hz

end Jech.Chapter05
