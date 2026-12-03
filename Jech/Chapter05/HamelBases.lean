import Jech.Chapter05.LinearIndependence

/-!
# Every vector space has a basis

## From maximal independence to spanning

**Basis theorem.** Assuming the Axiom of Choice, every vector
space over a field has a basis. More generally, every independent
subset extends to a basis.

Here a **Hamel basis** is an independent subset whose linear span
is the whole vector space. The adjective distinguishes this
algebraic notion, in which only finite linear expressions are
used, from the infinite convergence notions that arise in
analysis. Span membership has already been proved to have a
finite witness.

There are two logically separate steps. The finite-character
maximal-extension theorem supplies a maximal independent
superset of the given independent set. The algebraic extension
lemma then proves that this maximal set spans the space:
if a vector were outside its span, adjoining that vector would
preserve independence and strictly enlarge the set.

This proves the first named application of Zorn's lemma on
page 50 with its full field and vector-space scope. The field
need not be ordered, finite-dimensionality is not assumed,
and the zero vector space is included. Its basis is empty.

<details class="proof" markdown="1">
<summary>Proof of basis existence and extension</summary>

Apply the internal maximal-extension theorem to the actual
finite-character family of all independent subsets of $E$,
starting with the specified independent set. It returns an
actual maximal set $B$. Suppose $v\in E$ did not belong to
the span of $B$. The verified one-vector argument says that
$B\cup\{v\}$ is independent. Maximality would force this
enlargement to equal $B$, putting $v$ back in $B$ and hence
in its span, a contradiction. Therefore every vector lies
in the span of $B$.

For existence without a prescribed starting set, start with
the empty independent family. No separate nonzero-space
hypothesis is needed. The span of the empty set was proved
to be exactly the zero subspace, so the empty set is a basis
precisely when $E$ is that zero subspace.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]
variable {K k0 k1 E v0 : V}
variable {addK mulK addE : V → V → V} {negK invK negE : V → V}
variable {smul : V → V → V}
variable {hK : IsFieldOn K k0 k1 addK mulK negK invK}
variable {hE : IsVectorSpaceOn hK E v0 addE negE smul}

/-- **Source:** Jech, Chapter 5, vector-space bases among the named Zorn applications, p.50.
**Definition:** A Hamel basis is a linearly independent subset whose constructed span equals the vector carrier.
**Rationale:** Specifies both independence and generation in the ordinary algebraic sense.
**Formalization:** The basis is an actual set in V and its span is the proved internal least subspace. -/
def IsHamelBasis (hE : IsVectorSpaceOn hK E v0 addE negE smul) (B : V) : Prop :=
  IsLinearlyIndependent hE B ∧ linearSpan hE B = E

/-- **Source:** Jech, Chapter 5, the spanning step in the vector-space basis application, p.50.
**Statement:** An inclusion-maximal independent subset spans the whole vector space.
**Proof:** A vector outside the span could be adjoined while preserving independence, contradicting maximality.
**Formalization:** The one-vector enlargement property is already proved from field and vector-space axioms.
**Axiom note:** This implication itself needs no internal Choice. -/
theorem maximal_linearlyIndependent_spans {B : V} (hB : IsLinearlyIndependent hE B)
    (hmax : ∀ C, IsLinearlyIndependent hE C → B ⊆ˢ C → C = B) :
    linearSpan hE B = E := by
  classical
  apply Subset.antisymm (linearSpan_isSubspace hE B).subset
  intro v hv
  apply Classical.byContradiction
  intro hn
  have he := hmax (binUnion B (sing v)) (hB.adjoin_of_not_mem_span hv hn)
    (fun x hx => mem_binUnion.mpr (Or.inl hx))
  have hvB : v ∈ˢ B := he ▸ mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
  exact hn (subset_linearSpan hB.1 v hvB)

/-- **Source:** Jech, Chapter 5, maximality interpretation of a vector-space basis, p.50.
**Statement:** A basis is maximal among independent subsets.
**Proof:** A new vector in a larger independent family would lie in the span of the old basis, which is contained among its other generators.
**Formalization:** Proves the converse to the maximal-independent spanning argument. -/
theorem IsHamelBasis.maximal {B : V} (hB : IsHamelBasis hE B)
    {C : V} (hC : IsLinearlyIndependent hE C) (hBC : B ⊆ˢ C) : C = B := by
  classical
  apply Subset.antisymm _ hBC
  intro x hx
  apply Classical.byContradiction
  intro hn
  have hxspan : x ∈ˢ linearSpan hE B := hB.2.symm ▸ hC.1 x hx
  apply hC.2 x hx
  apply linearSpan_mono ?_ x hxspan
  intro y hy
  refine mem_diff.mpr ⟨hBC y hy, ?_⟩
  intro hys
  exact hn ((mem_sing.mp hys) ▸ hy)

/-- **Source:** Jech, Chapter 5, vector-space basis application of Zorn, p.50.
**Statement:** Under AC every independent set extends to an actual Hamel basis.
**Proof:** Apply maximal extension to the internal finite-character family of independent sets, then prove that the maximal result spans.
**Formalization:** Exhibits the actual basis carrier and the containment of the prescribed independent set.
**Axiom note:** AC is used only through the already proved finite-character maximal-extension theorem. -/
theorem IsLinearlyIndependent.extends_basis {A : V}
    (hA : IsLinearlyIndependent hE A) (hAC : AxiomOfChoice V) :
    ∃ B, IsHamelBasis hE B ∧ A ⊆ˢ B := by
  obtain ⟨B, hBF, hAB, hm⟩ :=
    (independentVectorSets_finiteCharacter hE).maximal_extension hAC
      (mem_independentVectorSets.mpr hA)
  have hB : IsLinearlyIndependent hE B := mem_independentVectorSets.mp hBF
  exact ⟨B, ⟨hB, maximal_linearlyIndependent_spans hB
    (fun C hC hBC => hm C (mem_independentVectorSets.mpr hC) hBC)⟩, hAB⟩

/-- **Source:** Jech, Chapter 5, named application: every vector space has a basis, p.50.
**Statement:** Every internal vector space over an internal field has an actual Hamel basis under AC.
**Proof:** Extend the empty independent set to a basis by the verified maximal-extension argument.
**Formalization:** Retains arbitrary field characteristic and vector-space dimension, including the zero space.
**Axiom note:** The Axiom of Choice is an explicit premise, not an additional field or vector-space axiom. -/
theorem vectorSpace_basis (hAC : AxiomOfChoice V)
    (hE : IsVectorSpaceOn hK E v0 addE negE smul) :
    ∃ B, IsHamelBasis hE B := by
  obtain ⟨B, hB, _⟩ := (linearlyIndependent_empty hE).extends_basis hAC
  exact ⟨B, hB⟩

/-- **Source:** Jech, Chapter 5, zero-dimensional boundary of the basis theorem, p.50.
**Statement:** The empty family is a basis exactly when the vector carrier consists only of its zero.
**Proof:** The empty set is independent and its span is exactly the zero singleton.
**Formalization:** Makes the boundary explicit without Choice. -/
theorem empty_hamelBasis_iff (hE : IsVectorSpaceOn hK E v0 addE negE smul) :
    IsHamelBasis hE empty ↔ E = sing v0 := by
  constructor
  · intro h
    exact h.2.symm.trans (linearSpan_empty hE)
  · intro he
    exact ⟨linearlyIndependent_empty hE, (linearSpan_empty hE).trans he.symm⟩

/-- **Source:** Jech, Chapter 5, uniqueness of the zero-space basis, p.50.
**Statement:** A basis in the zero vector space is the empty set.
**Proof:** A nonempty basis would contain the zero vector, contrary to independence.
**Formalization:** The zero-space hypothesis is equality of actual carriers. -/
theorem IsHamelBasis.eq_empty_of_zeroSpace {B : V} (hB : IsHamelBasis hE B)
    (he : E = sing v0) : B = empty := by
  apply eq_empty
  intro x hx
  have hx0 := mem_sing.mp (he ▸ hB.1.1 x hx)
  exact hB.1.zero_not_mem (hx0 ▸ hx)

end Jech.Chapter05
