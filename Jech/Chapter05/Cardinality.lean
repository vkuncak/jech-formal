import Jech.Chapter05.WellOrdering
import Jech.Chapter03.Cofinality

/-!
# Cardinal representatives under Choice

## Every set now has a cardinal number

Chapter 3 assigned a least ordinal representative to a set whenever
that set was known to be well-orderable. The Well-Ordering Theorem
now supplies this premise for every set. We can therefore write
$|A|$ for the unique initial ordinal equinumerous with $A$.

The uniqueness is important. A proof of Choice, or a well-order used
along the way, does not become extra mathematical data attached to
the cardinal number. Two sets have equal cardinal numbers exactly
when there is an actual bijection between them. Likewise, comparison
of their cardinal numbers is equivalent to the existence of an
actual injection between the original sets.

The Lean notation below keeps the Choice premise explicit as
`cardinality hAC A`. This makes the assumptions visible when later
arithmetic uses the cardinal number of an arbitrary power set or
function space.

<details class="proof" markdown="1">
<summary>Existence and comparison of representatives</summary>

Well-order the set, take its ordinal order type, and then take the
least equinumerous ordinal, as already proved in Chapter 3. This
least ordinal is a cardinal. Transport any injection or bijection
through the two representative bijections. Between cardinal
ordinals, injection comparison is inclusion and strict comparison
is membership. These translations establish every comparison rule
below without defining cardinal numbers as proper equivalence classes.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, cardinal arithmetic under AC, p.51.
**Definition:** The cardinality of any set is its least equinumerous ordinal, using the Well-Ordering Theorem.
**Rationale:** Every set now has an initial-ordinal representative.
**Formalization:** Uses the Chapter 3 cardinal construction with an explicit proof parameter.
**Axiom note:** The well-orderability premise is supplied by the stated AC hypothesis. -/
noncomputable def cardinality (hAC : AxiomOfChoice V) (A : V) : V :=
  cardinalOf A (well_ordering_principle hAC A).hasOrdinalCardinality

/-- **Source:** Jech, Chapter 5, cardinal representatives, p.51.
**Statement:** Every cardinality value is a cardinal ordinal.
**Proof:** Apply the initiality theorem for the least ordinal representative.
**Formalization:** The actual representative belongs to the original set universe. -/
theorem cardinality_isCardinal (hAC : AxiomOfChoice V) (A : V) :
    IsCardinal (cardinality hAC A) := cardinalOf_cardinal _

/-- **Source:** Jech, Chapter 5, cardinal representatives, p.51.
**Statement:** Every set is equinumerous with its cardinality.
**Proof:** Use the bijection supplied by the least-representative theorem.
**Formalization:** Equinumerosity includes an actual internal bijection graph. -/
theorem cardinality_equinumerous (hAC : AxiomOfChoice V) (A : V) :
    EquinumerousSets A (cardinality hAC A) := cardinalOf_equinumerous _

/-- **Source:** Jech, Chapter 5, uniqueness of cardinal representatives, p.51.
**Statement:** A known equinumerous cardinal is the canonical cardinality.
**Proof:** Apply uniqueness of initial ordinal representatives.
**Formalization:** Useful for evaluating cardinalities of explicit constructions. -/
theorem cardinality_eq_of_cardinal (hAC : AxiomOfChoice V) {A k : V}
    (hk : IsCardinal k) (he : EquinumerousSets A k) : cardinality hAC A = k :=
  cardinalOf_eq_of_cardinal _ hk he

/-- **Source:** Jech, Chapter 5, cardinal numbers as their own representatives, p.51.
**Statement:** The cardinality of a cardinal is itself.
**Proof:** Use its identity bijection and representative uniqueness.
**Formalization:** This is an equality of internal sets. -/
theorem cardinality_of_cardinal (hAC : AxiomOfChoice V) {k : V} (hk : IsCardinal k) :
    cardinality hAC k = k := cardinality_eq_of_cardinal hAC hk (EquinumerousSets.refl k)

/-- **Source:** Jech, Chapter 5, equality of cardinal numbers, p.51.
**Statement:** Two cardinality values are equal exactly when their original sets are equinumerous.
**Proof:** Apply the Chapter 3 representative-independence equivalence.
**Formalization:** No choice of particular representative bijections appears in the statement. -/
theorem cardinality_eq_iff (hAC : AxiomOfChoice V) {A B : V} :
    cardinality hAC A = cardinality hAC B ↔ EquinumerousSets A B :=
  cardinalOf_eq_iff _ _

/-- **Source:** Jech, Chapter 5, representative independence, p.51.
**Statement:** Equinumerous sets have equal cardinalities.
**Proof:** Use the equality characterization.
**Formalization:** Packages transport through an already constructed bijection. -/
theorem cardinality_congr (hAC : AxiomOfChoice V) {A B : V}
    (h : EquinumerousSets A B) : cardinality hAC A = cardinality hAC B :=
  (cardinality_eq_iff hAC).mpr h

/-- **Source:** Jech, Chapter 5, uniqueness of cardinality, p.51.
**Statement:** The representative does not depend on which proof of Choice is supplied.
**Proof:** The definition's proof arguments are proof-irrelevant.
**Formalization:** Keeps the explicit premise from introducing artificial mathematical dependence. -/
theorem cardinality_choice_independent (hAC hAC' : AxiomOfChoice V) (A : V) :
    cardinality hAC A = cardinality hAC' A := rfl

/-- **Source:** Jech, Chapter 5, comparison of cardinal numbers, p.51.
**Statement:** Inclusion of cardinal representatives is equivalent to an injection between the original sets.
**Proof:** Transport the injection comparison through representative bijections.
**Formalization:** Non-strict cardinal order is actual inclusion of initial ordinals. -/
theorem cardinality_le_iff (hAC : AxiomOfChoice V) {A B : V} :
    cardinality hAC A ⊆ˢ cardinality hAC B ↔ CardinalLE A B := by
  rw [← cardinalLE_iff_subset_of_cardinals (cardinality_isCardinal hAC A)
    (cardinality_isCardinal hAC B)]
  exact (cardinalLE_congr (cardinality_equinumerous hAC A) (cardinality_equinumerous hAC B)).symm

/-- **Source:** Jech, Chapter 5, strict cardinal comparison, p.51.
**Statement:** Membership of cardinal representatives is equivalent to strict comparison of the original sets.
**Proof:** Weak comparison is inclusion and equality is equinumerosity; use strict ordinal comparison.
**Formalization:** Strict cardinal order is actual membership of initial ordinals. -/
theorem cardinality_lt_iff (hAC : AxiomOfChoice V) {A B : V} :
    cardinality hAC A ∈ˢ cardinality hAC B ↔ CardinalLT A B := by
  constructor
  · intro h
    refine ⟨(cardinality_le_iff hAC).mp ((cardinality_isCardinal hAC B).ordinal.subset_of_mem h), ?_⟩
    intro he
    have heq := cardinality_congr hAC he
    rw [heq] at h
    exact (cardinality_isCardinal hAC B).ordinal.not_mem_self h
  · rintro ⟨hle, hne⟩
    apply (cardinality_isCardinal hAC A).ordinal.mem_of_subset_of_ne
      (cardinality_isCardinal hAC B).ordinal ((cardinality_le_iff hAC).mpr hle)
    exact fun he => hne ((cardinality_eq_iff hAC).mp he)

/-- **Source:** Jech, Chapter 5, monotonicity of cardinality, p.51.
**Statement:** A subset has cardinality at most that of its containing set.
**Proof:** The inclusion map is an internal injection.
**Formalization:** Expresses the resulting comparison as representative inclusion. -/
theorem cardinality_mono (hAC : AxiomOfChoice V) {A B : V} (h : A ⊆ˢ B) :
    cardinality hAC A ⊆ˢ cardinality hAC B :=
  (cardinality_le_iff hAC).mpr (cardinalLE_of_subset h)

/-- **Source:** Jech, Chapter 5, total comparison under Choice, p.51.
**Statement:** Any two sets admit an injection in at least one direction.
**Proof:** Compare their cardinal ordinals by inclusion.
**Formalization:** The conclusion is stated using actual internal graph witnesses. -/
theorem cardinalLE_total (hAC : AxiomOfChoice V) (A B : V) : CardinalLE A B ∨ CardinalLE B A := by
  rcases (cardinality_isCardinal hAC A).ordinal.subset_total (cardinality_isCardinal hAC B).ordinal with h | h
  · exact Or.inl ((cardinality_le_iff hAC).mp h)
  · exact Or.inr ((cardinality_le_iff hAC).mp h)

/-- **Source:** Jech, Chapter 5, cardinality of the empty set, p.51.
**Statement:** The empty set has cardinality zero.
**Proof:** Zero is a finite cardinal and is its own representative.
**Formalization:** Uses the actual empty ordinal. -/
theorem cardinality_empty (hAC : AxiomOfChoice V) : cardinality hAC (empty : V) = empty :=
  cardinality_of_cardinal hAC (vnat_isCardinal 0)

/-- **Source:** Jech, Chapter 5, cardinality of omega, p.51.
**Statement:** Omega is its own cardinality.
**Proof:** Omega is the first infinite cardinal.
**Formalization:** Connects the Chapter 3 cardinal theorem with the unrestricted wrapper. -/
theorem cardinality_omega (hAC : AxiomOfChoice V) : cardinality hAC (omega : V) = omega :=
  cardinality_of_cardinal hAC omega_isCardinal

/-- **Source:** Jech, Chapter 5, finite versus infinite cardinality, p.51.
**Statement:** A set is finite exactly when its cardinality is a natural ordinal.
**Proof:** Specialize the Chapter 3 finite-cardinality characterization.
**Formalization:** Uses the original internal finiteness predicate. -/
theorem finiteSet_iff_cardinality_mem_omega (hAC : AxiomOfChoice V) {A : V} :
    FiniteSet A ↔ cardinality hAC A ∈ˢ (omega : V) :=
  finiteSet_iff_cardinalOf_mem_omega _

/-- **Source:** Jech, Chapter 5, all infinite sets have infinite cardinality, p.51.
**Statement:** An infinite set has cardinality at least omega.
**Proof:** A smaller representative would be a natural cardinal and make the original set finite.
**Formalization:** States infinitude as the actual omega inclusion used by cardinal arithmetic. -/
theorem omega_subset_cardinality (hAC : AxiomOfChoice V) {A : V} (hA : InfiniteSet A) :
    (omega : V) ⊆ˢ cardinality hAC A := by
  rcases ordinal_omega.trichotomy (cardinality_isCardinal hAC A).ordinal with h | h | h
  · exact (cardinality_isCardinal hAC A).ordinal.subset_of_mem h
  · exact h ▸ Subset.refl (omega : V)
  · exact (hA ((finiteSet_iff_cardinality_mem_omega hAC).mpr h)).elim

/-- **Source:** Jech, Chapter 5, size of a surjective image under Choice, pp.48–51.
**Statement:** The target of an internal surjection injects into its source.
**Proof:** Replace the source by its cardinal ordinal and choose the least preimage there.
**Formalization:** Choice is consumed by well-ordering the source; the subsequent selection is least-ordinal selection. -/
theorem cardinalLE_of_projectsOnto (hAC : AxiomOfChoice V) {A B : V}
    (h : ProjectsOnto A B) : CardinalLE B A := by
  have he := cardinality_equinumerous hAC A
  exact ((he.symm.projectsOnto.trans h).cardinalLE_of_ordinal
    (cardinality_isCardinal hAC A).ordinal).trans he.symm.cardinalLE

/-- **Source:** Jech, Chapter 5, cardinal bounds for images, pp.48–51.
**Statement:** An assignment's image has cardinality at most that of its domain.
**Proof:** The assignment graph is onto its image, so the preceding projection comparison applies.
**Formalization:** Both the graph and its Replacement image are actual internal sets. -/
theorem cardinality_image_le (hAC : AxiomOfChoice V) (A : V) (F : V → V) :
    cardinality hAC (image F A) ⊆ˢ cardinality hAC A := by
  apply (cardinality_le_iff hAC).mpr
  apply cardinalLE_of_projectsOnto hAC
  refine ⟨graph A F, graph_isFunctionOnto (fun x hx => mem_image.mpr ⟨x, hx, rfl⟩) ?_⟩
  intro y hy
  obtain ⟨x, hx, he⟩ := mem_image.mp hy
  exact ⟨x, hx, he.symm⟩

end Jech.Chapter05
