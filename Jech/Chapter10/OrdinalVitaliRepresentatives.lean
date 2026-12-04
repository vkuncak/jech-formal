import Jech.Chapter10.OrdinalRealTranslations
import Jech.Chapter04.RationalOrdinalPrincipalCuts
import Jech.Chapter04.RealOrdinalMetric
import Jech.Chapter05.Zorn

/-!
# Vitali representatives of ordinal real cuts

Differences in the image of the ordinal rational field define an internal
equivalence relation. Zorn's lemma selects a maximal separated subset
of the unit interval. Maximality supplies a representative for every
class meeting the interval.
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, rational differences in Exercise 10.1, p. 137.
**Definition:** The ordinal rational reals are the principal cuts of the normalized ordinal rationals.
**Rationale:** This internal carrier supplies the differences in the Vitali equivalence relation.
**Formalization:** The image is formed from the ordinal rational carrier. -/
noncomputable def ordinalRationalReals : V := image rationalOrdinalReal rationalOrdinalSet

/-- **Source:** Jech, Chapter 10, rational differences in Exercise 10.1, p. 137.
**Statement:** Every ordinal rational real belongs to the ordinal cut carrier.
**Proof:** A principal cut of a normalized ordinal rational is a real cut.
**Formalization:** The inclusion holds for the internal image. -/
theorem ordinalRationalReals_subset : (ordinalRationalReals : V) ⊆ˢ realOrdinalSet := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
  exact rationalOrdinalReal_mem hq

/-- **Source:** Jech, Chapter 10, rational differences in Exercise 10.1, p. 137.
**Statement:** The ordinal rational reals are at most countable.
**Proof:** The ordinal rationals form a subset of the countable integer and natural product.
**Formalization:** Countability passes to the internal image of that subset. -/
theorem ordinalRationalReals_countable : AtMostCountable (ordinalRationalReals : V) :=
  atMostCountable_image
    (atMostCountable_subset (atMostCountable_prod (Or.inr integer_countable) (Or.inr omega_countable))
      (fun _ h => (mem_sep.mp h).1)) rationalOrdinalReal

/-- **Source:** Jech, Chapter 10, rational differences in Exercise 10.1, p. 137.
**Statement:** The zero cut is an ordinal rational real.
**Proof:** Use the fraction zero over one.
**Formalization:** The fraction and its image are actual internal sets. -/
theorem ordinalRationalReals_zero : (realOrdinalZero : V) ∈ˢ ordinalRationalReals :=
  mem_image.mpr ⟨rationalOrdinalZero, rationalOrdinalZero_mem, rfl⟩

/-- **Source:** Jech, Chapter 10, rational differences in Exercise 10.1, p. 137.
**Statement:** The ordinal rational reals are closed under negation.
**Proof:** Negating a principal cut gives the principal cut of the negated fraction.
**Formalization:** The witness is a normalized ordinal rational. -/
theorem ordinalRationalReals_neg {x : V} (hx : x ∈ˢ ordinalRationalReals) :
    realOrdinalNeg x ∈ˢ ordinalRationalReals := by
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨rationalOrdinalNeg q, rationalOrdinalNeg_mem hq, (rationalOrdinalReal_neg hq).symm⟩

/-- **Source:** Jech, Chapter 10, rational differences in Exercise 10.1, p. 137.
**Statement:** The ordinal rational reals are closed under addition.
**Proof:** A sum of principal cuts is the principal cut of the sum of their fractions.
**Formalization:** The sum is the normalized ordinal rational sum. -/
theorem ordinalRationalReals_add {x y : V} (hx : x ∈ˢ ordinalRationalReals) (hy : y ∈ˢ ordinalRationalReals) :
    realOrdinalAdd x y ∈ˢ ordinalRationalReals := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨rationalOrdinalAdd p q, rationalOrdinalAdd_mem hp hq, (rationalOrdinalReal_add hp hq).symm⟩

/-- **Source:** Jech, Chapter 10, rational differences in Exercise 10.1, p. 137.
**Statement:** The difference of two ordinal rational reals is another ordinal rational real.
**Proof:** Use negation followed by addition.
**Formalization:** Subtraction is a difference of ordinal rational cuts. -/
theorem ordinalRationalReals_sub {x y : V} (hx : x ∈ˢ ordinalRationalReals) (hy : y ∈ˢ ordinalRationalReals) :
    realOrdinalSub x y ∈ˢ ordinalRationalReals :=
  ordinalRationalReals_add hx (ordinalRationalReals_neg hy)

/-- **Source:** Jech, Chapter 10, rational differences in Exercise 10.1, p. 137.
**Statement:** If the difference of two real cuts is rational, so is the reverse difference.
**Proof:** Negation reverses the difference and preserves the ordinal rational image.
**Formalization:** Both points are members of the actual real cut carrier. -/
theorem ordinalRationalDifference_symm {x y : V} (hx : x ∈ˢ realOrdinalSet) (hy : y ∈ˢ realOrdinalSet)
    (h : realOrdinalSub x y ∈ˢ ordinalRationalReals) :
    realOrdinalSub y x ∈ˢ ordinalRationalReals := by
  have hn := ordinalRationalReals_neg h
  rwa [realOrdinalNeg_sub hx hy] at hn

/-- **Source:** Jech, Chapter 10, rational differences in Exercise 10.1, p. 137.
**Definition:** Two ordinal real cuts are related exactly when their difference is an ordinal rational real.
**Rationale:** The classes give the representative problem in the Vitali construction.
**Formalization:** Separation forms the bounded relation on the carrier square. -/
noncomputable def ordinalRationalDifference : V :=
  relationGraph (fun x y => realOrdinalSub x y ∈ˢ ordinalRationalReals) realOrdinalSet

/-- **Source:** Jech, Chapter 10, rational differences in Exercise 10.1, p. 137.
**Statement:** The ordinal rational-difference graph is an equivalence on the real carrier.
**Proof:** A self-difference is zero, reversed differences negate, and successive differences add.
**Formalization:** The three equivalence laws hold for membership in the relation graph. -/
theorem ordinalRationalDifference_equivalence :
    IsEquivalenceOn (ordinalRationalDifference : V) realOrdinalSet := by
  have h {x y : V} : kpair x y ∈ˢ ordinalRationalDifference ↔
      x ∈ˢ realOrdinalSet ∧ y ∈ˢ realOrdinalSet ∧ realOrdinalSub x y ∈ˢ ordinalRationalReals :=
    relationHolds_graph
  refine ⟨relationGraph_isRelationOn _ _, ?_, ?_, ?_⟩
  · intro x hx
    refine h.mpr ⟨hx, hx, ?_⟩
    change realOrdinalAdd x (realOrdinalNeg x) ∈ˢ ordinalRationalReals
    rw [realOrdinalAdd_neg_cancel hx]
    exact ordinalRationalReals_zero
  · intro x y hx hy hxy
    exact h.mpr ⟨hy, hx, ordinalRationalDifference_symm hx hy (h.mp hxy).2.2⟩
  · intro x y z hx hy hz hxy hyz
    refine h.mpr ⟨hx, hz, ?_⟩
    rw [← realOrdinalSub_chain x hy hz]
    exact ordinalRationalReals_add (h.mp hxy).2.2 (h.mp hyz).2.2

/-- **Source:** Jech, Chapter 10, the unit interval in Exercise 10.1, p. 137.
**Definition:** The ordinal unit interval consists of the real cuts between zero and one, inclusive.
**Rationale:** Restricts the representatives to the prescribed bounded region.
**Formalization:** Its inequalities are inclusions of cuts. -/
noncomputable def ordinalUnitInterval : V :=
  sep realOrdinalSet (fun x => realOrdinalZero ⊆ˢ x ∧ x ⊆ˢ realOrdinalOne)

/-- **Source:** Jech, Chapter 10, the unit interval in Exercise 10.1, p. 137.
**Statement:** Ordinal unit-interval membership requires membership in the real carrier and both endpoint bounds.
**Proof:** Expand the membership condition for Separation.
**Formalization:** The endpoint bounds are inclusions of cuts. -/
theorem mem_ordinalUnitInterval {x : V} :
    x ∈ˢ ordinalUnitInterval ↔ x ∈ˢ realOrdinalSet ∧ realOrdinalZero ⊆ˢ x ∧ x ⊆ˢ realOrdinalOne :=
  mem_sep

/-- **Source:** Jech, Chapter 10, the unit interval in Exercise 10.1, p. 137.
**Statement:** Each member of the ordinal unit interval is an ordinal real cut.
**Proof:** The interval is a Separation subset of the cut carrier.
**Formalization:** This is an inclusion of internal sets. -/
theorem ordinalUnitInterval_subset : (ordinalUnitInterval : V) ⊆ˢ realOrdinalSet := sep_subset

/-- **Source:** Jech, Chapter 10, the unit interval in Exercise 10.1, p. 137.
**Statement:** Zero belongs to the ordinal unit interval.
**Proof:** Zero is a real cut strictly below one.
**Formalization:** Both interval endpoints are retained. -/
theorem ordinalUnitInterval_zero : (realOrdinalZero : V) ∈ˢ ordinalUnitInterval :=
  mem_sep.mpr ⟨realOrdinalZero_mem, Subset.refl _, realOrdinalZero_lt_one.1⟩

/-- **Source:** Jech, Chapter 10, separation property in Exercise 10.1, p.137.
**Definition:** A rationally separated set identifies any two of its points whose difference is rational.
**Rationale:** This is equivalent to requiring irrational difference for every distinct pair.
**Formalization:** A property of the actual ordinal rational real cuts. -/
def IsOrdinalRationallySeparated (M : V) : Prop :=
  ∀ x, x ∈ˢ M → ∀ y, y ∈ˢ M → realOrdinalSub x y ∈ˢ ordinalRationalReals → x = y

/-- **Source:** Jech, Chapter 10, the maximal set in Exercise 10.1, p.137.
**Definition:** A Vitali representative set is a maximal rationally separated subset of the unit interval.
**Rationale:** Maximality, rather than an enumeration or a prescribed cardinal size, supplies rational coverage.
**Formalization:** Quantifies over actual interval subsets and exact internal inclusion. -/
def IsOrdinalVitaliRepresentative (M : V) : Prop :=
  M ⊆ˢ ordinalUnitInterval ∧ IsOrdinalRationallySeparated M ∧
    ∀ N, N ⊆ˢ ordinalUnitInterval → IsOrdinalRationallySeparated N → M ⊆ˢ N → N = M

/-- **Source:** Jech, Chapter 10, existence of the maximal set used in Exercise 10.1, p.137.
**Statement:** Under AC an actual Vitali representative subset of the unit interval exists.
**Proof:** Apply the proved Zorn theorem to the bounded family of separated subsets; unions of chains preserve separation.
**Formalization:** Supplies the internal representative-set witness and checks the full chain upper-bound condition.
**Axiom note:** The explicit AC hypothesis is consumed by Zorn's lemma. -/
theorem exists_ordinalVitaliRepresentative (hAC : AxiomOfChoice V) :
    ∃ M : V, IsOrdinalVitaliRepresentative M := by
  classical
  let P := sep (power (ordinalUnitInterval : V)) IsOrdinalRationallySeparated
  let r := fun A B : V => A ⊆ˢ B ∧ A ≠ B
  have hr : IsStrictOrderOn r P := by
    refine ⟨fun _ h => h.2 rfl, ?_⟩
    intro A B C _ _ _ hAB hBC
    refine ⟨Subset.trans hAB.1 hBC.1, ?_⟩
    intro he
    exact hAB.2 (Subset.antisymm hAB.1 (he.symm ▸ hBC.1))
  have hne : ∃ A, A ∈ˢ P := by
    refine ⟨empty, mem_sep.mpr ⟨mem_power.mpr (empty_subset _), ?_⟩⟩
    intro x hx
    exact (not_mem_empty x hx).elim
  have hchains : HasChainUpperBounds r P := by
    intro C hC
    have hU : sUnion C ⊆ˢ ordinalUnitInterval := by
      intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
      exact mem_power.mp (mem_sep.mp (hC.1 A hA)).1 x hxA
    have hsep : IsOrdinalRationallySeparated (sUnion C) := by
      intro x hx y hy hxy
      obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
      obtain ⟨B, hB, hyB⟩ := mem_sUnion.mp hy
      rcases hC.2.2.trichotomy hA hB with hAB | hAB | hBA
      · exact (mem_sep.mp (hC.1 B hB)).2 x (hAB.1 x hxA) y hyB hxy
      · exact (mem_sep.mp (hC.1 B hB)).2 x (hAB ▸ hxA) y hyB hxy
      · exact (mem_sep.mp (hC.1 A hA)).2 x hxA y (hBA.1 y hyB) hxy
    refine ⟨sUnion C, mem_sep.mpr ⟨mem_power.mpr hU, hsep⟩, ?_⟩
    intro A hA
    by_cases he : A = sUnion C
    · exact Or.inl he
    · exact Or.inr ⟨subset_union_of_mem hA, he⟩
  obtain ⟨M, hMP, hmax⟩ := zorn hAC hr hne hchains
  refine ⟨M, mem_power.mp (mem_sep.mp hMP).1, (mem_sep.mp hMP).2, ?_⟩
  intro N hN hs hMN
  apply Classical.byContradiction
  intro hne
  exact hmax N (mem_sep.mpr ⟨mem_power.mpr hN, hs⟩) ⟨hMN, fun he => hne he.symm⟩

/-- **Source:** Jech, Chapter 10, rational coverage in the hint to Exercise 10.1, p.137.
**Statement:** Every unit-interval point has rational difference from a member of any Vitali representative set.
**Proof:** Otherwise adjoining that point preserves separation, giving a forbidden proper extension.
**Formalization:** Proves coverage from maximality instead of assuming a selector for each class.
**Axiom note:** No additional Choice is used once the maximal set is supplied. -/
theorem IsOrdinalVitaliRepresentative.rational_cover {M : V} (hM : IsOrdinalVitaliRepresentative M)
    {x : V} (hx : x ∈ˢ ordinalUnitInterval) :
    ∃ y, y ∈ˢ M ∧ realOrdinalSub x y ∈ˢ ordinalRationalReals := by
  classical
  apply Classical.byContradiction
  intro hn
  have hxR := ordinalUnitInterval_subset x hx
  have hnotx : ¬ x ∈ˢ M := by
    intro hxM
    apply hn
    refine ⟨x, hxM, ?_⟩
    change realOrdinalAdd x (realOrdinalNeg x) ∈ˢ ordinalRationalReals
    rw [realOrdinalAdd_neg_cancel hxR]
    exact ordinalRationalReals_zero
  let N := binUnion M (sing x)
  have hN : N ⊆ˢ ordinalUnitInterval := by
    intro y hy
    rcases mem_binUnion.mp hy with hy | hy
    · exact hM.1 y hy
    · exact (mem_sing.mp hy).symm ▸ hx
  have hs : IsOrdinalRationallySeparated N := by
    intro a ha b hb hab
    rcases mem_binUnion.mp ha with ha | ha
    · rcases mem_binUnion.mp hb with hb | hb
      · exact hM.2.1 a ha b hb hab
      · have he := mem_sing.mp hb
        subst b
        exact (hn ⟨a, ha, ordinalRationalDifference_symm (ordinalUnitInterval_subset a (hM.1 a ha)) hxR hab⟩).elim
    · have he := mem_sing.mp ha
      subst a
      rcases mem_binUnion.mp hb with hb | hb
      · exact (hn ⟨b, hb, hab⟩).elim
      · exact (mem_sing.mp hb).symm
  have he := hM.2.2 N hN hs (fun a ha => mem_binUnion.mpr (Or.inl ha))
  exact hnotx (he ▸ mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)))

end Jech.Chapter10
