import Jech.Chapter10.OrdinalVitaliRepresentatives
import Jech.Chapter10.RealTranslations
import Jech.Chapter04.UnitInterval
import Jech.Chapter05.Zorn

/-!
# Choosing one point from each rational-difference class

## The set in Exercise 10.1

Two real numbers are related when their difference is rational.
Within the unit interval, a set of representatives contains at
most one point from each such class. Equivalently, the difference
of any two distinct points of the set is irrational.

The Vitali exercise begins with a subset $M$ of $[0,1]$ that
is maximal with this property. Maximality means that no further
unit-interval point can be adjoined while preserving separation;
it does not mean that $M$ has greatest cardinality among the
separated sets. Under AC such a maximal set exists by Zorn's
lemma, applied to the actual family of separated subsets of
$[0,1]$.

Maximality supplies the complementary coverage property:

$$\forall x\in[0,1]\ \exists y\in M\quad x-y\in\mathbb Q.$$

Thus every unit-interval point is a rational translate of a point
of $M$. Separation will make the distinct rational translates
disjoint. These two facts are the geometric input to the measure
contradiction; the next steps will also bound the translation
parameters and the whole translated union.

The construction and the later measure argument use Choice in
different places. Selecting a maximal representative set uses
the explicit AC hypothesis through Zorn's lemma. Once such an
$M$ is supplied, its coverage property follows directly from
maximality, with no additional Choice. The exercise's conditional
claim therefore applies to every set with the stated maximality
property, independently of how that set was obtained.

<details class="proof" markdown="1">
<summary>Proof of existence and rational coverage</summary>

Order the separated unit-interval subsets by proper inclusion.
The empty set is a member. The union of a chain is again inside
the interval. If two points of that union have rational difference,
each lies in some chain member; comparability puts both in one
member, where separation identifies them. The union is therefore
an upper bound. Zorn's lemma gives a maximal member.

Now suppose a unit-interval point $x$ has rational difference
from no member of $M$. It cannot already belong to $M$, since
$x-x=0$ is rational. Adjoining $x$ preserves separation: pairs
from the old set are handled by its separation, and a pair using
the new point would contradict the supposed absence of a rational
difference. Reversing a difference negates it, and the rationals
are closed under negation. This gives a proper extension of $M$,
contrary to maximality. Hence the required related representative
exists for every $x$.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, rational differences in Exercise 10.1, p. 137.
**Statement:** The ordinal rational real image equals the existing rational real image.
**Proof:** The rational carriers agree, and each ordinal principal cut equals the corresponding existing principal cut.
**Formalization:** This identifies the actual internal images. -/
theorem ordinalRationalReals_eq : (ordinalRationalReals : V) = rationalRealImage := by
  have hQ := rationalOrdinalSet_eq_rationalSet (V := V)
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
    have hq' : q ∈ˢ rationalSet := hQ ▸ hq
    exact mem_image.mpr ⟨q, hq', rationalOrdinalReal_eq_rationalReal hq'⟩
  · intro hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨q, hQ.symm ▸ hq, (rationalOrdinalReal_eq_rationalReal hq).symm⟩

/-- **Source:** Jech, Chapter 10, the unit interval in Exercise 10.1, p. 137.
**Statement:** The ordinal unit interval is the existing real unit interval.
**Proof:** The real carrier and its endpoints agree exactly.
**Formalization:** Both intervals are Separation sets with the same inclusions. -/
theorem ordinalUnitInterval_eq : (ordinalUnitInterval : V) = unitInterval := by
  simp only [ordinalUnitInterval, unitInterval, realOrdinalSet_eq_realSet,
    realOrdinalZero_eq, realOrdinalOne_eq]

/-- **Source:** Jech, Chapter 10, rational differences in Exercise 10.1, p.137.
**Statement:** Negating an embedded rational real gives another embedded rational real.
**Proof:** Decode its rational code and use preservation of rational negation.
**Formalization:** Closure concerns the existing internal rational-real image. -/
theorem rationalRealImage_neg {x : V} (hx : x ∈ˢ (rationalRealImage : V)) :
    realNeg x ∈ˢ rationalRealImage := by
  have hx' : x ∈ˢ ordinalRationalReals := (ordinalRationalReals_eq (V := V)).symm ▸ hx
  simpa only [realOrdinalNeg_eq, ordinalRationalReals_eq] using ordinalRationalReals_neg hx'

/-- **Source:** Jech, Chapter 10, rational-difference relation in Exercise 10.1, p.137.
**Statement:** Rationality of a difference is symmetric in its two real inputs.
**Proof:** The reversed difference is the negative of the original and the rational image is closed under negation.
**Formalization:** Uses the actual cut subtraction and rational image, not an assumed equivalence relation. -/
theorem rational_difference_symm {x y : V} (hx : x ∈ˢ (realSet : V))
    (hy : y ∈ˢ realSet) (h : realSub x y ∈ˢ rationalRealImage) :
    realSub y x ∈ˢ rationalRealImage := by
  have hx' : x ∈ˢ realOrdinalSet := (realOrdinalSet_eq_realSet (V := V)).symm ▸ hx
  have hy' : y ∈ˢ realOrdinalSet := (realOrdinalSet_eq_realSet (V := V)).symm ▸ hy
  have h' : realOrdinalSub x y ∈ˢ ordinalRationalReals := by
    simpa only [realOrdinalSub_eq, ordinalRationalReals_eq] using h
  simpa only [realOrdinalSub_eq, ordinalRationalReals_eq] using ordinalRationalDifference_symm hx' hy' h'

/-- **Source:** Jech, Chapter 10, separation property in Exercise 10.1, p.137.
**Definition:** A rationally separated set identifies any two of its points whose difference is rational.
**Rationale:** This is equivalent to requiring irrational difference for every distinct pair.
**Formalization:** A property of the actual internal point set. -/
def IsRationallySeparated (M : V) : Prop :=
  ∀ x, x ∈ˢ M → ∀ y, y ∈ˢ M → realSub x y ∈ˢ rationalRealImage → x = y

/-- **Source:** Jech, Chapter 10, the maximal set in Exercise 10.1, p.137.
**Definition:** A Vitali representative set is a maximal rationally separated subset of the unit interval.
**Rationale:** Maximality, rather than an enumeration or a prescribed cardinal size, supplies rational coverage.
**Formalization:** Quantifies over actual interval subsets and exact internal inclusion. -/
def IsVitaliRepresentative (M : V) : Prop :=
  M ⊆ˢ unitInterval ∧ IsRationallySeparated M ∧
    ∀ N, N ⊆ˢ unitInterval → IsRationallySeparated N → M ⊆ˢ N → N = M

/-- **Source:** Jech, Chapter 10, rational separation in Exercise 10.1, p. 137.
**Statement:** Ordinal rational separation agrees with the existing separation predicate.
**Proof:** The differences and rational real carriers agree exactly.
**Formalization:** Each predicate tests the same pairs of the given internal set. -/
theorem isOrdinalRationallySeparated_iff {M : V} :
    IsOrdinalRationallySeparated M ↔ IsRationallySeparated M := by
  simp only [IsOrdinalRationallySeparated, IsRationallySeparated, realOrdinalSub_eq,
    ordinalRationalReals_eq]

/-- **Source:** Jech, Chapter 10, representative sets in Exercise 10.1, p. 137.
**Statement:** The ordinal and existing Vitali representative predicates agree.
**Proof:** Their unit intervals and separation predicates agree, including on every candidate extension.
**Formalization:** The equivalence leaves the representative set itself unchanged. -/
theorem isOrdinalVitaliRepresentative_iff {M : V} :
    IsOrdinalVitaliRepresentative M ↔ IsVitaliRepresentative M := by
  simp only [IsOrdinalVitaliRepresentative, IsVitaliRepresentative, ordinalUnitInterval_eq,
    isOrdinalRationallySeparated_iff]

/-- **Source:** Jech, Chapter 10, existence of the maximal set used in Exercise 10.1, p.137.
**Statement:** Under AC an actual Vitali representative subset of the unit interval exists.
**Proof:** Apply the proved Zorn theorem to the bounded family of separated subsets; unions of chains preserve separation.
**Formalization:** Supplies the internal representative-set witness and checks the full chain upper-bound condition.
**Axiom note:** The explicit AC hypothesis is consumed by Zorn's lemma. -/
theorem exists_vitaliRepresentative (hAC : AxiomOfChoice V) :
    ∃ M : V, IsVitaliRepresentative M := by
  obtain ⟨M, hM⟩ := exists_ordinalVitaliRepresentative hAC
  exact ⟨M, isOrdinalVitaliRepresentative_iff.mp hM⟩

/-- **Source:** Jech, Chapter 10, rational coverage in the hint to Exercise 10.1, p.137.
**Statement:** Every unit-interval point has rational difference from a member of any Vitali representative set.
**Proof:** Otherwise adjoining that point preserves separation, giving a forbidden proper extension.
**Formalization:** Proves coverage from maximality instead of assuming a selector for each class.
**Axiom note:** No additional Choice is used once the maximal set is supplied. -/
theorem IsVitaliRepresentative.rational_cover {M : V} (hM : IsVitaliRepresentative M)
    {x : V} (hx : x ∈ˢ unitInterval) :
    ∃ y, y ∈ˢ M ∧ realSub x y ∈ˢ rationalRealImage := by
  have hx' : x ∈ˢ ordinalUnitInterval := (ordinalUnitInterval_eq (V := V)).symm ▸ hx
  simpa only [realOrdinalSub_eq, ordinalRationalReals_eq] using
    (isOrdinalVitaliRepresentative_iff.mpr hM).rational_cover hx'

end Jech.Chapter10
