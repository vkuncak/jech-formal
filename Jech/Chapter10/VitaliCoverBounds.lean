import Jech.Chapter10.OrdinalVitaliFamilies
import Jech.Chapter10.VitaliTranslations

/-!
# A bounded cover by disjoint translates

## Assembling the family used in Exercise 10.1

We now collect the bounded rational translates into one actual
family of sets. Its union covers the unit interval, while every
member stays in the interval from minus one to two. Both inclusions
are needed. The first will rule out measure zero for a measurable
representative set; the second will rule out positive measure.

The translated family is at most countable because its parameter
set is at most countable. It is also infinite. Maximality gives
a representative related to zero, so the original set is nonempty.
A nonempty translate contains a translated representative point.
If two such translates were equal, that point would be in their
intersection, and the proved disjointness for distinct shifts would
force equal parameters. The map from shifts to translated sets is
therefore an actual injection.

Combining this injection with the explicit dyadic injection yields
an injection of $\omega$ into the translated family. This checks
infinitude with a concrete witness, including the possible issue
that an image of an infinite parameter set could otherwise have
only finitely many distinct values.

<details class="proof" markdown="1">
<summary>Proof of the two inclusions and exact family properties</summary>

For $x\in[0,1]$, maximality gives $y\in M$ with rational
$q=x-y$. The preceding difference bounds show $q\in[-1,1]$,
and the arithmetic identity $y+(x-y)=x$ puts $x$ in $M+q$.
Conversely, $0\le y\le1$ and $-1\le q\le1$ imply
$-1\le y+q\le2$. Thus every point of the union lies in the
larger closed interval.

To compare two distinct family members, decode their shift
parameters. Equal parameters would give equal sets, so the
parameters are distinct; the translate-disjointness theorem then
applies. For the injection from parameters, use any fixed member
of the nonempty representative set to contradict disjointness
if two distinct parameters were to give the same translate.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, the family in the hint to Exercise 10.1, p.137.
**Definition:** The Vitali translate family is the actual image of the allowed rational shifts under translation of M.
**Rationale:** Supplies one internal family for the countability, disjointness, union and sum arguments.
**Formalization:** A Replacement image of the bounded shift carrier. -/
noncomputable def vitaliTranslateFamily (M : V) : V :=
  image (fun q => realTranslate q M) rationalShiftParameters

/-- **Source:** Jech, Chapter 10, bounded containing interval in Exercise 10.1, p.137.
**Definition:** The bounding interval is the closed real interval from minus one to two.
**Rationale:** Its finite length will bound the total measure of all translates.
**Formalization:** Uses the earlier exact closed-interval construction. -/
noncomputable def vitaliBoundingInterval : V :=
  closedOrderInterval RealLT realSet (realNeg realOne) (realOrdinalNat (vsucc (vsucc empty)))

/-- **Source:** Jech, Chapter 10, bounded translates in Exercise 10.1, p. 137.
**Statement:** The ordinal and existing Vitali translate families agree exactly.
**Proof:** Their shift carriers and individual translates agree.
**Formalization:** The equality compares the internal families of translated sets. -/
theorem ordinalVitaliTranslateFamily_eq (M : V) :
    ordinalVitaliTranslateFamily M = vitaliTranslateFamily M := by
  simp only [ordinalVitaliTranslateFamily, vitaliTranslateFamily, ordinalRationalShiftParameters_eq,
    ordinalRealTranslate_eq_realTranslate]

/-- **Source:** Jech, Chapter 10, bounded translates in Exercise 10.1, p. 137.
**Statement:** The ordinal bounding interval equals the existing interval from minus one to two.
**Proof:** The two expressions for each endpoint agree in the same cut order.
**Formalization:** This identifies their actual interval sets. -/
theorem ordinalVitaliBoundingInterval_eq : (ordinalVitaliBoundingInterval : V) = vitaliBoundingInterval := by
  unfold ordinalVitaliBoundingInterval vitaliBoundingInterval
  rw [realOrdinalNeg_eq, realOrdinalOne_eq, realOrdinalSet_eq_realSet,
    realOrdinalAdd_eq,
    realOrdinalNat_succ (vsucc_mem_omega empty_mem_omega), realOrdinalNat_one]
  rfl

/-- **Source:** Jech, Chapter 10, distinct translates in Exercise 10.1, p. 137.
**Statement:** The ordinal rational translate graph is exactly the graph of the existing shift map.
**Proof:** Each shift belongs to the same domain and produces the same translated set.
**Formalization:** Equality concerns the actual graph of the shift-to-translate map. -/
theorem ordinalVitaliTranslateGraph_eq (M : V) :
    ordinalVitaliTranslateGraph M = graph rationalShiftParameters (fun q => realTranslate q M) := by
  unfold ordinalVitaliTranslateGraph ordinalVitaliTranslateFamily
  rw [boundedGraph_eq_graph (fun q hq => mem_image.mpr ⟨q, hq, rfl⟩)]
  simp only [ordinalRationalShiftParameters_eq, ordinalRealTranslate_eq_realTranslate]

/-- **Source:** Jech, Chapter 10, countable family of rational translates in Exercise 10.1, p.137.
**Statement:** The translate family is at most countable for every M.
**Proof:** Images preserve at most countability, and the allowed shift set is at most countable.
**Formalization:** Does not assume that the parameter map is injective. -/
theorem vitaliTranslateFamily_countable (M : V) : AtMostCountable (vitaliTranslateFamily M) :=
  ordinalVitaliTranslateFamily_eq M ▸ ordinalVitaliTranslateFamily_countable M

/-- **Source:** Jech, Chapter 10, disjointness of the family in Exercise 10.1, p.137.
**Statement:** The translate family of a Vitali representative set is pairwise disjoint.
**Proof:** Distinct family values have distinct parameters; apply the proved rational-translate separation theorem.
**Formalization:** Disjointness is verified for the actual set family, not just for a formal list of shifts. -/
theorem vitaliTranslateFamily_disjoint {M : V} (hM : IsVitaliRepresentative M) :
    PairwiseDisjoint (vitaliTranslateFamily M) := by
  simpa only [ordinalVitaliTranslateFamily_eq] using
    ordinalVitaliTranslateFamily_disjoint (isOrdinalVitaliRepresentative_iff.mpr hM)

/-- **Source:** Jech, Chapter 10, the first inclusion in the hint to Exercise 10.1, p.137.
**Statement:** The union of the bounded rational translates covers the whole unit interval.
**Proof:** Maximality supplies a rational difference from a representative; its unit-difference bounds put the shift in the allowed parameter carrier.
**Formalization:** Constructs the actual translate witnessing each point's membership. -/
theorem vitaliTranslateFamily_covers {M : V} (hM : IsVitaliRepresentative M) :
    (unitInterval : V) ⊆ˢ sUnion (vitaliTranslateFamily M) := by
  simpa only [ordinalUnitInterval_eq, ordinalVitaliTranslateFamily_eq] using
    ordinalVitaliTranslateFamily_covers (isOrdinalVitaliRepresentative_iff.mpr hM)

/-- **Source:** Jech, Chapter 10, the second inclusion in the hint to Exercise 10.1, p.137.
**Statement:** Every bounded rational translate of a unit-interval subset lies in the closed interval from minus one to two.
**Proof:** Add the lower and upper endpoint inequalities for the point and its shift.
**Formalization:** Establishes the containing-set hypothesis for the finite-mass contradiction. -/
theorem vitaliTranslateFamily_bounded {M : V} (hM : M ⊆ˢ unitInterval) :
    sUnion (vitaliTranslateFamily M) ⊆ˢ (vitaliBoundingInterval : V) := by
  have hI := ordinalUnitInterval_eq (V := V)
  simpa only [ordinalVitaliBoundingInterval_eq, ordinalVitaliTranslateFamily_eq] using
    ordinalVitaliTranslateFamily_bounded (hI.symm ▸ hM)

/-- **Source:** Jech, Chapter 10, distinctness of the nonempty translates in Exercise 10.1, p.137.
**Statement:** For a Vitali representative set the shift-to-translate graph is injective on the allowed parameters.
**Proof:** A representative related to zero witnesses nonemptiness; equal translates at distinct shifts would contain one common translated point, contradicting disjointness.
**Formalization:** The injection has the actual translated family as codomain. -/
theorem vitaliShift_injection {M : V} (hM : IsVitaliRepresentative M) :
    IsInjectionFrom (graph rationalShiftParameters (fun q => realTranslate q M))
      rationalShiftParameters (vitaliTranslateFamily M) := by
  simpa only [ordinalVitaliTranslateGraph_eq, ordinalRationalShiftParameters_eq, ordinalVitaliTranslateFamily_eq] using
    ordinalVitaliTranslateGraph_injection (isOrdinalVitaliRepresentative_iff.mpr hM)

/-- **Source:** Jech, Chapter 10, infinitely many disjoint translates in Exercise 10.1, p.137.
**Statement:** The bounded translate family of a Vitali representative set is infinite.
**Proof:** Compose the dyadic injection into the shifts with the shift-to-translate injection; an omega injection precludes finiteness.
**Formalization:** Proves the cardinal witness rather than inferring infinitude merely from an infinite parameter set. -/
theorem vitaliTranslateFamily_infinite {M : V} (hM : IsVitaliRepresentative M) :
    InfiniteSet (vitaliTranslateFamily M) := by
  simpa only [ordinalVitaliTranslateFamily_eq] using
    ordinalVitaliTranslateFamily_infinite (isOrdinalVitaliRepresentative_iff.mpr hM)

end Jech.Chapter10
