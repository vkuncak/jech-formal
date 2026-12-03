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
  closedOrderInterval RealLT realSet (realNeg realOne) (realOfRat 2)

/-- **Source:** Jech, Chapter 10, countable family of rational translates in Exercise 10.1, p.137.
**Statement:** The translate family is at most countable for every M.
**Proof:** Images preserve at most countability, and the allowed shift set is at most countable.
**Formalization:** Does not assume that the parameter map is injective. -/
theorem vitaliTranslateFamily_countable (M : V) : AtMostCountable (vitaliTranslateFamily M) :=
  atMostCountable_image rationalShiftParameters_countable (fun q => realTranslate q M)

/-- **Source:** Jech, Chapter 10, disjointness of the family in Exercise 10.1, p.137.
**Statement:** The translate family of a Vitali representative set is pairwise disjoint.
**Proof:** Distinct family values have distinct parameters; apply the proved rational-translate separation theorem.
**Formalization:** Disjointness is verified for the actual set family, not just for a formal list of shifts. -/
theorem vitaliTranslateFamily_disjoint {M : V} (hM : IsVitaliRepresentative M) :
    PairwiseDisjoint (vitaliTranslateFamily M) := by
  intro A B hA hB hne
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hA
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hB
  exact rational_translates_disjoint hM.2.1 (Subset.trans hM.1 unitInterval_subset)
    (mem_rationalShiftParameters.mp hr).1 (mem_rationalShiftParameters.mp hs).1
    (fun he => hne (congrArg (fun t => realTranslate t M) he))

/-- **Source:** Jech, Chapter 10, the first inclusion in the hint to Exercise 10.1, p.137.
**Statement:** The union of the bounded rational translates covers the whole unit interval.
**Proof:** Maximality supplies a rational difference from a representative; its unit-difference bounds put the shift in the allowed parameter carrier.
**Formalization:** Constructs the actual translate witnessing each point's membership. -/
theorem vitaliTranslateFamily_covers {M : V} (hM : IsVitaliRepresentative M) :
    (unitInterval : V) ⊆ˢ sUnion (vitaliTranslateFamily M) := by
  intro x hx
  obtain ⟨y, hy, hq⟩ := IsVitaliRepresentative.rational_cover hM hx
  have hbounds := unit_difference_bounds hx (hM.1 y hy)
  have hpar : realSub x y ∈ˢ (rationalShiftParameters : V) :=
    mem_rationalShiftParameters.mpr ⟨hq, hbounds⟩
  refine mem_sUnion.mpr ⟨realTranslate (realSub x y) M, mem_image.mpr ⟨_, hpar, rfl⟩, ?_⟩
  apply mem_image.mpr
  refine ⟨y, hy, ?_⟩
  rw [realAdd_comm y (realSub x y)]
  exact (realSub_add_cancel (unitInterval_subset x hx) (unitInterval_subset y (hM.1 y hy))).symm

private theorem add_mono_left {a b c : V} (hab : a ⊆ˢ b) : realAdd c a ⊆ˢ realAdd c b := by
  rw [realAdd_comm c a, realAdd_comm c b]
  exact realAdd_mono_right hab

/-- **Source:** Jech, Chapter 10, the second inclusion in the hint to Exercise 10.1, p.137.
**Statement:** Every bounded rational translate of a unit-interval subset lies in the closed interval from minus one to two.
**Proof:** Add the lower and upper endpoint inequalities for the point and its shift.
**Formalization:** Establishes the containing-set hypothesis for the finite-mass contradiction. -/
theorem vitaliTranslateFamily_bounded {M : V} (hM : M ⊆ˢ unitInterval) :
    sUnion (vitaliTranslateFamily M) ⊆ˢ (vitaliBoundingInterval : V) := by
  intro x hx
  obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hA
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hxA
  have h := mem_unitInterval.mp (hM y hy)
  have h' := mem_rationalShiftParameters.mp hq
  have hqR := rationalRealImage_dense.1 q h'.1
  have hlo : realNeg realOne ⊆ˢ realAdd y q := by
    have hle : realAdd realZero (realNeg realOne) ⊆ˢ realAdd y (realNeg realOne) :=
      realAdd_mono_right h.2.1
    rw [realZero_add (realNeg_mem_realSet real_zero_one_mem.2)] at hle
    exact Subset.trans hle (add_mono_left h'.2.1)
  have hhi : realAdd y q ⊆ˢ realOfRat 2 := by
    have he : realAdd (realOne : V) realOne = realOfRat 2 := by
      have hr : (1 : Rat) + 1 = 2 := (Rat.natCast_add 1 1).symm
      change realAdd (realOfRat 1 : V) (realOfRat 1) = realOfRat 2
      rw [realAdd_realOfRat, hr]
    rw [← he]
    exact Subset.trans (realAdd_mono_right h.2.2) (add_mono_left h'.2.2)
  exact mem_closedOrderInterval.mpr ⟨realAdd_mem_realSet h.1 hqR,
    (cut_le_iff.mpr hlo).elim Or.inr Or.inl, (cut_le_iff.mpr hhi).elim Or.inr Or.inl⟩

/-- **Source:** Jech, Chapter 10, distinctness of the nonempty translates in Exercise 10.1, p.137.
**Statement:** For a Vitali representative set the shift-to-translate graph is injective on the allowed parameters.
**Proof:** A representative related to zero witnesses nonemptiness; equal translates at distinct shifts would contain one common translated point, contradicting disjointness.
**Formalization:** The injection has the actual translated family as codomain. -/
theorem vitaliShift_injection {M : V} (hM : IsVitaliRepresentative M) :
    IsInjectionFrom (graph rationalShiftParameters (fun q => realTranslate q M))
      rationalShiftParameters (vitaliTranslateFamily M) := by
  obtain ⟨x, hx, _⟩ := IsVitaliRepresentative.rational_cover hM unitInterval_zero_one.1
  apply graph_isInjectionFrom
  · intro q hq
    exact mem_image.mpr ⟨q, hq, rfl⟩
  · intro r s hr hs he
    apply Classical.byContradiction
    intro hne
    have hd := rational_translates_disjoint hM.2.1 (Subset.trans hM.1 unitInterval_subset)
      (mem_rationalShiftParameters.mp hr).1 (mem_rationalShiftParameters.mp hs).1 hne
    have hp : realAdd x r ∈ˢ realTranslate r M := mem_image.mpr ⟨x, hx, rfl⟩
    exact hd _ hp (he ▸ hp)

/-- **Source:** Jech, Chapter 10, infinitely many disjoint translates in Exercise 10.1, p.137.
**Statement:** The bounded translate family of a Vitali representative set is infinite.
**Proof:** Compose the dyadic injection into the shifts with the shift-to-translate injection; an omega injection precludes finiteness.
**Formalization:** Proves the cardinal witness rather than inferring infinitude merely from an infinite parameter set. -/
theorem vitaliTranslateFamily_infinite {M : V} (hM : IsVitaliRepresentative M) :
    InfiniteSet (vitaliTranslateFamily M) := by
  have hle : CardinalLE (omega : V) (vitaliTranslateFamily M) :=
    (show CardinalLE (omega : V) rationalShiftParameters from ⟨_, dyadicShift_injection⟩).trans
      ⟨_, vitaliShift_injection hM⟩
  exact (dedekindInfinite_of_omega_cardinalLE hle).infinite

end Jech.Chapter10
