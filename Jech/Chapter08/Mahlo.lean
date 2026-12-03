import Jech.Chapter08.CardinalClubs
import Jech.Chapter08.Stationary

/-!
# Mahlo cardinals

## Stationarily many regular stages

An inaccessible cardinal $\kappa$ is **Mahlo** when the regular
cardinals below it form a stationary set. A **weakly Mahlo**
cardinal is weakly inaccessible and satisfies the same
stationarity requirement. These definitions assert properties of
a given cardinal; they assert no existence of such cardinals.

The club results explain why regular stages can be replaced by
inaccessible stages in these definitions. At a Mahlo cardinal,
intersect the stationary regular cardinals with the club of
strong limits and the final segment above $\omega$. Every
point of this stationary intersection is inaccessible. For a
weakly Mahlo cardinal, use the club of limit cardinals instead.
Thus there are stationarily many inaccessibles, or weakly
inaccessibles, respectively.

<details class="proof" markdown="1">
<summary>From regular points to inaccessible points</summary>

Intersecting a stationary set with a club preserves stationarity.
Apply this twice, first with the relevant cardinal club and then
with the tail above $\omega$. The three resulting properties
are exactly regularity, uncountability, and the appropriate limit
condition. The full inaccessible set contains this stationary
subset and is therefore stationary itself. Conversely every
inaccessible cardinal is regular, so stationarity of those points
implies stationarity of all regular points.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, Mahlo definition, pp.95–96.
**Definition:** The actual set of smaller infinite regular cardinals.
**Rationale:** Its stationarity is the additional Mahlo requirement.
**Formalization:** Reuses the established cofinality-based regularity predicate. -/
noncomputable def regularCardinalsBelow (k : V) : V := sep k IsRegularCardinal

/-- **Source:** Jech, Chapter 8, regular points in the Mahlo definition, pp.95–96.
**Statement:** A member is precisely a smaller regular cardinal.
**Proof:** Expand Separation.
**Formalization:** Includes omega when it lies below the bound. -/
theorem mem_regularCardinalsBelow {k a : V} :
    a ∈ˢ regularCardinalsBelow k ↔ a ∈ˢ k ∧ IsRegularCardinal a := mem_sep

/-- **Source:** Jech, Chapter 8, stationary inaccessibles, p.96.
**Definition:** The actual set of inaccessible cardinals below the bound.
**Rationale:** This is the stationary subset supplied at a Mahlo cardinal.
**Formalization:** Uses the previously verified strong-inaccessibility notion. -/
noncomputable def inaccessiblesBelow (hAC : AxiomOfChoice V) (k : V) : V :=
  sep k (IsInaccessibleCardinal hAC)

/-- **Source:** Jech, Chapter 8, smaller inaccessible membership, p.96.
**Statement:** Membership means being inaccessible and smaller than the bound.
**Proof:** Expand Separation.
**Formalization:** No existence or cardinal enumeration is built into this definition. -/
theorem mem_inaccessiblesBelow (hAC : AxiomOfChoice V) {k a : V} :
    a ∈ˢ inaccessiblesBelow hAC k ↔ a ∈ˢ k ∧ IsInaccessibleCardinal hAC a := mem_sep

/-- **Source:** Jech, Chapter 8, stationary weakly inaccessibles, p.96.
**Definition:** The actual set of weakly inaccessible cardinals below the bound.
**Rationale:** Provides the analogous carrier for weak Mahloness.
**Formalization:** Uses the Chapter 3 regular uncountable limit-cardinal definition. -/
noncomputable def weaklyInaccessiblesBelow (k : V) : V := sep k IsWeaklyInaccessible

/-- **Source:** Jech, Chapter 8, weakly inaccessible membership, p.96.
**Statement:** Membership means weak inaccessibility below the bound.
**Proof:** Expand Separation.
**Formalization:** Keeps the exact internal carrier. -/
theorem mem_weaklyInaccessiblesBelow {k a : V} :
    a ∈ˢ weaklyInaccessiblesBelow k ↔ a ∈ˢ k ∧ IsWeaklyInaccessible a := mem_sep

/-- **Source:** Jech, Chapter 8, Mahlo cardinal definition, pp.95–96.
**Definition:** A Mahlo cardinal is inaccessible and has stationarily many smaller regular cardinals.
**Rationale:** Measures a stationary supply of regular stages below the inaccessible.
**Formalization:** A conditional predicate in the same set universe, with no existence axiom. -/
def IsMahloCardinal (hAC : AxiomOfChoice V) (k : V) : Prop :=
  IsInaccessibleCardinal hAC k ∧ IsStationary k (regularCardinalsBelow k)

/-- **Source:** Jech, Chapter 8, weakly Mahlo definition, p.96.
**Definition:** A weakly Mahlo cardinal is weakly inaccessible and has stationarily many smaller regular cardinals.
**Rationale:** Replaces strong-limit inaccessibility by its limit-cardinal version.
**Formalization:** Regularity and stationarity retain their established meanings. -/
def IsWeaklyMahlo (k : V) : Prop :=
  IsWeaklyInaccessible k ∧ IsStationary k (regularCardinalsBelow k)

/-- **Source:** Jech, Chapter 8, comparison of the two Mahlo notions, p.96.
**Statement:** Every Mahlo cardinal is weakly Mahlo.
**Proof:** Strong inaccessibility implies weak inaccessibility and the stationary set is unchanged.
**Formalization:** Uses the proved strong-to-weak inaccessible implication. -/
theorem IsMahloCardinal.weaklyMahlo (hAC : AxiomOfChoice V) {k : V}
    (hk : IsMahloCardinal hAC k) : IsWeaklyMahlo k :=
  ⟨hk.1.weaklyInaccessible hAC, hk.2⟩

/-- **Source:** Jech, Chapter 8, stationary inaccessible set below a Mahlo cardinal, p.96.
**Statement:** Below a Mahlo cardinal, the inaccessible cardinals form a stationary set.
**Proof:** Intersect regular points with the strong-limit club and the club tail above omega, then enlarge to all inaccessible points.
**Formalization:** The two intersections and resulting carrier are actual sets. -/
theorem IsMahloCardinal.stationary_inaccessibles (hAC : AxiomOfChoice V) {k : V}
    (hk : IsMahloCardinal hAC k) : IsStationary k (inaccessiblesBelow hAC k) := by
  have hlim := infinite_cardinal_isLimit hk.1.1.1
    ((ordinal_infinite_iff_omega_subset hk.1.1.1.ordinal).mpr hk.1.1.2.1)
  have hs := (hk.2.inter_club (strongLimitsBelow_isClub hAC hk.1) hk.1.1 hk.1.2.1).inter_club
    (isClub_finalSegment hlim hk.1.2.1) hk.1.1 hk.1.2.1
  apply hs.mono ?_ sep_subset
  intro a ha
  have hinner := mem_inter.mp (mem_inter.mp ha).1
  have hr := mem_regularCardinalsBelow.mp hinner.1
  have hstrong := (mem_strongLimitsBelow hAC).mp hinner.2
  have htail := mem_finalSegment.mp (mem_inter.mp ha).2
  exact (mem_inaccessiblesBelow hAC).mpr ⟨hr.1, hr.2, htail.2, hstrong.2⟩

/-- **Source:** Jech, Chapter 8, weakly Mahlo consequence, p.96.
**Statement:** Below a weakly Mahlo cardinal, weakly inaccessible cardinals form a stationary set.
**Proof:** Intersect the regular points with the limit-cardinal club and the tail above omega.
**Formalization:** This argument needs no separate Choice assumption. -/
theorem IsWeaklyMahlo.stationary_inaccessibles {k : V} (hk : IsWeaklyMahlo k) :
    IsStationary k (weaklyInaccessiblesBelow k) := by
  have hlim := infinite_cardinal_isLimit hk.1.1.1
    ((ordinal_infinite_iff_omega_subset hk.1.1.1.ordinal).mpr hk.1.1.2.1)
  have hs := (hk.2.inter_club (limitCardinalsBelow_isClub hk.1) hk.1.1 hk.1.2.1).inter_club
    (isClub_finalSegment hlim hk.1.2.1) hk.1.1 hk.1.2.1
  apply hs.mono ?_ sep_subset
  intro a ha
  have hinner := mem_inter.mp (mem_inter.mp ha).1
  have hr := mem_regularCardinalsBelow.mp hinner.1
  have hl := mem_limitCardinalsBelow.mp hinner.2
  have htail := mem_finalSegment.mp (mem_inter.mp ha).2
  exact mem_weaklyInaccessiblesBelow.mpr ⟨hr.1, hr.2, htail.2, hl.2⟩

/-- **Source:** Jech, Chapter 8, inaccessible formulation of Mahloness, p.96.
**Statement:** At an inaccessible cardinal, Mahloness is equivalent to stationarity of the smaller inaccessibles.
**Proof:** Use the preceding stationary-subset theorem; conversely inaccessible points are regular.
**Formalization:** Establishes an equivalence rather than changing the source definition. -/
theorem mahlo_iff_stationary_inaccessibles (hAC : AxiomOfChoice V) {k : V}
    (hk : IsInaccessibleCardinal hAC k) :
    IsMahloCardinal hAC k ↔ IsStationary k (inaccessiblesBelow hAC k) := by
  constructor
  · exact fun h => h.stationary_inaccessibles hAC
  · intro hs
    refine ⟨hk, hs.mono ?_ sep_subset⟩
    intro a ha
    have h := (mem_inaccessiblesBelow hAC).mp ha
    exact mem_regularCardinalsBelow.mpr ⟨h.1, h.2.1⟩

/-- **Source:** Jech, Chapter 8, weakly inaccessible formulation, p.96.
**Statement:** At a weakly inaccessible cardinal, weak Mahloness is equivalent to stationarity of smaller weakly inaccessibles.
**Proof:** Apply the stationary-subset consequence and the inclusion of weakly inaccessible points among regular points.
**Formalization:** Retains the source's exact stationarity notion. -/
theorem weaklyMahlo_iff_stationary_inaccessibles {k : V} (hk : IsWeaklyInaccessible k) :
    IsWeaklyMahlo k ↔ IsStationary k (weaklyInaccessiblesBelow k) := by
  constructor
  · exact fun h => h.stationary_inaccessibles
  · intro hs
    refine ⟨hk, hs.mono ?_ sep_subset⟩
    intro a ha
    have h := mem_weaklyInaccessiblesBelow.mp ha
    exact mem_regularCardinalsBelow.mpr ⟨h.1, h.2.1⟩

/-!
## The first inaccessible and the countable boundary

Below the least inaccessible, every **uncountable** strong limit
is singular: a regular one would itself be inaccessible. The
qualification is necessary because $\omega$ is a regular
strong limit under the book's earlier definition. Removing this
one bounded part leaves a club consisting entirely of singular
strong limits. In particular the first inaccessible is not Mahlo.

<details class="proof" markdown="1">
<summary>Why the singular strong limits form a club</summary>

Every infinite cardinal is regular or singular. At a smaller
strong limit above $\omega$, regularity would give a smaller
inaccessible, contrary to leastness. Conversely, a singular
cardinal must lie strictly above $\omega$, because
$\operatorname{cf}(\omega)=\omega$. Hence the smaller singular
strong limits are exactly the intersection of the strong-limit
club with the tail above $\omega$. A stationary set of regular
cardinals cannot meet that club.

</details>
-/

/-- **Source:** Jech, Chapter 8, singular strong limits below the first inaccessible, p.95.
**Definition:** The actual set of smaller cardinals that are both singular and strong limit.
**Rationale:** This is the club singled out by the source's least-inaccessible example.
**Formalization:** Omega is excluded by singularity, rather than silently changing strong-limit terminology. -/
noncomputable def singularStrongLimitsBelow (hAC : AxiomOfChoice V) (k : V) : V :=
  sep k (fun a => IsSingularCardinal a ∧ IsStrongLimitCardinal hAC a)

/-- **Source:** Jech, Chapter 8, least-inaccessible strong-limit example, p.95.
**Statement:** If no inaccessible lies below k, its smaller singular strong limits are exactly the smaller strong limits above omega.
**Proof:** Every uncountable strong limit is regular or singular, with the regular case excluded; singularity rules out omega.
**Formalization:** Explicitly corrects the countable boundary omitted in the source sentence. -/
theorem singularStrongLimitsBelow_eq_tail (hAC : AxiomOfChoice V) {k : V}
    (hno : ∀ a, a ∈ˢ k → ¬ IsInaccessibleCardinal hAC a) :
    singularStrongLimitsBelow hAC k = inter (strongLimitsBelow hAC k) (finalSegment k omega) := by
  apply ext
  intro a
  constructor
  · intro ha
    have h := mem_sep.mp ha
    refine mem_inter.mpr ⟨(mem_strongLimitsBelow hAC).mpr ⟨h.1, h.2.2⟩,
      mem_finalSegment.mpr ⟨h.1, ?_⟩⟩
    rcases (ordinal_omega.subset_iff h.2.1.1.ordinal).mp h.2.1.2.1 with he | hm
    · have hbad := h.2.1.2.2
      rw [← he, cofinality_omega] at hbad
      exact (ordinal_omega.not_mem_self hbad).elim
    · exact hm
  · intro ha
    have hs := (mem_strongLimitsBelow hAC).mp (mem_inter.mp ha).1
    have ht := mem_finalSegment.mp (mem_inter.mp ha).2
    refine mem_sep.mpr ⟨hs.1, ?_, hs.2⟩
    rcases infinite_cardinal_regular_or_singular hs.2.1 hs.2.2.1 with hr | hsing
    · exact (hno a hs.1 ⟨hr, ht.2, hs.2⟩).elim
    · exact hsing

/-- **Source:** Jech, Chapter 8, club of singular strong limits below the least inaccessible, p.95.
**Statement:** If k is inaccessible and no smaller inaccessible exists, its singular strong limits form a club.
**Proof:** Use the exact tail identity and intersect the strong-limit club with the club above omega.
**Formalization:** Preserves the source's club conclusion while treating omega correctly. -/
theorem least_inaccessible_singularStrongLimits_club (hAC : AxiomOfChoice V) {k : V}
    (hk : IsInaccessibleCardinal hAC k)
    (hno : ∀ a, a ∈ˢ k → ¬ IsInaccessibleCardinal hAC a) :
    IsClub k (singularStrongLimitsBelow hAC k) := by
  rw [singularStrongLimitsBelow_eq_tail hAC hno]
  have hlim := infinite_cardinal_isLimit hk.1.1
    ((ordinal_infinite_iff_omega_subset hk.1.1.ordinal).mpr hk.1.2.1)
  exact (strongLimitsBelow_isClub hAC hk).inter (isClub_finalSegment hlim hk.2.1) hk.1 hk.2.1

/-- **Source:** Jech, Chapter 8, least inaccessible example, pp.95–96.
**Statement:** The least inaccessible cardinal is not Mahlo.
**Proof:** A Mahlo cardinal has a nonempty stationary set of smaller inaccessibles, contradicting leastness.
**Formalization:** Leastness is an explicit absence-of-smaller-inaccessibles premise; no least inaccessible is assumed to exist. -/
theorem least_inaccessible_not_mahlo (hAC : AxiomOfChoice V) {k : V}
    (hno : ∀ a, a ∈ˢ k → ¬ IsInaccessibleCardinal hAC a) : ¬ IsMahloCardinal hAC k := by
  intro hk
  have hlim := infinite_cardinal_isLimit hk.1.1.1
    ((ordinal_infinite_iff_omega_subset hk.1.1.1.ordinal).mpr hk.1.1.2.1)
  obtain ⟨a, ha⟩ := (hk.stationary_inaccessibles hAC).inhabited hlim
  have h := (mem_inaccessiblesBelow hAC).mp ha
  exact hno a h.1 h.2

/-!
## Exercise 8.7: unbounded strong limits upgrade weak properties

**Statement.** Suppose the strong-limit cardinals below
$\kappa$ are unbounded in $\kappa$. If $\kappa$ is a limit
cardinal, it is strong limit. If it is weakly inaccessible, it is
inaccessible. If it is weakly Mahlo, it is Mahlo.

The same local power bound proves all three conclusions. Given
$\mu<\kappa$, choose a smaller strong limit $\lambda$ above
$\mu$. Then $2^\mu<\lambda<\kappa$. The latter two cases
already contain the required regularity, uncountability, and
stationarity; only the strong-limit property needs to be added.

<details class="proof" markdown="1">
<summary>Solution to all three parts</summary>

Use the cofinality witness to choose $\lambda$ separately for
each smaller cardinal $\mu$. This proves the strong-limit
inequality without a simultaneous choice function. A limit
cardinal is already an infinite cardinal. Weak inaccessibility
therefore supplies the first part together with its other two
requirements. Weak Mahloness supplies weak inaccessibility and
the unchanged stationary set of regular cardinals, so the second
part finishes the third.

</details>
-/

/-- **Source:** Jech, Chapter 8, Exercise 8.7, first part, p.104.
**Statement:** A limit cardinal approached by smaller strong limits is itself strong limit.
**Proof:** A smaller strong limit above each exponent bounds its continuum strictly below the target.
**Formalization:** Unboundedness is the established cofinal-subset predicate on the actual strong-limit carrier. -/
theorem strongLimit_of_cofinal_strongLimits (hAC : AxiomOfChoice V) {k : V}
    (hk : IsLimitCardinal k) (hc : IsCofinalSubset (strongLimitsBelow hAC k) k) :
    IsStrongLimitCardinal hAC k := by
  have hi := limitCardinal_cardinal_infinite hk
  refine ⟨hi.1, hi.2, ?_⟩
  intro m hm hmk
  obtain ⟨l, hl, hml⟩ := (cofinalSubset_iff_above hi.1.ordinal sep_subset).mp hc m hmk
  have h := (mem_strongLimitsBelow hAC).mp hl
  exact hi.1.ordinal.transitive l _ h.1 (h.2.2.2 m hm hml)

/-- **Source:** Jech, Chapter 8, Exercise 8.7, second part, p.104.
**Statement:** A weakly inaccessible cardinal with unbounded smaller strong limits is inaccessible.
**Proof:** Add the preceding strong-limit conclusion to its regularity and uncountability.
**Formalization:** Uses the original strong and weak inaccessible predicates. -/
theorem inaccessible_of_cofinal_strongLimits (hAC : AxiomOfChoice V) {k : V}
    (hk : IsWeaklyInaccessible k) (hc : IsCofinalSubset (strongLimitsBelow hAC k) k) :
    IsInaccessibleCardinal hAC k :=
  ⟨hk.1, hk.2.1, strongLimit_of_cofinal_strongLimits hAC hk.2.2 hc⟩

/-- **Source:** Jech, Chapter 8, Exercise 8.7, third part, p.104.
**Statement:** A weakly Mahlo cardinal with unbounded smaller strong limits is Mahlo.
**Proof:** Upgrade weak inaccessibility and retain the stationary regular-cardinal set.
**Formalization:** No stationary set or cardinal is replaced by a different representation. -/
theorem mahlo_of_cofinal_strongLimits (hAC : AxiomOfChoice V) {k : V}
    (hk : IsWeaklyMahlo k) (hc : IsCofinalSubset (strongLimitsBelow hAC k) k) :
    IsMahloCardinal hAC k :=
  ⟨inaccessible_of_cofinal_strongLimits hAC hk.1 hc, hk.2⟩

/-- **Source:** Jech, Chapter 8, Exercise 8.7, all three conclusions, p.104.
**Statement:** Unbounded smaller strong limits upgrade limit cardinals, weak inaccessibles, and weakly Mahlo cardinals as stated in the exercise.
**Proof:** Combine the three preceding implications.
**Formalization:** The full exercise is one conjunction with its exact common unboundedness premise. -/
theorem exercise_8_7 (hAC : AxiomOfChoice V) {k : V}
    (hc : IsCofinalSubset (strongLimitsBelow hAC k) k) :
    (IsLimitCardinal k → IsStrongLimitCardinal hAC k) ∧
    (IsWeaklyInaccessible k → IsInaccessibleCardinal hAC k) ∧
    (IsWeaklyMahlo k → IsMahloCardinal hAC k) :=
  ⟨fun h => strongLimit_of_cofinal_strongLimits hAC h hc,
    fun h => inaccessible_of_cofinal_strongLimits hAC h hc,
    fun h => mahlo_of_cofinal_strongLimits hAC h hc⟩

end Jech.Chapter08
