import Jech.Chapter08.ClubEnumerations
import Jech.Chapter05.StrongLimits

/-!
# Clubs of cardinal properties

## Closing up the smaller cardinals

Below an inaccessible cardinal, cardinality itself leaves a club
of possible stages. The supremum of a set of cardinals is a
cardinal, so the smaller cardinals form a closed set. The limit
cardinal property makes that set unbounded. Its limit points are
exactly the limit cardinals, including $\omega$: the finite
cardinals already approach $\omega$.

The same closure argument works for strong limits. If smaller
strong limits approach $\alpha$, then for each cardinal
$\mu<\alpha$ some such strong limit already lies above
$\mu$. Consequently $2^\mu<\alpha$. Below an inaccessible
$\kappa$, these strong limits are also unbounded. Starting
above a prescribed bound, iterate the continuum operation
countably often. Every term remains below $\kappa$ by its
strong-limit property, and regular uncountability keeps the
supremum below $\kappa$. Chapter 5 proved that this supremum
is itself a strong limit.

<details class="proof" markdown="1">
<summary>Closure and unboundedness</summary>

At a limit point of the cardinal set, the union of the cardinals
below the point equals the point; use the cardinal-supremum
theorem. Such a point cannot be a successor cardinal, since
there is no cardinal strictly between a cardinal and its
successor. Conversely, the smaller cardinals are cofinal in
every limit cardinal. This proves the exact limit-point identity,
including the first infinite cardinal.

For strong limits, the same union proves cardinalhood. The
point is a nonzero limit ordinal and hence contains $\omega$.
Choose a smaller strong limit above each exponent to obtain the
power bound. For unboundedness below an inaccessible, take the
already constructed countable power tower. Induction keeps its
terms below the inaccessible, and its countable domain is
smaller than that cardinal's cofinality. The general bounded-map
theorem therefore places the tower supremum strictly below it.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, smaller cardinal club, p.95.
**Definition:** The actual set of cardinal ordinals below a given carrier.
**Rationale:** This is the first club used in the Mahlo discussion.
**Formalization:** Includes finite cardinals, as required for the omega limit-point boundary. -/
noncomputable def cardinalsBelow (k : V) : V := sep k IsCardinal

/-- **Source:** Jech, Chapter 8, smaller cardinal membership, p.95.
**Statement:** A member is precisely a smaller cardinal.
**Proof:** Expand Separation.
**Formalization:** Retains the carrier bound explicitly. -/
theorem mem_cardinalsBelow {k a : V} : a ∈ˢ cardinalsBelow k ↔ a ∈ˢ k ∧ IsCardinal a :=
  mem_sep

/-- **Source:** Jech, Chapter 8, limit-cardinal club, p.95.
**Definition:** The actual set of limit cardinals below the carrier.
**Rationale:** These are exactly the limit points of the smaller cardinal set.
**Formalization:** Reuses the aleph-index definition, which includes omega. -/
noncomputable def limitCardinalsBelow (k : V) : V := sep k IsLimitCardinal

/-- **Source:** Jech, Chapter 8, limit-cardinal membership, p.95.
**Statement:** A member is precisely a smaller limit cardinal.
**Proof:** Expand Separation.
**Formalization:** Uses the existing Chapter 3 notion. -/
theorem mem_limitCardinalsBelow {k a : V} :
    a ∈ˢ limitCardinalsBelow k ↔ a ∈ˢ k ∧ IsLimitCardinal a := mem_sep

/-- **Source:** Jech, Chapter 8, strong-limit club, p.95.
**Definition:** The actual set of strong-limit cardinals below the carrier.
**Rationale:** Strong-limit closure supplies the club relevant to inaccessible cardinals.
**Formalization:** Uses the previously defined continuum operation and its explicit Choice parameter. -/
noncomputable def strongLimitsBelow (hAC : AxiomOfChoice V) (k : V) : V :=
  sep k (IsStrongLimitCardinal hAC)

/-- **Source:** Jech, Chapter 8, smaller strong-limit membership, p.95.
**Statement:** Membership means being a strong-limit cardinal below the bound.
**Proof:** Expand Separation.
**Formalization:** Includes omega whenever it lies below the bound. -/
theorem mem_strongLimitsBelow (hAC : AxiomOfChoice V) {k a : V} :
    a ∈ˢ strongLimitsBelow hAC k ↔ a ∈ˢ k ∧ IsStrongLimitCardinal hAC a := mem_sep

/-- **Source:** Jech, Chapter 8, limit-cardinal club background, p.95.
**Statement:** Every limit cardinal is a cardinal and contains omega.
**Proof:** Unpack its aleph index and use the aleph cardinal and lower-bound theorems.
**Formalization:** Keeps the zero index, and therefore omega, in the conclusion. -/
theorem limitCardinal_cardinal_infinite {k : V} (hk : IsLimitCardinal k) :
    IsCardinal k ∧ (omega : V) ⊆ˢ k := by
  obtain ⟨a, ha, rfl⟩ := hk
  exact ⟨aleph_cardinal ha.1, omega_subset_aleph ha.1⟩

/-- **Source:** Jech, Chapter 8, closure of the cardinal set, p.95.
**Statement:** The smaller cardinal set is closed in every carrier.
**Proof:** At a limit point, that point is the union of the cardinals below it, hence a cardinal.
**Formalization:** The ambient carrier need not itself be a cardinal for this closure lemma. -/
theorem cardinalsBelow_closed (k : V) : IsClosedIn k (cardinalsBelow k) := by
  refine ⟨sep_subset, ?_⟩
  intro a hak hp
  refine mem_cardinalsBelow.mpr ⟨hak, ?_⟩
  have hc : IsCardinal (sUnion (inter (cardinalsBelow k) a)) :=
    cardinal_sup (fun m hm => (mem_cardinalsBelow.mp (mem_inter.mp hm).1).2)
  exact hp.2.2 ▸ hc

/-- **Source:** Jech, Chapter 8, cardinal club below inaccessible cardinals, p.95.
**Statement:** The smaller cardinals form a club below every limit cardinal.
**Proof:** Closure was just proved, and the smaller cardinals are cofinal in a limit cardinal.
**Formalization:** The stronger limit-cardinal scope includes omega and needs no added Choice premise. -/
theorem cardinalsBelow_isClub {k : V} (hk : IsLimitCardinal k) :
    IsClub k (cardinalsBelow k) := by
  refine ⟨cardinalsBelow_closed k, ?_⟩
  apply (cofinalSubset_iff_above (limitCardinal_cardinal_infinite hk).1.ordinal sep_subset).mpr
  intro x hx
  obtain ⟨m, hm, hmk, hxm⟩ := limitCardinal_cofinal_cardinals hk hx
  exact ⟨m, mem_cardinalsBelow.mpr ⟨hmk, hm⟩, hxm⟩

/-- **Source:** Jech, Chapter 8, limit points of the cardinal set, p.95.
**Statement:** The limit points of the smaller cardinals are exactly the smaller limit cardinals.
**Proof:** A cofinal cardinal set rules out a successor cardinal; conversely limit cardinals have cofinally many smaller cardinals.
**Formalization:** Includes omega as the limit of finite cardinals and excludes zero as a limit point. -/
theorem limitPoints_cardinalsBelow {k : V} (hk : IsOrdinal k) :
    limitPoints k (cardinalsBelow k) = limitCardinalsBelow k := by
  apply ext
  intro a
  rw [mem_limitPoints, mem_limitCardinalsBelow]
  constructor
  · rintro ⟨hak, hp⟩
    have hc := (mem_cardinalsBelow.mp ((cardinalsBelow_closed k).mem_of_limitPoint a hak hp)).2
    have hω := omega_subset_nonzero_limit hp.1 hp.2.1
    refine ⟨hak, ?_⟩
    rcases infinite_cardinal_successor_or_limit hc hω with hs | hl
    · obtain ⟨b, hb, he⟩ := hs
      have hpred : aleph b ∈ˢ a := by
        rw [he, aleph_succ hb]
        exact cardinalSuccessor_gt (aleph_ordinal hb)
      obtain ⟨m, hm, hma, hbm⟩ := (isLimitPoint_iff_above hp.1 hp.2.1).mp hp (aleph b) hpred
      have hmc := (mem_cardinalsBelow.mp hm).2
      have hle := cardinalSuccessor_minimal hmc hbm
      rw [← aleph_succ hb, ← he] at hle
      exact (hmc.ordinal.not_mem_self (hle m hma)).elim
    · exact hl
  · rintro ⟨hak, hl⟩
    have hc := limitCardinal_cardinal_infinite hl
    have hlim := infinite_cardinal_isLimit hc.1
      ((ordinal_infinite_iff_omega_subset hc.1.ordinal).mpr hc.2)
    have hn : a ≠ empty := ne_empty_of_mem (hc.2 empty empty_mem_omega)
    refine ⟨hak, (isLimitPoint_iff_above hlim hn).mpr ?_⟩
    intro x hx
    obtain ⟨m, hm, hma, hxm⟩ := limitCardinal_cofinal_cardinals hl hx
    exact ⟨m, mem_cardinalsBelow.mpr ⟨hk.transitive a m hak hma, hm⟩, hma, hxm⟩

/-- **Source:** Jech, Chapter 8, club of limit cardinals, p.95.
**Statement:** Below a weakly inaccessible cardinal, the limit cardinals form a club.
**Proof:** Take the club of limit points of the cofinal smaller-cardinal set and use the exact limit-point identity.
**Formalization:** Strong inaccessibility is unnecessary for this part of the source argument. -/
theorem limitCardinalsBelow_isClub {k : V} (hk : IsWeaklyInaccessible k) :
    IsClub k (limitCardinalsBelow k) := by
  rw [← limitPoints_cardinalsBelow hk.1.1.ordinal]
  exact isClub_limitPoints hk.1 hk.2.1 (cardinalsBelow_isClub hk.2.2).unbounded

/-- **Source:** Jech, Chapter 8, closure of smaller strong limits, p.95.
**Statement:** The set of strong-limit cardinals is closed below every carrier.
**Proof:** The union of the approaching cardinals is cardinal; a smaller strong limit above each exponent supplies its strict continuum bound.
**Formalization:** All witnesses are members of the actual smaller strong-limit set. -/
theorem strongLimitsBelow_closed (hAC : AxiomOfChoice V) (k : V) :
    IsClosedIn k (strongLimitsBelow hAC k) := by
  refine ⟨sep_subset, ?_⟩
  intro a hak hp
  refine mem_strongLimitsBelow hAC |>.mpr ⟨hak, ?_⟩
  have hc : IsCardinal (sUnion (inter (strongLimitsBelow hAC k) a)) :=
    cardinal_sup (fun m hm => (mem_strongLimitsBelow hAC |>.mp (mem_inter.mp hm).1).2.1)
  refine ⟨hp.2.2 ▸ hc, omega_subset_nonzero_limit hp.1 hp.2.1, ?_⟩
  intro m hm hma
  obtain ⟨l, hl, hla, hml⟩ := (isLimitPoint_iff_above hp.1 hp.2.1).mp hp m hma
  have hls := (mem_strongLimitsBelow hAC |>.mp hl).2
  exact hp.1.1.transitive l _ hla (hls.2.2 m hm hml)

/-- **Source:** Jech, Chapter 8, strong-limit club below an inaccessible, p.95.
**Statement:** Below every inaccessible cardinal the strong-limit cardinals form a club.
**Proof:** Above each bound take a countable power tower; strong-limit closure keeps all terms below the inaccessible and regular uncountability bounds its supremum.
**Formalization:** Uses the actual Chapter 5 tower graph, with no additional Choice beyond the explicit parameter. -/
theorem strongLimitsBelow_isClub (hAC : AxiomOfChoice V) {k : V}
    (hk : IsInaccessibleCardinal hAC k) : IsClub k (strongLimitsBelow hAC k) := by
  have hlim := infinite_cardinal_isLimit hk.1.1
    ((ordinal_infinite_iff_omega_subset hk.1.1.ordinal).mpr hk.1.2.1)
  refine ⟨strongLimitsBelow_closed hAC k, ?_⟩
  apply (cofinalSubset_iff_above hk.1.1.ordinal sep_subset).mpr
  intro x hx
  obtain ⟨m, hm, hmk, hxm⟩ := limitCardinal_cofinal_cardinals (hk.2.2.isLimitCardinal hAC) hx
  have hs := powerTower_sequence hAC m
  have hterms : ∀ n, n ∈ˢ (omega : V) → value (powerTower hAC m) n ∈ˢ k := by
    intro n hn
    apply natural_induction (fun n => value (powerTower hAC m) n ∈ˢ k) ?_ ?_ hn
    · rw [powerTower_zero]
      exact hmk
    · intro j hj ih
      rw [powerTower_succ hAC m hj]
      exact hk.2.2.2.2 _ (powerTower_value_cardinal hAC hm hj) ih
  have hf : IsFunctionFrom (powerTower hAC m) omega k := by
    refine ⟨hs.2.1, hs.2.2, ?_⟩
    intro y hy
    obtain ⟨n, hn, rfl⟩ := (sequence_enumerates_range hs).mp hy
    exact hterms n hn
  have hωcf : (omega : V) ∈ˢ cofinality k := hk.1.2.2.symm ▸ hk.2.1
  have hbound := small_domain_bounded hlim (ne_empty_of_mem hk.2.1) hωcf hf
  refine ⟨powerTowerLimit hAC m,
    (mem_strongLimitsBelow hAC).mpr ⟨hbound.2, powerTowerLimit_strongLimit hAC hm⟩, ?_⟩
  exact (powerTowerLimit_isCardinal hAC hm).ordinal.transitive m x
    (cardinal_lt_powerTowerLimit hAC hm) hxm

/-- **Source:** Jech, Chapter 8, first paragraph on Mahlo cardinals, p.95.
**Statement:** Cardinals, limit cardinals, and strong-limit cardinals all form clubs below an inaccessible cardinal.
**Proof:** Combine the three proved club constructions and the implication from strong to weak inaccessibility.
**Formalization:** States the full three-part source assertion with its actual set carriers. -/
theorem inaccessible_cardinal_clubs (hAC : AxiomOfChoice V) {k : V}
    (hk : IsInaccessibleCardinal hAC k) :
    IsClub k (cardinalsBelow k) ∧ IsClub k (limitCardinalsBelow k) ∧
      IsClub k (strongLimitsBelow hAC k) :=
  ⟨cardinalsBelow_isClub (hk.2.2.isLimitCardinal hAC),
    limitCardinalsBelow_isClub (hk.weaklyInaccessible hAC), strongLimitsBelow_isClub hAC hk⟩

end Jech.Chapter08
