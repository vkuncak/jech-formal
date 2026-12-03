import Jech.Chapter06.RankOperations
import Jech.Chapter04.DedekindCompletion

/-!
# The number systems inside the hierarchy

## Exercise 6.5: locating the actual constructed carriers

**Statement.** The sets of integers, rationals, and reals constructed
earlier all belong to $V_{\omega+\omega}$.

This is a statement about their **representations as sets**, not just
their cardinalities. Replacing a number system by an arbitrary
equinumerous set would not preserve its rank. We therefore use the
actual carriers from Chapter 4: integers are tagged pairs of natural
ordinals, rationals are reduced integer/natural pairs, and reals are
Dedekind lower cuts in the rational carrier.

These encodings give sharper bounds. Every integer code and every
rational code lies in $V_\omega$, so the integer and rational carriers
have rank at most $\omega$. The real carrier is a subset of the power
set of the rational carrier, so its rank is at most $\omega+1$.
All three bounds are strictly below $\omega+\omega$.

<details class="proof" markdown="1">
<summary>Solution using the earlier encodings</summary>

Natural ordinals belong to $V_\omega$. This stage is closed under
Kuratowski pairing: two finite ranks have a common finite ordinal
bound, and two further successors are still finite. Thus integer
codes, formed from tags zero or one and a natural coordinate, belong
to $V_\omega$. Pairing an integer code with a natural denominator
shows the same for rational codes. The reduced-fraction predicate only
separates a smaller carrier, so it introduces no additional rank.

Every real cut is a subset of the actual rational carrier. Consequently
the entire real carrier is included in its power set. Rank monotonicity
and the exact one-successor power-set law give the stated real bound.
Finally use the rank-stage characterization to obtain membership of
the carriers themselves in $V_{\omega+\omega}$.

</details>
-/

namespace Jech.Chapter06

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

private theorem rank_finite_of_bound {x n : V} (hn : n ∈ˢ (omega : V))
    (hx : setRank x ⊆ˢ n) : setRank x ∈ˢ (omega : V) := by
  rcases ((setRank_ordinal x).subset_iff (ordinal_natural hn)).mp hx with he | hrn
  · exact he.symm ▸ hn
  · exact omega_transitive n (setRank x) hn hrn

/-- **Source:** Jech, Chapter 6, finite-rank encoding argument for
Exercise 6.5, p. 70. **Statement:** V_omega is closed under Kuratowski
pairing of its members.
**Proof:** Compare their finite ordinal ranks, apply the two-successor
pair bound at the larger rank, and use successor closure of omega.
**Formalization:** This concerns the actual pair set, not an external product. -/
theorem cumulativeHierarchy_omega_kpair_closed {x y : V}
    (hx : x ∈ˢ cumulativeHierarchy (omega : V))
    (hy : y ∈ˢ cumulativeHierarchy (omega : V)) :
    kpair x y ∈ˢ cumulativeHierarchy (omega : V) := by
  have hxRank := (mem_cumulativeHierarchy_iff_rank ordinal_omega).mp hx
  have hyRank := (mem_cumulativeHierarchy_iff_rank ordinal_omega).mp hy
  apply (mem_cumulativeHierarchy_iff_rank ordinal_omega).mpr
  rcases (setRank_ordinal x).subset_total (setRank_ordinal y) with hxy | hyx
  · exact rank_finite_of_bound (vsucc_mem_omega (vsucc_mem_omega hyRank))
      (setRank_kpair_le (setRank_ordinal y) hxy (Subset.refl _))
  · exact rank_finite_of_bound (vsucc_mem_omega (vsucc_mem_omega hxRank))
      (setRank_kpair_le (setRank_ordinal x) (Subset.refl _) hyx)

/-- **Source:** Jech, Chapter 6, integer encoding in Exercise 6.5,
p. 70. **Statement:** Every member of the actual integer carrier lies
in V_omega.
**Proof:** Each member is a tagged pair whose two coordinates are natural
ordinals, and V_omega is closed under such pairing.
**Formalization:** Uses the tagged internal integer set from Chapter 4. -/
theorem integerSet_subset_cumulativeHierarchy_omega :
    (integerSet : V) ⊆ˢ cumulativeHierarchy omega := by
  intro p hp
  change p ∈ˢ cardinalSumCarrier (omega : V) omega at hp
  rcases mem_cardinalSumCarrier.mp hp with ⟨n, hn, he⟩ | ⟨n, hn, he⟩
  · rw [he]
    exact cumulativeHierarchy_omega_kpair_closed
      (ordinal_subset_cumulativeHierarchy ordinal_omega empty empty_mem_omega)
      (ordinal_subset_cumulativeHierarchy ordinal_omega n hn)
  · rw [he]
    exact cumulativeHierarchy_omega_kpair_closed
      (ordinal_subset_cumulativeHierarchy ordinal_omega (vsucc empty)
        (vsucc_mem_omega empty_mem_omega))
      (ordinal_subset_cumulativeHierarchy ordinal_omega n hn)

/-- **Source:** Jech, Chapter 6, rational encoding in Exercise 6.5,
p. 70. **Statement:** Every member of the actual rational carrier lies
in V_omega.
**Proof:** The carrier is separated from integer/natural pairs, and both
coordinates lie in V_omega.
**Formalization:** The reduced numerator/positive denominator encoding is retained. -/
theorem rationalSet_subset_cumulativeHierarchy_omega :
    (rationalSet : V) ⊆ˢ cumulativeHierarchy omega := by
  intro p hp
  have hpProd : p ∈ˢ prod (integerSet : V) omega := (mem_sep.mp hp).1
  obtain ⟨z, hz, n, hn, he⟩ := mem_prod.mp hpProd
  rw [he]
  exact cumulativeHierarchy_omega_kpair_closed
    (integerSet_subset_cumulativeHierarchy_omega z hz)
    (ordinal_subset_cumulativeHierarchy ordinal_omega n hn)

/-- **Source:** Jech, Chapter 6, integer rank in Exercise 6.5, p. 70.
**Statement:** The actual integer carrier has rank at most omega.
**Proof:** All its members lie in V_omega.
**Formalization:** This bounds the carrier set, not merely its individual codes. -/
theorem setRank_integerSet_le_omega : setRank (integerSet : V) ⊆ˢ omega :=
  (setRank_le_iff ordinal_omega).mpr integerSet_subset_cumulativeHierarchy_omega

/-- **Source:** Jech, Chapter 6, rational rank in Exercise 6.5, p. 70.
**Statement:** The actual rational carrier has rank at most omega.
**Proof:** All its members lie in V_omega.
**Formalization:** The result is independent of a chosen enumeration of rationals. -/
theorem setRank_rationalSet_le_omega : setRank (rationalSet : V) ⊆ˢ omega :=
  (setRank_le_iff ordinal_omega).mpr rationalSet_subset_cumulativeHierarchy_omega

/-- **Source:** Jech, Chapter 6, real construction in Exercise 6.5,
p. 70. **Statement:** The actual Dedekind-cut real carrier has rank at
most omega+1.
**Proof:** It is a separated subset of the power set of the rational
carrier; apply rank monotonicity and the power-set bound.
**Formalization:** The lower-cut representation from Chapter 4 is used directly. -/
theorem setRank_realSet_le_succ_omega : setRank (realSet : V) ⊆ˢ vsucc omega := by
  have hR : (realSet : V) ⊆ˢ power rationalSet := sep_subset
  have hP := setRank_power_le ordinal_omega (setRank_rationalSet_le_omega (V := V))
  exact fun z hz => hP z (setRank_mono hR z hz)

/-- **Source:** Jech, Chapter 6, Exercise 6.5, p. 70.
**Statement:** The integer, rational, and real carrier sets all belong
to V_(omega+omega).
**Proof:** Their ranks are bounded by omega or omega+1, both finite
extensions strictly below omega+omega; use the rank-stage equivalence.
**Formalization:** This includes all three actual previously constructed
sets, without replacement by equinumerous representatives. -/
theorem standard_number_sets_in_hierarchy :
    (integerSet : V) ∈ˢ cumulativeHierarchy (ordinalAdd omega omega) ∧
      (rationalSet : V) ∈ˢ cumulativeHierarchy (ordinalAdd omega omega) ∧
      (realSet : V) ∈ˢ cumulativeHierarchy (ordinalAdd omega omega) := by
  have hOrd := ordinal_add (V := V) ordinal_omega ordinal_omega
  refine ⟨?_, ?_, ?_⟩
  · apply (mem_cumulativeHierarchy_iff_rank hOrd).mpr
    apply setRank_lt_add_omega_of_le_finite ordinal_omega 0
    rw [vnat_zero, ordinalAdd_zero]
    exact setRank_integerSet_le_omega
  · apply (mem_cumulativeHierarchy_iff_rank hOrd).mpr
    apply setRank_lt_add_omega_of_le_finite ordinal_omega 0
    rw [vnat_zero, ordinalAdd_zero]
    exact setRank_rationalSet_le_omega
  · apply (mem_cumulativeHierarchy_iff_rank hOrd).mpr
    apply setRank_lt_add_omega_of_le_finite ordinal_omega 1
    change setRank (realSet : V) ⊆ˢ ordinalAdd omega (vsucc empty)
    rw [ordinalAdd_one]
    exact setRank_realSet_le_succ_omega

end Jech.Chapter06
