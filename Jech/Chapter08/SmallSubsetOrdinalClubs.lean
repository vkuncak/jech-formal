import Jech.Chapter08.SmallSubsetProjections
import Jech.Chapter08.NormalFilters

/-!
# Ordinal clubs inside the small-subset space

## Recovering the original club filter

Every ordinal $\alpha<\kappa$ is a small subset of $\kappa$,
so the set $\kappa$ itself is a family of points in
$P_\kappa(\kappa)$. It is a club in this larger space. In
fact, a family consisting entirely of these ordinal points is
a generalized club exactly when it is an ordinary ordinal club.
Thus restricting the generalized club filter to its club of
ordinal points recovers the original club filter on $\kappa$.

<details class="proof" markdown="1">
<summary>The two club definitions agree on ordinal points</summary>

A small subset of a regular cardinal is bounded. An ordinary
club therefore has an ordinal member containing any prescribed
small subset. The ordinary closedness theorem already proves
closure under all nonempty short sequences, hence under the
increasing chains required in the generalized definition.

Conversely, extend the ordinal point $\alpha+1$ into a
generalized club consisting of ordinals. The result lies
strictly above $\alpha$, proving ordinary unboundedness.
A strictly increasing ordinal sequence is also increasing by
inclusion. Generalized closedness therefore gives the usual
short-sequence characterization of ordinary closedness.

</details>

## Exercise 8.19: ordinal traces

**Statement.** If $\kappa\subseteq\lambda$, the family

$$\{x\in P_\kappa(\lambda):x\cap\kappa\in\kappa\}$$

is club. Here $x\cap\kappa$ must be an ordinal below
$\kappa$; merely having size below $\kappa$ would impose
no additional condition.

<details class="proof" markdown="1">
<summary>Solution</summary>

The family is exactly the lifting to $\lambda$ of the club
of ordinal points $\kappa$ in $P_\kappa(\kappa)$.
The already proved club-lifting theorem gives the result.
The same argument works over any ambient set containing
$\kappa$, without needing that ambient set to be an ordinal.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, ordinal points in P_kappa(kappa), p.101.
**Statement:** Every ordinal below an initial cardinal is a small subset of that cardinal.
**Proof:** Ordinal inclusion gives the carrier bound, and initiality prevents equal cardinality with the whole cardinal.
**Formalization:** Identifies the original ordinal set with an actual subfamily of the canonical small-subset space. -/
theorem ordinal_mem_smallSubsets_self (hAC : AxiomOfChoice V) {k a : V}
    (hk : IsCardinal k) (ha : a ∈ˢ k) : a ∈ˢ smallCardinalSubsets hAC k k := by
  refine (mem_smallCardinalSubsets hAC).mpr ⟨hk.ordinal.subset_of_mem ha, ?_⟩
  have hc : CardinalLT a k :=
    ⟨cardinalLE_of_subset (hk.ordinal.subset_of_mem ha), fun he => hk.2 a ha he.symm⟩
  have h := (cardinality_lt_iff hAC).mpr hc
  rwa [cardinality_of_cardinal hAC hk] at h

/-- **Source:** Jech, Chapter 8, ordinal clubs inside P_kappa(kappa), p.101.
**Statement:** Every ordinary club in a regular cardinal is a generalized club when its members are viewed as small ordinal points.
**Proof:** Regularity bounds each small seed; ordinary unboundedness extends the bound, and ordinary closedness handles all nonempty short sequences.
**Formalization:** Uses the same actual club carrier in the two different ambient spaces. -/
theorem IsClub.toSmallSubsetClub {k C : V} (hC : IsClub k C)
    (hAC : AxiomOfChoice V) (hk : IsRegularCardinal k) : IsClubOnSmallSubsets hAC k k C := by
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  have hkn := ne_empty_of_mem (hk.2.1 _ empty_mem_omega)
  refine ⟨⟨fun a ha => ordinal_mem_smallSubsets_self hAC hk.1 (hC.subset a ha), ?_⟩, ?_⟩
  · intro a f _ han hak hf _
    exact hC.toIsClosedIn.short_sequenceSup_mem hk hak han hf
  · intro x hx
    have hx' := (mem_smallCardinalSubsets hAC).mp hx
    have hsmall : CardinalLT x (cofinality k) := by
      rw [hk.2.2]
      apply (cardinality_lt_iff hAC).mp
      rw [cardinality_of_cardinal hAC hk.1]
      exact hx'.2
    have hbound := (small_subset_bounded hlim hkn hx'.1 hsmall).2
    obtain ⟨c, hc, hbc⟩ := (cofinalSubset_iff_above hk.1.ordinal hC.subset).mp hC.unbounded _ hbound
    refine ⟨c, hc, ?_⟩
    intro z hz
    have hzord := hk.1.ordinal.mem (hx'.1 z hz)
    have hb := hk.1.ordinal.mem hbound
    rcases (hzord.subset_iff hb).mp (subset_union_of_mem hz) with he | hm
    · exact he.symm ▸ hbc
    · exact (hk.1.ordinal.mem (hC.subset c hc)).transitive _ _ hbc hm

/-- **Source:** Jech, Chapter 8, the ordinal-point club, p.101.
**Statement:** The set k itself is a club family inside P_kappa(kappa).
**Proof:** Apply the ordinal-club embedding to the whole ordinal club.
**Formalization:** Distinguishes k as a family of ordinal points from the larger point carrier P_kappa(kappa). -/
theorem ordinalPoints_isClub (hAC : AxiomOfChoice V) {k : V} (hk : IsRegularCardinal k) :
    IsClubOnSmallSubsets hAC k k k := by
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  exact (isClub_whole hlim).toSmallSubsetClub hAC hk

/-- **Source:** Jech, Chapter 8, agreement with the original club filter, p.101.
**Statement:** A generalized club consisting of ordinal points below k is an ordinary club in k.
**Proof:** Generalized extension above a successor gives strict ordinal unboundedness, and generalized chain closure implies the ordinary increasing-sequence criterion.
**Formalization:** Keeps the ordinal-point carrier restriction explicit. -/
theorem IsClubOnSmallSubsets.toOrdinalClub {hAC : AxiomOfChoice V} {k C : V}
    (hC : IsClubOnSmallSubsets hAC k k C) (hk : IsRegularCardinal k) (hCk : C ⊆ˢ k) : IsClub k C := by
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  refine ⟨(isClosedIn_iff_short_increasing_sup hk hCk).mpr ?_,
    (cofinalSubset_iff_above hk.1.ordinal hCk).mpr ?_⟩
  · intro a hak han f hf hinc
    apply hC.chain_union (hk.1.ordinal.mem hak) han hak hf
    intro i hi j hj hij
    exact (hk.1.ordinal.mem (hCk _ (function_value_mem hf hj))).subset_of_mem (hinc i hi j hj hij)
  · intro a ha
    obtain ⟨b, hb, hab⟩ := hC.unbounded (vsucc a)
      (ordinal_mem_smallSubsets_self hAC hk.1 (hlim.succ_mem ha))
    exact ⟨b, hb, hab a (self_mem_vsucc a)⟩

/-- **Source:** Jech, Chapter 8, agreement of the two club notions on ordinal families, p.101.
**Statement:** A family contained in k is an ordinary club exactly when it is a generalized club in P_kappa(kappa).
**Proof:** Combine the two explicit carrier-preserving conversions.
**Formalization:** This equivalence concerns the same internal set C on both sides. -/
theorem ordinalClub_iff_smallSubsetClub (hAC : AxiomOfChoice V) {k C : V}
    (hk : IsRegularCardinal k) (hCk : C ⊆ˢ k) :
    IsClub k C ↔ IsClubOnSmallSubsets hAC k k C :=
  ⟨fun h => h.toSmallSubsetClub hAC hk, fun h => h.toOrdinalClub hk hCk⟩

/-- **Source:** Jech, Chapter 8, restriction of the generalized club filter, p.101.
**Statement:** On subfamilies of the ordinal-point club, generalized and ordinary club-filter membership coincide.
**Proof:** Convert the included club witnesses in each direction using the two club notions' equivalence.
**Formalization:** Gives exact membership agreement of the actual filter sets. -/
theorem ordinalClubFilter_mem_iff (hAC : AxiomOfChoice V) {k X : V}
    (hk : IsRegularCardinal k) (hXk : X ⊆ˢ k) :
    X ∈ˢ smallSubsetClubFilter hAC k k ↔ X ∈ˢ clubFilter k := by
  constructor
  · intro hx
    obtain ⟨_, C, hC, hCX⟩ := (mem_smallSubsetClubFilter hAC).mp hx
    exact mem_clubFilter.mpr ⟨hXk, C, hC.toOrdinalClub hk (Subset.trans hCX hXk), hCX⟩
  · intro hx
    obtain ⟨_, C, hC, hCX⟩ := mem_clubFilter.mp hx
    exact (mem_smallSubsetClubFilter hAC).mpr
      ⟨fun a ha => ordinal_mem_smallSubsets_self hAC hk.1 (hXk a ha), C,
        hC.toSmallSubsetClub hAC hk, hCX⟩

/-- **Source:** Jech, Chapter 8, literal filter restriction to ordinal points, p.101.
**Statement:** Intersecting a generalized filter member with k gives exactly an ordinary club-filter member; conversely that intersection membership implies the original generalized membership.
**Proof:** Intersect the included generalized club with the ordinal-point club, then use the membership equivalence and upward closure.
**Formalization:** This is the exact trace operation on the club carrier k inside P_kappa(kappa). -/
theorem smallSubsetClubFilter_trace_iff (hAC : AxiomOfChoice V) {k X : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k)
    (hX : X ⊆ˢ smallCardinalSubsets hAC k k) :
    X ∈ˢ smallSubsetClubFilter hAC k k ↔ inter X k ∈ˢ clubFilter k := by
  constructor
  · intro hx
    obtain ⟨_, C, hC, hCX⟩ := (mem_smallSubsetClubFilter hAC).mp hx
    have hD := hC.inter (ordinalPoints_isClub hAC hk) hk hu (CardinalLE.refl k)
    apply (ordinalClubFilter_mem_iff hAC hk (inter_subset_right _ _)).mp
    refine (mem_smallSubsetClubFilter hAC).mpr
      ⟨Subset.trans (inter_subset_left _ _) hX, inter C k, hD, ?_⟩
    intro a ha
    exact mem_inter.mpr ⟨hCX a (mem_inter.mp ha).1, (mem_inter.mp ha).2⟩
  · intro hx
    have hi := (ordinalClubFilter_mem_iff hAC hk (inter_subset_right X k)).mpr hx
    exact (smallSubsetClubFilter_isFilter hAC hk hu (CardinalLE.refl k)).upwards hi hX
      (inter_subset_left _ _)

/-- **Source:** Jech, Chapter 8, Exercise 8.19, p.104.
**Statement:** Over every ambient set containing k, the small subsets whose intersection with k is an ordinal below k form a club.
**Proof:** Lift the ordinal-point club in P_kappa(kappa) to the larger ambient set.
**Formalization:** The separating condition is actual membership of the intersection in k, not merely a cardinality bound. -/
theorem exercise_8_19 (hAC : AxiomOfChoice V) {k A : V}
    (hk : IsRegularCardinal k) (hkA : k ⊆ˢ A) :
    IsClubOnSmallSubsets hAC k A
      (sep (smallCardinalSubsets hAC A k) (fun x => inter x k ∈ˢ k)) :=
  smallSubsetLift_isClub hAC hk (CardinalLE.refl k) hkA (ordinalPoints_isClub hAC hk)

end Jech.Chapter08
