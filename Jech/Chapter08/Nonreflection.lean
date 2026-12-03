import Jech.Chapter08.StationaryPartitions

/-!
# Stationary points of nonreflection

## Restricting a club at one of its limit points

If $\alpha$ is a limit point of a club $C\subseteq\kappa$,
then $C\cap\alpha$ is club in $\alpha$. Unboundedness is
exactly the limit-point condition. Closedness is inherited:
a limit point below $\alpha$ is still below $\kappa$.
When $\alpha$ itself is regular uncountable, the limit points
of this restricted club form a club in $\alpha$ too.

## Lemma 8.9: nonreflection at regular stages

**Statement.** Suppose $S$ is stationary in regular uncountable
$\kappa$ and every member of $S$ is a regular uncountable
cardinal. Then

$$\{\alpha\in S:S\cap\alpha\text{ is nonstationary in }\alpha\}$$

is stationary in $\kappa$.

The set $S$ is globally unavoidable by clubs in $\kappa$,
yet stationarily many of its own regular stages see its earlier
part avoided by a club. This is the nonreflection needed in the
remaining case of the stationary splitting theorem.

<details class="proof" markdown="1">
<summary>Proof</summary>

Fix a club $C$ in $\kappa$, and let $C'$ be its club of
limit points. Take the least point $\alpha\in S\cap C'$.
At $\alpha$, the restricted club $C\cap\alpha$ is
unbounded and closed. Its limit points are precisely
$C'\cap\alpha$, and they form a club because $\alpha$
is regular uncountable. Minimality of $\alpha$ makes this
club disjoint from $S\cap\alpha$. Thus the latter set is
nonstationary in $\alpha$. Finally $\alpha\in C$, since
$C$ is closed and $\alpha\in C'$. We have found the
required nonreflection point in the arbitrary test club.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, restriction argument in Lemma 8.9, pp.94–95.
**Statement:** Restricting the tested set to a containing ordinal segment does not change whether a smaller ordinal is its limit point.
**Proof:** The two intersections below the smaller ordinal are extensionally equal.
**Formalization:** Proves the carrier identity used to compare ambient and restricted limit-point sets. -/
theorem isLimitPoint_inter_iff {C a b : V} (hba : b ⊆ˢ a) :
    IsLimitPoint (inter C a) b ↔ IsLimitPoint C b := by
  have he : inter (inter C a) b = inter C b := by
    apply ext
    intro x
    rw [mem_inter, mem_inter, mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hba x h.2⟩, h.2⟩⟩
  unfold IsLimitPoint
  rw [he]

/-- **Source:** Jech, Chapter 8, restricted clubs in Lemma 8.9, p.95.
**Statement:** A closed subset restricted below an internal ordinal position remains closed there.
**Proof:** A restricted limit point is an original limit point by monotonicity and lies below the original ambient bound.
**Formalization:** Retains the actual intersection as the restricted carrier. -/
theorem IsClosedIn.restrict_below {k C a : V} (hC : IsClosedIn k C)
    (hk : IsOrdinal k) (ha : a ∈ˢ k) : IsClosedIn a (Jech.Chapter01.inter C a) := by
  refine ⟨inter_subset_right C a, ?_⟩
  intro b hb hp
  exact mem_inter.mpr ⟨hC.mem_of_limitPoint b (hk.transitive _ _ ha hb)
    (hp.mono (inter_subset_left C a)), hb⟩

/-- **Source:** Jech, Chapter 8, club below a limit point in Lemma 8.9, p.95.
**Statement:** A closed subset restricted below one of its internal limit points is club in that point.
**Proof:** Restricted closedness is inherited, and the defining limit-point supremum equation is cofinality of the restriction.
**Formalization:** No regularity premise is needed for this initial restriction step. -/
theorem IsClosedIn.club_below_limitPoint {k C a : V} (hC : IsClosedIn k C)
    (hk : IsOrdinal k) (ha : a ∈ˢ k) (hp : IsLimitPoint C a) : IsClub a (Jech.Chapter01.inter C a) :=
  ⟨hC.restrict_below hk ha, inter_subset_right C a, hp.2.2⟩

/-- **Source:** Jech, Chapter 8, restricted limit points in Lemma 8.9, p.95.
**Statement:** Restricting the ambient limit-point set below a position gives exactly the limit-point set of the restricted original subset.
**Proof:** A smaller ordinal and all its members already lie below the restriction bound, so its limit-point test is unchanged.
**Formalization:** The equality concerns the two actual internal subsets. -/
theorem limitPoints_restrict {k C a : V} (hk : IsOrdinal k) (ha : a ∈ˢ k) :
    inter (limitPoints k C) a = limitPoints a (inter C a) := by
  apply ext
  intro b
  rw [mem_inter, mem_limitPoints, mem_limitPoints]
  constructor
  · rintro ⟨⟨_, hp⟩, hb⟩
    exact ⟨hb, (isLimitPoint_inter_iff ((hk.mem ha).subset_of_mem hb)).mpr hp⟩
  · rintro ⟨hb, hp⟩
    exact ⟨⟨hk.transitive _ _ ha hb,
      (isLimitPoint_inter_iff ((hk.mem ha).subset_of_mem hb)).mp hp⟩, hb⟩

/-- **Source:** Jech, Chapter 8, set T in Lemma 8.9, pp.94–95.
**Definition:** The nonreflection points of S are its members at which its earlier part is nonstationary in that member.
**Rationale:** Records the local failure of stationary reflection at an internal ordinal stage.
**Formalization:** Separation constructs the subset; regularity conditions are hypotheses of its stationarity theorem. -/
noncomputable def nonreflectionPoints (S : V) : V :=
  sep S (fun a => ¬ IsStationary a (inter S a))

/-- **Source:** Jech, Chapter 8, set T in Lemma 8.9, pp.94–95.
**Statement:** Nonreflection membership is original-set membership and failure of stationarity of the earlier part.
**Proof:** Expand Separation.
**Formalization:** Both ambient bounds in the statement remain explicit. -/
theorem mem_nonreflectionPoints {S a : V} :
    a ∈ˢ nonreflectionPoints S ↔ a ∈ˢ S ∧ ¬ IsStationary a (inter S a) := mem_sep

/-- **Source:** Jech, Chapter 8, Lemma 8.9, pp.94–95.
**Statement:** A stationary set of regular uncountable cardinals has stationarily many nonreflection points.
**Proof:** For each test club take the least stationary member among its limit points; the earlier limit-point club avoids the stationary set by minimality.
**Formalization:** Leastness is a canonical ordinal selection, so this proof requires no additional Choice premise. -/
theorem stationary_nonreflection {k S : V} (hk : IsRegularCardinal k)
    (hu : (omega : V) ∈ˢ k) (hS : IsStationary k S)
    (hreg : ∀ a, a ∈ˢ S → IsRegularCardinal a ∧ (omega : V) ∈ˢ a) :
    IsStationary k (nonreflectionPoints S) := by
  refine ⟨Subset.trans sep_subset hS.subset, ?_⟩
  intro C hC
  have hCp := isClub_limitPoints hk hu hC.unbounded
  obtain ⟨x, hxS, hxCp⟩ := hS.meets _ hCp
  let a := ordinalLeast k (fun b => b ∈ˢ S ∧ b ∈ˢ limitPoints k C)
  have ha := ordinalLeast_spec hk.1.ordinal (fun b => b ∈ˢ S ∧ b ∈ˢ limitPoints k C)
    ⟨x, hS.subset x hxS, hxS, hxCp⟩
  have haS := ha.2.1.1
  have hp := (mem_limitPoints.mp ha.2.1.2).2
  have har := hreg a haS
  have hCa := hC.toIsClosedIn.club_below_limitPoint hk.1.ordinal ha.1 hp
  have hCpa : IsClub a (inter (limitPoints k C) a) := by
    rw [limitPoints_restrict hk.1.ordinal ha.1]
    exact isClub_limitPoints har.1 har.2 hCa.unbounded
  have hn : ¬ IsStationary a (inter S a) := by
    apply (nonstationary_iff_avoidingClub (inter_subset_right S a)).mpr
    refine ⟨inter (limitPoints k C) a, hCpa, ?_⟩
    intro b hbS hbC
    have hb := mem_inter.mp hbS
    have hbCp := (mem_inter.mp hbC).1
    rcases ha.2.2 b (hk.1.ordinal.transitive _ _ ha.1 hb.2) ⟨hb.1, hbCp⟩ with he | hab
    · have hba : b = a := he
      exact har.1.1.ordinal.not_mem_self ((congrArg (fun z => z ∈ˢ a) hba).mp hb.2)
    · exact har.1.1.ordinal.mem_asymm hb.2 hab
  exact ⟨a, mem_nonreflectionPoints.mpr ⟨haS, hn⟩, hC.mem_of_limitPoint a ha.1 hp⟩

end Jech.Chapter08
