import Jech.Chapter08.Trace

/-!
# Comparing stationary sets by reflection

## Definition 8.18: reflection almost everywhere

For stationary subsets $S,T$ of $\kappa$, write $S<T$ when
almost every point of $T$ lies in $\operatorname{Tr}(S)$.
Here **almost every** means that the contrary set is
nonstationary:

$$T\setminus\operatorname{Tr}(S)\in I_{\mathrm{NS}}.$$

Thus a club can be discarded so that every remaining point of
$T$ has uncountable cofinality and sees $S$ reflected below it.
The order is about reflection, not ordinary subset inclusion.
Both arguments must be stationary. A trace can fail to be
stationary, so the formula $S<\operatorname{Tr}(S)$ is a
comparison in this domain only when the trace is stationary.

## Lemma 8.19: the basic comparison laws

**Statement.** With the stationary-domain convention:

1. $A<\operatorname{Tr}(A)$ whenever the trace is stationary;
2. $A<B$ and $B<C$ imply $A<C$;
3. replacing either argument by an equivalent set modulo the
   nonstationary ideal leaves the comparison unchanged.

<details class="proof" markdown="1">
<summary>Proof</summary>

The first assertion has no exceptional points: the trace is
included in itself. For transitivity, $B$ is included in
$\operatorname{Tr}(A)$ modulo a nonstationary exception.
Tracing this almost-inclusion gives
$\operatorname{Tr}(B)\subseteq
\operatorname{Tr}(\operatorname{Tr}(A))$ modulo another
nonstationary exception. The double trace is included in the
single trace. Combining this with the exceptional set for
$B<C$ proves $A<C$.

For invariance, changing a stationary set on a nonstationary
set preserves its stationarity. Exercise 8.11 preserves the
equivalence of the traces. The new exceptional set is included
in the union of the old exceptional set and the two changes.
A finite union of nonstationary sets is nonstationary.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private theorem difference_trans_ideal {I k A B C : V} (hI : IsIdealOn I k)
    (hAB : diff A B ∈ˢ I) (hBC : diff B C ∈ˢ I) : diff A C ∈ˢ I := by
  classical
  apply hI.downwards (hI.union_mem hAB hBC)
  intro x hx
  have hd := mem_diff.mp hx
  by_cases hxB : x ∈ˢ B
  · exact mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hxB, hd.2⟩))
  · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hd.1, hxB⟩))

private theorem symmetric_difference_swap {I k A B : V} (hI : IsIdealOn I k)
    (h : binUnion (diff A B) (diff B A) ∈ˢ I) :
    binUnion (diff B A) (diff A B) ∈ˢ I := by
  apply hI.downwards h
  intro x hx
  exact mem_binUnion.mpr ((mem_binUnion.mp hx).elim Or.inr Or.inl)

/-- **Source:** Jech, Chapter 8, almost-inclusion of traces used in Lemma 8.19(ii), p.100.
**Statement:** A nonstationary exception to inclusion gives a nonstationary exception to inclusion of the traces.
**Proof:** On a club avoiding the original exception, the local stationary part of the first set is included in the second; apply this at limit points of the club.
**Formalization:** Uses actual directed differences and the existing nonstationary ideal. -/
theorem stationaryTrace_almost_mono {k S T : V} (hk : IsRegularCardinal k)
    (hu : (omega : V) ∈ˢ k) (hST : diff S T ∈ˢ nonstationaryIdeal k) :
    diff (stationaryTrace k S) (stationaryTrace k T) ∈ˢ nonstationaryIdeal k := by
  classical
  have hd := mem_nonstationaryIdeal.mp hST
  obtain ⟨C, hC, hav⟩ := (nonstationary_iff_avoidingClub hd.1).mp hd.2
  have hL := isClub_limitPoints hk hu hC.unbounded
  have hsub : diff (stationaryTrace k S) (stationaryTrace k T) ⊆ˢ k :=
    fun x hx => (mem_stationaryTrace.mp (mem_diff.mp hx).1).1
  refine mem_nonstationaryIdeal.mpr ⟨hsub,
    (nonstationary_iff_avoidingClub hsub).mpr ⟨_, hL, ?_⟩⟩
  intro a ha haL
  have hsa := mem_stationaryTrace.mp (mem_diff.mp ha).1
  have hpa := (mem_limitPoints.mp haL).2
  have hCa := hC.toIsClosedIn.club_below_limitPoint hk.1.ordinal hsa.1 hpa
  apply (mem_diff.mp ha).2
  refine mem_stationaryTrace.mpr ⟨hsa.1, hsa.2.1, ?_⟩
  apply (hsa.2.2.inter_club_ordinal hCa hpa.1 hpa.2.1 hsa.2.1).mono ?_ (inter_subset_right T a)
  intro x hx
  have hxS := (mem_inter.mp (mem_inter.mp hx).1).1
  have hxC := (mem_inter.mp (mem_inter.mp hx).2).1
  have hxT : x ∈ˢ T := Classical.byContradiction (fun hn => hav x (mem_diff.mpr ⟨hxS, hn⟩) hxC)
  exact mem_inter.mpr ⟨hxT, (mem_inter.mp (mem_inter.mp hx).1).2⟩

/-- **Source:** Jech, Chapter 8, stationarity of equivalent representatives in Lemma 8.19(iii), p.100.
**Statement:** Two carrier subsets equivalent modulo the nonstationary ideal are stationary together.
**Proof:** A club avoiding their symmetric difference is an agreement club; apply stationarity invariance on that club.
**Formalization:** Proves the stationary-domain conditions after replacement instead of assuming them silently. -/
theorem stationary_iff_of_equivalent_mod_nonstationary {k S T : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k)
    (hS : S ⊆ˢ k) (hT : T ⊆ˢ k)
    (he : binUnion (diff S T) (diff T S) ∈ˢ nonstationaryIdeal k) :
    IsStationary k S ↔ IsStationary k T := by
  classical
  have hd := mem_nonstationaryIdeal.mp he
  obtain ⟨C, hC, hav⟩ := (nonstationary_iff_avoidingClub hd.1).mp hd.2
  have hkl := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  apply stationary_iff_of_agree_on_club hkl (ne_empty_of_mem hu) (hk.2.2.symm ▸ hu) hS hT hC
  intro x hx
  constructor
  · intro hxS
    exact Classical.byContradiction (fun hn => hav x (mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hxS, hn⟩))) hx)
  · intro hxT
    exact Classical.byContradiction (fun hn => hav x (mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hxT, hn⟩))) hx)

/-- **Source:** Jech, Chapter 8, Definition 8.18, p.99.
**Definition:** One stationary set lies below another when the latter is included in the former's trace modulo the nonstationary ideal.
**Rationale:** The larger set reflects the smaller one at almost every one of its points.
**Formalization:** Both stationarity requirements are part of the predicate, and the exception is an actual internal directed difference. -/
def StationaryBelow (k S T : V) : Prop :=
  IsStationary k S ∧ IsStationary k T ∧ diff T (stationaryTrace k S) ∈ˢ nonstationaryIdeal k

/-- **Source:** Jech, Chapter 8, club interpretation of Definition 8.18, pp.99–100.
**Statement:** A stationary comparison holds exactly when a club restricts the upper set to trace points of the lower set.
**Proof:** Translate the nonstationary exceptional difference into an avoiding club.
**Formalization:** Gives an actual club witness suitable for the descending-chain argument in Theorem 8.20. -/
theorem stationaryBelow_iff_club {k S T : V} : StationaryBelow k S T ↔
    IsStationary k S ∧ IsStationary k T ∧
      ∃ C, IsClub k C ∧ ∀ a, a ∈ˢ T → a ∈ˢ C → a ∈ˢ stationaryTrace k S := by
  classical
  constructor
  · rintro ⟨hS, hT, hN⟩
    have hd := mem_nonstationaryIdeal.mp hN
    obtain ⟨C, hC, hav⟩ := (nonstationary_iff_avoidingClub hd.1).mp hd.2
    refine ⟨hS, hT, C, hC, ?_⟩
    intro a ha haC
    exact Classical.byContradiction (fun hn => hav a (mem_diff.mpr ⟨ha, hn⟩) haC)
  · rintro ⟨hS, hT, C, hC, hgood⟩
    have hsub : diff T (stationaryTrace k S) ⊆ˢ k := fun a ha => hT.subset a (mem_diff.mp ha).1
    exact ⟨hS, hT, mem_nonstationaryIdeal.mpr ⟨hsub,
      (nonstationary_iff_avoidingClub hsub).mpr ⟨C, hC,
        fun a ha haC => (mem_diff.mp ha).2 (hgood a (mem_diff.mp ha).1 haC)⟩⟩⟩

/-- **Source:** Jech, Chapter 8, Lemma 8.19(i), p.99.
**Statement:** A stationary set lies below its trace whenever that trace is also stationary.
**Proof:** The exceptional difference of the trace from itself is empty.
**Formalization:** Includes the stationary-trace domain qualification implicit in the source's comparison notation. -/
theorem stationaryBelow_trace {k S : V} (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k)
    (hS : IsStationary k S) (hT : IsStationary k (stationaryTrace k S)) :
    StationaryBelow k S (stationaryTrace k S) := by
  refine ⟨hS, hT, (nonstationaryIdeal_isIdeal hk hu).downwards
    (nonstationaryIdeal_isIdeal hk hu).empty_mem ?_⟩
  intro x hx
  exact ((mem_diff.mp hx).2 (mem_diff.mp hx).1).elim

/-- **Source:** Jech, Chapter 8, Lemma 8.19(ii), p.100.
**Statement:** The stationary reflection comparison is transitive.
**Proof:** Trace the first almost-inclusion, contract the double trace, and combine the two nonstationary exceptional sets.
**Formalization:** Uses ideal closure of actual directed differences and retains stationarity of the two endpoint sets. -/
theorem StationaryBelow.trans {k A B C : V} (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k)
    (hAB : StationaryBelow k A B) (hBC : StationaryBelow k B C) : StationaryBelow k A C := by
  have hI := nonstationaryIdeal_isIdeal hk hu
  have htrace := stationaryTrace_almost_mono hk hu hAB.2.2
  have hstep : diff (stationaryTrace k B) (stationaryTrace k A) ∈ˢ nonstationaryIdeal k := by
    apply hI.downwards htrace
    intro x hx
    refine mem_diff.mpr ⟨(mem_diff.mp hx).1, ?_⟩
    intro hxx
    exact (mem_diff.mp hx).2 (stationaryTrace_trace_subset hk.1.ordinal x hxx)
  exact ⟨hAB.1, hBC.2.1, difference_trans_ideal hI hBC.2.2 hstep⟩

/-- **Source:** Jech, Chapter 8, Lemma 8.19(iii), p.100.
**Statement:** Replacing both stationary arguments by equivalent carrier subsets preserves the reflection comparison.
**Proof:** Equivalence preserves stationarity and trace equivalence; chain the changed upper set, old comparison, and changed trace modulo the ideal.
**Formalization:** Establishes stationarity of the replacement representatives and all three actual exceptional differences. -/
theorem StationaryBelow.congr {k A B A' B' : V} (hk : IsRegularCardinal k)
    (hu : (omega : V) ∈ˢ k) (h : StationaryBelow k A B) (hA' : A' ⊆ˢ k) (hB' : B' ⊆ˢ k)
    (hA : binUnion (diff A A') (diff A' A) ∈ˢ nonstationaryIdeal k)
    (hB : binUnion (diff B B') (diff B' B) ∈ˢ nonstationaryIdeal k) :
    StationaryBelow k A' B' := by
  have hI := nonstationaryIdeal_isIdeal hk hu
  have hsA := (stationary_iff_of_equivalent_mod_nonstationary hk hu h.1.subset hA' hA).mp h.1
  have hsB := (stationary_iff_of_equivalent_mod_nonstationary hk hu h.2.1.subset hB' hB).mp h.2.1
  have hB'B : diff B' B ∈ˢ nonstationaryIdeal k := hI.downwards hB (subset_binUnion_right _ _)
  have hTA : diff (stationaryTrace k A) (stationaryTrace k A') ∈ˢ nonstationaryIdeal k :=
    hI.downwards (stationaryTrace_congr_mod_nonstationary hk hu hA) (subset_binUnion_left _ _)
  exact ⟨hsA, hsB, difference_trans_ideal hI (difference_trans_ideal hI hB'B h.2.2) hTA⟩

/-- **Source:** Jech, Chapter 8, representative independence of the comparison, Lemma 8.19(iii), p.100.
**Statement:** Equivalent carrier representatives give exactly the same truth value of the stationary comparison.
**Proof:** Apply the replacement theorem in both directions, reversing the two symmetric differences by commutation.
**Formalization:** This equivalence is the relation-descending statement needed by the actual quotient construction. -/
theorem stationaryBelow_congr_iff {k A B A' B' : V} (hk : IsRegularCardinal k)
    (hu : (omega : V) ∈ˢ k) (hA : A ⊆ˢ k) (hB : B ⊆ˢ k) (hA' : A' ⊆ˢ k) (hB' : B' ⊆ˢ k)
    (heA : binUnion (diff A A') (diff A' A) ∈ˢ nonstationaryIdeal k)
    (heB : binUnion (diff B B') (diff B' B) ∈ˢ nonstationaryIdeal k) :
    StationaryBelow k A B ↔ StationaryBelow k A' B' :=
  ⟨fun h => h.congr hk hu hA' hB' heA heB,
    fun h => h.congr hk hu hA hB
      (symmetric_difference_swap (nonstationaryIdeal_isIdeal hk hu) heA)
      (symmetric_difference_swap (nonstationaryIdeal_isIdeal hk hu) heB)⟩

/-- **Source:** Jech, Chapter 8, stationary-set carrier for Theorem 8.20, p.100.
**Definition:** The stationary subsets of the ambient ordinal form the separated stationary part of its power set.
**Rationale:** The upcoming well-founded relation has this actual internal set as its carrier.
**Formalization:** Avoids a proper-class or external-subtype replacement of the book's stationary-set domain. -/
noncomputable def stationarySubsets (k : V) : V := sep (power k) (IsStationary k)

/-- **Source:** Jech, Chapter 8, carrier membership for the reflection ordering, p.100.
**Statement:** A set belongs to the stationary-subset carrier exactly when it is stationary in the stated ambient ordinal.
**Proof:** Stationarity already contains the power-set subset requirement.
**Formalization:** The equivalence identifies the actual carrier with the established predicate. -/
theorem mem_stationarySubsets {k S : V} : S ∈ˢ stationarySubsets k ↔ IsStationary k S := by
  constructor
  · exact fun h => (mem_sep.mp h).2
  · exact fun h => mem_sep.mpr ⟨mem_power.mpr h.subset, h⟩

end Jech.Chapter08
