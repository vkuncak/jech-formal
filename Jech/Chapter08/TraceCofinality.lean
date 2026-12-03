import Jech.Chapter08.StationaryComparison

/-!
# Traces of cofinality classes

## Exercise 8.12

**Statement.** For an infinite regular $\lambda<\kappa$,

$$\operatorname{Tr}(E^\kappa_\lambda)
  =\{\alpha<\kappa:
    \operatorname{cf}\alpha\geq\lambda^+\}.$$

The ordinal on the right need not be a cardinal. Its cofinality
is a regular cardinal, and the successor-cardinal bound is
equivalent to $\lambda<\operatorname{cf}\alpha$.

The computation uses the general-ordinal stationarity criterion.
Along a normal cofinal map, a positive limit value has exactly
the cofinality of its index. Thus, if
$\lambda<\operatorname{cf}\alpha$, the stationary
$\lambda$-cofinality index class maps into the desired class
below $\alpha$. If instead
$\operatorname{cf}\alpha\leq\lambda$, the image of the
positive-limit index club avoids that class: every such value
has cofinality strictly below $\operatorname{cf}\alpha$.

<details class="proof" markdown="1">
<summary>Solution and the comparison of cofinality classes</summary>

Choose a normal cofinal sequence from
$\operatorname{cf}\alpha$ to $\alpha$. At a positive
limit index $i$, its prefix is a strictly increasing cofinal
sequence in its value, so the two cofinalities agree. Intersect
the stationary index class with the positive-limit club in the
first case; take the image of that club as an avoiding club
in the second case. These two arguments prove the exact local
stationarity criterion.

Substitution in the definition of trace gives the displayed
identity. In particular, when $\lambda<\mu<\kappa$ are
infinite regular cardinals, every point of
$E^\kappa_\mu$ belongs to
$\operatorname{Tr}(E^\kappa_\lambda)$. There are no
exceptional points, so
$E^\kappa_\lambda<E^\kappa_\mu$.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private theorem ordinal_le_lt_mem {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive b a hbc hm

/-- **Source:** Jech, Chapter 8, normal-map cofinality calculation in Exercise 8.12, pp.99,104.
**Statement:** At a positive limit index of a normal cofinal sequence, the value is a positive limit of exactly the same cofinality as that index.
**Proof:** Its prefix is cofinal in the value by continuity and strictly increasing; use the general nondecreasing cofinality theorem.
**Formalization:** This ordinal result does not require cardinal-valued coordinates. -/
theorem IsNormalCofinalSequence.limit_value_cofinality {f b a i : V}
    (hf : IsNormalCofinalSequence f b a) (ha : IsOrdinal a) (hi : i ∈ˢ b)
    (hil : IsLimitOrdinal i) (hin : i ≠ empty) :
    IsLimitOrdinal (value f i) ∧ value f i ≠ empty ∧ cofinality (value f i) = cofinality i := by
  have hfio := ha.mem (function_value_mem hf.cofinal.1.1 hi)
  have hprefix : IsCofinalMap (graph i (value f)) i (value f i) := by
    refine ⟨graph_isFunctionFrom ?_, (hf.continuous i hi hil hin).symm⟩
    intro j hj
    exact hf.cofinal.2.2.2 j (hf.cofinal.2.1.1.transitive i j hi hj) i hi hj
  have hlim : IsLimitOrdinal (sequenceSup (graph i (value f))) :=
    sequenceSup_limit_of_terms_below hprefix.1.1
      (fun j hj => hfio.mem (function_value_mem hprefix.1 (hprefix.1.2.1 ▸ hj)))
      (fun j hj => hprefix.2.symm ▸ function_value_mem hprefix.1 (hprefix.1.2.1 ▸ hj))
  have hfl : IsLimitOrdinal (value f i) := hprefix.2 ▸ hlim
  obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr hin
  have hfn : value f i ≠ empty := ne_empty_of_mem (function_value_mem hprefix.1 hj)
  refine ⟨hfl, hfn, (cofinality_eq_of_nondecreasing hfl hfn hil hin hprefix ?_).symm⟩
  intro j hj t ht hjt
  rw [value_graph_on i (value f) hj, value_graph_on i (value f) ht]
  have hjb := hf.cofinal.2.1.1.transitive i j hi hj
  have htb := hf.cofinal.2.1.1.transitive i t hi ht
  exact (ha.mem (function_value_mem hf.cofinal.1.1 htb)).subset_of_mem
    (hf.cofinal.2.2.2 j hjb t htb hjt)

/-- **Source:** Jech, Chapter 8, restriction of cofinality classes in Exercise 8.12, p.104.
**Statement:** Restricting a cofinality class below an ordinal position gives exactly the same cofinality class in that smaller ordinal.
**Proof:** The smaller ordinal and all its members lie below the original ambient ordinal.
**Formalization:** Gives the exact internal intersection identity used in the trace formula. -/
theorem cofinalityClass_restrict {k a l : V} (hk : IsOrdinal k) (ha : a ∈ˢ k) :
    inter (cofinalityClass k l) a = cofinalityClass a l := by
  apply ext
  intro x
  rw [mem_inter, mem_cofinalityClass, mem_cofinalityClass]
  exact ⟨fun h => ⟨h.2, h.1.2⟩,
    fun h => ⟨⟨hk.transitive a x ha h.1, h.2⟩, h.1⟩⟩

/-- **Source:** Jech, Chapter 8, positive direction of the trace computation, Exercise 8.12, p.104.
**Statement:** A regular cofinality smaller than the ambient ordinal's cofinality occurs stationarily often below that ordinal.
**Proof:** Pull back along a normal cofinal sequence and retain the stationary prescribed-cofinality indices on the positive-limit club.
**Formalization:** Extends the regular-cardinal cofinality-class theorem to arbitrary positive limit ordinals of uncountable cofinality. -/
theorem cofinalityClass_stationary_ordinal {a l : V} (ha : IsLimitOrdinal a) (han : a ≠ empty)
    (hu : (omega : V) ∈ˢ cofinality a) (hl : IsRegularCardinal l) (hla : l ∈ˢ cofinality a) :
    IsStationary a (cofinalityClass a l) := by
  have hc := cofinality_regular ha han
  obtain ⟨f, hf⟩ := normal_cofinal_sequence_exists ha han
  have hE := isStationary_cofinalityClass hc hl hla
  have hL := isClub_limitPoints hc hu (isClub_whole hf.cofinal.2.1).unbounded
  have hT := hE.inter_club hL hc hu
  apply (hf.stationary_preimage_iff ha han hu sep_subset).mp
  apply hT.mono ?_ (fun i hi => ((Jech.Chapter04.preimage_mem_iff hf.cofinal.1.1).mp hi).1)
  intro i hi
  have hei := mem_cofinalityClass.mp (mem_inter.mp hi).1
  have hpi := (mem_limitPoints.mp (mem_inter.mp hi).2).2
  have he := (hf.limit_value_cofinality ha.1 hei.1 hpi.1 hpi.2.1).2.2.trans hei.2
  exact (Jech.Chapter04.preimage_mem_iff hf.cofinal.1.1).mpr
    ⟨hei.1, mem_cofinalityClass.mpr ⟨function_value_mem hf.cofinal.1.1 hei.1, he⟩⟩

/-- **Source:** Jech, Chapter 8, negative direction of Exercise 8.12, p.104.
**Statement:** If the ambient ordinal's cofinality is at most a regular infinite cardinal, the corresponding cofinality class is nonstationary there.
**Proof:** The normal image of the positive-limit index club avoids the class, since each value there has cofinality at most its index and strictly below the domain cofinality.
**Formalization:** Constructs an actual avoiding club instead of relying on an informal cofinality bound. -/
theorem cofinalityClass_nonstationary_ordinal {a l : V} (ha : IsLimitOrdinal a) (han : a ≠ empty)
    (hu : (omega : V) ∈ˢ cofinality a) (hl : IsOrdinal l) (hle : cofinality a ⊆ˢ l) :
    ¬ IsStationary a (cofinalityClass a l) := by
  have hc := cofinality_regular ha han
  obtain ⟨f, hf⟩ := normal_cofinal_sequence_exists ha han
  have hL := isClub_limitPoints hc hu (isClub_whole hf.cofinal.2.1).unbounded
  have hD := hf.club_image ha.1 hL
  intro hstat
  obtain ⟨x, hx, hxD⟩ := hstat.meets _ hD
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hxD
  have hpi := mem_limitPoints.mp hi
  have hval := hf.limit_value_cofinality ha.1 hpi.1 hpi.2.1 hpi.2.2.1
  have hci := cofinality_isCardinal hpi.2.1 hpi.2.2.1
  have hbelow : cofinality i ∈ˢ cofinality a :=
    ordinal_le_lt_mem hci.ordinal (hc.1.ordinal.mem hpi.1) hc.1.ordinal
      (cofinality_le hpi.2.1 hpi.2.2.1) hpi.1
  have he : cofinality i = l := hval.2.2.symm.trans (mem_cofinalityClass.mp hx).2
  exact hl.not_mem_self (he ▸ hle _ hbelow)

/-- **Source:** Jech, Chapter 8, exact local cofinality-class criterion for Exercise 8.12, p.104.
**Statement:** A regular infinite cofinality class is stationary below an ordinal of uncountable cofinality exactly when its specified cofinality is smaller than the ambient cofinality.
**Proof:** Combine the stationary and avoiding-club constructions, using ordinal trichotomy for the converse.
**Formalization:** The ambient ordinal need not be a cardinal. -/
theorem cofinalityClass_stationary_iff_ordinal {a l : V} (ha : IsLimitOrdinal a) (han : a ≠ empty)
    (hu : (omega : V) ∈ˢ cofinality a) (hl : IsRegularCardinal l) :
    IsStationary a (cofinalityClass a l) ↔ l ∈ˢ cofinality a := by
  constructor
  · intro hs
    have hc := cofinality_isCardinal ha han
    rcases hl.1.ordinal.trichotomy hc.ordinal with h | he | h
    · exact h
    · exact (cofinalityClass_nonstationary_ordinal ha han hu hl.1.ordinal
        (he ▸ Subset.refl l) hs).elim
    · exact (cofinalityClass_nonstationary_ordinal ha han hu hl.1.ordinal
        (hl.1.ordinal.subset_of_mem h) hs).elim
  · exact cofinalityClass_stationary_ordinal ha han hu hl

/-- **Source:** Jech, Chapter 8, membership form of Exercise 8.12, p.104.
**Statement:** A point lies in the trace of the regular-cofinality class exactly when it is an ambient member with strictly larger cofinality.
**Proof:** Rewrite the restricted class and apply the exact local stationarity criterion; the strict cofinality comparison implies the required uncountability.
**Formalization:** Retains the totalized cofinality domain bridge and all ambient ordinal bounds. -/
theorem mem_trace_cofinalityClass_iff {k l a : V} (hk : IsOrdinal k) (hl : IsRegularCardinal l) :
    a ∈ˢ stationaryTrace k (cofinalityClass k l) ↔ a ∈ˢ k ∧ l ∈ˢ cofinality a := by
  constructor
  · intro h
    have hd := mem_stationaryTrace.mp h
    have hp := positive_limit_of_cofinality_ne_empty (hk.mem hd.1) (ne_empty_of_mem hd.2.1)
    have hs := hd.2.2
    rw [cofinalityClass_restrict hk hd.1] at hs
    exact ⟨hd.1, (cofinalityClass_stationary_iff_ordinal hp.1 hp.2 hd.2.1 hl).mp hs⟩
  · rintro ⟨ha, hla⟩
    have hp := positive_limit_of_cofinality_ne_empty (hk.mem ha) (ne_empty_of_mem hla)
    have hc := cofinality_isCardinal hp.1 hp.2
    have hu := ordinal_le_lt_mem ordinal_omega hl.1.ordinal hc.ordinal hl.2.1 hla
    refine mem_stationaryTrace.mpr ⟨ha, hu, ?_⟩
    rw [cofinalityClass_restrict hk ha]
    exact cofinalityClass_stationary_ordinal hp.1 hp.2 hu hl hla

/-- **Source:** Jech, Chapter 8, Exercise 8.12, p.104.
**Statement:** The trace of the regular-cofinality class is exactly the set of positions whose cofinality is at least its cardinal successor.
**Proof:** Strict comparison of the regular cardinal with a cofinality cardinal is equivalent to inclusion of its cardinal successor.
**Formalization:** Gives the exact separated set equality displayed in the source. -/
theorem stationaryTrace_cofinalityClass {k l : V} (hk : IsOrdinal k) (hl : IsRegularCardinal l) :
    stationaryTrace k (cofinalityClass k l) = sep k (fun a => cardinalSuccessor l ⊆ˢ cofinality a) := by
  apply ext
  intro a
  rw [mem_trace_cofinalityClass_iff hk hl, mem_sep]
  constructor
  · rintro ⟨ha, hla⟩
    have hp := positive_limit_of_cofinality_ne_empty (hk.mem ha) (ne_empty_of_mem hla)
    exact ⟨ha, cardinalSuccessor_minimal (cofinality_isCardinal hp.1 hp.2) hla⟩
  · rintro ⟨ha, hle⟩
    exact ⟨ha, hle _ (cardinalSuccessor_gt hl.1.ordinal)⟩

/-- **Source:** Jech, Chapter 8, complete Exercise 8.12, p.104.
**Statement:** The regular-cofinality class is stationary in the given regular ambient cardinal, and its trace is exactly the successor-cofinality upper class.
**Proof:** Use the established stationary cofinality-class theorem and the exact trace computation.
**Formalization:** The original lambda less than kappa hypotheses ensure the source class lies in the stationary domain. -/
theorem exercise_8_12 {k l : V} (hk : IsRegularCardinal k) (hl : IsRegularCardinal l) (hlk : l ∈ˢ k) :
    IsStationary k (cofinalityClass k l) ∧
      stationaryTrace k (cofinalityClass k l) = sep k (fun a => cardinalSuccessor l ⊆ˢ cofinality a) :=
  ⟨isStationary_cofinalityClass hk hl hlk, stationaryTrace_cofinalityClass hk.1.ordinal hl⟩

/-- **Source:** Jech, Chapter 8, example following Definition 8.18, p.99.
**Statement:** Two distinct increasing infinite regular cofinalities below the ambient regular cardinal give increasing stationary sets in the reflection comparison.
**Proof:** Every point of the larger cofinality class lies in the trace of the smaller class, so the exceptional difference is empty.
**Formalization:** Establishes both source stationarity requirements and the exact nonstationary-ideal comparison. -/
theorem cofinalityClass_stationaryBelow {k l m : V} (hk : IsRegularCardinal k)
    (hl : IsRegularCardinal l) (hm : IsRegularCardinal m) (hlm : l ∈ˢ m) (hmk : m ∈ˢ k) :
    StationaryBelow k (cofinalityClass k l) (cofinalityClass k m) := by
  have hlk := hk.1.ordinal.transitive m l hmk hlm
  have hu := ordinal_le_lt_mem ordinal_omega hm.1.ordinal hk.1.ordinal hm.2.1 hmk
  have hI := nonstationaryIdeal_isIdeal hk hu
  refine ⟨isStationary_cofinalityClass hk hl hlk, isStationary_cofinalityClass hk hm hmk,
    hI.downwards hI.empty_mem ?_⟩
  intro a ha
  have hd := mem_cofinalityClass.mp (mem_diff.mp ha).1
  exact ((mem_diff.mp ha).2 ((mem_trace_cofinalityClass_iff hk.1.ordinal hl).mpr
    ⟨hd.1, hd.2.symm ▸ hlm⟩)).elim

end Jech.Chapter08
