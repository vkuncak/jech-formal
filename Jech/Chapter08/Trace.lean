import Jech.Chapter08.GeneralOrdinalClubs
import Jech.Chapter08.Nonreflection

/-!
# Reflection and the trace of a stationary set

## Definition 8.17: where stationarity reappears

A stationary subset $S$ of a regular uncountable cardinal
$\kappa$ need not remain stationary when viewed below an
earlier ordinal. Its **trace** records the positions where it
does:

$$\operatorname{Tr}(S)=
  \{\alpha<\kappa:\operatorname{cf}\alpha>\omega
    \text{ and }S\cap\alpha\text{ is stationary in }\alpha\}.$$

The condition on cofinality ensures that the club filter on the
smaller ordinal is proper and closed under the intersections
needed in the argument. The previous section established these
facts for ordinals that need not be cardinals.

We use the same displayed set formula for every subset, so that
monotonicity and finite-union identities can be stated without
unnecessary domain restrictions. The comparison of stationary
sets introduced below explicitly requires its two arguments to
be stationary. In particular a trace need not be stationary,
and statements comparing a set with its trace require that
additional domain condition.

## Exercise 8.11: the elementary trace laws

**Statement.** Show that:

1. $S\subseteq T$ implies
   $\operatorname{Tr}(S)\subseteq\operatorname{Tr}(T)$;
2. $\operatorname{Tr}(S\cup T)=
   \operatorname{Tr}(S)\cup\operatorname{Tr}(T)$;
3. $\operatorname{Tr}(\operatorname{Tr}(S))
   \subseteq\operatorname{Tr}(S)$;
4. sets equal modulo the nonstationary ideal have traces equal
   modulo that ideal.

<details class="proof" markdown="1">
<summary>Solution</summary>

The first law is upward preservation of local stationarity.
For the second, if both local parts are nonstationary, two
avoiding clubs have a club intersection avoiding their union.
Thus a finite union can be stationary only if one part is.

For the third law, suppose trace points are stationary below
$\alpha$. Given a club $C$ there, choose a trace point $\beta$
which is also a limit point of $C$. The restricted set
$C\cap\beta$ is club in $\beta$, and stationarity of
$S\cap\beta$ provides a point of $S\cap C\cap\alpha$.

For the fourth law, choose a club on which the two original
sets agree. At each limit point of that club, its restriction
is a club in the smaller ordinal. Intersecting local stationary
sets with this restricted club shows that the two traces agree
there. Their disagreement is therefore avoided by a club.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, cofinality qualification in Definition 8.17, p.99.
**Statement:** An ordinal whose totalized cofinality is nonzero is a positive limit ordinal.
**Proof:** A nonzero successful cofinality definition supplies a strictly increasing cofinal sequence of nonzero limit length; its target is a positive limit supremum.
**Formalization:** Verifies the domain conditions needed when extracting uncountable-cofinality points from the displayed trace formula. -/
theorem positive_limit_of_cofinality_ne_empty {a : V} (ha : IsOrdinal a)
    (hcf : cofinality a ≠ empty) : IsLimitOrdinal a ∧ a ≠ empty := by
  classical
  unfold cofinality at hcf
  split at hcf
  · rename_i hex
    obtain ⟨f, hf⟩ := (Classical.choose_spec hex).1
    have hlim : IsLimitOrdinal (sequenceSup f) := sequenceSup_limit_of_terms_below hf.1.1.1
      (fun i hi => ha.mem (function_value_mem hf.1.1 (hf.1.1.2.1 ▸ hi)))
      (fun i hi => hf.1.2.symm ▸ function_value_mem hf.1.1 (hf.1.1.2.1 ▸ hi))
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hf.2.2.1
    exact ⟨hf.1.2 ▸ hlim, ne_empty_of_mem (function_value_mem hf.1.1 hi)⟩
  · exact (hcf rfl).elim

/-- **Source:** Jech, Chapter 8, Definition 8.17, p.99.
**Definition:** The trace consists of positions of uncountable cofinality where the earlier part of the given set is stationary.
**Rationale:** Records reflection of stationarity into smaller ambient ordinals.
**Formalization:** The same formula is defined for every input set; later source comparison theorems explicitly impose stationarity of their arguments. -/
noncomputable def stationaryTrace (k S : V) : V :=
  sep k (fun a => (omega : V) ∈ˢ cofinality a ∧ IsStationary a (inter S a))

/-- **Source:** Jech, Chapter 8, membership in the trace, Definition 8.17, p.99.
**Statement:** Trace membership is the ambient bound, uncountable cofinality, and local stationarity.
**Proof:** Expand Separation.
**Formalization:** Keeps the source's exact uncountable-cofinality test. -/
theorem mem_stationaryTrace {k S a : V} :
    a ∈ˢ stationaryTrace k S ↔ a ∈ˢ k ∧ (omega : V) ∈ˢ cofinality a ∧
      IsStationary a (inter S a) := mem_sep

/-- **Source:** Jech, Chapter 8, boundedness of the trace carrier, p.99.
**Statement:** Every trace is a subset of its stated ambient ordinal.
**Proof:** Retain the bound from Separation.
**Formalization:** Makes no unstated stationarity claim about the trace itself. -/
theorem stationaryTrace_subset (k S : V) : stationaryTrace k S ⊆ˢ k := sep_subset

/-- **Source:** Jech, Chapter 8, Exercise 8.11(i), p.104.
**Statement:** Trace is monotone in its input set.
**Proof:** Each local intersection inclusion preserves local stationarity.
**Formalization:** Holds without regularity or Choice, since the same local ambient ordinal is retained. -/
theorem stationaryTrace_mono {k S T : V} (hST : S ⊆ˢ T) :
    stationaryTrace k S ⊆ˢ stationaryTrace k T := by
  intro a ha
  have hd := mem_stationaryTrace.mp ha
  refine mem_stationaryTrace.mpr ⟨hd.1, hd.2.1, hd.2.2.mono ?_ (inter_subset_right T a)⟩
  intro x hx
  exact mem_inter.mpr ⟨hST x (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩

/-- **Source:** Jech, Chapter 8, finite-union stationarity used in Exercise 8.11(ii), p.104.
**Statement:** In an ordinal of uncountable cofinality a union of two carrier subsets is stationary exactly when at least one is stationary.
**Proof:** Two avoiding clubs have club intersection; the converse is upward preservation of stationarity.
**Formalization:** Uses the general-ordinal club theorem and does not assume a set Choice principle. -/
theorem stationary_binUnion_iff_ordinal {a S T : V} (ha : IsLimitOrdinal a) (han : a ≠ empty)
    (hu : (omega : V) ∈ˢ cofinality a) (hS : S ⊆ˢ a) (hT : T ⊆ˢ a) :
    IsStationary a (binUnion S T) ↔ IsStationary a S ∨ IsStationary a T := by
  classical
  constructor
  · intro h
    by_cases hs : IsStationary a S
    · exact Or.inl hs
    apply Or.inr
    apply Classical.byContradiction
    intro ht
    obtain ⟨C, hC, hCS⟩ := (nonstationary_iff_avoidingClub hS).mp hs
    obtain ⟨D, hD, hDT⟩ := (nonstationary_iff_avoidingClub hT).mp ht
    obtain ⟨x, hx, hxi⟩ := h.meets _ (hC.inter_ordinal hD ha han hu)
    rcases mem_binUnion.mp hx with hxS | hxT
    · exact hCS x hxS (mem_inter.mp hxi).1
    · exact hDT x hxT (mem_inter.mp hxi).2
  · intro h
    have hU : binUnion S T ⊆ˢ a := fun x hx => (mem_binUnion.mp hx).elim (hS x) (hT x)
    exact h.elim (fun hs => hs.mono (subset_binUnion_left S T) hU)
      (fun ht => ht.mono (subset_binUnion_right S T) hU)

/-- **Source:** Jech, Chapter 8, Exercise 8.11(ii), p.104.
**Statement:** Trace preserves binary unions exactly.
**Proof:** Intersect the union with each candidate reflection ordinal and apply the finite-union stationarity criterion there.
**Formalization:** The uncountable-cofinality clause proves the local positive-limit hypotheses before the criterion is used. -/
theorem stationaryTrace_binUnion {k S T : V} (hk : IsOrdinal k) :
    stationaryTrace k (binUnion S T) = binUnion (stationaryTrace k S) (stationaryTrace k T) := by
  apply ext
  intro a
  constructor
  · intro ha
    have hd := mem_stationaryTrace.mp ha
    have hapos := positive_limit_of_cofinality_ne_empty (hk.mem hd.1) (ne_empty_of_mem hd.2.1)
    have he : inter (binUnion S T) a = binUnion (inter S a) (inter T a) := by
      apply ext
      intro x
      rw [mem_inter, mem_binUnion, mem_binUnion, mem_inter, mem_inter]
      exact ⟨fun h => h.1.elim (fun hs => Or.inl ⟨hs, h.2⟩) (fun ht => Or.inr ⟨ht, h.2⟩),
        fun h => h.elim (fun hs => ⟨Or.inl hs.1, hs.2⟩) (fun ht => ⟨Or.inr ht.1, ht.2⟩)⟩
    have hlocal := (stationary_binUnion_iff_ordinal hapos.1 hapos.2 hd.2.1
      (inter_subset_right S a) (inter_subset_right T a)).mp (he ▸ hd.2.2)
    exact mem_binUnion.mpr (hlocal.elim
      (fun hs => Or.inl (mem_stationaryTrace.mpr ⟨hd.1, hd.2.1, hs⟩))
      (fun ht => Or.inr (mem_stationaryTrace.mpr ⟨hd.1, hd.2.1, ht⟩)))
  · intro ha
    exact (mem_binUnion.mp ha).elim
      (fun hs => stationaryTrace_mono (subset_binUnion_left S T) a hs)
      (fun ht => stationaryTrace_mono (subset_binUnion_right S T) a ht)

/-- **Source:** Jech, Chapter 8, Exercise 8.11(iii), p.104.
**Statement:** Taking trace twice produces a subset of the first trace.
**Proof:** A club below a double-trace point has a club of limit points; choose one that reflects the original set and then meet the restricted club there.
**Formalization:** Uses local stationarity at arbitrary ordinals of uncountable cofinality, not only at regular cardinals. -/
theorem stationaryTrace_trace_subset {k S : V} (hk : IsOrdinal k) :
    stationaryTrace k (stationaryTrace k S) ⊆ˢ stationaryTrace k S := by
  intro a ha
  have hd := mem_stationaryTrace.mp ha
  have hapos := positive_limit_of_cofinality_ne_empty (hk.mem hd.1) (ne_empty_of_mem hd.2.1)
  refine mem_stationaryTrace.mpr ⟨hd.1, hd.2.1, inter_subset_right S a, ?_⟩
  intro C hC
  have hL := limitPoints_isClub_ordinal hapos.1 hapos.2 hd.2.1 hC.unbounded
  obtain ⟨b, hb, hbL⟩ := hd.2.2.meets _ hL
  have hbT := mem_stationaryTrace.mp (mem_inter.mp hb).1
  have hba := (mem_inter.mp hb).2
  have hCB := hC.toIsClosedIn.club_below_limitPoint hapos.1.1 hba (mem_limitPoints.mp hbL).2
  obtain ⟨x, hxS, hxC⟩ := hbT.2.2.meets _ hCB
  exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hxS).1,
    hapos.1.1.transitive b x hba (mem_inter.mp hxS).2⟩, (mem_inter.mp hxC).1⟩

/-- **Source:** Jech, Chapter 8, stationarity modulo a club, pp.99–100.
**Statement:** Carrier subsets agreeing on a club have the same stationarity status in an ordinal of uncountable cofinality.
**Proof:** Intersect a stationary set with the agreement club and include the resulting stationary subset in the other set.
**Formalization:** The agreement premise is pointwise membership equivalence on the actual club. -/
theorem stationary_iff_of_agree_on_club {a S T C : V} (ha : IsLimitOrdinal a) (han : a ≠ empty)
    (hu : (omega : V) ∈ˢ cofinality a) (hS : S ⊆ˢ a) (hT : T ⊆ˢ a)
    (hC : IsClub a C) (he : ∀ x, x ∈ˢ C → (x ∈ˢ S ↔ x ∈ˢ T)) :
    IsStationary a S ↔ IsStationary a T := by
  constructor
  · intro hs
    apply (hs.inter_club_ordinal hC ha han hu).mono ?_ hT
    intro x hx
    exact (he x (mem_inter.mp hx).2).mp (mem_inter.mp hx).1
  · intro ht
    apply (ht.inter_club_ordinal hC ha han hu).mono ?_ hS
    intro x hx
    exact (he x (mem_inter.mp hx).2).mpr (mem_inter.mp hx).1

/-- **Source:** Jech, Chapter 8, trace agreement used in Exercise 8.11(iv), p.104.
**Statement:** If two sets agree on a closed set, their traces agree at its internal limit points.
**Proof:** Restrict the agreement club below the candidate point and compare local stationarity on that club.
**Formalization:** Only trace points invoke uncountable local cofinality, so the equivalence handles nontrace points as well. -/
theorem stationaryTrace_agree_on_limitPoints {k S T C a : V} (hk : IsOrdinal k)
    (hC : IsClosedIn k C) (he : ∀ x, x ∈ˢ C → (x ∈ˢ S ↔ x ∈ˢ T))
    (ha : a ∈ˢ limitPoints k C) :
    a ∈ˢ stationaryTrace k S ↔ a ∈ˢ stationaryTrace k T := by
  have hd := mem_limitPoints.mp ha
  have hCa := hC.club_below_limitPoint hk hd.1 hd.2
  have hlocal : ∀ hu : (omega : V) ∈ˢ cofinality a,
      IsStationary a (inter S a) ↔ IsStationary a (inter T a) := by
    intro hu
    apply stationary_iff_of_agree_on_club hd.2.1 hd.2.2.1 hu
      (inter_subset_right S a) (inter_subset_right T a) hCa
    intro x hx
    rw [mem_inter, mem_inter]
    exact ⟨fun h => ⟨(he x (mem_inter.mp hx).1).mp h.1, h.2⟩,
      fun h => ⟨(he x (mem_inter.mp hx).1).mpr h.1, h.2⟩⟩
  constructor
  · intro h
    have hs := mem_stationaryTrace.mp h
    exact mem_stationaryTrace.mpr ⟨hd.1, hs.2.1, (hlocal hs.2.1).mp hs.2.2⟩
  · intro h
    have ht := mem_stationaryTrace.mp h
    exact mem_stationaryTrace.mpr ⟨hd.1, ht.2.1, (hlocal ht.2.1).mpr ht.2.2⟩

/-- **Source:** Jech, Chapter 8, Exercise 8.11(iv), p.104.
**Statement:** A nonstationary symmetric difference of two sets gives a nonstationary symmetric difference of their traces.
**Proof:** Choose an avoiding club for the original disagreement; the traces agree on its club of limit points.
**Formalization:** Uses actual symmetric differences and membership in the existing nonstationary ideal carrier. -/
theorem stationaryTrace_congr_mod_nonstationary {k S T : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k)
    (he : binUnion (diff S T) (diff T S) ∈ˢ nonstationaryIdeal k) :
    binUnion (diff (stationaryTrace k S) (stationaryTrace k T))
      (diff (stationaryTrace k T) (stationaryTrace k S)) ∈ˢ nonstationaryIdeal k := by
  classical
  have hed := mem_nonstationaryIdeal.mp he
  obtain ⟨C, hC, hav⟩ := (nonstationary_iff_avoidingClub hed.1).mp hed.2
  have hagree : ∀ x, x ∈ˢ C → (x ∈ˢ S ↔ x ∈ˢ T) := by
    intro x hx
    constructor
    · intro hxS
      exact Classical.byContradiction (fun hn => hav x (mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hxS, hn⟩))) hx)
    · intro hxT
      exact Classical.byContradiction (fun hn => hav x (mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hxT, hn⟩))) hx)
  have hL := isClub_limitPoints hk hu hC.unbounded
  have hsub : binUnion (diff (stationaryTrace k S) (stationaryTrace k T))
      (diff (stationaryTrace k T) (stationaryTrace k S)) ⊆ˢ k := by
    intro x hx
    exact (mem_binUnion.mp hx).elim
      (fun h => (mem_stationaryTrace.mp (mem_diff.mp h).1).1)
      (fun h => (mem_stationaryTrace.mp (mem_diff.mp h).1).1)
  refine mem_nonstationaryIdeal.mpr ⟨hsub, (nonstationary_iff_avoidingClub hsub).mpr ⟨_, hL, ?_⟩⟩
  intro x hx hxL
  have heq := stationaryTrace_agree_on_limitPoints hk.1.ordinal hC.toIsClosedIn hagree hxL
  exact (mem_binUnion.mp hx).elim
    (fun h => (mem_diff.mp h).2 (heq.mp (mem_diff.mp h).1))
    (fun h => (mem_diff.mp h).2 (heq.mpr (mem_diff.mp h).1))

/-- **Source:** Jech, Chapter 8, Exercise 8.11(i)–(iv), p.104.
**Statement:** Trace is monotone, preserves binary unions, contracts its second iterate, and respects equality modulo the nonstationary ideal.
**Proof:** Combine the four exact trace laws just proved.
**Formalization:** This source-facing statement includes the actual set equality and ideal-membership predicates. -/
theorem exercise_8_11 {k S T : V} (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    (S ⊆ˢ T → stationaryTrace k S ⊆ˢ stationaryTrace k T) ∧
    stationaryTrace k (binUnion S T) = binUnion (stationaryTrace k S) (stationaryTrace k T) ∧
    stationaryTrace k (stationaryTrace k S) ⊆ˢ stationaryTrace k S ∧
    (binUnion (diff S T) (diff T S) ∈ˢ nonstationaryIdeal k →
      binUnion (diff (stationaryTrace k S) (stationaryTrace k T))
        (diff (stationaryTrace k T) (stationaryTrace k S)) ∈ˢ nonstationaryIdeal k) :=
  ⟨stationaryTrace_mono, stationaryTrace_binUnion hk.1.ordinal,
    stationaryTrace_trace_subset hk.1.ordinal, stationaryTrace_congr_mod_nonstationary hk hu⟩

end Jech.Chapter08
