import Jech.Chapter07.BooleanUltrafilters
import Jech.Chapter07.BooleanSubalgebras

/-!
# Two ultrafilters with the same restriction

## Exercise 7.24

**Statement.** Let $A$ be a subalgebra of a Boolean algebra
$B$, and let $u\in B\setminus A$. Prove that there are
ultrafilters $F$ and $G$ on $B$ such that $u\in F$,
$u\notin G$, and $F\cap A=G\cap A$.

The essential step is to find an ultrafilter on $A$ that is
compatible with both $u$ and $-u$. An old element entirely
below one of those two alternatives would prevent that
compatibility. Collect the old elements built from these
obstructions into the ideal

$$I=\{a+b:a,b\in A,\ a\le u,\ b\le-u\}.$$

This is a proper ideal of $A$. Its properness expresses
exactly that $u$ is absent from $A$: if $a+b=1$ with the
displayed bounds, meeting that equality with $u$ would give
$u=a\in A$.

<details class="proof" markdown="1">
<summary>Solution of Exercise 7.24</summary>

The displayed family contains zero and is closed under joins
by regrouping the two halves. If $x=a+b$ belongs to it and
$y\le x$ lies in $A$, then
$y=(y\cdot a)+(y\cdot b)$ is another such decomposition.
Thus it is downward closed as well, and the preceding
argument excludes one.

Extend this ideal to a prime ideal $J$ of $A$, using the
explicit Axiom of Choice. Its complementary ultrafilter $H$
on $A$ contains no element below $u$ and none below $-u$:
such an element would belong to $I\subseteq J$, while its
complement also belongs to $J$ by membership in $H$.

Lift $H$ to its upward closure in $B$. This remains a proper
filter and contains neither $u$ nor $-u$. Adjoining either
alternative therefore has the finite intersection property.
Extend the two resulting proper generated filters to
ultrafilters $F$ and $G$, choosing $u$ for the first and $-u$
for the second.

Both extend $H$. Their restrictions to $A$ equal $H$,
because an ultrafilter on $A$ already decides each old element
against its complement. Consequently their restrictions
agree, while the first contains $u$ and the second excludes
it. Every ideal, lifted filter, generated filter and
ultrafilter in this argument is an actual internal set.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {A B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, obstruction ideal for Exercise 7.24, p.88.
**Definition:** Old elements expressible as a join of an old part below u and an old part below its complement.
**Rationale:** These are the finite obstructions to an old ultrafilter being compatible with both alternatives.
**Formalization:** The family is separated from the actual subalgebra carrier. -/
noncomputable def booleanSplitIdeal (_hB : IsBooleanAlgebraOn B zero one join meet neg) (A u : V) : V :=
  sep A (fun x => ∃ a, a ∈ˢ A ∧ ∃ b, b ∈ˢ A ∧ BooleanLE zero meet neg a u ∧
    BooleanLE zero meet neg b (neg u) ∧ x = join a b)

/-- **Source:** Jech, Chapter 7, the first half of the obstruction ideal, Exercise 7.24, p.88.
**Statement:** Every subalgebra element below u belongs to the split ideal.
**Proof:** Use that element and zero as the two summands.
**Formalization:** Keeps both summands inside the original subalgebra. -/
theorem mem_booleanSplitIdeal_left (hA : IsBooleanSubalgebra A B zero one join meet neg)
    {u x : V} (hu : u ∈ˢ B) (hx : x ∈ˢ A) (hxu : BooleanLE zero meet neg x u) :
    x ∈ˢ booleanSplitIdeal hB A u :=
  mem_sep.mpr ⟨hx, x, hx, zero, hA.zero_mem, hxu, hB.zero_le (hB.neg_closed hu),
    (hB.join_zero (hA.subset x hx)).symm⟩

/-- **Source:** Jech, Chapter 7, the complementary half of the obstruction ideal, Exercise 7.24, p.88.
**Statement:** Every subalgebra element below the complement of u belongs to the split ideal.
**Proof:** Use zero and that element as the two summands.
**Formalization:** Uses the actual ambient complement and the inherited subalgebra zero. -/
theorem mem_booleanSplitIdeal_right (hA : IsBooleanSubalgebra A B zero one join meet neg)
    {u x : V} (hu : u ∈ˢ B) (hx : x ∈ˢ A) (hxu : BooleanLE zero meet neg x (neg u)) :
    x ∈ˢ booleanSplitIdeal hB A u :=
  mem_sep.mpr ⟨hx, zero, hA.zero_mem, x, hx, hB.zero_le hu, hxu,
    (hB.zero_join (hA.subset x hx)).symm⟩

/-- **Source:** Jech, Chapter 7, proper obstruction ideal in Exercise 7.24, p.88.
**Statement:** If u is outside the subalgebra, the split family is a proper Boolean ideal of the subalgebra.
**Proof:** Regroup joins, meet a smaller old element with both pieces for downward closure, and meet a proposed unit decomposition with u to contradict its absence.
**Formalization:** Verifies all ideal axioms for the actual separated family. -/
theorem booleanSplitIdeal_isIdeal (hA : IsBooleanSubalgebra A B zero one join meet neg)
    {u : V} (hu : u ∈ˢ B) (hout : ¬ u ∈ˢ A) :
    IsBooleanIdeal (hA.booleanAlgebra hB) (booleanSplitIdeal hB A u) := by
  refine ⟨sep_subset, mem_booleanSplitIdeal_left hA hu hA.zero_mem (hB.zero_le hu), ?_, ?_, ?_⟩
  · intro h
    obtain ⟨_, a, ha, b, hb, hau, hbnu, he⟩ := mem_sep.mp h
    have haB := hA.subset a ha
    have hbB := hA.subset b hb
    have hua : meet u a = a := by
      rw [hB.meet_comm hu haB]
      exact (hB.le_iff_meet_eq haB hu).mp hau
    have hub : meet u b = zero := by
      rw [hB.meet_comm hu hbB]
      exact (hB.disjoint_iff_le_neg hbB hu).mpr hbnu
    have hh := congrArg (meet u) he
    rw [hB.meet_one hu, hB.meet_join_distrib hu haB hbB, hua, hub, hB.join_zero haB] at hh
    exact hout (hh.symm ▸ ha)
  · intro x y hx hy
    obtain ⟨hxA, a, ha, b, hb, hau, hbnu, hx⟩ := mem_sep.mp hx
    obtain ⟨hyA, c, hc, d, hd, hcu, hdnu, hy⟩ := mem_sep.mp hy
    have haB := hA.subset a ha
    have hbB := hA.subset b hb
    have hcB := hA.subset c hc
    have hdB := hA.subset d hd
    refine mem_sep.mpr ⟨hA.join_closed hxA hyA, join a c, hA.join_closed ha hc,
      join b d, hA.join_closed hb hd, hB.join_le haB hcB hu hau hcu,
      hB.join_le hbB hdB (hB.neg_closed hu) hbnu hdnu, ?_⟩
    rw [hx, hy, hB.join_assoc haB hbB (hB.join_closed hcB hdB),
      ← hB.join_assoc hbB hcB hdB, hB.join_comm hbB hcB,
      hB.join_assoc hcB hbB hdB, ← hB.join_assoc haB hcB (hB.join_closed hbB hdB)]
  · intro x y hx hy hyx
    obtain ⟨hxA, a, ha, b, hb, hau, hbnu, he⟩ := mem_sep.mp hx
    have hxB := hA.subset x hxA
    have hyB := hA.subset y hy
    have haB := hA.subset a ha
    have hbB := hA.subset b hb
    refine mem_sep.mpr ⟨hy, meet y a, hA.meet_closed hy ha, meet y b, hA.meet_closed hy hb,
      hB.le_trans (hB.meet_closed hyB haB) haB hu (hB.meet_le_right hyB haB) hau,
      hB.le_trans (hB.meet_closed hyB hbB) hbB (hB.neg_closed hu) (hB.meet_le_right hyB hbB) hbnu, ?_⟩
    have hh := (hB.le_iff_meet_eq hyB hxB).mp hyx
    rw [he, hB.meet_join_distrib hyB haB hbB] at hh
    exact hh.symm

/-- **Source:** Jech, Chapter 7, lifting an old filter in Exercise 7.24, p.88.
**Definition:** Ambient carrier elements above some member of the supplied filter family.
**Rationale:** Extends an old subalgebra filter to its upward closure in the whole algebra.
**Formalization:** Uses a separated ambient subset and retains the actual old witness. -/
noncomputable def booleanFilterLift (_hB : IsBooleanAlgebraOn B zero one join meet neg) (F : V) : V :=
  sep B (fun x => ∃ a, a ∈ˢ F ∧ BooleanLE zero meet neg a x)

/-- **Source:** Jech, Chapter 7, properness of the lifted filter, Exercise 7.24, p.88.
**Statement:** The upward closure of a subalgebra filter is a proper ambient Boolean filter and contains the old filter.
**Proof:** A zero upper bound would force an old filter member to be zero; old meets witness ambient meet closure, and order transitivity gives upward closure.
**Formalization:** Verifies every filter axiom for the actual lift without invoking Choice. -/
theorem booleanFilterLift_isFilter (hA : IsBooleanSubalgebra A B zero one join meet neg) {F : V}
    (hF : IsBooleanFilter (hA.booleanAlgebra hB) F) :
    IsBooleanFilter hB (booleanFilterLift hB F) ∧ F ⊆ˢ booleanFilterLift hB F := by
  have hFB : F ⊆ˢ B := Subset.trans hF.subset hA.subset
  refine ⟨⟨sep_subset, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact mem_sep.mpr ⟨hB.one_mem, one, hF.one_mem, hB.le_refl hB.one_mem⟩
  · intro hz
    obtain ⟨_, a, ha, hle⟩ := mem_sep.mp hz
    exact hF.zero_not_mem ((hB.le_zero_iff (hFB a ha)).mp hle ▸ ha)
  · intro x y hx hy
    obtain ⟨hxB, a, ha, hax⟩ := mem_sep.mp hx
    obtain ⟨hyB, b, hb, hby⟩ := mem_sep.mp hy
    have haB := hFB a ha
    have hbB := hFB b hb
    have habB := hB.meet_closed haB hbB
    exact mem_sep.mpr ⟨hB.meet_closed hxB hyB, meet a b, hF.meet_mem ha hb,
      hB.le_meet habB hxB hyB
        (hB.le_trans habB haB hxB (hB.meet_le_left haB hbB) hax)
        (hB.le_trans habB hbB hyB (hB.meet_le_right haB hbB) hby)⟩
  · intro x y hx hy hxy
    obtain ⟨hxB, a, ha, hax⟩ := mem_sep.mp hx
    exact mem_sep.mpr ⟨hy, a, ha, hB.le_trans (hFB a ha) hxB hy hax hxy⟩
  · intro a ha
    exact mem_sep.mpr ⟨hFB a ha, a, ha, hB.le_refl (hFB a ha)⟩

/-- **Source:** Jech, Chapter 7, adjoining a compatible alternative in Exercise 7.24, p.88.
**Statement:** Under AC a proper Boolean filter extends to an ultrafilter containing any carrier element whose complement is absent from the original filter.
**Proof:** The established finite-intersection theorem makes its adjunction generate a proper filter, then the ultrafilter extension theorem applies.
**Formalization:** Constructs the actual generated filter and retains both extension and the requested membership.
**Axiom note:** AC is used only at the ultrafilter-extension step. -/
theorem boolean_ultrafilter_extend_compatible (hAC : AxiomOfChoice V) {F a : V}
    (hF : IsBooleanFilter hB F) (ha : a ∈ˢ B) (hn : ¬ neg a ∈ˢ F) :
    ∃ U, IsBooleanUltrafilter hB U ∧ F ⊆ˢ U ∧ a ∈ˢ U := by
  have hG := hF.adjoin_finiteIntersectionProperty ha hn
  obtain ⟨U, hU, hGU⟩ := boolean_ultrafilter_extension hAC (generatedBooleanFilter_isFilter hG)
  have hcontains := generatedBooleanFilter_contains (hB := hB) hG.1
  exact ⟨U, hU, fun x hx => hGU x (hcontains x (mem_binUnion.mpr (Or.inl hx))),
    hGU a (hcontains a (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))))⟩

/-- **Source:** Jech, Chapter 7, ultrafilter restrictions in Exercise 7.24, p.88.
**Statement:** An ambient ultrafilter extending an ultrafilter of a subalgebra has exactly that old ultrafilter as its restriction.
**Proof:** A new old-element membership outside the old ultrafilter would conflict with the old complement decision.
**Formalization:** Concludes equality with the actual intersection carrier. -/
theorem booleanUltrafilter_restriction_eq (hA : IsBooleanSubalgebra A B zero one join meet neg)
    {F U : V} (hF : IsBooleanUltrafilter (hA.booleanAlgebra hB) F)
    (hU : IsBooleanUltrafilter hB U) (hFU : F ⊆ˢ U) : inter U A = F := by
  apply ext
  intro a
  constructor
  · intro ha
    have hh := mem_inter.mp ha
    apply Classical.byContradiction
    intro hn
    have hneg := hFU _ ((hF.not_mem_iff_neg hh.2).mp hn)
    exact hU.toIsBooleanFilter.neg_not_mem hh.1 hneg
  · intro ha
    exact mem_inter.mpr ⟨hFU a ha, hF.subset a ha⟩

/-- **Source:** Jech, Chapter 7, Exercise 7.24, p.88.
**Statement:** An element outside a subalgebra is separated by two ambient ultrafilters with identical restriction to the subalgebra.
**Proof:** Extend the proper split ideal to a prime ideal on the subalgebra, lift its dual ultrafilter, adjoin the two complementary alternatives separately, and compare restrictions.
**Formalization:** Produces the actual ultrafilter sets, both memberships, and exact equality of their intersections with the original subalgebra.
**Axiom note:** AC is explicit in prime-ideal and ultrafilter extensions. -/
theorem exercise_7_24 (hAC : AxiomOfChoice V) (hA : IsBooleanSubalgebra A B zero one join meet neg)
    {u : V} (hu : u ∈ˢ B) (hout : ¬ u ∈ˢ A) :
    ∃ F G, IsBooleanUltrafilter hB F ∧ IsBooleanUltrafilter hB G ∧ u ∈ˢ F ∧
      ¬ u ∈ˢ G ∧ inter F A = inter G A := by
  obtain ⟨J, hJ, hIJ⟩ := prime_ideal_theorem hAC (booleanSplitIdeal_isIdeal (hB := hB) hA hu hout)
  let H := booleanDual A neg J
  have hH : IsBooleanUltrafilter (hA.booleanAlgebra hB) H := hJ.dual
  have hLift := booleanFilterLift_isFilter (hB := hB) hA hH.toIsBooleanFilter
  have hnot : ¬ u ∈ˢ booleanFilterLift hB H ∧ ¬ neg u ∈ˢ booleanFilterLift hB H := by
    constructor
    · intro h
      obtain ⟨_, a, ha, hau⟩ := mem_sep.mp h
      have haJ := hIJ a (mem_booleanSplitIdeal_left hA hu (hH.subset a ha) hau)
      exact hJ.toIsBooleanIdeal.neg_not_mem haJ (mem_booleanDual.mp ha).2
    · intro h
      obtain ⟨_, a, ha, hanu⟩ := mem_sep.mp h
      have haJ := hIJ a (mem_booleanSplitIdeal_right hA hu (hH.subset a ha) hanu)
      exact hJ.toIsBooleanIdeal.neg_not_mem haJ (mem_booleanDual.mp ha).2
  obtain ⟨F, hF, hHF, huF⟩ := boolean_ultrafilter_extend_compatible hAC hLift.1 hu hnot.2
  obtain ⟨G, hG, hHG, hnuG⟩ := boolean_ultrafilter_extend_compatible hAC hLift.1 (hB.neg_closed hu)
    (by rw [hB.neg_neg hu]; exact hnot.1)
  refine ⟨F, G, hF, hG, huF, (hG.not_mem_iff_neg hu).mpr hnuG, ?_⟩
  exact (booleanUltrafilter_restriction_eq hA hH hF (Subset.trans hLift.2 hHF)).trans
    (booleanUltrafilter_restriction_eq hA hH hG (Subset.trans hLift.2 hHG)).symm

end Jech.Chapter07
