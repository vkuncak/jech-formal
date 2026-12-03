import Jech.Chapter08.NormalFilters
import Jech.Chapter08.StationaryPartitions
import Jech.Chapter07.CompleteFilterExamples

/-!
# Pressing down for normal ideals

## Exercise 8.8: normality is a positive-set pressing-down property

**Statement.** Let $I$ be a $\kappa$-complete ideal on
regular uncountable $\kappa$. Then $I$ is normal exactly when
every regressive function on an $I$-positive set is constant on
an $I$-positive subset.

A subset is **positive** when it does not belong to the ideal.
For the nonstationary ideal this means stationary, so the forward
direction is the ideal form of Fodor's theorem. Here the fibre
complements are already members of the dual filter; no separate
selection of clubs is necessary.

<details class="proof" markdown="1">
<summary>Solution in both directions</summary>

Assume normality and suppose every constant fibre is small.
Diagonalize the complements of the fibres with labels below
$\kappa$. Every nonzero argument of the regressive map lies
outside this diagonal. The exceptional argument zero, if present,
lies in the single fibre labelled by its value at zero. Thus the
whole positive domain is contained in the union of two ideal
members, a contradiction. This treatment allows the otherwise
unconstrained value at zero to lie outside $\kappa$.

Conversely, take a sequence of dual-filter members and suppose
its diagonal is not large. Its complement is positive. At each
point of that complement, select the least earlier coordinate
whose membership test failed. This gives a regressive internal
function. A positive constant fibre at coordinate $i$ is then
contained in the small complement of the $i$-th filter member,
again a contradiction.

The equivalence actually uses only the proper ideal axioms and
the ordinal carrier. The source's completeness assumption is
retained in its final specialization below, while the reusable
lemmas record this stronger scope.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, positive sets in Exercise 8.8, p.104.
**Definition:** An ideal-positive set is a carrier subset which is not an ideal member.
**Rationale:** Generalizes stationarity as nonsmallness for the nonstationary ideal.
**Formalization:** The subset condition is explicit and independent of ideal membership. -/
def IsIdealPositive (I k S : V) : Prop := S ⊆ˢ k ∧ ¬ S ∈ˢ I

/-- **Source:** Jech, Chapter 8, positive subsets in Exercise 8.8, p.104.
**Statement:** A carrier superset of a positive set remains positive.
**Proof:** If the larger set were in the ideal, downward closure would put its positive subset there as well.
**Formalization:** Uses only proper ideal downward closure. -/
theorem IsIdealPositive.mono {I k S T : V} (hS : IsIdealPositive I k S)
    (hI : IsIdealOn I k) (hST : S ⊆ˢ T) (hT : T ⊆ˢ k) : IsIdealPositive I k T :=
  ⟨hT, fun h => hS.2 (hI.downwards h hST)⟩

/-- **Source:** Jech, Chapter 8, positive-set pressing-down property in Exercise 8.8, p.104.
**Definition:** The ideal pressing-down property requires a positive constant subset for every regressive map on a positive domain.
**Rationale:** States the source's property without choosing a particular fibre representation.
**Formalization:** The constant subset, graph, and value are all internal sets. -/
def HasPositivePressingDown (I k : V) : Prop :=
  ∀ S, IsIdealPositive I k S → ∀ f, IsRegressiveOn f S →
    ∃ T, T ⊆ˢ S ∧ IsIdealPositive I k T ∧ ∃ g, ∀ a, a ∈ˢ T → value f a = g

/-- **Source:** Jech, Chapter 8, forward direction of Exercise 8.8, p.104.
**Statement:** A regressive function on a positive set for a normal ideal has a positive constant fibre.
**Proof:** If every fibre were small, the domain would be covered by the small complement of a diagonal and the small fibre containing zero.
**Formalization:** The exceptional zero value is allowed outside the carrier; it is handled by its own actual fibre, so no unjustified value bound is imposed. -/
theorem IsNormalIdealOn.positive_fibre {I k S f : V} (hI : IsNormalIdealOn I k)
    (hk : IsOrdinal k) (hS : IsIdealPositive I k S) (hf : IsRegressiveOn f S) :
    ∃ g, IsIdealPositive I k (stationaryFiber f S g) := by
  classical
  apply Classical.byContradiction
  intro hn
  have hall : ∀ g, stationaryFiber f S g ∈ˢ I := by
    intro g
    apply Classical.byContradiction
    intro hg
    exact hn ⟨g, Subset.trans sep_subset hS.1, hg⟩
  let t := graph k (fun g => diff k (stationaryFiber f S g))
  have ht : IsFunctionFrom t k (dualFamily k I) := by
    apply graph_isFunctionFrom
    intro g _
    refine mem_dualFamily.mpr ⟨sep_subset, ?_⟩
    have hsub : stationaryFiber f S g ⊆ˢ k := Subset.trans sep_subset hS.1
    rw [relativeComplement_involution hsub]
    exact hall g
  have hD := (mem_dualFamily.mp (hI.normal_dual.diagonal_mem ht)).2
  apply hS.2
  apply hI.downwards (hI.union_mem hD (hall (value f empty)))
  intro a ha
  by_cases he : a = empty
  · exact mem_binUnion.mpr (Or.inr (mem_stationaryFiber.mpr ⟨ha, he ▸ rfl⟩))
  · apply mem_binUnion.mpr
    apply Or.inl
    refine mem_diff.mpr ⟨hS.1 a ha, ?_⟩
    intro hd
    have hfa := hf.2.2.2 a ha he
    have hfak := hk.transitive _ _ (hS.1 a ha) hfa
    have hh := (mem_diagonalInter.mp hd).2 (value f a) hfa
    rw [show value t (value f a) = diff k (stationaryFiber f S (value f a)) from
      value_graph_on k _ hfak] at hh
    exact (mem_diff.mp hh).2 (mem_stationaryFiber.mpr ⟨ha, rfl⟩)

/-- **Source:** Jech, Chapter 8, forward direction of Exercise 8.8, p.104.
**Statement:** A normal ideal has the positive-set pressing-down property.
**Proof:** Use the positive fibre itself as the constant positive subset.
**Formalization:** The fibre's inclusion and constant value are supplied by its exact membership theorem. -/
theorem IsNormalIdealOn.pressingDown {I k : V} (hI : IsNormalIdealOn I k)
    (hk : IsOrdinal k) : HasPositivePressingDown I k := by
  intro S hS f hf
  obtain ⟨g, hg⟩ := hI.positive_fibre hk hS hf
  exact ⟨stationaryFiber f S g, sep_subset, hg, g,
    fun a ha => (mem_stationaryFiber.mp ha).2⟩

/-- **Source:** Jech, Chapter 8, fibre form of the property in Exercise 8.8, p.104.
**Statement:** Positive-set pressing down implies the existence of a positive constant fibre.
**Proof:** The supplied constant positive subset lies inside its full fibre; positivity passes upward.
**Formalization:** This bridges the source's constant-subset wording to the exact fibre formulation. -/
theorem HasPositivePressingDown.positive_fibre {I k S f : V}
    (hpress : HasPositivePressingDown I k) (hI : IsIdealOn I k)
    (hS : IsIdealPositive I k S) (hf : IsRegressiveOn f S) :
    ∃ g, IsIdealPositive I k (stationaryFiber f S g) := by
  obtain ⟨T, hTS, hT, g, hc⟩ := hpress S hS f hf
  exact ⟨g, hT.mono hI (fun a ha => mem_stationaryFiber.mpr ⟨hTS a ha, hc a ha⟩)
    (Subset.trans sep_subset hS.1)⟩

/-- **Source:** Jech, Chapter 8, converse direction of Exercise 8.8, p.104.
**Statement:** A proper ideal on an ordinal with positive-set pressing down is normal.
**Proof:** On a positive complement of a failed diagonal choose the least failing earlier coordinate. Its positive constant fibre lies in one ideal member, a contradiction.
**Formalization:** The least-coordinate graph gives a canonical regressive witness without any simultaneous Choice premise. -/
theorem normalIdeal_of_pressingDown {I k : V} (hI : IsIdealOn I k)
    (hk : IsOrdinal k) (hpress : HasPositivePressingDown I k) : IsNormalIdealOn I k := by
  classical
  refine ⟨hI, ⟨hI.dual, ?_⟩⟩
  intro s hs
  apply mem_dualFamily.mpr
  refine ⟨sep_subset, ?_⟩
  let D := diff k (diagonalInter k s)
  apply Classical.byContradiction
  intro hn
  have hD : IsIdealPositive I k D := ⟨sep_subset, hn⟩
  have hex : ∀ a, a ∈ˢ D → ∃ i, i ∈ˢ a ∧ ¬ a ∈ˢ value s i := by
    intro a ha
    have hh := mem_diff.mp ha
    apply Classical.byContradiction
    intro hnone
    apply hh.2
    refine mem_diagonalInter.mpr ⟨hh.1, ?_⟩
    intro i hi
    apply Classical.byContradiction
    intro hfail
    exact hnone ⟨i, hi, hfail⟩
  let L := fun a => ordinalLeast a (fun i => ¬ a ∈ˢ value s i)
  let f := graph D L
  have hL : ∀ a, a ∈ˢ D → L a ∈ˢ a ∧ ¬ a ∈ˢ value s (L a) := by
    intro a ha
    have hh := ordinalLeast_spec (hk.mem (mem_diff.mp ha).1)
      (fun i => ¬ a ∈ˢ value s i) (hex a ha)
    exact ⟨hh.1, hh.2.1⟩
  have hf : IsRegressiveOn f D := by
    refine ⟨graph_isFunction _ _, dom_graph _ _, ?_, ?_⟩
    · intro a ha
      rw [show value f a = L a from value_graph_on D _ ha]
      exact (hk.mem (mem_diff.mp ha).1).mem (hL a ha).1
    · intro a ha _
      rw [show value f a = L a from value_graph_on D _ ha]
      exact (hL a ha).1
  obtain ⟨g, hg⟩ := hpress.positive_fibre hI hD hf
  have hne : stationaryFiber f D g ≠ empty := fun he => hg.2 (he.symm ▸ hI.empty_mem)
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hne
  have hh := mem_stationaryFiber.mp ha
  have hga := (hL a hh.1).1
  have hv : L a = g := by
    have h := hh.2
    rwa [show value f a = L a from value_graph_on D _ hh.1] at h
  have hgk : g ∈ˢ k := hk.transitive _ _ (mem_diff.mp hh.1).1 (hv ▸ hga)
  have hsmall := (mem_dualFamily.mp (function_value_mem hs hgk)).2
  apply hg.2
  apply hI.downwards hsmall
  intro x hx
  have hxf := mem_stationaryFiber.mp hx
  have hval : L x = g := by
    have h := hxf.2
    rwa [show value f x = L x from value_graph_on D _ hxf.1] at h
  exact mem_diff.mpr ⟨(mem_diff.mp hxf.1).1, hval ▸ (hL x hxf.1).2⟩

/-- **Source:** Jech, Chapter 8, Exercise 8.8, p.104.
**Statement:** A k-complete ideal on a regular uncountable cardinal is normal exactly when every regressive function on a positive set is constant on a positive subset.
**Proof:** Combine the two stronger proper-ideal implications proved above.
**Formalization:** Retains the source's completeness and uncountability hypotheses while recording that this particular equivalence needs neither additional assumption. -/
theorem exercise_8_8 {I k : V} (hk : IsRegularCardinal k) (_hu : (omega : V) ∈ˢ k)
    (hI : IsKappaCompleteIdealOn I k k) :
    IsNormalIdealOn I k ↔ HasPositivePressingDown I k :=
  ⟨fun h => h.pressingDown hk.1.ordinal,
    fun h => normalIdeal_of_pressingDown hI.toIsIdealOn hk.1.ordinal h⟩

/-!
## Exercise 8.9: normal filters on omega are principal

**Statement.** There is no normal nonprincipal filter on
$\omega$.

Here principal has the Chapter 7 meaning: the filter consists of
all subsets containing one fixed nonempty core. The core need
not be a singleton, because the filter need not be an ultrafilter.

<details class="proof" markdown="1">
<summary>Solution</summary>

Let $K$ be the intersection of all filter members. For each
$m\notin K$, choose a filter member omitting $m$; for
$m\in K$ use the whole carrier. At diagonal coordinate $n$
place the selected set for $n+1$. A positive natural number
$n+1$ in the diagonal must therefore belong to $K$.
This is the diagonal form of the book's predecessor-function
hint: the test for $n+1$ is placed at the earlier index $n$.

The diagonal is a filter member contained in $K\cup\{0\}$.
If zero belongs to $K$, this already puts $K$ in the filter.
Otherwise intersect once more with the selected member omitting
zero. Again $K$ belongs to the filter. A filter containing its
whole intersection is principal, as proved in Chapter 7.

</details>
-/

/-- **Source:** Jech, Chapter 8, Exercise 8.9, p.104.
**Statement:** Every normal filter on omega is principal under explicit Choice.
**Proof:** Select a member omitting each point outside the common core, place the test for each successor at its predecessor coordinate, and remove the exceptional zero if needed.
**Formalization:** Uses the exact Chapter 7 principality predicate and an internal selected sequence; the generating core may have more than one element.
**Axiom note:** The displayed Choice argument selects the countable family of omitting filter members. -/
theorem normal_filter_omega_principal (hAC : AxiomOfChoice V) {F : V}
    (hF : IsNormalFilterOn F (omega : V)) : IsPrincipalFilterOn F omega := by
  classical
  let K := familyInter (omega : V) F
  obtain ⟨e, he, hsel⟩ := hAC.select omega F
    (fun m A => m ∈ˢ K ∨ ¬ m ∈ˢ A) (by
      intro m hm
      by_cases hcore : m ∈ˢ K
      · exact ⟨omega, hF.whole_mem, Or.inl hcore⟩
      · have hex : ∃ A, A ∈ˢ F ∧ ¬ m ∈ˢ A := by
          apply Classical.byContradiction
          intro hn
          apply hcore
          refine mem_familyInter.mpr ⟨hm, ?_⟩
          intro A hA
          apply Classical.byContradiction
          intro hma
          exact hn ⟨A, hA, hma⟩
        obtain ⟨A, hA, hma⟩ := hex
        exact ⟨A, hA, Or.inr hma⟩)
  let t := graph (omega : V) (fun n => value e (vsucc n))
  have ht : IsFunctionFrom t omega F := graph_isFunctionFrom
    (fun n hn => function_value_mem he (vsucc_mem_omega hn))
  have hd := hF.diagonal_mem ht
  have hnonzero : ∀ m, m ∈ˢ diagonalInter (omega : V) t → m ≠ empty → m ∈ˢ K := by
    intro m hm hne
    have hmω := (mem_diagonalInter.mp hm).1
    obtain ⟨n, rfl⟩ := mem_omega_iff.mp hmω
    cases n with
    | zero => exact (hne rfl).elim
    | succ n =>
      have hn : vnat n ∈ˢ (omega : V) := vnat_mem_omega n
      have hprev : (vnat n : V) ∈ˢ vnat (n + 1) := self_mem_vsucc (vnat n)
      have hmem := (mem_diagonalInter.mp hm).2 (vnat n) hprev
      rw [show value t (vnat n) = value e (vsucc (vnat n)) from value_graph_on omega _ hn] at hmem
      rcases hsel (vnat (n + 1)) hmω with h | h
      · exact h
      · exact (h hmem).elim
  apply hF.toIsFilterOn.principal_of_intersection_mem
  by_cases hzero : (empty : V) ∈ˢ K
  · apply hF.upwards hd (familyInter_subset omega F)
    intro m hm
    by_cases heq : m = empty
    · exact heq.symm ▸ hzero
    · exact hnonzero m hm heq
  · have hzero_out : ¬ (empty : V) ∈ˢ value e empty := by
      rcases hsel empty empty_mem_omega with h | h
      · exact (hzero h).elim
      · exact h
    apply hF.upwards (hF.inter_mem hd (function_value_mem he empty_mem_omega))
      (familyInter_subset omega F)
    intro m hm
    have hh := mem_inter.mp hm
    apply hnonzero m hh.1
    intro heq
    exact hzero_out (heq ▸ hh.2)

/-- **Source:** Jech, Chapter 8, Exercise 8.9, p.104.
**Statement:** A filter on omega cannot be both normal and nonprincipal.
**Proof:** Normality forces principality by the preceding construction.
**Formalization:** Nonprincipality is the literal negation of the shared principal-filter predicate. -/
theorem exercise_8_9 (hAC : AxiomOfChoice V) {F : V}
    (hF : IsNormalFilterOn F (omega : V)) : ¬ (¬ IsPrincipalFilterOn F omega) :=
  fun hn => hn (normal_filter_omega_principal hAC hF)

/-!
## Exercise 8.10: the singular-cardinal obstruction

**Statement.** If $\kappa$ is singular, there is no normal
proper ideal on $\kappa$ containing every bounded subset.

<details class="proof" markdown="1">
<summary>Solution</summary>

The dual filter would contain all final segments. Let
$\langle c_i:i<\lambda\rangle$ be cofinal in $\kappa$,
where $\lambda=\operatorname{cf}\kappa<\kappa$.
Put the final segment above $c_i$ at coordinate $i<\lambda$,
and use the whole carrier at later coordinates. Normality makes
the diagonal large.

No point $x\geq\lambda$ can belong to that diagonal: it
would exceed every $c_i$, contradicting their cofinality in
$\kappa$. Thus the diagonal is contained in $\lambda$.
Intersecting it with the large final segment above $\lambda$
gives the empty set, contradicting filter properness. This proof
uses one cofinal graph and explicit coordinate formulas, so it
requires no simultaneous Choice.

</details>
-/

/-- **Source:** Jech, Chapter 8, bounded complements in Exercise 8.10, p.104.
**Statement:** A strict ordinal final segment is the relative complement of the initial successor segment through its starting point.
**Proof:** Ordinal trichotomy identifies failure of being at most the point with strict membership above it.
**Formalization:** The equality is between the actual separated subsets. -/
theorem finalSegment_eq_complement_successor {k a : V} (hk : IsOrdinal k) (ha : a ∈ˢ k) :
    finalSegment k a = diff k (vsucc a) := by
  apply ext
  intro x
  rw [mem_finalSegment, mem_diff]
  constructor
  · rintro ⟨hx, hax⟩
    refine ⟨hx, ?_⟩
    intro hxs
    rcases mem_vsucc.mp hxs with hxa | he
    · exact (hk.mem hx).mem_asymm hax hxa
    · exact (hk.mem hx).not_mem_self (he.symm ▸ hax)
  · rintro ⟨hx, hnot⟩
    refine ⟨hx, ?_⟩
    rcases (hk.mem ha).trichotomy (hk.mem hx) with hax | he | hxa
    · exact hax
    · exact (hnot (mem_vsucc.mpr (Or.inr he.symm))).elim
    · exact (hnot (mem_vsucc.mpr (Or.inl hxa))).elim

/-- **Source:** Jech, Chapter 8, filter form of Exercise 8.10, p.104.
**Statement:** No normal proper filter on a singular cardinal contains all strict final segments.
**Proof:** Diagonalize final segments along a shorter cofinal sequence. The diagonal is bounded by the sequence length, contradicting its intersection with a further final segment.
**Formalization:** Uses one internal cofinal graph and an explicitly padded cardinal-length graph; no additional Choice is used. -/
theorem no_normal_finalSegment_filter_on_singular {k F : V} (hk : IsSingularCardinal k)
    (hF : IsNormalFilterOn F k) (htail : ∀ a, a ∈ˢ k → finalSegment k a ∈ˢ F) : False := by
  classical
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  have hkn : k ≠ empty := ne_empty_of_mem (hk.2.1 empty empty_mem_omega)
  obtain ⟨c, hc⟩ := (cofinality_spec hlim hkn).1
  let l := cofinality k
  let t := graph k (fun i => if i ∈ˢ l then finalSegment k (value c i) else k)
  have ht : IsFunctionFrom t k F := by
    apply graph_isFunctionFrom
    intro i _
    by_cases hi : i ∈ˢ l
    · rw [ite_eq_left hi]
      exact htail _ (function_value_mem hc.1.1 hi)
    · rw [ite_eq_right hi]
      exact hF.whole_mem
  have hd := hF.diagonal_mem ht
  have hDsub : diagonalInter k t ⊆ˢ l := by
    intro x hx
    have hh := mem_diagonalInter.mp hx
    by_cases hxl : x ∈ˢ l
    · exact hxl
    have hlo := (cofinality_isLimit hlim hkn).1.1
    have hxo := hk.1.ordinal.mem hh.1
    have hlx : l ⊆ˢ x := by
      rcases hlo.subset_total hxo with h | h
      · exact h
      · rcases (hxo.subset_iff hlo).mp h with he | hmem
        · exact he ▸ Subset.refl x
        · exact (hxl hmem).elim
    have hkx : k ⊆ˢ x := by
      rw [← hc.1.2]
      apply union_subset_iff.mpr
      intro y hy
      obtain ⟨i, hip⟩ := mem_ran.mp hy
      have hi := hc.1.1.2.1 ▸ mem_dom.mpr ⟨y, hip⟩
      have hik := hk.1.ordinal.transitive _ _ hk.2.2 hi
      have h := hh.2 i (hlx i hi)
      rw [show value t i = (if i ∈ˢ l then finalSegment k (value c i) else k) from
        value_graph_on k _ hik, ite_eq_left hi] at h
      have hval := value_eq_of_pair hc.1.1.1 hip
      exact hval ▸ hxo.subset_of_mem (mem_finalSegment.mp h).2
    exact (hxo.not_mem_self (hkx x hh.1)).elim
  have hempty : inter (diagonalInter k t) (finalSegment k l) = empty := by
    apply Subset.antisymm ?_ (empty_subset _)
    intro x hx
    have hh := mem_inter.mp hx
    have hxl := hDsub x hh.1
    have hlx := (mem_finalSegment.mp hh.2).2
    exact ((hk.1.ordinal.mem hk.2.2).mem_asymm hxl hlx).elim
  exact hF.empty_not_mem (hempty ▸ hF.inter_mem hd (htail l hk.2.2))

/-- **Source:** Jech, Chapter 8, Exercise 8.10, p.104.
**Statement:** A singular cardinal has no normal proper ideal containing every bounded subset.
**Proof:** Complements of bounded successor segments put every final segment in the dual normal filter, contradicting the preceding cofinal-sequence argument.
**Formalization:** Boundedness and normality are the shared actual-set predicates, with no hidden completeness or Choice assumption. -/
theorem exercise_8_10 {k I : V} (hk : IsSingularCardinal k) (hI : IsNormalIdealOn I k)
    (hbounded : ∀ B, IsBoundedSubset B k → B ∈ˢ I) : False := by
  apply no_normal_finalSegment_filter_on_singular hk hI.normal_dual
  intro a ha
  rw [finalSegment_eq_complement_successor hk.1.ordinal ha]
  apply mem_dualFamily.mpr
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  have hsub : vsucc a ⊆ˢ k := hk.1.ordinal.subset_of_mem (hlim.succ_mem ha)
  refine ⟨sep_subset, ?_⟩
  rw [relativeComplement_involution hsub]
  apply hbounded
  refine ⟨hsub, ?_⟩
  rwa [(hk.1.ordinal.mem ha).union_succ]

end Jech.Chapter08
