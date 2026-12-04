import Jech.Chapter10.SigmaSaturatedIdeals
import Jech.Chapter05.ContinuumFunction
import Jech.Chapter02.BoundedGraphs
import Jech.Chapter02.Recursion
import Jech.Chapter03.FiniteCardinals
import Jech.Chapter04.Topology

/-!
# Positive splitting and null branches

Fix a positive binary split of each positive subset of the carrier.
At a successor stage each point follows the child containing it.
At a limit stage its new class is the intersection of its earlier
classes. We keep null classes in the partitions as leaves. This
lets the sequence describe the branch followed by every point.
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private theorem firstUncountable_cardinal : IsCardinal (cardinalSuccessor (omega : V)) :=
  cardinalSuccessor_isCardinal _

private theorem firstUncountable_limit : IsLimitOrdinal (cardinalSuccessor (omega : V)) :=
  infinite_cardinal_isLimit firstUncountable_cardinal
    ((ordinal_infinite_iff_omega_subset firstUncountable_cardinal.ordinal).mpr
      (firstUncountable_cardinal.ordinal.subset_of_mem (cardinalSuccessor_gt ordinal_omega)))

/-- **Source:** Jech, Chapter 10, splitting in Lemma 10.9, p.130.
**Definition:** A choice of positive splits is a function on the positive subsets whose chosen subset and remainder are positive.
**Rationale:** A choice on all positive subsets specifies each successor split.
**Formalization:** The function has its actual set of positive subsets as its domain. -/
def IsPositiveSplitChoice (I S c : V) : Prop :=
  IsFunctionFrom c (sep (power S) (fun A => ¬ A ∈ˢ I)) (power S) ∧
    ∀ A, A ⊆ˢ S → ¬ A ∈ˢ I →
      value c A ⊆ˢ A ∧ ¬ value c A ∈ˢ I ∧ ¬ diff A (value c A) ∈ˢ I

/-- **Source:** Jech, Chapter 10, splitting in Lemma 10.9, p.130.
**Statement:** If each positive subset splits, Choice gives a function of positive splits.
**Proof:** Select one positive proper piece with positive remainder for each positive subset.
**Formalization:** The selectable subsets are bounded by the carrier's power set.
**Axiom note:** The internal selecting function uses the explicit AC hypothesis. -/
theorem positiveSplitChoice_exists (hAC : AxiomOfChoice V) {I S : V}
    (hs : ∀ A, A ⊆ˢ S → ¬ A ∈ˢ I → ∃ B, B ⊆ˢ A ∧ ¬ B ∈ˢ I ∧ ¬ diff A B ∈ˢ I) :
    ∃ c, IsPositiveSplitChoice I S c := by
  obtain ⟨c, hc, hv⟩ := hAC.select (sep (power S) (fun A => ¬ A ∈ˢ I)) (power S)
    (fun A B => B ⊆ˢ A ∧ ¬ B ∈ˢ I ∧ ¬ diff A B ∈ˢ I) (by
      intro A hA
      have ha := mem_sep.mp hA
      obtain ⟨B, hb, hbpos, hd⟩ := hs A (mem_power.mp ha.1) ha.2
      exact ⟨B, mem_power.mpr (Subset.trans hb (mem_power.mp ha.1)), hb, hbpos, hd⟩)
  exact ⟨c, hc, fun A hA hpos => hv A (mem_sep.mpr ⟨mem_power.mpr hA, hpos⟩)⟩

private noncomputable def splitChild (I c x A : V) : V := by
  classical
  exact if A ∈ˢ I then A else if x ∈ˢ value c A then value c A else diff A (value c A)

private theorem splitChild_subset {I S c x A : V} (hc : IsPositiveSplitChoice I S c)
    (hA : A ⊆ˢ S) : splitChild I c x A ⊆ˢ A := by
  classical
  by_cases h : A ∈ˢ I
  · rw [splitChild, ite_eq_left h]
    exact Subset.refl _
  · rw [splitChild, ite_eq_right h]
    split
    · exact (hc.2 A hA h).1
    · exact fun _ hy => (mem_diff.mp hy).1

private theorem mem_splitChild_self {I c x A : V} (hx : x ∈ˢ A) : x ∈ˢ splitChild I c x A := by
  classical
  unfold splitChild
  split
  · exact hx
  · split
    · assumption
    · exact mem_diff.mpr ⟨hx, by assumption⟩

private theorem splitChild_eq_of_mem {I c x y A : V} (hy : y ∈ˢ splitChild I c x A) :
    splitChild I c y A = splitChild I c x A := by
  classical
  by_cases hA : A ∈ˢ I
  · simp only [splitChild, ite_eq_left hA]
  rw [splitChild, ite_eq_right hA] at hy
  simp only [splitChild, ite_eq_right hA]
  by_cases hx : x ∈ˢ value c A
  · rw [ite_eq_left hx] at hy
    rw [ite_eq_left hx, ite_eq_left hy]
  · rw [ite_eq_right hx] at hy
    rw [ite_eq_right hx, ite_eq_right (mem_diff.mp hy).2]

private theorem splitChild_other_positive {I S c x A : V} (hc : IsPositiveSplitChoice I S c)
    (hA : A ⊆ˢ S) (hpos : ¬ A ∈ˢ I) : ¬ diff A (splitChild I c x A) ∈ˢ I := by
  classical
  obtain ⟨hsub, hleft, hright⟩ := hc.2 A hA hpos
  rw [splitChild, ite_eq_right hpos]
  split
  · exact hright
  · have he : diff A (diff A (value c A)) = value c A := by
      apply ext
      intro y
      constructor
      · intro hy
        have hs := mem_diff.mp hy
        exact Classical.byContradiction (fun hn => hs.2 (mem_diff.mpr ⟨hs.1, hn⟩))
      · intro hy
        exact mem_diff.mpr ⟨hsub y hy, fun hd => (mem_diff.mp hd).2 hy⟩
    rwa [he]

private noncomputable def splitTraceRule (I S c x h : V) : V := by
  classical
  exact if IsLimitOrdinal (dom h) then sep S (fun y => ∀ a, a ∈ˢ dom h → y ∈ˢ value h a)
    else splitChild I c x (value h (sUnion (dom h)))

/-- **Source:** Jech, Chapter 10, splitting trees in Lemma 10.9, p.130.
**Definition:** The splitting trace of a point records its successive classes through the first uncountable stage.
**Rationale:** Each successor chooses the containing child and each limit intersects the earlier classes.
**Formalization:** Bounded ordinal recursion produces an internal graph on the successor of the first uncountable ordinal. -/
noncomputable def positiveSplitTrace (I S c x : V) : V :=
  recursionSequence (splitTraceRule I S c x) firstUncountable_cardinal.ordinal.succ

private theorem splitTrace_equation {I S c x a : V}
    (ha : a ∈ˢ vsucc (cardinalSuccessor (omega : V))) :
    value (positiveSplitTrace I S c x) a = splitTraceRule I S c x (restrict (positiveSplitTrace I S c x) a) ∧
    dom (restrict (positiveSplitTrace I S c x) a) = a ∧
    ∀ b, b ∈ˢ a → value (restrict (positiveSplitTrace I S c x) a) b =
      value (positiveSplitTrace I S c x) b := by
  let o : IsOrdinal (vsucc (cardinalSuccessor (omega : V))) := firstUncountable_cardinal.ordinal.succ
  refine ⟨recursionSequence_equation _ o ha, ?_, ?_⟩
  · apply dom_restrict_eq_of_subset
    rw [positiveSplitTrace, dom_recursionSequence]
    exact o.subset_of_mem ha
  · intro b hb
    apply value_restrict (recursionSequence_isFunction _ o) _ hb
    rw [dom_recursionSequence]
    exact o.transitive a b ha hb

private theorem splitTrace_limit {I S c x a : V}
    (ha : a ∈ˢ vsucc (cardinalSuccessor (omega : V))) (hl : IsLimitOrdinal a) :
    value (positiveSplitTrace I S c x) a =
      sep S (fun y => ∀ b, b ∈ˢ a → y ∈ˢ value (positiveSplitTrace I S c x) b) := by
  classical
  obtain ⟨he, hd, hv⟩ := splitTrace_equation (I := I) (S := S) (c := c) (x := x) ha
  rw [he, splitTraceRule, hd, ite_eq_left hl]
  apply ext
  intro y
  constructor
  · intro hy
    have hh := mem_sep.mp hy
    exact mem_sep.mpr ⟨hh.1, fun b hb => hv b hb ▸ hh.2 b hb⟩
  · intro hy
    have hh := mem_sep.mp hy
    exact mem_sep.mpr ⟨hh.1, fun b hb => (hv b hb).symm ▸ hh.2 b hb⟩

private theorem splitTrace_succ {I S c x a : V} (ha : IsOrdinal a)
    (hs : vsucc a ∈ˢ vsucc (cardinalSuccessor (omega : V))) :
    value (positiveSplitTrace I S c x) (vsucc a) =
      splitChild I c x (value (positiveSplitTrace I S c x) a) := by
  classical
  obtain ⟨he, hd, hv⟩ := splitTrace_equation (I := I) (S := S) (c := c) (x := x) hs
  have hn : ¬ IsLimitOrdinal (vsucc a) := fun h => h.2 a ha rfl
  rw [he, splitTraceRule, hd, ite_eq_right hn, ha.union_succ, hv _ (self_mem_vsucc a)]

private theorem splitTrace_invariants {I S c x a : V} (hc : IsPositiveSplitChoice I S c)
    (hx : x ∈ˢ S) (ha : a ∈ˢ vsucc (cardinalSuccessor (omega : V))) :
    value (positiveSplitTrace I S c x) a ⊆ˢ S ∧ x ∈ˢ value (positiveSplitTrace I S c x) a ∧
      ∀ b, b ∈ˢ a → value (positiveSplitTrace I S c x) a ⊆ˢ value (positiveSplitTrace I S c x) b := by
  classical
  let T := positiveSplitTrace I S c x
  let o : IsOrdinal (vsucc (cardinalSuccessor (omega : V))) := firstUncountable_cardinal.ordinal.succ
  apply transfinite_induction (fun a => a ∈ˢ vsucc (cardinalSuccessor (omega : V)) →
    value T a ⊆ˢ S ∧ x ∈ˢ value T a ∧ ∀ b, b ∈ˢ a → value T a ⊆ˢ value T b) ?_ ?_ ?_ a (o.mem ha) ha
  · intro h
    change value (positiveSplitTrace I S c x) empty ⊆ˢ S ∧
       x ∈ˢ value (positiveSplitTrace I S c x) empty ∧
       ∀ b, b ∈ˢ (empty : V) → value (positiveSplitTrace I S c x) empty ⊆ˢ value T b
    rw [splitTrace_limit h limit_empty]
    exact ⟨sep_subset, mem_sep.mpr ⟨hx, fun b h => (not_mem_empty b h).elim⟩,
      fun b h => (not_mem_empty b h).elim⟩
  · intro b hb ih hbs
    have h := ih (o.transitive _ _ hbs (self_mem_vsucc b))
    change value (positiveSplitTrace I S c x) (vsucc b) ⊆ˢ S ∧
      x ∈ˢ value (positiveSplitTrace I S c x) (vsucc b) ∧
      ∀ d, d ∈ˢ vsucc b → value (positiveSplitTrace I S c x) (vsucc b) ⊆ˢ value T d
    rw [splitTrace_succ hb hbs]
    have hsub := splitChild_subset (x := x) hc h.1
    refine ⟨Subset.trans hsub h.1, mem_splitChild_self h.2.1, ?_⟩
    intro d hd
    rcases mem_vsucc.mp hd with hd | rfl
    · exact Subset.trans hsub (h.2.2 d hd)
    · exact hsub
  · intro b hb _ ih hbs
    change value (positiveSplitTrace I S c x) b ⊆ˢ S ∧ x ∈ˢ value (positiveSplitTrace I S c x) b ∧
      ∀ d, d ∈ˢ b → value (positiveSplitTrace I S c x) b ⊆ˢ value T d
    rw [splitTrace_limit hbs hb]
    exact ⟨sep_subset, mem_sep.mpr ⟨hx, fun d hd => (ih d hd (o.transitive _ _ hbs hd)).2.1⟩,
      fun d hd y hy => (mem_sep.mp hy).2 d hd⟩

private theorem splitTrace_eq_of_mem {I S c x y a : V} (hc : IsPositiveSplitChoice I S c)
    (hx : x ∈ˢ S) (ha : a ∈ˢ vsucc (cardinalSuccessor (omega : V)))
    (hy : y ∈ˢ value (positiveSplitTrace I S c x) a) :
    value (positiveSplitTrace I S c y) a = value (positiveSplitTrace I S c x) a := by
  let o : IsOrdinal (vsucc (cardinalSuccessor (omega : V))) := firstUncountable_cardinal.ordinal.succ
  apply transfinite_induction (fun a => a ∈ˢ vsucc (cardinalSuccessor (omega : V)) →
    y ∈ˢ value (positiveSplitTrace I S c x) a →
    value (positiveSplitTrace I S c y) a = value (positiveSplitTrace I S c x) a) ?_ ?_ ?_ a (o.mem ha) ha hy
  · intro hs _
    rw [splitTrace_limit hs limit_empty, splitTrace_limit hs limit_empty]
    apply ext
    intro z
    constructor <;> intro hz <;>
      exact mem_sep.mpr ⟨(mem_sep.mp hz).1, fun b hb => (not_mem_empty b hb).elim⟩
  · intro b hb ih hs hys
    have hb' := o.transitive _ _ hs (self_mem_vsucc b)
    have hei := ih hb' ((splitTrace_invariants hc hx hs).2.2 _ (self_mem_vsucc b) _ hys)
    rw [splitTrace_succ hb hs, splitTrace_succ hb hs, hei]
    exact splitChild_eq_of_mem (splitTrace_succ hb hs ▸ hys)
  · intro b hb _ ih hs hys
    rw [splitTrace_limit hs hb, splitTrace_limit hs hb]
    have he : ∀ d, d ∈ˢ b → value (positiveSplitTrace I S c y) d = value (positiveSplitTrace I S c x) d :=
      fun d hd => ih d hd (o.transitive _ _ hs hd) ((splitTrace_invariants hc hx hs).2.2 _ hd _ hys)
    apply ext
    intro z
    constructor
    · intro hz
      exact mem_sep.mpr ⟨(mem_sep.mp hz).1, fun d hd => he d hd ▸ (mem_sep.mp hz).2 d hd⟩
    · intro hz
      exact mem_sep.mpr ⟨(mem_sep.mp hz).1, fun d hd => (he d hd).symm ▸ (mem_sep.mp hz).2 d hd⟩


private theorem firstUncountable_not_countable : ¬ AtMostCountable (cardinalSuccessor (omega : V)) :=
  fun h => firstUncountable_cardinal.not_cardinalLE_smaller (cardinalSuccessor_gt ordinal_omega)
    h.cardinalLE

private theorem before_firstUncountable_countable (hAC : AxiomOfChoice V) {a : V}
    (ha : a ∈ˢ cardinalSuccessor (omega : V)) : CardinalLE a omega := by
  have hac := cardinality_isCardinal hAC a
  have ham : cardinality hAC a ∈ˢ cardinalSuccessor (omega : V) :=
    cardinality_ordinal_lt hAC firstUncountable_cardinal.ordinal ha
  apply (cardinality_equinumerous hAC a).cardinalLE.trans
  apply cardinalLE_of_subset
  rcases hac.ordinal.subset_total ordinal_omega with h | h
  · exact h
  · apply Classical.byContradiction
    intro hn
    have hlt : (omega : V) ∈ˢ cardinality hAC a :=
      ordinal_omega.mem_of_subset_of_ne hac.ordinal h (fun he => hn (he ▸ Subset.refl _))
    exact hac.ordinal.not_mem_self ((cardinalSuccessor_minimal hac hlt) _ ham)

private theorem no_uncountable_disjoint_positive_family {I S : V} (hI : IsSigmaSaturatedSetIdealOn I S)
    (D : V → V)
    (hsub : ∀ a, a ∈ˢ cardinalSuccessor (omega : V) → D a ⊆ˢ S)
    (hpos : ∀ a, a ∈ˢ cardinalSuccessor (omega : V) → ¬ D a ∈ˢ I)
    (hdis : ∀ a, a ∈ˢ cardinalSuccessor (omega : V) → ∀ b, b ∈ˢ cardinalSuccessor (omega : V) →
      a ∈ˢ b → DisjointSets (D a) (D b)) : False := by
  let K := cardinalSuccessor (omega : V)
  let o : IsOrdinal K := firstUncountable_cardinal.ordinal
  let W := image D K
  have hpair : ∀ a, a ∈ˢ K → ∀ b, b ∈ˢ K → a ≠ b → DisjointSets (D a) (D b) := by
    intro a ha b hb hne
    rcases (o.mem ha).trichotomy (o.mem hb) with hlt | he | hgt
    · exact hdis a ha b hb hlt
    · exact (hne he).elim
    · exact fun y hy hy' => hdis b hb a ha hgt y hy' hy
  have hcount : AtMostCountable W := by
    apply hI.disjoint_countable
    · intro A hA
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
      exact mem_power.mpr (hsub a ha)
    · intro A hA
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
      exact hpos a ha
    · intro A hA B hB hne
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hB
      exact hpair a ha b hb (fun h => hne (congrArg D h))
  apply firstUncountable_not_countable (V := V)
  apply atMostCountable_iff_cardinalLE_omega.mpr
  apply CardinalLE.trans ?_ hcount.cardinalLE
  refine ⟨graph K D, graph_isFunctionFrom (fun a ha => mem_image.mpr ⟨a, ha, rfl⟩),
    graph_isInjective ?_⟩
  intro a b ha hb he
  apply Classical.byContradiction
  intro hne
  have hem : D a = empty := by
    apply Subset.antisymm ?_ (empty_subset _)
    intro y hy
    exact (hpair a ha b hb hne y hy (he ▸ hy)).elim
  exact hpos a ha (hem.symm ▸ hI.empty_mem)

private theorem eventually_null_splitTrace {I S c x : V} (hI : IsSigmaSaturatedSetIdealOn I S)
    (hc : IsPositiveSplitChoice I S c) (hx : x ∈ˢ S) :
    ∃ a, a ∈ˢ cardinalSuccessor (omega : V) ∧ value (positiveSplitTrace I S c x) a ∈ˢ I := by
  classical
  let K := cardinalSuccessor (omega : V)
  let o : IsOrdinal K := firstUncountable_cardinal.ordinal
  let T := positiveSplitTrace I S c x
  have hn : ∀ a, a ∈ˢ K → a ∈ˢ vsucc K := fun _ ha => mem_vsucc.mpr (Or.inl ha)
  apply Classical.byContradiction
  intro hneg
  have hpos : ∀ a, a ∈ˢ K → ¬ value T a ∈ˢ I := fun a ha hA => hneg ⟨a, ha, hA⟩
  let D := fun a => diff (value T a) (value T (vsucc a))
  have hD : ∀ a, a ∈ˢ K → ¬ D a ∈ˢ I := by
    intro a ha
    have hsucc := hn _ (firstUncountable_limit.succ_mem ha)
    change ¬ diff (value (positiveSplitTrace I S c x) a)
      (value (positiveSplitTrace I S c x) (vsucc a)) ∈ˢ I
    rw [splitTrace_succ (o.mem ha) hsucc]
    exact splitChild_other_positive hc (splitTrace_invariants hc hx (hn a ha)).1 (hpos a ha)
  have hdis : ∀ a, a ∈ˢ K → ∀ b, b ∈ˢ K → a ∈ˢ b → DisjointSets (D a) (D b) := by
    intro a _ b hb hab y hya hyb
    have hsb : value T b ⊆ˢ value T (vsucc a) := by
      have hao := o.mem (o.transitive _ _ hb hab)
      rcases (hao.succ.subset_iff (o.mem hb)).mp ((o.mem hb).succ_subset_iff.mpr hab) with he | hs
      · rw [he]
        exact Subset.refl _
      · exact (splitTrace_invariants hc hx (hn _ hb)).2.2 _ hs
    exact (mem_diff.mp hya).2 (hsb y (mem_diff.mp hyb).1)
  exact no_uncountable_disjoint_positive_family hI D
    (fun a ha y hy => (splitTrace_invariants hc hx (hn a ha)).1 y (mem_diff.mp hy).1) hD hdis

private noncomputable def nullBranchStage (I S c x : V) : V :=
  sUnion (sep (cardinalSuccessor omega) (fun a => value (positiveSplitTrace I S c x) a ∈ˢ I ∧
    ∀ b, b ∈ˢ a → ¬ value (positiveSplitTrace I S c x) b ∈ˢ I))

private theorem nullBranchStage_eq {I S c x a : V}
    (ha : a ∈ˢ cardinalSuccessor (omega : V)) (hnull : value (positiveSplitTrace I S c x) a ∈ˢ I)
    (hprev : ∀ b, b ∈ˢ a → ¬ value (positiveSplitTrace I S c x) b ∈ˢ I) :
    nullBranchStage I S c x = a := by
  unfold nullBranchStage
  have he : sep (cardinalSuccessor omega) (fun a => value (positiveSplitTrace I S c x) a ∈ˢ I ∧
      ∀ b, b ∈ˢ a → ¬ value (positiveSplitTrace I S c x) b ∈ˢ I) = sing a := by
    apply ext
    intro b
    constructor
    · intro hb
      obtain ⟨hbK, hbI, hbprev⟩ := mem_sep.mp hb
      rcases (firstUncountable_cardinal.ordinal.mem hbK).trichotomy
          (firstUncountable_cardinal.ordinal.mem ha) with hlt | he | hgt
      · exact (hprev b hlt hbI).elim
      · exact mem_sing.mpr he
      · exact (hbprev a hgt hnull).elim
    · intro hb
      obtain rfl := mem_sing.mp hb
      exact mem_sep.mpr ⟨ha, hnull, hprev⟩
  rw [he, sUnion_sing]

private theorem nullBranchStage_spec {I S c x : V} (hI : IsSigmaSaturatedSetIdealOn I S)
    (hc : IsPositiveSplitChoice I S c) (hx : x ∈ˢ S) :
    nullBranchStage I S c x ∈ˢ cardinalSuccessor (omega : V) ∧
      value (positiveSplitTrace I S c x) (nullBranchStage I S c x) ∈ˢ I ∧
      ∀ b, b ∈ˢ nullBranchStage I S c x → ¬ value (positiveSplitTrace I S c x) b ∈ˢ I := by
  classical
  obtain ⟨a, ha, hmin⟩ := ordinal_class_least
    (fun a => a ∈ˢ cardinalSuccessor (omega : V) ∧ value (positiveSplitTrace I S c x) a ∈ˢ I)
    (fun _ ha => firstUncountable_cardinal.ordinal.mem ha.1) (eventually_null_splitTrace hI hc hx)
  have hprev : ∀ b, b ∈ˢ a → ¬ value (positiveSplitTrace I S c x) b ∈ˢ I := by
    intro b hb hbI
    rcases hmin b ⟨firstUncountable_cardinal.ordinal.transitive _ _ ha.1 hb, hbI⟩ with he | hgt
    · exact (firstUncountable_cardinal.ordinal.mem ha.1).not_mem_self (he.symm ▸ hb)
    · exact (firstUncountable_cardinal.ordinal.mem ha.1).mem_asymm hb hgt
  rw [nullBranchStage_eq ha.1 ha.2 hprev]
  exact ⟨ha.1, ha.2, hprev⟩

/-- **Source:** Jech, Chapter 10, branch intersections in Lemma 10.9, p.130.
**Definition:** The null branch part of a point is its class at its first null stage.
**Rationale:** The preceding classes follow a branch of positive sets and end at a null intersection.
**Formalization:** The terminal class is read from the point's internal trace. -/
noncomputable def nullBranchPart (I S c x : V) : V :=
  value (positiveSplitTrace I S c x) (nullBranchStage I S c x)

private theorem nullBranchPart_spec {I S c x : V} (hI : IsSigmaSaturatedSetIdealOn I S)
    (hc : IsPositiveSplitChoice I S c) (hx : x ∈ˢ S) :
    nullBranchPart I S c x ⊆ˢ S ∧ x ∈ˢ nullBranchPart I S c x ∧ nullBranchPart I S c x ∈ˢ I :=
  let h := nullBranchStage_spec hI hc hx
  let hs := splitTrace_invariants hc hx (mem_vsucc.mpr (Or.inl h.1))
  ⟨hs.1, hs.2.1, h.2.1⟩

private theorem nullBranchStage_eq_of_mem {I S c x y : V} (hI : IsSigmaSaturatedSetIdealOn I S)
    (hc : IsPositiveSplitChoice I S c) (hx : x ∈ˢ S) (hy : y ∈ˢ nullBranchPart I S c x) :
    nullBranchStage I S c y = nullBranchStage I S c x := by
  have h := nullBranchStage_spec hI hc hx
  have hs := mem_vsucc.mpr (Or.inl h.1)
  have he := splitTrace_eq_of_mem hc hx hs hy
  apply nullBranchStage_eq h.1 (he.symm ▸ h.2.1)
  intro b hb
  have hin := (splitTrace_invariants hc hx hs).2.2 _ hb _ hy
  have hb' := firstUncountable_cardinal.ordinal.succ.transitive _ _ hs hb
  rw [splitTrace_eq_of_mem hc hx hb' hin]
  exact h.2.2 b hb

private theorem nullBranchPart_eq_of_mem {I S c x y : V} (hI : IsSigmaSaturatedSetIdealOn I S)
    (hc : IsPositiveSplitChoice I S c) (hx : x ∈ˢ S) (hy : y ∈ˢ nullBranchPart I S c x) :
    nullBranchPart I S c y = nullBranchPart I S c x := by
  unfold nullBranchPart
  rw [nullBranchStage_eq_of_mem hI hc hx hy]
  exact splitTrace_eq_of_mem hc hx (mem_vsucc.mpr (Or.inl (nullBranchStage_spec hI hc hx).1)) hy


private noncomputable def splitBranchBits (I S c x a : V) : V :=
  sep a (fun b => x ∈ˢ value c (value (positiveSplitTrace I S c x) b))

private theorem splitTrace_eq_of_bits {I S c x y a : V}
    (ha : a ∈ˢ vsucc (cardinalSuccessor (omega : V)))
    (hbits : splitBranchBits I S c x a = splitBranchBits I S c y a) :
    value (positiveSplitTrace I S c x) a = value (positiveSplitTrace I S c y) a := by
  classical
  let o : IsOrdinal (vsucc (cardinalSuccessor (omega : V))) := firstUncountable_cardinal.ordinal.succ
  have hoa := o.mem ha
  apply transfinite_induction (fun b => b ∈ˢ vsucc (cardinalSuccessor (omega : V)) → b ⊆ˢ a →
    value (positiveSplitTrace I S c x) b = value (positiveSplitTrace I S c y) b)
    ?_ ?_ ?_ a hoa ha (Subset.refl _)
  · intro hs _
    rw [splitTrace_limit hs limit_empty, splitTrace_limit hs limit_empty]
    apply ext
    intro z
    constructor <;> intro hz <;>
      exact mem_sep.mpr ⟨(mem_sep.mp hz).1, fun b hb => (not_mem_empty b hb).elim⟩
  · intro b hb ih hs hsub
    have hba := hoa.succ_subset_iff.mp hsub
    have he := ih (o.transitive _ _ hs (self_mem_vsucc b)) (hoa.subset_of_mem hba)
    have hside : x ∈ˢ value c (value (positiveSplitTrace I S c x) b) ↔
        y ∈ˢ value c (value (positiveSplitTrace I S c y) b) := by
      constructor
      · intro hx
        have h : b ∈ˢ splitBranchBits I S c x a := mem_sep.mpr ⟨hba, hx⟩
        have hy : b ∈ˢ splitBranchBits I S c y a := hbits ▸ h
        exact (mem_sep.mp hy).2
      · intro hy
        have h : b ∈ˢ splitBranchBits I S c y a := mem_sep.mpr ⟨hba, hy⟩
        have hx : b ∈ˢ splitBranchBits I S c x a := hbits.symm ▸ h
        exact (mem_sep.mp hx).2
    rw [splitTrace_succ hb hs, splitTrace_succ hb hs, ← he, splitChild, splitChild]
    rw [← he] at hside
    by_cases h : x ∈ˢ value c (value (positiveSplitTrace I S c x) b)
    · rw [ite_eq_left h, ite_eq_left (hside.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hy => h (hside.mpr hy))]
  · intro b hb _ ih hs hsub
    rw [splitTrace_limit hs hb, splitTrace_limit hs hb]
    have he : ∀ d, d ∈ˢ b → value (positiveSplitTrace I S c x) d =
        value (positiveSplitTrace I S c y) d :=
      fun d hd => ih d hd (o.transitive _ _ hs hd) ((hb.1).subset_of_mem hd |>.trans hsub)
    apply ext
    intro z
    constructor
    · intro hz
      exact mem_sep.mpr ⟨(mem_sep.mp hz).1, fun d hd => he d hd ▸ (mem_sep.mp hz).2 d hd⟩
    · intro hz
      exact mem_sep.mpr ⟨(mem_sep.mp hz).1, fun d hd => (he d hd).symm ▸ (mem_sep.mp hz).2 d hd⟩

private theorem indexed_countable_ordinal_injections (hAC : AxiomOfChoice V) :
    ∃ e, ∀ a, a ∈ˢ cardinalSuccessor (omega : V) → IsInjectionFrom (value e a) a omega := by
  let K := cardinalSuccessor (omega : V)
  obtain ⟨e, _, he⟩ := hAC.select K (power (prod K omega))
    (fun a f => IsInjectionFrom f a omega) (by
      intro a ha
      obtain ⟨f, hf⟩ := before_firstUncountable_countable hAC ha
      refine ⟨f, mem_power.mpr ?_, hf⟩
      intro p hp
      obtain ⟨x, y, rfl⟩ := hf.1.1.1 p hp
      have hxy := kpair_mem_prod.mp (function_subset_prod hf.1 _ hp)
      exact kpair_mem_prod.mpr ⟨firstUncountable_cardinal.ordinal.transitive a x ha hxy.1, hxy.2⟩)
  exact ⟨e, he⟩

private theorem ordinal_injection_image_eq {f a X Y : V} (hf : IsInjectionFrom f a omega)
    (hX : X ⊆ˢ a) (hY : Y ⊆ˢ a) (he : directImage f X = directImage f Y) : X = Y := by
  have hi : ∀ X Y : V, X ⊆ˢ a → directImage f X = directImage f Y → X ⊆ˢ Y := by
    intro X Y hX he x hx
    have hpair := pair_value_mem hf.1.1 (hf.1.2.1.symm ▸ hX _ hx)
    have hm : value f x ∈ˢ directImage f X := mem_directImage.mpr ⟨x, hx, hpair⟩
    obtain ⟨y, hy, hyp⟩ := mem_directImage.mp (he ▸ hm)
    exact (hf.2 x y _ hpair hyp).symm ▸ hy
  exact Subset.antisymm (hi X Y hX he) (hi Y X hY he.symm)

private theorem nullBranchParts_cardinalLE (hAC : AxiomOfChoice V) {I S c : V}
    (hI : IsSigmaSaturatedSetIdealOn I S) (hc : IsPositiveSplitChoice I S c) :
    CardinalLE (image (nullBranchPart I S c) S) (continuum hAC (omega : V)) := by
  let K := cardinalSuccessor (omega : V)
  let W := image (nullBranchPart I S c) S
  have hne : ¬ (empty : V) ∈ˢ W := by
    intro he
    obtain ⟨x, hx, h⟩ := mem_image.mp he
    exact not_mem_empty x (h.symm ▸ (nullBranchPart_spec hI hc hx).2.1)
  obtain ⟨r, hr⟩ := hAC W hne
  obtain ⟨e, he⟩ := indexed_countable_ordinal_injections hAC
  have hrep : ∀ A, A ∈ˢ W → value r A ∈ˢ S ∧ nullBranchPart I S c (value r A) = A := by
    intro A hA
    have hval := hr.2.2 A hA
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
    exact ⟨(nullBranchPart_spec hI hc hx).1 _ hval, nullBranchPart_eq_of_mem hI hc hx hval⟩
  let stage := fun A => nullBranchStage I S c (value r A)
  let bits := fun A => splitBranchBits I S c (value r A) (stage A)
  let code := fun A => kpair (stage A) (directImage (value e (stage A)) (bits A))
  have hh : ∀ A, A ∈ˢ W → stage A ∈ˢ K := fun A hA => (nullBranchStage_spec hI hc (hrep A hA).1).1
  have hcod : ∀ A, A ∈ˢ W → code A ∈ˢ prod K (power omega) := by
    intro A hA
    refine kpair_mem_prod.mpr ⟨hh A hA, mem_power.mpr ?_⟩
    intro n hn
    obtain ⟨b, _, hb⟩ := mem_directImage.mp hn
    exact (he _ (hh A hA)).1.2.2 n (mem_ran.mpr ⟨b, hb⟩)
  have hinj : CardinalLE W (prod K (power omega)) := by
    refine ⟨graph W code, graph_isFunctionFrom hcod, graph_isInjective ?_⟩
    intro A B hA hB hab
    have hstage := (kpair_inj hab).1
    have himage : directImage (value e (stage A)) (bits A) =
        directImage (value e (stage A)) (bits B) := by
      have h := (kpair_inj hab).2
      rw [hstage] at h ⊢
      exact h
    have hsub : bits B ⊆ˢ stage A := hstage.symm ▸ (show bits B ⊆ˢ stage B from sep_subset)
    have hbits := ordinal_injection_image_eq (he _ (hh A hA))
      (show bits A ⊆ˢ stage A from sep_subset) hsub himage
    have hbits' : splitBranchBits I S c (value r A) (stage A) =
        splitBranchBits I S c (value r B) (stage A) :=
      hbits.trans (congrArg (splitBranchBits I S c (value r B)) hstage.symm)
    have hclass : nullBranchPart I S c (value r A) = nullBranchPart I S c (value r B) := by
      change value (positiveSplitTrace I S c (value r A)) (stage A) =
        value (positiveSplitTrace I S c (value r B)) (stage B)
      have h := splitTrace_eq_of_bits (mem_vsucc.mpr (Or.inl (hh A hA))) hbits'
      exact h.trans (congrArg (value (positiveSplitTrace I S c (value r B))) hstage)
    exact (hrep A hA).2.symm.trans (hclass.trans (hrep B hB).2)
  have hK := cardinalSuccessor_le_continuum hAC (omega_isCardinal (V := V))
  have hω : (omega : V) ⊆ˢ continuum hAC omega :=
    Subset.trans (firstUncountable_cardinal.ordinal.subset_of_mem (cardinalSuccessor_gt ordinal_omega)) hK
  have hpow : CardinalLE (power (omega : V)) (continuum hAC omega) := by
    rw [continuum_eq_cardinality_power]
    exact (cardinality_equinumerous hAC _).cardinalLE
  exact hinj.trans (cardinalProduct_le_infinite_cardinal (continuum_isCardinal hAC omega)
    hω (cardinalLE_of_subset hK) hpow)

/-- **Source:** Jech, Chapter 10, null branch partition in Lemma 10.9, p.130.
**Statement:** From the positive splitting choice, the branch parts form a null partition indexed by a cardinal at most the continuum.
**Proof:** Saturation rules out an uncountable branch of positive pieces. Each first null class is coded by its countable ordinal stage and the binary split choices before it.
**Formalization:** Gives an actual surjection on the original carrier, whose fibers are precisely the null branch parts.
**Axiom note:** Choice supplies countable ordinal injections, representatives of parts, and the cardinal index set. -/
theorem nullBranchPartition (hAC : AxiomOfChoice V) {I S c : V}
    (hI : IsSigmaSaturatedSetIdealOn I S) (hc : IsPositiveSplitChoice I S c) :
    ∃ k, IsCardinal k ∧ k ⊆ˢ continuum hAC (omega : V) ∧
      ∃ f, IsFunctionOnto f S k ∧ ∀ x, x ∈ˢ S →
        inverseImage f (sing (value f x)) = nullBranchPart I S c x ∧ nullBranchPart I S c x ∈ˢ I := by
  let W := image (nullBranchPart I S c) S
  let k := cardinality hAC W
  obtain ⟨e, he⟩ := cardinality_equinumerous hAC W
  have hk := cardinality_isCardinal hAC W
  have hbound := (cardinalLE_iff_subset_of_cardinals hk (continuum_isCardinal hAC omega)).mp
    ((show EquinumerousSets W k from ⟨e, he⟩).symm.cardinalLE.trans (nullBranchParts_cardinalLE hAC hI hc))
  let g := fun x => value e (nullBranchPart I S c x)
  let f := graph S g
  have hW : ∀ x, x ∈ˢ S → nullBranchPart I S c x ∈ˢ W := fun x hx => mem_image.mpr ⟨x, hx, rfl⟩
  have hf : IsFunctionFrom f S k := graph_isFunctionFrom (fun x hx => function_value_mem he.1 (hW x hx))
  refine ⟨k, hk, hbound, f, ⟨hf, Subset.antisymm hf.2.2 ?_⟩, ?_⟩
  · intro i hi
    obtain ⟨A, hA, hv⟩ := surjection_value_surjective ⟨he.1, he.2.2⟩ hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
    exact mem_ran.mpr ⟨x, kpair_mem_graph.mpr ⟨hx, hv.symm⟩⟩
  · intro x hx
    refine ⟨?_, (nullBranchPart_spec hI hc hx).2.2⟩
    apply ext
    intro y
    constructor
    · intro hy
      have h := (preimage_mem_iff hf).mp hy
      have heq := mem_sing.mp h.2
      rw [value_graph_on _ _ h.1, value_graph_on _ _ hx] at heq
      have heq' := bijection_value_injective he (hW y h.1) (hW x hx) heq
      exact heq' ▸ (nullBranchPart_spec hI hc h.1).2.1
    · intro hy
      have hyS := (nullBranchPart_spec hI hc hx).1 _ hy
      apply (preimage_mem_iff hf).mpr
      refine ⟨hyS, mem_sing.mpr ?_⟩
      rw [value_graph_on _ _ hyS, value_graph_on _ _ hx]
      exact congrArg (value e) (nullBranchPart_eq_of_mem hI hc hx hy)


/-- **Source:** Jech, Chapter 10, positive levels in Lemma 10.9, p.130.
**Definition:** The positive level at an ordinal consists of all the positive classes reached at that stage by carrier points.
**Rationale:** Null leaves account for the partition but lie outside the positive tree.
**Formalization:** The level is separated from the power set of the carrier. -/
noncomputable def positiveSplitLevel (I S c a : V) : V :=
  sep (power S) (fun A => ¬ A ∈ˢ I ∧ ∃ x, x ∈ˢ S ∧ A = value (positiveSplitTrace I S c x) a)

/-- **Source:** Jech, Chapter 10, splitting tree in Lemma 10.9, p.130.
**Definition:** The splitting tree contains the positive classes tagged with their stages below the first uncountable ordinal.
**Rationale:** Ordering them by earlier stage and reverse inclusion gives the tree of refinements.
**Formalization:** The nodes are separated from the product of the ordinal bound and the carrier's power set. -/
noncomputable def positiveSplitTree (I S c : V) : V :=
  sep (prod (cardinalSuccessor omega) (power S)) (fun p =>
    pairSecond p ∈ˢ positiveSplitLevel I S c (pairFirst p))

/-- **Source:** Jech, Chapter 10, splitting tree in Lemma 10.9, p.130.
**Statement:** A tagged class is a tree node exactly when it lies in the positive level of its tag and the tag is countable.
**Proof:** Unpack the product and level conditions.
**Formalization:** Both the level and tree membership are exact set statements. -/
theorem mem_positiveSplitTree {I S c a A : V} :
    kpair a A ∈ˢ positiveSplitTree I S c ↔ a ∈ˢ cardinalSuccessor (omega : V) ∧
      A ∈ˢ positiveSplitLevel I S c a := by
  unfold positiveSplitTree
  rw [mem_sep, kpair_mem_prod, pairFirst_kpair, pairSecond_kpair]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · exact fun h => ⟨⟨h.1, (mem_sep.mp h.2).1⟩, h.2⟩

private theorem positiveSplitLevel_disjoint {I S c a A B : V} (hc : IsPositiveSplitChoice I S c)
    (ha : a ∈ˢ cardinalSuccessor (omega : V))
    (hA : A ∈ˢ positiveSplitLevel I S c a) (hB : B ∈ˢ positiveSplitLevel I S c a) (hne : A ≠ B) :
    DisjointSets A B := by
  obtain ⟨_, _, x, hx, rfl⟩ := mem_sep.mp hA
  obtain ⟨_, _, y, hy, rfl⟩ := mem_sep.mp hB
  intro z hz hz'
  have ha' := mem_vsucc.mpr (Or.inl ha)
  exact hne ((splitTrace_eq_of_mem hc hx ha' hz).symm.trans (splitTrace_eq_of_mem hc hy ha' hz'))

/-- **Source:** Jech, Chapter 10, countability of levels in Lemma 10.9, p.130.
**Statement:** Each level of the positive splitting tree is at most countable.
**Proof:** Two classes with a common point coincide, so a level is a disjoint positive family.
**Formalization:** Applies the given saturation condition to the actual internal level. -/
theorem positiveSplitLevel_countable {I S c a : V} (hI : IsSigmaSaturatedSetIdealOn I S)
    (hc : IsPositiveSplitChoice I S c) (ha : a ∈ˢ cardinalSuccessor (omega : V)) :
    AtMostCountable (positiveSplitLevel I S c a) :=
  hI.disjoint_countable _ sep_subset (fun _ h => (mem_sep.mp h).2.1)
    (fun _ hA _ hB hne => positiveSplitLevel_disjoint hc ha hA hB hne)

/-- **Source:** Jech, Chapter 10, predecessors in the splitting tree of Lemma 10.9, p.130.
**Statement:** A positive class has exactly one containing positive class at each earlier stage.
**Proof:** Its own trace gives the containing class. Two distinct classes at the earlier stage are disjoint.
**Formalization:** Identifies the earlier levels of the tree with the initial segment of its ordinal tag. -/
theorem positiveSplitLevel_ancestor {I S c a b A : V} (hI : IsSigmaSaturatedSetIdealOn I S)
    (hc : IsPositiveSplitChoice I S c) (ha : a ∈ˢ cardinalSuccessor (omega : V)) (hb : b ∈ˢ a)
    (hA : A ∈ˢ positiveSplitLevel I S c a) :
    ∃ B, B ∈ˢ positiveSplitLevel I S c b ∧ A ⊆ˢ B ∧
      ∀ C, C ∈ˢ positiveSplitLevel I S c b → A ⊆ˢ C → C = B := by
  classical
  obtain ⟨_, hpos, x, hx, rfl⟩ := mem_sep.mp hA
  let B := value (positiveSplitTrace I S c x) b
  have hbK := firstUncountable_cardinal.ordinal.transitive _ _ ha hb
  have h := splitTrace_invariants hc hx (mem_vsucc.mpr (Or.inl ha))
  have hsub : value (positiveSplitTrace I S c x) a ⊆ˢ B := h.2.2 b hb
  have hB : B ∈ˢ positiveSplitLevel I S c b :=
    mem_sep.mpr ⟨mem_power.mpr (splitTrace_invariants hc hx (mem_vsucc.mpr (Or.inl hbK))).1,
      (fun hnull => hpos (hI.downwards hnull hsub)), x, hx, rfl⟩
  refine ⟨B, hB, hsub, ?_⟩
  intro C hC hAC
  apply Classical.byContradiction
  intro hne
  exact positiveSplitLevel_disjoint hc hbK hC hB hne x (hAC _ h.2.1) (hsub _ h.2.1)

/-- **Source:** Jech, Chapter 10, successor splitting in Lemma 10.9, p.130.
**Statement:** The chosen part and its remainder are disjoint children on the next positive level, with union the original class.
**Proof:** Both pieces are positive. A point in either follows that piece at the next step.
**Formalization:** Uses the explicit split graph and ordinal successor evaluation. -/
theorem positiveSplitLevel_children {I S c a A : V} (hI : IsSigmaSaturatedSetIdealOn I S)
    (hc : IsPositiveSplitChoice I S c) (ha : a ∈ˢ cardinalSuccessor (omega : V))
    (hA : A ∈ˢ positiveSplitLevel I S c a) :
    value c A ∈ˢ positiveSplitLevel I S c (vsucc a) ∧
      diff A (value c A) ∈ˢ positiveSplitLevel I S c (vsucc a) ∧
      DisjointSets (value c A) (diff A (value c A)) ∧ binUnion (value c A) (diff A (value c A)) = A := by
  classical
  obtain ⟨hAS, hpos, x, hx, he⟩ := mem_sep.mp hA
  have hS := mem_power.mp hAS
  obtain ⟨hsub, hleft, hright⟩ := hc.2 A hS hpos
  have hA' := mem_vsucc.mpr (Or.inl ha)
  have hs := mem_vsucc.mpr (Or.inl (firstUncountable_limit.succ_mem ha))
  have hnext : ∀ y, y ∈ˢ A →
      value (positiveSplitTrace I S c y) (vsucc a) = splitChild I c y A := by
    intro y hy
    rw [splitTrace_succ (firstUncountable_cardinal.ordinal.mem ha) hs,
      splitTrace_eq_of_mem hc hx hA' (he ▸ hy), ← he]
  refine ⟨?_, ?_, fun _ hx hy => (mem_diff.mp hy).2 hx, ?_⟩
  · have hne : value c A ≠ empty := fun hn => hleft (hn.symm ▸ hI.empty_mem)
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hne
    have hyA := hsub y hy
    have hyS := hS y hyA
    refine mem_sep.mpr ⟨mem_power.mpr (Subset.trans hsub hS), hleft, y, hyS, ?_⟩
    rw [hnext y hyA, splitChild, ite_eq_right hpos, ite_eq_left hy]
  · have hne : diff A (value c A) ≠ empty := fun hn => hright (hn.symm ▸ hI.empty_mem)
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hne
    have hy' := mem_diff.mp hy
    refine mem_sep.mpr ⟨mem_power.mpr (fun z hz => hS z (mem_diff.mp hz).1), hright, y, hS y hy'.1, ?_⟩
    rw [hnext y hy'.1, splitChild, ite_eq_right hpos, ite_eq_right hy'.2]
  · apply ext
    intro y
    constructor
    · intro hy
      exact (mem_binUnion.mp hy).elim (hsub y) (fun h => (mem_diff.mp h).1)
    · intro hy
      by_cases hl : y ∈ˢ value c A
      · exact mem_binUnion.mpr (Or.inl hl)
      · exact mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hy, hl⟩))


/-- **Source:** Jech, Chapter 10, root of the splitting tree in Lemma 10.9, p.130.
**Statement:** The zero level has just the entire carrier.
**Proof:** The intersection of no earlier classes is the carrier, which is positive.
**Formalization:** Evaluates the internal level at the empty ordinal. -/
theorem positiveSplitLevel_zero {I S c : V} (hI : IsSigmaSaturatedSetIdealOn I S) :
    positiveSplitLevel I S c empty = sing S := by
  have hz : (empty : V) ∈ˢ vsucc (cardinalSuccessor omega) :=
    mem_vsucc.mpr (Or.inl (firstUncountable_cardinal.ordinal.zero_mem_iff.mpr
      (ne_empty_of_mem (cardinalSuccessor_gt ordinal_omega))))
  have hv : ∀ x, value (positiveSplitTrace I S c x) empty = S := by
    intro x
    rw [splitTrace_limit hz limit_empty]
    apply Subset.antisymm sep_subset
    intro y hy
    exact mem_sep.mpr ⟨hy, fun a ha => (not_mem_empty a ha).elim⟩
  apply ext
  intro A
  constructor
  · intro hA
    obtain ⟨_, _, x, _, he⟩ := mem_sep.mp hA
    exact mem_sing.mpr (he.trans (hv x))
  · intro hA
    obtain rfl := mem_sing.mp hA
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hI.toIsIdealOn.carrier_ne_empty
    exact mem_sep.mpr ⟨mem_power.mpr (Subset.refl _), hI.whole_not_mem, x, hx, (hv x).symm⟩

/-- **Source:** Jech, Chapter 10, immediate successors in Lemma 10.9, p.130.
**Statement:** At its next level a positive class has exactly the two specified children.
**Proof:** A point in a next-level class follows one of the two children of its earlier class.
**Formalization:** Identifies immediate successors by inclusion and the internal successor of the stage. -/
theorem positiveSplitLevel_child_iff {I S c a A B : V} (hI : IsSigmaSaturatedSetIdealOn I S)
    (hc : IsPositiveSplitChoice I S c) (ha : a ∈ˢ cardinalSuccessor (omega : V))
    (hA : A ∈ˢ positiveSplitLevel I S c a) :
    (B ∈ˢ positiveSplitLevel I S c (vsucc a) ∧ B ⊆ˢ A) ↔
      B = value c A ∨ B = diff A (value c A) := by
  classical
  obtain ⟨hAS, hpos, x, hx, he⟩ := mem_sep.mp hA
  constructor
  · rintro ⟨hB, hBA⟩
    obtain ⟨_, _, y, hy, rfl⟩ := mem_sep.mp hB
    have hs := mem_vsucc.mpr (Or.inl (firstUncountable_limit.succ_mem ha))
    have hyA := hBA y (splitTrace_invariants hc hy hs).2.1
    rw [splitTrace_succ (firstUncountable_cardinal.ordinal.mem ha) hs,
      splitTrace_eq_of_mem hc hx (mem_vsucc.mpr (Or.inl ha)) (he ▸ hyA), ← he,
      splitChild, ite_eq_right hpos]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have h := positiveSplitLevel_children hI hc ha hA
    rintro (rfl | rfl)
    · exact ⟨h.1, (hc.2 A (mem_power.mp hAS) hpos).1⟩
    · exact ⟨h.2.1, sep_subset⟩


/-- **Source:** Jech, Chapter 10, bound on branch length in Lemma 10.9, p.130.
**Statement:** No coherent branch of positive classes meets every level below the first uncountable ordinal.
**Proof:** Each successor omits a positive piece, and the omitted pieces at different stages are disjoint.
**Formalization:** Rules out an actual internal function following the tree through all countable ordinals. -/
theorem positiveSplitTree_no_uncountable_branch {I S c f : V} (hI : IsSigmaSaturatedSetIdealOn I S)
    (hc : IsPositiveSplitChoice I S c)
    (hlev : ∀ a, a ∈ˢ cardinalSuccessor (omega : V) → value f a ∈ˢ positiveSplitLevel I S c a)
    (hmono : ∀ a, a ∈ˢ cardinalSuccessor (omega : V) → ∀ b, b ∈ˢ cardinalSuccessor (omega : V) →
      a ∈ˢ b → value f b ⊆ˢ value f a) : False := by
  let K := cardinalSuccessor (omega : V)
  let o : IsOrdinal K := firstUncountable_cardinal.ordinal
  let D := fun a => diff (value f a) (value f (vsucc a))
  apply no_uncountable_disjoint_positive_family hI D
  · intro a ha x hx
    exact (mem_power.mp (mem_sep.mp (hlev a ha)).1) x (mem_diff.mp hx).1
  · intro a ha
    have hA := hlev a ha
    have hAs := firstUncountable_limit.succ_mem ha
    obtain ⟨_, _, y, hy, hY⟩ := mem_sep.mp (hlev (vsucc a) hAs)
    obtain ⟨A, _, hsub, huniq⟩ := positiveSplitLevel_ancestor hI hc hAs (self_mem_vsucc a) (hlev _ hAs)
    have heA := huniq _ hA (hmono a ha _ hAs (self_mem_vsucc a))
    have hlevel := hlev _ hAs
    have hs := mem_vsucc.mpr (Or.inl hAs)
    have hYa : value (positiveSplitTrace I S c y) a = value f a := by
      have hsub' : value f (vsucc a) ⊆ˢ value (positiveSplitTrace I S c y) a :=
        hY ▸ (splitTrace_invariants hc hy hs).2.2 a (self_mem_vsucc a)
      have hpos : ¬ value (positiveSplitTrace I S c y) a ∈ˢ I :=
        fun h => (mem_sep.mp hlevel).2.1 (hI.downwards h hsub')
      have hm : value (positiveSplitTrace I S c y) a ∈ˢ positiveSplitLevel I S c a :=
        mem_sep.mpr ⟨mem_power.mpr (splitTrace_invariants hc hy (mem_vsucc.mpr (Or.inl ha))).1,
          hpos, y, hy, rfl⟩
      exact (huniq _ hm hsub').trans heA.symm
    change ¬ diff (value f a) (value f (vsucc a)) ∈ˢ I
    rw [hY, splitTrace_succ (o.mem ha) hs, hYa]
    exact splitChild_other_positive hc (mem_power.mp (mem_sep.mp hA).1) (mem_sep.mp hA).2.1
  · intro a ha b hb hab y hy hy'
    have hsub : value f b ⊆ˢ value f (vsucc a) := by
      rcases ((o.mem ha).succ.subset_iff (o.mem hb)).mp ((o.mem hb).succ_subset_iff.mpr hab) with he | h
      · rw [he]
        exact Subset.refl _
      · exact hmono _ (firstUncountable_limit.succ_mem ha) _ hb h
    exact (mem_diff.mp hy).2 (hsub y (mem_diff.mp hy').1)


/-- **Source:** Jech, Chapter 10, branch classes in Lemma 10.9 and Exercise 10.2, pp.130, 137.
**Statement:** The terminal null part of a point is contained in every positive class through that point.
**Proof:** The positive class belongs to its trace and occurs strictly before the first null stage.
**Formalization:** Containment is between actual subsets of the original carrier. -/
theorem nullBranchPart_subset_positive_class {I S c a A x : V} (hI : IsSigmaSaturatedSetIdealOn I S)
    (hc : IsPositiveSplitChoice I S c) (ha : a ∈ˢ cardinalSuccessor (omega : V))
    (hA : A ∈ˢ positiveSplitLevel I S c a) (hx : x ∈ˢ A) :
    nullBranchPart I S c x ⊆ˢ A := by
  obtain ⟨hAS, hpos, y, hy, he⟩ := mem_sep.mp hA
  have hxS := mem_power.mp hAS x hx
  have h := nullBranchStage_spec hI hc hxS
  have hs := mem_vsucc.mpr (Or.inl h.1)
  have ha' := mem_vsucc.mpr (Or.inl ha)
  have hvalue : value (positiveSplitTrace I S c x) a = A :=
    (splitTrace_eq_of_mem hc hy ha' (he ▸ hx)).trans he.symm
  rcases (firstUncountable_cardinal.ordinal.mem ha).trichotomy
      (firstUncountable_cardinal.ordinal.mem h.1) with hlt | heq | hgt
  · exact hvalue ▸ (splitTrace_invariants hc hxS hs).2.2 _ hlt
  · exact (hpos (hvalue ▸ heq.symm ▸ h.2.1)).elim
  · have hsub := (splitTrace_invariants hc hxS ha').2.2 _ hgt
    exact (hpos (hI.downwards h.2.1 (hvalue ▸ hsub))).elim

private theorem full_positive_class {I S A Y : V} (hI : IsSigmaSaturatedSetIdealOn I S)
    (hY : ¬ Y ∈ˢ I) (hfull : diff Y A ∈ˢ I) : ¬ A ∈ˢ I := by
  intro hA
  apply hY (hI.downwards (hI.union_mem hA hfull) ?_)
  intro x hx
  classical
  by_cases h : x ∈ˢ A
  · exact mem_binUnion.mpr (Or.inl h)
  · exact mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hx, h⟩))

/-- **Source:** Jech, Chapter 10, positive-intersection branch argument in Exercise 10.2, p.137.
**Statement:** Every positive carrier subset has a positive splitting class that divides it into two positive portions.
**Proof:** If no class divides the subset, it has full relative mass along one child at each successor. At a countable limit intersect the full classes using countable completeness. This would specify a branch of length omega one.
**Formalization:** The argument uses only the sigma-saturated ideal and the original splitting choice. -/
theorem positiveSplitLevel_splits_positive (hAC : AxiomOfChoice V) {I S c Y : V}
    (hI : IsSigmaSaturatedSetIdealOn I S) (hc : IsPositiveSplitChoice I S c)
    (hYS : Y ⊆ˢ S) (hY : ¬ Y ∈ˢ I) :
    ∃ a, a ∈ˢ cardinalSuccessor (omega : V) ∧ ∃ A, A ∈ˢ positiveSplitLevel I S c a ∧
      ¬ inter Y A ∈ˢ I ∧ ¬ diff Y A ∈ˢ I := by
  classical
  let K := cardinalSuccessor (omega : V)
  let o : IsOrdinal K := firstUncountable_cardinal.ordinal
  let P := fun a => ∃ A, A ∈ˢ positiveSplitLevel I S c a ∧ diff Y A ∈ˢ I
  apply Classical.byContradiction
  intro hn
  have hdec : ∀ a, a ∈ˢ K → ∀ A, A ∈ˢ positiveSplitLevel I S c a →
      inter Y A ∈ˢ I ∨ diff Y A ∈ˢ I := by
    intro a ha A hA
    by_cases h : inter Y A ∈ˢ I
    · exact Or.inl h
    · exact Or.inr (Classical.byContradiction (fun hd => hn ⟨a, ha, A, hA, h, hd⟩))
  have hall : ∀ a, a ∈ˢ K → P a := by
    intro a ha
    apply transfinite_induction (fun a => a ∈ˢ K → P a) ?_ ?_ ?_ a (o.mem ha) ha
    · intro _
      have he : diff Y S = empty := by
        apply Subset.antisymm ?_ (empty_subset _)
        intro x hx
        exact ((mem_diff.mp hx).2 (hYS x (mem_diff.mp hx).1)).elim
      refine ⟨S, ?_, he.symm ▸ hI.empty_mem⟩
      rw [positiveSplitLevel_zero hI]
      exact mem_sing.mpr rfl
    · intro a _ ih hsa
      have haK := o.transitive _ _ hsa (self_mem_vsucc a)
      obtain ⟨A, hA, hfull⟩ := ih haK
      have hchild := positiveSplitLevel_children hI hc haK hA
      rcases hdec _ hsa _ hchild.1 with hsmall | hsmall
      · refine ⟨diff A (value c A), hchild.2.1, hI.downwards (hI.union_mem hfull hsmall) ?_⟩
        intro x hx
        obtain ⟨hxY, hxR⟩ := mem_diff.mp hx
        by_cases hxA : x ∈ˢ A
        · have hxL : x ∈ˢ value c A := Classical.byContradiction (fun hl => hxR (mem_diff.mpr ⟨hxA, hl⟩))
          exact mem_binUnion.mpr (Or.inr (mem_inter.mpr ⟨hxY, hxL⟩))
        · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hxY, hxA⟩))
      · exact ⟨value c A, hchild.1, hsmall⟩
    · intro a ha _ ih haK
      obtain ⟨g, _, hg⟩ := hAC.select a (power S)
        (fun b A => A ∈ˢ positiveSplitLevel I S c b ∧ diff Y A ∈ˢ I) (by
          intro b hb
          obtain ⟨A, hA, hfull⟩ := ih b hb (o.transitive _ _ haK hb)
          exact ⟨A, (mem_sep.mp hA).1, hA, hfull⟩)
      let H := image (fun b => diff Y (value g b)) a
      have hH : H ⊆ˢ I := by
        intro B hB
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hB
        exact (hg b hb).2
      have hcH : AtMostCountable H := atMostCountable_image
        (atMostCountable_iff_cardinalLE_omega.mpr (before_firstUncountable_countable hAC haK)) _
      have hsum := hI.countable_union_mem hH hcH
      have hd : ¬ diff Y (sUnion H) ∈ˢ I := by
        intro hd
        exact full_positive_class hI hY hd hsum
      have hne : diff Y (sUnion H) ≠ empty := fun he => hd (he.symm ▸ hI.empty_mem)
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
      have hxS := hYS x (mem_diff.mp hx).1
      let A := value (positiveSplitTrace I S c x) a
      have ha' := mem_vsucc.mpr (Or.inl haK)
      have hv : ∀ b, b ∈ˢ a → value (positiveSplitTrace I S c x) b = value g b := by
        intro b hb
        have hxg : x ∈ˢ value g b := by
          apply Classical.byContradiction
          intro h
          exact (mem_diff.mp hx).2
            (mem_sUnion.mpr ⟨_, mem_image.mpr ⟨b, hb, rfl⟩, mem_diff.mpr ⟨(mem_diff.mp hx).1, h⟩⟩)
        obtain ⟨_, _, y, hy, he⟩ := mem_sep.mp (hg b hb).1
        have hb' := mem_vsucc.mpr (Or.inl (o.transitive _ _ haK hb))
        exact (splitTrace_eq_of_mem hc hy hb' (he ▸ hxg)).trans he.symm
      have hfull : diff Y A ∈ˢ I := by
        apply hI.downwards hsum
        intro y hy
        apply Classical.byContradiction
        intro hsum'
        apply (mem_diff.mp hy).2
        change y ∈ˢ value (positiveSplitTrace I S c x) a
        rw [splitTrace_limit ha' ha]
        refine mem_sep.mpr ⟨hYS y (mem_diff.mp hy).1, ?_⟩
        intro b hb
        rw [hv b hb]
        apply Classical.byContradiction
        intro hyb
        exact hsum' (mem_sUnion.mpr ⟨_, mem_image.mpr ⟨b, hb, rfl⟩, mem_diff.mpr ⟨(mem_diff.mp hy).1, hyb⟩⟩)
      exact ⟨A, mem_sep.mpr ⟨mem_power.mpr (splitTrace_invariants hc hxS ha').1,
        full_positive_class hI hY hfull, x, hxS, rfl⟩, hfull⟩
  obtain ⟨f, _, hf⟩ := hAC.select K (power S)
    (fun a A => A ∈ˢ positiveSplitLevel I S c a ∧ diff Y A ∈ˢ I) (by
      intro a ha
      obtain ⟨A, hA, hd⟩ := hall a ha
      exact ⟨A, (mem_sep.mp hA).1, hA, hd⟩)
  apply positiveSplitTree_no_uncountable_branch hI hc (fun a ha => (hf a ha).1)
  intro a ha b hb hab
  obtain ⟨A, hA, hsub, _⟩ := positiveSplitLevel_ancestor hI hc hb hab (hf b hb).1
  have he : value f a = A := by
    apply Classical.byContradiction
    intro hn
    have hdis := positiveSplitLevel_disjoint hc ha (hf a ha).1 hA hn
    apply hY (hI.downwards (hI.union_mem (hf a ha).2 (hf b hb).2) ?_)
    intro x hx
    by_cases hxa : x ∈ˢ value f a
    · exact mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hx, fun hxb => hdis _ hxa (hsub _ hxb)⟩))
    · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hx, hxa⟩))
  exact he.symm ▸ hsub

end Jech.Chapter10
