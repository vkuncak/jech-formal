import Jech.Chapter08.StationaryRanks
import Jech.Chapter08.TraceCofinality
import Jech.Chapter08.Mahlo

/-!
# The orders of cofinality classes

## Exercise 8.13

**Statement.** If the infinite regular cardinal $\lambda<\kappa$
is the $\alpha$-th infinite regular cardinal, then
$o(E^\kappa_\lambda)=\alpha$.

Here the first infinite regular cardinal is $\omega$, with
index zero. The index of $\lambda$ is the order type of the
regular cardinals strictly below it. This bounded definition
gives the intended enumeration position without postulating a
set or an enumeration of the whole class of regular cardinals.

We prove a slightly stronger fact: every stationary subset of
$E^\kappa_\lambda$ has the same order. This strengthening is
needed in the upper-bound argument. Passing to a stationary
subset can only increase order, because every predecessor of
the larger set remains a predecessor of the smaller one.

<details class="proof" markdown="1">
<summary>Solution by induction on the regular cofinality</summary>

For the lower bound, each smaller regular cofinality class
reflects at every point of the specified cofinality class. Its
known order therefore lies below the order we are calculating.
The supremum of these successor lower bounds is exactly the
index of $\lambda$.

For the upper bound, let $T<S$, where the stationary set $S$
has constant cofinality $\lambda$. Some stationary part of
$T$ must have a constant regular cofinality $\mu<\lambda$.
To see this, suppose that all those parts were nonstationary.
Their union is nonstationary by $\kappa$-completeness, since
there are fewer than $\kappa$ possible $\mu$'s. Choose a
club avoiding that union, and reflect $T$ at a point of $S$
which is also a limit point of this club. A normal cofinal
sequence below that point provides another club consisting of
ordinals with regular cofinality smaller than $\lambda$.
Local stationarity then gives a point in the allegedly avoided
union, a contradiction.

The stationary part of $T$ has its calculated smaller order by
induction. Since restriction can only increase order, this also
bounds $o(T)$. Taking the supremum in the rank recursion proves
the upper bound and completes the equality.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private theorem rankCofinality_le_lt {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive b a hbc hm

/-- **Source:** Jech, Chapter 8, enumeration position in Exercise 8.13, p.104.
**Definition:** The regular-cardinal index of an ordinal is the membership order type of its smaller infinite regular cardinals.
**Rationale:** This is the precise bounded meaning of being the alpha-th regular cardinal.
**Formalization:** Uses the actual Separation carrier and the existing internal order-type construction. -/
noncomputable def regularCardinalIndex (a : V) : V := orderType Mem (regularCardinalsBelow a)

/-- **Source:** Jech, Chapter 8, regular-cardinal indices in Exercise 8.13, p.104.
**Statement:** Every ordinal argument has an ordinal regular-cardinal index.
**Proof:** The smaller regular cardinals inherit its membership well-order.
**Formalization:** No unbounded enumeration or new primitive universe is introduced. -/
theorem regularCardinalIndex_ordinal {a : V} (ha : IsOrdinal a) : IsOrdinal (regularCardinalIndex a) :=
  orderType_isOrdinal (ha.wellOrder.mono sep_subset)

/-- **Source:** Jech, Chapter 8, bounded regular enumeration in Exercise 8.13, p.104.
**Statement:** An ordinal's regular-cardinal index is at most that ordinal.
**Proof:** The inherited order type of a subset of an ordinal is at most the ordinal.
**Formalization:** The comparison is actual ordinal inclusion. -/
theorem regularCardinalIndex_le {a : V} (ha : IsOrdinal a) : regularCardinalIndex a ⊆ˢ a :=
  orderType_subset_ordinal_le ha sep_subset

/-- **Source:** Jech, Chapter 8, initial segments of the regular enumeration, p.104.
**Statement:** The initial segment of the smaller regular cardinals at an ordinal is exactly the regular cardinals below that ordinal.
**Proof:** Expand the two membership conditions and use the given inclusion of bounds.
**Formalization:** Identifies the actual internal initial-segment carriers. -/
theorem regularCardinalsBelow_initialSegment {a b : V} (hab : a ⊆ˢ b) :
    initialSegment Mem (regularCardinalsBelow b) a = regularCardinalsBelow a := by
  apply ext
  intro x
  rw [mem_initialSegment, mem_regularCardinalsBelow, mem_regularCardinalsBelow]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hab x h.1, h.2⟩, h.1⟩⟩

/-- **Source:** Jech, Chapter 8, positions in the regular enumeration, p.104.
**Statement:** The members of a regular-cardinal index are exactly the indices of the smaller regular cardinals.
**Proof:** Identify the order type with its set of initial-segment types and rewrite each initial segment.
**Formalization:** Gives both surjectivity onto the index and the exact smaller-cardinal witness. -/
theorem mem_regularCardinalIndex {a b : V} (ha : IsOrdinal a) :
    b ∈ˢ regularCardinalIndex a ↔
      ∃ l, l ∈ˢ a ∧ IsRegularCardinal l ∧ b = regularCardinalIndex l := by
  have hW : IsWellOrderOn Mem (regularCardinalsBelow a) := ha.wellOrder.mono sep_subset
  rw [regularCardinalIndex, orderType_eq_initialSegmentTypes hW,
    mem_initialSegmentTypes]
  constructor
  · rintro ⟨l, hl, he⟩
    have hd := mem_regularCardinalsBelow.mp hl
    rw [regularCardinalsBelow_initialSegment (ha.subset_of_mem hd.1)] at he
    exact ⟨l, hd.1, hd.2, he⟩
  · rintro ⟨l, hl, hr, he⟩
    refine ⟨l, mem_regularCardinalsBelow.mpr ⟨hl, hr⟩, ?_⟩
    rw [regularCardinalsBelow_initialSegment (ha.subset_of_mem hl)]
    exact he

/-- **Source:** Jech, Chapter 8, increasing regular indices in Exercise 8.13, p.104.
**Statement:** A regular cardinal below an ordinal has strictly smaller index than that ordinal.
**Proof:** Its own index is one of the positions in the upper index.
**Formalization:** The upper bound need only be an ordinal. -/
theorem regularCardinalIndex_lt {l a : V} (hl : IsRegularCardinal l) (ha : IsOrdinal a)
    (hla : l ∈ˢ a) : regularCardinalIndex l ∈ˢ regularCardinalIndex a :=
  (mem_regularCardinalIndex ha).mpr ⟨l, hla, hl, rfl⟩

/-- **Source:** Jech, Chapter 8, stationary restriction in the rank calculation, pp.100,104.
**Statement:** A predecessor comparison remains true when the upper stationary set is restricted to a stationary subset.
**Proof:** The exceptional difference for the restricted set is contained in the original nonstationary difference.
**Formalization:** Both stationary-domain requirements and ideal downward closure are explicit. -/
theorem StationaryBelow.restrict_target {k T S A : V} (h : StationaryBelow k T S)
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hA : IsStationary k A) (hAS : A ⊆ˢ S) :
    StationaryBelow k T A := by
  refine ⟨h.1, hA, (nonstationaryIdeal_isIdeal hk hu).downwards h.2.2 ?_⟩
  intro x hx
  exact mem_diff.mpr ⟨hAS x (mem_diff.mp hx).1, (mem_diff.mp hx).2⟩

/-- **Source:** Jech, Chapter 8, stationary-rank upper bounds in Exercise 8.13, p.104.
**Statement:** Restricting to a stationary subset can only increase stationary order.
**Proof:** Every predecessor of the larger set is a predecessor of the smaller set; compare the two rank recursion suprema.
**Formalization:** Proves ordinal inclusion between the actual constructed ranks. -/
theorem stationaryRank_antitone (hAC : AxiomOfChoice V) {k S T : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k)
    (hS : IsStationary k S) (hT : IsStationary k T) (hST : S ⊆ˢ T) :
    stationaryRank hAC hk hu T ⊆ˢ stationaryRank hAC hk hu S := by
  rw [stationaryRank_equation hAC hk hu hT]
  intro x hx
  obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hU
  have hAS := (mem_stationaryPredecessors.mp hA).restrict_target hk hu hS hST
  exact (IsOrdinal.succ_subset_iff (stationaryRank_ordinal hAC hk hu hS)).mpr
    (stationaryRank_strict hAC hk hu hAS) _ hxU

/-- **Source:** Jech, Chapter 8, local club used in Exercise 8.13, p.104.
**Statement:** Below every ordinal of uncountable cofinality there is a club whose points have regular cofinality strictly smaller than the ambient cofinality.
**Proof:** Take the normal image of the positive-limit index club; continuity identifies each value's cofinality with its index's cofinality.
**Formalization:** Constructs an actual club and derives regularity from the positive-limit cofinality theorem. -/
theorem club_of_smaller_cofinalities {a : V} (ha : IsLimitOrdinal a) (han : a ≠ empty)
    (hu : (omega : V) ∈ˢ cofinality a) :
    ∃ C, IsClub a C ∧ ∀ x, x ∈ˢ C →
      IsRegularCardinal (cofinality x) ∧ cofinality x ∈ˢ cofinality a := by
  have hc := cofinality_regular ha han
  obtain ⟨f, hf⟩ := normal_cofinal_sequence_exists ha han
  have hL := isClub_limitPoints hc hu (isClub_whole hf.cofinal.2.1).unbounded
  refine ⟨image (value f) (limitPoints (cofinality a) (cofinality a)), hf.club_image ha.1 hL, ?_⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  have hd := mem_limitPoints.mp hi
  have hv := hf.limit_value_cofinality ha.1 hd.1 hd.2.1 hd.2.2.1
  refine ⟨cofinality_regular hv.1 hv.2.1, ?_⟩
  rw [hv.2.2]
  exact rankCofinality_le_lt (cofinality_isCardinal hd.2.1 hd.2.2.1).ordinal
    (hc.1.ordinal.mem hd.1) hc.1.ordinal (cofinality_le hd.2.1 hd.2.2.1) hd.1

/-- **Source:** Jech, Chapter 8, upper-bound induction for Exercise 8.13, p.104.
**Statement:** A predecessor of a stationary constant-cofinality set has a stationary part of some smaller regular cofinality.
**Proof:** Otherwise the union of all smaller-cofinality parts is nonstationary; reflect at a point of the upper set which is a limit point of an avoiding club, and intersect locally with the club of smaller cofinalities.
**Formalization:** The possible smaller cofinalities form an actual family of cardinality below k; its nonstationary union uses the explicit Choice-based completeness theorem. -/
theorem stationaryBelow_lower_cofinality_piece (hAC : AxiomOfChoice V) {k l T S : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hl : IsRegularCardinal l) (hlk : l ∈ˢ k)
    (hTS : StationaryBelow k T S) (hS : S ⊆ˢ cofinalityClass k l) :
    ∃ m, m ∈ˢ l ∧ IsRegularCardinal m ∧ IsStationary k (inter T (cofinalityClass k m)) := by
  classical
  apply Classical.byContradiction
  intro hnone
  let H := image (fun m => inter T (cofinalityClass k m)) (regularCardinalsBelow l)
  have hHI : H ⊆ˢ nonstationaryIdeal k := by
    intro U hU
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hU
    have hd := mem_regularCardinalsBelow.mp hm
    exact mem_nonstationaryIdeal.mpr ⟨Subset.trans (inter_subset_left _ _) hTS.1.subset,
      fun hs => hnone ⟨m, hd.1, hd.2, hs⟩⟩
  have hHl : CardinalLE H l :=
    ((cardinality_le_iff hAC).mp (cardinality_image_le hAC (regularCardinalsBelow l)
      (fun m => inter T (cofinalityClass k m)))).trans (cardinalLE_of_subset sep_subset)
  have hlkCard := (cardinalLT_iff_mem_of_cardinals hl.1 hk.1).mpr hlk
  have hHsmall : CardinalLT H k := cardinalLT_iff.mpr
    ⟨hHl.trans hlkCard.1, fun h => (cardinalLT_iff.mp hlkCard).2 (h.trans hHl)⟩
  have hN := (nonstationaryIdeal_kappaComplete hAC hk hu).small_union_mem hHI hHsmall
  have hNd := mem_nonstationaryIdeal.mp hN
  obtain ⟨D, hD, hav⟩ := (nonstationary_iff_avoidingClub hNd.1).mp hNd.2
  obtain ⟨_, _, C, hC, hreflect⟩ := stationaryBelow_iff_club.mp hTS
  have hLD := isClub_limitPoints hk hu hD.unbounded
  obtain ⟨a, haS, haCD⟩ := hTS.2.1.meets _ (hC.inter hLD hk hu)
  have haC := (mem_inter.mp haCD).1
  have haD := mem_limitPoints.mp (mem_inter.mp haCD).2
  have htr := mem_stationaryTrace.mp (hreflect a haS haC)
  have hal := (mem_cofinalityClass.mp (hS a haS)).2
  have hDa := hD.toIsClosedIn.club_below_limitPoint hk.1.ordinal haD.1 haD.2
  obtain ⟨L, hL, hLcof⟩ := club_of_smaller_cofinalities haD.2.1 haD.2.2.1 htr.2.1
  obtain ⟨x, hxT, hxDL⟩ := htr.2.2.meets _
    (hDa.inter_ordinal hL haD.2.1 haD.2.2.1 htr.2.1)
  have hxD := (mem_inter.mp (mem_inter.mp hxDL).1).1
  have hxcof := hLcof x (mem_inter.mp hxDL).2
  have hxcl : cofinality x ∈ˢ l := hal ▸ hxcof.2
  apply hav x ?_ hxD
  refine mem_sUnion.mpr ⟨inter T (cofinalityClass k (cofinality x)),
    mem_image.mpr ⟨cofinality x, mem_regularCardinalsBelow.mpr ⟨hxcl, hxcof.1⟩, rfl⟩, ?_⟩
  exact mem_inter.mpr ⟨(mem_inter.mp hxT).1,
    mem_cofinalityClass.mpr ⟨hTS.1.subset x (mem_inter.mp hxT).1, rfl⟩⟩

/-- **Source:** Jech, Chapter 8, Exercise 8.13 and the rank examples on p.100.
**Statement:** Every stationary subset of the fixed regular-cofinality class has order equal to the index of that regular cardinal.
**Proof:** Induct on the cofinality: smaller cofinality classes give every required lower bound, while each predecessor has a stationary piece of smaller cofinality and is bounded by that piece's inductively calculated rank.
**Formalization:** The induction proves both inclusions between actual internal ordinal ranks and bounded regular-cardinal order types. -/
theorem stationaryRank_cofinality_subset (hAC : AxiomOfChoice V) {k l S : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hl : IsRegularCardinal l) (hlk : l ∈ˢ k)
    (hS : IsStationary k S) (hSE : S ⊆ˢ cofinalityClass k l) :
    stationaryRank hAC hk hu S = regularCardinalIndex l := by
  have hall : ∀ a, IsOrdinal a → IsRegularCardinal a → a ∈ˢ k →
      ∀ A, IsStationary k A → A ⊆ˢ cofinalityClass k a →
        stationaryRank hAC hk hu A = regularCardinalIndex a := by
    apply ordinal_induction
    intro a hao ih har hak A hA hAE
    apply Subset.antisymm
    · rw [stationaryRank_equation hAC hk hu hA]
      intro x hx
      obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hB
      have hTA := mem_stationaryPredecessors.mp hT
      obtain ⟨m, hma, hmr, hpart⟩ :=
        stationaryBelow_lower_cofinality_piece hAC hk hu har hak hTA hAE
      have hmk := hk.1.ordinal.transitive a m hak hma
      have he := ih m hma hmr hmk _ hpart (inter_subset_right _ _)
      have hle := stationaryRank_antitone hAC hk hu hpart hTA.1 (inter_subset_left _ _)
      rw [he] at hle
      have hmidx := regularCardinalIndex_lt hmr hao hma
      have hlt := rankCofinality_le_lt (stationaryRank_ordinal hAC hk hu hTA.1)
        (regularCardinalIndex_ordinal hmr.1.ordinal) (regularCardinalIndex_ordinal hao) hle hmidx
      exact (IsOrdinal.succ_subset_iff (regularCardinalIndex_ordinal hao)).mpr hlt _ hxB
    · intro x hx
      obtain ⟨m, hma, hmr, he⟩ := (mem_regularCardinalIndex hao).mp hx
      have hmk := hk.1.ordinal.transitive a m hak hma
      have hEm := isStationary_cofinalityClass hk hmr hmk
      have hmA := (cofinalityClass_stationaryBelow hk hmr har hma hak).restrict_target hk hu hA hAE
      have hlt := stationaryRank_strict hAC hk hu hmA
      rw [ih m hma hmr hmk _ hEm (Subset.refl _)] at hlt
      exact he.symm ▸ hlt
  exact hall l hl.1.ordinal hl hlk S hS hSE

/-- **Source:** Jech, Chapter 8, Exercise 8.13, p.104.
**Statement:** The order of a regular cofinality class is the regular cardinal's enumeration index.
**Proof:** Apply the stronger stationary-subset calculation to the whole stationary class.
**Formalization:** Includes the omega case, whose regular index is zero. -/
theorem stationaryRank_cofinality (hAC : AxiomOfChoice V) {k l : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hl : IsRegularCardinal l) (hlk : l ∈ˢ k) :
    stationaryRank hAC hk hu (cofinalityClass k l) = regularCardinalIndex l :=
  stationaryRank_cofinality_subset hAC hk hu hl hlk (isStationary_cofinalityClass hk hl hlk) (Subset.refl _)

/-- **Source:** Jech, Chapter 8, complete Exercise 8.13, p.104.
**Statement:** If lambda is the alpha-th infinite regular cardinal below the ambient regular uncountable cardinal, its cofinality class has order alpha.
**Proof:** Substitute the stated enumeration index into the cofinality-class rank formula.
**Formalization:** Being the alpha-th regular is expressed by the proved bounded order type, not an assumed rank formula. -/
theorem exercise_8_13 (hAC : AxiomOfChoice V) {k l a : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hl : IsRegularCardinal l) (hlk : l ∈ˢ k)
    (hindex : regularCardinalIndex l = a) :
    stationaryRank hAC hk hu (cofinalityClass k l) = a :=
  (stationaryRank_cofinality hAC hk hu hl hlk).trans hindex

end Jech.Chapter08
