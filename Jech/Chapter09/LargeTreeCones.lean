import Jech.Chapter09.RegularTreeBounds
import Jech.Chapter09.SmallSetRemoval

/-!
# Nodes with many successors in a large set

## Large cones meet every level

Let a tree have levels of size below a regular uncountable cardinal
$\kappa$, and let $H$ be a set of $\kappa$ nodes. For each node $x$,
consider its strict successors in $H$. Call its cone large when that
successor set has size $\kappa$.

At every level $\alpha<\kappa$, some node has a large cone. First
remove from $H$ all nodes at levels at most $\alpha$. These form a
smaller set: there are fewer than $\kappa$ such levels, and regularity
bounds their union. The remaining nodes still have size $\kappa$.
Send each one to its unique ancestor on level $\alpha$. This is an
actual function into the smaller level, so one fibre has full size.
That fibre is contained in the corresponding strict successor cone.

This argument makes precise the level-meeting assertion in the proof
of Lemma 9.26(i). It does not assume any homogeneity. Homogeneity will
be used separately to show that two nodes with large cones must be
comparable.

## Choosing labels farther along

If a carrier is injected into an infinite cardinal $\kappa$, a
full-sized subset has labels above every given label below $\kappa$.
Otherwise all its labels would lie in one smaller successor ordinal,
giving an injection of $\kappa$ into a smaller ordinal and contradicting
initiality.

Only finitely many successive uses of this fact are needed in the
tree proof. They produce three increasing labels alternating between
two large cones; no infinite or simultaneous choice is hidden there.

<details class="proof" markdown="1">
<summary>The internal level family and ancestor fibres</summary>

The nodes up to level $\alpha$ are exactly the union of the internal
family of levels indexed by $\alpha+1$. Its family size and every
member size are below $\kappa$, so regular small-union closure applies.
The strict successor bound $\alpha+1<\kappa$ follows from the limit
nature of an infinite cardinal.

A remaining node has height strictly above $\alpha$, by ordinal
comparison. Its canonical ancestor is therefore a strict predecessor
and has height exactly $\alpha$. The graph of this ancestor assignment
is typed into the actual level set. A full fibre gives the lower size
bound for its cone; containment in $H$ gives the upper bound, and
Cantor–Bernstein supplies an actual bijection.

For the label statement, the contrary bound produces the graph of the
label assignment restricted to the full-sized subset, with range in
the alleged smaller successor bound. Its injectivity follows from the
given label injection, producing the forbidden cardinal comparison.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private theorem cones_small_iff (hAC : AxiomOfChoice V) {X k : V} (hk : IsCardinal k) :
    CardinalLT X k ↔ cardinality hAC X ∈ˢ k := by
  rw [← cardinality_lt_iff hAC, cardinality_of_cardinal hAC hk]

private theorem cones_le_lt {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc hm

/-- **Source:** Jech, Chapter 9, the initial levels discarded in Lemma 9.26(i), p.120.
**Definition:** Retain nodes whose height is at most the given level.
**Rationale:** Removing these nodes leaves only strict extensions of nodes on that level.
**Formalization:** The height test is membership in the actual successor ordinal, inside a separated subset of the original carrier. -/
noncomputable def treeInitialLevels (r : V → V → Prop) (T a : V) : V :=
  sep T (fun t => nodeHeight r T t ∈ˢ vsucc a)

/-- **Source:** Jech, Chapter 9, smallness of bounded initial levels in Lemma 9.26(i), p.120.
**Statement:** At a regular infinite cardinal, the union of small levels up through any smaller ordinal level is smaller than the cardinal.
**Proof:** Identify the separated carrier with the actual union of the levels indexed by the successor ordinal and apply regular small-union closure.
**Formalization:** The index successor is proved smaller by infinite-cardinal limit closure, and the cardinal estimates use explicit AC. -/
theorem treeInitialLevels_small (hAC : AxiomOfChoice V) {r : V → V → Prop} {T k a : V}
    (hk : IsRegularCardinal k) (ha : a ∈ˢ k)
    (hlevels : ∀ b, b ∈ˢ k → CardinalLT (treeLevel r T b) k) :
    CardinalLT (treeInitialLevels r T a) k := by
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  have hsucc := hlim.succ_mem ha
  have heq : treeInitialLevels r T a = sUnion (image (treeLevel r T) (vsucc a)) := by
    apply ext
    intro t
    constructor
    · intro ht
      have ht' := mem_sep.mp ht
      exact mem_sUnion.mpr ⟨treeLevel r T (nodeHeight r T t),
        mem_image.mpr ⟨nodeHeight r T t, ht'.2, rfl⟩, mem_treeLevel.mpr ⟨ht'.1, rfl⟩⟩
    · intro ht
      obtain ⟨L, hL, htL⟩ := mem_sUnion.mp ht
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hL
      have ht' := mem_treeLevel.mp htL
      exact mem_sep.mpr ⟨ht'.1, ht'.2.symm ▸ hb⟩
  rw [heq]
  apply (cones_small_iff hAC hk.1).mpr
  apply regular_smallUnion_closed hAC hk
  · exact cones_le_lt (cardinality_isCardinal hAC _).ordinal
      (cardinality_isCardinal hAC (vsucc a)).ordinal hk.1.ordinal
      (cardinality_image_le hAC (vsucc a) (treeLevel r T))
      (cardinality_ordinal_lt hAC hk.1.ordinal hsucc)
  · intro L hL
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hL
    exact (cones_small_iff hAC hk.1).mp (hlevels b (hk.1.ordinal.transitive _ _ hsucc hb))

/-- **Source:** Jech, Chapter 9, successor cones in the proof of Lemma 9.26(i), p.120.
**Definition:** The strict successors of a node lying in a given set of nodes.
**Rationale:** Their cardinality measures how much of the large set lies above the node.
**Formalization:** The cone is an actual separated subset of the given node set. -/
noncomputable def treeSuccessorsIn (r : V → V → Prop) (H x : V) : V :=
  sep H (fun t => r x t)

/-- **Source:** Jech, Chapter 9, the set B in the proof of Lemma 9.26(i), p.120.
**Definition:** Retain precisely the tree nodes whose strict successor cone in H has the full specified cardinality.
**Rationale:** Small levels force this set to meet every level; homogeneity will force it to be a chain.
**Formalization:** Full size is witnessed by the established internal equinumerosity predicate, and the resulting node set is bounded by the original carrier. -/
noncomputable def largeTreeCones (r : V → V → Prop) (T H k : V) : V :=
  sep T (fun x => EquinumerousSets (treeSuccessorsIn r H x) k)

/-- **Source:** Jech, Chapter 9, the level-meeting assertion for B in Lemma 9.26(i), p.120.
**Statement:** Every level below the regular uncountable cardinal has a node whose strict successor cone in a full-sized node set has full cardinality.
**Proof:** Remove the small bounded initial levels, map remaining nodes to their canonical level ancestor, and take a full fibre of that map into the smaller level.
**Formalization:** The ancestor map and full fibre are actual internal graphs and subsets; strictness of the successors is derived from removal of the entire closed initial segment. -/
theorem largeTreeCones_meets_level (hAC : AxiomOfChoice V)
    {r : V → V → Prop} {T H k a : V} (hk : IsRegularCardinal k)
    (hω : (omega : V) ∈ˢ k) (hT : IsTreeOn r T)
    (hH : H ⊆ˢ T) (hsize : EquinumerousSets H k)
    (hlevels : ∀ b, b ∈ˢ k → CardinalLT (treeLevel r T b) k) (ha : a ∈ˢ k) :
    ∃ x, x ∈ˢ largeTreeCones r T H k ∧ nodeHeight r T x = a := by
  let D := diff H (treeInitialLevels r T a)
  have hDsize : EquinumerousSets D k :=
    full_cardinal_size_diff_small hAC hk.1 hω hsize (treeInitialLevels_small hAC hk ha hlevels)
  have hanc : ∀ t, t ∈ˢ D →
      treeAncestor r T t a ∈ˢ treeLevel r T a ∧ r (treeAncestor r T t a) t := by
    intro t ht
    have ht' := mem_diff.mp ht
    have htT := hH t ht'.1
    have hno : ¬ nodeHeight r T t ∈ˢ vsucc a :=
      fun h => ht'.2 (mem_sep.mpr ⟨htT, h⟩)
    have habove : a ∈ˢ nodeHeight r T t := by
      rcases (hk.1.ordinal.mem ha).trichotomy (nodeHeight_ordinal hT htT) with h | he | h
      · exact h
      · exact (hno (mem_vsucc.mpr (Or.inr he.symm))).elim
      · exact (hno (mem_vsucc.mpr (Or.inl h))).elim
    have hs := treeAncestor_spec hT htT (hk.1.ordinal.mem ha)
      ((nodeHeight_ordinal hT htT).subset_of_mem habove)
    exact ⟨mem_treeLevel.mpr ⟨hs.1, hs.2.1⟩,
      (mem_initialSegment.mp (treeAncestor_below hT htT habove)).2⟩
  let g := graph D (fun t => treeAncestor r T t a)
  have hg : IsFunctionFrom g D (treeLevel r T a) :=
    graph_isFunctionFrom (fun t ht => (hanc t ht).1)
  obtain ⟨x, hxLevel, hFsize⟩ := regular_function_full_fibre hAC hk hDsize hg (hlevels a ha)
  have hFC : sep D (fun t => value g t = x) ⊆ˢ treeSuccessorsIn r H x := by
    intro t ht
    have ht' := mem_sep.mp ht
    have he : treeAncestor r T t a = x := (value_graph_on D _ ht'.1).symm.trans ht'.2
    exact mem_sep.mpr ⟨(mem_diff.mp ht'.1).1, he ▸ (hanc t ht'.1).2⟩
  have hCsize : EquinumerousSets (treeSuccessorsIn r H x) k :=
    cantor_bernstein ((cardinalLE_of_subset sep_subset).trans hsize.cardinalLE)
      (hFsize.symm.cardinalLE.trans (cardinalLE_of_subset hFC))
  exact ⟨x, mem_sep.mpr ⟨(mem_treeLevel.mp hxLevel).1, hCsize⟩,
    (mem_treeLevel.mp hxLevel).2⟩

/-- **Source:** Jech, Chapter 9, cofinality of the large-cone nodes in Lemma 9.26(i), p.120.
**Statement:** In a tree of the stated height, the height image of the large-cone set is exactly the full cardinal.
**Proof:** The preceding theorem supplies every level; node membership in the original tree bounds every height above.
**Formalization:** This is equality of the actual internal Replacement image with the height ordinal. -/
theorem largeTreeCones_height_image (hAC : AxiomOfChoice V)
    {r : V → V → Prop} {T H k : V} (hk : IsRegularCardinal k)
    (hω : (omega : V) ∈ˢ k) (hT : IsTreeOn r T) (hheight : treeHeight r T = k)
    (hH : H ⊆ˢ T) (hsize : EquinumerousSets H k)
    (hlevels : ∀ b, b ∈ˢ k → CardinalLT (treeLevel r T b) k) :
    image (nodeHeight r T) (largeTreeCones r T H k) = k := by
  apply ext
  intro a
  constructor
  · intro ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact hheight ▸ nodeHeight_mem_treeHeight (mem_sep.mp hx).1
  · intro ha
    obtain ⟨x, hx, he⟩ := largeTreeCones_meets_level hAC hk hω hT hH hsize hlevels ha
    exact mem_image.mpr ⟨x, hx, he.symm⟩

/-- **Source:** Jech, Chapter 9, choosing three increasing labels from large cones in Lemma 9.26(i), p.120.
**Statement:** An injectively labeled full-sized subset has a label strictly above every specified smaller ordinal label.
**Proof:** Otherwise its restricted label graph would inject the full cardinal into the smaller successor of the alleged bound, contradicting initiality.
**Formalization:** This finite-witness lemma requires no AC beyond the supplied injection and equinumerosity graphs. -/
theorem full_cardinal_subset_above_label {k T S e b : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (he : IsInjectionFrom e T k)
    (hS : S ⊆ˢ T) (hsize : EquinumerousSets S k) (hb : b ∈ˢ k) :
    ∃ x, x ∈ˢ S ∧ b ∈ˢ value e x := by
  apply Classical.byContradiction
  intro hnone
  have hlim := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hω)
  have hmap : ∀ x, x ∈ˢ S → value e x ∈ˢ vsucc b := by
    intro x hx
    rcases (hk.ordinal.mem (function_value_mem he.1 (hS x hx))).trichotomy
      (hk.ordinal.mem hb) with h | h | h
    · exact mem_vsucc.mpr (Or.inl h)
    · exact mem_vsucc.mpr (Or.inr h)
    · exact (hnone ⟨x, hx, h⟩).elim
  have hi : CardinalLE S (vsucc b) :=
    ⟨graph S (value e), graph_isInjectionFrom hmap
      (fun x y hx hy heq => he.value_injective (hS x hx) (hS y hy) heq)⟩
  exact hk.not_cardinalLE_smaller (hlim.succ_mem hb) (hsize.symm.cardinalLE.trans hi)

end Jech.Chapter09

