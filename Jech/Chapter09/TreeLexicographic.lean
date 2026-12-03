import Jech.Chapter09.OrdinalLexicographic
import Jech.Chapter09.TreeHistories

/-!
# A linear order extending a tree

## Closed histories with an end marker

Lemma 9.26(i) compares incomparable tree nodes at the first level where
their histories differ. Include the final node itself in each history:
this also distinguishes different nodes at a limit level when their
strict predecessor sets happen to agree.

Suppose the actual node carrier is injected into an ordinal $k$, and
all node heights are below $k$. For a node $t$, record the ordinal label
of its ancestor at every level up to and including its own height.
To compare these variable-length histories in one function space, add
one to each recorded label and put zero at all later positions. The
result is an actual function from $k$ into $k+1$. Zero serves only as
an end marker; recorded labels are positive.

The lexicographic order of these graphs is a linear order of the
original node carrier. It extends the tree order: an earlier node's
record ends while the later node's record continues. For incomparable
nodes, the deciding coordinate occurs on both closed histories.

## Ordered cones above incomparable nodes

The crucial feature is that extensions preserve a history's earlier
entries. If incomparable $x,y$ satisfy $x\prec y$, and $u,v$ extend
$x,y$ respectively, then $u\prec v$. The first coordinate distinguishing
$x$ and $y$ remains unchanged in their two extensions.

This separation of the two cones is stronger than merely extending
the partial order. It is the property that makes the weak-compactness
coloring contradiction work: alternating ordinal labels from the two
large cones would have inconsistent colors.

<details class="proof" markdown="1">
<summary>Injectivity, linearity, and cone separation</summary>

The nonzero positions of a code are precisely the closed history
positions. Equal codes therefore have equal heights. Their values at
the common final height identify their node labels, and injectivity of
the supplied label graph identifies the nodes. Pull back the proved
ordinal-function lexicographic order through this injective assignment.

Ancestor coherence proves agreement of codes along a shared closed
history. At the successor of an earlier node's height, its own code
has ended and a strict extension's code has a positive value. This
proves extension of the tree order.

Suppose a deciding coordinate for $x\prec y$ came after $x$ had ended.
All earlier coordinates agree, including the final position of $x$.
The label there would identify $x$ with the corresponding ancestor of
$y$, contrary to incomparability. The deciding coordinate cannot come
after $y$ has ended either, since no ordinal is below the zero end
marker. Hence the coordinate is on both histories. Coherence now
preserves it and all preceding agreements when passing to extensions.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

open scoped Classical

private theorem lex_mem_succ_subset {a b : V} (hb : IsOrdinal b)
    (h : a ∈ˢ vsucc b) : a ⊆ˢ b := by
  rcases mem_vsucc.mp h with h | rfl
  · exact hb.subset_of_mem h
  · exact Subset.refl _

private theorem lex_subset_mem_succ {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (h : a ⊆ˢ b) : a ∈ˢ vsucc b := by
  rcases (ha.subset_iff hb).mp h with he | hm
  · exact mem_vsucc.mpr (Or.inr he)
  · exact mem_vsucc.mpr (Or.inl hm)

private theorem lex_le_lt {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc hm

private theorem lex_succ_injective {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (he : vsucc a = vsucc b) : a = b := by
  have h := congrArg sUnion he
  rwa [ha.union_succ, hb.union_succ] at h

/-- **Source:** Jech, Chapter 9, the closed-history comparison in Lemma 9.26(i), p.120.
**Definition:** Code a node's labeled closed history in the common ordinal domain, using successor labels on the history and zero afterward.
**Rationale:** A positive-label and zero-end-marker convention lets ordinary lexicographic order compare histories of different lengths.
**Formalization:** This is an actual internal graph; the supplied label map is itself an internal function graph. -/
noncomputable def treeLexCode (r : V → V → Prop) (T k e t : V) : V :=
  graph k (fun a => if a ∈ˢ vsucc (nodeHeight r T t)
    then vsucc (value e (treeAncestor r T t a)) else empty)

/-- **Source:** Jech, Chapter 9, evaluation of the history comparison code in Lemma 9.26(i).
**Statement:** At a position in the common domain, the code reads the successor ancestor label or the zero end marker according to closed-history membership.
**Proof:** Evaluate the defining internal graph.
**Formalization:** No tree or label-map assumptions are needed for this exact evaluation equation. -/
theorem treeLexCode_value {r : V → V → Prop} {T k e t a : V} (ha : a ∈ˢ k) :
    value (treeLexCode r T k e t) a =
      if a ∈ˢ vsucc (nodeHeight r T t)
      then vsucc (value e (treeAncestor r T t a)) else empty :=
  value_graph_on _ _ ha

/-- **Source:** Jech, Chapter 9, exact history positions in the comparison used in Lemma 9.26(i).
**Statement:** A code value is nonzero exactly on the node's closed-history positions.
**Proof:** A successor set is nonempty, whereas every other position has the zero end marker.
**Formalization:** This records the actual domain cutoff needed to recover the node height from its code. -/
theorem treeLexCode_nonzero_iff {r : V → V → Prop} {T k e t a : V} (ha : a ∈ˢ k) :
    value (treeLexCode r T k e t) a ≠ empty ↔ a ∈ˢ vsucc (nodeHeight r T t) := by
  rw [treeLexCode_value ha]
  by_cases hp : a ∈ˢ vsucc (nodeHeight r T t)
  · rw [ite_eq_left hp]
    exact ⟨fun _ => hp, fun _ => vsucc_ne_empty _⟩
  · rw [ite_eq_right hp]
    exact ⟨fun h => (h rfl).elim, fun h => (hp h).elim⟩

/-- **Source:** Jech, Chapter 9, distinguishing final nodes in the history comparison of Lemma 9.26(i).
**Statement:** At its own height a node's code records its own successor label.
**Proof:** The final height belongs to the closed history, and the canonical ancestor there is the node itself.
**Formalization:** Including this final value distinguishes even nodes with identical strict predecessor histories. -/
theorem treeLexCode_self {r : V → V → Prop} {T k e t : V}
    (ht : nodeHeight r T t ∈ˢ k) :
    value (treeLexCode r T k e t) (nodeHeight r T t) = vsucc (value e t) := by
  rw [treeLexCode_value ht, ite_eq_left (self_mem_vsucc _), treeAncestor_self]

/-- **Source:** Jech, Chapter 9, bounded ordinal history labels in Lemma 9.26(i), p.120.
**Statement:** A node's comparison code is an internal function into the successor of the label ordinal.
**Proof:** Ancestor readings are tree nodes, their supplied labels lie below the ordinal, and each successor label is at most that ordinal; zero also lies in the successor carrier.
**Formalization:** The full graph has the exact common domain, with a proved internal range bound. -/
theorem treeLexCode_function {r : V → V → Prop} {T k e t : V}
    (hT : IsTreeOn r T) (hk : IsOrdinal k) (he : IsFunctionFrom e T k) (ht : t ∈ˢ T) :
    IsFunctionFrom (treeLexCode r T k e t) k (vsucc k) := by
  apply graph_isFunctionFrom
  intro a ha
  change (if _ then _ else empty) ∈ˢ vsucc k
  split
  · rename_i hp
    have hanc := treeAncestor_spec hT ht (hk.mem ha)
      (lex_mem_succ_subset (nodeHeight_ordinal hT ht) hp)
    have hl := function_value_mem he hanc.1
    exact lex_subset_mem_succ (hk.mem hl).succ hk (hk.succ_subset_iff.mpr hl)
  · exact lex_subset_mem_succ ordinal_empty hk (empty_subset k)

/-- **Source:** Jech, Chapter 9, coherence of the history order in Lemma 9.26(i), p.120.
**Statement:** Along a shared tree history, the two codes agree at every position on the earlier closed history.
**Proof:** The position is on both histories and the canonical ancestor readings agree there.
**Formalization:** The comparison is exact equality of evaluated internal graph values. -/
theorem treeLexCode_coherent {r : V → V → Prop} {T k e s t a : V}
    (hT : IsTreeOn r T) (hk : IsOrdinal k) (hs : s ∈ˢ T) (ht : t ∈ˢ T)
    (hst : s = t ∨ r s t) (ha : a ∈ˢ k) (hp : a ∈ˢ vsucc (nodeHeight r T s)) :
    value (treeLexCode r T k e s) a = value (treeLexCode r T k e t) a := by
  have hle := lex_mem_succ_subset (nodeHeight_ordinal hT hs) hp
  have hpt := lex_subset_mem_succ (hk.mem ha) (nodeHeight_ordinal hT ht)
    (Subset.trans hle (tree_history_height_mono hT hs ht hst))
  rw [treeLexCode_value ha, treeLexCode_value ha, ite_eq_left hp, ite_eq_left hpt,
    treeAncestor_coherence hT hs ht hst (hk.mem ha) hle]

/-- **Source:** Jech, Chapter 9, distinct node histories in Lemma 9.26(i), p.120.
**Statement:** With injective ordinal labels and bounded node heights, different nodes have different comparison codes.
**Proof:** Nonzero positions recover the common height; the last coordinate identifies the successor labels and therefore the nodes.
**Formalization:** No normal-tree assumption is used: the code includes the final node at every height, including limit heights. -/
theorem treeLexCode_injective {r : V → V → Prop} {T k e x y : V}
    (hT : IsTreeOn r T) (hk : IsOrdinal k) (he : IsInjectionFrom e T k)
    (hh : ∀ t, t ∈ˢ T → nodeHeight r T t ∈ˢ k)
    (hx : x ∈ˢ T) (hy : y ∈ˢ T)
    (hcode : treeLexCode r T k e x = treeLexCode r T k e y) : x = y := by
  have hxy : nodeHeight r T x ∈ˢ vsucc (nodeHeight r T y) := by
    apply (treeLexCode_nonzero_iff (e := e) (t := y) (hh x hx)).mp
    rw [← hcode, treeLexCode_self (hh x hx)]
    exact vsucc_ne_empty _
  have hyx : nodeHeight r T y ∈ˢ vsucc (nodeHeight r T x) := by
    apply (treeLexCode_nonzero_iff (e := e) (t := x) (hh y hy)).mp
    rw [hcode, treeLexCode_self (hh y hy)]
    exact vsucc_ne_empty _
  have hheight : nodeHeight r T x = nodeHeight r T y :=
    Subset.antisymm (lex_mem_succ_subset (nodeHeight_ordinal hT hy) hxy)
      (lex_mem_succ_subset (nodeHeight_ordinal hT hx) hyx)
  have hv := congrArg (fun q => value q (nodeHeight r T x)) hcode
  rw [treeLexCode_self (hh x hx), hheight, treeLexCode_self (hh y hy)] at hv
  exact he.value_injective hx hy
    (lex_succ_injective (hk.mem (function_value_mem he.1 hx))
      (hk.mem (function_value_mem he.1 hy)) hv)

/-- **Source:** Jech, Chapter 9, the linear extension in Lemma 9.26(i), p.120.
**Definition:** Compare the nodes' closed-history codes lexicographically.
**Rationale:** At an incomparable first difference this compares the ordinal labels; an ended history precedes its proper continuation.
**Formalization:** The relation is transported along the actual internal code assignment, with its carrier laws proved below. -/
def TreeLexLT (r : V → V → Prop) (T k e x y : V) : Prop :=
  OrdinalLexLT k (treeLexCode r T k e x) (treeLexCode r T k e y)

/-- **Source:** Jech, Chapter 9, linearity of the extension in Lemma 9.26(i), p.120.
**Statement:** The closed-history comparison is a linear order on the original tree carrier.
**Proof:** Pull back the actual ordinal-valued function-space order through the proved injective code assignment.
**Formalization:** An internal injection supplies the ordinal node labels; no choice of labels is implicit in the theorem. -/
theorem treeLex_linearOrder {r : V → V → Prop} {T k e : V}
    (hT : IsTreeOn r T) (hk : IsOrdinal k) (he : IsInjectionFrom e T k)
    (hh : ∀ t, t ∈ˢ T → nodeHeight r T t ∈ˢ k) : IsLinearOrderOn (TreeLexLT r T k e) T := by
  have hlin := ordinalLex_linearOrder hk hk.succ
  have hf := fun t ht => mem_functionSet.mpr (treeLexCode_function hT hk he.1 (t := t) ht)
  refine { irrefl := ?_, trans := ?_, trichotomy := ?_ }
  · intro x hx hxx
    exact hlin.irrefl (hf x hx) hxx
  · intro x y z hx hy hz hxy hyz
    exact hlin.trans (hf x hx) (hf y hy) (hf z hz) hxy hyz
  · intro x y hx hy
    rcases hlin.trichotomy (hf x hx) (hf y hy) with hxy | heq | hyx
    · exact Or.inl hxy
    · exact Or.inr (Or.inl (treeLexCode_injective hT hk he hh hx hy heq))
    · exact Or.inr (Or.inr hyx)

/-- **Source:** Jech, Chapter 9, extension of the partial order in Lemma 9.26(i), p.120.
**Statement:** Every strict tree comparison has the same direction in the history linear order.
**Proof:** The codes agree through the earlier node's final height; at the following position its code is zero and the later code is positive.
**Formalization:** The deciding coordinate is proved to lie in the common domain using the later node's height bound. -/
theorem treeLex_extends {r : V → V → Prop} {T k e x y : V}
    (hT : IsTreeOn r T) (hk : IsOrdinal k) (he : IsFunctionFrom e T k)
    (hh : ∀ t, t ∈ˢ T → nodeHeight r T t ∈ˢ k)
    (hx : x ∈ˢ T) (hy : y ∈ˢ T) (hxy : r x y) : TreeLexLT r T k e x y := by
  let a := vsucc (nodeHeight r T x)
  have haO : IsOrdinal a := (nodeHeight_ordinal hT hx).succ
  have hay : a ⊆ˢ nodeHeight r T y :=
    (nodeHeight_ordinal hT hy).succ_subset_iff.mpr (nodeHeight_lt hT hx hy hxy)
  have hak : a ∈ˢ k := lex_le_lt haO (nodeHeight_ordinal hT hy) hk hay (hh y hy)
  have hay' := lex_subset_mem_succ haO (nodeHeight_ordinal hT hy) hay
  refine ⟨a, hak, ?_, ?_⟩
  · intro b hb
    exact treeLexCode_coherent hT hk hx hy (Or.inr hxy) (hk.transitive _ _ hak hb) hb
  · have hxend : ¬ a ∈ˢ vsucc (nodeHeight r T x) := haO.not_mem_self
    rw [treeLexCode_value hak, treeLexCode_value hak, ite_eq_right hxend, ite_eq_left hay']
    have hanc := treeAncestor_spec hT hy haO hay
    exact lex_subset_mem_succ ordinal_empty (hk.mem (function_value_mem he hanc.1))
      (empty_subset _)

private theorem treeLex_witness_inside {r : V → V → Prop} {T k e x y : V}
    (hT : IsTreeOn r T) (hk : IsOrdinal k) (he : IsInjectionFrom e T k)
    (hh : ∀ t, t ∈ˢ T → nodeHeight r T t ∈ˢ k)
    (hx : x ∈ˢ T) (hy : y ∈ˢ T) (hne : x ≠ y) (hnot : ¬ r x y)
    (hxy : TreeLexLT r T k e x y) :
    ∃ a, a ∈ˢ k ∧ a ∈ˢ vsucc (nodeHeight r T x) ∧ a ∈ˢ vsucc (nodeHeight r T y) ∧
      (∀ b, b ∈ˢ a → value (treeLexCode r T k e x) b = value (treeLexCode r T k e y) b) ∧
      value (treeLexCode r T k e x) a ∈ˢ value (treeLexCode r T k e y) a := by
  obtain ⟨a, ha, hbefore, hlt⟩ := hxy
  have hay : a ∈ˢ vsucc (nodeHeight r T y) := by
    apply Classical.byContradiction
    intro hno
    rw [treeLexCode_value (t := y) ha, ite_eq_right hno] at hlt
    exact not_mem_empty _ hlt
  have hax : a ∈ˢ vsucc (nodeHeight r T x) := by
    apply Classical.byContradiction
    intro hno
    have hxBefore : nodeHeight r T x ∈ˢ a := by
      rcases (nodeHeight_ordinal hT hx).trichotomy (hk.mem ha) with hm | heq | hm
      · exact hm
      · apply False.elim
        apply hno
        rw [← heq]
        exact self_mem_vsucc _
      · exact (hno (mem_vsucc.mpr (Or.inl hm))).elim
    have hyAtX : nodeHeight r T x ∈ˢ vsucc (nodeHeight r T y) := by
      apply (treeLexCode_nonzero_iff (e := e) (t := y) (hh x hx)).mp
      rw [← hbefore _ hxBefore, treeLexCode_self (hh x hx)]
      exact vsucc_ne_empty _
    have hanc := treeAncestor_spec hT hy (nodeHeight_ordinal hT hx)
      (lex_mem_succ_subset (nodeHeight_ordinal hT hy) hyAtX)
    have hv := hbefore _ hxBefore
    rw [treeLexCode_self (hh x hx), treeLexCode_value (hh x hx), ite_eq_left hyAtX] at hv
    have hlabels := lex_succ_injective (hk.mem (function_value_mem he.1 hx))
      (hk.mem (function_value_mem he.1 hanc.1)) hv
    have hxanc := he.value_injective hx hanc.1 hlabels
    rcases hanc.2.2 with heq | hlt
    · exact hne (hxanc.trans heq)
    · exact hnot (hxanc.symm ▸ hlt)
  exact ⟨a, ha, hax, hay, hbefore, hlt⟩

/-- **Source:** Jech, Chapter 9, separation of incomparable successor cones in Lemma 9.26(i), p.120.
**Statement:** If x and y are incomparable in the forward tree direction and x precedes y lexicographically, every extension of x precedes every extension of y in the same linear order.
**Proof:** Their first deciding coordinate lies on both closed histories; ancestor coherence preserves it and all earlier agreements in the extensions.
**Formalization:** Both extensions may include their base node, and the supplied noncomparison and inequality premises make the exact cone-separation scope explicit. -/
theorem treeLex_incomparable_cones {r : V → V → Prop} {T k e x y u v : V}
    (hT : IsTreeOn r T) (hk : IsOrdinal k) (he : IsInjectionFrom e T k)
    (hh : ∀ t, t ∈ˢ T → nodeHeight r T t ∈ˢ k)
    (hx : x ∈ˢ T) (hy : y ∈ˢ T) (hu : u ∈ˢ T) (hv : v ∈ˢ T)
    (hne : x ≠ y) (hnot : ¬ r x y) (hxy : TreeLexLT r T k e x y)
    (hxu : x = u ∨ r x u) (hyv : y = v ∨ r y v) :
    TreeLexLT r T k e u v := by
  obtain ⟨a, ha, hax, hay, hbefore, hlt⟩ := treeLex_witness_inside hT hk he hh hx hy hne hnot hxy
  refine ⟨a, ha, ?_, ?_⟩
  · intro b hb
    have hbk := hk.transitive _ _ ha hb
    have hbx := (nodeHeight_ordinal hT hx).succ.transitive _ _ hax hb
    have hby := (nodeHeight_ordinal hT hy).succ.transitive _ _ hay hb
    exact (treeLexCode_coherent hT hk hx hu hxu hbk hbx).symm.trans
      ((hbefore b hb).trans (treeLexCode_coherent hT hk hy hv hyv hbk hby))
  · rw [← treeLexCode_coherent hT hk hx hu hxu ha hax,
      ← treeLexCode_coherent hT hk hy hv hyv ha hay]
    exact hlt

end Jech.Chapter09

