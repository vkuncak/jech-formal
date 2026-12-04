import Jech.Chapter09.OrdinalSequenceTrees
import Jech.Chapter09.PartitionRelations

/-!
# Following a coloring to the first new node

## The recursion inside one stage

Lemma 9.26(ii) associates a tree with a coloring of pairs. At stage
$\alpha$, the nodes already constructed are $t_\beta$ for $\beta<\alpha$.
Start with the empty sequence. If the current prefix equals an old
node $t_\beta$, append the color of $\{\beta,\alpha\}$ and continue.
Stop at the first prefix that is not an old node. This new prefix is
$t_\alpha$.

There are two recursions here. The outer recursion will construct the
nodes in their ordinal order. This module verifies the inner walk for
one given history. Every object traversed or returned by the walk is an
actual internal function graph.

Why must the walk stop? The earlier construction ensures
$\operatorname{dom}t_\beta\leq\beta$. A prefix of length $\alpha$
therefore cannot equal any $t_\beta$ with $\beta<\alpha$. Consequently
the first unused length exists and is at most $\alpha$. Every shorter
prefix is an old node, which is exactly the prefix closure needed for
the eventual tree.

The choice of an old label is unambiguous when old nodes are distinct.
For a total definition we use its least ordinal label. A fixed color is
used after a prefix ceases to match an old node; these later values are
discarded when the walk is restricted to the first unused length.

<details class="proof" markdown="1">
<summary>Stopping, prefix closure, and the color identity</summary>

Ordinal recursion constructs the walk one value at a time. Whenever
the current graph matches an old node, its least matching label lies
below $\alpha$, so the displayed unordered pair belongs to the
coloring's domain. Otherwise the fixed default color keeps the walk
inside the color carrier.

The graph at length $\alpha$ cannot be old: equality with $t_\beta$
would imply $\alpha=\operatorname{dom}t_\beta\leq\beta<\alpha$.
Least-ordinal selection now supplies the first unused length. Any
shorter unused length would contradict its leastness. Thus all shorter
prefixes occur in the given history, while the returned graph is new.

If an old node $t_\beta$ is a proper prefix of the returned node, the
walk's graph at length $\operatorname{dom}t_\beta$ equals that node.
Injectivity of the history identifies its least matching label with
$\beta$. The recursive equation then says that the next value is
precisely the color of $\{\beta,\alpha\}$. This identity, rather than
merely the existence of a tree, will give the homogeneous set.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

open scoped Classical

/-- **Source:** Jech, Chapter 9, the inner recursion in Lemma 9.26(ii), p.120.
**Definition:** Follow an old node by appending its pair color with the current stage; use the supplied default when the current prefix is new.
**Rationale:** The history graph determines which earlier node the current prefix represents.
**Formalization:** Ordinal recursion receives each earlier value graph as an actual set; least matching ordinal labels make the rule canonical. -/
noncomputable def coloringTreeWalk (f h a z : V) : V → V :=
  ordinalRecursion (fun q =>
    if ∃ b, b ∈ˢ a ∧ value h b = q
    then value f (upair (ordinalLeast a (fun b => value h b = q)) a)
    else z)

/-- **Source:** Jech, Chapter 9, the stopping rule in Lemma 9.26(ii), p.120.
**Definition:** The stopping length is the first length at most the stage whose walk prefix is absent from the old history.
**Rationale:** The previously constructed domain bounds ensure that the stage itself is a successful witness.
**Formalization:** The least-witness search is bounded by the actual successor ordinal; the specification proves successful selection. -/
noncomputable def coloringTreeStop (f h a z : V) : V :=
  ordinalLeast (vsucc a) (fun x =>
    ¬ ∃ b, b ∈ˢ a ∧ value h b = graph x (coloringTreeWalk f h a z))

/-- **Source:** Jech, Chapter 9, the new node at stage alpha in Lemma 9.26(ii), p.120.
**Definition:** Restrict the inner walk to its first unused length.
**Rationale:** The resulting graph is new and all its proper prefixes are old nodes.
**Formalization:** The node is an actual bounded graph; no ambient type of sequences replaces the internal set carrier. -/
noncomputable def coloringTreeStep (f h a z : V) : V :=
  graph (coloringTreeStop f h a z) (coloringTreeWalk f h a z)

/-- **Source:** Jech, Chapter 9, recursive color assignment in Lemma 9.26(ii), p.120.
**Statement:** At an ordinal position the walk follows the least old label of its full earlier prefix, or the default if there is none.
**Proof:** Apply the established ordinal-recursion equation to the inner rule.
**Formalization:** The earlier prefix is precisely the graph on the position ordinal. -/
theorem coloringTreeWalk_equation (f h a z : V) {x : V} (hx : IsOrdinal x) :
    coloringTreeWalk f h a z x =
      if ∃ b, b ∈ˢ a ∧ value h b = graph x (coloringTreeWalk f h a z)
      then value f (upair
        (ordinalLeast a (fun b => value h b = graph x (coloringTreeWalk f h a z))) a)
      else z :=
  ordinalRecursion_equation _ hx

/-- **Source:** Jech, Chapter 9, the color-valued construction in Lemma 9.26(ii), p.120.
**Statement:** Every ordinal-position value of the walk is in the color carrier.
**Proof:** A successful matching label is strictly below the current stage and gives a valid pair; the other case is the supplied color.
**Formalization:** No correctness assumption on the old history is needed for this range bound. -/
theorem coloringTreeWalk_mem {k I f h a z x : V} (hk : IsOrdinal k)
    (ha : a ∈ˢ k) (hf : IsColoring f k (vsucc (vsucc empty)) I) (hz : z ∈ˢ I)
    (hx : IsOrdinal x) : coloringTreeWalk f h a z x ∈ˢ I := by
  rw [coloringTreeWalk_equation f h a z hx]
  split
  · rename_i hex
    have hleast := ordinalLeast_spec (hk.mem ha)
      (fun b => value h b = graph x (coloringTreeWalk f h a z)) hex
    apply function_value_mem hf
    refine mem_subsetsOfSize_two.mpr ⟨_, hk.transitive _ _ ha hleast.1, a, ha, ?_, rfl⟩
    intro he
    apply (hk.mem ha).not_mem_self
    simpa only [he] using hleast.1
  · exact hz

private theorem coloringTreeStop_data {f h a z : V} (ha : IsOrdinal a)
    (hbound : ∀ b, b ∈ˢ a → dom (value h b) ⊆ˢ b) :
    coloringTreeStop f h a z ∈ˢ vsucc a ∧
      (¬ ∃ b, b ∈ˢ a ∧ value h b = coloringTreeStep f h a z) ∧
      coloringTreeStop f h a z ⊆ˢ a := by
  have hnew : ¬ ∃ b, b ∈ˢ a ∧ value h b = graph a (coloringTreeWalk f h a z) := by
    rintro ⟨b, hb, he⟩
    have hd : dom (value h b) = a :=
      (congrArg dom he).trans (dom_graph _ _)
    have hab : a ⊆ˢ b := hd ▸ hbound b hb
    exact (ha.mem hb).not_mem_self (hab b hb)
  have hs := ordinalLeast_spec ha.succ
    (fun x => ¬ ∃ b, b ∈ˢ a ∧ value h b = graph x (coloringTreeWalk f h a z))
    ⟨a, self_mem_vsucc a, hnew⟩
  exact ⟨hs.1, hs.2.1, ordinalLeast_subset ha.succ _ (self_mem_vsucc a) hnew⟩

/-- **Source:** Jech, Chapter 9, the stopping and prefix assertions of Lemma 9.26(ii), p.120.
**Statement:** A step gives an ordinal-domain color-valued node of length at most its stage, distinct from all old nodes, with every shorter prefix in the old history.
**Proof:** The stage-length prefix cannot be old by the earlier domain bounds; leastness of the first unused prefix proves all five conclusions.
**Formalization:** Each returned prefix is a literal restriction graph with a witnessing earlier ordinal label; no Choice premise is used. -/
theorem coloringTreeStep_spec {k I f h a z : V} (hk : IsOrdinal k)
    (ha : a ∈ˢ k) (hf : IsColoring f k (vsucc (vsucc empty)) I) (hz : z ∈ˢ I)
    (hbound : ∀ b, b ∈ˢ a → dom (value h b) ⊆ˢ b) :
    IsOrdinal (dom (coloringTreeStep f h a z)) ∧
      IsFunctionFrom (coloringTreeStep f h a z) (dom (coloringTreeStep f h a z)) I ∧
      dom (coloringTreeStep f h a z) ⊆ˢ a ∧
      (∀ b, b ∈ˢ a → coloringTreeStep f h a z ≠ value h b) ∧
      (∀ x, x ∈ˢ dom (coloringTreeStep f h a z) →
        ∃ b, b ∈ˢ a ∧ value h b = restrict (coloringTreeStep f h a z) x) := by
  have hs := coloringTreeStop_data (f := f) (z := z) (hk.mem ha) hbound
  have ho := (hk.mem ha).succ.mem hs.1
  have hd : dom (coloringTreeStep f h a z) = coloringTreeStop f h a z := dom_graph _ _
  refine ⟨hd.symm ▸ ho, ?_, hd.symm ▸ hs.2.2, ?_, ?_⟩
  · rw [hd]
    exact graph_isFunctionFrom (fun x hx =>
      coloringTreeWalk_mem hk ha hf hz (ho.mem hx))
  · intro b hb he
    exact hs.2.1 ⟨b, hb, he.symm⟩
  · intro x hx
    have hxStop := hd ▸ hx
    have hex : ∃ b, b ∈ˢ a ∧ value h b = graph x (coloringTreeWalk f h a z) := by
      apply Classical.byContradiction
      intro hnew
      have hxSucc : x ∈ˢ vsucc a := (hk.mem ha).succ.transitive _ _ hs.1 hxStop
      have hsmall := ordinalLeast_subset (hk.mem ha).succ
        (fun y => ¬ ∃ b, b ∈ˢ a ∧ value h b = graph y (coloringTreeWalk f h a z))
        hxSucc hnew
      exact (ho.mem hxStop).not_mem_self (hsmall x hxStop)
    obtain ⟨b, hb, he⟩ := hex
    exact ⟨b, hb, he.trans (restrict_graph_subset (ho.subset_of_mem hxStop) _).symm⟩

/-- **Source:** Jech, Chapter 9, the decisive color identity in Lemma 9.26(ii), p.120.
**Statement:** When an old node is a proper prefix of the new node, the new node's next value is the color of their two stage labels.
**Proof:** The old node is exactly the walk prefix at its domain; injectivity identifies its least matching history label, and the walk's recursive equation evaluates the next value.
**Formalization:** Domain ordinalhood, old graph functionality, and distinct history labels are all explicit hypotheses. -/
theorem coloringTreeStep_color {k I f h a z b : V} (hk : IsOrdinal k)
    (ha : a ∈ˢ k) (hf : IsColoring f k (vsucc (vsucc empty)) I) (hz : z ∈ˢ I)
    (hbound : ∀ c, c ∈ˢ a → dom (value h c) ⊆ˢ c)
    (hfunctions : ∀ c, c ∈ˢ a →
      IsOrdinal (dom (value h c)) ∧ IsFunction (value h c))
    (hinj : ∀ c d, c ∈ˢ a → d ∈ˢ a → value h c = value h d → c = d)
    (hb : b ∈ˢ a) (hprefix : TreeSequenceLT (value h b) (coloringTreeStep f h a z)) :
    value (coloringTreeStep f h a z) (dom (value h b)) = value f (upair b a) := by
  have hstep := coloringTreeStep_spec hk ha hf hz hbound
  have hp := (ordinal_function_proper_subset_iff (hfunctions b hb).2 hstep.2.1.1
    (hfunctions b hb).1 hstep.1).mp hprefix
  have hd : dom (value h b) ∈ˢ coloringTreeStop f h a z := by
    simpa only [coloringTreeStep, dom_graph] using hp.1
  have he : value h b = graph (dom (value h b)) (coloringTreeWalk f h a z) := by
    apply hp.2.trans
    simpa only [coloringTreeStep, dom_graph] using
      restrict_graph_subset (hstep.1.subset_of_mem hp.1) (coloringTreeWalk f h a z)
  have hex : ∃ c, c ∈ˢ a ∧ value h c = graph (dom (value h b)) (coloringTreeWalk f h a z) :=
    ⟨b, hb, he⟩
  have hleast := ordinalLeast_spec (hk.mem ha)
    (fun c => value h c = graph (dom (value h b)) (coloringTreeWalk f h a z)) hex
  have hl : ordinalLeast a
      (fun c => value h c = graph (dom (value h b)) (coloringTreeWalk f h a z)) = b :=
    hinj _ b hleast.1 hb (hleast.2.1.trans he.symm)
  change value (graph (coloringTreeStop f h a z) (coloringTreeWalk f h a z))
    (dom (value h b)) = _
  rw [value_graph_on _ _ hd, coloringTreeWalk_equation f h a z (hfunctions b hb).1,
    ite_eq_left hex, hl]

end Jech.Chapter09

