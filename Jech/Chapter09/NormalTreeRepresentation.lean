import Jech.Chapter09.TreeHistories

/-!
# Normal trees as trees of ordinal sequences

## Exercise 9.6

**Statement.** Every normal $\alpha$-tree is isomorphic to a tree of
ordinal-length sequences, ordered by extension. Every initial segment
of a sequence in the represented tree also belongs to that tree, and
its $\beta$th level consists exactly of the sequences with domain
$\beta$.

Here is a representation that does not need a simultaneous choice of
labels. For a node $t$ of height $\beta$, use a sequence of length
$\beta$. At position $\xi<\beta$, record the node at height
$\xi+1$ on the closed history ending at $t$. Each entry is therefore
an original tree node, so the whole sequence is an internal graph
with range in the fixed original carrier.

Recording the successor node is significant. Recording only the node
at height $\xi$ would give identical codes to different immediate
successors with the same history. The shifted recording distinguishes
such successors by its final entry. At limit heights there is no final
entry; normality's separation of limit histories supplies precisely
the uniqueness required there. The unique root is represented by the
empty sequence.

<details class="proof" markdown="1">
<summary>Solution: coherent histories give an exact sequence tree</summary>

Coherence of ancestor readings shows that the code of a predecessor
is the corresponding restriction of the later node's code. Thus
strict tree order implies proper extension of codes.

To prove injectivity, equal codes have equal domains and hence the
same node height. At height zero the unique least root is the only
node. At a successor height, the final entries of the equal codes
are the nodes themselves. At a nonzero limit height, take any
predecessor $z$ of one node. The successor of $o(z)$ is still below
the common limit height. The coordinate at $o(z)$ records a common
node strictly above $z$ on both histories. Hence $z$ belongs to both
predecessor sets. The histories agree, so normality identifies the
two limit nodes.

Conversely, suppose one code is a proper subfunction of another.
Its domain is a strictly smaller ordinal. Read the ancestor at that
height in the later node's history. Its code is the required
restriction, so code injectivity identifies it with the earlier node.
This reflects the tree order exactly.

Take the actual image of the coding assignment and its actual graph.
They give the promised internal isomorphism. Transport preserves
node heights, while the code domain is its original node height;
therefore level and domain length agree. Reading an ancestor at any
shorter height gives the required initial segment in the image.
This representation uses the unique-root and limit-separation clauses
of normality; its countable-level and splitting clauses are not needed
for the coding itself.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, Exercise 9.6, p.122, extension order.
**Definition:** One internal sequence strictly precedes another when its graph is a proper subset of the other's graph.
**Rationale:** For functions on ordinal domains, graph inclusion is initial-segment extension.
**Formalization:** Sequence-domain assumptions are supplied by the representation theorem, not hidden in this relation. -/
def TreeSequenceLT (s t : V) : Prop := s ⊆ˢ t ∧ s ≠ t

/-- **Source:** Jech, Chapter 9, Exercise 9.6, p.122, concrete coding assignment.
**Definition:** The code of a node records its closed-history ancestor at each successor position below or equal to its height.
**Rationale:** The successor shift distinguishes immediate successors with the same predecessor history.
**Formalization:** The code is an actual graph on the node-height ordinal. -/
noncomputable def treeSequenceCode (r : V → V → Prop) (T t : V) : V :=
  graph (nodeHeight r T t) (fun b => treeAncestor r T t (vsucc b))

/-- **Source:** Jech, Chapter 9, the level/domain requirement in Exercise 9.6, p.122.
**Statement:** The domain of a node code is exactly its tree height.
**Proof:** Apply the exact domain law for an assignment graph.
**Formalization:** This equality holds before imposing normality. -/
theorem treeSequenceCode_dom (r : V → V → Prop) (T t : V) :
    dom (treeSequenceCode r T t) = nodeHeight r T t := dom_graph _ _

/-- **Source:** Jech, Chapter 9, Exercise 9.6, p.122, internal coding range.
**Statement:** A tree node's code is an internal function from its height into the original node carrier.
**Proof:** Each successor index is at most the node height, so the ancestor specification places the corresponding value in the carrier.
**Formalization:** The original carrier is a common set bound for all code entries. -/
theorem treeSequenceCode_function {r : V → V → Prop} {T t : V}
    (hT : IsTreeOn r T) (ht : t ∈ˢ T) :
    IsFunctionFrom (treeSequenceCode r T t) (nodeHeight r T t) T := by
  apply graph_isFunctionFrom
  intro b hb
  exact (treeAncestor_spec hT ht ((nodeHeight_ordinal hT ht).mem hb).succ
    ((nodeHeight_ordinal hT ht).succ_subset_iff.mpr hb)).1

/-- **Source:** Jech, Chapter 9, Exercise 9.6, p.122, code evaluation.
**Statement:** At a retained index, the code value is the ancestor at its successor height.
**Proof:** Evaluate the actual assignment graph on its domain.
**Formalization:** The index's membership in the node height is explicit. -/
theorem treeSequenceCode_value {r : V → V → Prop} {T t b : V}
    (hb : b ∈ˢ nodeHeight r T t) :
    value (treeSequenceCode r T t) b = treeAncestor r T t (vsucc b) := value_graph_on _ _ hb

/-- **Source:** Jech, Chapter 9, initial-segment compatibility in Exercise 9.6, p.122.
**Statement:** The code of a node on a closed history is the restriction of the endpoint's code to that node's height.
**Proof:** The domains restrict exactly and coherent ancestor readings give equal values at every retained coordinate.
**Formalization:** This is equality of the actual internal graphs. -/
theorem treeSequenceCode_restrict {r : V → V → Prop} {T s t : V}
    (hT : IsTreeOn r T) (hs : s ∈ˢ T) (ht : t ∈ˢ T) (hst : s = t ∨ r s t) :
    restrict (treeSequenceCode r T t) (nodeHeight r T s) = treeSequenceCode r T s := by
  unfold treeSequenceCode
  rw [restrict_graph_subset (tree_history_height_mono hT hs ht hst)]
  apply graph_congr_on
  intro b hb
  exact (treeAncestor_coherence hT hs ht hst ((nodeHeight_ordinal hT hs).mem hb).succ
    ((nodeHeight_ordinal hT hs).succ_subset_iff.mpr hb)).symm

private theorem normal_zero_height_unique {r : V → V → Prop} {T a x y : V}
    (hT : IsNormalTreeOn r T a) (hx : x ∈ˢ T) (hy : y ∈ˢ T)
    (hx0 : nodeHeight r T x = empty) (hy0 : nodeHeight r T y = empty) : x = y := by
  obtain ⟨z, hz, hleast⟩ := hT.root
  have hxz : x = z := by
    rcases hleast x hx with he | hzx
    · exact he
    · have hlt := nodeHeight_lt hT.toIsTreeOn hz hx hzx
      rw [hx0] at hlt
      exact (not_mem_empty _ hlt).elim
  have hyz : y = z := by
    rcases hleast y hy with he | hzy
    · exact he
    · have hlt := nodeHeight_lt hT.toIsTreeOn hz hy hzy
      rw [hy0] at hlt
      exact (not_mem_empty _ hlt).elim
  exact hxz.trans hyz.symm

private theorem limit_code_history_subset {r : V → V → Prop} {T x y : V}
    (hT : IsTreeOn r T) (hx : x ∈ˢ T) (hy : y ∈ˢ T)
    (hl : IsLimitOrdinal (nodeHeight r T x))
    (he : nodeHeight r T x = nodeHeight r T y)
    (hcode : treeSequenceCode r T x = treeSequenceCode r T y) :
    initialSegment r T x ⊆ˢ initialSegment r T y := by
  intro z hz
  have hzT := (mem_initialSegment.mp hz).1
  have hzx := (mem_initialSegment.mp hz).2
  have hh := nodeHeight_lt hT hzT hx hzx
  have hsucc := hl.succ_mem hh
  let w := treeAncestor r T x (vsucc (nodeHeight r T z))
  have hwx : w ∈ˢ initialSegment r T x := treeAncestor_below hT hx hsucc
  have hwheight : nodeHeight r T w = vsucc (nodeHeight r T z) :=
    (treeAncestor_spec hT hx (nodeHeight_ordinal hT hzT).succ
      ((nodeHeight_ordinal hT hx).succ_subset_iff.mpr hh)).2.1
  have hzw : r z w := (tree_predecessor_comparison hT hx hz hwx).mpr
    (hwheight.symm ▸ self_mem_vsucc _)
  have hcodesame : w = treeAncestor r T y (vsucc (nodeHeight r T z)) := by
    have h := congrArg (fun f => value f (nodeHeight r T z)) hcode
    rw [treeSequenceCode_value hh, treeSequenceCode_value (he ▸ hh)] at h
    exact h
  have hwy : w ∈ˢ initialSegment r T y :=
    hcodesame.symm ▸ treeAncestor_below hT hy (he ▸ hsucc)
  exact mem_initialSegment.mpr ⟨hzT,
    hT.trans hzT (mem_initialSegment.mp hwy).1 hy hzw (mem_initialSegment.mp hwy).2⟩

/-- **Source:** Jech, Chapter 9, injectivity in Exercise 9.6, p.122.
**Statement:** Different nodes of a normal tree have different sequence codes.
**Proof:** Equal domains give equal heights; the root handles height zero, the last coordinate handles successor height, and equality of limit histories handles limit height.
**Formalization:** Successor nodes are distinguished by the shifted coordinate itself, so limit separation is used only at actual limit levels. -/
theorem treeSequenceCode_injective {r : V → V → Prop} {T a x y : V}
    (hT : IsNormalTreeOn r T a) (hx : x ∈ˢ T) (hy : y ∈ˢ T)
    (hcode : treeSequenceCode r T x = treeSequenceCode r T y) : x = y := by
  classical
  have he : nodeHeight r T x = nodeHeight r T y := by
    have h := congrArg dom hcode
    simpa only [treeSequenceCode_dom] using h
  by_cases hz : nodeHeight r T x = empty
  · exact normal_zero_height_unique hT hx hy hz (he.symm.trans hz)
  by_cases hs : ∃ b, IsOrdinal b ∧ nodeHeight r T x = vsucc b
  · obtain ⟨b, _, hb⟩ := hs
    have hbx : b ∈ˢ nodeHeight r T x := hb.symm ▸ self_mem_vsucc b
    have hby : b ∈ˢ nodeHeight r T y := he ▸ hbx
    have hv := congrArg (fun f => value f b) hcode
    rw [treeSequenceCode_value hbx, treeSequenceCode_value hby,
      ← hb, treeAncestor_self, he, treeAncestor_self] at hv
    exact hv
  · have hl : IsLimitOrdinal (nodeHeight r T x) :=
      ⟨nodeHeight_ordinal hT.toIsTreeOn hx, fun b hb hbe => hs ⟨b, hb, hbe⟩⟩
    have hxy := limit_code_history_subset hT.toIsTreeOn hx hy hl he hcode
    have hyx := limit_code_history_subset hT.toIsTreeOn hy hx (he ▸ hl) he.symm hcode.symm
    exact hT.limit_separation _ (hT.height ▸ nodeHeight_mem_treeHeight hx) hl
      x (mem_treeLevel.mpr ⟨hx, rfl⟩) y (mem_treeLevel.mpr ⟨hy, he.symm⟩)
      (Subset.antisymm hxy hyx)

private theorem function_eq_restriction {f g : V} (hf : IsFunction f) (hg : IsFunction g)
    (hsub : f ⊆ˢ g) : f = restrict g (dom f) := by
  apply function_ext hf (restrict_isFunction hg _)
  · exact (dom_restrict_eq_of_subset (dom_mono hsub)).symm
  · intro i hi
    rw [value_restrict hg (dom_mono hsub i hi) hi]
    exact ((function_subset_iff hf hg).mp hsub).2 i hi

/-- **Source:** Jech, Chapter 9, exact extension correspondence in Exercise 9.6, p.122.
**Statement:** For nodes of a normal tree, strict tree order is equivalent to proper inclusion of their sequence codes.
**Proof:** Ancestor coherence gives the forward restriction; conversely a proper subfunction has smaller domain, and code injectivity identifies it with the ancestor at that height.
**Formalization:** Both preservation and reflection use actual graph inclusion. -/
theorem treeSequenceCode_order_iff {r : V → V → Prop} {T a x y : V}
    (hT : IsNormalTreeOn r T a) (hx : x ∈ˢ T) (hy : y ∈ˢ T) :
    r x y ↔ TreeSequenceLT (treeSequenceCode r T x) (treeSequenceCode r T y) := by
  constructor
  · intro hxy
    have hres := treeSequenceCode_restrict hT.toIsTreeOn hx hy (Or.inr hxy)
    refine ⟨hres ▸ restrict_subset (treeSequenceCode r T y) (nodeHeight r T x), ?_⟩
    intro he
    exact hT.toIsStrictOrderOn.ne_of_lt hx hxy (treeSequenceCode_injective hT hx hy he)
  · intro hp
    have hfx := treeSequenceCode_function hT.toIsTreeOn hx
    have hfy := treeSequenceCode_function hT.toIsTreeOn hy
    have hdom : nodeHeight r T x ⊆ˢ nodeHeight r T y := by
      have h := dom_mono hp.1
      simpa only [treeSequenceCode_dom] using h
    have hlt : nodeHeight r T x ∈ˢ nodeHeight r T y := by
      rcases ((nodeHeight_ordinal hT.toIsTreeOn hx).subset_iff
        (nodeHeight_ordinal hT.toIsTreeOn hy)).mp hdom with he | hm
      · apply False.elim
        apply hp.2
        apply function_ext hfx.1 hfy.1
        · rw [treeSequenceCode_dom, treeSequenceCode_dom, he]
        · exact ((function_subset_iff hfx.1 hfy.1).mp hp.1).2
      · exact hm
    let z := treeAncestor r T y (nodeHeight r T x)
    have hzseg : z ∈ˢ initialSegment r T y := treeAncestor_below hT.toIsTreeOn hy hlt
    have hzT := (mem_initialSegment.mp hzseg).1
    have hzy := (mem_initialSegment.mp hzseg).2
    have hzheight : nodeHeight r T z = nodeHeight r T x :=
      (treeAncestor_spec hT.toIsTreeOn hy (nodeHeight_ordinal hT.toIsTreeOn hx) hdom).2.1
    have hxres := function_eq_restriction hfx.1 hfy.1 hp.1
    rw [treeSequenceCode_dom] at hxres
    have hzres := treeSequenceCode_restrict hT.toIsTreeOn hzT hy (Or.inr hzy)
    rw [hzheight] at hzres
    have hxz := treeSequenceCode_injective hT hx hzT (hxres.trans hzres)
    exact hxz.symm ▸ hzy

/-- **Source:** Jech, Chapter 9, the represented tree in Exercise 9.6, p.122.
**Definition:** The sequence-tree carrier is the actual Replacement image of the node-coding assignment.
**Rationale:** The representation must be a set of sequence graphs, not an external collection of functions.
**Formalization:** Its members and the original nodes lie in the same stipulated set universe. -/
noncomputable def normalTreeImage (r : V → V → Prop) (T : V) : V :=
  image (treeSequenceCode r T) T

/-- **Source:** Jech, Chapter 9, the isomorphism in Exercise 9.6, p.122.
**Definition:** The representation map is the actual graph of the coding assignment on the original carrier.
**Rationale:** This graph will witness both bijectivity and exact order correspondence.
**Formalization:** No external type equivalence replaces the internal map. -/
noncomputable def normalTreeMap (r : V → V → Prop) (T : V) : V :=
  graph T (treeSequenceCode r T)

/-- **Source:** Jech, Chapter 9, Exercise 9.6, p.122, internal order isomorphism.
**Statement:** The actual coding graph is an order isomorphism from a normal tree onto its sequence-tree image.
**Proof:** Injective coding is bijective onto its image, and strict comparison is exactly proper graph extension.
**Formalization:** The theorem supplies a genuine set-coded isomorphism witness. -/
theorem normalTreeMap_isomorphism {r : V → V → Prop} {T a : V}
    (hT : IsNormalTreeOn r T a) :
    IsOrderIsomorphism r TreeSequenceLT T (normalTreeImage r T) (normalTreeMap r T) := by
  refine ⟨graph_isBijectionFrom (fun x hx => mem_image.mpr ⟨x, hx, rfl⟩)
    (fun _ _ hx hy he => treeSequenceCode_injective hT hx hy he) ?_, ?_⟩
  · intro s hs
    obtain ⟨x, hx, he⟩ := mem_image.mp hs
    exact ⟨x, hx, he.symm⟩
  · intro x hx y hy
    rw [show value (normalTreeMap r T) x = treeSequenceCode r T x from value_graph_on _ _ hx,
      show value (normalTreeMap r T) y = treeSequenceCode r T y from value_graph_on _ _ hy]
    exact treeSequenceCode_order_iff hT hx hy

/-- **Source:** Jech, Chapter 9, the tree property in Exercise 9.6, p.122.
**Statement:** The code image, ordered by proper extension, is a tree.
**Proof:** Transfer the original tree structure through its actual coding isomorphism.
**Formalization:** Predecessor sets in the image are genuinely well-ordered. -/
theorem normalTreeImage_isTree {r : V → V → Prop} {T a : V}
    (hT : IsNormalTreeOn r T a) : IsTreeOn TreeSequenceLT (normalTreeImage r T) :=
  tree_isomorphism_target (normalTreeMap_isomorphism hT) hT.toIsTreeOn

/-- **Source:** Jech, Chapter 9, height preservation in Exercise 9.6, p.122.
**Statement:** The sequence-tree image has exactly the original normal-tree height.
**Proof:** Isomorphisms preserve tree height, and normality identifies the original height with its parameter.
**Formalization:** The height parameter is the same internal ordinal on both sides. -/
theorem normalTreeImage_height {r : V → V → Prop} {T a : V}
    (hT : IsNormalTreeOn r T a) : treeHeight TreeSequenceLT (normalTreeImage r T) = a :=
  (tree_isomorphism_height (normalTreeMap_isomorphism hT) hT.toIsTreeOn).trans hT.height

/-- **Source:** Jech, Chapter 9, ordinal sequence lengths in Exercise 9.6, p.122.
**Statement:** Every represented node is an actual function of some length below the tree height, with entries in the original node carrier.
**Proof:** A represented node is the code of an original node; its domain is that node's height and its range consists of its ancestors.
**Formalization:** The common value bound is the original internal carrier, so no ambient function type is used. -/
theorem normalTreeImage_sequences {r : V → V → Prop} {T a s : V}
    (hT : IsNormalTreeOn r T a) (hs : s ∈ˢ normalTreeImage r T) :
    ∃ b, b ∈ˢ a ∧ IsFunctionFrom s b T := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
  exact ⟨nodeHeight r T t, hT.height ▸ nodeHeight_mem_treeHeight ht,
    treeSequenceCode_function hT.toIsTreeOn ht⟩

/-- **Source:** Jech, Chapter 9, exact level lengths in Exercise 9.6, p.122.
**Statement:** The height of a represented sequence is exactly its domain.
**Proof:** Tree isomorphism preserves the original node height, while the code-domain law identifies that height with the domain.
**Formalization:** This is equality of internal ordinals. -/
theorem normalTreeImage_nodeHeight {r : V → V → Prop} {T a s : V}
    (hT : IsNormalTreeOn r T a) (hs : s ∈ˢ normalTreeImage r T) :
    nodeHeight TreeSequenceLT (normalTreeImage r T) s = dom s := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
  have h := tree_isomorphism_nodeHeight (normalTreeMap_isomorphism hT) hT.toIsTreeOn ht
  rw [show value (normalTreeMap r T) t = treeSequenceCode r T t from value_graph_on _ _ ht] at h
  exact h.trans (treeSequenceCode_dom r T t).symm

/-- **Source:** Jech, Chapter 9, final assertion of Exercise 9.6, p.122.
**Statement:** Each level of the represented tree is exactly its family of sequences with the corresponding ordinal domain.
**Proof:** Replace node height by the proved domain equality in the separated level definition.
**Formalization:** The result is equality of actual internal level families. -/
theorem normalTreeImage_level {r : V → V → Prop} {T a : V}
    (hT : IsNormalTreeOn r T a) (b : V) :
    treeLevel TreeSequenceLT (normalTreeImage r T) b = sep (normalTreeImage r T) (fun s => dom s = b) := by
  apply ext
  intro s
  constructor
  · intro hs
    have hs' := mem_treeLevel.mp hs
    exact mem_sep.mpr ⟨hs'.1, (normalTreeImage_nodeHeight hT hs'.1).symm.trans hs'.2⟩
  · intro hs
    have hs' := mem_sep.mp hs
    exact mem_treeLevel.mpr ⟨hs'.1, (normalTreeImage_nodeHeight hT hs'.1).trans hs'.2⟩

/-- **Source:** Jech, Chapter 9, downward closure in Exercise 9.6, p.122.
**Statement:** Restricting a represented sequence to any strictly shorter ordinal length gives another member of the represented tree.
**Proof:** Read the original node's ancestor at that height; its code is exactly the restriction.
**Formalization:** Restriction and the resulting sequence are actual internal graphs. -/
theorem normalTreeImage_restrict {r : V → V → Prop} {T a s b : V}
    (hT : IsNormalTreeOn r T a) (hs : s ∈ˢ normalTreeImage r T) (hb : b ∈ˢ dom s) :
    restrict s b ∈ˢ normalTreeImage r T := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
  rw [treeSequenceCode_dom] at hb
  let z := treeAncestor r T t b
  have hzseg : z ∈ˢ initialSegment r T t := treeAncestor_below hT.toIsTreeOn ht hb
  have hzheight : nodeHeight r T z = b :=
    (treeAncestor_spec hT.toIsTreeOn ht ((nodeHeight_ordinal hT.toIsTreeOn ht).mem hb)
      ((nodeHeight_ordinal hT.toIsTreeOn ht).subset_of_mem hb)).2.1
  have hres := treeSequenceCode_restrict hT.toIsTreeOn (mem_initialSegment.mp hzseg).1 ht
    (Or.inr (mem_initialSegment.mp hzseg).2)
  rw [hzheight] at hres
  exact mem_image.mpr ⟨z, (mem_initialSegment.mp hzseg).1, hres⟩

/-- **Source:** Jech, Chapter 9, exact initial-segment closure in Exercise 9.6, p.122.
**Statement:** Every ordinal-domain subfunction of a represented sequence is itself in the represented tree.
**Proof:** Its domain is an ordinal subset of the larger domain; equal domains give equal functions, while a smaller domain gives one of the already represented restrictions.
**Formalization:** Includes equality and every proper sequence initial segment, without requiring a preselected restricting ordinal. -/
theorem normalTreeImage_subfunction {r : V → V → Prop} {T a s t : V}
    (hT : IsNormalTreeOn r T a) (hs : s ∈ˢ normalTreeImage r T)
    (ht : IsFunction t) (hdom : IsOrdinal (dom t)) (hsub : t ⊆ˢ s) :
    t ∈ˢ normalTreeImage r T := by
  obtain ⟨b, hb, hsf⟩ := normalTreeImage_sequences hT hs
  have hsdom : IsOrdinal (dom s) := hsf.2.1.symm ▸ hT.ordinal.mem hb
  rcases (hdom.subset_iff hsdom).mp (dom_mono hsub) with he | hm
  · have heq := function_ext ht hsf.1 he ((function_subset_iff ht hsf.1).mp hsub).2
    exact heq.symm ▸ hs
  · have hmem := normalTreeImage_restrict hT hs hm
    exact (function_eq_restriction ht hsf.1 hsub).symm ▸ hmem

/-- **Source:** Jech, Chapter 9, Exercise 9.6, p.122.
**Statement:** A normal alpha-tree has an internal isomorphic sequence-tree representation of the same height, closed under every ordinal-domain initial segment, whose levels are exactly its domain-length classes.
**Proof:** Use the actual coherent-history code image and map, together with the proved isomorphism, closure, and exact level identities.
**Formalization:** Every sequence graph has a domain below alpha and range in the original internal node carrier; no extra Choice is used. -/
theorem exercise_9_6 {r : V → V → Prop} {T a : V} (hT : IsNormalTreeOn r T a) :
    ∃ S f, IsOrderIsomorphism r TreeSequenceLT T S f ∧ IsTreeOn TreeSequenceLT S ∧
      treeHeight TreeSequenceLT S = a ∧
      (∀ s, s ∈ˢ S → ∃ b, b ∈ˢ a ∧ IsFunctionFrom s b T) ∧
      (∀ s, s ∈ˢ S → ∀ t, IsFunction t → IsOrdinal (dom t) → t ⊆ˢ s → t ∈ˢ S) ∧
      ∀ b, treeLevel TreeSequenceLT S b = sep S (fun s => dom s = b) := by
  refine ⟨normalTreeImage r T, normalTreeMap r T, normalTreeMap_isomorphism hT,
    normalTreeImage_isTree hT, normalTreeImage_height hT, ?_, ?_, normalTreeImage_level hT⟩
  · exact fun _ hs => normalTreeImage_sequences hT hs
  · exact fun _ hs _ ht hd hsub => normalTreeImage_subfunction hT hs ht hd hsub

end Jech.Chapter09
