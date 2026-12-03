import Jech.Chapter09.RegularTreeBounds

/-!
# Small levels from local value bounds

The finite-arity strengthening after Lemma 9.26 uses more information
than one color at a time. A new tree value can be a whole color profile
on configurations of an earlier ordinal. There need not be one fixed
color set of size below $\kappa$ containing every such profile.
Instead, the profiles available after each individual node form a
smaller set.

At an inaccessible cardinal, this local bound is enough. Suppose
each sequence node $s$ has an internal set $F(s)$ of possible next
values, with size below $\kappa$. Whenever a node $t$ has an entry
at position $\xi$, require

$$t(\xi)\in F(t\mathbin{\upharpoonright}\xi).$$

Then every level of the sequence tree has size below $\kappa$.

<details class="proof" markdown="1">
<summary>Induction over the levels</summary>

At a level $\alpha<\kappa$, suppose all earlier levels are smaller.
Their actual union $P$ is smaller by regularity. The family
$\{F(s):s\in P\}$ is also smaller, and each of its members is smaller,
so its union $C$ is smaller.

Every value of a node at level $\alpha$ belongs to $C$: its preceding
prefix lies at an earlier level, and the local value condition puts
the entry in that prefix's value set. Thus the entire level is a
subset of the actual function space $C^\alpha$. Strong-limit closure
bounds this function space below $\kappa$.

The same argument covers level zero. There are no earlier nodes and
no entries to bound; the function space on the empty domain still
contains precisely the empty graph. All unions in the argument are
actual internal Replacement families.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private theorem local_small_iff (hAC : AxiomOfChoice V) {X k : V} (hk : IsCardinal k) :
    CardinalLT X k ↔ cardinality hAC X ∈ˢ k := by
  rw [← cardinality_lt_iff hAC, cardinality_of_cardinal hAC hk]

private theorem local_le_lt {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc hm

/-- **Source:** Jech, Chapter 9, small local profile families in the finite-arity strengthening after Lemma 9.26, p.121.
**Statement:** A family indexed by a smaller actual set, each of whose assigned members is smaller than a regular cardinal, has a smaller union.
**Proof:** The Replacement image is no larger than its index set, so regular small-union closure applies after canonical cardinal normalization.
**Formalization:** The index carrier, image family, and union are all internal sets; AC is explicit in the cardinality normalization and regular union theorem. -/
theorem regular_imageUnion_small (hAC : AxiomOfChoice V) {A k : V} (F : V → V)
    (hk : IsRegularCardinal k) (hA : CardinalLT A k)
    (hF : ∀ a, a ∈ˢ A → CardinalLT (F a) k) :
    CardinalLT (sUnion (image F A)) k := by
  apply (local_small_iff hAC hk.1).mpr
  apply regular_smallUnion_closed hAC hk
  · exact local_le_lt (cardinality_isCardinal hAC _).ordinal
      (cardinality_isCardinal hAC A).ordinal hk.1.ordinal
      (cardinality_image_le hAC A F) ((local_small_iff hAC hk.1).mp hA)
  · intro X hX
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hX
    exact (local_small_iff hAC hk.1).mp (hF a ha)

/-- **Source:** Jech, Chapter 9, the more general coloring-tree estimate for the finite-arity consequence after Lemma 9.26, p.121.
**Statement:** At an inaccessible cardinal, an ordinal sequence tree has smaller levels whenever each node has a smaller local set bounding every next value above that prefix.
**Proof:** Ordinal induction makes the union of earlier levels small; the union of their local value sets is small by regularity, and the current level injects into the corresponding smaller function space.
**Formalization:** The common ambient value carrier may be large. Each entry is bounded by an actual set assigned to its exact internal prefix graph, and level zero is included. -/
theorem IsOrdinalSequenceTree.small_levels_of_local_values (hAC : AxiomOfChoice V)
    {T k J : V} (hT : IsOrdinalSequenceTree T k J) (hk : IsInaccessibleCardinal hAC k)
    (F : V → V) (hF : ∀ s, s ∈ˢ T → CardinalLT (F s) k)
    (hvalues : ∀ t, t ∈ˢ T → ∀ i, i ∈ˢ dom t → value t i ∈ˢ F (restrict t i)) :
    ∀ a, a ∈ˢ k → CardinalLT (treeLevel TreeSequenceLT T a) k := by
  have hall : ∀ a, IsOrdinal a → a ∈ˢ k →
      CardinalLT (treeLevel TreeSequenceLT T a) k := by
    apply ordinal_induction
    intro a ha ih hak
    have haSmall : CardinalLT a k := (local_small_iff hAC hk.1.1).mpr
      (cardinality_ordinal_lt hAC hk.1.1.ordinal hak)
    let P := sUnion (image (treeLevel TreeSequenceLT T) a)
    have hPsmall : CardinalLT P k :=
      regular_imageUnion_small hAC (treeLevel TreeSequenceLT T) hk.1 haSmall
        (fun b hb => ih b hb (hk.1.1.ordinal.transitive _ _ hak hb))
    have hPT : P ⊆ˢ T := by
      intro s hs
      obtain ⟨L, hL, hsL⟩ := mem_sUnion.mp hs
      obtain ⟨b, _, rfl⟩ := mem_image.mp hL
      exact (mem_treeLevel.mp hsL).1
    let C := sUnion (image F P)
    have hCsmall : CardinalLT C k :=
      regular_imageUnion_small hAC F hk.1 hPsmall (fun s hs => hF s (hPT s hs))
    have hlevel : treeLevel TreeSequenceLT T a ⊆ˢ functionSet a C := by
      intro t ht
      have ht' := mem_treeLevel.mp ht
      have htf := (hT.functions t ht'.1).2
      have hd : dom t = a := (hT.nodeHeight ht'.1).symm.trans ht'.2
      apply mem_functionSet.mpr
      refine ⟨htf.1, hd, ?_⟩
      intro y hy
      obtain ⟨i, hiy⟩ := mem_ran.mp hy
      have hi : i ∈ˢ dom t := mem_dom.mpr ⟨y, hiy⟩
      have hia : i ∈ˢ a := hd ▸ hi
      have hsT := hT.prefixes t ht'.1 i hi
      have hsD : dom (restrict t i) = i :=
        dom_restrict_eq_of_subset ((hT.ordinal.mem (hT.functions t ht'.1).1).subset_of_mem hi)
      have hsHeight : Jech.Chapter09.nodeHeight TreeSequenceLT T (restrict t i) = i :=
        (hT.nodeHeight hsT).trans hsD
      have hsP : restrict t i ∈ˢ P :=
        mem_sUnion.mpr ⟨treeLevel TreeSequenceLT T i, mem_image.mpr ⟨i, hia, rfl⟩,
          mem_treeLevel.mpr ⟨hsT, hsHeight⟩⟩
      have hyF : y ∈ˢ F (restrict t i) :=
        (value_eq_of_pair htf.1 hiy) ▸ hvalues t ht'.1 i hi
      exact mem_sUnion.mpr ⟨F (restrict t i), mem_image.mpr ⟨restrict t i, hsP, rfl⟩, hyF⟩
    have hsmall := strongLimit_functionSet_small hAC hk.2.2 haSmall hCsmall
    have hle := cardinalLE_of_subset hlevel
    exact cardinalLT_iff.mpr ⟨hle.trans hsmall.1,
      fun hback => (cardinalLT_iff.mp hsmall).2 (hback.trans hle)⟩
  exact fun a ha => hall a (hT.ordinal.mem ha) ha

end Jech.Chapter09

