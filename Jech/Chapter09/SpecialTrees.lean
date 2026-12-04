import Jech.Chapter09.TreeKonig
import Jech.Chapter04.OrderTopology

/-!
# Suslin, normal, Aronszajn, and Kurepa trees

## Definition 9.11 — Suslin lines

A **Suslin line** is a dense linear order which satisfies the countable
chain condition but has no countable dense subset. The countable chain
condition here says that every pairwise disjoint family of nonempty
open intervals is at most countable. Density means that between any
two distinct points there is another point.

This definition does not build completeness or the absence of endpoints
into the phrase *Suslin line*. Chapter 4's formulation of Suslin's
hypothesis concerns complete orders without endpoints. The passage
between those formulations requires a further construction; it is not
an equality of the two definitions. We retain the exact interval and
order-density predicates already used there.

## Definition 9.12 — Suslin trees

A **Suslin tree** has height $\omega_1$, every branch is at most
countable, and every antichain is at most countable. Branches are
maximal chains throughout. A level is an antichain, so the last
requirement already implies that every level is at most countable.

We represent $\omega_1$ by $\operatorname{hartogs}(\omega)$, the
previously constructed least ordinal which does not inject into
$\omega$. This definition of the ordinal requires no Choice.

## Normal trees and equation (9.9)

A **normal $\alpha$-tree**, for $\alpha\leq\omega_1$, satisfies the
following six requirements:

1. Its height is exactly $\alpha$.
2. It has a unique least node, called the root.
3. Every level is at most countable.
4. Every node that is not maximal has infinitely many immediate successors.
5. Every node extends to every higher level below $\alpha$.
6. Distinct nodes on a limit level have distinct predecessor sets.

$$\text{These are the six normality conditions.} \tag{9.9}$$

The last condition excludes two different limit nodes sitting over
exactly the same history. At successor levels different nodes may have
the same predecessors; indeed the splitting condition demands many
such successors. Root uniqueness follows from leastness in the strict
order, rather than being a separate selection assumption.

## Definition 9.15 — Aronszajn trees

An **Aronszajn tree** has height $\omega_1$, at most countable levels,
and no uncountable branch. A Suslin tree is therefore an Aronszajn
tree, but an Aronszajn tree may have uncountable antichains. The
construction of an Aronszajn tree and the existence question for
Suslin trees are separate obligations; the definitions assert neither.

## Definition 9.24 — Kurepa trees

A **Kurepa tree** has height $\omega_1$ and at most countable levels,
but at least $\aleph_2$ uncountable branches. The collection of these
branches is an actual separated subset of the power set of the node
carrier. Its size lower bound is an internal injection, not a claim
about an external class of paths.

For any tree of height $\omega_1$, a branch is uncountable exactly
when its length is $\omega_1$. A smaller branch length is an ordinal
below Hartogs and hence injects into $\omega$; the canonical branch
order-type bijection transfers that injection to the branch itself.

<details class="proof" markdown="1">
<summary>Basic consequences of the definitions</summary>

Levels are antichains because comparable nodes have strictly different
heights. This gives countable levels for a Suslin tree and proves its
Aronszajn property. A normal tree has a node, namely its root, so its
height is nonzero. At limit height, every node has a strictly higher
level available: use the successor of its own height. Extension to
that level rules out maximality, and the splitting clause then applies
to every node.

For the branch-length assertion, the branch length is at most the tree
height. If it is strictly smaller than $\omega_1$, the defining Hartogs
property and the branch's order-type bijection make the branch at most
countable. Conversely, an at most countable branch of length $\omega_1$
would give an injection of $\omega_1$ into $\omega$, contradicting the
same Hartogs property.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, separability before Definition 9.11, p.114.
**Definition:** An order is separable when an actual at most countable subset meets every nonempty strict interval.
**Rationale:** Separability is a density assertion about a small subset, not about the whole carrier's size.
**Formalization:** Uses the previously verified internal order-density and countability notions. -/
def IsOrderSeparableOn (r : V → V → Prop) (P : V) : Prop :=
  ∃ D, AtMostCountable D ∧ IsDenseSubset r P D

/-- **Source:** Jech, Chapter 9, Definition 9.11, p.114.
**Definition:** A Suslin line is a dense linear order with interval ccc which is not order separable.
**Rationale:** It isolates the obstruction to the real-line characterization.
**Formalization:** Completeness and endpoint hypotheses are deliberately absent from this exact source definition; their normalization is a separate theorem. -/
structure IsSuslinLineOn (r : V → V → Prop) (P : V) : Prop
    extends IsDenseOrderOn r P where
  /-- Every disjoint family of nonempty carrier intervals is at most countable. -/
  ccc : HasCountableChainCondition r P
  /-- No at most countable internal subset is order dense. -/
  nonseparable : ¬ IsOrderSeparableOn r P

/-- **Source:** Jech, Chapter 9, Definition 9.11, p.114, size consequence.
**Statement:** The carrier of a Suslin line is uncountable.
**Proof:** If it were at most countable, the whole dense-order carrier would itself be a countable dense subset.
**Formalization:** No Choice or arbitrary well-ordering of the carrier is used. -/
theorem IsSuslinLineOn.uncountable {r : V → V → Prop} {P : V}
    (hP : IsSuslinLineOn r P) : UncountableSet P := by
  apply uncountable_iff_not_atMostCountable.mpr
  intro hc
  exact hP.nonseparable ⟨P, hc, Subset.refl P, fun _ ha _ hb hab => hP.between ha hb hab⟩

/-- **Source:** Jech, Chapter 9, Definition 9.12(i)–(iii), p.114.
**Definition:** A Suslin tree has height omega one, only at most countable branches, and only at most countable antichains.
**Rationale:** Large height is compatible with no large chain and no large family of incomparable nodes.
**Formalization:** Omega one is the actual Hartogs ordinal of omega; branches remain maximal internal chains. -/
structure IsSuslinTreeOn (r : V → V → Prop) (T : V) : Prop
    extends IsTreeOn r T where
  /-- The exact tree height is the first uncountable ordinal. -/
  height : treeHeight r T = hartogs omega
  /-- Every actual maximal branch has at most countably many nodes. -/
  branches : ∀ B, IsBranchOn r T B → AtMostCountable B
  /-- Every internal antichain has at most countably many nodes. -/
  antichains : ∀ A, IsAntichainOn r T A → AtMostCountable A

/-- **Source:** Jech, Chapter 9, normal alpha-trees and equation (9.9)(i)–(vi), pp.114–115.
**Definition:** A normal tree has the exact bounded ordinal height, a least root, countable levels, infinite immediate splitting, extensions to all higher levels, and separated limit histories.
**Rationale:** These six clauses support canonical sequence representations and controlled branch arguments.
**Formalization:** Every level, successor family, and predecessor history is an internal set; no existence of a normal tree is asserted. -/
structure IsNormalTreeOn (r : V → V → Prop) (T a : V) : Prop
    extends IsTreeOn r T where
  /-- The height parameter is an ordinal. -/
  ordinal : IsOrdinal a
  /-- The source restricts normal alpha-trees to alpha at most omega one. -/
  height_bound : a ⊆ˢ hartogs omega
  /-- Clause (i): the height parameter is exact. -/
  height : treeHeight r T = a
  /-- Clause (ii): a least root exists; strict order makes it unique. -/
  root : ∃ t, IsLeastIn r T t
  /-- Clause (iii): every occupied level is at most countable. -/
  levels : ∀ b, b ∈ˢ a → AtMostCountable (treeLevel r T b)
  /-- Clause (iv): a nonmaximal node has infinitely many immediate successors. -/
  splitting : ∀ t, t ∈ˢ T → ¬ IsMaximalIn r T t → InfiniteSet (treeImmediateSuccessors r T t)
  /-- Clause (v): nodes extend to every strictly higher level below the height. -/
  extension : ∀ t, t ∈ˢ T → ∀ b, b ∈ˢ a → nodeHeight r T t ∈ˢ b →
    ∃ s, s ∈ˢ treeLevel r T b ∧ r t s
  /-- Clause (vi): two limit-level nodes with identical predecessors coincide. -/
  limit_separation : ∀ b, b ∈ˢ a → IsLimitOrdinal b →
    ∀ x, x ∈ˢ treeLevel r T b → ∀ y, y ∈ˢ treeLevel r T b →
      initialSegment r T x = initialSegment r T y → x = y

/-- **Source:** Jech, Chapter 9, normality clause (ii), pp.114–115.
**Statement:** A normal tree's least root is unique.
**Proof:** Uniqueness of least points in the inherited strict order applies.
**Formalization:** This derives uniqueness from the root field instead of adding a second premise. -/
theorem IsNormalTreeOn.root_unique {r : V → V → Prop} {T a x y : V}
    (hT : IsNormalTreeOn r T a) (hx : IsLeastIn r T x) (hy : IsLeastIn r T y) : x = y :=
  hT.toIsStrictOrderOn.least_unique (Subset.refl T) hx hy

/-- **Source:** Jech, Chapter 9, the root clause in (9.9), pp.114–115.
**Statement:** A normal tree has nonzero height.
**Proof:** The root's node height belongs to the full height.
**Formalization:** In particular the six normality clauses do not admit an empty zero-height tree. -/
theorem IsNormalTreeOn.height_ne_zero {r : V → V → Prop} {T a : V}
    (hT : IsNormalTreeOn r T a) : a ≠ empty := by
  obtain ⟨t, ht, _⟩ := hT.root
  exact ne_empty_of_mem (hT.height ▸ nodeHeight_mem_treeHeight ht)

/-- **Source:** Jech, Chapter 9, extension clause (9.9)(v), p.115.
**Statement:** A normal tree of limit height has no maximal node.
**Proof:** The successor of a node's height is still below the limit height, and the extension clause supplies a strictly later node there.
**Formalization:** The limit-height hypothesis is explicit; successor-height trees may have terminal nodes. -/
theorem IsNormalTreeOn.not_maximal {r : V → V → Prop} {T a t : V}
    (hT : IsNormalTreeOn r T a) (ha : IsLimitOrdinal a) (ht : t ∈ˢ T) :
    ¬ IsMaximalIn r T t := by
  have hlevel := ha.succ_mem (hT.height ▸ nodeHeight_mem_treeHeight ht)
  obtain ⟨s, hs, hts⟩ := hT.extension t ht _ hlevel (self_mem_vsucc _)
  exact fun hm => hm.2 s (mem_treeLevel.mp hs).1 hts

/-- **Source:** Jech, Chapter 9, normality clauses (iv)–(v), pp.114–115.
**Statement:** Every node of a normal tree of limit height has infinitely many immediate successors.
**Proof:** The extension clause rules out maximality, so the splitting clause applies.
**Formalization:** This is a consequence of the exact normality definition. -/
theorem IsNormalTreeOn.successors_infinite {r : V → V → Prop} {T a t : V}
    (hT : IsNormalTreeOn r T a) (ha : IsLimitOrdinal a) (ht : t ∈ˢ T) :
    InfiniteSet (treeImmediateSuccessors r T t) := hT.splitting t ht (hT.not_maximal ha ht)

/-- **Source:** Jech, Chapter 9, Definition 9.15, p.116.
**Definition:** An Aronszajn tree has height omega one, at most countable levels, and only at most countable branches.
**Rationale:** Large antichains are allowed, unlike in the Suslin-tree definition.
**Formalization:** This predicate is stated without asserting that a witness exists. -/
structure IsAronszajnTreeOn (r : V → V → Prop) (T : V) : Prop
    extends IsTreeOn r T where
  /-- The height is exactly omega one. -/
  height : treeHeight r T = hartogs omega
  /-- Every level is at most countable. -/
  levels : ∀ a, AtMostCountable (treeLevel r T a)
  /-- Every maximal branch is at most countable. -/
  branches : ∀ B, IsBranchOn r T B → AtMostCountable B

/-- **Source:** Jech, Chapter 9, comparison of Definitions 9.12 and 9.15, pp.114,116.
**Statement:** Every Suslin tree is an Aronszajn tree.
**Proof:** Levels are antichains, so the Suslin antichain bound supplies countable levels; height and branch bounds are unchanged.
**Formalization:** The implication concerns a given tree, not the existence of either kind. -/
theorem IsSuslinTreeOn.aronszajn {r : V → V → Prop} {T : V}
    (hT : IsSuslinTreeOn r T) : IsAronszajnTreeOn r T :=
  ⟨hT.toIsTreeOn, hT.height, fun _ => hT.antichains _ (treeLevel_antichain hT.toIsTreeOn), hT.branches⟩

/-- **Source:** Jech, Chapter 9, branches of height-omega-one trees, pp.114,119.
**Statement:** A branch in a height-omega-one tree is uncountable exactly when its length is omega one.
**Proof:** Smaller branch lengths inject into omega by Hartogs; the branch order-type bijection transfers countability in both directions.
**Formalization:** Uses the actual branch graph, without any global choice of branch enumerations. -/
theorem branch_uncountable_iff_length_omegaOne {r : V → V → Prop} {T B : V}
    (hT : IsTreeOn r T) (hheight : treeHeight r T = hartogs omega)
    (hB : IsBranchOn r T B) :
    UncountableSet B ↔ branchLength r B = hartogs omega := by
  have he : EquinumerousSets B (branchLength r B) :=
    ⟨orderTypeMap r B, (orderTypeMap_isomorphism (hT.chain_wellOrder hB.1)).1⟩
  constructor
  · intro hu
    rcases ((branchLength_ordinal hT hB).subset_iff (hartogs_ordinal omega)).mp
        (hheight ▸ branchLength_le_treeHeight hT hB) with heq | hm
    · exact heq
    · exact ((uncountable_iff_not_atMostCountable.mp hu)
        (atMostCountable_iff_cardinalLE_omega.mpr (he.cardinalLE.trans (mem_hartogs_iff.mp hm).2))).elim
  · intro hlen
    apply uncountable_iff_not_atMostCountable.mpr
    intro hc
    exact hartogs_not_cardinalLE (omega : V) (hlen ▸ he.symm.cardinalLE.trans hc.cardinalLE)

/-- **Source:** Jech, Chapter 9, Definition 9.24 and the following branch family, p.119.
**Definition:** The uncountable branches form the separated subfamily of the carrier power set satisfying maximal-chain and uncountability conditions.
**Rationale:** Kurepa's branch count must refer to an actual set of branches.
**Formalization:** The power-set bound makes this a genuine internal carrier. -/
noncomputable def uncountableTreeBranches (r : V → V → Prop) (T : V) : V :=
  sep (power T) (fun B => IsBranchOn r T B ∧ UncountableSet B)

/-- **Source:** Jech, Chapter 9, the branch family in Definition 9.24, p.119.
**Statement:** Membership in the uncountable-branch carrier is exactly the branch and uncountability conditions.
**Proof:** A branch already lies in the node carrier, so the power-set bound is automatic.
**Formalization:** Both directions identify actual internal subsets. -/
theorem mem_uncountableTreeBranches {r : V → V → Prop} {T B : V} :
    B ∈ˢ uncountableTreeBranches r T ↔ IsBranchOn r T B ∧ UncountableSet B := by
  constructor
  · exact fun h => (mem_sep.mp h).2
  · exact fun h => mem_sep.mpr ⟨mem_power.mpr h.1.1.1, h⟩

/-- **Source:** Jech, Chapter 9, Definition 9.24(i)–(iii), p.119.
**Definition:** A Kurepa tree has height omega one, at most countable levels, and an internal injection of aleph two into its uncountable-branch carrier.
**Rationale:** Many long branches may coexist while each individual level remains small.
**Formalization:** The cardinal lower bound is witness-bearing and the branch collection is bounded by the node power set; no Kurepa-tree existence axiom is introduced. -/
structure IsKurepaTreeOn (r : V → V → Prop) (T : V) : Prop
    extends IsTreeOn r T where
  /-- The tree height is omega one. -/
  height : treeHeight r T = hartogs omega
  /-- Every level has at most countably many nodes. -/
  levels : ∀ a, AtMostCountable (treeLevel r T a)
  /-- At least aleph two actual branches are uncountable. -/
  many_branches : CardinalLE (aleph (vsucc (vsucc empty))) (uncountableTreeBranches r T)

end Jech.Chapter09
