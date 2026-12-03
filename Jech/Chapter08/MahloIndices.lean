import Jech.Chapter08.Mahlo

/-!
# Inaccessible indices and Mahloness

## What it means to be the kappa-th inaccessible

The **inaccessible index** of an ordinal $\lambda$ is the
order type of the inaccessible cardinals strictly below it.
For an inaccessible $\lambda$, this is exactly its position in
their increasing enumeration. The definition only looks below
the given bound; it does not require an unbounded class of
inaccessibles or a global enumeration of a proper class.

The index is at most $\lambda$, since it is the order type of
a subset of that ordinal. On inaccessible cardinals it is
strictly increasing. Moreover the index assignment below a fixed
ordinal is an actual internal order-isomorphism graph, namely
the canonical map to the order type of that set of inaccessibles.

A stationary subset of a regular cardinal $\kappa$ has order
type $\kappa$: its order type is at most $\kappa$, whereas
stationarity makes it unbounded and hence of cardinality
$\kappa$. Consequently a Mahlo cardinal is the $\kappa$-th
inaccessible. If an inaccessible has index strictly below itself,
the regular cardinals below it are therefore nonstationary.

<details class="proof" markdown="1">
<summary>Index comparison and the stationary calculation</summary>

The inaccessibles below a smaller ordinal are the initial
segment below that ordinal in the larger inaccessible set. The
order-type map sends an inaccessible to the type of this initial
segment, which is exactly its inaccessible index. This proves the
internal map and its strict increase without a new recursion.

For the stationary calculation, combine the actual order-type
bijection with the bijection between an unbounded subset and the
regular cardinal. A smaller order type would contradict the
cardinal's initiality. Apply this to the stationary inaccessible
set supplied by Mahloness, and similarly to the weakly
inaccessible set supplied by weak Mahloness.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, inaccessible enumeration consequences, pp.95–96; Exercise 8.6, p.103.
**Definition:** The inaccessible index is the inherited ordinal order type of the inaccessibles strictly below the argument.
**Rationale:** Gives the exact meaning of being the alpha-th inaccessible.
**Formalization:** A bounded internal order type, with no assumption of a proper class of inaccessibles. -/
noncomputable def inaccessibleIndex (hAC : AxiomOfChoice V) (a : V) : V :=
  orderType Mem (inaccessiblesBelow hAC a)

/-- **Source:** Jech, Chapter 8, ordinal inaccessible indices, pp.95–96.
**Statement:** The inaccessible index of an ordinal is an ordinal.
**Proof:** Its carrier inherits the ordinal membership well-order.
**Formalization:** Uses the existing exact order-type construction. -/
theorem inaccessibleIndex_ordinal (hAC : AxiomOfChoice V) {a : V} (ha : IsOrdinal a) :
    IsOrdinal (inaccessibleIndex hAC a) :=
  orderType_isOrdinal (ha.wellOrder.mono sep_subset)

/-- **Source:** Jech, Chapter 8, bounds on inaccessible indices, pp.95–96.
**Statement:** The inaccessible index of an ordinal is at most that ordinal.
**Proof:** A subset of an ordinal has no larger inherited order type.
**Formalization:** The non-strict comparison is actual ordinal inclusion. -/
theorem inaccessibleIndex_le (hAC : AxiomOfChoice V) {a : V} (ha : IsOrdinal a) :
    inaccessibleIndex hAC a ⊆ˢ a := orderType_subset_ordinal_le ha sep_subset

/-- **Source:** Jech, Chapter 8, inaccessible enumeration, pp.95–96.
**Statement:** Cutting the inaccessible set below k at a smaller ordinal gives exactly the inaccessible set below that ordinal.
**Proof:** Both membership tests require inaccessibility and being below the cut point; the upper carrier bound follows from inclusion.
**Formalization:** Equality is between the actual initial-segment and Separation carriers. -/
theorem inaccessiblesBelow_initialSegment (hAC : AxiomOfChoice V) {a k : V}
    (hak : a ⊆ˢ k) :
    initialSegment Mem (inaccessiblesBelow hAC k) a = inaccessiblesBelow hAC a := by
  apply ext
  intro x
  rw [mem_initialSegment, mem_inaccessiblesBelow, mem_inaccessiblesBelow]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hak x h.1, h.2⟩, h.1⟩⟩

/-- **Source:** Jech, Chapter 8, regressive inaccessible-index map in Exercise 8.6, p.103.
**Definition:** The internal graph assigns each inaccessible below k its inaccessible index.
**Rationale:** This is the actual function to which pressing down will be applied.
**Formalization:** Replacement forms a graph on the exact inaccessible carrier. -/
noncomputable def inaccessibleIndexMap (hAC : AxiomOfChoice V) (k : V) : V :=
  graph (inaccessiblesBelow hAC k) (inaccessibleIndex hAC)

/-- **Source:** Jech, Chapter 8, index-map evaluation, pp.95–96,103.
**Statement:** At an inaccessible below k, the index graph has the intended index value.
**Proof:** Evaluate its defining graph.
**Formalization:** The argument is restricted to the actual domain. -/
theorem inaccessibleIndexMap_value (hAC : AxiomOfChoice V) {k a : V}
    (ha : a ∈ˢ inaccessiblesBelow hAC k) :
    value (inaccessibleIndexMap hAC k) a = inaccessibleIndex hAC a :=
  value_graph_on _ _ ha

/-- **Source:** Jech, Chapter 8, canonical meaning of the inaccessible index, pp.95–96.
**Statement:** The index graph equals the canonical order-type map of the smaller inaccessible set.
**Proof:** At every argument its predecessor set is exactly the inaccessibles below that argument.
**Formalization:** Proves equality of the full internal graphs, not only an external correspondence. -/
theorem inaccessibleIndexMap_eq_orderTypeMap (hAC : AxiomOfChoice V) {k : V}
    (hk : IsOrdinal k) :
    inaccessibleIndexMap hAC k = orderTypeMap Mem (inaccessiblesBelow hAC k) := by
  apply function_ext (graph_isFunction _ _) (graph_isFunction _ _)
    (by rw [dom_graph, dom_graph])
  intro a ha
  have has : a ∈ˢ inaccessiblesBelow hAC k :=
    (dom_graph (inaccessiblesBelow hAC k) (inaccessibleIndex hAC)) ▸ ha
  rw [value_graph_on _ _ has, value_graph_on _ _ has,
    inaccessiblesBelow_initialSegment hAC (hk.subset_of_mem ((mem_inaccessiblesBelow hAC).mp has).1)]
  rfl

/-- **Source:** Jech, Chapter 8, increasing enumeration by inaccessible indices, pp.95–96.
**Statement:** The inaccessible-index graph is an order isomorphism onto the inaccessible index of the upper bound.
**Proof:** Rewrite it as the canonical order-type map.
**Formalization:** Supplies the actual bijection, exact domain and range, and both directions of order preservation. -/
theorem inaccessibleIndexMap_isomorphism (hAC : AxiomOfChoice V) {k : V}
    (hk : IsOrdinal k) :
    IsOrderIsomorphism Mem Mem (inaccessiblesBelow hAC k) (inaccessibleIndex hAC k)
      (inaccessibleIndexMap hAC k) := by
  rw [inaccessibleIndexMap_eq_orderTypeMap hAC hk]
  exact orderTypeMap_isomorphism (hk.wellOrder.mono sep_subset)

/-- **Source:** Jech, Chapter 8, strict inaccessible-index increase, pp.95–96,103.
**Statement:** An inaccessible below an ordinal has index strictly smaller than the index of that ordinal.
**Proof:** Its index is the value of the order-type bijection, hence a member of its codomain.
**Formalization:** No inaccessible condition on the upper ordinal is necessary. -/
theorem inaccessibleIndex_lt_of_inaccessible (hAC : AxiomOfChoice V) {a b : V}
    (ha : IsInaccessibleCardinal hAC a) (hb : IsOrdinal b) (hab : a ∈ˢ b) :
    inaccessibleIndex hAC a ∈ˢ inaccessibleIndex hAC b := by
  have hm := (mem_inaccessiblesBelow hAC).mpr ⟨hab, ha⟩
  have h := function_value_mem (inaccessibleIndexMap_isomorphism hAC hb).1.1 hm
  rwa [inaccessibleIndexMap_value hAC hm] at h

/-- **Source:** Jech, Chapter 8, full-length stationary enumeration used on p.96.
**Statement:** A stationary subset of a regular cardinal has that cardinal as its inherited ordinal order type.
**Proof:** Its order type is at most the cardinal, while stationarity gives full cardinality and initiality rules out a smaller type.
**Formalization:** Uses actual order-type and unbounded-subset bijections. -/
theorem IsStationary.orderType {k S : V} (hS : IsStationary k S)
    (hk : IsRegularCardinal k) : Jech.Chapter02.orderType Mem S = k := by
  have hW := hk.1.ordinal.wellOrder.mono hS.subset
  have ht := orderType_isOrdinal hW
  have hle := orderType_subset_ordinal_le hk.1.ordinal hS.subset
  have hSt : EquinumerousSets S (Jech.Chapter02.orderType Mem S) :=
    ⟨orderTypeMap Mem S, (orderTypeMap_isomorphism hW).1⟩
  have htk := hSt.symm.trans (hS.equinumerous hk)
  rcases (ht.subset_iff hk.1.ordinal).mp hle with he | hlt
  · exact he
  · exact (hk.1.2 _ hlt htk.symm).elim

/-- **Source:** Jech, Chapter 8, a Mahlo cardinal is the k-th inaccessible, p.96.
**Statement:** The inaccessible index of a Mahlo cardinal equals the cardinal itself.
**Proof:** Its smaller inaccessibles form a stationary set, whose inherited order type is the ambient regular cardinal.
**Formalization:** Gives exact equality of the bounded inaccessible order type with k. -/
theorem IsMahloCardinal.inaccessibleIndex_eq (hAC : AxiomOfChoice V) {k : V}
    (hk : IsMahloCardinal hAC k) : inaccessibleIndex hAC k = k :=
  (hk.stationary_inaccessibles hAC).orderType hk.1.1

/-- **Source:** Jech, Chapter 8, weakly inaccessible enumeration at a weakly Mahlo cardinal, p.96.
**Statement:** The smaller weakly inaccessible cardinals have inherited order type equal to the weakly Mahlo cardinal.
**Proof:** Apply the stationary order-type calculation to the proved stationary weakly inaccessible set.
**Formalization:** Makes the corresponding increasing-enumeration consequence explicit. -/
theorem IsWeaklyMahlo.weaklyInaccessible_orderType {k : V} (hk : IsWeaklyMahlo k) :
    orderType Mem (weaklyInaccessiblesBelow k) = k :=
  hk.stationary_inaccessibles.orderType hk.1.1

/-- **Source:** Jech, Chapter 8, early inaccessible indices, p.95.
**Statement:** If an inaccessible has index below itself, the regular cardinals below it are nonstationary.
**Proof:** Stationarity would make it Mahlo and force its index to equal itself.
**Formalization:** Uses the exact bounded index, so no global inaccessible enumeration is assumed. -/
theorem early_inaccessible_regulars_nonstationary (hAC : AxiomOfChoice V) {k : V}
    (hk : IsInaccessibleCardinal hAC k) (hidx : inaccessibleIndex hAC k ∈ˢ k) :
    ¬ IsStationary k (regularCardinalsBelow k) := by
  intro hs
  have he := (show IsMahloCardinal hAC k from ⟨hk, hs⟩).inaccessibleIndex_eq hAC
  rw [he] at hidx
  exact hk.1.1.ordinal.not_mem_self hidx

/-!
## Exercise 8.6: the first inaccessible equal to its own index

**Statement.** Let $\kappa$ be the least inaccessible cardinal
whose inaccessible index equals $\kappa$. Then $\kappa$ is
not Mahlo.

The equality of index and cardinal is necessary for Mahloness,
but the first such equality is still insufficient. At every
smaller inaccessible $\lambda$, its index is at most
$\lambda$ and cannot equal $\lambda$ by leastness. Thus the
index map is regressive on the smaller inaccessible set. It is
also strictly increasing there. If that set were stationary,
Fodor's theorem would force a stationary constant fibre, which
strict increase forbids.

<details class="proof" markdown="1">
<summary>Solution using the source's index map</summary>

Suppose $\kappa$ were Mahlo. Its smaller inaccessibles would
be stationary. The actual graph
$\lambda\mapsto\operatorname{index}(\lambda)$ is
regressive on that set because none of those smaller
inaccessibles equals its own index. Pressing down gives a
stationary fibre. Such a fibre is unbounded, so it contains two
points $\lambda<\mu$. Strict increase of the index gives
$\operatorname{index}(\lambda)<\operatorname{index}(\mu)$,
contradicting their common fibre value.

The proof yields a useful stronger conclusion: every Mahlo
cardinal has a smaller inaccessible equal to its own index. The
exercise follows by leastness. No existence of a first such
inaccessible is claimed.

</details>
-/

/-- **Source:** Jech, Chapter 8, regressive map in the hint to Exercise 8.6, p.103.
**Statement:** If no smaller inaccessible equals its own index, the actual inaccessible-index graph is regressive.
**Proof:** Index is at most the argument, and the hypothesis excludes equality at each inaccessible argument.
**Formalization:** Verifies functionality, exact domain, ordinal values, and the required strict inequality. -/
theorem inaccessibleIndexMap_regressive (hAC : AxiomOfChoice V) {k : V}
    (hk : IsOrdinal k)
    (hno : ∀ a, a ∈ˢ k → IsInaccessibleCardinal hAC a → inaccessibleIndex hAC a ≠ a) :
    IsRegressiveOn (inaccessibleIndexMap hAC k) (inaccessiblesBelow hAC k) := by
  refine ⟨graph_isFunction _ _, dom_graph _ _, ?_, ?_⟩
  · intro a ha
    rw [inaccessibleIndexMap_value hAC ha]
    exact inaccessibleIndex_ordinal hAC (hk.mem ((mem_inaccessiblesBelow hAC).mp ha).1)
  · intro a ha _
    have h := (mem_inaccessiblesBelow hAC).mp ha
    rw [inaccessibleIndexMap_value hAC ha]
    exact (inaccessibleIndex_ordinal hAC (hk.mem h.1)).mem_of_subset_of_ne (hk.mem h.1)
      (inaccessibleIndex_le hAC (hk.mem h.1)) (hno a h.1 h.2)

/-- **Source:** Jech, Chapter 8, pressing-down argument in Exercise 8.6, p.103.
**Statement:** A cardinal with no smaller inaccessible equal to its own index cannot be Mahlo.
**Proof:** Fodor makes the strictly increasing regressive index map constant on a stationary, hence unbounded, fibre; two increasing fibre points contradict strictness.
**Formalization:** Applies pressing down to the explicit internal index graph and proves the contradiction on its actual fibre. -/
theorem no_mahlo_without_smaller_index_fixed (hAC : AxiomOfChoice V) {k : V}
    (hno : ∀ a, a ∈ˢ k → IsInaccessibleCardinal hAC a → inaccessibleIndex hAC a ≠ a) :
    ¬ IsMahloCardinal hAC k := by
  intro hk
  have hlim := infinite_cardinal_isLimit hk.1.1.1
    ((ordinal_infinite_iff_omega_subset hk.1.1.1.ordinal).mpr hk.1.1.2.1)
  have hS := hk.stationary_inaccessibles hAC
  have hf := inaccessibleIndexMap_regressive hAC hk.1.1.1.ordinal hno
  obtain ⟨g, _, hT⟩ := fodor_fibre hAC hk.1.1 hk.1.2.1 hS hf
  obtain ⟨a, ha⟩ := hT.inhabited hlim
  obtain ⟨b, hb, hab⟩ := (cofinalSubset_iff_above hk.1.1.1.ordinal hT.subset).mp
    (hT.unbounded hlim) a (hT.subset a ha)
  have haF := mem_stationaryFiber.mp ha
  have hbF := mem_stationaryFiber.mp hb
  have hai := (mem_inaccessiblesBelow hAC).mp haF.1
  have hbi := (mem_inaccessiblesBelow hAC).mp hbF.1
  have hlt := inaccessibleIndex_lt_of_inaccessible hAC hai.2 hbi.2.1.1.ordinal hab
  have haeq : inaccessibleIndex hAC a = g :=
    (inaccessibleIndexMap_value hAC haF.1).symm.trans haF.2
  have hbeq : inaccessibleIndex hAC b = g :=
    (inaccessibleIndexMap_value hAC hbF.1).symm.trans hbF.2
  rw [haeq, hbeq] at hlt
  exact ((haeq ▸ inaccessibleIndex_ordinal hAC hai.2.1.1.ordinal)).not_mem_self hlt

/-- **Source:** Jech, Chapter 8, strengthened consequence of Exercise 8.6, p.103.
**Statement:** Every Mahlo cardinal has a smaller inaccessible equal to its own index.
**Proof:** Otherwise the preceding regressive-index contradiction rules out Mahloness.
**Formalization:** Gives an actual smaller ordinal witness, with both inaccessibility and exact index equality. -/
theorem IsMahloCardinal.smaller_index_fixed (hAC : AxiomOfChoice V) {k : V}
    (hk : IsMahloCardinal hAC k) :
    ∃ a, a ∈ˢ k ∧ IsInaccessibleCardinal hAC a ∧ inaccessibleIndex hAC a = a := by
  apply Classical.byContradiction
  intro hn
  exact no_mahlo_without_smaller_index_fixed hAC
    (fun a ha hi he => hn ⟨a, ha, hi, he⟩) hk

/-- **Source:** Jech, Chapter 8, Exercise 8.6, p.103.
**Statement:** The least inaccessible cardinal equal to its own inaccessible index is not Mahlo.
**Proof:** Mahloness would give a smaller inaccessible with the same fixed-index property, contradicting leastness.
**Formalization:** The source's inaccessibility, index equality, and leastness hypotheses are explicit; no such cardinal is assumed to exist. -/
theorem exercise_8_6 (hAC : AxiomOfChoice V) {k : V}
    (_hk : IsInaccessibleCardinal hAC k) (_hfix : inaccessibleIndex hAC k = k)
    (hleast : ∀ a, a ∈ˢ k → IsInaccessibleCardinal hAC a → inaccessibleIndex hAC a ≠ a) :
    ¬ IsMahloCardinal hAC k := no_mahlo_without_smaller_index_fixed hAC hleast

end Jech.Chapter08
