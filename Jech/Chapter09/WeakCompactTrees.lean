import Jech.Chapter09.TreeLexicographic
import Jech.Chapter09.OrderAgreementColoring
import Jech.Chapter09.LargeTreeCones
import Jech.Chapter09.WeakCompactInaccessible
import Jech.Chapter09.TreePropertyPartition

/-!
# Weak compactness gives the tree property

## Lemma 9.26(i)

**Statement.** Every weakly compact cardinal has the tree property.

Let $T$ be a tree of height $\kappa$ with levels of size below
$\kappa$. Weak compactness gives regularity, and the level-union
calculation shows that $T$ has size $\kappa$. Choose an actual
bijection between the node carrier and $\kappa$. These ordinal
labels take the place of the source's identification $T=\kappa$;
the original internal carrier and its tree relation are retained.

The closed-history comparison gives a linear order $\prec$
extending the tree order, with ordered cones above incomparable
nodes. Color a pair one when its increasing label orientation
agrees with $\prec$, and zero otherwise. Transport the partition
relation through the cardinality bijection. It yields a homogeneous
subset $H$ of the actual node carrier with size $\kappa$.

Let $B$ consist of the nodes with $\kappa$ strict successors in $H$.
The small-level argument already proved that $B$ meets every level.
It remains to show that $B$ is a chain.

<details class="proof" markdown="1">
<summary>Proof: alternating labels contradict homogeneity</summary>

Suppose two nodes of $B$ are incomparable. Name them so that
$x\prec y$. Their successor cones in $H$ both have full size,
so their ordinal labels are unbounded in $\kappa$. Choose nodes
$u,v,w$ with increasing labels, where $u,w$ extend $x$ and $v$
extends $y$.

Cone separation gives $u\prec v$ and $w\prec v$. Thus the
label-increasing pair $\{u,v\}$ has color one, whereas the
label-increasing pair $\{v,w\}$ has color zero. This contradicts
homogeneity of $H$. Every pair of members of $B$ is therefore
tree-comparable.

The height image of $B$ is all of $\kappa$. It is a cofinal chain,
hence has size $\kappa$. The established bounded-Zorn theorem extends
it to a maximal branch, still of size $\kappa$ and of exact ordinal
length $\kappa$. This final extension makes the result agree with
the chapter's definition of a branch as a maximal chain.

All arbitrary carrier comparisons and the maximal extension use the
explicit Axiom of Choice premise. The history comparison, the binary
coloring, and the finite choice of three witnesses use only the
supplied internal graphs.

</details>

## The characterization and the smaller-color conclusion

Together with Lemma 9.26(ii), the theorem identifies weak compactness
with inaccessibility plus the tree property. Both sides use their
previously established predicates: weak compactness remains the
binary pair partition property, and the tree property still
quantifies over actual small-level trees and maximal branches.

The proof of (ii) also gives a useful consequence: a weakly compact
cardinal has its full-sized pair partition property for every actual
color carrier of size below the cardinal.
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, comparability of the large-cone set in Lemma 9.26(i), p.120.
**Statement:** The nodes with full-sized successor cones in a homogeneous set form a chain in the original tree order.
**Proof:** Two incomparable such nodes have lexicographically separated cones; three increasing ordinal labels alternating between them produce two different pair colors inside the homogeneous set.
**Formalization:** The actual supplied injection labels the carrier, and each of the three witnesses follows from the proved full-cardinal label bound without an additional Choice premise. -/
theorem largeTreeCones_chain {r : V → V → Prop} {T k e H : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (hT : IsTreeOn r T) (he : IsInjectionFrom e T k)
    (hh : ∀ t, t ∈ˢ T → nodeHeight r T t ∈ˢ k) (hH : H ⊆ˢ T)
    (hhom : IsHomogeneousOn (orderAgreementColoring (TreeLexLT r T k e) T e) H (vsucc (vsucc empty))) :
    IsChainOn r T (largeTreeCones r T H k) := by
  have hlin := treeLex_linearOrder hT hk.ordinal he hh
  have hsep : ∀ x, x ∈ˢ largeTreeCones r T H k →
      ∀ y, y ∈ˢ largeTreeCones r T H k →
      x ≠ y → ¬ r x y → TreeLexLT r T k e x y → False := by
    intro x hx y hy hne hnxy hlex
    have hx' := mem_sep.mp hx
    have hy' := mem_sep.mp hy
    have hCX : treeSuccessorsIn r H x ⊆ˢ T := fun _ ht => hH _ (mem_sep.mp ht).1
    have hCY : treeSuccessorsIn r H y ⊆ˢ T := fun _ ht => hH _ (mem_sep.mp ht).1
    obtain ⟨u, hu, _⟩ := full_cardinal_subset_above_label hk hω he hCX hx'.2
      (hω _ empty_mem_omega)
    have hu' := mem_sep.mp hu
    have huT := hH u hu'.1
    obtain ⟨v, hv, huv⟩ := full_cardinal_subset_above_label hk hω he hCY hy'.2
      (function_value_mem he.1 huT)
    have hv' := mem_sep.mp hv
    have hvT := hH v hv'.1
    obtain ⟨w, hw, hvw⟩ := full_cardinal_subset_above_label hk hω he hCX hx'.2
      (function_value_mem he.1 hvT)
    have hw' := mem_sep.mp hw
    have hwT := hH w hw'.1
    have huvLex := treeLex_incomparable_cones hT hk.ordinal he hh hx'.1 hy'.1 huT hvT
      hne hnxy hlex (Or.inr hu'.2) (Or.inr hv'.2)
    have hwvLex := treeLex_incomparable_cones hT hk.ordinal he hh hx'.1 hy'.1 hwT hvT
      hne hnxy hlex (Or.inr hw'.2) (Or.inr hv'.2)
    have hvwNot := hlin.toIsStrictOrderOn.asymm hwT hvT hwvLex
    have huvNe : u ≠ v := by
      intro heq
      subst u
      exact (hk.ordinal.mem (function_value_mem he.1 hvT)).not_mem_self huv
    have hvwNe : v ≠ w := by
      intro heq
      subst v
      exact (hk.ordinal.mem (function_value_mem he.1 hwT)).not_mem_self hvw
    have hc := hhom _ (mem_subsetsOfSize_two.mpr ⟨u, hu'.1, v, hv'.1, huvNe, rfl⟩)
      _ (mem_subsetsOfSize_two.mpr ⟨v, hv'.1, w, hw'.1, hvwNe, rfl⟩)
    rw [orderAgreementColoring_value hk.ordinal he.1 huT hvT huv,
      orderAgreementColoring_value hk.ordinal he.1 hvT hwT hvw,
      ite_eq_left huvLex, ite_eq_right hvwNot] at hc
    exact natural_ne_vsucc empty_mem_omega hc.symm
  refine ⟨sep_subset, { irrefl := ?_, trans := ?_, trichotomy := ?_ }⟩
  · intro x hx hxx
    exact hT.irrefl (mem_sep.mp hx).1 hxx
  · intro x y z hx hy hz hxy hyz
    exact hT.trans (mem_sep.mp hx).1 (mem_sep.mp hy).1 (mem_sep.mp hz).1 hxy hyz
  · intro x y hx hy
    by_cases hxy : r x y
    · exact Or.inl hxy
    by_cases heq : x = y
    · exact Or.inr (Or.inl heq)
    by_cases hyx : r y x
    · exact Or.inr (Or.inr hyx)
    rcases hlin.trichotomy (mem_sep.mp hx).1 (mem_sep.mp hy).1 with hlex | heq' | hlex
    · exact (hsep x hx y hy heq hxy hlex).elim
    · exact (heq heq').elim
    · exact (hsep y hy x hx (fun h => heq h.symm) hyx hlex).elim

/-- **Source:** Jech, Chapter 9, Lemma 9.26(i), p.120.
**Statement:** Every weakly compact cardinal has the tree property for actual internal trees with smaller levels.
**Proof:** Label the node carrier by a cardinality bijection, find a full-sized homogeneous set for the verified history-order coloring, prove its large-cone nodes form a cofinal chain, and extend that chain to a full-sized maximal branch.
**Formalization:** Regularity is derived from weak compactness; carrier transport, exact level coverage, cone separation, and branch maximality are all supplied by proved internal constructions under explicit AC. -/
theorem lemma_9_26_i (hAC : AxiomOfChoice V) {k : V} (hk : IsWeaklyCompactCardinal k) :
    HasTreeProperty k := by
  refine ⟨hk.regular, hk.2.1, ?_⟩
  intro r T hT hheight hlevels
  have hcard : EquinumerousSets T k :=
    small_levels_tree_equinumerous hAC hk.regular hT hheight hlevels
  obtain ⟨e, he⟩ := hcard
  have heinj : IsInjectionFrom e T k := ⟨he.1, he.2.1⟩
  have hh : ∀ t, t ∈ˢ T → nodeHeight r T t ∈ˢ k :=
    fun t ht => hheight ▸ nodeHeight_mem_treeHeight ht
  have hpart : PartitionRelation T k (vsucc (vsucc empty)) (vsucc (vsucc empty)) :=
    hk.2.2.mono_source (show EquinumerousSets T k from ⟨e, he⟩).symm.cardinalLE
  obtain ⟨H, hH, hsize, hhom⟩ := hpart
    (orderAgreementColoring (TreeLexLT r T k e) T e)
    (orderAgreementColoring_isColoring _ _ _)
  have hchain := largeTreeCones_chain hk.1 hk.regular.2.1 hT heinj hh hH hhom
  have himage := largeTreeCones_height_image hAC hk.regular hk.2.1 hT hheight hH hsize hlevels
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.regular.2.1)
  have hcof : IsCofinalSubset (image (nodeHeight r T) (largeTreeCones r T H k)) k := by
    rw [himage]
    exact ⟨Subset.refl _, (hk.1.ordinal.limit_iff_union_eq).mp hlim⟩
  obtain ⟨B, hB, _, hBsize, _⟩ := cofinal_chain_extends_full_branch hAC hk.regular
    hT hheight hchain hcof
  exact ⟨B, hB, hBsize⟩

/-- **Source:** Jech, Chapter 9, the combined characterization in Lemma 9.26, pp.120–121.
**Statement:** Under explicit AC, weak compactness is equivalent to inaccessibility together with the tree property.
**Proof:** Weak compactness implies inaccessibility and the proved tree property; the converse is the previously proved coloring-tree implication.
**Formalization:** Both directions use the original chapter predicates and actual internal graph constructions rather than a redefinition of weak compactness. -/
theorem weaklyCompact_iff_inaccessible_treeProperty (hAC : AxiomOfChoice V) {k : V} :
    IsWeaklyCompactCardinal k ↔ IsInaccessibleCardinal hAC k ∧ HasTreeProperty k :=
  ⟨fun hk => ⟨hk.inaccessible hAC, lemma_9_26_i hAC hk⟩,
    fun h => lemma_9_26_ii hAC h.1 h.2⟩

/-- **Source:** Jech, Chapter 9, the smaller-color consequence of Lemma 9.26(ii), pp.120–121.
**Statement:** A weakly compact cardinal satisfies its full-sized pair relation for every smaller actual color carrier.
**Proof:** Derive inaccessibility and the tree property, then apply the proved arbitrary-smaller-color form of the coloring-tree theorem.
**Formalization:** Cardinality of the color carrier is an explicit internal comparison, including finite and empty carriers. -/
theorem IsWeaklyCompactCardinal.pair_partition (hAC : AxiomOfChoice V) {k I : V}
    (hk : IsWeaklyCompactCardinal k) (hI : CardinalLT I k) :
    PartitionRelation k k (vsucc (vsucc empty)) I :=
  treeProperty_pair_partition hAC (hk.inaccessible hAC) (lemma_9_26_i hAC hk) hI

end Jech.Chapter09

