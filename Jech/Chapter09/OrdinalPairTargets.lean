import Jech.Chapter09.PairCliques
import Jech.Chapter09.SierpinskiPartition
import Jech.Chapter02.GeometricOrders

/-!
# Exact ordinal targets for pair colorings

## Size and order type play different roles

A subset of a cardinal $\kappa$ with size $\kappa$ has inherited
order type exactly $\kappa$. Its order type is at most the ambient
ordinal, and a smaller ordinal could not have the same cardinality.
This observation converts a large monochromatic subset of a cardinal
into the exact ordinal target used by asymmetric arrow notation.

For the other target in Exercise 9.3, mere infinitude is not enough:
we need a monochromatic set of order type $\omega+1$. An infinite
monochromatic predecessor set below a point $\alpha$, with every
predecessor also compatible with $\alpha$, supplies this target.
First take an increasing omega-sequence of predecessors, then adjoin
$\alpha$ as its greatest point.

<details class="proof" markdown="1">
<summary>Appending the greatest point</summary>

Suppose $e$ is increasing on an ordinal $\beta$ and all its values
lie below $\alpha$. Extend the assignment to $\beta+1$ by sending
the new final position $\beta$ to $\alpha$. Its range is the old
range together with the new greatest point. Every old comparison
is preserved, and every old value is strictly below the new one.
This is an increasing surjection between linear orders, so it is
an order isomorphism. The proof constructs its actual graph.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, cardinal-sized subsets in Theorem 9.7 and Exercise 9.3, pp.112,121.
**Statement:** A subset of a cardinal which is equinumerous with it has exactly that inherited ordinal order type.
**Proof:** Its canonical order type is at most the ambient ordinal; initiality excludes a smaller equinumerous ordinal.
**Formalization:** The returned order-isomorphism witness is the actual canonical order-type graph. -/
theorem ordinalSubset_orderIsomorphic_cardinal {k H : V}
    (hk : IsCardinal k) (hH : H ⊆ˢ k) (he : EquinumerousSets H k) :
    OrderIsomorphic Mem Mem H k := by
  have hW := hk.ordinal.wellOrder.mono hH
  have hd := orderType_isOrdinal hW
  have hm := orderTypeMap_isomorphism hW
  have hle := orderType_subset_ordinal_le hk.ordinal hH
  have heq : orderType Mem H = k := by
    rcases (hd.subset_iff hk.ordinal).mp hle with heq | hlt
    · exact heq
    · exact (hk.not_cardinalLE_smaller hlt
        ((he.symm.trans ⟨orderTypeMap Mem H, hm.1⟩).cardinalLE)).elim
  exact ⟨orderTypeMap Mem H, heq ▸ hm⟩

/-- **Source:** Jech, Chapter 9, the omega-plus-one target in Exercise 9.3.
**Statement:** Appending a point strictly above an increasing ordinal sequence produces a subset with exact successor order type.
**Proof:** Extend the actual assignment by its prescribed greatest value; its graph is an increasing surjection onto the old range plus that point.
**Formalization:** The witness carrier is internal, and an actual graph proves the order type. -/
theorem orderPreserving_append_top {a b K e : V}
    (ha : IsOrdinal a) (hb : IsOrdinal b) (hKa : K ⊆ˢ a)
    (he : OrderPreserving Mem Mem b K e) :
    ∃ H, H ⊆ˢ binUnion K (sing a) ∧ OrderIsomorphic Mem Mem H (vsucc b) := by
  classical
  let H := binUnion (ran e) (sing a)
  let F : V → V := fun x => if x = b then a else value e x
  have hH : H ⊆ˢ binUnion K (sing a) := by
    intro x hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact mem_binUnion.mpr (Or.inl (he.1.2.2 x hx))
    · exact mem_binUnion.mpr (Or.inr hx)
  have hHa : H ⊆ˢ vsucc a := by
    intro x hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact mem_vsucc.mpr (Or.inl (hKa x (he.1.2.2 x hx)))
    · exact mem_vsucc.mpr (Or.inr (mem_sing.mp hx))
  have hm : ∀ x, x ∈ˢ vsucc b → F x ∈ˢ H := by
    intro x hx
    rcases mem_vsucc.mp hx with hx | hx
    · have hne : x ≠ b := fun h => hb.not_mem_self (h ▸ hx)
      rw [show F x = value e x from ite_eq_right hne]
      exact mem_binUnion.mpr (Or.inl (value_mem_ran he.1.1 (he.1.2.1.symm ▸ hx)))
    · subst x
      rw [show F b = a from ite_eq_left rfl]
      exact mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
  have hp : ∀ x, x ∈ˢ vsucc b → ∀ y, y ∈ˢ vsucc b → x ∈ˢ y → F x ∈ˢ F y := by
    intro x hx y hy hxy
    rcases mem_vsucc.mp hx with hx | hx <;> rcases mem_vsucc.mp hy with hy | hy
    · have hnx : x ≠ b := fun h => hb.not_mem_self (h ▸ hx)
      have hny : y ≠ b := fun h => hb.not_mem_self (h ▸ hy)
      rw [show F x = value e x from ite_eq_right hnx,
        show F y = value e y from ite_eq_right hny]
      exact he.2 x hx y hy hxy
    · subst y
      have hnx : x ≠ b := fun h => hb.not_mem_self (h ▸ hx)
      rw [show F x = value e x from ite_eq_right hnx,
        show F b = a from ite_eq_left rfl]
      exact hKa _ (function_value_mem he.1 hx)
    · subst x
      exact (hb.mem_asymm hy hxy).elim
    · subst x
      subst y
      exact (hb.not_mem_self hxy).elim
  have hs : ∀ y, y ∈ˢ H → ∃ x, x ∈ˢ vsucc b ∧ F x = y := by
    intro y hy
    rcases mem_binUnion.mp hy with hy | hy
    · obtain ⟨x, hx, hxy⟩ :=
        (sequence_enumerates_range ⟨hb, he.1.1, he.1.2.1⟩).mp hy
      refine ⟨x, mem_vsucc.mpr (Or.inl hx), ?_⟩
      have hne : x ≠ b := fun h => hb.not_mem_self (h ▸ hx)
      exact (show F x = value e x from ite_eq_right hne).trans hxy
    · exact ⟨b, self_mem_vsucc b, (ite_eq_left rfl).trans (mem_sing.mp hy).symm⟩
  have hi := graph_isomorphism_of_increasing_surjective
    hb.succ.wellOrder.toLinearOrderOn
    (ha.succ.wellOrder.toLinearOrderOn.toIsStrictOrderOn.mono hHa) F hm hp hs
  exact ⟨H, hH, ⟨inverse (graph (vsucc b) F), hi.inverse⟩⟩

/-- **Source:** Jech, Chapter 9, the infinite-clique case in Exercise 9.3, p.121.
**Statement:** An infinite apex clique below a countable ordinal contains a monochromatic subset of exact order type omega plus one.
**Proof:** The predecessor set is at most countable, hence countably infinite; take a canonical increasing omega-subsequence and append the apex.
**Formalization:** The ordered subset and its witnessing graph are internal, and this extraction introduces no additional Choice. -/
theorem infinite_apex_clique_omega_succ {f a i K : V}
    (ha : a ∈ˢ hartogs (omega : V)) (hK : IsApexClique f a i K) (hinf : InfiniteSet K) :
    ∃ H, H ⊆ˢ vsucc a ∧ OrderIsomorphic Mem Mem H (vsucc omega) ∧
      IsMonochromaticOn f H (vsucc (vsucc empty)) i := by
  have haO := (hartogs_ordinal (omega : V)).mem ha
  have hcount : CountableSet K := by
    have hamc : AtMostCountable K := atMostCountable_iff_cardinalLE_omega.mpr
      ((cardinalLE_of_subset hK.1).trans (mem_hartogs_iff.mp ha).2)
    rcases hamc with hfin | hc
    · exact (hinf hfin).elim
    · exact hc
  obtain ⟨e, he⟩ := wellOrder_cardinal_embedding (haO.wellOrder.mono hK.1)
    omega_isCardinal hcount
  obtain ⟨H, hH, htype⟩ := orderPreserving_append_top haO ordinal_omega hK.1 he
  refine ⟨H, ?_, htype, hK.2.mono hH⟩
  intro x hx
  rcases mem_binUnion.mp (hH x hx) with hx | hx
  · exact mem_vsucc.mpr (Or.inl (hK.1 x hx))
  · exact mem_vsucc.mpr (Or.inr (mem_sing.mp hx))

end Jech.Chapter09
