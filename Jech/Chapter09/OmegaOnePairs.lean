import Jech.Chapter09.OrdinalPairTargets
import Jech.Chapter09.DeltaStationary

/-!
# A stronger asymmetric relation on omega one

## Exercise 9.3

**Statement.** Every binary coloring of the pairs of $\omega_1$
has either a color-zero subset of order type $\omega_1$, or a
color-one subset of order type $\omega+1$:

$$\omega_1\longrightarrow(\omega_1,\omega+1)^2.$$

The final point in the second target matters. It is stronger than
finding a countably infinite monochromatic set: every point of the
increasing omega-sequence must also have the right color with one
greatest point above it.

<details class="proof" markdown="1">
<summary>Solution using maximal predecessor cliques and Fodor</summary>

For every $\alpha<\omega_1$, choose an inclusion-maximal set
$K_\alpha\subseteq\alpha$ such that every pair in
$K_\alpha\cup\{\alpha\}$ has color one. Bounded Zorn supplies
each clique, and one bounded application of Choice selects the
whole internal family.

If some $K_\alpha$ is infinite, take an increasing omega-sequence
from it and append $\alpha$. This produces the exact color-one
target $\omega+1$.

Suppose instead that all $K_\alpha$ are finite. The finite-trace
pressing-down argument already proved for the delta lemma yields
a set $I$ of size $\omega_1$ on which all $K_\alpha$ have one
common value $R$. Here each trace $K_\alpha\cap\alpha$ is simply
$K_\alpha$ itself. Thus the prior argument supplies equality of
the whole finite predecessor sets, not just equality of roots of
pairwise intersections. Its Fodor step and subsequent thinning are
retained as checked dependencies; the final index set is asserted
to have full size, which is all the argument needs.

Take $\alpha<\beta$ in $I$. If their pair had color one, then
$R\cup\{\alpha\}$ would be a larger admissible predecessor
clique below $\beta$. Its internal pairs have color one because
$R=K_\alpha$, and all its pairs with $\beta$ have color one
because $R=K_\beta$ and the remaining pair was assumed to have
color one. This contradicts maximality of $K_\beta=R$; the point
$\alpha$ is not in $R\subseteq\alpha$.

Consequently every pair in $I$ has color zero. Since $I$ is a
subset of $\omega_1$ of size $\omega_1$, its inherited order type
is exactly $\omega_1$, as required.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, Exercise 9.3, Fodor argument for finite predecessor sets.
**Statement:** An actual omega-one-indexed family of finite sets, each contained in its index, has one constant finite value on an omega-one-sized set of indices.
**Proof:** Specialize the checked stationary finite-trace thinning theorem at omega; every initial trace equals the whole value because of its predecessor bound.
**Formalization:** Returns actual index and value sets and an internal full-size bijection; no stationarity assertion about the final thinned set is added. -/
theorem finite_predecessor_family_constant (hAC : AxiomOfChoice V) {F : V}
    (hF : IsFunctionFrom F (hartogs omega) (power (hartogs omega)))
    (hsub : ∀ a, a ∈ˢ hartogs omega → value F a ⊆ˢ a)
    (hfin : ∀ a, a ∈ˢ hartogs omega → FiniteSet (value F a)) :
    ∃ I R, I ⊆ˢ hartogs omega ∧ EquinumerousSets I (hartogs omega) ∧
      FiniteSet R ∧ ∀ a, a ∈ˢ I → value F a = R := by
  obtain ⟨I, R, hI, hsize, hR, htrace, _⟩ := stationary_delta_thinning hAC
    omega_isCardinal (Subset.refl omega) (omega_selfPowerBelow hAC) hF
    (fun a ha => cardinalLT_omega_iff_finiteSet.mpr (hfin a ha))
  refine ⟨I, R, hI, hsize, cardinalLT_omega_iff_finiteSet.mp hR, ?_⟩
  intro a ha
  have he : inter (value F a) a = value F a := by
    apply ext
    intro x
    exact ⟨fun hx => (mem_inter.mp hx).1,
      fun hx => mem_inter.mpr ⟨hx, hsub a (hI a ha) x hx⟩⟩
  exact he.symm.trans (htrace a ha)

/-- **Source:** Jech, Chapter 9, Exercise 9.3, the common-clique contradiction.
**Statement:** On a family of ordinals with the same maximal color-one predecessor clique, every pair has color zero.
**Proof:** A color-one pair would allow its earlier endpoint to be adjoined to the later endpoint's maximal clique; the common clique is already compatible with both endpoints.
**Formalization:** The enlarged clique is an actual union with a singleton, and binary range typing supplies the remaining color. -/
theorem constant_maximal_apex_cliques_zero {k f I R : V}
    (hk : IsOrdinal k) (hf : IsColoring f k (vsucc (vsucc empty)) (vsucc (vsucc empty))) (hI : I ⊆ˢ k)
    (hclique : ∀ a, a ∈ˢ I → IsApexClique f a (vsucc empty) R)
    (hmax : ∀ a, a ∈ˢ I → ∀ L, IsApexClique f a (vsucc empty) L → R ⊆ˢ L → L = R) :
    IsMonochromaticOn f I (vsucc (vsucc empty)) empty := by
  have hforward : ∀ x, x ∈ˢ I → ∀ y, y ∈ˢ I → x ∈ˢ y →
      value f (upair x y) = empty := by
    intro x hx y hy hxy
    have hne : x ≠ y := fun he => (hk.mem (hI y hy)).not_mem_self (he ▸ hxy)
    have hnot : value f (upair x y) ≠ vsucc empty := by
      intro hone
      let L := binUnion R (sing x)
      have hLsub : L ⊆ˢ y := by
        intro z hz
        rcases mem_binUnion.mp hz with hz | hz
        · exact (hclique y hy).1 z hz
        · exact (mem_sing.mp hz) ▸ hxy
      have hLmono : IsMonochromaticOn f L (vsucc (vsucc empty)) (vsucc empty) :=
        (hclique x hx).2
      have hlink : ∀ z, z ∈ˢ L → z ≠ y → value f (upair z y) = vsucc empty := by
        intro z hz hzy
        rcases mem_binUnion.mp hz with hz | hz
        · exact monochromatic_pairs_iff.mp (hclique y hy).2 z
            (mem_binUnion.mpr (Or.inl hz)) y
            (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))) hzy
        · exact (mem_sing.mp hz) ▸ hone
      have hL : IsApexClique f y (vsucc empty) L :=
        ⟨hLsub, monochromatic_pairs_adjoin hLmono hlink⟩
      have he := hmax y hy L hL (fun z hz => mem_binUnion.mpr (Or.inl hz))
      have hxR : x ∈ˢ R := he ▸ mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
      exact (hk.mem (hI x hx)).not_mem_self ((hclique x hx).1 x hxR)
    have hc := function_value_mem hf
      (mem_subsetsOfSize_two.mpr ⟨x, hI x hx, y, hI y hy, hne, rfl⟩)
    rcases mem_two_iff.mp hc with hz | ho
    · exact hz
    · exact (hnot ho).elim
  apply monochromatic_pairs_iff.mpr
  intro x hx y hy hne
  rcases (hk.mem (hI x hx)).trichotomy (hk.mem (hI y hy)) with hxy | he | hyx
  · exact hforward x hx y hy hxy
  · exact (hne he).elim
  · rw [upair_comm]
    exact hforward y hy x hx hyx

/-- **Source:** Jech, Chapter 9, Exercise 9.3, p.121.
**Statement:** Every binary pair coloring of omega one has a color-zero subset of order type omega one or a color-one subset of order type omega plus one.
**Proof:** Select maximal apex cliques; an infinite one gives the successor-type target, while finite ones have a common value on a full-sized index family by the checked Fodor thinning. Maximality makes that family color zero.
**Formalization:** Both alternatives return internal subsets and exact order-isomorphism graphs, with all choices passed through the explicit premise. -/
theorem exercise_9_3 (hAC : AxiomOfChoice V) :
    AsymmetricPartitionRelation (hartogs (omega : V)) (hartogs omega) (vsucc omega) (vsucc (vsucc empty)) := by
  classical
  intro f hf
  let k : V := hartogs omega
  have hk : IsOrdinal k := hartogs_ordinal omega
  have hex : ∀ a, a ∈ˢ k → ∃ K, K ∈ˢ power k ∧
      IsApexClique f a (vsucc empty) K ∧
      ∀ L, IsApexClique f a (vsucc empty) L → K ⊆ˢ L → L = K := by
    intro a ha
    obtain ⟨K, hK, hmax⟩ := maximal_apex_clique hAC f a (vsucc empty) (hk.mem ha)
    exact ⟨K, mem_power.mpr (Subset.trans hK.1 (hk.subset_of_mem ha)), hK, hmax⟩
  obtain ⟨F, hF, hFspec⟩ := hAC.select k (power k)
    (fun a K => IsApexClique f a (vsucc empty) K ∧
      ∀ L, IsApexClique f a (vsucc empty) L → K ⊆ˢ L → L = K) hex
  by_cases hinfinite : ∃ a, a ∈ˢ k ∧ InfiniteSet (value F a)
  · obtain ⟨a, ha, hinf⟩ := hinfinite
    obtain ⟨H, hH, htype, hmono⟩ := infinite_apex_clique_omega_succ ha (hFspec a ha).1 hinf
    refine Or.inr ⟨H, Subset.trans hH ?_, htype, hmono⟩
    exact hk.succ_subset_iff.mpr ha
  · have hfin : ∀ a, a ∈ˢ k → FiniteSet (value F a) := by
      intro a ha
      exact Classical.byContradiction (fun hnot => hinfinite ⟨a, ha, hnot⟩)
    obtain ⟨I, R, hI, hsize, _, hconst⟩ := finite_predecessor_family_constant hAC hF
      (fun a ha => (hFspec a ha).1.1) hfin
    have hclique : ∀ a, a ∈ˢ I → IsApexClique f a (vsucc empty) R := by
      intro a ha
      exact hconst a ha ▸ (hFspec a (hI a ha)).1
    have hmax : ∀ a, a ∈ˢ I → ∀ L, IsApexClique f a (vsucc empty) L → R ⊆ˢ L → L = R := by
      intro a ha L hL hRL
      have h := (hFspec a (hI a ha)).2 L hL ((hconst a ha).symm ▸ hRL)
      exact h.trans (hconst a ha)
    exact Or.inl ⟨I, hI, ordinalSubset_orderIsomorphic_cardinal (hartogs_cardinal omega) hI hsize,
      constant_maximal_apex_cliques_zero hk hf hI hclique hmax⟩

end Jech.Chapter09
