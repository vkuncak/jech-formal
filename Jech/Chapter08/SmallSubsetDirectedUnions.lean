import Jech.Chapter08.DirectedChains

/-!
# Closed families contain small directed unions

## Lemma 8.25

**Statement.** If $C$ is closed in $P_\kappa(A)$ and
$D\subseteq C$ is a nonempty directed family of cardinality
below $\kappa$, then $\bigcup D\in C$.

The definition of closedness mentions increasing chains, while
$D$ need only be directed. The proof converts a large directed
family into a chain of unions of smaller directed families.
This is a genuine induction on size; directedness alone does
not make the original family linearly ordered.

<details class="proof" markdown="1">
<summary>Proof by induction on the cardinality of the family</summary>

The finite and countable cases follow from the actual cofinal
omega-chain constructed in the preceding section. For an
uncountable size $\gamma$, enumerate
$D=\{d_\alpha:\alpha<\gamma\}$ and fix one binary
upper selector on $D$. Let $D_\alpha$ be the directed hull
of the initial segment through $d_\alpha$.

The hulls increase with $\alpha$, remain in $D$, and cover
$D$. Their size is at most
$\max(\aleph_0,|\alpha+1|)$, strictly below $\gamma$.
This bound is valid even when $\gamma$ is singular: one
fixed bound controls all finite stages of each hull. By the
inductive hypothesis $y_\alpha=\bigcup D_\alpha$ belongs
to $C$. The $y_\alpha$ form an increasing chain of length
$\gamma<\kappa$, with union exactly $\bigcup D$.
Closedness of $C$ therefore gives the conclusion.

The source's directed-family statement is used with a nonempty
family. Without that condition, its union is the empty point,
which need not belong to a closed family such as a nontrivial
cone.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private theorem directedUnions_le_lt {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive b a hbc hm

private theorem directedUnions_cardinal_max {a b : V} (ha : IsCardinal a) (hb : IsCardinal b) :
    IsCardinal (ordinalMax a b) := by
  rcases ha.ordinal.subset_total hb.ordinal with h | h
  · rw [ordinalMax_eq_right h]
    exact hb
  · rw [ordinalMax_eq_left h]
    exact ha

private theorem directedUnions_union_mono {X Y : V} (hXY : X ⊆ˢ Y) : sUnion X ⊆ˢ sUnion Y := by
  intro z hz
  obtain ⟨x, hx, hzx⟩ := mem_sUnion.mp hz
  exact mem_sUnion.mpr ⟨x, hXY x hx, hzx⟩

/-- **Source:** Jech, Chapter 8, full directed-union argument of Lemma 8.25, pp.101–102.
**Statement:** A closed small-subset family contains the union of every nonempty directed subfamily of size below the closure cardinal.
**Proof:** Induct on the family's cardinality, use a cofinal omega-chain for countable families, and for larger families use nested small directed hulls of an enumeration's initial segments.
**Formalization:** Every hull and chain is internally coded, the induction decreases the actual cardinal representative, and the uniform hull bound handles singular intermediate sizes. -/
theorem IsClosedOnSmallSubsets.directed_union {hAC : AxiomOfChoice V} {k A C D : V}
    (hC : IsClosedOnSmallSubsets hAC k A C) (hk : IsCardinal k) (hu : (omega : V) ∈ˢ k)
    (hD : D ⊆ˢ C) (hne : ∃ x, x ∈ˢ D) (hdir : IsDirectedByInclusion D) (hsmall : CardinalLT D k) :
    sUnion D ∈ˢ C := by
  classical
  have hall : ∀ g, IsOrdinal g → ∀ B, cardinality hAC B = g → B ⊆ˢ C →
      (∃ x, x ∈ˢ B) → IsDirectedByInclusion B → g ∈ˢ k → sUnion B ∈ˢ C := by
    apply ordinal_induction
    intro g hgo ih B hcard hBC hBne hBdir hgk
    by_cases hcount : g ⊆ˢ (omega : V)
    · have hBω : CardinalLE B (omega : V) := by
        have hBg : EquinumerousSets B g := hcard ▸ cardinality_equinumerous hAC B
        exact hBg.cardinalLE.trans (cardinalLE_of_subset hcount)
      exact hC.countable_directed_union hu hBC hBne hBdir hBω
    have hωg : (omega : V) ∈ˢ g := by
      rcases hgo.trichotomy ordinal_omega with h | he | h
      · exact (hcount (ordinal_omega.subset_of_mem h)).elim
      · exact (hcount (he ▸ Subset.refl _)).elim
      · exact h
    have hgc : IsCardinal g := hcard ▸ cardinality_isCardinal hAC B
    have hgl : IsLimitOrdinal g := infinite_cardinal_isLimit hgc
      ((ordinal_infinite_iff_omega_subset hgo).mpr (hgo.subset_of_mem hωg))
    have hBg : EquinumerousSets B g := hcard ▸ cardinality_equinumerous hAC B
    obtain ⟨e, he⟩ := hBg.symm
    obtain ⟨b, hb⟩ := binaryUpperSelector_exists hAC hBdir
    let seed := fun a => image (value e) (vsucc a)
    let hull := fun a => directedHull b (seed a)
    have hseed : ∀ a, a ∈ˢ g → seed a ⊆ˢ B := by
      intro a ha d hd
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
      exact function_value_mem he.1 ((IsOrdinal.succ_subset_iff hgo).mpr ha i hi)
    have hseed_member : ∀ a, a ∈ˢ g → value e a ∈ˢ seed a :=
      fun a _ => mem_image.mpr ⟨a, self_mem_vsucc a, rfl⟩
    have hhull : ∀ a, a ∈ˢ g → hull a ⊆ˢ B := fun a ha => directedHull_subset hb (hseed a ha)
    have hhull_ne : ∀ a, a ∈ˢ g → ∃ x, x ∈ˢ hull a :=
      fun a ha => ⟨value e a, subset_directedHull b (seed a) _ (hseed_member a ha)⟩
    have hhull_dir : ∀ a, a ∈ˢ g → IsDirectedByInclusion (hull a) :=
      fun a ha => directedHull_directed hb (hseed a ha)
    have hhull_small : ∀ a, a ∈ˢ g → cardinality hAC (hull a) ∈ˢ g := by
      intro a ha
      have hsa := hgl.succ_mem ha
      have hsaSmall : CardinalLT (vsucc a) g :=
        ⟨cardinalLE_of_subset (hgo.subset_of_mem hsa), fun h => hgc.2 _ hsa h.symm⟩
      have hseedSmall := smallSubsets_image_small hAC hsaSmall (value e)
      have hseedCard : cardinality hAC (seed a) ∈ˢ g := by
        have h := (cardinality_lt_iff hAC).mpr hseedSmall
        rwa [cardinality_of_cardinal hAC hgc] at h
      let m := ordinalMax omega (cardinality hAC (seed a))
      have hmc : IsCardinal m := directedUnions_cardinal_max omega_isCardinal (cardinality_isCardinal hAC _)
      have hωm : (omega : V) ⊆ˢ m := subset_binUnion_left _ _
      have hmg : m ∈ˢ g := (ordinalMax_mem_iff ordinal_omega
        (cardinality_isCardinal hAC _).ordinal hgo).mpr ⟨hωg, hseedCard⟩
      have hseedM : CardinalLE (seed a) m := (cardinality_equinumerous hAC _).cardinalLE.trans
        (cardinalLE_of_subset (subset_binUnion_right _ _))
      have hHullM := directedHull_cardinalLE hAC hb (hseed a ha) hmc hωm hseedM
      have hnorm := (cardinality_le_iff hAC).mpr hHullM
      rw [cardinality_of_cardinal hAC hmc] at hnorm
      exact directedUnions_le_lt (cardinality_isCardinal hAC _).ordinal hmc.ordinal hgo hnorm hmg
    have hstage : ∀ a, a ∈ˢ g → sUnion (hull a) ∈ˢ C := by
      intro a ha
      have hsmall := hhull_small a ha
      exact ih _ hsmall (hull a) rfl (Subset.trans (hhull a ha) hBC)
        (hhull_ne a ha) (hhull_dir a ha) (hk.ordinal.transitive g _ hgk hsmall)
    have hhull_mono : ∀ a, a ∈ˢ g → ∀ d, d ∈ˢ g → a ∈ˢ d → hull a ⊆ˢ hull d := by
      intro a _ d hd had
      apply directedHull_mono b
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      have hid : i ∈ˢ vsucc d := by
        rcases mem_vsucc.mp hi with hi | he
        · exact mem_vsucc.mpr (Or.inl ((hgo.mem hd).transitive a i had hi))
        · exact mem_vsucc.mpr (Or.inl (he.symm ▸ had))
      exact mem_image.mpr ⟨i, hid, rfl⟩
    let f := graph g (fun a => sUnion (hull a))
    have hf : IsFunctionFrom f g C := graph_isFunctionFrom hstage
    have hmono : IsInclusionIncreasing f g := by
      intro a ha d hd had
      rw [value_graph_on _ _ ha, value_graph_on _ _ hd]
      exact directedUnions_union_mono (hhull_mono a ha d hd had)
    have heq : sequenceSup f = sUnion B := by
      apply ext
      intro x
      constructor
      · intro hx
        obtain ⟨a, ha, hxa⟩ := (mem_sequenceSup hf.1).mp hx
        have hag := hf.2.1 ▸ ha
        rw [value_graph_on _ _ hag] at hxa
        exact directedUnions_union_mono (hhull a hag) x hxa
      · intro hx
        obtain ⟨d, hd, hxd⟩ := mem_sUnion.mp hx
        obtain ⟨a, ha, hea⟩ := surjection_value_surjective ⟨he.1, he.2.2⟩ hd
        have hdh : d ∈ˢ hull a := hea ▸ subset_directedHull b (seed a) _ (hseed_member a ha)
        apply (mem_sequenceSup hf.1).mpr
        refine ⟨a, hf.2.1.symm ▸ ha, ?_⟩
        rw [value_graph_on _ _ ha]
        exact mem_sUnion.mpr ⟨d, hdh, hxd⟩
    have hgn : g ≠ empty := ne_empty_of_mem hωg
    exact heq ▸ hC.chain_union hgo hgn hgk hf hmono
  have hDsmall := (cardinality_lt_iff hAC).mpr hsmall
  rw [cardinality_of_cardinal hAC hk] at hDsmall
  exact hall _ (cardinality_isCardinal hAC D).ordinal D rfl hD hne hdir hDsmall

/-- **Source:** Jech, Chapter 8, Lemma 8.25, pp.101–102.
**Statement:** Every closed family on P_kappa(A) contains the union of any nonempty directed subfamily of size less than kappa.
**Proof:** Apply the complete cardinality-induction theorem to the given closed family.
**Formalization:** Retains the source's regular uncountable context and explicitly states the necessary nonempty directed-family boundary. -/
theorem lemma_8_25 (hAC : AxiomOfChoice V) {k A C D : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hC : IsClosedOnSmallSubsets hAC k A C)
    (hD : D ⊆ˢ C) (hne : ∃ x, x ∈ˢ D) (hdir : IsDirectedByInclusion D) (hsmall : CardinalLT D k) :
    sUnion D ∈ˢ C := hC.directed_union hk.1 hu hD hne hdir hsmall

end Jech.Chapter08
