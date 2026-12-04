import Jech.Chapter09.RegularPairAvoidance

/-!
# Applying the pair theorem inside arbitrary blocks

## Cardinal size and inherited order

In the singular case of Dushnik–Miller, the regular-cardinal theorem
is applied to subsets of a larger ordinal. Such a subset need not
have the order type of its cardinality. The argument only needs a
bijection when transferring its pair coloring to the regular cardinal.
The bijection sends homogeneous sets back with their exact cardinal
sizes, regardless of whether it preserves order.

There is one further step when the second alternative is obtained.
A countably infinite subset of an ordinal contains an increasing
copy of $\omega$: its well-order has order type at least the initial
ordinal $\omega$, so restrict its inverse order-type graph to that
initial segment. Restricting a monochromatic set preserves its color.
Consequently, the absence of an increasing color-one copy of
$\omega$ rules out every countably infinite color-one set in a block.

<details class="proof" markdown="1">
<summary>Transporting configurations and recovering an ordinal target</summary>

For an injection $e:A\longrightarrow B$, a finite configuration
$X\subseteq A$ is sent to its direct image $e[X]$. The restricted
injection bijects $X$ with $e[X]$, preserving the exact finite arity.
Thus $X\mapsto f(e[X])$ is an internal coloring on $A$.
Every configuration in the image of a homogeneous set is itself
the image of a configuration in the original set. This proves
preservation of its particular color, not merely unspecified
homogeneity.

Apply this to a bijection from a regular cardinal onto the chosen
block. The regular theorem supplies either a full-sized color-zero
set or a countably infinite color-one set. For a subset of an ordinal,
the latter has an increasing omega-subsequence by the canonical
order-type construction just described. All carriers, images,
colorings, and order witnesses remain internal sets.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, transferring the regular case to the blocks in Theorem 9.7, p.112.
**Definition:** Pull a coloring back by applying it to the direct image of each finite configuration under an internal graph's value map.
**Rationale:** A carrier injection preserves the finite sizes of the configurations.
**Formalization:** Replacement constructs an actual coloring graph on the stated configuration family. -/
noncomputable def pullbackConfigurationColoring (f A e n : V) : V :=
  graph (subsetsOfSize A n) (fun X => value f (image (value e) X))

/-- **Source:** Jech, Chapter 9, the configuration bijections in the singular case of Theorem 9.7.
**Statement:** Pullback along an internal injection is a correctly typed coloring with the same arity and color carrier.
**Proof:** The injection restricts to a bijection on each finite configuration, so its image belongs to the original coloring domain.
**Formalization:** Exact finite-size witnesses, rather than external cardinal arithmetic, justify the domain comparison. -/
theorem pullbackConfigurationColoring_isColoring {f A B e n I : V}
    (he : IsInjectionFrom e A B) (hf : IsColoring f B n I) :
    IsColoring (pullbackConfigurationColoring f A e n) A n I := by
  apply graph_isFunctionFrom
  intro X hX
  obtain ⟨hXA, hsize⟩ := mem_subsetsOfSize.mp hX
  apply function_value_mem hf
  apply mem_subsetsOfSize.mpr
  refine ⟨?_, hasSize_image_injective hsize ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact function_value_mem he.1 (hXA x hx)
  · intro x hx y hy hxy
    exact he.value_injective (hXA x hx) (hXA y hy) hxy

/-- **Source:** Jech, Chapter 9, pushing homogeneous block subsets forward in Theorem 9.7.
**Statement:** The injective image of a monochromatic set for the pulled-back coloring has the same specified color for the original coloring.
**Proof:** Every finite configuration in that image is the direct image of an original configuration, and the defining pullback graph has that value.
**Formalization:** Preserves the designated zero or one color and includes the vacuous configuration boundaries. -/
theorem monochromatic_image_pullback {f A B e H n i : V}
    (he : IsInjectionFrom e A B) (hH : H ⊆ˢ A)
    (hmono : IsMonochromaticOn (pullbackConfigurationColoring f A e n) H n i) :
    IsMonochromaticOn f (image (value e) H) n i := by
  intro X hX
  have hinj : ∀ x, x ∈ˢ H → ∀ y, y ∈ˢ H → value e x = value e y → x = y :=
    fun _ hx _ hy hxy => he.value_injective (hH _ hx) (hH _ hy) hxy
  rw [subsetsOfSize_image hinj] at hX
  obtain ⟨Y, hY, rfl⟩ := mem_image.mp hX
  have hm := hmono Y hY
  change value (graph (subsetsOfSize A n) _) Y = i at hm
  rwa [value_graph_on _ _ (subsetsOfSize_mono hH Y hY)] at hm

/-- **Source:** Jech, Chapter 9, ordered versus cardinal homogeneous subsets in Theorem 9.7.
**Statement:** A monochromatic subset of an ordinal with cardinal size k contains a monochromatic subset of exact order type k.
**Proof:** Embed the initial ordinal k increasingly into the inherited well-order and use the image of that internal increasing graph.
**Formalization:** The larger set is not incorrectly identified with its cardinal order type; a separate actual subset and order isomorphism are returned. -/
theorem monochromatic_cardinal_suborder {A H k f n i : V}
    (hA : IsOrdinal A) (hH : H ⊆ˢ A) (hk : IsCardinal k)
    (hsize : EquinumerousSets H k) (hmono : IsMonochromaticOn f H n i) :
    ∃ K, K ⊆ˢ H ∧ OrderIsomorphic Mem Mem K k ∧ IsMonochromaticOn f K n i := by
  obtain ⟨e, he⟩ := wellOrder_cardinal_embedding (hA.wellOrder.mono hH) hk hsize
  let K := image (value e) k
  have hKH : K ⊆ˢ H := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact function_value_mem he.1 ha
  have hiso := graph_isomorphism_of_increasing_surjective hk.ordinal.wellOrder.toLinearOrderOn
    (hA.wellOrder.toLinearOrderOn.toIsStrictOrderOn.mono (Subset.trans hKH hH))
    (value e) (fun a ha => mem_image.mpr ⟨a, ha, rfl⟩) he.2
    (by intro x hx; obtain ⟨a, ha, heq⟩ := mem_image.mp hx; exact ⟨a, ha, heq.symm⟩)
  exact ⟨K, hKH, ⟨inverse (graph k (value e)), hiso.inverse⟩, hmono.mono hKH⟩

/-- **Source:** Jech, Chapter 9, the regular theorem on the smaller blocks in Theorem 9.7, p.112.
**Statement:** A subset of regular infinite cardinal size has either a color-zero subset of that full size or a countably infinite color-one subset, for every ambient binary pair coloring.
**Proof:** Pull the coloring back by a bijection from the cardinal, apply the checked regular Dushnik–Miller theorem, and push the resulting subset forward.
**Formalization:** Only cardinal sizes are asserted for the image blocks; no order preservation by the relabeling bijection is assumed. -/
theorem regular_pair_coloring_dichotomy (hAC : AxiomOfChoice V) {k A B f : V}
    (hk : IsRegularCardinal k) (hAB : A ⊆ˢ B) (hsize : EquinumerousSets A k)
    (hf : IsColoring f B (vsucc (vsucc empty)) (vsucc (vsucc empty))) :
    (∃ H, H ⊆ˢ A ∧ EquinumerousSets H k ∧ IsMonochromaticOn f H (vsucc (vsucc empty)) empty) ∨
      (∃ H, H ⊆ˢ A ∧ CountableSet H ∧ IsMonochromaticOn f H (vsucc (vsucc empty)) (vsucc empty)) := by
  obtain ⟨e, he⟩ := hsize.symm
  have heI : IsInjectionFrom e k B :=
    ⟨⟨he.1.1, he.1.2.1, Subset.trans he.1.2.2 hAB⟩, he.2.1⟩
  have hpush : ∀ H, H ⊆ˢ k → image (value e) H ⊆ˢ A ∧
      EquinumerousSets H (image (value e) H) := by
    intro H hH
    refine ⟨?_, hasSize_image_injective (EquinumerousSets.refl H) ?_⟩
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      exact function_value_mem he.1 (hH a ha)
    · intro a ha b hb heq
      exact bijection_value_injective he (hH a ha) (hH b hb) heq
  rcases dushnik_miller_regular hAC hk (pullbackConfigurationColoring f k e (vsucc (vsucc empty)))
      (pullbackConfigurationColoring_isColoring heI hf) with
      ⟨H, hH, ⟨q, hq⟩, hmono⟩ | ⟨H, hH, ⟨q, hq⟩, hmono⟩
  · exact Or.inl ⟨image (value e) H, (hpush H hH).1,
      (hpush H hH).2.symm.trans ⟨q, hq.1⟩, monochromatic_image_pullback heI hH hmono⟩
  · exact Or.inr ⟨image (value e) H, (hpush H hH).1,
      (hpush H hH).2.symm.trans ⟨q, hq.1⟩, monochromatic_image_pullback heI hH hmono⟩

/-- **Source:** Jech, Chapter 9, extracting the color-zero blocks in the singular case of Theorem 9.7, p.112.
**Statement:** If an ordinal carrier has no color-one copy of omega, each subset of regular infinite cardinal size has a color-zero subset of that full size.
**Proof:** The regular block dichotomy's other alternative would contain an increasing omega-subsequence with the same color.
**Formalization:** The no-omega hypothesis refers to exact internal order-isomorphism witnesses, and the conclusion returns an actual full-sized subset. -/
theorem regular_block_zero_of_no_omega (hAC : AxiomOfChoice V) {k A B f : V}
    (hk : IsRegularCardinal k) (hB : IsOrdinal B) (hAB : A ⊆ˢ B)
    (hsize : EquinumerousSets A k) (hf : IsColoring f B (vsucc (vsucc empty)) (vsucc (vsucc empty)))
    (hno : ¬ ∃ H, H ⊆ˢ B ∧ OrderIsomorphic Mem Mem H omega ∧
      IsMonochromaticOn f H (vsucc (vsucc empty)) (vsucc empty)) :
    ∃ H, H ⊆ˢ A ∧ EquinumerousSets H k ∧ IsMonochromaticOn f H (vsucc (vsucc empty)) empty := by
  rcases regular_pair_coloring_dichotomy hAC hk hAB hsize hf with h | ⟨H, hHA, hc, hm⟩
  · exact h
  · obtain ⟨K, hKH, htype, hmono⟩ := monochromatic_cardinal_suborder hB
      (Subset.trans hHA hAB) omega_isCardinal hc hm
    exact (hno ⟨K, Subset.trans hKH (Subset.trans hHA hAB), htype, hmono⟩).elim

end Jech.Chapter09
