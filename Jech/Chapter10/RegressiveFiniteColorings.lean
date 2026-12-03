import Jech.Chapter10.NormalMeasureRamsey

/-!
# Regressive colorings of finite subsets

## Exercise 10.6

**Statement.** Let $U$ be a normal measure on an uncountable
cardinal $\kappa$, and let $f:[\kappa]^{<\omega}\to\kappa$.
Suppose that for every nonempty finite configuration $s$,

$$f(s)=0\quad\text{or}\quad f(s)<\min s.$$

Prove that some $H\in U$ makes $f$ constant on $[H]^n$
for each natural number $n$.

The unique empty configuration already gives homogeneity at
arity zero. Its value therefore needs no further restriction
for the conclusion. Requiring that value also to be zero, if
one uses that convention in the displayed hypothesis, gives
the same result.

For a nonempty finite set of ordinals, being below its least
member is equivalent to being below every member. The formal
regressiveness condition uses the latter description, and
the equivalence with the actual least-member operation is
proved below. This avoids introducing an arbitrary minimum
for the empty configuration.

<details class="proof" markdown="1">
<summary>Solution of Exercise 10.6</summary>

Induct on the arity. For a fixed point $\alpha$, color an
$n$-configuration by the value of $f$ after adjoining
$\alpha$, using zero on configurations already containing
$\alpha$. This local coloring is again regressive: whenever
its value is nonzero, it lies below every original point of
the configuration.

The induction hypothesis gives a large homogeneous set.
Trim it above $\alpha$. Its common local color is either
zero or below $\alpha$, because the adjoined point belongs
to every configuration used to define that color. Select
these trimmed sets and their colors for all $\alpha$.
The selected color graph is regressive away from zero;
normality makes it constant on a large set. The diagonal
gluing argument from Theorem 10.22 now gives homogeneity at
the next arity.

Finally choose large homogeneous sets for the individual
arities and intersect their actual countable family. Countable
completeness preserves largeness, and restriction preserves
each arity's homogeneity.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07 Jech.Chapter08 Jech.Chapter09

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, the finite-arity regressiveness condition in Exercise 10.6, p.137.
**Definition:** A carrier-valued coloring is regressive when every nonzero color lies below every member of its configuration.
**Rationale:** On nonempty ordinal configurations this is exactly the condition of lying below the minimum.
**Formalization:** The empty configuration imposes no comparison, while its unique zero-arity homogeneity remains automatic. -/
def IsRegressiveColoring (f k n : V) : Prop :=
  IsColoring f k n k ∧ ∀ X, X ∈ˢ Jech.Chapter09.subsetsOfSize k n →
    ∀ a, a ∈ˢ X → value f X = empty ∨ value f X ∈ˢ a

/-- **Source:** Jech, Chapter 10, the minimum formulation in Exercise 10.6, p.137.
**Statement:** For a nonempty subset of an ordinal, a value is zero or below every point exactly when it is zero or below the actual least point.
**Proof:** Apply the every-point condition to the least member; in the reverse direction use leastness and ordinal transitivity.
**Formalization:** Nonemptiness is explicit and the minimum is the established bounded ordinalLeast construction. -/
theorem regressive_configuration_iff_minimum {k X c : V} (hk : IsOrdinal k)
    (hX : X ⊆ˢ k) (hne : ∃ a, a ∈ˢ X) :
    (∀ a, a ∈ˢ X → c = empty ∨ c ∈ˢ a) ↔
      c = empty ∨ c ∈ˢ ordinalLeast k (fun a => a ∈ˢ X) := by
  obtain ⟨a, ha⟩ := hne
  have hm := ordinalLeast_spec hk (fun a => a ∈ˢ X) ⟨a, hX a ha, ha⟩
  constructor
  · intro h
    exact h _ hm.2.1
  · intro h b hb
    rcases h with he | h
    · exact Or.inl he
    · apply Or.inr
      rcases hm.2.2 b (hX b hb) hb with he | hmb
      · exact he.symm ▸ h
      · exact (hk.mem (hX b hb)).transitive _ _ hmb h

/-- **Source:** Jech, Chapter 10, induction step suggested in Exercise 10.6, p.137.
**Statement:** Large homogeneous sets for regressive n-configuration colorings give large homogeneous sets for regressive successor-configuration colorings.
**Proof:** Construct the local regressive colorings, trim selected homogeneous sets above their indexing point, press down the resulting local-color graph, and use diagonal gluing.
**Formalization:** Local color bounds are proved from an actual configuration, including arity zero; all selected families and graphs are internal.
**Axiom note:** AC is explicit for the bounded simultaneous selections. -/
theorem normalMeasure_regressive_successor (hAC : AxiomOfChoice V) {U k n : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) (hU : IsNormalMeasure U k)
    (hn : n ∈ˢ (omega : V))
    (ih : ∀ g, IsRegressiveColoring g k n → ∃ H, H ∈ˢ U ∧ IsHomogeneousOn g H n)
    (f : V) (hf : IsRegressiveColoring f k (vsucc n)) :
    ∃ H, H ∈ˢ U ∧ IsHomogeneousOn f H (vsucc n) := by
  classical
  let R : V → V → Prop := fun a H => H ∈ˢ U ∧
    ∃ c, c ∈ˢ k ∧ (c = empty ∨ c ∈ˢ a) ∧
      ∀ Y, Y ∈ˢ Jech.Chapter09.subsetsOfSize H n → value f (binUnion Y (sing a)) = c
  have hpossible : ∀ a, a ∈ˢ k → ∃ H, H ∈ˢ power k ∧ R a H := by
    intro a ha
    have happ : ∀ Y, Y ∈ˢ Jech.Chapter09.subsetsOfSize k n → ¬ a ∈ˢ Y →
        binUnion Y (sing a) ∈ˢ Jech.Chapter09.subsetsOfSize k (vsucc n) := by
      intro Y hY haY
      have hd := mem_subsetsOfSize.mp hY
      refine mem_subsetsOfSize.mpr ⟨?_, hasSize_adjoin hd.2 hn haY⟩
      intro b hb
      rcases mem_binUnion.mp hb with hb | hb
      · exact hd.1 b hb
      · exact (mem_sing.mp hb).symm ▸ ha
    let F : V → V := fun Y => if a ∈ˢ Y then empty else value f (binUnion Y (sing a))
    let g := graph (Jech.Chapter09.subsetsOfSize k n) F
    have hg : IsRegressiveColoring g k n := by
      constructor
      · apply graph_isFunctionFrom
        intro Y hY
        change (if a ∈ˢ Y then empty else value f (binUnion Y (sing a))) ∈ˢ k
        by_cases haY : a ∈ˢ Y
        · rw [ite_eq_left haY]
          exact hω empty empty_mem_omega
        · rw [ite_eq_right haY]
          exact function_value_mem hf.1 (happ Y hY haY)
      · intro Y hY b hb
        rw [show value g Y = F Y from value_graph_on _ _ hY]
        change (if a ∈ˢ Y then empty else value f (binUnion Y (sing a))) = empty ∨
          (if a ∈ˢ Y then empty else value f (binUnion Y (sing a))) ∈ˢ b
        by_cases haY : a ∈ˢ Y
        · rw [ite_eq_left haY]
          exact Or.inl rfl
        · rw [ite_eq_right haY]
          exact hf.2 _ (happ Y hY haY) b (mem_binUnion.mpr (Or.inl hb))
    obtain ⟨K, hK, hKhom⟩ := ih g hg
    let H := inter K (finalSegment k a)
    have hH : H ∈ˢ U := hU.inter_mem hK (hU.toIsCardinalMeasure.finalSegment_mem hk hω ha)
    have hHk := hU.mem_subset hH
    have hHinf := (hU.toIsUltrafilterOn.nonprincipal_iff_infinite_members.mp hU.nonprincipal) H hH
    obtain ⟨c, hck, hc⟩ := (homogeneous_iff_monochromatic hg.1 hHk
      (subsetsOfSize_nonempty_of_infinite hHinf hn)).mp (hKhom.mono (inter_subset_left _ _))
    have havoid : ∀ Y, Y ∈ˢ Jech.Chapter09.subsetsOfSize H n → ¬ a ∈ˢ Y := by
      intro Y hY haY
      exact (hk.ordinal.mem ha).not_mem_self
        (mem_finalSegment.mp (mem_inter.mp ((mem_subsetsOfSize.mp hY).1 a haY)).2).2
    have hlocal : ∀ Y, Y ∈ˢ Jech.Chapter09.subsetsOfSize H n →
        value f (binUnion Y (sing a)) = c := by
      intro Y hY
      have hv := hc Y hY
      change value (graph (Jech.Chapter09.subsetsOfSize k n) F) Y = c at hv
      rw [value_graph_on _ _ (subsetsOfSize_mono hHk Y hY)] at hv
      change (if a ∈ˢ Y then empty else value f (binUnion Y (sing a))) = c at hv
      rwa [ite_eq_right (havoid Y hY)] at hv
    obtain ⟨Y, hY⟩ := subsetsOfSize_nonempty_of_infinite hHinf hn
    have hbound := hf.2 _ (happ Y (subsetsOfSize_mono hHk Y hY) (havoid Y hY)) a
      (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)))
    rw [hlocal Y hY] at hbound
    exact ⟨H, mem_power.mpr hHk, hH, c, hck, hbound, hlocal⟩
  obtain ⟨X, _, hX⟩ := hAC.select k (power k) R hpossible
  obtain ⟨C, hCF, hC⟩ := hAC.select k k
    (fun a c => (c = empty ∨ c ∈ˢ a) ∧
      ∀ Y, Y ∈ˢ Jech.Chapter09.subsetsOfSize (value X a) n →
        value f (binUnion Y (sing a)) = c) (fun a ha => (hX a ha).2)
  have hreg : IsRegressiveOn C k := by
    refine ⟨hCF.1, hCF.2.1, ?_, ?_⟩
    · intro a ha
      exact hk.ordinal.mem (function_value_mem hCF ha)
    · intro a ha hne
      rcases (hC a ha).1 with he | h
      · rw [he]
        exact (ordinal_empty (V := V)).mem_of_subset_of_ne (hk.ordinal.mem ha) (empty_subset a) (Ne.symm hne)
      · exact h
  obtain ⟨i, hi⟩ := hU.regressive_fibre hk.ordinal hU.whole_mem hreg
  let T := graph k (value X)
  have hT : IsFunctionFrom T k U := graph_isFunctionFrom (fun a ha => (hX a ha).1)
  apply normalMeasure_diagonal_homogeneous hk.ordinal hU hn hT hi
  intro a ha Y hY
  rw [show value T a = value X a from value_graph_on k _ ha] at hY
  exact (hC a ha).2 Y hY

/-- **Source:** Jech, Chapter 10, fixed-arity induction in Exercise 10.6, p.137.
**Statement:** Every regressive coloring of a fixed finite arity has a homogeneous member of a normal measure.
**Proof:** Apply internal natural induction using zero-arity homogeneity and the constructed regressive successor step.
**Formalization:** The bound is regressiveness, with no assumption that the entire color range has size below kappa. -/
theorem normalMeasure_regressive_arity (hAC : AxiomOfChoice V) {U k n : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) (hU : IsNormalMeasure U k)
    (hn : n ∈ˢ (omega : V)) :
    ∀ f, IsRegressiveColoring f k n → ∃ H, H ∈ˢ U ∧ IsHomogeneousOn f H n := by
  apply natural_induction (fun n => ∀ f, IsRegressiveColoring f k n →
    ∃ H, H ∈ˢ U ∧ IsHomogeneousOn f H n) ?_ ?_ hn
  · intro f _
    exact ⟨k, hU.whole_mem, homogeneous_zero f k⟩
  · intro m hm ih
    exact normalMeasure_regressive_successor hAC hk hω hU hm ih

/-- **Source:** Jech, Chapter 10, Exercise 10.6, p.137.
**Statement:** A regressive map on all finite subsets of an uncountable cardinal is homogeneous at every arity on one member of a normal measure.
**Proof:** Construct each fixed-arity restriction, apply the regressive induction, and intersect the actual countable family of selected homogeneous sets.
**Formalization:** The every-member comparison is proved equivalent to the source's minimum condition on nonempty configurations; the empty configuration causes no extra assumption.
**Axiom note:** AC is explicit for the selected homogeneous family, and uncountability supplies countable completeness. -/
theorem exercise_10_6 (hAC : AxiomOfChoice V) {U k f : V} (hk : IsCardinal k)
    (hω : (omega : V) ∈ˢ k) (hU : IsNormalMeasure U k)
    (hf : IsFunctionFrom f (finiteSubsets k) k)
    (hreg : ∀ Y, Y ∈ˢ finiteSubsets k → ∀ a, a ∈ˢ Y → value f Y = empty ∨ value f Y ∈ˢ a) :
    ∃ H, H ∈ˢ U ∧ ∀ n, n ∈ˢ (omega : V) → IsHomogeneousOn f H n := by
  have hpossible : ∀ n, n ∈ˢ (omega : V) → ∃ H, H ∈ˢ U ∧ IsHomogeneousOn f H n := by
    intro n hn
    let g := graph (Jech.Chapter09.subsetsOfSize k n) (value f)
    have hfin : ∀ Y, Y ∈ˢ Jech.Chapter09.subsetsOfSize k n → Y ∈ˢ finiteSubsets k := by
      intro Y hY
      have hd := mem_subsetsOfSize.mp hY
      exact mem_finiteSubsets.mpr ⟨hd.1, n, hn, hd.2⟩
    have hg : IsRegressiveColoring g k n := by
      refine ⟨graph_isFunctionFrom (fun Y hY => function_value_mem hf (hfin Y hY)), ?_⟩
      intro Y hY a ha
      rw [show value g Y = value f Y from value_graph_on _ _ hY]
      exact hreg Y (hfin Y hY) a ha
    obtain ⟨H, hH, hhom⟩ := normalMeasure_regressive_arity hAC hk (hk.ordinal.subset_of_mem hω) hU hn g hg
    refine ⟨H, hH, (homogeneous_congr_values ?_).mp hhom⟩
    intro Y hY
    exact value_graph_on (Jech.Chapter09.subsetsOfSize k n) (value f)
      (subsetsOfSize_mono (hU.mem_subset hH) Y hY)
  obtain ⟨F, hF, hhom⟩ := hAC.select omega U (fun n H => IsHomogeneousOn f H n) hpossible
  let W := image (value F) omega
  have hW : W ⊆ˢ U := by
    intro H hH
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hH
    exact function_value_mem hF hn
  let H := familyInter k W
  have hH : H ∈ˢ U := (hU.toIsCardinalMeasure.countablyComplete hk hω).countable_inter_mem
    hW (atMostCountable_image (Or.inr omega_countable) _)
  refine ⟨H, hH, ?_⟩
  intro n hn
  apply (hhom n hn).mono
  intro a ha
  exact (mem_familyInter.mp ha).2 _ (mem_image.mpr ⟨n, hn, rfl⟩)

end Jech.Chapter10

