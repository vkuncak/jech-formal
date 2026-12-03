import Jech.Chapter07.AlmostTowers
import Jech.Chapter07.InfiniteThinning
import Jech.Chapter05.ChoicePrinciple

/-!
# A transfinite sequence meeting every listed function

## Combining the successor and limit arguments

Suppose a sequence $E$ lists functions to be treated at stages below
$\omega_1$. We construct infinite subsets $X_\alpha$ of $\omega$ so that
later sets are almost contained in earlier ones, and the function listed
at stage $\alpha$ is constant or injective on $X_\alpha$.

There is no need to separate successor and limit stages in the formal
construction. At every stage, first take an infinite pseudointersection
of the earlier history, then thin it for the current function. Every
earlier stage is countable because it lies below the Hartogs ordinal of
$\omega$. The preceding two lemmas therefore provide the next set.

<details class="proof" markdown="1">
<summary>The actual bounded recursion</summary>

The set of possible histories is the established internal sequence space
of subsets of $\omega$ with length below $\omega_1$. For every valid almost
decreasing history, the stage lemma supplies a suitable next infinite set.
For a history that fails the inductive invariant, use $\omega$ as an
arbitrary fallback; this makes the rule total on the bounded history space.

Apply bounded AC to select the next value for every history, obtaining an
actual rule graph. The internal transfinite recursion theorem then gives
the sequence graph. Induction shows that every history actually reached
is valid, so the fallback branch is never used there. The same induction
proves infinitude, almost containment in all previous values, and the
current function's constant-or-injective condition.

The rule graph is bounded by the power set of $\omega$, and all histories
and restrictions are actual sets. The only additional Choice premise is
the explicit one used to select the total recursion rule.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, recursive extension step in Theorem 7.8, p.77.
**Statement:** A history of length below omega one has an infinite almost lower bound that is constant or injective for the next value assignment.
**Proof:** Use countability of the stage, the infinite pseudointersection theorem, and the one-function thinning lemma.
**Formalization:** The new set meets every previous requirement up to a finite exception, with no additional Choice. -/
theorem selective_stage_refinement {s a f : V} (ha : a ∈ˢ hartogs (omega : V))
    (hs : IsAlmostDecreasingSequence s a) :
    ∃ X, X ⊆ˢ (omega : V) ∧ InfiniteSet X ∧
      (∀ i, i ∈ˢ a → AlmostSubset X (value s i)) ∧ ConstantOrInjectiveOn f X := by
  have hsize := mem_hartogs_iff.mp ha
  obtain ⟨Y,hY,hYinf,hYlower⟩ := hs.pseudointersection hsize.1
    (atMostCountable_iff_cardinalLE_omega.mpr hsize.2)
  obtain ⟨X,hXY,hXinf,hthin⟩ := infinite_constant_or_injective_subset (f := f) hY hYinf
  exact ⟨X,Subset.trans hXY hY,hXinf,
    fun i hi => (almostSubset_of_subset hXY).trans (hYlower i hi),hthin⟩

private theorem restrict_function {T a b X : V} (hT : IsFunctionFrom T a X)
    (hba : b ⊆ˢ a) : IsFunctionFrom (restrict T b) b X := by
  refine ⟨restrict_isFunction hT.1 b,
    dom_restrict_eq_of_subset (fun i hi => hT.2.1.symm ▸ hba i hi),?_⟩
  intro y hy
  obtain ⟨i,hi⟩ := mem_ran.mp hy
  exact hT.2.2 y (mem_ran.mpr ⟨i,(kpair_mem_restrict.mp hi).1⟩)

/-- **Source:** Jech, Chapter 7, transfinite construction in Theorem 7.8, p.77.
**Statement:** Any omega-one list of value assignments admits an almost decreasing sequence of infinite natural subsets meeting each listed constant-or-injective requirement.
**Proof:** Select a bounded rule on all shorter histories, apply the internal recursion theorem, and prove the full history invariant by ordinal induction.
**Formalization:** Both the rule and the resulting tower are actual internal graphs; the list is used through its indexed values.
**Axiom note:** AC is explicit for the simultaneous selection of stage refinements. -/
theorem selective_tower_exists (hAC : AxiomOfChoice V) (E : V) :
    ∃ T, IsAlmostDecreasingSequence T (hartogs (omega : V)) ∧
      ∀ a, a ∈ˢ hartogs (omega : V) → ConstantOrInjectiveOn (value E a) (value T a) := by
  classical
  let κ := hartogs (omega : V)
  let R := fun s Y => InfiniteSet Y ∧ (IsAlmostDecreasingSequence s (dom s) →
    (∀ i, i ∈ˢ dom s → AlmostSubset Y (value s i)) ∧
      ConstantOrInjectiveOn (value E (dom s)) Y)
  have hnext : ∀ s, s ∈ˢ sequenceSpace (power (omega : V)) κ →
      ∃ Y, Y ∈ˢ power (omega : V) ∧ R s Y := by
    intro s hspace
    obtain ⟨a,ha,hs⟩ := mem_sequenceSpace.mp hspace
    by_cases hgood : IsAlmostDecreasingSequence s (dom s)
    · have hgooda : IsAlmostDecreasingSequence s a := hs.2.1 ▸ hgood
      obtain ⟨Y,hY,hInf,hbelow,hthin⟩ := selective_stage_refinement (f := value E a) ha hgooda
      refine ⟨Y,mem_power.mpr hY,hInf,?_⟩
      intro _
      rw [hs.2.1]
      exact ⟨hbelow,hthin⟩
    · exact ⟨omega,mem_power.mpr (Subset.refl _),omega_countable.infinite,
        fun h => (hgood h).elim⟩
  obtain ⟨G,hG,hstep⟩ := hAC.select (sequenceSpace (power (omega : V)) κ) (power (omega : V)) R hnext
  obtain ⟨T,hT,heq,_hunique⟩ := set_recursion_exists_unique (hartogs_ordinal (omega : V)) hG
  have hprop : ∀ a, a ∈ˢ κ → InfiniteSet (value T a) ∧
      (∀ i, i ∈ˢ a → AlmostSubset (value T a) (value T i)) ∧
      ConstantOrInjectiveOn (value E a) (value T a) := by
    intro a ha
    apply (hartogs_ordinal (omega : V)).wellOrder.induction
      (fun a => InfiniteSet (value T a) ∧
        (∀ i, i ∈ˢ a → AlmostSubset (value T a) (value T i)) ∧
        ConstantOrInjectiveOn (value E a) (value T a)) ?_ ha
    intro a ha ih
    have haκ : a ⊆ˢ κ := (hartogs_ordinal (omega : V)).subset_of_mem ha
    have hs := restrict_function hT haκ
    have hval : ∀ i, i ∈ˢ a → value (restrict T a) i = value T i := by
      intro i hi
      exact value_restrict hT.1 (hT.2.1.symm ▸ haκ i hi) hi
    have hgooda : IsAlmostDecreasingSequence (restrict T a) a := by
      refine ⟨hs,?_,?_⟩
      · intro i hi
        rw [hval i hi]
        exact (ih i (haκ i hi) hi).1
      · intro i j hi hj hij
        rw [hval i hi,hval j hj]
        exact (ih j (haκ j hj) hj).2.1 i hij
    have hgood : IsAlmostDecreasingSequence (restrict T a) (dom (restrict T a)) :=
      hs.2.1.symm ▸ hgooda
    have hchosen := hstep (restrict T a) (mem_sequenceSpace.mpr ⟨a,ha,hs⟩)
    have hmain := hchosen.2 hgood
    rw [hs.2.1] at hmain
    have hprev : ∀ i, i ∈ˢ a → AlmostSubset (value G (restrict T a)) (value T i) := by
      intro i hi
      have h := hmain.1 i hi
      rwa [hval i hi] at h
    rw [heq a ha]
    exact ⟨hchosen.1,hprev,hmain.2⟩
  refine ⟨T,⟨hT,fun a ha => (hprop a ha).1,?_⟩,fun a ha => (hprop a ha).2.2⟩
  intro i j _hi hj hij
  exact (hprop j hj).2.1 i hij

end Jech.Chapter07
