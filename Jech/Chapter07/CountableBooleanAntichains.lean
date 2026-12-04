import Jech.Chapter07.FiniteAtomicAlgebras
import Jech.Chapter05.DependentChoice
import Jech.Chapter05.CountableSubsets

/-!
# Finding countably many incompatible pieces

## Why an infinite complete algebra has an infinite antichain

The saturation argument in Theorem 7.15 starts above the first
infinite cardinal. To justify this starting point, we need an
actual countably infinite antichain in every infinite complete
Boolean algebra. Merely finding arbitrarily large finite
antichains would not by itself provide one coherent infinite
family.

There are two possibilities. If the algebra is atomic, its
representation by the power set of its atoms shows that it has
infinitely many atoms: finitely many atoms would give only
finitely many subsets and therefore finitely many elements of
the algebra. Choose a countably infinite subfamily of the atoms.
Different atoms have zero meet, so this is the desired antichain.

If the algebra is not atomic, some positive element has no atom
below it. Every positive element below that element can then be
refined properly. Dependent Choice produces a strictly decreasing
sequence

$$b_0>b_1>b_2>\cdots>0.$$

The successive differences $d_n=b_n-b_{n+1}$ are nonzero. They
are pairwise disjoint: when $n<m$, the later piece lies below
$b_{n+1}$, whereas the earlier piece lies below its complement.
Thus the map $n\mapsto d_n$ is injective, and its range is an
actual countably infinite antichain.

The difference construction requires neither completeness nor
Choice once the sequence has been given. Dependent Choice is
used only to obtain a sequence of refinements; completeness is
used only in the atomic representation. The final theorem states
AC explicitly, supplying both this dependent choice and the
countable selection from the atom set.

<details class="proof" markdown="1">
<summary>Proof that the differences form a countable antichain</summary>

Induction on the later index in $\omega$ shows that $b_j\le b_i$
whenever $i\subseteq j$. If $b_i-b_{i+1}=0$, the
definition of Boolean comparison gives
$b_i\le b_{i+1}$, contradicting strict decrease. For $i<j$,
the inequalities

$$d_j\le b_j\le b_{i+1},\qquad d_i\le -b_{i+1}$$

give $d_i\cdot d_j=0$. Equal pieces at different indices
would therefore have their own meet equal to zero, contradicting
positivity. The internal graph of this assignment is a bijection
from $\omega$ onto its range. No assertion about an external
sequence is substituted for this graph and its checked range.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, the infinite-antichain observation in the proof of Theorem 7.15, p.84.
**Statement:** The successive differences of a strictly decreasing internal omega-sequence form a countably infinite antichain.
**Proof:** Later sequence values lie below earlier ones; consecutive differences are positive and pairwise disjoint, hence distinct.
**Formalization:** The witness is the actual Replacement image of the difference assignment, with an internal bijection from omega.
**Axiom note:** No internal Choice or completeness assumption is used. -/
theorem decreasingBooleanSequence_countable_antichain {f : V}
    (hf : IsFunctionFrom f omega B)
    (hstep : ∀ n, n ∈ˢ (omega : V) →
      BooleanLT zero meet neg (value f (vsucc n)) (value f n)) :
    ∃ W, IsBooleanAntichain hB W ∧ CountableSet W := by
  let D : V → V := fun n => booleanDifference meet neg (value f n) (value f (vsucc n))
  have hv : ∀ n, n ∈ˢ (omega : V) → value f n ∈ˢ B := fun _ hn => function_value_mem hf hn
  have hd : ∀ n, n ∈ˢ (omega : V) → D n ∈ˢ B :=
    fun n hn => hB.difference_closed (hv n hn) (hv _ (vsucc_mem_omega hn))
  have hp : ∀ n, n ∈ˢ (omega : V) → D n ≠ zero := by
    intro n hn he
    have hle : BooleanLE zero meet neg (value f n) (value f (vsucc n)) := he
    exact (hstep n hn).2
      (hB.le_antisymm (hv _ (vsucc_mem_omega hn)) (hv n hn) (hstep n hn).1 hle)
  have hmono : ∀ j, j ∈ˢ (omega : V) → ∀ i, i ∈ˢ (omega : V) → i ⊆ˢ j →
      BooleanLE zero meet neg (value f j) (value f i) := by
    intro j hj
    apply natural_induction (fun j => ∀ i, i ∈ˢ (omega : V) → i ⊆ˢ j →
      BooleanLE zero meet neg (value f j) (value f i)) ?_ ?_ hj
    · intro i hi his
      rcases ((ordinal_natural hi).subset_iff ordinal_empty).mp his with rfl | h
      · exact hB.le_refl (hv _ empty_mem_omega)
      · exact (not_mem_empty i h).elim
    · intro j hj ih i hi his
      rcases ((ordinal_natural hi).subset_iff (ordinal_natural hj).succ).mp his with rfl | hij
      · exact hB.le_refl (hv _ (vsucc_mem_omega hj))
      · have hij' : i ⊆ˢ j := by
          rcases mem_vsucc.mp hij with h | rfl
          · exact (ordinal_natural hj).subset_of_mem h
          · exact Subset.refl _
        exact hB.le_trans (hv _ (vsucc_mem_omega hj)) (hv _ hj) (hv _ hi)
          (hstep j hj).1 (ih i hi hij')
  have hdislt : ∀ i, i ∈ˢ (omega : V) → ∀ j, j ∈ˢ (omega : V) → i ∈ˢ j →
      meet (D i) (D j) = zero := by
    intro i hi j hj hij
    have hnext := vsucc_mem_omega hi
    have hjbelow : BooleanLE zero meet neg (D j) (value f (vsucc i)) :=
      hB.le_trans (hd _ hj) (hv _ hj) (hv _ hnext)
        (hB.difference_le (hv _ hj) (hv _ (vsucc_mem_omega hj)))
        (hmono j hj (vsucc i) hnext ((ordinal_natural hj).succ_subset_iff.mpr hij))
    have hibound : BooleanLE zero meet neg (D i) (neg (value f (vsucc i))) :=
      hB.meet_le_right (hv _ hi) (hB.neg_closed (hv _ hnext))
    apply (hB.disjoint_iff_le_neg (hd _ hi) (hd _ hj)).mpr
    exact hB.le_trans (hd _ hi) (hB.neg_closed (hv _ hnext)) (hB.neg_closed (hd _ hj))
      hibound (hB.neg_antitone (hd _ hj) (hv _ hnext) hjbelow)
  have hdis : ∀ n, n ∈ˢ (omega : V) → ∀ m, m ∈ˢ (omega : V) →
      n ≠ m → meet (D n) (D m) = zero := by
    intro n hn m hm hne
    rcases (ordinal_natural hn).trichotomy (ordinal_natural hm) with hnm | he | hmn
    · exact hdislt n hn m hm hnm
    · exact (hne he).elim
    · rw [hB.meet_comm (hd _ hn) (hd _ hm)]
      exact hdislt m hm n hn hmn
  have hi : ∀ n m, n ∈ˢ (omega : V) → m ∈ˢ (omega : V) → D n = D m → n = m := by
    intro n m hn hm he
    apply Classical.byContradiction
    intro hne
    have hz := hdis n hn m hm hne
    rw [← he, hB.meet_self (hd n hn)] at hz
    exact hp n hn hz
  let W := image D (omega : V)
  have hb : IsBijectionFrom (graph omega D) omega W := by
    apply graph_isBijectionFrom
    · intro n hn
      exact mem_image.mpr ⟨n, hn, rfl⟩
    · exact hi
    · intro d hdW
      obtain ⟨n, hn, he⟩ := mem_image.mp hdW
      exact ⟨n, hn, he.symm⟩
  refine ⟨W, ⟨?_, ?_⟩, (show EquinumerousSets (omega : V) W from ⟨_, hb⟩).symm⟩
  · intro d hdW
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hdW
    exact mem_booleanPositive.mpr ⟨hd n hn, hp n hn⟩
  · intro d hdW e heW hne
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hdW
    obtain ⟨m, hm, rfl⟩ := mem_image.mp heW
    apply hdis n hn m hm
    intro he
    exact hne (congrArg D he)

/-- **Source:** Jech, Chapter 7, the nonatomic case in the proof of Theorem 7.15, p.84.
**Statement:** Under DC, every non-atomic Boolean algebra has a countably infinite antichain.
**Proof:** Choose a positive element having no atom below it, use DC for successive positive proper refinements beneath that element, and take consecutive differences.
**Formalization:** Both the refinement carrier and the omega-sequence are internal sets.
**Axiom note:** Dependent Choice is the only internal choice premise; completeness is unnecessary. -/
theorem nonAtomicBooleanAlgebra_countable_antichain (hDC : DependentChoice V)
    (hna : ¬ IsAtomicBooleanAlgebra hB) :
    ∃ W, IsBooleanAntichain hB W ∧ CountableSet W := by
  classical
  have hex : ∃ a, a ∈ˢ B ∧ a ≠ zero ∧
      ¬ ∃ c, IsBooleanAtom hB c ∧ BooleanLE zero meet neg c a := by
    apply Classical.byContradiction
    intro hn
    apply hna
    intro a ha hp
    exact Classical.byContradiction (fun hno => hn ⟨a, ha, hp, hno⟩)
  obtain ⟨a, ha, hapos, hnoatom⟩ := hex
  let P := sep B (fun b => b ≠ zero ∧ BooleanLE zero meet neg b a)
  have hne : ∃ b, b ∈ˢ P := ⟨a, mem_sep.mpr ⟨ha, hapos, hB.le_refl ha⟩⟩
  have hnext : ∀ b, b ∈ˢ P → ∃ c, c ∈ˢ P ∧ BooleanLT zero meet neg c b := by
    intro b hbP
    obtain ⟨hb, hbpos, hba⟩ := mem_sep.mp hbP
    have hs : ∃ c, c ∈ˢ B ∧ c ≠ zero ∧ BooleanLE zero meet neg c b ∧ c ≠ b := by
      apply Classical.byContradiction
      intro hn
      apply hnoatom
      refine ⟨b, ⟨hb, hbpos, ?_⟩, hba⟩
      intro c hc hcpos hcb
      exact Classical.byContradiction (fun hne => hn ⟨c, hc, hcpos, hcb, hne⟩)
    obtain ⟨c, hc, hcpos, hcb, hne⟩ := hs
    exact ⟨c, mem_sep.mpr ⟨hc, hcpos, hB.le_trans hc hb ha hcb hba⟩, hcb, hne⟩
  obtain ⟨f, hf, hstep⟩ := hDC.for_relation (BooleanLT zero meet neg) P hne hnext
  have hfB : IsFunctionFrom f omega B :=
    ⟨hf.1, hf.2.1, Subset.trans hf.2.2 sep_subset⟩
  exact decreasingBooleanSequence_countable_antichain hfB hstep

/-- **Source:** Jech, Chapter 7, the infinite-antichain observation in Theorem 7.15, p.84.
**Statement:** Under AC, every infinite complete Boolean algebra has a countably infinite antichain.
**Proof:** A complete atomic algebra is the power set of its atoms, so an infinite such algebra has infinitely many atoms; otherwise use a decreasing refinement sequence below an element having no atom beneath it.
**Formalization:** Returns an actual internal antichain and an actual countability bijection.
**Axiom note:** AC supplies a countable subset of an infinite atom set or DC in the non-atomic case. -/
theorem infiniteCompleteBooleanAlgebra_countable_antichain (hAC : AxiomOfChoice V)
    (hc : IsCompleteBooleanAlgebra hB) (hinf : InfiniteSet B) :
    ∃ W, IsBooleanAntichain hB W ∧ CountableSet W := by
  classical
  by_cases ha : IsAtomicBooleanAlgebra hB
  · have hrep : EquinumerousSets B (power (booleanAtoms hB)) :=
      ⟨booleanAtomMap hB, booleanAtomMap_bijective ha hc⟩
    have hatoms : InfiniteSet (booleanAtoms hB) := by
      intro hfin
      obtain ⟨n, hn, hs⟩ := finiteSet_power hfin
      apply hinf
      exact ⟨n, hn, (show EquinumerousSets n (power (booleanAtoms hB)) from hs).trans hrep.symm⟩
    obtain ⟨W, hWA, hcount⟩ := countableChoice_countable_subset hAC.countableChoice hatoms
    exact ⟨W, (booleanAtoms_antichain hB).mono hWA, hcount⟩
  · exact nonAtomicBooleanAlgebra_countable_antichain hAC.dependentChoice ha

end Jech.Chapter07
