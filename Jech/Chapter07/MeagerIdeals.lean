import Jech.Chapter07.FilterCompleteness
import Jech.Chapter04.BaireCategory
import Jech.Chapter04.MeasureChoice

/-!
# The ideal of meager sets

## Exercise 7.15: category as countable smallness

**Statement.** The meager, or first-category, subsets of the real
line form a proper $\sigma$-ideal.

Chapter 4 defined a meager set as the exact union of an internal
$\omega$-sequence of nowhere dense sets. To prove the ideal laws,
we therefore construct the needed sequences. For a subset, intersect
every term with that subset. For a countable union, choose the
nowhere dense decomposition of each member and enumerate the resulting
double sequence by the established bijection between $\omega$ and
$\omega\times\omega$.

The simultaneous choice of decompositions is the reason for the
explicit CountableChoice premise. The earlier Baire theorem supplies
properness: the real line itself is not first category.

<details class="proof" markdown="1">
<summary>Solution: hereditary smallness and countable unions</summary>

A subset of a nowhere dense set is nowhere dense, because closure
and interior are monotone. If $A=\bigcup_n A_n$ and $B\subseteq A$,
then $B=\bigcup_n(B\cap A_n)$, giving the required exact decomposition.

For a sequence of meager sets, use CountableChoice to select one
internal decomposition graph for each term. The available function
space bounds all choices by a single set. Flatten the two natural
indices using the actual natural-square bijection. Every flattened
term is nowhere dense, and the union is exactly the original union.

An arbitrary at most countable family is enumerated by the inverse
of an injection into $\omega$, with empty sets in unused positions.
Apply the sequence result. The empty set is meager, and finite unions
are included among these countable unions. Together with the Baire
theorem, this proves every proper sigma-ideal clause.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, hereditary step in Exercise 7.15, p.87.
**Statement:** Every subset of a nowhere dense set is nowhere dense.
**Proof:** Its closure interior is contained in the empty closure interior of the larger set.
**Formalization:** Uses the actual internal closure and interior monotonicity theorems. -/
theorem nowhereDense_subset {T X A B : V} (hT : IsTopologyOn T X)
    (hA : IsNowhereDense T X A) (hBA : B ⊆ˢ A) : IsNowhereDense T X B := by
  refine ⟨Subset.trans hBA hA.1, ?_⟩
  apply eq_empty
  intro x hx
  have h := topologicalInterior_mono (T := T) (topologicalClosure_mono hT hBA) x hx
  exact not_mem_empty x (hA.2 ▸ h)

/-- **Source:** Jech, Chapter 7, empty-set step in Exercise 7.15, p.87.
**Statement:** The empty set is nowhere dense in every topological space.
**Proof:** Its closure and interior are both empty.
**Formalization:** This supplies the padding term for countable enumerations. -/
theorem nowhereDense_empty {T X : V} (hT : IsTopologyOn T X) :
    IsNowhereDense T X empty := by
  refine ⟨empty_subset X, ?_⟩
  rw [closure_eq_of_closed hT hT.closed_empty]
  exact interior_eq_of_open hT.empty_mem

/-- **Source:** Jech, Chapter 7, carrier bounds in Exercise 7.15, p.87.
**Statement:** Every first-category set lies in its declared topological carrier.
**Proof:** Its decomposition sequence has values in the carrier power set.
**Formalization:** Retains the exact-union convention in the Chapter 4 definition. -/
theorem firstCategory_subset_carrier {T X A : V} (hA : IsFirstCategory T X A) : A ⊆ˢ X := by
  obtain ⟨F, hF, _hnd, he⟩ := hA
  intro x hx
  obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp (he ▸ hx)
  exact mem_power.mp (hF.2.2 B hB) x hxB

/-- **Source:** Jech, Chapter 7, empty member of the ideal in Exercise 7.15, p.87.
**Statement:** The empty set is first category.
**Proof:** Use the constant empty-set sequence.
**Formalization:** The witness has exact internal omega domain. -/
theorem firstCategory_empty {T X : V} (hT : IsTopologyOn T X) :
    IsFirstCategory T X empty := by
  let F := graph (omega : V) (fun _ => (empty : V))
  have hF : IsFunctionFrom F omega (power X) :=
    graph_isFunctionFrom (fun _ _ => mem_power.mpr (empty_subset X))
  refine ⟨F, hF, ?_, ?_⟩
  · intro n hn
    rw [value_graph_on _ _ hn]
    exact nowhereDense_empty hT
  · symm
    apply eq_empty
    intro x hx
    obtain ⟨n, hn, hxn⟩ := (mem_sequenceSup hF.1).mp hx
    have hnω := hF.2.1 ▸ hn
    rw [value_graph_on _ _ hnω] at hxn
    exact not_mem_empty x hxn

/-- **Source:** Jech, Chapter 7, downward closure in Exercise 7.15, p.87.
**Statement:** A subset of a first-category set is first category.
**Proof:** Intersect each term of its supplied nowhere dense decomposition with the subset.
**Formalization:** Builds an actual new sequence with union exactly the requested subset, not merely a meager cover. -/
theorem firstCategory_subset {T X A B : V} (hT : IsTopologyOn T X)
    (hA : IsFirstCategory T X A) (hBA : B ⊆ˢ A) : IsFirstCategory T X B := by
  obtain ⟨F, hF, hnd, he⟩ := hA
  let G := graph (omega : V) (fun n => inter B (value F n))
  have hG : IsFunctionFrom G omega (power X) := by
    apply graph_isFunctionFrom
    intro n hn
    exact mem_power.mpr (Subset.trans (inter_subset_right B (value F n))
      (mem_power.mp (function_value_mem hF hn)))
  refine ⟨G, hG, ?_, ?_⟩
  · intro n hn
    rw [value_graph_on _ _ hn]
    exact nowhereDense_subset hT (hnd n hn) (inter_subset_right B (value F n))
  · apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨n, hn, hxn⟩ := (mem_sequenceSup hF.1).mp (he ▸ hBA x hx)
      have hnω := hF.2.1 ▸ hn
      apply (mem_sequenceSup hG.1).mpr
      refine ⟨n, hG.2.1.symm ▸ hnω, ?_⟩
      rw [value_graph_on _ _ hnω]
      exact mem_inter.mpr ⟨hx, hxn⟩
    · intro hx
      obtain ⟨n, hn, hxn⟩ := (mem_sequenceSup hG.1).mp hx
      have hnω := hG.2.1 ▸ hn
      rw [value_graph_on _ _ hnω] at hxn
      exact (mem_inter.mp hxn).1

/-- **Source:** Jech, Chapter 7, sequence-union step in Exercise 7.15, p.87.
**Statement:** A countable sequence of first-category sets has first-category union.
**Proof:** Choose actual decomposition graphs by CountableChoice and flatten their double sequence through the natural-square bijection.
**Formalization:** The selected graphs lie in one internal function space, and the final union is exactly the source union.
**Axiom note:** CountableChoice is the explicit simultaneous decomposition-selection premise. -/
theorem firstCategory_sequence_union {T X F : V} (hCC : CountableChoice V)
    (hF : IsFunctionFrom F omega (power X))
    (hcat : ∀ n, n ∈ˢ (omega : V) → IsFirstCategory T X (value F n)) :
    IsFirstCategory T X (sUnion (ran F)) := by
  let R := fun n g => (∀ j, j ∈ˢ (omega : V) → IsNowhereDense T X (value g j)) ∧
    value F n = sUnion (ran g)
  obtain ⟨W, hW, hspec⟩ := hCC.select (functionSet (omega : V) (power X)) R (by
    intro n hn
    obtain ⟨g, hg, hnd, he⟩ := hcat n hn
    exact ⟨g, mem_functionSet.mpr hg, hnd, he⟩)
  have hdec : ∀ n, n ∈ˢ (omega : V) → IsFunctionFrom (value W n) omega (power X) :=
    fun n hn => mem_functionSet.mp (function_value_mem hW hn)
  obtain ⟨b, hb⟩ := EquinumerousSets.symm (omega_square_countable (V := V))
  let G := graph (omega : V) (fun n =>
    value (value W (pairFirst (value b n))) (pairSecond (value b n)))
  have hcoords : ∀ n, n ∈ˢ (omega : V) →
      pairFirst (value b n) ∈ˢ (omega : V) ∧ pairSecond (value b n) ∈ˢ (omega : V) :=
    fun n hn => interval_pair_coordinates (function_value_mem hb.1 hn)
  have hG : IsFunctionFrom G omega (power X) := by
    apply graph_isFunctionFrom
    intro n hn
    exact function_value_mem (hdec _ (hcoords n hn).1) (hcoords n hn).2
  refine ⟨G, hG, ?_, ?_⟩
  · intro n hn
    rw [value_graph_on _ _ hn]
    exact (hspec _ (hcoords n hn).1).1 _ (hcoords n hn).2
  · apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨i, hi, hxi⟩ := (mem_sequenceSup hF.1).mp hx
      have hiω := hF.2.1 ▸ hi
      have hdi := hdec i hiω
      obtain ⟨j, hj, hxj⟩ := (mem_sequenceSup hdi.1).mp ((hspec i hiω).2 ▸ hxi)
      have hjω := hdi.2.1 ▸ hj
      obtain ⟨n, hn, hv⟩ := surjection_value_surjective ⟨hb.1, hb.2.2⟩
        (kpair_mem_prod.mpr ⟨hiω, hjω⟩)
      apply (mem_sequenceSup hG.1).mpr
      refine ⟨n, hG.2.1.symm ▸ hn, ?_⟩
      rw [value_graph_on _ _ hn, hv, pairFirst_kpair, pairSecond_kpair]
      exact hxj
    · intro hx
      obtain ⟨n, hn, hxn⟩ := (mem_sequenceSup hG.1).mp hx
      have hnω := hG.2.1 ▸ hn
      rw [value_graph_on _ _ hnω] at hxn
      have hc := hcoords n hnω
      have hdi := hdec _ hc.1
      have hxu : x ∈ˢ sUnion (ran (value W (pairFirst (value b n)))) :=
        (mem_sequenceSup hdi.1).mpr ⟨_, hdi.2.1.symm ▸ hc.2, hxn⟩
      apply (mem_sequenceSup hF.1).mpr
      exact ⟨_, hF.2.1.symm ▸ hc.1, (hspec _ hc.1).2.symm ▸ hxu⟩

/-- **Source:** Jech, Chapter 7, arbitrary countable-family closure in Exercise 7.15, p.87.
**Statement:** The union of any at most countable family of first-category sets is first category.
**Proof:** Enumerate the family with empty padding, use the sequence-union theorem, and restrict to the exact requested union.
**Formalization:** Covers finite and empty families as well as countably infinite ones. -/
theorem firstCategory_countable_union {T X H : V} (hT : IsTopologyOn T X)
    (hCC : CountableChoice V) (hc : AtMostCountable H)
    (hcat : ∀ A, A ∈ˢ H → IsFirstCategory T X A) :
    IsFirstCategory T X (sUnion H) := by
  classical
  obtain ⟨f, hf⟩ := hc.cardinalLE
  have hfR : IsBijectionFrom f H (ran f) :=
    ⟨⟨hf.1.1, hf.1.2.1, Subset.refl _⟩, hf.2, rfl⟩
  have hi := inverse_isBijectionFrom hfR
  let F := graph (omega : V) (fun n => if n ∈ˢ ran f then value (inverse f) n else empty)
  have hterms : ∀ n, n ∈ˢ (omega : V) → IsFirstCategory T X (value F n) := by
    intro n hn
    rw [value_graph_on _ _ hn]
    by_cases hnf : n ∈ˢ ran f
    · rw [ite_eq_left hnf]
      exact hcat _ (function_value_mem hi.1 hnf)
    · rw [ite_eq_right hnf]
      exact firstCategory_empty hT
  have hF : IsFunctionFrom F omega (power X) := by
    apply graph_isFunctionFrom
    intro n hn
    have h := firstCategory_subset_carrier (hterms n hn)
    rw [value_graph_on _ _ hn] at h
    exact mem_power.mpr h
  apply firstCategory_subset hT (firstCategory_sequence_union hCC hF hterms)
  intro x hx
  obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
  have hAf := hf.1.2.1.symm ▸ hA
  have hnf := value_mem_ran hf.1.1 hAf
  have hn := function_value_mem hf.1 hA
  have hv := value_inverse_of_pair hf.2 (pair_value_mem hf.1.1 hAf)
  apply (mem_sequenceSup hF.1).mpr
  refine ⟨value f A, hF.2.1.symm ▸ hn, ?_⟩
  rw [value_graph_on _ _ hn, ite_eq_left hnf, hv]
  exact hxA

/-- **Source:** Jech, Chapter 7, Exercise 7.15, p.87.
**Definition:** The meager family consists of first-category subsets of the specified space.
**Rationale:** Makes the source's small-set family an actual set.
**Formalization:** Separation bounds it by the carrier power set. -/
noncomputable def meagerFamily (T X : V) : V :=
  sep (power X) (fun A => IsFirstCategory T X A)

/-- **Source:** Jech, Chapter 7, meager-family membership in Exercise 7.15, p.87.
**Statement:** Membership is exactly the existing first-category predicate.
**Proof:** Every first-category set already has the required carrier bound.
**Formalization:** The equivalence retains the exact internal decomposition witness. -/
theorem mem_meagerFamily {T X A : V} :
    A ∈ˢ meagerFamily T X ↔ IsFirstCategory T X A := by
  constructor
  · exact fun h => (mem_sep.mp h).2
  · exact fun h => mem_sep.mpr ⟨mem_power.mpr (firstCategory_subset_carrier h), h⟩

/-- **Source:** Jech, Chapter 7, general category mechanism for Exercise 7.15, p.87.
**Statement:** On a space that is not first category in itself, the meager family is a proper sigma-ideal under CountableChoice.
**Proof:** Combine empty-set, downward and countable-union constructions; non-meagerness of the carrier supplies properness.
**Formalization:** Every ordinary ideal clause and the actual-family completeness clause is proved. -/
theorem meagerFamily_countablyComplete {T X : V} (hT : IsTopologyOn T X)
    (hCC : CountableChoice V) (hnot : ¬ IsFirstCategory T X X) :
    IsCountablyCompleteIdealOn (meagerFamily T X) X := by
  refine ⟨⟨sep_subset, mem_meagerFamily.mpr (firstCategory_empty hT),
    fun h => hnot (mem_meagerFamily.mp h), ?_, ?_⟩, ?_⟩
  · intro A B hA hB
    have he : upair A B = binUnion (sing A) (sing B) := by
      apply ext
      intro C
      rw [mem_upair, mem_binUnion, mem_sing, mem_sing]
    have hfin : FiniteSet (upair A B) := he.symm ▸
      finiteSet_binUnion (finiteSet_singleton A) (finiteSet_singleton B)
    apply mem_meagerFamily.mpr
    apply firstCategory_countable_union hT hCC (Or.inl hfin)
    intro C hC
    rcases mem_upair.mp hC with ha | hb
    · exact ha ▸ mem_meagerFamily.mp hA
    · exact hb ▸ mem_meagerFamily.mp hB
  · intro A B hA hBA
    exact mem_meagerFamily.mpr (firstCategory_subset hT (mem_meagerFamily.mp hA) hBA)
  · intro H hH hc
    exact mem_meagerFamily.mpr (firstCategory_countable_union hT hCC hc
      (fun A hA => mem_meagerFamily.mp (hH A hA)))

/-- **Source:** Jech, Chapter 7, Exercise 7.15, p.87.
**Statement:** The meager subsets of the real line form a proper sigma-ideal.
**Proof:** Apply the general family theorem and Chapter 4's proved non-meagerness of the real line.
**Formalization:** Uses the actual real topology and exact internal nowhere dense decompositions.
**Axiom note:** CountableChoice is explicit for selecting countably many decomposition graphs. -/
theorem exercise_7_15 (hCC : CountableChoice V) :
    IsCountablyCompleteIdealOn (meagerFamily (realTopology : V) realSet) realSet :=
  meagerFamily_countablyComplete real_topology hCC real_not_firstCategory

end Jech.Chapter07
