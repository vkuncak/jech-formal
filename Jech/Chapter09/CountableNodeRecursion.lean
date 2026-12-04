import Jech.Chapter02.BoundedGraphs
import Jech.Chapter03.Dedekind
import Jech.Chapter05.ChoicePrinciple

/-!
# Countable node recursion with a prescribed first node

The refined Aronszajn construction will impose two requirements at every
finite step: reach a scheduled ordinal level and pass a scheduled rational
value. It is convenient to separate the graph recursion from those
particular requirements.

Suppose that for every natural counter $n$ and every node $s$ in an
internal carrier $S$, some permitted next node $t\in S$ exists.
Explicit Choice selects an actual next-node function on
$\omega\times S$. Iterating the state rule

$$ (n,s)\longmapsto(n+1,\operatorname{next}(n,s)) $$

from $(0,s_0)$ gives an internal sequence with the prescribed first
node. The counter equation is verified by induction. When each step
extends the old graph, all later graphs extend all earlier ones, and
the actual range is a chain under inclusion.

<details class="proof" markdown="1">
<summary>Why every recursive choice is represented by an internal graph</summary>

The input set for the one selection is the actual product of omega
with the node carrier. Its witnesses form a bounded relation to the
same node carrier, so the previously proved bounded selection theorem
applies. The state rule is a function graph on that product. Its
iteration stays in the product, and its second coordinates yield the
required node graph on omega by bounded Separation. Internal induction
extends successor inclusion to all earlier stages. The ordinal order
on omega then gives comparability of any two range members.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, the countable successive-node selections in the proof of (9.11), p.117.
**Statement:** A bounded serial node requirement depending on a natural counter has an actual omega-indexed solution with any prescribed first node.
**Proof:** Select one next-node graph on the natural-counter/node product, iterate the paired state rule, and read its second coordinates.
**Formalization:** The selector, state sequence and resulting node sequence are all internal graphs; the exact initial value and every successor requirement are proved.
**Axiom note:** The bounded simultaneous next-node selection uses explicit AC. -/
theorem countable_node_recursion (hAC : AxiomOfChoice V) {S x : V}
    (E : V → V → V → Prop) (hx : x ∈ˢ S)
    (hstep : ∀ n, n ∈ˢ omega → ∀ s, s ∈ˢ S → ∃ t, t ∈ˢ S ∧ E n s t) :
    ∃ f, IsFunctionFrom f omega S ∧ value f empty = x ∧
      ∀ n, n ∈ˢ omega → E n (value f n) (value f (vsucc n)) := by
  have hp : ∀ p, p ∈ˢ prod omega S →
      ∃ t, t ∈ˢ S ∧ E (pairFirst p) (pairSecond p) t := by
    intro p hp
    obtain ⟨n, hn, s, hs, rfl⟩ := mem_prod.mp hp
    simpa only [pairFirst_kpair, pairSecond_kpair] using hstep n hn s hs
  obtain ⟨g, hg, hchoice⟩ := hAC.select (prod omega S) S
    (fun p t => E (pairFirst p) (pairSecond p) t) hp
  let G := fun p : V => kpair (vsucc (pairFirst p)) (value g p)
  let step := boundedGraph (prod omega S) (prod omega S) G
  let H := omegaIteration (value step) (kpair empty x)
  have hG : ∀ p, p ∈ˢ prod omega S → G p ∈ˢ prod omega S := by
    intro p hp
    obtain ⟨n, hn, s, _, he⟩ := mem_prod.mp hp
    have hfirst : pairFirst p = n := by rw [he, pairFirst_kpair]
    exact kpair_mem_prod.mpr ⟨hfirst.symm ▸ vsucc_mem_omega hn, function_value_mem hg hp⟩
  have hstepGraph : IsFunctionFrom step (prod omega S) (prod omega S) := boundedGraph_isFunctionFrom hG
  have hH : ∀ n, n ∈ˢ omega → value H n ∈ˢ prod omega S :=
    fun n hn => omegaIteration_mem_carrier (value step) (kpair_mem_prod.mpr ⟨empty_mem_omega, hx⟩)
      (fun p hp => function_value_mem hstepGraph hp) hn
  have hnext (n : V) (hn : n ∈ˢ omega) : value H (vsucc n) = G (value H n) := by
    rw [show value H (vsucc n) = value step (value H n) from omegaIteration_succ _ _ hn]
    exact value_boundedGraph (hH n hn) (hG _ (hH n hn))
  have hcounter : ∀ n, n ∈ˢ omega → pairFirst (value H n) = n := by
    intro n hn
    apply natural_induction (fun n => pairFirst (value H n) = n) _ _ hn
    · rw [show value H empty = kpair empty x from omegaIteration_zero _ _, pairFirst_kpair]
    · intro m hm ih
      rw [hnext m hm]
      change pairFirst (kpair (vsucc (pairFirst (value H m))) (value g (value H m))) = vsucc m
      rw [pairFirst_kpair, ih]
  have hnode : ∀ n, n ∈ˢ omega → pairSecond (value H n) ∈ˢ S := by
    intro n hn
    obtain ⟨i, _, s, hs, he⟩ := mem_prod.mp (hH n hn)
    rw [he, pairSecond_kpair]
    exact hs
  let f := boundedGraph omega S (fun n => pairSecond (value H n))
  have hvalue (n : V) (hn : n ∈ˢ omega) : value f n = pairSecond (value H n) :=
    value_boundedGraph hn (hnode n hn)
  refine ⟨f, boundedGraph_isFunctionFrom hnode, ?_, ?_⟩
  · rw [hvalue empty empty_mem_omega,
      show value H empty = kpair empty x from omegaIteration_zero _ _, pairSecond_kpair]
  · intro n hn
    have h := hchoice _ (hH n hn)
    rw [hcounter n hn] at h
    rw [hvalue n hn, hvalue (vsucc n) (vsucc_mem_omega hn), hnext n hn]
    change E n (pairSecond (value H n))
      (pairSecond (kpair (vsucc (pairFirst (value H n))) (value g (value H n))))
    rw [pairSecond_kpair]
    exact h

/-- **Source:** Jech, Chapter 9, nested nodes in the construction of (9.11) and
the descending infinite sets in the proof of Theorem 9.1.
**Statement:** A reflexive, transitive relation holding between consecutive
values on omega holds between every earlier value and every later one.
**Proof:** Induct on the later ordinal. Any strictly smaller index at a
successor stage is at most its predecessor.
**Formalization:** Ordinal inclusion gives the non-strict comparison of indices. -/
theorem omegaSequence_rel_of_succ {g : V → V} {R : V → V → Prop}
    (hrefl : ∀ x, R x x) (htrans : ∀ {x y z}, R x y → R y z → R x z)
    (hstep : ∀ n, n ∈ˢ omega → R (g n) (g (vsucc n)))
    {m n : V} (hm : m ∈ˢ omega) (hn : n ∈ˢ omega) (hmn : m ⊆ˢ n) : R (g m) (g n) := by
  refine natural_induction (fun n => ∀ m, m ∈ˢ (omega : V) → m ⊆ˢ n → R (g m) (g n))
    ?_ ?_ hn m hm hmn
  · intro j _ hj
    rw [Subset.antisymm hj (empty_subset j)]
    exact hrefl _
  · intro k hk ih j hj hjk
    rcases ((ordinal_natural hj).subset_iff (ordinal_natural hk).succ).mp hjk with he | hj'
    · rw [he]
      exact hrefl _
    · have hsub : j ⊆ˢ k := by
        rcases mem_vsucc.mp hj' with h | rfl
        · exact (ordinal_natural hk).subset_of_mem h
        · exact Subset.refl _
      exact htrans (ih j hj hsub) (hstep k hk)

/-- **Source:** Jech, Chapter 9, nested nodes in the countable construction of (9.11).
**Statement:** If each graph in an omega sequence is included in its successor,
every earlier graph is included in every later one.
**Proof:** Apply successor-step transitivity to inclusion.
**Formalization:** Both indices are ordinals in omega. -/
theorem omegaNodeSequence_mono_internal {f m n : V}
    (hstep : ∀ i, i ∈ˢ omega → value f i ⊆ˢ value f (vsucc i))
    (hm : m ∈ˢ omega) (hn : n ∈ˢ omega) (hmn : m ⊆ˢ n) : value f m ⊆ˢ value f n :=
  omegaSequence_rel_of_succ Subset.refl Subset.trans hstep hm hn hmn

/-- **Source:** Jech, Chapter 9, nested nodes in the countable construction of (9.11).
**Statement:** The increasing-node comparison also holds at indices supplied by numerals.
**Proof:** Compare their ordinal images and apply the internal comparison theorem.
**Formalization:** This numeral formulation is a compatibility corollary. -/
theorem omegaNodeSequence_mono {f : V}
    (hstep : ∀ n, n ∈ˢ omega → value f n ⊆ˢ value f (vsucc n))
    {m n : Nat} (hmn : m ≤ n) : value f (vnat m) ⊆ˢ value f (vnat n) := by
  apply omegaNodeSequence_mono_internal hstep (vnat_mem_omega m) (vnat_mem_omega n)
  rcases Nat.eq_or_lt_of_le hmn with rfl | h
  · exact Subset.refl _
  · exact (ordinal_natural (vnat_mem_omega n)).subset_of_mem (vnat_mem_vnat_of_lt h)

/-- **Source:** Jech, Chapter 9, the increasing node chain whose union gives (9.11).
**Statement:** The actual range of an omega sequence of successively extending graphs is linearly ordered by inclusion.
**Proof:** Recover an internal natural index for each range member and apply
the monotonicity law after comparing the two ordinals.
**Formalization:** This supplies the internal chain hypothesis for the graph-union construction. -/
theorem omegaNodeSequence_range_chain {f S : V} (hf : IsFunctionFrom f omega S)
    (hstep : ∀ n, n ∈ˢ omega → value f n ⊆ˢ value f (vsucc n)) :
    ∀ s, s ∈ˢ ran f → ∀ t, t ∈ˢ ran f → s ⊆ˢ t ∨ t ⊆ˢ s := by
  intro s hs t ht
  obtain ⟨i, hi⟩ := mem_ran.mp hs
  obtain ⟨j, hj⟩ := mem_ran.mp ht
  have hiω : i ∈ˢ omega := hf.2.1 ▸ mem_dom.mpr ⟨s, hi⟩
  have hjω : j ∈ˢ omega := hf.2.1 ▸ mem_dom.mpr ⟨t, hj⟩
  rw [← value_eq_of_pair hf.1 hi, ← value_eq_of_pair hf.1 hj]
  have hiO := ordinal_natural hiω
  have hjO := ordinal_natural hjω
  rcases hiO.trichotomy hjO with hij | rfl | hji
  · exact Or.inl (omegaNodeSequence_mono_internal hstep hiω hjω (hjO.subset_of_mem hij))
  · exact Or.inl (Subset.refl _)
  · exact Or.inr (omegaNodeSequence_mono_internal hstep hjω hiω (hiO.subset_of_mem hji))

end Jech.Chapter09
