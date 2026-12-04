import Jech.Chapter09.RationalLimitBranches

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
applies. The state iteration stays in that product. Replacement of its
second coordinates yields the required graph on omega. Successor
inclusion is iterated by the faithful numeral bridge; comparing the
two natural indices of any two range members proves comparability.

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
  let H := omegaIteration G (kpair empty x)
  have hG : ∀ p, p ∈ˢ prod omega S → G p ∈ˢ prod omega S := by
    intro p hp
    obtain ⟨n, hn, s, _, he⟩ := mem_prod.mp hp
    have hfirst : pairFirst p = n := by rw [he, pairFirst_kpair]
    exact kpair_mem_prod.mpr ⟨hfirst.symm ▸ vsucc_mem_omega hn, function_value_mem hg hp⟩
  have hH : ∀ n, n ∈ˢ omega → value H n ∈ˢ prod omega S :=
    fun n hn => omegaIteration_mem_carrier G (kpair_mem_prod.mpr ⟨empty_mem_omega, hx⟩) hG hn
  have hcounter : ∀ n, n ∈ˢ omega → pairFirst (value H n) = n := by
    intro n hn
    apply natural_induction (fun n => pairFirst (value H n) = n) _ _ hn
    · rw [show value H empty = kpair empty x from omegaIteration_zero _ _, pairFirst_kpair]
    · intro m hm ih
      rw [show value H (vsucc m) = G (value H m) from omegaIteration_succ _ _ hm]
      change pairFirst (kpair (vsucc (pairFirst (value H m))) (value g (value H m))) = vsucc m
      rw [pairFirst_kpair, ih]
  let f := graph omega (fun n => pairSecond (value H n))
  have hf : IsFunctionFrom f omega S := by
    apply graph_isFunctionFrom
    intro n hn
    obtain ⟨i, _, s, hs, he⟩ := mem_prod.mp (hH n hn)
    rw [he, pairSecond_kpair]
    exact hs
  refine ⟨f, hf, ?_, ?_⟩
  · rw [show value f empty = pairSecond (value H empty) from value_graph_on _ _ empty_mem_omega,
      show value H empty = kpair empty x from omegaIteration_zero _ _, pairSecond_kpair]
  · intro n hn
    have h := hchoice _ (hH n hn)
    rw [hcounter n hn] at h
    rw [show value f n = pairSecond (value H n) from value_graph_on _ _ hn,
      show value f (vsucc n) = pairSecond (value H (vsucc n)) from
        value_graph_on _ _ (vsucc_mem_omega hn),
      show value H (vsucc n) = G (value H n) from omegaIteration_succ _ _ hn]
    change E n (pairSecond (value H n))
      (pairSecond (kpair (vsucc (pairFirst (value H n))) (value g (value H n))))
    rw [pairSecond_kpair]
    exact h

/-- **Source:** Jech, Chapter 9, nested nodes in the countable construction of (9.11).
**Statement:** If each graph in an omega sequence is included in its successor, every earlier natural-indexed graph is included in every later one.
**Proof:** Iterate the successor inclusions by ordinary natural induction through the faithful internal numeral bridge.
**Formalization:** The conclusion concerns the values of the given actual omega graph. -/
theorem omegaNodeSequence_mono {f : V}
    (hstep : ∀ n, n ∈ˢ omega → value f n ⊆ˢ value f (vsucc n))
    {m n : Nat} (hmn : m ≤ n) : value f (vnat m) ⊆ˢ value f (vnat n) := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hmn
    exact Subset.refl _
  | succ n ih =>
    rcases Nat.le_or_eq_of_le_succ hmn with h | h
    · exact Subset.trans (ih h) (hstep (vnat n) (vnat_mem_omega n))
    · subst m
      exact Subset.refl _

/-- **Source:** Jech, Chapter 9, the increasing node chain whose union gives (9.11).
**Statement:** The actual range of an omega sequence of successively extending graphs is linearly ordered by inclusion.
**Proof:** Recover an internal natural index for each range member, compare their external numeral names, and apply the verified monotonicity law.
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
  obtain ⟨i, rfl⟩ := mem_omega_iff.mp hiω
  obtain ⟨j, rfl⟩ := mem_omega_iff.mp hjω
  rcases Nat.le_total i j with hij | hji
  · exact Or.inl (omegaNodeSequence_mono hstep hij)
  · exact Or.inr (omegaNodeSequence_mono hstep hji)

end Jech.Chapter09
