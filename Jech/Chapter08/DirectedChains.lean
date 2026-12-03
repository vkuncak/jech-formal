import Jech.Chapter08.DirectedHulls

/-!
# Countable directed families have cofinal chains

## The countable base of the directed-union proof

Let $D$ be a nonempty directed family of at most countable
size. Enumerate it by an actual surjection from $\omega$,
allowing repetitions if it is finite. Construct $y_0,y_1,\ldots$
in $D$ so that $y_n$ contains the $n$-th enumerated member
and $y_{n+1}$ contains $y_n$. The two families have the same
union, so a closed small-subset family containing $D$ contains
its union by its ordinary chain-closure property.

This countable case must be treated before the larger-cardinal
induction. Closing a finite seed under an arbitrary chosen
binary operation can produce a countable hull, which need not
have size strictly below $\aleph_0$. The explicit cofinal
chain avoids that difficulty.

<details class="proof" markdown="1">
<summary>The internal cofinal-chain construction</summary>

Fix a binary upper selector $b$ on $D$ and an enumeration
$e:\omega\to D$. Iterate on the set-coded state consisting
of an index and a current member of $D$. From $(n,y)$ move
to $(n+1,b(y,e(n+1)))$, starting at $(0,e(0))$. Natural
induction proves that the first coordinate is the index and
that the second coordinate is in $D$ and contains the
corresponding enumerated member.

The graph of the second coordinates is the required chain.
Its range lies in $D$, giving one inclusion of unions.
Surjectivity of $e$ and the containment of every enumerated
member give the other inclusion. The construction is valid
for nonempty finite families as well as countably infinite
ones.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, countable base case in the proof of Lemma 8.25, pp.101–102.
**Statement:** A nonempty at most countable directed family has an actual increasing omega-sequence of its members with the same union.
**Proof:** Enumerate the family with repetitions, then recursively take a selected upper bound of the current member and the next enumeration value.
**Formalization:** The recursive state is an internal ordered pair, and the output is a graph with exact domain omega; finite families are included. -/
theorem directed_countable_cofinal_chain (hAC : AxiomOfChoice V) {D : V}
    (hD : IsDirectedByInclusion D) (hne : ∃ x, x ∈ˢ D) (hcount : CardinalLE D (omega : V)) :
    ∃ f, IsFunctionFrom f omega D ∧ IsInclusionIncreasing f omega ∧ sequenceSup f = sUnion D := by
  obtain ⟨b, hb⟩ := binaryUpperSelector_exists hAC hD
  obtain ⟨e, he⟩ := projectsOnto_of_cardinalLE hcount hne
  let step := fun p => kpair (vsucc (pairFirst p))
    (value b (kpair (pairSecond p) (value e (vsucc (pairFirst p)))))
  let start := kpair (empty : V) (value e empty)
  let state := omegaIteration step start
  have hstate : ∀ n, n ∈ˢ (omega : V) →
      pairFirst (value state n) = n ∧ pairSecond (value state n) ∈ˢ D ∧
        value e n ⊆ˢ pairSecond (value state n) := by
    apply natural_induction
    · rw [show value state empty = start from omegaIteration_zero step start]
      simp only [start, pairFirst_kpair, pairSecond_kpair]
      exact ⟨True.intro, function_value_mem he.1 empty_mem_omega, Subset.refl _⟩
    · intro n hn ih
      rw [show value state (vsucc n) = step (value state n) from omegaIteration_succ step start hn]
      simp only [step, pairFirst_kpair, pairSecond_kpair, ih.1]
      have hen := function_value_mem he.1 (vsucc_mem_omega hn)
      exact ⟨True.intro, function_value_mem hb.function (kpair_mem_prod.mpr ⟨ih.2.1, hen⟩),
        (hb.upper _ ih.2.1 _ hen).2⟩
  let f := graph omega (fun n => pairSecond (value state n))
  have hf : IsFunctionFrom f omega D := graph_isFunctionFrom (fun n hn => (hstate n hn).2.1)
  have hstep : ∀ n, n ∈ˢ (omega : V) → value f n ⊆ˢ value f (vsucc n) := by
    intro n hn
    rw [value_graph_on _ _ hn, value_graph_on _ _ (vsucc_mem_omega hn)]
    rw [show value state (vsucc n) = step (value state n) from omegaIteration_succ step start hn]
    simp only [step, pairSecond_kpair, (hstate n hn).1]
    exact (hb.upper _ (hstate n hn).2.1 _ (function_value_mem he.1 (vsucc_mem_omega hn))).1
  have hmono : IsInclusionIncreasing f omega := by
    have hall : ∀ j, j ∈ˢ (omega : V) → ∀ i, i ∈ˢ (omega : V) → i ∈ˢ j → value f i ⊆ˢ value f j := by
      apply natural_induction
      · intro i _ hi
        exact (not_mem_empty i hi).elim
      · intro j hj ih i hi hij
        rcases mem_vsucc.mp hij with h | he
        · exact Subset.trans (ih i hi h) (hstep j hj)
        · exact he.symm ▸ hstep j hj
    exact fun i hi j hj hij => hall j hj i hi hij
  refine ⟨f, hf, hmono, ?_⟩
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn, hxn⟩ := (mem_sequenceSup hf.1).mp hx
    exact mem_sUnion.mpr ⟨value f n, function_value_mem hf (hf.2.1 ▸ hn), hxn⟩
  · intro hx
    obtain ⟨d, hd, hxd⟩ := mem_sUnion.mp hx
    obtain ⟨n, hn, hen⟩ := surjection_value_surjective he hd
    apply (mem_sequenceSup hf.1).mpr
    refine ⟨n, hf.2.1.symm ▸ hn, ?_⟩
    rw [value_graph_on _ _ hn]
    exact (hstate n hn).2.2 x (hen.symm ▸ hxd)

/-- **Source:** Jech, Chapter 8, countable case of Lemma 8.25, pp.101–102.
**Statement:** A closed small-subset family contains the union of each nonempty at most countable directed subfamily, when omega is below the closure bound.
**Proof:** Replace that directed subfamily by its proved cofinal omega-chain and apply literal chain closure.
**Formalization:** The separate nonempty and uncountability hypotheses prevent the empty-family and length-bound exceptions. -/
theorem IsClosedOnSmallSubsets.countable_directed_union {hAC : AxiomOfChoice V} {k A C D : V}
    (hC : IsClosedOnSmallSubsets hAC k A C) (hu : (omega : V) ∈ˢ k)
    (hD : D ⊆ˢ C) (hne : ∃ x, x ∈ˢ D) (hdir : IsDirectedByInclusion D)
    (hcount : CardinalLE D (omega : V)) : sUnion D ∈ˢ C := by
  obtain ⟨f, hf, hm, he⟩ := directed_countable_cofinal_chain hAC hdir hne hcount
  have hfC : IsFunctionFrom f omega C := ⟨hf.1, hf.2.1, Subset.trans hf.2.2 hD⟩
  exact he ▸ hC.chain_union ordinal_omega omega_ne_zero hu hfC hm

end Jech.Chapter08
