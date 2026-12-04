import Jech.Chapter09.BinaryColorings
import Jech.Chapter05.UnionBounds

/-!
# How long can a monotone binary sequence be?

## Lemma 9.5: the lexicographic length bound

The lexicographic order on binary functions has many points, but its
well-ordered increasing and decreasing sequences are much shorter than
its cardinality might suggest.

**Statement.** If $\kappa$ is an infinite cardinal, the lexicographic
order on $\{0,1\}^{\kappa}$ contains neither a strictly increasing nor a
strictly decreasing sequence of length $\kappa^+$.

The key is that only $\kappa$ coordinates are available. More generally,
if $\lambda$ is regular and $\alpha<\lambda$, every nondecreasing
$\lambda$-sequence of binary $\alpha$-functions is eventually constant.
This stronger formulation isolates the role of regularity. Choice is
needed in the stated cardinal-successor case only through the previously
proved regularity of $\kappa^+$.

<details class="proof" markdown="1">
<summary>Proof</summary>

We prove by ordinal induction that every initial segment of the
coordinates becomes constant on a tail of the sequence. Suppose the
coordinates before $\xi$ are already fixed on a tail. On this tail the
value at $\xi$ can only change from zero to one: a later change from one
to zero would make the later function lexicographically smaller. If one
ever occurs, start the new tail there; otherwise the coordinate is always
zero.

For an initial segment $\gamma$, take the least possible tail bound for
each stabilized segment $\xi+1$, with $\xi<\gamma$. These least bounds
form an actual function with domain $\gamma$. Since
$\gamma<\lambda=\operatorname{cf}\lambda$, their supremum is still below
$\lambda$. Beyond it all coordinates below $\gamma$ agree. At
$\gamma=\alpha$ the functions themselves agree, by graph extensionality.

A strictly increasing sequence cannot be constant at a bound and its
successor. Finally, complementing each bit reverses the lexicographic
order, so the decreasing case follows from the increasing case.

The least-bound construction makes the simultaneous selection canonical;
it does not introduce an extra use of Choice.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private def PrefixConstantAfter (s l g b : V) : Prop :=
  ∀ i, i ∈ˢ l → b ⊆ˢ i → ∀ j, j ∈ˢ l → b ⊆ˢ j →
    ∀ x, x ∈ˢ g → value (value s i) x = value (value s j) x

private theorem prefixConstant_extend {a l s g b : V} (ha : IsOrdinal a)
    (hl : IsOrdinal l) (hs : IsFunctionFrom s l (functionSet a (vsucc (vsucc empty))))
    (hmono : ∀ i, i ∈ˢ l → ∀ j, j ∈ˢ l → i ∈ˢ j →
      OrderLE (BinaryLexLT a) (value s i) (value s j))
    (hg : g ∈ˢ a) (hb : b ∈ˢ l) (hpre : PrefixConstantAfter s l g b) :
    ∃ c, c ∈ˢ l ∧ PrefixConstantAfter s l (vsucc g) c := by
  classical
  have hlin := binaryLex_linearOrder ha
  have hbits (i : V) (hi : i ∈ˢ l) :
      value (value s i) g = empty ∨ value (value s i) g = vsucc empty :=
    mem_two_iff.mp (function_value_mem (mem_functionSet.mp (function_value_mem hs hi)) hg)
  by_cases hex : ∃ t, t ∈ˢ l ∧ b ⊆ˢ t ∧ value (value s t) g = vsucc empty
  · obtain ⟨t, ht, hbt, htg⟩ := hex
    have hafter (i : V) (hi : i ∈ˢ l) (hti : t ⊆ˢ i) :
        value (value s i) g = vsucc empty := by
      rcases ((hl.mem ht).subset_iff (hl.mem hi)).mp hti with he | hti'
      · exact he ▸ htg
      · rcases hbits i hi with hi0 | hi1
        · have hrev : BinaryLexLT a (value s i) (value s t) :=
            ⟨g, hg, fun x hx => hpre i hi (Subset.trans hbt hti) t ht hbt x hx,
              hi0, htg⟩
          rcases hmono t ht i hi hti' with hforward | he
          · exact (hlin.toIsStrictOrderOn.asymm (function_value_mem hs ht)
              (function_value_mem hs hi) hforward hrev).elim
          · exact (hlin.irrefl (function_value_mem hs hi) (he ▸ hrev)).elim
        · exact hi1
    refine ⟨t, ht, ?_⟩
    intro i hi hti j hj htj x hx
    rcases mem_vsucc.mp hx with hx | rfl
    · exact hpre i hi (Subset.trans hbt hti) j hj (Subset.trans hbt htj) x hx
    · exact (hafter i hi hti).trans (hafter j hj htj).symm
  · have hafter (i : V) (hi : i ∈ˢ l) (hbi : b ⊆ˢ i) :
        value (value s i) g = empty := by
      rcases hbits i hi with hi0 | hi1
      · exact hi0
      · exact (hex ⟨i, hi, hbi, hi1⟩).elim
    refine ⟨b, hb, ?_⟩
    intro i hi hbi j hj hbj x hx
    rcases mem_vsucc.mp hx with hx | rfl
    · exact hpre i hi hbi j hj hbj x hx
    · exact (hafter i hi hbi).trans (hafter j hj hbj).symm

/-- **Source:** Jech, Chapter 9, the stabilization argument underlying Lemma 9.5, p.110.
**Statement:** A nondecreasing sequence of binary a-functions indexed by a regular cardinal l greater than a is constant on a tail.
**Proof:** Stabilize successive coordinates, choose least tail bounds, and use regularity to bound their actual graph range.
**Formalization:** Both the sequence and the canonical bound family are internal set-coded functions; regularity is an explicit hypothesis.
**Axiom note:** This stronger conditional statement requires no additional Choice assumption. -/
theorem binaryLex_eventually_constant {a l s : V} (ha : IsOrdinal a)
    (hl : IsRegularCardinal l) (hal : a ∈ˢ l)
    (hs : IsFunctionFrom s l (functionSet a (vsucc (vsucc empty))))
    (hmono : ∀ i, i ∈ˢ l → ∀ j, j ∈ˢ l → i ∈ˢ j →
      OrderLE (BinaryLexLT a) (value s i) (value s j)) :
    ∃ b, b ∈ˢ l ∧ ∀ i, i ∈ˢ l → b ⊆ˢ i →
      ∀ j, j ∈ˢ l → b ⊆ˢ j → value s i = value s j := by
  have hlO := hl.1.ordinal
  have hlim := infinite_cardinal_isLimit hl.1
    ((ordinal_infinite_iff_omega_subset hlO).mpr hl.2.1)
  have hne : l ≠ empty := ne_empty_of_mem (hl.2.1 _ empty_mem_omega)
  have hprefix : ∀ g, IsOrdinal g → g ⊆ˢ a →
      ∃ b, b ∈ˢ l ∧ PrefixConstantAfter s l g b := by
    apply ordinal_induction
    intro g hg ih hga
    have hgl : g ∈ˢ l := by
      rcases (hg.subset_iff ha).mp hga with rfl | hga'
      · exact hal
      · exact hlO.transitive a g hal hga'
    have hex (x : V) (hx : x ∈ˢ g) :
        ∃ b, b ∈ˢ l ∧ PrefixConstantAfter s l (vsucc x) b := by
      obtain ⟨b, hb, hpre⟩ := ih x hx (Subset.trans (hg.subset_of_mem hx) hga)
      exact prefixConstant_extend ha hlO hs hmono (hga x hx) hb hpre
    let B : V → V := fun x => ordinalLeast l (fun b => PrefixConstantAfter s l (vsucc x) b)
    have hB (x : V) (hx : x ∈ˢ g) :
        B x ∈ˢ l ∧ PrefixConstantAfter s l (vsucc x) (B x) :=
      (ordinalLeast_spec hlO _ (hex x hx)).imp_right And.left
    let f := graph g B
    have hf : IsFunctionFrom f g l := graph_isFunctionFrom (fun x hx => (hB x hx).1)
    have hbound : sUnion (ran f) ∈ˢ l :=
      (small_domain_bounded hlim hne (hl.2.2.symm ▸ hgl) hf).2
    refine ⟨sUnion (ran f), hbound, ?_⟩
    intro i hi hbi j hj hbj x hx
    have hBmem : B x ∈ˢ ran f := by
      change B x ∈ˢ ran (graph g B)
      rw [ran_graph_eq_image]
      exact mem_image.mpr ⟨x, hx, rfl⟩
    exact (hB x hx).2 i hi (Subset.trans (subset_union_of_mem hBmem) hbi)
      j hj (Subset.trans (subset_union_of_mem hBmem) hbj) x (self_mem_vsucc x)
  obtain ⟨b, hb, hpre⟩ := hprefix a ha (Subset.refl _)
  refine ⟨b, hb, ?_⟩
  intro i hi hbi j hj hbj
  have hfi := mem_functionSet.mp (function_value_mem hs hi)
  have hfj := mem_functionSet.mp (function_value_mem hs hj)
  apply function_ext hfi.1 hfj.1 (hfi.2.1.trans hfj.2.1.symm)
  intro x hx
  exact hpre i hi hbi j hj hbj x (hfi.2.1 ▸ hx)

/-- **Source:** Jech, Chapter 9, increasing half of Lemma 9.5, p.110.
**Statement:** A regular cardinal l greater than a cannot index a strictly increasing sequence of binary a-functions.
**Proof:** Eventual constancy identifies the values at a tail bound and its successor, contrary to strictness.
**Formalization:** Strictness compares actual sequence values at every pair of ordinal indices. -/
theorem binaryLex_no_increasing_regular {a l s : V} (ha : IsOrdinal a)
    (hl : IsRegularCardinal l) (hal : a ∈ˢ l)
    (hs : IsFunctionFrom s l (functionSet a (vsucc (vsucc empty)))) :
    ¬ (∀ i, i ∈ˢ l → ∀ j, j ∈ˢ l → i ∈ˢ j →
      BinaryLexLT a (value s i) (value s j)) := by
  intro hstrict
  obtain ⟨b, hb, htail⟩ := binaryLex_eventually_constant ha hl hal hs
    (fun i hi j hj hij => Or.inl (hstrict i hi j hj hij))
  have hlim := infinite_cardinal_isLimit hl.1
    ((ordinal_infinite_iff_omega_subset hl.1.ordinal).mpr hl.2.1)
  have hsb := hlim.succ_mem hb
  have he := htail b hb (Subset.refl _) (vsucc b) hsb
    (fun x hx => mem_vsucc.mpr (Or.inl hx))
  have hlt := hstrict b hb (vsucc b) hsb (self_mem_vsucc b)
  exact (binaryLex_linearOrder ha).irrefl (function_value_mem hs hsb) (he ▸ hlt)

/-- **Source:** Jech, Chapter 9, reversing binary lexicographic order in Lemma 9.5, p.110.
**Definition:** The binary complement exchanges zero and one at every coordinate of a.
**Rationale:** Complementation turns decreasing sequences into increasing sequences without changing their index set.
**Formalization:** The complement is an actual graph with exact domain a. -/
noncomputable def binaryComplement (a f : V) : V := by
  classical
  exact graph a (fun x => if value f x = empty then vsucc empty else empty)

/-- **Source:** Jech, Chapter 9, typing of the complement used in Lemma 9.5, p.110.
**Statement:** Every complemented graph is a binary function on the stated domain.
**Proof:** Each output is either one or zero.
**Formalization:** This holds even when the input graph is not a function. -/
theorem binaryComplement_mem (a f : V) : binaryComplement a f ∈ˢ functionSet a (vsucc (vsucc empty)) := by
  classical
  apply mem_functionSet.mpr
  apply graph_isFunctionFrom
  intro x _
  change (if value f x = empty then vsucc empty else empty) ∈ˢ (vsucc (vsucc empty) : V)
  split <;> exact mem_two_iff.mpr (by first | exact Or.inr rfl | exact Or.inl rfl)

/-- **Source:** Jech, Chapter 9, the decreasing case of Lemma 9.5, p.110.
**Statement:** Complementation reverses each binary lexicographic comparison.
**Proof:** The earlier coordinates remain equal, and the deciding zero and one exchange places.
**Formalization:** The witness is the same actual coordinate as in the original comparison. -/
theorem binaryComplement_reverses {a f g : V} (ha : IsOrdinal a)
    (hfg : BinaryLexLT a f g) :
    BinaryLexLT a (binaryComplement a g) (binaryComplement a f) := by
  classical
  obtain ⟨x, hx, hbefore, hfx, hgx⟩ := hfg
  have hvalue (h : V) {y : V} (hy : y ∈ˢ a) :
      value (binaryComplement a h) y =
        (if value h y = empty then vsucc empty else empty) :=
    value_graph_on _ _ hy
  refine ⟨x, hx, ?_, ?_, ?_⟩
  · intro y hy
    have hya := ha.transitive x y hx hy
    rw [hvalue _ hya, hvalue _ hya, hbefore y hy]
  · rw [hvalue _ hx, hgx, ite_eq_right (Ne.symm (natural_ne_vsucc empty_mem_omega))]
  · rw [hvalue _ hx, hfx, ite_eq_left rfl]

/-- **Source:** Jech, Chapter 9, decreasing half of Lemma 9.5, p.110.
**Statement:** A regular cardinal l greater than a cannot index a strictly decreasing sequence of binary a-functions.
**Proof:** The graph of the coordinatewise complements would be a forbidden increasing sequence.
**Formalization:** Replacement constructs the transformed sequence as an actual internal graph. -/
theorem binaryLex_no_decreasing_regular {a l s : V} (ha : IsOrdinal a)
    (hl : IsRegularCardinal l) (hal : a ∈ˢ l)
    (_hs : IsFunctionFrom s l (functionSet a (vsucc (vsucc empty)))) :
    ¬ (∀ i, i ∈ˢ l → ∀ j, j ∈ˢ l → i ∈ˢ j →
      BinaryLexLT a (value s j) (value s i)) := by
  intro hstrict
  let t := graph l (fun i => binaryComplement a (value s i))
  have ht : IsFunctionFrom t l (functionSet a (vsucc (vsucc empty))) :=
    graph_isFunctionFrom (fun i _ => binaryComplement_mem a (value s i))
  apply binaryLex_no_increasing_regular ha hl hal ht
  intro i hi j hj hij
  change BinaryLexLT a (value (graph l _) i) (value (graph l _) j)
  rw [value_graph_on _ _ hi, value_graph_on _ _ hj]
  exact binaryComplement_reverses ha (hstrict i hi j hj hij)

/-- **Source:** Jech, Chapter 9, Lemma 9.5, p.110.
**Statement:** Binary functions on an infinite cardinal k admit no increasing or decreasing lexicographic sequence of length its cardinal successor.
**Proof:** Under the stated Choice principle the cardinal successor is regular, so both regular-index bounds apply.
**Formalization:** The sequence is an actual internal graph; infinity is retained explicitly, excluding false finite variants.
**Axiom note:** Choice is used through the previously proved regularity of infinite successor cardinals. -/
theorem binaryLex_no_successor_sequence (hAC : AxiomOfChoice V) {k s : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (hs : IsFunctionFrom s (cardinalSuccessor k) (functionSet k (vsucc (vsucc empty)))) :
    (¬ (∀ i, i ∈ˢ cardinalSuccessor k → ∀ j, j ∈ˢ cardinalSuccessor k → i ∈ˢ j →
      BinaryLexLT k (value s i) (value s j))) ∧
    (¬ (∀ i, i ∈ˢ cardinalSuccessor k → ∀ j, j ∈ˢ cardinalSuccessor k → i ∈ˢ j →
      BinaryLexLT k (value s j) (value s i))) := by
  have hl := cardinalSuccessor_regular hAC hk hω
  exact ⟨binaryLex_no_increasing_regular hk.ordinal hl (cardinalSuccessor_gt hk.ordinal) hs,
    binaryLex_no_decreasing_regular hk.ordinal hl (cardinalSuccessor_gt hk.ordinal) hs⟩

end Jech.Chapter09
