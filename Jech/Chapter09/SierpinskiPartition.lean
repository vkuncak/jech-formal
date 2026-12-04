import Jech.Chapter09.BinaryLexBounds

/-!
# Two colors can obstruct a large homogeneous set

## Lemma 9.4: the negative relation at a binary power

**Statement.** For every infinite cardinal $\kappa$,

$$2^\kappa\not\longrightarrow(\kappa^+)^2.$$

There are two orders on the binary function carrier. A chosen bijection
with its cardinal supplies a well-order, while the coordinates supply the
lexicographic order. Color a pair according to whether these two orders
agree or disagree. A homogeneous set would make one order consistently
increase or consistently decrease along the other.

The cardinality of a subset of an ordinal need not equal its order type.
For this argument we need only its first $\kappa^+$ elements in increasing
order. The next lemma makes that passage explicit: a well-ordered set of
cardinality $\lambda$ has an increasing internal map with domain
$\lambda$, even when its full order type is larger.

<details class="proof" markdown="1">
<summary>Proof</summary>

Let $\delta$ be the order type of the well-ordered subset. Its canonical
order-type map is a bijection, so $\delta$ and the subset have the same
cardinality. Initiality of the cardinal $\lambda$ implies
$\lambda\le\delta$. Restrict the inverse order-type map to $\lambda$.

Now fix a bijection from $2^\kappa$ to the actual binary function space.
For $\alpha<\beta$, give $\{\alpha,\beta\}$ color one if their binary
functions increase lexicographically and color zero otherwise. The
functions are distinct, so color zero means they decrease.

If a homogeneous subset had cardinality $\kappa^+$, enumerate its first
$\kappa^+$ elements increasingly. Their binary functions would form a
strictly increasing or strictly decreasing lexicographic sequence of that
length. Both alternatives contradict Lemma 9.5.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

open scoped Classical

/-- **Source:** Jech, Chapter 9, increasing enumeration of a homogeneous subset in Lemma 9.4, p.110.
**Statement:** A well-ordered set equinumerous with a cardinal k contains an increasing sequence of length k.
**Proof:** Its order type cannot be smaller than k by cardinal initiality; restrict the inverse canonical order-type map to k.
**Formalization:** The resulting map is an actual internal graph, and no equality between cardinality and full order type is presumed. -/
theorem wellOrder_cardinal_embedding {r : V → V → Prop} {H k : V}
    (hH : IsWellOrderOn r H) (hk : IsCardinal k) (he : EquinumerousSets H k) :
    ∃ e, OrderPreserving Mem r k H e := by
  let d := orderType r H
  have hd : IsOrdinal d := orderType_isOrdinal hH
  have hm := orderTypeMap_isomorphism hH
  have hkD : k ⊆ˢ d := by
    rcases hk.ordinal.trichotomy hd with hkd | hkd | hdk
    · exact hd.subset_of_mem hkd
    · exact hkd ▸ Subset.refl k
    · exact (hk.not_cardinalLE_smaller hdk
        ((he.symm.trans ⟨orderTypeMap r H, hm.1⟩).cardinalLE)).elim
  have hinv := hm.inverse
  let e := graph k (fun i => value (inverse (orderTypeMap r H)) i)
  refine ⟨e, graph_isFunctionFrom (fun i hi => function_value_mem hinv.1.1 (hkD i hi)), ?_⟩
  intro i hi j hj hij
  change r (value (graph k _) i) (value (graph k _) j)
  rw [value_graph_on _ _ hi, value_graph_on _ _ hj]
  exact (hinv.2 i (hkD i hi) j (hkD j hj)).mp hij

/-- **Source:** Jech, Chapter 9, the two-color construction in Lemma 9.4, p.110.
**Definition:** An unordered pair has color one exactly when its ordinal-increasing orientation also increases the coded binary functions lexicographically.
**Rationale:** Homogeneity forces consistent agreement or disagreement of the two orders.
**Formalization:** An existential bounded by the pair makes the definition independent of how that pair is displayed. -/
noncomputable def lexOrientationColoring (a A f : V) : V := by
  classical
  exact graph (subsetsOfSize A (vsucc (vsucc empty))) (fun X =>
    if ∃ x, x ∈ˢ X ∧ ∃ y, y ∈ˢ X ∧ x ∈ˢ y ∧ BinaryLexLT a (value f x) (value f y)
      then vsucc empty else empty)

/-- **Source:** Jech, Chapter 9, coloring domain and colors in Lemma 9.4, p.110.
**Statement:** The orientation construction is an actual binary coloring of the pairs from its source carrier.
**Proof:** Its two possible outputs are zero and one.
**Formalization:** Typing itself does not require the source to be ordinal or the coding map to be injective. -/
theorem lexOrientationColoring_isColoring (a A f : V) :
    IsColoring (lexOrientationColoring a A f) A (vsucc (vsucc empty)) (vsucc (vsucc empty)) := by
  classical
  apply graph_isFunctionFrom
  intro X _
  change (if _ then vsucc empty else empty) ∈ˢ (vsucc (vsucc empty) : V)
  split <;> exact mem_two_iff.mpr (by first | exact Or.inr rfl | exact Or.inl rfl)

/-- **Source:** Jech, Chapter 9, evaluation of the pair coloring in Lemma 9.4, p.110.
**Statement:** For x below y in an ordinal source, the pair color tests exactly the lexicographic comparison of their images.
**Proof:** Of the four possible choices of two members of the pair, only the displayed increasing orientation can satisfy strict ordinal comparison.
**Formalization:** The ordinal carrier supplies irreflexivity and asymmetry, eliminating ambiguous orientations. -/
theorem lexOrientationColoring_value {a A f x y : V} (hA : IsOrdinal A)
    (hx : x ∈ˢ A) (hy : y ∈ˢ A) (hxy : x ∈ˢ y) :
    value (lexOrientationColoring a A f) (upair x y) =
      (if BinaryLexLT a (value f x) (value f y) then vsucc empty else empty) := by
  classical
  have hne : x ≠ y := fun he => (hA.mem hy).not_mem_self (he ▸ hxy)
  have hpair := mem_subsetsOfSize_two.mpr ⟨x, hx, y, hy, hne, rfl⟩
  have hp : (∃ p, p ∈ˢ upair x y ∧ ∃ q, q ∈ˢ upair x y ∧
      p ∈ˢ q ∧ BinaryLexLT a (value f p) (value f q)) ↔
      BinaryLexLT a (value f x) (value f y) := by
    constructor
    · rintro ⟨p, hp, q, hq, hpq, hlex⟩
      rcases mem_upair.mp hp with rfl | rfl <;> rcases mem_upair.mp hq with rfl | rfl
      · exact ((hA.mem hx).not_mem_self hpq).elim
      · exact hlex
      · exact ((hA.mem hy).mem_asymm hxy hpq).elim
      · exact ((hA.mem hy).not_mem_self hpq).elim
    · intro hlex
      exact ⟨x, mem_upair.mpr (Or.inl rfl), y, mem_upair.mpr (Or.inr rfl), hxy, hlex⟩
  unfold lexOrientationColoring
  rw [value_graph_on _ _ hpair, propext hp]

/-- **Source:** Jech, Chapter 9, the obstruction in Lemma 9.4, p.110.
**Statement:** An ordinal source injected into binary a-functions has no homogeneous subset of cardinality a regular l greater than a for its orientation coloring.
**Proof:** Increasingly enumerate l members of the subset and use the common color to obtain a forbidden monotone binary sequence.
**Formalization:** The enumeration, binary sequence, and coloring are actual internal graphs; the regular-index bound is used before taking cardinal representatives. -/
theorem lexOrientationColoring_no_regular_homogeneous {a A l f H : V}
    (ha : IsOrdinal a) (hA : IsOrdinal A) (hl : IsRegularCardinal l) (hal : a ∈ˢ l)
    (hf : IsInjectionFrom f A (functionSet a (vsucc (vsucc empty))))
    (hH : H ⊆ˢ A) (he : EquinumerousSets H l) :
    ¬ IsHomogeneousOn (lexOrientationColoring a A f) H (vsucc (vsucc empty)) := by
  classical
  intro hhom
  obtain ⟨e, heF, heInc⟩ := wellOrder_cardinal_embedding (hA.wellOrder.mono hH) hl.1 he
  let s := graph l (fun i => value f (value e i))
  have heA (i : V) (hi : i ∈ˢ l) := hH _ (function_value_mem heF hi)
  have hs : IsFunctionFrom s l (functionSet a (vsucc (vsucc empty))) :=
    graph_isFunctionFrom (fun i hi => function_value_mem hf.1 (heA i hi))
  have hval (i : V) (hi : i ∈ˢ l) : value s i = value f (value e i) :=
    value_graph_on _ _ hi
  have hpair (i : V) (hi : i ∈ˢ l) (j : V) (hj : j ∈ˢ l) (hij : i ∈ˢ j) :
      upair (value e i) (value e j) ∈ˢ subsetsOfSize H (vsucc (vsucc empty)) := by
    have hlt := heInc i hi j hj hij
    have hne : value e i ≠ value e j :=
      fun heq => (hA.mem (heA j hj)).not_mem_self (heq ▸ hlt)
    exact mem_subsetsOfSize_two.mpr
      ⟨_, function_value_mem heF hi, _, function_value_mem heF hj, hne, rfl⟩
  have h0 : (empty : V) ∈ˢ l := hl.2.1 _ empty_mem_omega
  have h1 : vsucc (empty : V) ∈ˢ l := hl.2.1 _ (vsucc_mem_omega empty_mem_omega)
  let P := upair (value e empty) (value e (vsucc empty))
  have hP : P ∈ˢ subsetsOfSize H (vsucc (vsucc empty)) := hpair _ h0 _ h1 (self_mem_vsucc _)
  let c := value (lexOrientationColoring a A f) P
  have hc : c ∈ˢ (vsucc (vsucc empty) : V) := function_value_mem (lexOrientationColoring_isColoring a A f)
    (subsetsOfSize_mono hH P hP)
  have hpcolor (i : V) (hi : i ∈ˢ l) (j : V) (hj : j ∈ˢ l) (hij : i ∈ˢ j) :
      (if BinaryLexLT a (value s i) (value s j) then vsucc empty else empty) = c := by
    have h := hhom _ (hpair i hi j hj hij) P hP
    rw [lexOrientationColoring_value hA (heA i hi) (heA j hj) (heInc i hi j hj hij)] at h
    simpa only [hval i hi, hval j hj] using h
  rcases mem_two_iff.mp hc with hc0 | hc1
  · apply binaryLex_no_decreasing_regular ha hl hal hs
    intro i hi j hj hij
    have hnot : ¬ BinaryLexLT a (value s i) (value s j) := by
      intro hlex
      have h := hpcolor i hi j hj hij
      rw [ite_eq_left hlex, hc0] at h
      exact natural_ne_vsucc empty_mem_omega h.symm
    rcases (binaryLex_linearOrder ha).trichotomy (function_value_mem hs hi)
      (function_value_mem hs hj) with hlex | heq | hlex
    · exact (hnot hlex).elim
    · rw [hval i hi, hval j hj] at heq
      have heq' := hf.value_injective (heA i hi) (heA j hj) heq
      exact ((hA.mem (heA j hj)).not_mem_self (heq' ▸ heInc i hi j hj hij)).elim
    · exact hlex
  · apply binaryLex_no_increasing_regular ha hl hal hs
    intro i hi j hj hij
    apply Classical.byContradiction
    intro hnot
    have h := hpcolor i hi j hj hij
    rw [ite_eq_right hnot, hc1] at h
    exact natural_ne_vsucc empty_mem_omega h

/-- **Source:** Jech, Chapter 9, Lemma 9.4, p.110.
**Statement:** For every infinite cardinal k, the cardinal binary power fails the binary pair partition relation with target the cardinal successor of k.
**Proof:** Code its ordinal source bijectively by binary functions and apply the orientation coloring obstruction with the regular successor cardinal.
**Formalization:** The theorem retains the actual countercoloring graph through its existential bijection witness and the exact infinite-cardinal hypotheses.
**Axiom note:** The explicit Choice principle supplies the cardinal representative and the regularity of its predecessor's cardinal successor. -/
theorem negative_binary_successor_partition (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) :
    ¬ PartitionRelation (continuum hAC k) (cardinalSuccessor k) (vsucc (vsucc empty)) (vsucc (vsucc empty)) := by
  obtain ⟨f, hf⟩ := (show EquinumerousSets (functionSet k (vsucc (vsucc empty))) (continuum hAC k) from
    cardinality_equinumerous hAC _).symm
  intro h
  obtain ⟨H, hH, he, hhom⟩ := h (lexOrientationColoring k (continuum hAC k) f)
    (lexOrientationColoring_isColoring k (continuum hAC k) f)
  exact lexOrientationColoring_no_regular_homogeneous hk.ordinal (continuum_isCardinal hAC k).ordinal
    (cardinalSuccessor_regular hAC hk hω) (cardinalSuccessor_gt hk.ordinal)
    ⟨hf.1, hf.2.1⟩ hH he hhom

end Jech.Chapter09
