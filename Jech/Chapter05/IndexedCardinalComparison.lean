import Jech.Chapter05.IndexedCardinalBounds

/-!
# Comparing a sum with a product

## Equation (5.17): at least two choices in each coordinate

**Statement.** If every factor has at least two elements, then

$$\sum_{i\in I}\kappa_i\leq\prod_{i\in I}\kappa_i.$$

A member of the sum consists of one chosen index and one element at
that index. A member of the product must supply an element at every
index. To encode the first object as the second, first choose two
distinct marked elements in each factor, called its zero and one.
These names describe their roles in the encoding; the factors need
not be sets of numbers.

When the index set has at least three elements, a particularly direct
encoding works. A summand element different from its marked zero is
placed at its own coordinate, with zeros everywhere else. A marked
zero at index $i$ is encoded by the opposite pattern: zero at $i$ and
ones everywhere else. The first kind of tuple is nonzero at exactly
one coordinate; the second is nonzero at at least two coordinates.
The types cannot collide, and either pattern recovers its original
index and element.

The small index sets deserve separate attention. The empty sum
injects into the singleton empty product. A singleton index gives
the same size on both sides. For two indices, the familiar inequality
$a+b\leq ab$ for $a,b\geq2$ can again be proved by an explicit
encoding, even when the factors are infinite sets.

<details class="proof" markdown="1">
<summary>Checking the encoding and the two-coordinate boundary</summary>

Use bounded AC once to select an injection of the two-element set
into each factor. This gives simultaneous zero and one markers as
values of actual internal graphs. The tuple encodings are also
actual internal graphs, so the final injection is a graph between
the constructed sum and product carriers.

For two factors $A,B$, with markers $a_0\ne a_1$ and
$b_0\ne b_1$, encode the left summand by
$a\mapsto(a,b_0)$. Encode a right summand element $b\ne b_0$
by $(a_0,b)$, and encode the remaining element $b_0$ by
$(a_1,b_1)$. The second coordinates separate the left image from
the right image, and the first coordinate distinguishes the
exceptional right element from the other right elements. Thus this
case also gives an injection without assuming the factors finite.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem third_of_three {I i j k : V} (hi : i ∈ˢ I) (hj : j ∈ˢ I) (hk : k ∈ˢ I)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b : V) :
    ∃ c, c ∈ˢ I ∧ c ≠ a ∧ c ≠ b := by
  classical
  by_cases hia : i = a
  · subst a
    by_cases hjb : j = b
    · subst b
      exact ⟨k, hk, Ne.symm hik, Ne.symm hjk⟩
    · exact ⟨j, hj, Ne.symm hij, hjb⟩
  · by_cases hib : i = b
    · subst b
      by_cases hja : j = a
      · subst a
        exact ⟨k, hk, Ne.symm hjk, Ne.symm hik⟩
      · exact ⟨j, hj, hja, Ne.symm hij⟩
    · exact ⟨i, hi, hia, hib⟩

private theorem sum_le_product_three {I F : V} (z o : V → V)
    (hz : ∀ i, i ∈ˢ I → z i ∈ˢ value F i)
    (ho : ∀ i, i ∈ˢ I → o i ∈ˢ value F i)
    (hne : ∀ i, i ∈ˢ I → z i ≠ o i)
    (hthird : ∀ a b, ∃ c, c ∈ˢ I ∧ c ≠ a ∧ c ≠ b) :
    CardinalLE (indexedSum I F) (indexedProduct I F) := by
  classical
  let T := fun p => graph I (fun j =>
    if pairSecond p = z (pairFirst p) then
      if j = pairFirst p then z j else o j
    else if j = pairFirst p then pairSecond p else z j)
  have hv : ∀ p j, j ∈ˢ I → value (T p) j =
      if pairSecond p = z (pairFirst p) then
        if j = pairFirst p then z j else o j
      else if j = pairFirst p then pairSecond p else z j := by
    intro p j hj
    exact value_graph_on I _ hj
  refine ⟨graph (indexedSum I F) T, graph_isInjectionFrom ?_ ?_⟩
  · intro p hp
    obtain ⟨i, hi, x, hx, rfl⟩ := mem_indexedSum.mp hp
    apply graph_mem_indexedProduct
    intro j hj
    simp only [pairFirst_kpair, pairSecond_kpair]
    by_cases hxz : x = z i
    · rw [ite_eq_left hxz]
      by_cases hji : j = i
      · rw [ite_eq_left hji]
        exact hz j hj
      · rw [ite_eq_right hji]
        exact ho j hj
    · rw [ite_eq_right hxz]
      by_cases hji : j = i
      · subst j
        rw [ite_eq_left rfl]
        exact hx
      · rw [ite_eq_right hji]
        exact hz j hj
  · intro p q hp hq he
    obtain ⟨i, hi, x, _hx, rfl⟩ := mem_indexedSum.mp hp
    obtain ⟨j, hj, y, _hy, rfl⟩ := mem_indexedSum.mp hq
    have hvv : ∀ c, c ∈ˢ I →
        (if x = z i then if c = i then z c else o c else if c = i then x else z c) =
        (if y = z j then if c = j then z c else o c else if c = j then y else z c) := by
      intro c hc
      have h := congrArg (fun f => value f c) he
      rw [hv _ c hc, hv _ c hc] at h
      simpa only [pairFirst_kpair, pairSecond_kpair] using h
    by_cases hxz : x = z i
    · by_cases hyz : y = z j
      · have hij : i = j := by
          apply Classical.byContradiction
          intro hij
          have h := hvv i hi
          rw [ite_eq_left hxz, ite_eq_left hyz, ite_eq_left rfl, ite_eq_right hij] at h
          exact hne i hi h
        subst j
        exact congrArg (kpair i) (hxz.trans hyz.symm)
      · obtain ⟨c, hc, hci, hcj⟩ := hthird i j
        have h := hvv c hc
        rw [ite_eq_left hxz, ite_eq_right hyz, ite_eq_right hci, ite_eq_right hcj] at h
        exact (hne c hc h.symm).elim
    · by_cases hyz : y = z j
      · obtain ⟨c, hc, hci, hcj⟩ := hthird i j
        have h := hvv c hc
        rw [ite_eq_right hxz, ite_eq_left hyz, ite_eq_right hci, ite_eq_right hcj] at h
        exact (hne c hc h).elim
      · have hij : i = j := by
          apply Classical.byContradiction
          intro hij
          have h := hvv i hi
          rw [ite_eq_right hxz, ite_eq_right hyz, ite_eq_left rfl, ite_eq_right hij] at h
          exact hxz h
        subst j
        have h := hvv i hi
        rw [ite_eq_right hxz, ite_eq_right hyz, ite_eq_left rfl, ite_eq_left rfl] at h
        exact congrArg (kpair i) h

private theorem sum_le_product_two {I F i j : V} (hi : i ∈ˢ I) (hj : j ∈ˢ I)
    (hij : i ≠ j) (hcover : ∀ k, k ∈ˢ I → k = i ∨ k = j)
    (z o : V → V) (hz : ∀ k, k ∈ˢ I → z k ∈ˢ value F k)
    (ho : ∀ k, k ∈ˢ I → o k ∈ˢ value F k)
    (hne : ∀ k, k ∈ˢ I → z k ≠ o k) :
    CardinalLE (indexedSum I F) (indexedProduct I F) := by
  classical
  let pairTuple := fun x y => graph I (fun k => if k = i then x else y)
  have hmem : ∀ x y, x ∈ˢ value F i → y ∈ˢ value F j →
      pairTuple x y ∈ˢ indexedProduct I F := by
    intro x y hx hy
    apply graph_mem_indexedProduct
    intro k hk
    rcases hcover k hk with hki | hkj
    · subst k
      rwa [ite_eq_left rfl]
    · subst k
      rwa [ite_eq_right (Ne.symm hij)]
  have hleft : ∀ x y, value (pairTuple x y) i = x := by
    intro x y
    change value (graph I (fun k => if k = i then x else y)) i = x
    rw [value_graph_on I _ hi, ite_eq_left rfl]
  have hright : ∀ x y, value (pairTuple x y) j = y := by
    intro x y
    change value (graph I (fun k => if k = i then x else y)) j = y
    rw [value_graph_on I _ hj, ite_eq_right (Ne.symm hij)]
  let T := fun p => if pairFirst p = i then pairTuple (pairSecond p) (z j)
    else if pairSecond p = z j then pairTuple (o i) (o j)
    else pairTuple (z i) (pairSecond p)
  have hTi : ∀ x, T (kpair i x) = pairTuple x (z j) := by
    intro x
    simp only [T, pairFirst_kpair, pairSecond_kpair, ite_true]
  have hTj : ∀ x, T (kpair j x) =
      if x = z j then pairTuple (o i) (o j) else pairTuple (z i) x := by
    intro x
    simp only [T, pairFirst_kpair, pairSecond_kpair, ite_eq_right (Ne.symm hij)]
  refine ⟨graph (indexedSum I F) T, graph_isInjectionFrom ?_ ?_⟩
  · intro p hp
    obtain ⟨k, hk, x, hx, rfl⟩ := mem_indexedSum.mp hp
    rcases hcover k hk with hki | hkj
    · subst k
      rw [hTi]
      exact hmem x (z j) hx (hz j hj)
    · subst k
      rw [hTj]
      by_cases hxz : x = z j
      · rw [ite_eq_left hxz]
        exact hmem (o i) (o j) (ho i hi) (ho j hj)
      · rw [ite_eq_right hxz]
        exact hmem (z i) x (hz i hi) hx
  · intro p q hp hq he
    obtain ⟨a, ha, x, _hx, rfl⟩ := mem_indexedSum.mp hp
    obtain ⟨b, hb, y, _hy, rfl⟩ := mem_indexedSum.mp hq
    rcases hcover a ha with hai | haj
    · subst a
      rcases hcover b hb with hbi | hbj
      · subst b
        rw [hTi, hTi] at he
        have h := congrArg (fun f => value f i) he
        rw [hleft, hleft] at h
        exact congrArg (kpair i) h
      · subst b
        rw [hTi, hTj] at he
        by_cases hyz : y = z j
        · rw [ite_eq_left hyz] at he
          have h := congrArg (fun f => value f j) he
          rw [hright, hright] at h
          exact (hne j hj h).elim
        · rw [ite_eq_right hyz] at he
          have h := congrArg (fun f => value f j) he
          rw [hright, hright] at h
          exact (hyz h.symm).elim
    · subst a
      rcases hcover b hb with hbi | hbj
      · subst b
        rw [hTj, hTi] at he
        by_cases hxz : x = z j
        · rw [ite_eq_left hxz] at he
          have h := congrArg (fun f => value f j) he
          rw [hright, hright] at h
          exact (hne j hj h.symm).elim
        · rw [ite_eq_right hxz] at he
          have h := congrArg (fun f => value f j) he
          rw [hright, hright] at h
          exact (hxz h).elim
      · subst b
        rw [hTj, hTj] at he
        by_cases hxz : x = z j
        · by_cases hyz : y = z j
          · exact congrArg (kpair j) (hxz.trans hyz.symm)
          · rw [ite_eq_left hxz, ite_eq_right hyz] at he
            have h := congrArg (fun f => value f i) he
            rw [hleft, hleft] at h
            exact (hne i hi h.symm).elim
        · by_cases hyz : y = z j
          · rw [ite_eq_right hxz, ite_eq_left hyz] at he
            have h := congrArg (fun f => value f i) he
            rw [hleft, hleft] at h
            exact (hne i hi h).elim
          · rw [ite_eq_right hxz, ite_eq_right hyz] at he
            have h := congrArg (fun f => value f j) he
            rw [hright, hright] at h
            exact congrArg (kpair j) h

/-- **Source:** Jech, Chapter 5, equation (5.17), p.53.
**Statement:** If the two-element set injects into every fibre, the indexed sum injects into the indexed product.
**Proof:** Select two distinct markers per fibre and use the checked tuple encoding, with separate empty, singleton, and two-index boundary cases.
**Formalization:** Covers arbitrary index sets, finite or infinite, and arbitrary set fibres; all selections and injections are internal graphs.
**Axiom note:** The simultaneous selection of the fibre markers uses the explicit AC premise. -/
theorem indexedSum_le_product (hAC : AxiomOfChoice V) {I F : V}
    (htwo : ∀ i, i ∈ˢ I → CardinalLE (vnat 2) (value F i)) :
    CardinalLE (indexedSum I F) (indexedProduct I F) := by
  classical
  obtain ⟨B, _, hB⟩ := choose_fibre_injections hAC
    (F := graph I (fun _ => vnat 2)) (G := F) (by
      intro i hi
      rw [value_graph_on I _ hi]
      exact htwo i hi)
  have hinj : ∀ i, i ∈ˢ I → IsInjectionFrom (value B i) (vnat 2) (value F i) := by
    intro i hi
    have h := hB i hi
    rwa [value_graph_on I _ hi] at h
  let z := fun i => value (value B i) empty
  let o := fun i => value (value B i) (vsucc empty)
  have hz : ∀ i, i ∈ˢ I → z i ∈ˢ value F i := fun i hi =>
    function_value_mem (hinj i hi).1 (mem_two_iff.mpr (Or.inl rfl))
  have ho : ∀ i, i ∈ˢ I → o i ∈ˢ value F i := fun i hi =>
    function_value_mem (hinj i hi).1 (mem_two_iff.mpr (Or.inr rfl))
  have hne : ∀ i, i ∈ˢ I → z i ≠ o i := by
    intro i hi he
    have h := (hinj i hi).value_injective (mem_two_iff.mpr (Or.inl rfl))
      (mem_two_iff.mpr (Or.inr rfl)) he
    exact vsucc_ne_empty empty h.symm
  by_cases hI : ∃ i, i ∈ˢ I
  · obtain ⟨i, hi⟩ := hI
    by_cases hJ : ∃ j, j ∈ˢ I ∧ j ≠ i
    · obtain ⟨j, hj, hji⟩ := hJ
      by_cases hK : ∃ k, k ∈ˢ I ∧ k ≠ i ∧ k ≠ j
      · obtain ⟨k, hk, hki, hkj⟩ := hK
        exact sum_le_product_three z o hz ho hne
          (third_of_three hi hj hk (Ne.symm hji) (Ne.symm hki) (Ne.symm hkj))
      · have hcover : ∀ k, k ∈ˢ I → k = i ∨ k = j := by
          intro k hk
          by_cases hki : k = i
          · exact Or.inl hki
          · apply Or.inr
            apply Classical.byContradiction
            intro hkj
            exact hK ⟨k, hk, hki, hkj⟩
        exact sum_le_product_two hi hj (Ne.symm hji) hcover z o hz ho hne
    · have hsingle : ∀ j, j ∈ˢ I → j = i := by
        intro j hj
        apply Classical.byContradiction
        intro hji
        exact hJ ⟨j, hj, hji⟩
      let T := fun p => graph I (fun _ => pairSecond p)
      refine ⟨graph (indexedSum I F) T, graph_isInjectionFrom ?_ ?_⟩
      · intro p hp
        obtain ⟨j, hj, x, hx, rfl⟩ := mem_indexedSum.mp hp
        have hji := hsingle j hj
        subst j
        apply graph_mem_indexedProduct
        intro k hk
        have hki := hsingle k hk
        subst k
        simpa only [pairSecond_kpair] using hx
      · intro p q hp hq he
        obtain ⟨j, hj, x, _hx, rfl⟩ := mem_indexedSum.mp hp
        obtain ⟨k, hk, y, _hy, rfl⟩ := mem_indexedSum.mp hq
        have hji := hsingle j hj
        have hki := hsingle k hk
        subst j
        subst k
        have h := congrArg (fun f => value f i) he
        change value (graph I _) i = value (graph I _) i at h
        rw [value_graph_on I _ hi, value_graph_on I _ hi,
          pairSecond_kpair, pairSecond_kpair] at h
        exact congrArg (kpair i) h
  · have hempty : indexedSum I F = empty := by
      apply eq_empty
      intro p hp
      obtain ⟨i, hi, _⟩ := mem_indexedSum.mp hp
      exact hI ⟨i, hi⟩
    rw [hempty]
    exact cardinalLE_of_subset (empty_subset _)

/-- **Source:** Jech, Chapter 5, cardinal form of equation (5.17), p.53.
**Statement:** The normalized indexed cardinal sum is at most the normalized indexed product when every factor is at least two.
**Proof:** Take cardinal representatives of the proved sum-to-product injection.
**Formalization:** The resulting inequality is inclusion of actual cardinal ordinals. -/
theorem indexedCardinalSum_le_product (hAC : AxiomOfChoice V) {I F : V}
    (htwo : ∀ i, i ∈ˢ I → CardinalLE (vnat 2) (value F i)) :
    indexedCardinalSum hAC I F ⊆ˢ indexedCardinalProduct hAC I F :=
  (cardinality_le_iff hAC).mpr (indexedSum_le_product hAC htwo)

end Jech.Chapter05
