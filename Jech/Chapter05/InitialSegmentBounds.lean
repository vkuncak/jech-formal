import Jech.Chapter05.FiniteLeast
import Jech.Chapter05.UnionBounds

/-!
# A linear order bounded by its initial segments

## Exercise 5.3: how large can the whole order be?

**Statement.** Assume AC. Let $(P,<)$ be a linear order and let
$\kappa$ be a cardinal. If every strict initial segment
$\{x\in P:x<p\}$ has cardinality less than $\kappa$, then
$|P|\le\kappa$.

The initial segments may have different sizes, and the order need
not be a well-order. The point is that a subset of size $\kappa$
cannot be bounded strictly above: otherwise one initial segment
would already contain that many points. Such a subset must therefore
be cofinal in the non-strict sense.

Adding its endpoint to an initial segment of size less than
$\kappa$ gives a set of size at most $\kappa$. If $\kappa$ is
infinite, the union of at most $\kappa$ such sets still has size
at most $\kappa$. For finite $\kappa$, use instead the greatest
point of a finite cofinal subset. This treats finite cardinals
without applying an infinite-cardinal product formula to them.

<details class="proof" markdown="1">
<summary>Solution to Exercise 5.3</summary>

Cardinal comparability either gives the conclusion immediately or
supplies a subset $Q\subseteq P$ of size $\kappa$. If a point
$p\in P$ is above every member of $Q$, then $Q$ injects into the
strict initial segment at $p$, contradicting its smaller size.
Thus for each $p\in P$ there is $q\in Q$ with $p\le q$.

Let $J_q=\{p\in P:p<q\}\cup\{q\}$. To bound $J_q$, enumerate
its strict part by a cardinal $\mu<\kappa$ and assign the extra
endpoint to the new position $\mu$. This gives an injection into
$\mu+1\subseteq\kappa$. The sets $J_q$ cover $P$. For infinite
$\kappa$, apply the union bound already proved in this chapter.

If $\kappa$ is finite, so is $Q$. An empty $Q$ forces $P$ to be
empty by cofinality. Otherwise a finite linearly ordered set has
a greatest member $q_0$. Cofinality then puts all of $P$ in
$J_{q_0}$, and its bound gives the conclusion.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, finite-endpoint step in Exercise 5.3, p.59.
**Statement:** Adjoining one point to a set that injects into an ordinal
gives a set that injects into its ordinal successor.
**Proof:** Reserve the newly adjoined ordinal position for that point
and use the old injection on every other input.
**Formalization:** The map is an actual internal graph, including when
the adjoined point was already a member of the original set. -/
theorem cardinalLE_adjoin_ordinal {A k : V} (hk : IsOrdinal k)
    (hA : CardinalLE A k) (a : V) : CardinalLE (binUnion A (sing a)) (vsucc k) := by
  classical
  obtain ⟨f, hf⟩ := hA
  let F : V → V := fun x => if x = a then k else value f x
  have hin : ∀ x, x ∈ˢ binUnion A (sing a) → x ≠ a → x ∈ˢ A := by
    intro x hx hxa
    rcases mem_binUnion.mp hx with hx | hx
    · exact hx
    · exact (hxa (mem_sing.mp hx)).elim
  refine ⟨graph (binUnion A (sing a)) F, graph_isInjectionFrom ?_ ?_⟩
  · intro x hx
    by_cases hxa : x = a
    · exact mem_vsucc.mpr (Or.inr (by simp [F, hxa]))
    · have h := function_value_mem hf.1 (hin x hx hxa)
      simpa only [F, ite_eq_right hxa] using mem_vsucc.mpr (Or.inl h)
  · intro x y hx hy he
    by_cases hxa : x = a
    · by_cases hya : y = a
      · exact hxa.trans hya.symm
      · have hyv := function_value_mem hf.1 (hin y hy hya)
        have he' : k = value f y := by simpa only [F, ite_eq_left hxa, ite_eq_right hya] using he
        exact (hk.not_mem_self (he'.symm ▸ hyv)).elim
    · by_cases hya : y = a
      · have hxv := function_value_mem hf.1 (hin x hx hxa)
        have he' : value f x = k := by simpa only [F, ite_eq_right hxa, ite_eq_left hya] using he
        exact (hk.not_mem_self (he' ▸ hxv)).elim
      · apply hf.value_injective (hin x hx hxa) (hin y hy hya)
        simpa only [F, ite_eq_right hxa, ite_eq_right hya] using he

/-- **Source:** Jech, Chapter 5, closed initial segments in Exercise 5.3, p.59.
**Statement:** If a set has size less than a cardinal, adjoining one point
has size at most that cardinal.
**Proof:** Use its smaller cardinal representative, the preceding
successor injection, and successor inclusion in the larger ordinal.
**Formalization:** Valid for zero, finite and infinite cardinal bounds. -/
theorem adjoin_cardinalLE_of_lt (hAC : AxiomOfChoice V) {A k : V}
    (hk : IsCardinal k) (hsmall : CardinalLT A k) (a : V) :
    CardinalLE (binUnion A (sing a)) k := by
  have hm := cardinality_isCardinal hAC A
  have hmk : cardinality hAC A ∈ˢ k := by
    have h := (cardinality_lt_iff hAC).mpr hsmall
    rwa [cardinality_of_cardinal hAC hk] at h
  exact (cardinalLE_adjoin_ordinal hm.1 (cardinality_equinumerous hAC A).cardinalLE a).trans
    (cardinalLE_of_subset (hk.1.succ_subset_iff.mpr hmk))

private theorem reverse_linear {r : V → V → Prop} {P : V}
    (hr : IsLinearOrderOn r P) : IsLinearOrderOn (fun x y => r y x) P := by
  refine ⟨⟨hr.irrefl, ?_⟩, ?_⟩
  · intro x y z hx hy hz hxy hyz
    exact hr.trans hz hy hx hyz hxy
  · intro x y hx hy
    rcases hr.trichotomy hy hx with h | he | h
    · exact Or.inl h
    · exact Or.inr (Or.inl he.symm)
    · exact Or.inr (Or.inr h)

/-- **Source:** Jech, Chapter 5, Exercise 5.3, p.59.
**Statement:** A linear order whose every strict initial segment has size
less than a cardinal k has total size at most k, assuming AC.
**Proof:** A k-sized subset is cofinal. For infinite k apply the union bound
to its closed initial segments; for finite k use its greatest member.
**Formalization:** The conclusion is an internal injection. The proof includes
finite and zero cardinals, and does not assume the given order is well-founded.
**Axiom note:** Cardinal comparability and the infinite union bound use the explicit AC premise. -/
theorem exercise_5_3 (hAC : AxiomOfChoice V) {r : V → V → Prop} {P k : V}
    (hr : IsLinearOrderOn r P) (hk : IsCardinal k)
    (hsmall : ∀ p, p ∈ˢ P → CardinalLT (initialSegment r P p) k) :
    CardinalLE P k := by
  classical
  rcases cardinalLE_total hAC P k with hPk | hkP
  · exact hPk
  obtain ⟨f, hf⟩ := hkP
  let Q := ran f
  have hQP : Q ⊆ˢ P := hf.1.2.2
  have hkQ : EquinumerousSets k Q := ⟨f, hf.toRange⟩
  have hcofinal : ∀ p, p ∈ˢ P → ∃ q, q ∈ˢ Q ∧ (p = q ∨ r p q) := by
    intro p hp
    apply Classical.byContradiction
    intro hnone
    have hQseg : Q ⊆ˢ initialSegment r P p := by
      intro q hq
      refine mem_initialSegment.mpr ⟨hQP q hq, ?_⟩
      rcases hr.trichotomy hp (hQP q hq) with h | he | h
      · exact (hnone ⟨q, hq, Or.inr h⟩).elim
      · exact (hnone ⟨q, hq, Or.inl he⟩).elim
      · exact h
    exact (cardinalLT_iff.mp (hsmall p hp)).2
      (hkQ.cardinalLE.trans (cardinalLE_of_subset hQseg))
  let J : V → V := fun q => binUnion (initialSegment r P q) (sing q)
  have hJbound : ∀ q, q ∈ˢ Q → CardinalLE (J q) k :=
    fun q hq => adjoin_cardinalLE_of_lt hAC hk (hsmall q (hQP q hq)) q
  by_cases hkfinite : k ∈ˢ (omega : V)
  · have hQfinite : FiniteSet Q := by
      apply (finiteSet_iff_cardinality_mem_omega hAC).mpr
      rw [cardinality_eq_of_cardinal hAC hk hkQ.symm]
      exact hkfinite
    by_cases hQempty : Q = empty
    · have hPempty : P = empty := eq_empty (by
        intro p hp
        obtain ⟨q, hq, _⟩ := hcofinal p hp
        exact not_mem_empty q (hQempty ▸ hq))
      rw [hPempty]
      exact cardinalLE_of_subset (empty_subset k)
    obtain ⟨q₀, hq₀, hgreatest⟩ :=
      finite_subset_has_least (reverse_linear hr) hQfinite hQP
        (nonempty_iff_ne_empty.mpr hQempty)
    have hPJ : P ⊆ˢ J q₀ := by
      intro p hp
      obtain ⟨q, hq, hpq⟩ := hcofinal p hp
      have hqmax := hgreatest q hq
      rcases hpq with rfl | hpq
      · rcases hqmax with he | h
        · exact mem_binUnion.mpr (Or.inr (mem_sing.mpr he))
        · exact mem_binUnion.mpr (Or.inl (mem_initialSegment.mpr ⟨hp, h⟩))
      · apply mem_binUnion.mpr
        apply Or.inl
        apply mem_initialSegment.mpr
        refine ⟨hp, ?_⟩
        rcases hqmax with he | h
        · exact he ▸ hpq
        · exact hr.trans hp (hQP q hq) (hQP q₀ hq₀) hpq h
    exact (cardinalLE_of_subset hPJ).trans (hJbound q₀ hq₀)
  · have hωk : (omega : V) ⊆ˢ k := by
      rcases ordinal_omega.trichotomy hk.1 with h | he | h
      · exact hk.1.subset_of_mem h
      · exact he ▸ Subset.refl _
      · exact (hkfinite h).elim
    let S := image J Q
    have hSk : CardinalLE S k := by
      have hSQ : CardinalLE S Q := (cardinality_le_iff hAC).mp (cardinality_image_le hAC Q J)
      exact hSQ.trans hkQ.symm.cardinalLE
    have hSunion : CardinalLE (sUnion S) k :=
      union_cardinalLE_infinite hAC hk hωk hSk (by
        intro X hX
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hX
        exact hJbound q hq)
    apply (cardinalLE_of_subset ?_).trans hSunion
    intro p hp
    obtain ⟨q, hq, hpq⟩ := hcofinal p hp
    refine mem_sUnion.mpr ⟨J q, mem_image.mpr ⟨q, hq, rfl⟩, ?_⟩
    rcases hpq with he | h
    · exact mem_binUnion.mpr (Or.inr (mem_sing.mpr he))
    · exact mem_binUnion.mpr (Or.inl (mem_initialSegment.mpr ⟨hp, h⟩))

end Jech.Chapter05
