import Jech.Chapter11.BorelSchedules

/-!
# Universal Borel sets at every positive countable rank

## The successor and limit constructions

We can now complete the transfinite construction. The first stage is
the explicit universal open set. At a successor stage, reuse the
preceding universal set at every row and accept a pair whenever one
row avoids that set. At a limit stage, fix the positive increasing
cofinal rank sequence constructed above and choose one earlier
universal set for each of its ranks. The same row-union formula
then gives a universal set at the limit.

The induction has a strict earlier-rank hypothesis. In the limit
case, only the countably many sets needed by the chosen cofinal
sequence are selected. There is no selection of a universal set for
every countable ordinal simultaneously. The choice used is exactly
the chapter's Countable Choice assumption.

<details class="proof" markdown="1">
<summary>Proof of Lemma 11.2</summary>

Induct on the positive countable ordinal $\alpha$. At one, use the
universal open set. If $\alpha=\beta+1>1$, the induction hypothesis
supplies a universal $\Sigma^0_\beta$ set $U$. The constant rank
schedule and constant family with value $U$ satisfy the universal
union theorem, which yields exactly formula (11.6).

If $\alpha$ is a nonzero limit, take the fixed positive increasing
cofinal sequence $(\alpha_n)$. The induction hypothesis supplies a
universal set at each rank $\alpha_n<\alpha$. All these sets are
members of the power set of Baire square, so Countable Choice
selects an actual sequence of them. The universal union theorem,
including its proved finite-padding step, yields formula (11.7)
and its full universal property.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, equation (11.6), p.141.
**Definition:** The successor universal set repeats one earlier universal set at every row.
**Rationale:** Every predecessor-rank Pi component can be represented by avoiding the same universal Sigma set.
**Formalization:** The repeated family is an actual constant omega graph. -/
noncomputable def universalSuccessorSet (U : V) : V :=
  universalRowUnion (graph omega (fun _ => U))

/-- **Source:** Jech, exact successor formula (11.6), p.141.
**Statement:** A pair belongs to the successor construction exactly when some
decoded parameter row avoids the given earlier universal set.
**Proof:** Evaluate the constant universal-set family in the row-union membership formula.
**Formalization:** Retains both Baire carrier bounds and the actual decoded row. -/
theorem kpair_mem_universalSuccessorSet {U x y : V} :
    kpair x y ∈ˢ universalSuccessorSet U ↔
      x ∈ˢ (baireSpace : V) ∧ y ∈ˢ (baireSpace : V) ∧
        ∃ n, n ∈ˢ (omega : V) ∧ ¬ kpair x (baireRow y n) ∈ˢ U := by
  unfold universalSuccessorSet
  rw [kpair_mem_universalRowUnion]
  constructor
  · rintro ⟨hx, hy, n, hn, hnot⟩
    rw [value_graph_on _ _ hn] at hnot
    exact ⟨hx, hy, n, hn, hnot⟩
  · rintro ⟨hx, hy, n, hn, hnot⟩
    refine ⟨hx, hy, n, hn, ?_⟩
    rw [value_graph_on _ _ hn]
    exact hnot

/-- **Source:** Jech, successor step of Lemma 11.2 and equation (11.6), p.141.
**Statement:** A universal set at any positive ordinal rank b produces an
actual universal set at b+1 by the displayed successor construction.
**Proof:** Apply the universal-union theorem to the constant rank schedule
and the constant family repeating the given universal set.
**Formalization:** The construction is the precise source formula, not merely an existence implication.
**Axiom note:** The only selection premise is explicit CountableChoice. -/
theorem universalBorelSigma_successor (hCC : CountableChoice V) {b U : V}
    (hb : IsOrdinal b) (hbn : b ≠ empty)
    (hU : IsUniversalBorelSigma baireTopology baireSpace b U) :
    IsUniversalBorelSigma baireTopology baireSpace (vsucc b) (universalSuccessorSet U) := by
  have hone : vsucc b ≠ vsucc empty := by
    intro he
    apply hbn
    have hu := congrArg sUnion he
    simpa only [hb.union_succ, ordinal_empty.union_succ] using hu
  apply universalRowUnion_isUniversal hCC hb.succ (vsucc_ne_empty b) hone
    (constantBorelRanks_schedule hb hbn)
  intro n hn
  rw [constantBorelRanks, value_graph_on _ _ hn, value_graph_on _ _ hn]
  exact hU

/-- **Source:** Jech, limit step of Lemma 11.2 and equation (11.7), p.141.
**Statement:** At a positive countable limit, earlier universal sets yield
an actual increasing cofinal rank sequence, a selected family of universal
sets at those ranks, and a universal row union at the limit.
**Proof:** Use the fixed positive cofinal schedule, choose the required
universal subsets from the power set of Baire square, and apply the padded union theorem.
**Formalization:** Returns the actual rank graph and set-family graph with all
their properties, so the literal limit construction can be inspected.
**Axiom note:** The bounded family selection uses CountableChoice, not full Choice or Dependent Choice. -/
theorem universalBorelSigma_limit_construction (hCC : CountableChoice V) {a : V}
    (ha : IsLimitOrdinal a) (han : a ≠ empty) (hsmall : a ∈ˢ cardinalSuccessor (omega : V))
    (hprevious : ∀ b, b ∈ˢ a → b ≠ empty →
      ∃ U, IsUniversalBorelSigma baireTopology baireSpace b U) :
    ∃ R U, IsIncreasingCofinalSequence R omega a ∧ IsBorelRankSchedule a R ∧
      IsFunctionFrom U omega (power (prod baireSpace baireSpace)) ∧
      (∀ n, n ∈ˢ (omega : V) →
        IsUniversalBorelSigma baireTopology baireSpace (value R n) (value U n)) ∧
      IsUniversalBorelSigma baireTopology baireSpace a (universalRowUnion U) := by
  obtain ⟨R, hinc, hR⟩ := countableLimit_borelRankSchedule ha han hsmall
  obtain ⟨U, hUfun, hU⟩ := hCC.select (power (prod baireSpace baireSpace))
    (fun n W => IsUniversalBorelSigma baireTopology baireSpace (value R n) W) (by
      intro n hn
      obtain ⟨hr, hrn⟩ := mem_positivePredecessors.mp (function_value_mem hR.1 hn)
      obtain ⟨W, hW⟩ := hprevious _ hr hrn
      exact ⟨W, borelSigma_subset
        (productTopology_isTopology baire_isTopology baire_isTopology) (ha.1.mem hr) W hW.1, hW⟩)
  exact ⟨R, U, hinc, hR, hUfun, hU,
    universalRowUnion_isUniversal hCC ha.1 han (ha.2 empty ordinal_empty) hR hU⟩

/-- **Source:** Jech, Lemma 11.2, pp.140–141.
**Statement:** Every positive countable ordinal has an actual universal
Sigma-level subset of Baire square whose sections represent every set at that level.
**Proof:** Transfinite induction uses the explicit open universal set,
the successor formula, and the fully scheduled limit construction.
**Formalization:** The countability bound is membership in the previously
constructed omega one, and every parameter and product set is internal.
**Axiom note:** The sole extra set-selection hypothesis is CountableChoice. -/
theorem lemma_11_2 (hCC : CountableChoice V) {a : V}
    (hsmall : a ∈ˢ cardinalSuccessor (omega : V)) (han : a ≠ empty) :
    ∃ U, IsUniversalBorelSigma baireTopology baireSpace a U := by
  classical
  have hall : ∀ b : V, IsOrdinal b → b ∈ˢ cardinalSuccessor (omega : V) → b ≠ empty →
      ∃ U, IsUniversalBorelSigma baireTopology baireSpace b U := by
    apply ordinal_induction
    intro b hb ih hbsmall hbn
    by_cases hone : b = vsucc empty
    · rw [hone]
      exact universalBorelSigma_one
    by_cases hlim : IsLimitOrdinal b
    · obtain ⟨_, U, _, _, _, _, hU⟩ := universalBorelSigma_limit_construction hCC hlim hbn hbsmall
        (fun c hcb hcn => ih c hcb
          ((cardinalSuccessor_isCardinal (omega : V)).ordinal.transitive _ _ hbsmall hcb) hcn)
      exact ⟨universalRowUnion U, hU⟩
    · have hc : IsOrdinal (sUnion b) := ordinal_union (fun _ hx => hb.mem hx)
      have hs : b = vsucc (sUnion b) := by
        rcases hb.eq_union_or_succ_union with he | he
        · exact (hlim (hb.limit_iff_union_eq.mpr he.symm)).elim
        · exact he
      have hcn : sUnion b ≠ empty := fun hz => hone (hs.trans (congrArg vsucc hz))
      have hcb : sUnion b ∈ˢ b := Eq.mp
        (congrArg (fun z => sUnion b ∈ˢ z) hs.symm) (self_mem_vsucc (sUnion b))
      obtain ⟨U, hU⟩ := ih (sUnion b) hcb
        ((cardinalSuccessor_isCardinal (omega : V)).ordinal.transitive _ _ hbsmall hcb) hcn
      refine ⟨universalSuccessorSet U, ?_⟩
      rw [hs]
      exact universalBorelSigma_successor hCC hc hcn hU
  exact hall a ((cardinalSuccessor_isCardinal (omega : V)).ordinal.mem hsmall) hsmall han

/-!
## Corollary 11.3 — the hierarchy does not collapse

For each positive countable rank, take the diagonal section of the
universal set just constructed. It has the stated Sigma rank because
the diagonal map is continuous. It cannot have the corresponding Pi
rank: otherwise its complement would be one of the universal
sections, and the section's own parameter would contradict its
membership condition.

Complementing this witness also gives a Pi set outside the Sigma
level. Since every Pi set of rank $\alpha$ belongs to Sigma rank
$\alpha+1$, successive Sigma levels are different. These witnesses
are constructed in Baire space. The already discussed countable
Polish spaces behave differently: every subset there is F-sigma.

<details class="proof" markdown="1">
<summary>Proof of strictness and of the next-level distinction</summary>

Apply the proved diagonal contradiction to the universal set supplied
by Lemma 11.2. If its complement were Sigma at the same rank,
complementing again would put the original diagonal set in Pi at
that rank, which is impossible. Thus the complement is a Pi witness
outside Sigma. It belongs to the next Sigma level by the hierarchy's
opposite-level inclusion, while every old Sigma set remains in that
next level. The inclusion is therefore proper.

</details>
-/

/-- **Source:** Jech, Corollary 11.3 and equation (11.8), p.141.
**Statement:** At every positive countable ordinal rank there is a Sigma
Baire set that is not Pi at the same rank.
**Proof:** Use the constructed universal set and its diagonal section.
**Formalization:** This is the unconditional existence consequence of Lemma 11.2,
with the chapter's explicit CountableChoice premise. -/
theorem corollary_11_3 (hCC : CountableChoice V) {a : V}
    (hsmall : a ∈ˢ cardinalSuccessor (omega : V)) (han : a ≠ empty) :
    ∃ A, A ∈ˢ borelSigma baireTopology baireSpace a ∧
      ¬ A ∈ˢ borelPi baireTopology baireSpace a := by
  obtain ⟨U, hU⟩ := lemma_11_2 hCC hsmall han
  exact ⟨diagonalSection baireSpace U, universalBorelSigma_diagonal baire_isTopology
    ((cardinalSuccessor_isCardinal (omega : V)).ordinal.mem hsmall) hU⟩

/-- **Source:** Jech, hierarchy distinction after Corollary 11.3, pp.140–141.
**Statement:** Each positive countable Pi level also has a set outside the corresponding Sigma level.
**Proof:** Complement the Sigma-not-Pi witness; a Sigma classification of
that complement would put the original witness in Pi.
**Formalization:** Complements are relative to the actual Baire carrier. -/
theorem borelPi_not_sigma (hCC : CountableChoice V) {a : V}
    (hsmall : a ∈ˢ cardinalSuccessor (omega : V)) (han : a ≠ empty) :
    ∃ A, A ∈ˢ borelPi baireTopology baireSpace a ∧
      ¬ A ∈ˢ borelSigma baireTopology baireSpace a := by
  obtain ⟨D, hD, hnD⟩ := corollary_11_3 hCC hsmall han
  have ha := (cardinalSuccessor_isCardinal (omega : V)).ordinal.mem hsmall
  have hsub := mem_power.mp (borelSigma_subset baire_isTopology ha D hD)
  refine ⟨diff baireSpace D, mem_complementFamily.mpr ⟨D, hD, rfl⟩, ?_⟩
  intro hcomp
  apply hnD
  exact mem_complementFamily.mpr ⟨diff baireSpace D, hcomp,
    (relativeComplement_involution hsub).symm⟩

/-- **Source:** Jech, strictness of successive Borel levels, p.140.
**Statement:** For each positive countable rank, the Sigma level is a
proper subfamily of the next Sigma level in Baire space.
**Proof:** Use same-level monotonicity for inclusion and the Pi-not-Sigma
witness for strictness, since that Pi level embeds into the next Sigma level.
**Formalization:** States inclusion and inequality of the actual pointclass families. -/
theorem borelSigma_strict_successor (hCC : CountableChoice V) {a : V}
    (hsmall : a ∈ˢ cardinalSuccessor (omega : V)) (han : a ≠ empty) :
    borelSigma baireTopology baireSpace a ⊆ˢ borelSigma baireTopology baireSpace (vsucc a) ∧
      borelSigma baireTopology baireSpace a ≠ borelSigma baireTopology baireSpace (vsucc a) := by
  have ha := (cardinalSuccessor_isCardinal (omega : V)).ordinal.mem hsmall
  refine ⟨borelSigma_mono baire_polish ha ha.succ han
    (fun x hx => mem_vsucc.mpr (Or.inl hx)), ?_⟩
  obtain ⟨A, hA, hnot⟩ := borelPi_not_sigma hCC hsmall han
  intro he
  apply hnot
  exact he.symm ▸ borelPi_subset_sigma ha.succ (self_mem_vsucc a) han A hA

end Jech.Chapter11
