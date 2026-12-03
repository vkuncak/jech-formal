import Jech.Chapter11.BorelHierarchy

/-!
# Every Borel set has a countable rank

## Where Countable Choice enters

The recursive levels already consist of Borel sets. To prove the
converse, collect all levels with positive countable index and show
that this collection is a sigma algebra containing the open sets.
Complementation is straightforward: the complement of a set at one
level lies at the next Sigma level. A countable union needs a common
bound on the ranks of all its terms.

There are two distinct steps. First, for each term, some countable
rank exists. **Countable Choice** supplies an actual sequence of such
ranks. Second, the union of countably many countable ordinals is
countable under the same principle. Taking its successor gives a
countable ordinal strictly above every rank in the sequence. The
cross-level inclusions then place all terms in one Pi level, and one
further union step supplies a Sigma description of their union.

This argument identifies the exact role of the assumption. We do not
replace it with full Choice, nor assume that every family of separate
rank witnesses already comes equipped with a selecting graph.

<details class="proof" markdown="1">
<summary>Proof of the countable ordinal bound</summary>

The countable ordinals are precisely the ordinals injecting into
$\omega$, hence they form the existing Hartogs successor of
$\omega$. Every value of the given sequence is therefore at most
countable. Countable Choice makes the union of its range at most
countable. That union is an ordinal, so it belongs to the same
Hartogs set. Its successor is also countable because the first
uncountable cardinal is a limit ordinal. Each original ordinal is
contained in the union and thus is strictly below that successor.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, countable ordinal indices in (11.2)–(11.3), p.140.
**Statement:** The first uncountable ordinal is a limit ordinal.
**Proof:** It is an infinite cardinal, since it contains omega.
**Formalization:** Uses the existing Hartogs cardinal successor; no new ordinal carrier is introduced. -/
theorem countableOrdinals_isLimit : IsLimitOrdinal (cardinalSuccessor (omega : V)) := by
  have hk := cardinalSuccessor_isCardinal (omega : V)
  have hω := hk.ordinal.subset_of_mem (cardinalSuccessor_gt ordinal_omega)
  exact infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hω)

/-- **Source:** Jech, the initial positive countable Borel rank, p.140.
**Statement:** Rank one is a countable ordinal.
**Proof:** It belongs to omega, which is included in its cardinal successor.
**Formalization:** The rank is the actual successor of the empty ordinal. -/
theorem one_mem_countableOrdinals : (vsucc empty : V) ∈ˢ cardinalSuccessor omega :=
  (cardinalSuccessor_isCardinal (omega : V)).ordinal.subset_of_mem
    (cardinalSuccessor_gt ordinal_omega) _ (vsucc_mem_omega empty_mem_omega)

/-- **Source:** Jech, countable rank bounds used in (11.3), p.140.
**Statement:** An internal sequence of countable ordinals has a positive
countable ordinal strictly above all its values.
**Proof:** Countable Choice makes the union of the sequence countable;
take its ordinal successor.
**Formalization:** The sequence and the bound are internal sets.
**Axiom note:** Uses exactly CountableChoice, not full Choice or dependent selection. -/
theorem countable_ordinal_sequence_bound (hCC : CountableChoice V) {F : V}
    (hF : IsFunctionFrom F omega (cardinalSuccessor omega)) :
    ∃ b, b ∈ˢ cardinalSuccessor (omega : V) ∧ b ≠ empty ∧
      ∀ n, n ∈ˢ (omega : V) → value F n ∈ˢ b := by
  let a := sUnion (ran F)
  have ha : IsOrdinal a := ordinal_union (fun c hc =>
    (cardinalSuccessor_isCardinal (omega : V)).ordinal.mem (hF.2.2 c hc))
  have hc : AtMostCountable a := countableChoice_union_sequence hCC hF.1 hF.2.1 (by
    intro n hn
    exact atMostCountable_iff_cardinalLE_omega.mpr
      (mem_hartogs_iff.mp (function_value_mem hF hn)).2)
  have haω : a ∈ˢ cardinalSuccessor (omega : V) := mem_hartogs_iff.mpr ⟨ha, hc.cardinalLE⟩
  refine ⟨vsucc a, countableOrdinals_isLimit.succ_mem haω, vsucc_ne_empty a, ?_⟩
  intro n hn
  have hnO := (mem_hartogs_iff.mp (function_value_mem hF hn)).1
  have hsub : value F n ⊆ˢ a := subset_union_of_mem
    (value_mem_ran hF.1 (hF.2.1.symm ▸ hn))
  rcases (hnO.subset_iff ha).mp hsub with he | hlt
  · exact mem_vsucc.mpr (Or.inr he)
  · exact mem_vsucc.mpr (Or.inl hlt)

/-- **Source:** Jech, the first union in equation (11.3), p.140.
**Definition:** The union of the Sigma levels at positive countable ranks.
**Rationale:** This is the candidate family of all Borel sets.
**Formalization:** An actual Replacement union indexed by the existing first uncountable ordinal. -/
noncomputable def borelSigmaUnion (T X : V) : V :=
  lowerBorelSigma T X (cardinalSuccessor omega)

/-- **Source:** Jech, the second union in equation (11.3), p.140.
**Definition:** The union of the Pi levels at positive countable ranks.
**Rationale:** Records the dual form of the same hierarchy bound.
**Formalization:** Uses the same actual countable-ordinal index set. -/
noncomputable def borelPiUnion (T X : V) : V :=
  lowerBorelPi T X (cardinalSuccessor omega)

/-- **Source:** Jech, equation (11.3), p.140.
**Statement:** Membership in the Sigma union is existence of a positive countable rank.
**Proof:** Unpack the earlier-level union at omega one.
**Formalization:** The rank witness is explicitly bounded by the Hartogs successor. -/
theorem mem_borelSigmaUnion {T X A : V} : A ∈ˢ borelSigmaUnion T X ↔
    ∃ a, a ∈ˢ cardinalSuccessor (omega : V) ∧ a ≠ empty ∧ A ∈ˢ borelSigma T X a :=
  mem_lowerBorelSigma

/-- **Source:** Jech, equation (11.3), p.140.
**Statement:** Pi-union membership means existence of a positive countable Pi rank.
**Proof:** Unpack the actual lower-level union.
**Formalization:** Does not assume a supplied least-rank function. -/
theorem mem_borelPiUnion {T X A : V} : A ∈ˢ borelPiUnion T X ↔
    ∃ a, a ∈ˢ cardinalSuccessor (omega : V) ∧ a ≠ empty ∧ A ∈ˢ borelPi T X a :=
  mem_lowerBorelPi

/-- **Source:** Jech, carrier bounds in equation (11.3), p.140.
**Statement:** The Sigma union consists of carrier subsets.
**Proof:** Each witnessing countable stage has the proved power-set bound.
**Formalization:** Works in any topology, not only a Polish one. -/
theorem borelSigmaUnion_subset {T X : V} (hT : IsTopologyOn T X) :
    borelSigmaUnion T X ⊆ˢ power X := by
  intro A hA
  obtain ⟨a, ha, _, hA⟩ := mem_borelSigmaUnion.mp hA
  exact borelSigma_subset hT ((cardinalSuccessor_isCardinal (omega : V)).ordinal.mem ha) A hA

/-- **Source:** Jech, equality of the two hierarchy unions in (11.3), p.140.
**Statement:** The positive countable Sigma and Pi unions coincide.
**Proof:** Either kind of description belongs to the opposite kind at the
next countable ordinal.
**Formalization:** This equality needs no CountableChoice premise. -/
theorem borelSigmaUnion_eq_piUnion {T X : V} (hT : IsTopologyOn T X) :
    borelSigmaUnion T X = borelPiUnion T X := by
  apply ext
  intro A
  constructor
  · intro hA
    obtain ⟨a, ha, han, hA⟩ := mem_borelSigmaUnion.mp hA
    have haO := (cardinalSuccessor_isCardinal (omega : V)).ordinal.mem ha
    exact mem_borelPiUnion.mpr ⟨vsucc a, countableOrdinals_isLimit.succ_mem ha,
      vsucc_ne_empty _, borelSigma_subset_pi hT haO.succ (self_mem_vsucc a) han A hA⟩
  · intro hA
    obtain ⟨a, ha, han, hA⟩ := mem_borelPiUnion.mp hA
    have haO := (cardinalSuccessor_isCardinal (omega : V)).ordinal.mem ha
    exact mem_borelSigmaUnion.mpr ⟨vsucc a, countableOrdinals_isLimit.succ_mem ha,
      vsucc_ne_empty _, borelPi_subset_sigma haO.succ (self_mem_vsucc a) han A hA⟩

/-- **Source:** Jech, complements in the proof of (11.3), p.140.
**Statement:** The union of the positive countable Sigma levels is complement-closed.
**Proof:** Complement at the same Pi rank, then move to the next Sigma rank.
**Formalization:** The witness rank stays countable. -/
theorem borelSigmaUnion_complement {T X A : V} (hA : A ∈ˢ borelSigmaUnion T X) :
    diff X A ∈ˢ borelSigmaUnion T X := by
  obtain ⟨a, ha, han, hA⟩ := mem_borelSigmaUnion.mp hA
  have haO := (cardinalSuccessor_isCardinal (omega : V)).ordinal.mem ha
  exact mem_borelSigmaUnion.mpr ⟨vsucc a, countableOrdinals_isLimit.succ_mem ha,
    vsucc_ne_empty _, borelPi_subset_sigma haO.succ (self_mem_vsucc a) han _
      (mem_complementFamily.mpr ⟨A, hA, rfl⟩)⟩

/-- **Source:** Jech, countable unions in the proof of (11.3), p.140.
**Statement:** Under Countable Choice the union of the countable Sigma levels
is closed under internal countable unions.
**Proof:** Select a sequence of term ranks, bound it by one countable ordinal,
move all terms into that Pi level, and take the next Sigma union.
**Formalization:** No preselected rank sequence is part of the premise.
**Axiom note:** Both simultaneous rank selection and countable rank bounding
use the explicit CountableChoice argument. -/
theorem borelSigmaUnion_countable_union (hCC : CountableChoice V) {T X F : V}
    (hT : IsTopologyOn T X) (hF : IsFunctionFrom F omega (borelSigmaUnion T X)) :
    sUnion (ran F) ∈ˢ borelSigmaUnion T X := by
  obtain ⟨G, hG, hsel⟩ := hCC.select (cardinalSuccessor (omega : V))
    (fun n a => a ≠ empty ∧ value F n ∈ˢ borelSigma T X a) (by
      intro n hn
      obtain ⟨a, ha, han, hA⟩ := mem_borelSigmaUnion.mp (function_value_mem hF hn)
      exact ⟨a, ha, han, hA⟩)
  obtain ⟨b, hb, hbn, hbound⟩ := countable_ordinal_sequence_bound hCC hG
  have hbO := (cardinalSuccessor_isCardinal (omega : V)).ordinal.mem hb
  have hone : vsucc b ≠ vsucc empty := by
    intro he
    have hu := congrArg sUnion he
    rw [hbO.union_succ, ordinal_empty.union_succ] at hu
    exact hbn hu
  have htarget : ∀ n, n ∈ˢ (omega : V) → value F n ∈ˢ lowerBorelPi T X (vsucc b) := by
    intro n hn
    refine mem_lowerBorelPi.mpr ⟨b, self_mem_vsucc b, hbn, ?_⟩
    exact borelSigma_subset_pi hT hbO (hbound n hn) (hsel n hn).1 _ (hsel n hn).2
  refine mem_borelSigmaUnion.mpr ⟨vsucc b, countableOrdinals_isLimit.succ_mem hb,
    vsucc_ne_empty _, ?_⟩
  rw [borelSigma_equation hbO.succ (vsucc_ne_empty b) hone]
  refine mem_countableUnions.mpr ⟨?_, F, ⟨hF.1, hF.2.1, ?_⟩, rfl⟩
  · intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    exact mem_power.mp (borelSigmaUnion_subset hT A (hF.2.2 A hA)) x hxA
  · intro A hA
    obtain ⟨n, hnA⟩ := mem_ran.mp hA
    have hn := hF.2.1 ▸ mem_dom.mpr ⟨A, hnA⟩
    exact (value_eq_of_pair hF.1 hnA) ▸ htarget n hn

private noncomputable def binaryUnionSequence (A B : V) : V := by
  classical
  exact graph omega (fun n => if n = empty then A else B)

private theorem binaryUnionSequence_union (A B : V) :
    sUnion (ran (binaryUnionSequence A B)) = binUnion A B := by
  classical
  unfold binaryUnionSequence
  rw [ran_graph_eq_image]
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hx
    obtain ⟨n, _, rfl⟩ := mem_image.mp hC
    by_cases hn : n = empty
    · rw [ite_eq_left hn] at hxC
      exact mem_binUnion.mpr (Or.inl hxC)
    · rw [ite_eq_right hn] at hxC
      exact mem_binUnion.mpr (Or.inr hxC)
  · intro hx
    rcases mem_binUnion.mp hx with hA | hB
    · exact mem_sUnion.mpr ⟨A, mem_image.mpr ⟨empty, empty_mem_omega,
        (ite_eq_left (t := A) (e := B) rfl).symm⟩, hA⟩
    · exact mem_sUnion.mpr ⟨B, mem_image.mpr ⟨vsucc empty, vsucc_mem_omega empty_mem_omega,
        (ite_eq_right (t := A) (e := B) (vsucc_ne_empty empty)).symm⟩, hB⟩

/-!
## Equation (11.3): the hierarchy reaches all Borel sets

We have now proved every sigma-algebra law for the union of the
countable levels. The whole carrier is open and hence has rank one.
Complements and countable unions stay in the union by the preceding
arguments; binary unions are a special case. Since this sigma algebra
contains all open sets, minimality of the Borel sigma algebra places
every Borel set inside it. The earlier induction gives the reverse
inclusion. The same equality holds for the union of Pi levels.

The proof actually works for any topology under Countable Choice.
Polishness will matter for the more precise level inclusions and for
the universal sets and regularity theorems that follow.
-/

/-- **Source:** Jech, sigma-algebra argument for equation (11.3), p.140.
**Statement:** The union of the positive countable Sigma levels is a sigma algebra.
**Proof:** Combine the carrier bound, rank-one whole set, complement closure,
and countable-union rank bound; encode a binary union by a natural sequence.
**Formalization:** Verifies every field of the existing sigma-algebra structure.
**Axiom note:** The only set-selection principle is CountableChoice. -/
theorem borelSigmaUnion_isSigmaAlgebra (hCC : CountableChoice V) {T X : V}
    (hT : IsTopologyOn T X) : IsSigmaAlgebra (borelSigmaUnion T X) X := by
  classical
  refine ⟨⟨borelSigmaUnion_subset hT, ?_, ?_, fun h => borelSigmaUnion_complement h⟩,
    fun F hF => borelSigmaUnion_countable_union hCC hT hF⟩
  · exact mem_borelSigmaUnion.mpr ⟨vsucc empty, one_mem_countableOrdinals,
      vsucc_ne_empty _, (borelSigma_one T X).symm ▸ hT.whole_mem⟩
  · intro A B hA hB
    have hF : IsFunctionFrom (binaryUnionSequence A B) omega (borelSigmaUnion T X) := by
      apply graph_isFunctionFrom
      intro n _
      by_cases hn : n = empty
      · simpa only [ite_eq_left hn] using hA
      · simpa only [ite_eq_right hn] using hB
    have h := borelSigmaUnion_countable_union hCC hT hF
    rwa [binaryUnionSequence_union] at h

/-- **Source:** Jech, first equality in equation (11.3), p.140.
**Statement:** The union of all positive countable Sigma levels is exactly
the Borel family. **Proof:** It is a sigma algebra containing the opens;
the reverse inclusion was proved level by level.
**Formalization:** An equality with Chapter 4's existing generated Borel family. -/
theorem borelSigmaUnion_eq_borel (hCC : CountableChoice V) {T X : V}
    (hT : IsTopologyOn T X) : borelSigmaUnion T X = borelSets T X := by
  apply Subset.antisymm
  · intro A hA
    obtain ⟨a, ha, _, hA⟩ := mem_borelSigmaUnion.mp hA
    exact borelSigma_borel hT ((cardinalSuccessor_isCardinal (omega : V)).ordinal.mem ha) A hA
  · apply borel_minimal (borelSigmaUnion_isSigmaAlgebra hCC hT)
    intro A hA
    exact mem_borelSigmaUnion.mpr ⟨vsucc empty, one_mem_countableOrdinals,
      vsucc_ne_empty _, (borelSigma_one T X).symm ▸ hA⟩

/-- **Source:** Jech, second equality in equation (11.3), p.140.
**Statement:** The union of all positive countable Pi levels is exactly the Borel family.
**Proof:** Compare the two hierarchy unions and apply the Sigma-union theorem.
**Formalization:** Both equalities use the same actual Borel family. -/
theorem borelPiUnion_eq_borel (hCC : CountableChoice V) {T X : V}
    (hT : IsTopologyOn T X) : borelPiUnion T X = borelSets T X := by
  rw [← borelSigmaUnion_eq_piUnion hT, borelSigmaUnion_eq_borel hCC hT]

/-- **Source:** Jech, equation (11.3), p.140.
**Statement:** A set is Borel exactly when it has a positive countable Sigma rank.
**Proof:** Rewrite membership using the equality of the hierarchy union and Borel family.
**Formalization:** The existence statement supplies an actual internal ordinal witness. -/
theorem borel_iff_countable_sigma_rank (hCC : CountableChoice V) {T X A : V}
    (hT : IsTopologyOn T X) : IsBorel T X A ↔
      ∃ a, a ∈ˢ cardinalSuccessor (omega : V) ∧ a ≠ empty ∧ A ∈ˢ borelSigma T X a := by
  rw [← mem_borelSigmaUnion, borelSigmaUnion_eq_borel hCC hT]
  rfl

end Jech.Chapter11
