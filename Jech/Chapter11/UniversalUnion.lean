import Jech.Chapter11.BaireCoordinates
import Jech.Chapter04.BaireMetric

/-!
# Universal sets for countable unions of earlier levels

## Fitting a description to a fixed sequence of ranks

At a successor rank $\alpha=\beta+1$, all pieces of a Sigma
description can be moved into $\Pi^0_\beta$. At a limit rank, the
pieces may have different ranks below $\alpha$. We choose in advance
a positive increasing cofinal sequence $(\alpha_n)$ and use a
universal set at rank $\alpha_n$ in position $n$.

There is a small scheduling issue here. An arbitrary description
$A=\bigcup_m A_m$ need not have its $m$th piece already at rank
$\alpha_m$. We handle this without selecting a rearrangement of all
the pieces. At position $n$, take the union of those pieces among
$A_0,\ldots,A_n$ that already belong to $\Pi^0_{\alpha_n}$.
This is a finite union and therefore remains in that Pi level.
Every original piece eventually appears, because the predetermined
ranks are cofinal and increasing. The new sequence has exactly the
same union.

This argument also covers successor ranks by using a constant rank
sequence. The formal schedule condition says precisely what both
cases provide: any earlier positive rank is reached at arbitrarily
late natural positions.

<details class="proof" markdown="1">
<summary>Proof that finite padding preserves the union</summary>

Every padded piece is a union of original pieces, so its points lie
in the original union. Conversely, suppose a point belongs to
$A_m$, whose Pi rank is some $\beta<\alpha$. Choose a schedule
position $n\ge m$ with $\beta\le\alpha_n$. Monotonicity of the
hierarchy places $A_m$ in $\Pi^0_{\alpha_n}$, so it is included
in the padded piece at $n$. No simultaneous choice of these
positions is needed: this verifies membership one point at a time.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, rank scheduling in equations (11.6)–(11.7), p.141.
**Definition:** A schedule is a natural sequence of positive ranks below a,
reaching any earlier positive rank at arbitrarily late natural positions.
**Rationale:** Constant successor schedules and increasing cofinal limit
schedules both allow an arbitrary countable lower-rank description to be padded.
**Formalization:** The schedule is an actual graph and all rank/index bounds are explicit. -/
def IsBorelRankSchedule (a R : V) : Prop :=
  IsFunctionFrom R omega (positivePredecessors a) ∧
    ∀ b, b ∈ˢ a → b ≠ empty → ∀ m, m ∈ˢ (omega : V) →
      ∃ n, n ∈ˢ (omega : V) ∧ m ∈ˢ vsucc n ∧ b ⊆ˢ value R n

/-- **Source:** Jech, padding lower-rank pieces in the limit proof of Lemma 11.2, p.141.
**Definition:** At a fixed rank b, take the union of the first n+1 pieces
whose Pi rank is already at most b.
**Rationale:** Finite union preserves the Pi level while eventually capturing every original piece.
**Formalization:** Separation of the finite internal ordinal and Replacement form the actual family. -/
noncomputable def borelFinitePart (T X b F n : V) : V :=
  sUnion (image (value F) (sep (vsucc n) (fun m => value F m ∈ˢ borelPi T X b)))

/-- **Source:** Jech, the finite padding underlying (11.7), p.141.
**Statement:** A padded piece contains exactly the points of an accepted early component.
**Proof:** Expand the union, image, and separated index set.
**Formalization:** Acceptance includes the actual Pi-level membership test. -/
theorem mem_borelFinitePart {T X b F n x : V} :
    x ∈ˢ borelFinitePart T X b F n ↔
      ∃ m, m ∈ˢ vsucc n ∧ value F m ∈ˢ borelPi T X b ∧ x ∈ˢ value F m := by
  constructor
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hB
    exact ⟨m, (mem_sep.mp hm).1, (mem_sep.mp hm).2, hxB⟩
  · rintro ⟨m, hm, hlevel, hx⟩
    exact mem_sUnion.mpr ⟨value F m, mem_image.mpr ⟨m, mem_sep.mpr ⟨hm, hlevel⟩, rfl⟩, hx⟩

/-- **Source:** Jech, fixed-rank finite padding in Lemma 11.2, p.141.
**Statement:** A padded finite union belongs to its prescribed positive Pi level.
**Proof:** Its index set is a subset of a finite natural ordinal; apply finite Pi-union closure.
**Formalization:** Includes the empty accepted family, whose union is empty.
**Axiom note:** Uses the previously proved closure theorem with its explicit CountableChoice premise. -/
theorem borelFinitePart_mem_pi (hCC : CountableChoice V) {T X b F n : V}
    (hP : IsPolishSpace T X) (hb : IsOrdinal b) (hbn : b ≠ empty)
    (hn : n ∈ˢ (omega : V)) : borelFinitePart T X b F n ∈ˢ borelPi T X b := by
  apply borelPi_finite_union hCC hP hb hbn
    (finiteSet_image (finiteSet_subset (natural_finiteSet (vsucc_mem_omega hn)) sep_subset) _)
  intro B hB
  obtain ⟨m, hm, rfl⟩ := mem_image.mp hB
  exact (mem_sep.mp hm).2

/-- **Source:** Jech, scheduled descriptions used in (11.6)–(11.7), p.141.
**Definition:** The actual natural sequence of padded pieces at the scheduled ranks.
**Rationale:** Its nth component will be represented by the nth earlier universal set.
**Formalization:** A graph on the internal omega. -/
noncomputable def borelFiniteParts (T X R F : V) : V :=
  graph omega (fun n => borelFinitePart T X (value R n) F n)

/-- **Source:** Jech, evaluation of the padded description, p.141.
**Statement:** The nth value is the finite part at the nth scheduled rank.
**Proof:** Evaluate the graph on its natural domain.
**Formalization:** Preserves the exact internal index. -/
theorem value_borelFiniteParts {T X R F n : V} (hn : n ∈ˢ (omega : V)) :
    value (borelFiniteParts T X R F) n = borelFinitePart T X (value R n) F n :=
  value_graph_on _ _ hn

/-- **Source:** Jech, rank control of the padded sequence in (11.7), p.141.
**Statement:** Every padded component has its prescribed positive Pi rank.
**Proof:** The schedule supplies a positive ordinal rank and finite padding preserves it.
**Formalization:** The claim is about values of the actual sequence graph. -/
theorem borelFiniteParts_rank (hCC : CountableChoice V) {T X a R F n : V}
    (hP : IsPolishSpace T X) (ha : IsOrdinal a) (hR : IsBorelRankSchedule a R)
    (hn : n ∈ˢ (omega : V)) :
    value (borelFiniteParts T X R F) n ∈ˢ borelPi T X (value R n) := by
  obtain ⟨hr, hrn⟩ := mem_positivePredecessors.mp (function_value_mem hR.1 hn)
  rw [value_borelFiniteParts hn]
  exact borelFinitePart_mem_pi hCC hP (ha.mem hr) hrn hn

/-- **Source:** Jech, completeness of the fixed-rank schedule in (11.7), p.141.
**Statement:** Padding a countable lower-Pi description along a rank schedule preserves its union.
**Proof:** One inclusion retains original components; for the other, move a
component to a sufficiently late rank and use Pi-level monotonicity.
**Formalization:** No sequence of chosen scheduling indices is required. -/
theorem borelFiniteParts_cover {T X a R F : V} (hP : IsPolishSpace T X)
    (ha : IsOrdinal a) (hR : IsBorelRankSchedule a R)
    (hF : IsFunctionFrom F omega (lowerBorelPi T X a)) :
    sUnion (ran (borelFiniteParts T X R F)) = sUnion (ran F) := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨n, hnD, hxn⟩ := (mem_sequenceSup (graph_isFunction omega
      (fun n => borelFinitePart T X (value R n) F n))).mp hx
    have hn : n ∈ˢ (omega : V) := by simpa only [dom_graph] using hnD
    rw [value_graph_on _ _ hn] at hxn
    obtain ⟨m, hm, _, hxm⟩ := mem_borelFinitePart.mp hxn
    have hmω := ordinal_omega.transitive _ _ (vsucc_mem_omega hn) hm
    exact (mem_sequenceSup hF.1).mpr ⟨m, hF.2.1.symm ▸ hmω, hxm⟩
  · intro hx
    obtain ⟨m, hmD, hxm⟩ := (mem_sequenceSup hF.1).mp hx
    have hm := hF.2.1 ▸ hmD
    obtain ⟨b, hba, hbn, hmb⟩ := mem_lowerBorelPi.mp (function_value_mem hF hm)
    obtain ⟨n, hn, hmn, hbr⟩ := hR.2 b hba hbn m hm
    have hr := (mem_positivePredecessors.mp (function_value_mem hR.1 hn)).1
    have hmr := borelPi_mono hP (ha.mem hba) (ha.mem hr) hbn hbr _ hmb
    apply (mem_sequenceSup (graph_isFunction omega
      (fun n => borelFinitePart T X (value R n) F n))).mpr
    refine ⟨n, by simpa only [dom_graph] using hn, ?_⟩
    rw [value_graph_on _ _ hn]
    exact mem_borelFinitePart.mpr ⟨m, hmn, hmr, hxm⟩

/-!
## Combining the earlier universal sets

Let $U_n$ be universal at the scheduled Sigma rank $\alpha_n$.
The new set is

$$W=\{(x,y):\text{for some }n,\ (x,y_{(n)})\notin U_n\}.$$

Each condition is the continuous inverse image of a Pi set of rank
$\alpha_n<\alpha$. Their countable union therefore has Sigma
rank $\alpha$. To represent a given Sigma set, first pad its
description as above. The complement of each padded piece has the
appropriate Sigma rank and so has a parameter in $U_n$. Countable
Choice selects this sequence of parameters, and the fixed Baire
coding map combines them into one parameter for $W$.

<details class="proof" markdown="1">
<summary>Proof of the universal union construction</summary>

The inverse-image calculation identifies membership in $W$ with
the displayed existential condition. At a chosen combined parameter,
its nth row codes the complement of the nth padded piece. Failure
to belong to $U_n$ is thus exactly membership in that piece.
Taking the union over n gives the original set, by the padding
equality. The parameter selection is bounded by Baire space, so the
only simultaneous choice used is the stated Countable Choice principle.

</details>
-/

/-- **Source:** Jech, equations (11.6)–(11.7), p.141.
**Definition:** Union the row pullbacks of the complements of an earlier universal-set family.
**Rationale:** Every independent row contributes one earlier Pi component.
**Formalization:** Complements are relative to the actual Baire square, and the union is an actual natural graph's range union. -/
noncomputable def universalRowUnion (U : V) : V :=
  sUnion (ran (graph omega (fun n => inverseImage (bairePairRowMap n)
    (diff (prod baireSpace baireSpace) (value U n)))))

/-- **Source:** Jech, exact formulas (11.6)–(11.7), p.141.
**Statement:** A Baire pair belongs to the constructed union exactly when
some decoded row avoids its corresponding earlier universal set.
**Proof:** Expand the range union, row preimage, and relative complement.
**Formalization:** Keeps the Baire carrier bounds on both coordinates. -/
theorem kpair_mem_universalRowUnion {U x y : V} :
    kpair x y ∈ˢ universalRowUnion U ↔
      x ∈ˢ (baireSpace : V) ∧ y ∈ˢ (baireSpace : V) ∧
        ∃ n, n ∈ˢ (omega : V) ∧ ¬ kpair x (baireRow y n) ∈ˢ value U n := by
  constructor
  · intro hp
    obtain ⟨n, hnD, hpn⟩ := (mem_sequenceSup (graph_isFunction omega
      (fun n => inverseImage (bairePairRowMap n)
        (diff (prod baireSpace baireSpace) (value U n))))).mp hp
    have hn : n ∈ˢ (omega : V) := by simpa only [dom_graph] using hnD
    rw [value_graph_on _ _ hn] at hpn
    obtain ⟨hx, hy, hpU⟩ := (kpair_mem_bairePairRow_preimage hn).mp hpn
    exact ⟨hx, hy, n, hn, (mem_diff.mp hpU).2⟩
  · rintro ⟨hx, hy, n, hn, hpU⟩
    apply (mem_sequenceSup (graph_isFunction omega
      (fun n => inverseImage (bairePairRowMap n)
        (diff (prod baireSpace baireSpace) (value U n))))).mpr
    refine ⟨n, by simpa only [dom_graph] using hn, ?_⟩
    rw [value_graph_on _ _ hn]
    exact (kpair_mem_bairePairRow_preimage hn).mpr ⟨hx, hy,
      mem_diff.mpr ⟨kpair_mem_prod.mpr ⟨hx, baireRow_mem hy hn⟩, hpU⟩⟩

/-- **Source:** Jech, rank calculation for (11.6)–(11.7), p.141.
**Statement:** A family of Sigma sets at the scheduled ranks yields a
Sigma set at the new rank by the universal row-union formula.
**Proof:** Each complemented row pullback has an earlier positive Pi rank;
the defining countable-union clause gives the new Sigma rank.
**Formalization:** The classification alone requires neither universality nor CountableChoice. -/
theorem universalRowUnion_sigma {a R U : V} (ha : IsOrdinal a) (han : a ≠ empty)
    (hone : a ≠ vsucc empty) (hR : IsBorelRankSchedule a R)
    (hU : ∀ n, n ∈ˢ (omega : V) → value U n ∈ˢ borelSigma
      (productTopology baireTopology baireSpace baireTopology baireSpace)
      (prod baireSpace baireSpace) (value R n)) :
    universalRowUnion U ∈ˢ borelSigma
      (productTopology baireTopology baireSpace baireTopology baireSpace)
      (prod baireSpace baireSpace) a := by
  let H := graph omega (fun n => inverseImage (bairePairRowMap n)
    (diff (prod baireSpace baireSpace) (value U n)))
  have hH : IsFunctionFrom H omega (lowerBorelPi
      (productTopology baireTopology baireSpace baireTopology baireSpace)
      (prod baireSpace baireSpace) a) := by
    apply graph_isFunctionFrom
    intro n hn
    obtain ⟨hr, hrn⟩ := mem_positivePredecessors.mp (function_value_mem hR.1 hn)
    refine mem_lowerBorelPi.mpr ⟨value R n, hr, hrn, ?_⟩
    exact continuous_borelPi_preimage (bairePairRowMap_continuous hn) (ha.mem hr)
      (mem_complementFamily.mpr ⟨value U n, hU n hn, rfl⟩)
  rw [borelSigma_equation ha han hone]
  refine mem_countableUnions.mpr ⟨?_, H, hH, rfl⟩
  exact union_subset_iff.mpr (fun B hB => mem_power.mp
    (lowerBorelPi_subset _ _ _ B (hH.2.2 B hB)))

/-- **Source:** Jech, the successor and limit induction in Lemma 11.2, p.141.
**Statement:** Earlier universal sets along a rank schedule combine into
an actual universal set at the new positive rank above one.
**Proof:** Pad each lower-Pi description, select parameters for the complements,
combine them into one Baire point, and compute the resulting section.
**Formalization:** Both the product set and every representing parameter are constructed.
**Axiom note:** Only the explicit CountableChoice premise selects countably many parameters. -/
theorem universalRowUnion_isUniversal (hCC : CountableChoice V) {a R U : V}
    (ha : IsOrdinal a) (han : a ≠ empty) (hone : a ≠ vsucc empty)
    (hR : IsBorelRankSchedule a R)
    (hU : ∀ n, n ∈ˢ (omega : V) →
      IsUniversalBorelSigma baireTopology baireSpace (value R n) (value U n)) :
    IsUniversalBorelSigma baireTopology baireSpace a (universalRowUnion U) := by
  classical
  refine ⟨universalRowUnion_sigma ha han hone hR (fun n hn => (hU n hn).1), ?_⟩
  intro A hA
  rw [borelSigma_equation ha han hone] at hA
  obtain ⟨_, F, hF, hAF⟩ := mem_countableUnions.mp hA
  let C := borelFiniteParts baireTopology baireSpace R F
  have hC : ∀ n, n ∈ˢ (omega : V) → value C n ∈ˢ borelPi baireTopology baireSpace (value R n) :=
    fun n hn => borelFiniteParts_rank hCC baire_polish ha hR hn
  have hAC : A = sUnion (ran C) := hAF.trans (borelFiniteParts_cover baire_polish ha hR hF).symm
  obtain ⟨Y, hY, hcodes⟩ := hCC.select baireSpace
    (fun n y => diff baireSpace (value C n) = horizontalSection baireSpace (value U n) y) (by
      intro n hn
      have hr := (mem_positivePredecessors.mp (function_value_mem hR.1 hn)).1
      exact (hU n hn).2 _ (borelPi_complement baire_isTopology (ha.mem hr) (hC n hn)))
  refine ⟨baireCodeRows Y, baireCodeRows_mem hY, ?_⟩
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨n, hnD, hxn⟩ := (mem_sequenceSup (graph_isFunction omega
      (fun n => borelFinitePart baireTopology baireSpace (value R n) F n))).mp (hAC ▸ hx)
    have hn : n ∈ˢ (omega : V) := by simpa only [dom_graph] using hnD
    have hxN := mem_power.mp (borelPi_subset _ _ _ _ (hC n hn)) x hxn
    refine mem_horizontalSection.mpr ⟨hxN, kpair_mem_universalRowUnion.mpr
      ⟨hxN, baireCodeRows_mem hY, n, hn, ?_⟩⟩
    rw [baireRow_code hY]
    intro hpair
    have hc : x ∈ˢ diff baireSpace (value C n) := (hcodes n hn).symm ▸
      mem_horizontalSection.mpr ⟨hxN, hpair⟩
    exact (mem_diff.mp hc).2 hxn
  · intro hx
    obtain ⟨hxN, hp⟩ := mem_horizontalSection.mp hx
    obtain ⟨_, _, n, hn, hnot⟩ := kpair_mem_universalRowUnion.mp hp
    rw [baireRow_code hY] at hnot
    have hxn : x ∈ˢ value C n := by
      apply Classical.byContradiction
      intro hxnot
      have hc : x ∈ˢ horizontalSection baireSpace (value U n) (value Y n) :=
        (hcodes n hn) ▸ mem_diff.mpr ⟨hxN, hxnot⟩
      exact hnot (mem_horizontalSection.mp hc).2
    rw [hAC]
    exact (mem_sequenceSup (graph_isFunction omega
      (fun n => borelFinitePart baireTopology baireSpace (value R n) F n))).mpr
      ⟨n, by simpa only [dom_graph] using hn, hxn⟩

end Jech.Chapter11
