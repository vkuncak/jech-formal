import Jech.Chapter11.UniversalBorel
import Jech.Chapter11.BorelStrictPolish
import Jech.Chapter11.ProductMaps

/-!
# Universal Borel sets with distinct point and parameter spaces

A countable basis of a Polish space can be listed by a natural sequence
with the empty set reserved at zero. A Baire parameter specifies a union
of members of this list. At later ranks, the row coding uses only the
parameter, leaving the arbitrary point space fixed. The same ordinal
rank schedule controls which complemented predecessor sets are combined.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Lemma 11.2 and the arbitrary Polish-space extension, pp. 140–141.
**Definition:** An internal Sigma set in a product is universal when its sections enumerate the Sigma sets of the point space.
**Rationale:** The parameters may belong to a different carrier from the points.
**Formalization:** Both topologies, the product set, and each section are actual sets. -/
def IsUniversalBorelSigmaWith (T X S Y a U : V) : Prop :=
  U ∈ˢ borelSigma (productTopology T X S Y) (prod X Y) a ∧
    ∀ A, A ∈ˢ borelSigma T X a → ∃ y, y ∈ˢ Y ∧ A = horizontalSection X U y

private noncomputable def basisListValue (q n : V) : V := by
  classical
  exact if n = empty then empty else if sUnion n ∈ˢ ran q then value (Jech.Chapter01.inverse q) (sUnion n) else empty

private theorem basisList (T X : V) (hT : IsTopologyOn T X) (hcount : IsSecondCountable T X) :
    ∃ G, IsFunctionFrom G omega T ∧ value G empty = empty ∧
      ∀ A, A ∈ˢ T → ∀ x, x ∈ˢ A → ∃ n, n ∈ˢ (omega : V) ∧ x ∈ˢ value G n ∧ value G n ⊆ˢ A := by
  classical
  obtain ⟨B, hB, hBc⟩ := hcount
  obtain ⟨q, hq⟩ := hBc.cardinalLE
  let G := graph omega (basisListValue q)
  have hG : IsFunctionFrom G omega T := by
    apply graph_isFunctionFrom
    intro n _
    unfold basisListValue
    split
    · exact hT.empty_mem
    · split
      · rename_i hm
        exact hB.1 _ (function_value_mem (inverse_isBijectionFrom hq.toRange).1 hm)
      · exact hT.empty_mem
  refine ⟨G, hG, ?_, ?_⟩
  · rw [show value G empty = basisListValue q empty from value_graph_on _ _ empty_mem_omega,
      basisListValue, ite_eq_left rfl]
  · intro A hA x hx
    obtain ⟨U, hUB, hxU, hUA⟩ := hB.2.2 A hA x hx
    have hn := function_value_mem hq.1 hUB
    let n := value q U
    refine ⟨vsucc n, vsucc_mem_omega hn, ?_⟩
    have hr : n ∈ˢ ran q := mem_ran.mpr ⟨U, pair_value_mem hq.1.1 (hq.1.2.1.symm ▸ hUB)⟩
    have he : value G (vsucc n) = U := by
      rw [show value G (vsucc n) = basisListValue q (vsucc n) from value_graph_on _ _ (vsucc_mem_omega hn),
        basisListValue, ite_eq_right (vsucc_ne_empty n), (ordinal_natural hn).union_succ, ite_eq_left hr]
      exact bijection_inverse_value hq.toRange hUB
    exact ⟨he.symm ▸ hxU, he.symm ▸ hUA⟩

private noncomputable def mixedUniversalOpen (X G : V) : V :=
  sep (prod X baireSpace) (fun p => ∃ n, n ∈ˢ (omega : V) ∧ pairFirst p ∈ˢ value G (value (pairSecond p) n))

private theorem kpair_mem_mixedUniversalOpen {X G x y : V} : kpair x y ∈ˢ mixedUniversalOpen X G ↔
    x ∈ˢ X ∧ y ∈ˢ (baireSpace : V) ∧ ∃ n, n ∈ˢ (omega : V) ∧ x ∈ˢ value G (value y n) := by
  rw [mixedUniversalOpen, mem_sep, kpair_mem_prod, pairFirst_kpair, pairSecond_kpair]
  exact and_assoc

private theorem mixedUniversalOpen_open {T X G : V} (hT : IsTopologyOn T X)
    (hG : IsFunctionFrom G omega T) :
    mixedUniversalOpen X G ∈ˢ productTopology T X baireTopology baireSpace := by
  refine mem_productTopology.mpr ⟨sep_subset, ?_⟩
  intro p hp
  obtain ⟨hpN, n, hn, hpn⟩ := mem_sep.mp hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hpN
  rw [pairFirst_kpair, pairSecond_kpair] at hpn
  have hyn := function_value_mem (mem_baireSpace.mp hy) hn
  let B := observationCell baireSpace value n (value y n)
  refine ⟨value G (value y n), B, function_value_mem hG hyn,
    baire_coordinate_open hn hyn, kpair_mem_prod.mpr ⟨hpn, mem_observationCell.mpr ⟨hy, rfl⟩⟩, ?_⟩
  intro q hq
  obtain ⟨z, hz, w, hw, rfl⟩ := mem_prod.mp hq
  obtain ⟨hwN, hwn⟩ := mem_observationCell.mp hw
  exact kpair_mem_mixedUniversalOpen.mpr ⟨hT.open_subset (function_value_mem hG hyn) z hz,
    hwN, n, hn, hwn.symm ▸ hz⟩

private theorem mixedUniversalOpen_section {T X G A : V} (hT : IsTopologyOn T X)
    (hzero : value G empty = empty)
    (hB : ∀ x, x ∈ˢ A → ∃ n, n ∈ˢ (omega : V) ∧ x ∈ˢ value G n ∧ value G n ⊆ˢ A)
    (hA : A ∈ˢ T) : A = horizontalSection X (mixedUniversalOpen X G) (openSetCode G A) := by
  classical
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn, hxG, hsub⟩ := hB x hx
    have hxX := hT.open_subset hA x hx
    refine mem_horizontalSection.mpr ⟨hxX, kpair_mem_mixedUniversalOpen.mpr
      ⟨hxX, openSetCode_mem G A, n, hn, ?_⟩⟩
    rw [openSetCode, value_graph_on _ _ hn, ite_eq_left hsub]
    exact hxG
  · intro hx
    obtain ⟨_, _, n, hn, hxG⟩ := kpair_mem_mixedUniversalOpen.mp (mem_horizontalSection.mp hx).2
    rw [openSetCode, value_graph_on _ _ hn] at hxG
    by_cases hsub : value G n ⊆ˢ A
    · rw [ite_eq_left hsub] at hxG
      exact hsub x hxG
    · rw [ite_eq_right hsub, hzero] at hxG
      exact (not_mem_empty x hxG).elim

private theorem mixedUniversal_one {T X : V} (hP : IsPolishSpace T X) :
    ∃ U, IsUniversalBorelSigmaWith T X baireTopology baireSpace (vsucc empty) U := by
  obtain ⟨G, hG, hzero, hB⟩ := basisList T X hP.1 (polish_secondCountable hP)
  refine ⟨mixedUniversalOpen X G, ?_, ?_⟩
  · rw [borelSigma_one]
    exact mixedUniversalOpen_open hP.1 hG
  · intro A hA
    rw [borelSigma_one] at hA
    exact ⟨openSetCode G A, openSetCode_mem G A, mixedUniversalOpen_section hP.1 hzero (hB A hA) hA⟩

/-- **Source:** Jech, equations (11.6)–(11.7), p.141.
**Definition:** Union the row pullbacks of the complements of an earlier universal-set family.
**Rationale:** Every independent row contributes one earlier Pi component.
**Formalization:** Complements are relative to the bounded product, and the union is an actual natural graph's range union. -/
private noncomputable def mixedRowUnion (X U : V) : V :=
  sUnion (ran (graph omega (fun n => inverseImage (parameterRowMap X n)
    (diff (prod X baireSpace) (value U n)))))

/-- **Source:** Jech, exact formulas (11.6)–(11.7), p.141.
**Statement:** A product pair belongs to the constructed union exactly when
some decoded row avoids its corresponding earlier universal set.
**Proof:** Expand the range union, row preimage, and relative complement.
**Formalization:** Retains the original point carrier and the Baire parameter carrier. -/
private theorem kpair_mem_mixedRowUnion {X U x y : V} :
    kpair x y ∈ˢ mixedRowUnion X U ↔
      x ∈ˢ X ∧ y ∈ˢ (baireSpace : V) ∧
        ∃ n, n ∈ˢ (omega : V) ∧ ¬ kpair x (baireRow y n) ∈ˢ value U n := by
  constructor
  · intro hp
    obtain ⟨n, hnD, hpn⟩ := (mem_sequenceSup (graph_isFunction omega
      (fun n => inverseImage (parameterRowMap X n)
        (diff (prod X baireSpace) (value U n))))).mp hp
    have hn : n ∈ˢ (omega : V) := by simpa only [dom_graph] using hnD
    rw [value_graph_on _ _ hn] at hpn
    obtain ⟨hx, hy, hpU⟩ := (kpair_mem_parameterRow_preimage hn).mp hpn
    exact ⟨hx, hy, n, hn, (mem_diff.mp hpU).2⟩
  · rintro ⟨hx, hy, n, hn, hpU⟩
    apply (mem_sequenceSup (graph_isFunction omega
      (fun n => inverseImage (parameterRowMap X n)
        (diff (prod X baireSpace) (value U n))))).mpr
    refine ⟨n, by simpa only [dom_graph] using hn, ?_⟩
    rw [value_graph_on _ _ hn]
    exact (kpair_mem_parameterRow_preimage hn).mpr ⟨hx, hy,
      mem_diff.mpr ⟨kpair_mem_prod.mpr ⟨hx, baireRow_mem hy hn⟩, hpU⟩⟩

/-- **Source:** Jech, rank calculation for (11.6)–(11.7), p.141.
**Statement:** A family of Sigma sets at the scheduled ranks yields a
Sigma set at the new rank by the universal row-union formula.
**Proof:** Each complemented row pullback has an earlier positive Pi rank;
the defining countable-union clause gives the new Sigma rank.
**Formalization:** The classification alone requires neither universality nor CountableChoice. -/
private theorem mixedRowUnion_sigma {T X a R U : V} (hT : IsTopologyOn T X) (ha : IsOrdinal a) (han : a ≠ empty)
    (hone : a ≠ vsucc empty) (hR : IsBorelRankSchedule a R)
    (hU : ∀ n, n ∈ˢ (omega : V) → value U n ∈ˢ borelSigma
      (productTopology T X baireTopology baireSpace)
      (prod X baireSpace) (value R n)) :
    mixedRowUnion X U ∈ˢ borelSigma
      (productTopology T X baireTopology baireSpace)
      (prod X baireSpace) a := by
  let H := graph omega (fun n => inverseImage (parameterRowMap X n)
    (diff (prod X baireSpace) (value U n)))
  have hH : IsFunctionFrom H omega (lowerBorelPi
      (productTopology T X baireTopology baireSpace)
      (prod X baireSpace) a) := by
    apply graph_isFunctionFrom
    intro n hn
    obtain ⟨hr, hrn⟩ := mem_positivePredecessors.mp (function_value_mem hR.1 hn)
    refine mem_lowerBorelPi.mpr ⟨value R n, hr, hrn, ?_⟩
    exact continuous_borelPi_preimage (parameterRowMap_continuous hT hn) (ha.mem hr)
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
private theorem mixedRowUnion_isUniversal (hCC : CountableChoice V) {T X a R U : V}
    (hP : IsPolishSpace T X)
    (ha : IsOrdinal a) (han : a ≠ empty) (hone : a ≠ vsucc empty)
    (hR : IsBorelRankSchedule a R)
    (hU : ∀ n, n ∈ˢ (omega : V) →
      IsUniversalBorelSigmaWith T X baireTopology baireSpace (value R n) (value U n)) :
    IsUniversalBorelSigmaWith T X baireTopology baireSpace a (mixedRowUnion X U) := by
  classical
  refine ⟨mixedRowUnion_sigma hP.1 ha han hone hR (fun n hn => (hU n hn).1), ?_⟩
  intro A hA
  rw [borelSigma_equation ha han hone] at hA
  obtain ⟨_, F, hF, hAF⟩ := mem_countableUnions.mp hA
  let C := borelFiniteParts T X R F
  have hC : ∀ n, n ∈ˢ (omega : V) → value C n ∈ˢ borelPi T X (value R n) :=
    fun n hn => borelFiniteParts_rank hCC hP ha hR hn
  have hAC : A = sUnion (ran C) := hAF.trans (borelFiniteParts_cover hP ha hR hF).symm
  obtain ⟨Y, hY, hcodes⟩ := hCC.select baireSpace
    (fun n y => diff X (value C n) = horizontalSection X (value U n) y) (by
      intro n hn
      have hr := (mem_positivePredecessors.mp (function_value_mem hR.1 hn)).1
      exact (hU n hn).2 _ (borelPi_complement hP.1 (ha.mem hr) (hC n hn)))
  refine ⟨baireCodeRows Y, baireCodeRows_mem hY, ?_⟩
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨n, hnD, hxn⟩ := (mem_sequenceSup (graph_isFunction omega
      (fun n => borelFinitePart T X (value R n) F n))).mp (hAC ▸ hx)
    have hn : n ∈ˢ (omega : V) := by simpa only [dom_graph] using hnD
    have hxN := mem_power.mp (borelPi_subset _ _ _ _ (hC n hn)) x hxn
    refine mem_horizontalSection.mpr ⟨hxN, kpair_mem_mixedRowUnion.mpr
      ⟨hxN, baireCodeRows_mem hY, n, hn, ?_⟩⟩
    rw [baireRow_code hY]
    intro hpair
    have hc : x ∈ˢ diff X (value C n) := (hcodes n hn).symm ▸
      mem_horizontalSection.mpr ⟨hxN, hpair⟩
    exact (mem_diff.mp hc).2 hxn
  · intro hx
    obtain ⟨hxN, hp⟩ := mem_horizontalSection.mp hx
    obtain ⟨_, _, n, hn, hnot⟩ := kpair_mem_mixedRowUnion.mp hp
    rw [baireRow_code hY] at hnot
    have hxn : x ∈ˢ value C n := by
      apply Classical.byContradiction
      intro hxnot
      have hc : x ∈ˢ horizontalSection X (value U n) (value Y n) :=
        (hcodes n hn) ▸ mem_diff.mpr ⟨hxN, hxnot⟩
      exact hnot (mem_horizontalSection.mp hc).2
    rw [hAC]
    exact (mem_sequenceSup (graph_isFunction omega
      (fun n => borelFinitePart T X (value R n) F n))).mpr
      ⟨n, by simpa only [dom_graph] using hn, hxn⟩


/-- **Source:** Jech, Lemma 11.2 and its arbitrary Polish-space extension, pp. 140–141.
**Statement:** Every positive countable Sigma level on a Polish space admits a universal set with Baire parameters.
**Proof:** Begin with a countable open basis and perform the rank-scheduled row union at successor and limit stages.
**Formalization:** The arbitrary point carrier is preserved by each row substitution.
**Axiom note:** CountableChoice supplies predecessor sets and parameter rows at countable stages. -/
theorem polish_universalBorelSigma_baire (hCC : CountableChoice V) {T X a : V}
    (hP : IsPolishSpace T X)
    (hsmall : a ∈ˢ cardinalSuccessor (omega : V)) (han : a ≠ empty) :
    ∃ U, IsUniversalBorelSigmaWith T X baireTopology baireSpace a U := by
  classical
  have hall : ∀ b : V, IsOrdinal b → b ∈ˢ cardinalSuccessor (omega : V) → b ≠ empty →
      ∃ U, IsUniversalBorelSigmaWith T X baireTopology baireSpace b U := by
    apply ordinal_induction
    intro b hb ih hbsmall hbn
    by_cases hone : b = vsucc empty
    · rw [hone]
      exact mixedUniversal_one hP
    by_cases hlim : IsLimitOrdinal b
    · obtain ⟨R, _, hR⟩ := countableLimit_borelRankSchedule hlim hbn hbsmall
      obtain ⟨U, _, hU⟩ := hCC.select (power (prod X baireSpace))
        (fun n W => IsUniversalBorelSigmaWith T X baireTopology baireSpace (value R n) W) (by
          intro n hn
          obtain ⟨hr, hrn⟩ := mem_positivePredecessors.mp (function_value_mem hR.1 hn)
          obtain ⟨W, hW⟩ := ih _ hr
            ((cardinalSuccessor_isCardinal (omega : V)).ordinal.transitive _ _ hbsmall hr) hrn
          exact ⟨W, borelSigma_subset (productTopology_isTopology hP.1 baire_isTopology)
            (hb.mem hr) W hW.1, hW⟩)
      exact ⟨mixedRowUnion X U, mixedRowUnion_isUniversal hCC hP hb hbn hone hR hU⟩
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
      refine ⟨mixedRowUnion X (graph omega (fun _ => U)), ?_⟩
      rw [hs]
      apply mixedRowUnion_isUniversal hCC hP hc.succ (vsucc_ne_empty _)
        (fun he => hone (hs.trans he)) (constantBorelRanks_schedule hc hcn)
      intro n hn
      rw [constantBorelRanks, value_graph_on _ _ hn, value_graph_on _ _ hn]
      exact hU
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

end Jech.Chapter11
