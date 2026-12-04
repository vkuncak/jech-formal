import Jech.Chapter04.DyadicOrdinalRadiiBridge
import Jech.Chapter04.IntegerOrdinalScaling

/-!
# The graph of natural numerals in the real field

At a natural ordinal, the graph records the cut of the corresponding
rational with denominator one. Comparison between these cuts is exactly
membership between the natural ordinals. This follows directly by
comparing the cross products with an arbitrary reduced fraction.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem integerScale_one {a : V} (ha : a ∈ˢ integerSet) :
    integerOrdinalMul a (sumLeft (vsucc empty)) = a := by
  have h1 := vsucc_mem_omega (empty_mem_omega (V := V))
  have h := integerOrdinalParts_mul_nat ha h1
  exact integerOrdinalParts_injective (integerOrdinalMul_mem ha (sumLeft_mem h1)) ha
    (h.1.trans (ordinalMul_one_left (ordinal_natural (integerOrdinalParts_mem ha).1)))
    (h.2.trans (ordinalMul_one_left (ordinal_natural (integerOrdinalParts_mem ha).2)))

private theorem integerScale_nat {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    integerOrdinalMul (sumLeft a) (sumLeft b) = sumLeft (ordinalMul b a) := by
  have h := integerOrdinalParts_mul_nat (sumLeft_mem ha) hb
  apply integerOrdinalParts_injective (integerOrdinalMul_mem (sumLeft_mem ha) (sumLeft_mem hb))
    (sumLeft_mem (ordinalMul_mem_omega hb ha))
  · exact h.1.trans (by rw [(integerOrdinalParts_left a).1, (integerOrdinalParts_left (ordinalMul b a)).1])
  · exact h.2.trans (by rw [(integerOrdinalParts_left a).2, ordinalMul_zero,
      (integerOrdinalParts_left (ordinalMul b a)).2])

private theorem intLT_nat {a b : V} : IntegerOrdinalLT (sumLeft a) (sumLeft b) ↔ a ∈ˢ b := by
  simp only [IntegerOrdinalLT, (integerOrdinalParts_left a).1, (integerOrdinalParts_left a).2,
    (integerOrdinalParts_left b).1, (integerOrdinalParts_left b).2, ordinalAdd_zero]

/-- **Source:** Jech, Chapter 4, natural order in the rational field, pp. 37–39.
**Statement:** Rational numerals preserve and reflect strict comparison of natural ordinals.
**Proof:** The two denominators are one, so cross multiplication reduces to
comparison of nonnegative integer codes and then to ordinal membership.
**Formalization:** No external natural or rational values enter the comparison. -/
theorem rationalOrdinalNat_order_iff {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    RationalOrdinalLT (rationalOrdinalNat a) (rationalOrdinalNat b) ↔ a ∈ˢ b := by
  unfold RationalOrdinalLT rationalOrdinalNat
  rw [pairFirst_kpair, pairFirst_kpair, pairSecond_kpair, pairSecond_kpair,
    integerScale_one (sumLeft_mem ha), integerScale_one (sumLeft_mem hb), intLT_nat]

private theorem rationalBelow_nat {a b n : V} (ha : a ∈ˢ integerSet)
    (hb : b ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) :
    RationalOrdinalLT (kpair a b) (rationalOrdinalNat n) ↔
      IntegerOrdinalLT a (sumLeft (ordinalMul b n)) := by
  unfold RationalOrdinalLT rationalOrdinalNat
  rw [pairFirst_kpair, pairFirst_kpair, pairSecond_kpair, pairSecond_kpair,
    integerScale_one ha, integerScale_nat hn hb]

private theorem realOrdinalNat_lt_of_mem {n m : V} (hn : n ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V))
    (hnm : n ∈ˢ m) : RealLT (realOrdinalNat n) (realOrdinalNat m) := by
  have hsub : realOrdinalNat n ⊆ˢ realOrdinalNat m := by
    intro p hp
    obtain ⟨hp, hlt⟩ := mem_principalCut.mp hp
    obtain ⟨a, _, b, _, rfl⟩ := mem_prod.mp (mem_sep.mp hp).1
    obtain ⟨ha, hb, hbne, _⟩ := kpair_mem_rationalOrdinalSet.mp hp
    have h₁ := (rationalBelow_nat ha hb hn).mp hlt
    have h₂ := ordinalMul_strictMono (ordinal_natural hb) hbne (ordinal_natural hm) hnm
    have hc := integerOrdinalLT_linearOrder.trans ha
      (sumLeft_mem (ordinalMul_mem_omega hb hn)) (sumLeft_mem (ordinalMul_mem_omega hb hm))
      h₁ (intLT_nat.mpr h₂)
    exact mem_principalCut.mpr ⟨hp, (rationalBelow_nat ha hb hm).mpr hc⟩
  refine ⟨hsub, ?_⟩
  intro he
  have hmem : rationalOrdinalNat n ∈ˢ realOrdinalNat m :=
    mem_principalCut.mpr ⟨rationalOrdinalNat_mem hn, (rationalOrdinalNat_order_iff hn hm).mpr hnm⟩
  rw [← he] at hmem
  exact (ordinal_natural hn).not_mem_self
    ((rationalOrdinalNat_order_iff hn hn).mp (mem_principalCut.mp hmem).2)

/-- **Source:** Jech, Chapter 4, natural order in the real field, pp. 37–39.
**Statement:** The principal rational cuts of the natural numerals are strictly
ordered exactly as their indices.
**Proof:** A fraction below the smaller numeral is below the larger one
because its positive denominator preserves the cross-product inequality.
The smaller numeral itself separates the cuts. Ordinal trichotomy gives reflection.
**Formalization:** The proof compares the actual cuts and finite ordinals. -/
theorem realOrdinalNat_order_iff {n m : V} (hn : n ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V)) :
    RealLT (realOrdinalNat n) (realOrdinalNat m) ↔ n ∈ˢ m := by
  refine ⟨?_, realOrdinalNat_lt_of_mem hn hm⟩
  intro h
  rcases (ordinal_natural hn).trichotomy (ordinal_natural hm) with hnm | he | hmn
  · exact hnm
  · exact (h.2 (congrArg realOrdinalNat he)).elim
  · exact (h.2 (Subset.antisymm h.1 (realOrdinalNat_lt_of_mem hm hn hmn).1)).elim

/-- **Source:** Jech, Chapter 4, natural embedding into the real field, pp. 37–39.
**Statement:** Two natural ordinals with equal real numeral cuts are equal.
**Proof:** Either strict index comparison would separate the two cuts.
**Formalization:** This is injectivity of the internal embedding assignment. -/
theorem realOrdinalNat_injective {n m : V} (hn : n ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V))
    (he : realOrdinalNat n = realOrdinalNat m) : n = m := by
  rcases (ordinal_natural hn).trichotomy (ordinal_natural hm) with hnm | heq | hmn
  · exact ((realOrdinalNat_lt_of_mem hn hm hnm).2 he).elim
  · exact heq
  · exact ((realOrdinalNat_lt_of_mem hm hn hmn).2 he.symm).elim

/-- **Source:** Jech, Chapter 4, natural embedding into the real field, pp. 37–39.
**Definition:** Record the principal rational cut of each natural ordinal as
an ordered pair in a single graph.
**Rationale:** A set graph gives an actual injection witness.
**Formalization:** Replacement uses the internal omega as its domain. -/
noncomputable def realOrdinalNatGraph : V := graph omega realOrdinalNat

/-- **Source:** Jech, Chapter 4, natural embedding into the real field, pp. 37–39.
**Statement:** The graph maps omega injectively into the image of the numeral cuts.
**Proof:** An equal output identifies the two ordinal indices.
**Formalization:** The domain and image are internal sets, with no scalar comparison bridge needed. -/
theorem realOrdinalNatGraph_isInjectionFrom_image :
    IsInjectionFrom (realOrdinalNatGraph : V) omega (image realOrdinalNat omega) :=
  graph_isInjectionFrom (fun _ hn => mem_image.mpr ⟨_, hn, rfl⟩)
    (fun _ _ hn hm => realOrdinalNat_injective hn hm)

/-- **Source:** Jech, Chapter 4, natural embedding into the real field, pp. 37–39.
**Statement:** The same graph maps omega injectively into the original real carrier.
**Proof:** Each numeral cut lies in that carrier, and equality of outputs
still identifies the ordinal indices.
**Formalization:** Membership in the original real carrier uses the principal-cut comparison. -/
theorem realOrdinalNatGraph_isInjectionFrom :
    IsInjectionFrom (realOrdinalNatGraph : V) omega realSet :=
  graph_isInjectionFrom (fun _ hn => realOrdinalNat_mem hn)
    (fun _ _ hn hm => realOrdinalNat_injective hn hm)

/-- **Source:** Jech, Chapter 4, natural embedding into the real field, pp. 37–39.
**Statement:** The numeral graph evaluates to the appropriate principal cut at each natural ordinal.
**Proof:** Evaluate the construction at an index in its exact domain.
**Formalization:** The evaluation is on the actual function graph. -/
theorem realOrdinalNatGraph_value {n : V} (hn : n ∈ˢ (omega : V)) :
    value realOrdinalNatGraph n = realOrdinalNat n :=
  value_graph_on _ _ hn

/-- **Source:** Jech, Chapter 4, natural embedding into the real field, pp. 37–39.
**Statement:** Evaluating the numeral graph at a successor adds the real unit
to its value at the preceding ordinal.
**Proof:** Read the two graph values and apply the successor identity for their cuts.
**Formalization:** The successor is the internal ordinal operation. -/
theorem realOrdinalNatGraph_succ {n : V} (hn : n ∈ˢ (omega : V)) :
    value realOrdinalNatGraph (vsucc n) = realAdd (value realOrdinalNatGraph n) realOne := by
  rw [realOrdinalNatGraph_value (vsucc_mem_omega hn), realOrdinalNatGraph_value hn,
    realOrdinalNat_succ hn]

end Jech.Chapter04
