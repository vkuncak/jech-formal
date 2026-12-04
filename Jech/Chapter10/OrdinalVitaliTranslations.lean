import Jech.Chapter10.OrdinalVitaliRepresentatives
import Jech.Chapter04.DyadicOrdinalRadii
import Jech.Chapter04.ClosedIntervals
import Jech.Chapter03.Dedekind

/-!
# Ordinal rational and dyadic Vitali translates

Allowed shifts are rational cuts between minus one and one. The family
of translated sets is countable, and distinct shifts give disjoint
translates of a rationally separated set. The dyadic radii give an actual
injection from omega into the allowed shifts.
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, bounded rational shifts in Exercise 10.1, p. 137.
**Definition:** An allowed shift is an ordinal rational real between minus one and one.
**Rationale:** These parameters suffice to cover the unit interval and keep every translate bounded.
**Formalization:** Separation bounds the shift carrier by the ordinal rational real image. -/
noncomputable def ordinalRationalShiftParameters : V :=
  sep ordinalRationalReals (fun q => realOrdinalNeg realOrdinalOne ⊆ˢ q ∧ q ⊆ˢ realOrdinalOne)

/-- **Source:** Jech, Chapter 10, countable translates in Exercise 10.1, p. 137.
**Statement:** The bounded ordinal rational shifts are at most countable.
**Proof:** The bounded shifts are a subset of the ordinal rational real image.
**Formalization:** Countability supplies an internal injection. -/
theorem ordinalRationalShiftParameters_countable : AtMostCountable (ordinalRationalShiftParameters : V) :=
  atMostCountable_subset ordinalRationalReals_countable sep_subset

/-- **Source:** Jech, Chapter 10, dyadic shifts in the translation-invariance argument, p. 125.
**Statement:** Each natural-indexed ordinal dyadic radius is an ordinal rational real.
**Proof:** Take the principal cut at its normalized ordinal weight.
**Formalization:** The argument is a member of internal omega. -/
theorem ordinalDyadicRadius_rational {n : V} (hn : n ∈ˢ (omega : V)) :
    dyadicOrdinalRadius n ∈ˢ ordinalRationalReals :=
  mem_image.mpr ⟨dyadicOrdinalWeight n, dyadicOrdinalWeight_mem hn, rfl⟩

/-- **Source:** Jech, Chapter 10, dyadic shifts in the translation-invariance argument, p. 125.
**Statement:** Each ordinal dyadic radius is positive.
**Proof:** Pass positivity of the ordinal weight to its principal cut.
**Formalization:** The strict comparison is proper inclusion of ordinal cuts. -/
theorem ordinalDyadicRadius_pos {n : V} (hn : n ∈ˢ (omega : V)) :
    CutLT realOrdinalZero (dyadicOrdinalRadius n) :=
  (principalCut_order_iff rationalOrdinalLT_linearOrder rationalOrdinalZero_mem
    (dyadicOrdinalWeight_mem hn)).mp (dyadicOrdinalWeight_pos hn)

/-- **Source:** Jech, Chapter 10, dyadic shifts in Exercise 10.1, p. 137.
**Statement:** Every ordinal dyadic radius belongs to the bounded rational shift carrier.
**Proof:** Each radius is a positive principal cut below one.
**Formalization:** The underlying normalized fraction belongs to the ordinal rationals. -/
theorem ordinalDyadicRadius_mem_shiftParameters {n : V} (hn : n ∈ˢ (omega : V)) :
    dyadicOrdinalRadius n ∈ˢ ordinalRationalShiftParameters := by
  have hneg := realOrdinalNeg_mono (realOrdinalZero_lt_one (V := V)).1
  rw [realOrdinalNeg_zero] at hneg
  have hone : CutLT (dyadicOrdinalRadius n) realOrdinalOne :=
    (principalCut_order_iff rationalOrdinalLT_linearOrder (dyadicOrdinalWeight_mem hn)
      rationalOrdinalOne_mem).mp (dyadicOrdinalWeight_lt_one hn)
  exact mem_sep.mpr ⟨ordinalDyadicRadius_rational hn, Subset.trans hneg (ordinalDyadicRadius_pos hn).1, hone.1⟩

/-- **Source:** Jech, Chapter 10, dyadic shifts in the translation-invariance argument, p. 125.
**Statement:** A larger finite ordinal index gives a strictly smaller ordinal dyadic radius.
**Proof:** The normalized ordinal weights strictly decrease and principal cuts preserve strict order.
**Formalization:** The proof compares internal ordinal indices and their cuts. -/
theorem ordinalDyadicRadius_strict {m n : V} (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V))
    (hmn : m ∈ˢ n) : CutLT (dyadicOrdinalRadius n) (dyadicOrdinalRadius m) :=
  (principalCut_order_iff rationalOrdinalLT_linearOrder (dyadicOrdinalWeight_mem hn)
    (dyadicOrdinalWeight_mem hm)).mp (dyadicOrdinalWeight_strict hm hn hmn)

/-- **Source:** Jech, Chapter 10, infinite bounded rational shifts for Exercise 10.1, p. 137.
**Statement:** The internal graph of ordinal dyadic radii injects omega into the bounded rational shifts.
**Proof:** Every value is allowed and strict decrease distinguishes unequal indices.
**Formalization:** The graph is separated from the product of omega and the shift carrier. -/
theorem ordinalDyadicShift_injection :
    IsInjectionFrom (boundedGraph (omega : V) ordinalRationalShiftParameters dyadicOrdinalRadius)
      omega ordinalRationalShiftParameters := by
  refine ⟨boundedGraph_isFunctionFrom (fun _ => ordinalDyadicRadius_mem_shiftParameters), ?_⟩
  intro i j z hiz hjz
  obtain ⟨hi, _, hei⟩ := kpair_mem_boundedGraph.mp hiz
  obtain ⟨hj, _, hej⟩ := kpair_mem_boundedGraph.mp hjz
  have he := hei.symm.trans hej
  rcases (ordinal_natural hi).trichotomy (ordinal_natural hj) with hij | hij | hji
  · exact ((ordinalDyadicRadius_strict hi hj hij).2 he.symm).elim
  · exact hij
  · exact ((ordinalDyadicRadius_strict hj hi hji).2 he).elim

/-- **Source:** Jech, Chapter 10, disjointness in the hint to Exercise 10.1, p.137.
**Statement:** Distinct rational translates of a rationally separated real set are disjoint.
**Proof:** A common translated point makes the difference of its representatives rational, so separation and cancellation force equal shifts.
**Formalization:** Proves literal pointwise disjointness of the actual translated sets. -/
theorem ordinalRationalTranslates_disjoint {M r s : V} (hM : IsOrdinalRationallySeparated M)
    (hMR : M ⊆ˢ realOrdinalSet) (hr : r ∈ˢ ordinalRationalReals) (hs : s ∈ˢ ordinalRationalReals)
    (hne : r ≠ s) : DisjointSets (ordinalRealTranslate r M) (ordinalRealTranslate s M) := by
  intro x hxr hxs
  obtain ⟨a, ha, hxa⟩ := mem_image.mp hxr
  obtain ⟨b, hb, hxb⟩ := mem_image.mp hxs
  have haR := hMR a ha
  have hbR := hMR b hb
  have hrR := ordinalRationalReals_subset r hr
  have hsR := ordinalRationalReals_subset s hs
  have he : realOrdinalAdd a r = realOrdinalAdd b s := hxa.symm.trans hxb
  have hd : realOrdinalSub a b = realOrdinalSub s r := by
    calc
      realOrdinalSub a b = realOrdinalSub (realOrdinalAdd a r) (realOrdinalAdd b r) := (realOrdinalSub_add_both hbR hrR).symm
      _ = realOrdinalSub (realOrdinalAdd b s) (realOrdinalAdd b r) := congrArg (fun z => realOrdinalSub z (realOrdinalAdd b r)) he
      _ = realOrdinalSub s r := by
        rw [realOrdinalAdd_comm b s, realOrdinalAdd_comm b r]
        exact realOrdinalSub_add_both hrR hbR
  have hab := hM a ha b hb (hd.symm ▸ ordinalRationalReals_sub hs hr)
  subst b
  apply hne
  apply realOrdinalAdd_right_cancel hrR hsR haR
  rwa [realOrdinalAdd_comm r a, realOrdinalAdd_comm s a]

private theorem add_mono_left {a b c : V} (hab : a ⊆ˢ b) : realOrdinalAdd c a ⊆ˢ realOrdinalAdd c b := by
  rw [realOrdinalAdd_comm c a, realOrdinalAdd_comm c b]
  exact realOrdinalAdd_mono_right hab

/-- **Source:** Jech, Chapter 10, bounded rational coverage in Exercise 10.1, p.137.
**Statement:** The difference of two unit-interval points lies between minus one and one.
**Proof:** Combine the two endpoint bounds with order reversal under negation and monotonicity of addition.
**Formalization:** All inequalities are inclusions between the actual real cuts. -/
theorem ordinalUnitDifference_bounds {x y : V} (hx : x ∈ˢ (ordinalUnitInterval : V))
    (hy : y ∈ˢ ordinalUnitInterval) : realOrdinalNeg realOrdinalOne ⊆ˢ realOrdinalSub x y ∧ realOrdinalSub x y ⊆ˢ realOrdinalOne := by
  have h : x ∈ˢ realOrdinalSet ∧ realOrdinalZero ⊆ˢ x ∧ x ⊆ˢ realOrdinalOne := mem_sep.mp hx
  have h' : y ∈ˢ realOrdinalSet ∧ realOrdinalZero ⊆ˢ y ∧ y ⊆ˢ realOrdinalOne := mem_sep.mp hy
  have hny : realOrdinalNeg y ⊆ˢ realOrdinalZero := by
    have hle := realOrdinalNeg_mono h'.2.1
    rwa [realOrdinalNeg_zero] at hle
  constructor
  · have hlo : realOrdinalAdd realOrdinalZero (realOrdinalNeg realOrdinalOne) ⊆ˢ realOrdinalAdd x (realOrdinalNeg realOrdinalOne) :=
      realOrdinalAdd_mono_right h.2.1
    rw [realOrdinalZero_add (realOrdinalNeg_mem realOrdinalOne_mem)] at hlo
    exact Subset.trans hlo (add_mono_left (realOrdinalNeg_mono h'.2.2))
  · have hhi : realOrdinalAdd realOrdinalOne (realOrdinalNeg y) ⊆ˢ realOrdinalAdd realOrdinalOne realOrdinalZero := add_mono_left hny
    rw [realOrdinalAdd_zero realOrdinalOne_mem] at hhi
    exact Subset.trans (realOrdinalAdd_mono_right h.2.2) hhi

end Jech.Chapter10
