import Jech.Chapter04.BaireUnaryTopology
import Jech.Chapter04.DyadicCylinderWeights
import Jech.Chapter04.DyadicOrdinalRadiiBridge
import Jech.Chapter04.ExtendedOrdinalNonnegativeBridge
import Jech.Chapter04.OrdinalNonnegativeSeries
import Jech.Chapter04.RationalOrdinalPrincipalCuts
import Jech.Chapter04.UnitInterval
import Jech.Chapter04.RealOrdinalMetric

/-!
# The binary expansion map

Send the binary sequence $f$ to the real number

$$B(f)=\sum_{i<\omega}\frac{f(i)}{2^{i+1}}.$$

The ordinal dyadic cuts give the weights. If $L_n$ is the sum of
the first $n$ terms, the remaining terms can add at most $2^{-n}$.
The bounds $L_n\le B(f)\le L_n+2^{-n}$ give an interval attached
to each finite prefix and, at length zero, place the value in $[0,1]$.

<details class="proof" markdown="1">
<summary>Proof of the remainder bound</summary>

A term is either zero or the weight at the next length. Twice that
weight is the preceding weight. Consequently adding the next term
and replacing the remaining budget by the next weight cannot increase
the sum-plus-budget bound. Inductively every longer partial sum lies
below the bound at length $n$. Earlier partial sums are below the
$n$-th partial sum by nonnegativity. The supremum of all partial sums
therefore lies in the asserted interval.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

local notation "R" => (realOrdinalSet : V)
local notation "zR" => (realOrdinalZero : V)

private theorem cylinderCut_mem {n : V} (hn : n ∈ˢ (omega : V)) : dyadicCylinderCut n ∈ˢ R :=
  rationalOrdinalReal_mem (dyadicCylinderWeight_mem hn)

private theorem cylinderCut_zero : dyadicCylinderCut (empty : V) = realOrdinalOne := by
  unfold dyadicCylinderCut realOrdinalOne rationalOrdinalReal
  rw [dyadicCylinderWeight_zero]
  rfl

private theorem cylinderCut_double {n : V} (hn : n ∈ˢ (omega : V)) :
    realOrdinalAdd (dyadicCylinderCut (vsucc n)) (dyadicCylinderCut (vsucc n)) = dyadicCylinderCut n := by
  change realOrdinalAdd (rationalOrdinalReal _) (rationalOrdinalReal _) = rationalOrdinalReal _
  have h := dyadicCylinderWeight_mem (vsucc_mem_omega hn)
  rw [← rationalOrdinalReal_add h h, dyadicCylinderWeight_double hn]

private theorem cylinderCut_succ_pos {n : V} (hn : n ∈ˢ (omega : V)) :
    CutLT zR (dyadicCylinderCut (vsucc n)) :=
  (principalCut_order_iff rationalOrdinalLT_linearOrder (rationalOrdinalNat_mem empty_mem_omega)
    (dyadicOrdinalWeight_mem hn)).mp (dyadicOrdinalWeight_pos hn)

private theorem cylinderCut_pos {n : V} (hn : n ∈ˢ (omega : V)) : CutLT zR (dyadicCylinderCut n) := by
  by_cases h : n = empty
  · rw [h, cylinderCut_zero]
    exact realOrdinalZero_lt_one
  · obtain ⟨i, hi, rfl⟩ := natural_is_successor hn h
    exact cylinderCut_succ_pos hi

private theorem cylinderCut_enn_mem {n : V} (hn : n ∈ˢ (omega : V)) :
    dyadicCylinderCut n ∈ˢ (ennOrdinalSet : V) :=
  mem_ennOrdinalSet.mpr (Or.inl ⟨cylinderCut_mem hn, (cylinderCut_pos hn).1⟩)

/-- **Source:** Jech, Chapter 10, binary expansion after Corollary 10.10, p. 131.
**Definition:** The nth term is zero for a zero digit and the ordinal dyadic weight at successor length otherwise.
**Rationale:** On a binary sequence this is the digit divided by two to the power n plus one.
**Formalization:** The sequence of terms is an actual graph on internal omega. -/
noncomputable def binaryExpansionTerms (f : V) : V := by
  classical
  exact graph omega (fun n => if value f n = empty then zR else dyadicCylinderCut (vsucc n))

private theorem terms_value (f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    value (binaryExpansionTerms f) n =
      @ite V (value f n = empty) (Classical.propDecidable _) zR (dyadicCylinderCut (vsucc n)) :=
  value_graph_on _ _ hn

private theorem terms_function (f : V) : IsFunctionFrom (binaryExpansionTerms f) omega ennOrdinalSet := by
  classical
  apply graph_isFunctionFrom
  intro n hn
  split
  · exact realOrdinalZero_mem_ennOrdinalSet
  · exact cylinderCut_enn_mem (vsucc_mem_omega hn)

/-- **Source:** Jech, Chapter 10, finite prefixes of the binary expansion, p. 131.
**Definition:** The binary partial sum at n is the sum of the terms at positions strictly below n.
**Rationale:** This is the lower endpoint for a fixed finite binary prefix.
**Formalization:** Uses ordinal partial sums of an exact internal term graph. -/
noncomputable def binaryExpansionPartial (f n : V) : V := ennOrdinalPartialSum (binaryExpansionTerms f) n

private theorem partial_real (f : V) {n : V} (hn : n ∈ˢ (omega : V)) : binaryExpansionPartial f n ∈ˢ R := by
  classical
  refine natural_induction (fun n => binaryExpansionPartial f n ∈ˢ R) ?_ ?_ hn
  · rw [binaryExpansionPartial, ennOrdinalPartialSum_zero]
    exact realOrdinalZero_mem
  · intro n hn ih
    rw [binaryExpansionPartial, ennOrdinalPartialSum_succ _ hn, terms_value f hn]
    change realOrdinalAdd (binaryExpansionPartial f n) _ ∈ˢ R
    split
    · exact realOrdinalAdd_mem ih realOrdinalZero_mem
    · exact realOrdinalAdd_mem ih (cylinderCut_mem (vsucc_mem_omega hn))

/-- **Source:** Jech, Chapter 10, finite prefixes of the binary expansion, p. 131.
**Definition:** The upper endpoint at n is the partial sum plus the full remaining dyadic budget.
**Rationale:** All later terms together contribute at most this budget.
**Formalization:** The addition uses ordinal rational cuts and the length is an internal ordinal. -/
noncomputable def binaryExpansionUpper (f n : V) : V :=
  realOrdinalAdd (binaryExpansionPartial f n) (dyadicCylinderCut n)

private theorem upper_step (f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    binaryExpansionUpper f (vsucc n) ⊆ˢ binaryExpansionUpper f n := by
  classical
  have hterm : value (binaryExpansionTerms f) n ⊆ˢ dyadicCylinderCut (vsucc n) := by
    rw [terms_value f hn]
    split
    · exact (cylinderCut_succ_pos hn).1
    · exact Subset.refl _
  rw [binaryExpansionUpper, binaryExpansionPartial, ennOrdinalPartialSum_succ _ hn,
    binaryExpansionUpper, binaryExpansionPartial]
  change realOrdinalAdd (realOrdinalAdd (ennOrdinalPartialSum (binaryExpansionTerms f) n)
    (value (binaryExpansionTerms f) n)) _ ⊆ˢ _
  rw [realOrdinalAdd_assoc, ← cylinderCut_double hn]
  exact realOrdinalAdd_mono (Subset.refl _) (realOrdinalAdd_mono hterm (Subset.refl _))

/-- **Source:** Jech, Chapter 10, binary expansion after Corollary 10.10, p. 131.
**Definition:** The binary expansion value is the ordinal nonnegative series of the weighted digits.
**Rationale:** The next estimate identifies this series as a finite real in the unit interval.
**Formalization:** The sum is the supremum of an internal family of ordinal partial sums. -/
noncomputable def binaryExpansionValue (f : V) : V := ennOrdinalSum (binaryExpansionTerms f)

/-- **Source:** Jech, Chapter 10, estimates on the binary expansion, p. 131.
**Statement:** The binary expansion lies between every partial sum and that partial sum plus its remaining dyadic budget.
**Proof:** The sum bounds each partial sum. Earlier partial sums are smaller, and later ones are bounded by the decreasing sum-plus-budget sequence.
**Formalization:** All comparisons are non-strict inclusions of actual cuts. -/
theorem binaryExpansionValue_bounds (f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    binaryExpansionPartial f n ⊆ˢ binaryExpansionValue f ∧
      binaryExpansionValue f ⊆ˢ binaryExpansionUpper f n := by
  have hfun := terms_function f
  have hu (i : V) (hi : i ∈ˢ (omega : V)) : binaryExpansionUpper f i ∈ˢ (ennOrdinalSet : V) :=
    ennOrdinalAdd_mem (ennOrdinalPartialSum_mem hfun hi) (cylinderCut_enn_mem hi)
  have hleft (i : V) (hi : i ∈ˢ (omega : V)) : binaryExpansionPartial f i ⊆ˢ binaryExpansionUpper f i :=
    subset_ennOrdinalAdd_left (ennOrdinalPartialSum_mem hfun hi) (cylinderCut_enn_mem hi)
  refine ⟨ennOrdinalPartialSum_subset_sum hn, (ennOrdinalSum_subset_iff (hu n hn)).mpr ?_⟩
  intro m hm
  rcases (ordinal_natural hm).subset_total (ordinal_natural hn) with h | h
  · exact (ennOrdinalPartialSum_mono hfun hm hn h).trans (hleft n hn)
  · exact (hleft m hm).trans (omega_family_antitone (binaryExpansionUpper f)
      (fun _ h => upper_step f h) hn hm h)

private theorem expansion_mem_unitInterval (f : V) : binaryExpansionValue f ∈ˢ (unitInterval : V) := by
  have h := binaryExpansionValue_bounds f (empty_mem_omega (V := V))
  rw [binaryExpansionPartial, ennOrdinalPartialSum_zero] at h
  have hu : binaryExpansionUpper f (empty : V) = realOrdinalOne := by
    rw [binaryExpansionUpper, binaryExpansionPartial, ennOrdinalPartialSum_zero, cylinderCut_zero,
      realOrdinalZero_add realOrdinalOne_mem]
  rw [hu] at h
  have hf := ennOrdinal_finite_of_subset_real (ennOrdinalSum_mem (terms_function f)) realOrdinalOne_mem h.2
  apply mem_unitInterval.mpr
  rw [← realOrdinalSet_eq_realSet, ← realOrdinalZero_eq, ← realOrdinalOne_eq]
  exact ⟨hf, h.1, h.2⟩

/-- **Source:** Jech, Chapter 10, mapping the binary space to the unit interval, p. 131.
**Definition:** The binary expansion map sends a Cantor point to the sum of its weighted digits.
**Rationale:** Pushforward along this map interprets fair binary choices as real values.
**Formalization:** This is the actual graph on the internal Cantor-space carrier. -/
noncomputable def binaryExpansionMap : V := graph cantorSpace binaryExpansionValue

/-- **Source:** Jech, Chapter 10, mapping the binary space to the unit interval, p. 131.
**Statement:** The binary expansion map is an internal function from Cantor space to the closed unit interval.
**Proof:** Its finite remainder bound at zero has lower endpoint zero and upper endpoint one.
**Formalization:** The finite-real result includes both possible endpoints. -/
theorem binaryExpansionMap_function : IsFunctionFrom (binaryExpansionMap : V) cantorSpace unitInterval :=
  graph_isFunctionFrom (fun f _ => expansion_mem_unitInterval f)

/-- **Source:** Jech, Chapter 10, binary expansion map, p. 131.
**Statement:** Evaluation of the expansion graph at a Cantor point equals its binary series.
**Proof:** Apply graph evaluation on its domain.
**Formalization:** The series remains a set-coded supremum. -/
theorem binaryExpansionMap_value {f : V} (hf : f ∈ˢ (cantorSpace : V)) :
    value (binaryExpansionMap : V) f = binaryExpansionValue f := value_graph_on _ _ hf

/-!
## A dyadic interval for each prefix

Two paths with the same prefix have the same lower endpoint. At their
first differing digit, the path taking digit zero has upper endpoint
equal to the lower endpoint of the path taking digit one. Their later
intervals stay on those same respective sides of the dividing point.
Thus the inverse image of a closed prefix interval can differ from the
prefix cylinder only over its two endpoints.

<details class="proof" markdown="1">
<summary>Proof that fibers are at most countable</summary>

If two paths give the same real, examine their first differing digits.
Their common value must equal the dividing point. For the path taking
digit one this point is its new lower endpoint. All its later digits
must be zero, since any further nonzero digit would give a partial sum
strictly larger than that endpoint. A fiber therefore has at most one
path that is not eventually zero. The eventually-zero paths are
at most countable, being coded by finite prefixes.

</details>
-/

private theorem partial_mono (f : V) {m n : V} (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V))
    (hmn : m ⊆ˢ n) : binaryExpansionPartial f m ⊆ˢ binaryExpansionPartial f n :=
  ennOrdinalPartialSum_mono (terms_function f) hm hn hmn

private theorem upper_antitone (f : V) {m n : V} (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V))
    (hmn : m ⊆ˢ n) : binaryExpansionUpper f n ⊆ˢ binaryExpansionUpper f m :=
  omega_family_antitone (binaryExpansionUpper f) (fun _ hi => upper_step f hi) hm hn hmn

/-- **Source:** Jech, Chapter 10, dyadic intervals of the binary expansion, p. 131.
**Statement:** A finite prefix has strictly ordered endpoints in the closed unit interval, with difference equal to the dyadic cut at that length.
**Proof:** The upper endpoint starts at one and decreases. Its difference from the lower endpoint is the positive remaining budget by additive cancellation.
**Formalization:** Endpoint membership uses the exact unit carrier; the difference uses ordinal rational cuts. -/
theorem binaryExpansionPrefix_endpoints (f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    binaryExpansionPartial f n ∈ˢ (unitInterval : V) ∧ binaryExpansionUpper f n ∈ˢ (unitInterval : V) ∧
      CutLT (binaryExpansionPartial f n) (binaryExpansionUpper f n) ∧
      realOrdinalSub (binaryExpansionUpper f n) (binaryExpansionPartial f n) = dyadicCylinderCut n := by
  have hP := partial_real f hn
  have hD := cylinderCut_mem hn
  have hU : binaryExpansionUpper f n ∈ˢ R := realOrdinalAdd_mem hP hD
  have hlt := realOrdinalAdd_lt_add_left realOrdinalZero_mem hD hP (cylinderCut_pos hn)
  rw [realOrdinalAdd_zero hP] at hlt
  have h0 := ennOrdinal_nonnegative (ennOrdinalPartialSum_mem (terms_function f) hn)
  have h1 := upper_antitone f empty_mem_omega hn (empty_subset _)
  have hU0 : binaryExpansionUpper f (empty : V) = realOrdinalOne := by
    rw [binaryExpansionUpper, binaryExpansionPartial, ennOrdinalPartialSum_zero, cylinderCut_zero,
      realOrdinalZero_add realOrdinalOne_mem]
  rw [hU0] at h1
  refine ⟨mem_unitInterval.mpr ?_, mem_unitInterval.mpr ?_, hlt, ?_⟩
  · rw [← realOrdinalSet_eq_realSet, ← realOrdinalZero_eq, ← realOrdinalOne_eq]
    exact ⟨hP, h0, hlt.1.trans h1⟩
  · rw [← realOrdinalSet_eq_realSet, ← realOrdinalZero_eq, ← realOrdinalOne_eq]
    exact ⟨hU, h0.trans hlt.1, h1⟩
  · unfold binaryExpansionUpper realOrdinalSub
    rw [realOrdinalAdd_comm (binaryExpansionPartial f n) (dyadicCylinderCut n),
      realOrdinalAdd_assoc, realOrdinalAdd_neg_cancel hP, realOrdinalAdd_zero hD]

private theorem partial_succ (f : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    binaryExpansionPartial f (vsucc n) = realOrdinalAdd (binaryExpansionPartial f n)
      (@ite V (value f n = empty) (Classical.propDecidable _) zR (dyadicCylinderCut (vsucc n))) := by
  unfold binaryExpansionPartial
  rw [ennOrdinalPartialSum_succ _ hn, terms_value f hn]
  rfl

private theorem partial_eq_agree {f g n : V} (hn : n ∈ˢ (omega : V))
    (h : ∀ i, i ∈ˢ n → value f i = value g i) : binaryExpansionPartial f n = binaryExpansionPartial g n := by
  refine natural_induction (fun n => (∀ i, i ∈ˢ n → value f i = value g i) →
    binaryExpansionPartial f n = binaryExpansionPartial g n) ?_ ?_ hn h
  · intro _
    simp only [binaryExpansionPartial, ennOrdinalPartialSum_zero]
  · intro i hi ih h
    rw [partial_succ f hi, partial_succ g hi, ih (fun j hj => h j (mem_vsucc.mpr (Or.inl hj))),
      h i (self_mem_vsucc i)]

private theorem split_endpoint {f g n : V} (hn : n ∈ˢ (omega : V))
    (he : ∀ i, i ∈ˢ n → value f i = value g i) (hf : value f n = empty) (hg : value g n ≠ empty) :
    binaryExpansionUpper f (vsucc n) = binaryExpansionPartial g (vsucc n) := by
  unfold binaryExpansionUpper
  rw [partial_succ f hn, partial_succ g hn, ite_eq_left hf, ite_eq_right hg,
    realOrdinalAdd_zero (partial_real f hn), partial_eq_agree hn he]

private theorem first_difference_at {f g n : V} (hn : IsOrdinal n)
    (h : ∃ i, i ∈ˢ n ∧ value f i ≠ value g i) :
    ∃ i, i ∈ˢ n ∧ value f i ≠ value g i ∧ ∀ j, j ∈ˢ i → value f j = value g j := by
  classical
  let p := fun i => value f i ≠ value g i
  let i := ordinalLeast n p
  have hi := ordinalLeast_spec hn p h
  refine ⟨i, hi.1, hi.2.1, ?_⟩
  intro j hj
  apply Classical.byContradiction
  intro hne
  rcases hi.2.2 j (hn.transitive _ _ hi.1 hj) hne with he | hm
  · rw [he] at hj
    exact (hn.mem hi.1).not_mem_self hj
  · exact (hn.mem hi.1).not_mem_self ((hn.mem hi.1).transitive _ _ hj hm)

private theorem binary_digit_cases {x : V} (hx : x ∈ˢ vsucc (vsucc empty)) :
    x = empty ∨ x = vsucc empty := by
  rcases mem_vsucc.mp hx with h | h
  · rcases mem_vsucc.mp h with he | he
    · exact (not_mem_empty _ he).elim
    · exact Or.inl he
  · exact Or.inr h

private theorem different_binary_digits {x y : V} (hx : x ∈ˢ vsucc (vsucc empty)) (hy : y ∈ˢ vsucc (vsucc empty))
    (hne : x ≠ y) : (x = empty ∧ y ≠ empty) ∨ (y = empty ∧ x ≠ empty) := by
  rcases binary_digit_cases hx with h | h
  · exact Or.inl ⟨h, fun e => hne (h.trans e.symm)⟩
  · rcases binary_digit_cases hy with e | e
    · exact Or.inr ⟨e, fun hu => vsucc_ne_empty _ (h.symm.trans hu)⟩
    · exact (hne (h.trans e.symm)).elim

/-- **Source:** Jech, Chapter 10, dyadic prefix intervals for the binary expansion, p. 131.
**Statement:** A point of a binary cylinder has expansion between its finite prefix endpoints.
**Proof:** Up to the prefix length the terms agree with the prefix terms, so the remainder bound uses these two endpoints.
**Formalization:** Cylinder membership and the agreement of the internal finite sums are exact. -/
theorem binaryExpansionValue_cylinder_bounds {s f : V}
    (hs : s ∈ˢ finiteSequences (vsucc (vsucc (empty : V)))) (hf : f ∈ˢ cantorCylinder s) :
    binaryExpansionPartial s (dom s) ⊆ˢ binaryExpansionValue f ∧
      binaryExpansionValue f ⊆ˢ binaryExpansionUpper s (dom s) := by
  obtain ⟨n, hn, hS⟩ := mem_finiteSequences.mp hs
  have hf' := mem_cantorCylinder.mp hf
  have hn' : dom s ∈ˢ (omega : V) := hS.2.1.symm ▸ hn
  have he := ((function_subset_iff hS.1 (mem_cantorSpace.mp hf'.1).1).mp hf'.2).2
  have hp := partial_eq_agree hn' he
  have hb := binaryExpansionValue_bounds f hn'
  rw [← hp] at hb
  exact ⟨hb.1, show _ ⊆ˢ realOrdinalAdd (binaryExpansionPartial s (dom s)) _ by
    rw [hp]
    exact hb.2⟩

/-- **Source:** Jech, Chapter 10, dyadic prefix intervals for the binary expansion, p. 131.
**Statement:** A Cantor point outside the cylinder is either at or below its lower endpoint, or at or above its upper endpoint.
**Proof:** Compare the first differing digit. The zero branch stays below the dividing endpoint and the one branch stays above it.
**Formalization:** The first difference is an internal natural below the prefix length; endpoints may coincide at the limit. -/
theorem binaryExpansionValue_outside_cylinder {s f : V}
    (hs : s ∈ˢ finiteSequences (vsucc (vsucc (empty : V)))) (hf : f ∈ˢ (cantorSpace : V))
    (hnot : ¬ f ∈ˢ cantorCylinder s) :
    binaryExpansionValue f ⊆ˢ binaryExpansionPartial s (dom s) ∨
      binaryExpansionUpper s (dom s) ⊆ˢ binaryExpansionValue f := by
  classical
  obtain ⟨n, hn, hS⟩ := mem_finiteSequences.mp hs
  let l := dom s
  have hl : l ∈ˢ (omega : V) := by
    change dom s ∈ˢ (omega : V)
    rwa [hS.2.1]
  have hF := mem_cantorSpace.mp hf
  have hex : ∃ i, i ∈ˢ l ∧ value f i ≠ value s i := by
    apply Classical.byContradiction
    intro hnone
    apply hnot
    refine mem_cantorCylinder.mpr ⟨hf, (function_subset_iff hS.1 hF.1).mpr ⟨?_, ?_⟩⟩
    · rw [hF.2.1]
      exact ordinal_omega.subset_of_mem hl
    · intro i hi
      exact (Classical.byContradiction (fun h => hnone ⟨i, hi, h⟩)).symm
  obtain ⟨i, hi, hne, he⟩ := first_difference_at (ordinal_natural hl) hex
  have hiω := omega_transitive l i hl hi
  have hi' := vsucc_mem_omega hiω
  have hle := (ordinal_natural hl).succ_subset_iff.mpr hi
  have hfi := function_value_mem hF hiω
  have hiS : i ∈ˢ n := by
    rw [← hS.2.1]
    exact hi
  have hsi := function_value_mem hS hiS
  rcases different_binary_digits hfi hsi hne with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine Or.inl ((binaryExpansionValue_bounds f hi').2.trans ?_)
    rw [split_endpoint hiω he h0 h1]
    exact partial_mono s hi' hl hle
  · refine Or.inr ((upper_antitone s hi' hl hle).trans ?_)
    rw [split_endpoint hiω (fun j hj => (he j hj).symm) h0 h1]
    exact (binaryExpansionValue_bounds f hi').1

/-- **Source:** Jech, Chapter 10, dyadic intervals of common length, p. 131.
**Statement:** Distinct binary prefixes of the same length have ordered nonoverlapping interiors.
**Proof:** Their first differing digit splits their containing interval, and the later prefix bounds move inward from the dividing point.
**Formalization:** Both endpoints are the ordinal cut sums, and the inequality allows a shared endpoint. -/
theorem binaryExpansionPrefixes_separated {s t n : V} (hn : n ∈ˢ (omega : V))
    (hs : IsFunctionFrom s n (vsucc (vsucc empty))) (ht : IsFunctionFrom t n (vsucc (vsucc empty)))
    (hne : s ≠ t) : binaryExpansionUpper s n ⊆ˢ binaryExpansionPartial t n ∨
      binaryExpansionUpper t n ⊆ˢ binaryExpansionPartial s n := by
  classical
  have hex : ∃ i, i ∈ˢ n ∧ value s i ≠ value t i := by
    apply Classical.byContradiction
    intro hnex
    apply hne
    apply function_ext hs.1 ht.1 (hs.2.1.trans ht.2.1.symm)
    intro i hi
    exact Classical.byContradiction (fun h => hnex ⟨i, hs.2.1 ▸ hi, h⟩)
  obtain ⟨i, hi, hiDiff, he⟩ := first_difference_at (ordinal_natural hn) hex
  have hiω := omega_transitive n i hn hi
  have hi' := vsucc_mem_omega hiω
  have hle := (ordinal_natural hn).succ_subset_iff.mpr hi
  rcases different_binary_digits (function_value_mem hs hi) (function_value_mem ht hi) hiDiff with
    ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine Or.inl ((upper_antitone s hi' hn hle).trans ?_)
    rw [split_endpoint hiω he h0 h1]
    exact partial_mono t hi' hn hle
  · refine Or.inr ((upper_antitone t hi' hn hle).trans ?_)
    rw [split_endpoint hiω (fun j hj => (he j hj).symm) h0 h1]
    exact partial_mono s hi' hn hle

private theorem eventuallyZero_of_expansion_eq_partial {f : V} (hf : f ∈ˢ (cantorSpace : V))
    {n : V} (hn : n ∈ˢ (omega : V)) (he : binaryExpansionValue f = binaryExpansionPartial f n) :
    f ∈ˢ (cantorEventuallyZero : V) := by
  classical
  refine mem_cantorEventuallyZero_iff_ordinal.mpr ⟨hf, n, hn, ?_⟩
  intro i hi hni
  apply Classical.byContradiction
  intro hnonzero
  have hlt := realOrdinalAdd_lt_add_left realOrdinalZero_mem (cylinderCut_mem (vsucc_mem_omega hi))
    (partial_real f hi) (cylinderCut_succ_pos hi)
  have hstep := partial_succ f hi
  rw [ite_eq_right hnonzero] at hstep
  rw [realOrdinalAdd_zero (partial_real f hi), ← hstep] at hlt
  have hle := (binaryExpansionValue_bounds f (vsucc_mem_omega hi)).1
  rw [he] at hle
  exact hlt.2 (Subset.antisymm hlt.1 (hle.trans (partial_mono f hn hi hni)))

private theorem collision_has_eventuallyZero {f g : V} (hf : f ∈ˢ (cantorSpace : V)) (hg : g ∈ˢ (cantorSpace : V))
    (hne : f ≠ g) (hEq : binaryExpansionValue f = binaryExpansionValue g) :
    f ∈ˢ (cantorEventuallyZero : V) ∨ g ∈ˢ (cantorEventuallyZero : V) := by
  classical
  have hF := mem_cantorSpace.mp hf
  have hG := mem_cantorSpace.mp hg
  have hex : ∃ i, i ∈ˢ (omega : V) ∧ value f i ≠ value g i := by
    apply Classical.byContradiction
    intro hnex
    apply hne
    apply function_ext hF.1 hG.1 (hF.2.1.trans hG.2.1.symm)
    intro i hi
    exact Classical.byContradiction (fun h => hnex ⟨i, hF.2.1 ▸ hi, h⟩)
  obtain ⟨i, hi, hiDiff, he⟩ := first_difference_at ordinal_omega hex
  have hi' := vsucc_mem_omega hi
  have hbf := binaryExpansionValue_bounds f hi'
  have hbg := binaryExpansionValue_bounds g hi'
  rcases different_binary_digits (function_value_mem hF hi) (function_value_mem hG hi) hiDiff with
    ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine Or.inr (eventuallyZero_of_expansion_eq_partial hg hi' ?_)
    rw [split_endpoint hi he h0 h1, hEq] at hbf
    exact Subset.antisymm hbf.2 hbg.1
  · refine Or.inl (eventuallyZero_of_expansion_eq_partial hf hi' ?_)
    rw [split_endpoint hi (fun j hj => (he j hj).symm) h0 h1, ← hEq] at hbg
    exact Subset.antisymm hbg.2 hbf.1

/-- **Source:** Jech, Chapter 10, nontriviality after the binary expansion, p. 131.
**Statement:** Every fiber of the binary expansion graph is at most countable.
**Proof:** Any two distinct paths in a fiber include an eventually-zero path. Apart from at most one point, the fiber is therefore contained in the known countable family of eventually-zero paths.
**Formalization:** Fibers are actual internal inverse images of singletons. -/
theorem binaryExpansionMap_fiber_atMostCountable (x : V) :
    AtMostCountable (inverseImage (binaryExpansionMap : V) (sing x)) := by
  classical
  let E := (cantorEventuallyZero : V)
  let C := inverseImage (binaryExpansionMap : V) (sing x)
  have hfiber (f : V) (hf : f ∈ˢ C) : f ∈ˢ (cantorSpace : V) ∧ binaryExpansionValue f = x := by
    have h := (preimage_mem_iff binaryExpansionMap_function).mp hf
    exact ⟨h.1, (binaryExpansionMap_value h.1).symm.trans (mem_sing.mp h.2)⟩
  by_cases h : ∃ f, f ∈ˢ C ∧ ¬ f ∈ˢ E
  · obtain ⟨f, hf, hfe⟩ := h
    apply atMostCountable_subset (atMostCountable_binUnion cantorEventuallyZero_atMostCountable
      (Or.inl (finiteSet_singleton f)))
    intro g hg
    by_cases he : g ∈ˢ E
    · exact mem_binUnion.mpr (Or.inl he)
    · apply mem_binUnion.mpr
      apply Or.inr ∘ mem_sing.mpr
      apply Classical.byContradiction
      intro hne
      have hfg := (hfiber g hg).2.trans (hfiber f hf).2.symm
      exact (collision_has_eventuallyZero (hfiber g hg).1 (hfiber f hf).1 hne hfg).elim he hfe
  · apply atMostCountable_subset cantorEventuallyZero_atMostCountable
    intro f hf
    exact Classical.byContradiction (fun he => h ⟨f, hf, he⟩)

end Jech.Chapter10
