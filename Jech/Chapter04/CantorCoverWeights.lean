import Jech.Chapter04.CantorSpace
import Jech.Chapter04.AlgebraicReals
import Jech.Chapter04.NonnegativeSeries
import Jech.Chapter04.CompactCovers
import Jech.Chapter04.CompactHomeomorphisms

/-!
# The cost of covering binary cylinders

A binary prefix of length $n$ fixes $n$ independent two-way decisions,
so its fair-cylinder weight is $2^{-n}$. The empty prefix fixes no
decisions and has weight one. Splitting a prefix into its two
one-bit extensions splits its weight into two equal halves.

For finite covers this splitting law gives the essential lower bound:
**a finite family of binary cylinders covering a cylinder has total
weight at least that cylinder's weight**. We prove it on finite binary
words and connect those words to the actual internal prefix graphs.
The eventual cover codes also include an empty-set code of cost zero,
so a finite cover can be padded to an omega-sequence without adding cost.

<details class="proof" markdown="1">
<summary>Proof of the finite binary covering bound</summary>

Refine to a common level at least as long as the target and all
cover prefixes. Every word at this level extending the target lies
under one of the covering prefixes. Induct on the level. If the
empty word is among the covers, its unit weight is already enough.
Otherwise divide the cover words by their first bit and remove
that bit. Their total weight is one half of the sum of the two
tail-family weights.

For the full target, both tail families cover their full binary
levels and each has weight at least one. For a nonempty target,
the family matching its first bit covers its tail; the other
family contributes a nonnegative amount. Both cases give the
desired bound after multiplying the inductive estimate by one half.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private def wordWeight : List Bool → Rat
  | [] => 1
  | _ :: s => wordWeight s / 2

private def wordWeightSum : List (List Bool) → Rat
  | [] => 0
  | s :: L => wordWeight s + wordWeightSum L

private def wordTails (b : Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | [] :: L => wordTails b L
  | (c :: s) :: L => if c = b then s :: wordTails b L else wordTails b L

private theorem wordWeight_nonnegative (s : List Bool) : 0 ≤ wordWeight s := by
  induction s with
  | nil => decide
  | cons b s ih => change 0 ≤ wordWeight s / 2; grind

private theorem wordWeight_le_one (s : List Bool) : wordWeight s ≤ 1 := by
  induction s with
  | nil => decide
  | cons b s ih => change wordWeight s / 2 ≤ 1; grind

private theorem wordWeightSum_nonnegative (L : List (List Bool)) : 0 ≤ wordWeightSum L := by
  induction L with
  | nil => decide
  | cons s L ih =>
    have hs := wordWeight_nonnegative s
    change 0 ≤ wordWeight s + wordWeightSum L
    grind

private theorem wordWeight_le_sum {s : List Bool} {L : List (List Bool)} (hs : s ∈ L) :
    wordWeight s ≤ wordWeightSum L := by
  induction L with
  | nil => exact (List.not_mem_nil hs).elim
  | cons t L ih =>
    rcases List.mem_cons.mp hs with he | hs
    · subst t
      have h := wordWeightSum_nonnegative L
      change wordWeight s ≤ wordWeight s + wordWeightSum L
      grind
    · have h := ih hs
      have ht := wordWeight_nonnegative t
      change wordWeight s ≤ wordWeight t + wordWeightSum L
      grind

private theorem mem_wordTails (b : Bool) (L : List (List Bool)) (s : List Bool) :
    s ∈ wordTails b L ↔ b :: s ∈ L := by
  induction L with
  | nil => simp only [wordTails, List.not_mem_nil]
  | cons t L ih =>
    cases t with
    | nil => simp only [wordTails, List.mem_cons, List.cons_ne_nil, false_or, ih]
    | cons c t =>
      cases b <;> cases c <;> simp [wordTails, ih, List.cons.injEq, eq_comm]

private theorem wordWeightSum_split (L : List (List Bool)) (hne : [] ∉ L) :
    wordWeightSum L = (wordWeightSum (wordTails false L) + wordWeightSum (wordTails true L)) / 2 := by
  induction L with
  | nil => change (0 : Rat) = (0+0)/2; grind
  | cons s L ih =>
    have hnL : [] ∉ L := fun h => hne (List.mem_cons_of_mem _ h)
    have hsplit := ih hnL
    cases s with
    | nil => exact (hne (List.mem_cons_self ..)).elim
    | cons b s =>
      cases b <;> simp only [wordWeightSum, wordWeight, wordTails, Bool.false_eq_true,
        Bool.true_eq_false, ite_true, ite_false] <;> grind

private theorem word_cover_weight (n : Nat) (L : List (List Bool)) (s : List Bool)
    (hsn : s.length ≤ n)
    (hcover : ∀ w : List Bool, w.length = n → s <+: w → ∃ p, p ∈ L ∧ p <+: w) :
    wordWeight s ≤ wordWeightSum L := by
  induction n generalizing L s with
  | zero =>
    have hs : s = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hsn)
    obtain ⟨p, hp, hp0⟩ := hcover [] rfl (hs ▸ List.nil_prefix)
    have he := List.prefix_nil.mp hp0
    exact hs ▸ he ▸ wordWeight_le_sum hp
  | succ n ih =>
    by_cases hnil : [] ∈ L
    · have h := wordWeight_le_sum hnil
      have hs := wordWeight_le_one s
      change (1 : Rat) ≤ wordWeightSum L at h
      grind
    have hsplit := wordWeightSum_split L hnil
    have htail : ∀ b : Bool, ∀ w : List Bool, w.length = n → s <+: b :: w →
        ∃ p, p ∈ wordTails b L ∧ p <+: w := by
      intro b w hw hsw
      obtain ⟨p, hp, hpw⟩ := hcover (b::w) (by simp only [List.length_cons, hw]) hsw
      cases p with
      | nil => exact (hnil hp).elim
      | cons c p =>
        obtain ⟨he, hpre⟩ := List.cons_prefix_cons.mp hpw
        subst c
        exact ⟨p, (mem_wordTails b L p).mpr hp, hpre⟩
    cases s with
    | nil =>
      have h0 := ih (wordTails false L) [] (by simp) (fun w hw _ => htail false w hw List.nil_prefix)
      have h1 := ih (wordTails true L) [] (by simp) (fun w hw _ => htail true w hw List.nil_prefix)
      change (1 : Rat) ≤ _ at h0 h1 ⊢
      grind
    | cons b s =>
      have hslen : s.length ≤ n := by simp only [List.length_cons] at hsn; omega
      have hb := ih (wordTails b L) s hslen (fun w hw hsw =>
        htail b w hw (List.cons_prefix_cons.mpr ⟨rfl, hsw⟩))
      have h0 := wordWeightSum_nonnegative (wordTails false L)
      have h1 := wordWeightSum_nonnegative (wordTails true L)
      change wordWeight s / 2 ≤ _
      cases b <;> grind

private theorem numeral_subset_iff {m n : Nat} :
    (vnat m : V) ⊆ˢ vnat n ↔ m ≤ n := by
  constructor
  · intro h
    exact vnat_cardinalLE_iff.mp (cardinalLE_of_subset h)
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := mem_finiteOrdinal_iff.mp hx
    exact finiteOrdinal_mem_iff.mpr (Nat.lt_of_lt_of_le hi h)

private theorem listGraph_value (l : List V) {i : Nat} (hi : i < l.length) :
    value (finiteSequenceOfList l) (vnat i) = l[i] := by
  rw [finiteSequenceOfList, value_graph_on _ _ (finiteOrdinal_mem_iff.mpr hi),
    naturalValue_vnat]
  exact (List.getElem_eq_getD empty).symm

private theorem listGraph_subset_iff {l m : List V} :
    finiteSequenceOfList l ⊆ˢ finiteSequenceOfList m ↔ l <+: m := by
  have hfl : IsFunction (finiteSequenceOfList l) := graph_isFunction _ _
  have hfm : IsFunction (finiteSequenceOfList m) := graph_isFunction _ _
  have hdl : dom (finiteSequenceOfList l) = vnat l.length := dom_graph _ _
  have hdm : dom (finiteSequenceOfList m) = vnat m.length := dom_graph _ _
  constructor
  · intro h
    obtain ⟨hd, hv⟩ := (function_subset_iff hfl hfm).mp h
    rw [hdl, hdm] at hd
    have hlen := numeral_subset_iff.mp hd
    apply List.prefix_iff_getElem.mpr
    refine ⟨hlen, ?_⟩
    intro i hi
    have h := hv (vnat i) (hdl.symm ▸ finiteOrdinal_mem_iff.mpr hi)
    rw [listGraph_value l hi, listGraph_value m (Nat.lt_of_lt_of_le hi hlen)] at h
    exact h
  · intro h
    apply (function_subset_iff hfl hfm).mpr
    refine ⟨?_, ?_⟩
    · rw [hdl, hdm]
      exact numeral_subset_iff.mpr h.length_le
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_finiteOrdinal_iff.mp (hdl ▸ hi)
      rw [listGraph_value l hj, listGraph_value m (Nat.lt_of_lt_of_le hj h.length_le)]
      exact h.getElem hj

private noncomputable def binaryDigit (b : Bool) : V := if b then vsucc empty else empty

private noncomputable def binaryRead (x : V) : Bool := by
  classical
  exact decide (x = vsucc empty)

private theorem zero_ne_one : (empty : V) ≠ vsucc empty := by
  intro h
  have hm := self_mem_vsucc (empty : V)
  rw [← h] at hm
  exact not_mem_empty empty hm

private theorem read_digit (b : Bool) : binaryRead (binaryDigit b : V) = b := by
  classical
  cases b <;> simp [binaryDigit, binaryRead, zero_ne_one]

private theorem digit_read {x : V} (hx : x ∈ˢ (vnat 2 : V)) :
    binaryDigit (binaryRead x) = x := by
  classical
  rcases mem_two_iff.mp hx with rfl | rfl
  · simp [binaryRead, binaryDigit, zero_ne_one]
  · simp [binaryRead, binaryDigit]

private noncomputable def binaryPrefix (w : List Bool) : V :=
  finiteSequenceOfList (w.map binaryDigit)

private noncomputable def binaryWord (s : V) : List Bool :=
  (finiteSequenceList s).map binaryRead

private theorem binaryPrefix_mem (w : List Bool) :
    binaryPrefix w ∈ˢ finiteSequences (vnat 2 : V) := by
  apply finiteSequenceOfList_mem_iff.mpr
  intro x hx
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
  cases b
  · exact mem_two_iff.mpr (Or.inl rfl)
  · exact mem_two_iff.mpr (Or.inr rfl)

private theorem binaryPrefix_dom (w : List Bool) :
    dom (binaryPrefix w : V) = vnat w.length := by
  rw [binaryPrefix, finiteSequenceOfList, dom_graph, List.length_map]

private theorem binary_finite {s : V} (hs : s ∈ˢ finiteSequences (vnat 2 : V)) :
    IsFiniteSequence s := by
  obtain ⟨n, hn, hf⟩ := mem_finiteSequences.mp hs
  exact ⟨n, hn, ordinal_natural hn, hf.1, hf.2.1⟩

private theorem binaryWord_prefix (w : List Bool) :
    binaryWord (binaryPrefix w : V) = w := by
  simp only [binaryWord, binaryPrefix, finiteSequenceList_ofList, List.map_map,
    Function.comp_def]
  have h : (fun b : Bool => binaryRead (binaryDigit b : V)) = id := by
    funext b
    exact read_digit b
  rw [h, List.map_id]

private theorem binaryPrefix_word {s : V} (hs : s ∈ˢ finiteSequences (vnat 2 : V)) :
    binaryPrefix (binaryWord s) = s := by
  unfold binaryPrefix binaryWord
  rw [List.map_map]
  simp only [Function.comp_def]
  have h : (finiteSequenceList s).map (fun x => binaryDigit (binaryRead x)) =
      finiteSequenceList s := by
    calc
      _ = (finiteSequenceList s).map id := List.map_congr_left
        (fun _ hx => digit_read (finiteSequenceList_mem hs hx))
      _ = _ := List.map_id _
  rw [h]
  exact finiteSequenceOfList_list (binary_finite hs)

private theorem binaryWord_dom {s : V} (hs : s ∈ˢ finiteSequences (vnat 2 : V)) :
    dom s = vnat (binaryWord s).length := by
  rw [← binaryPrefix_word hs, binaryPrefix_dom, binaryWord_prefix]

private theorem binaryPrefix_subset_iff {v w : List Bool} :
    (binaryPrefix v : V) ⊆ˢ binaryPrefix w ↔ v <+: w := by
  constructor
  · intro h
    have hp := List.IsPrefix.map (binaryRead (V := V)) (listGraph_subset_iff.mp h)
    simpa only [List.map_map, Function.comp_def, read_digit, List.map_id'] using hp
  · intro h
    exact listGraph_subset_iff.mpr (h.map (binaryDigit (V := V)))

private theorem binaryWord_subset_iff {s t : V}
    (hs : s ∈ˢ finiteSequences (vnat 2 : V))
    (ht : t ∈ˢ finiteSequences (vnat 2 : V)) :
    s ⊆ˢ t ↔ binaryWord s <+: binaryWord t := by
  rw [← binaryPrefix_subset_iff (V := V), binaryPrefix_word hs, binaryPrefix_word ht]

private theorem wordWeight_formula (w : List Bool) :
    wordWeight w = 1 / (2 ^ w.length) := by
  induction w with
  | nil => change (1 : Rat) = 1 / 1; grind
  | cons b w ih =>
    simp only [wordWeight, ih, List.length_cons, Rat.pow_succ,
      Rat.div_def, Rat.one_mul, Rat.inv_mul_rev]
    exact Rat.mul_comm _ _

private theorem rationalCut_mono {p q : Rat} (hpq : p ≤ q) :
    (realOfRat p : V) ⊆ˢ realOfRat q := by
  rcases Rat.le_iff_lt_or_eq.mp hpq with h | rfl
  · exact ((realOfRat_lt_iff p q).mpr h).1
  · exact Subset.refl _

/-- **Source:** Jech, Chapter 4, product probability prerequisite, p.44.
**Definition:** A binary cylinder receives the real value two to the
negative length of its prefix.
**Rationale:** Each specified binary coordinate halves the weight.
**Formalization:** The natural length is decoded from the internal graph domain,
and the rational value is embedded in the already constructed real carrier. -/
noncomputable def cantorCylinderWeight (s : V) : V :=
  realOfRat (1 / (2 ^ naturalValue (dom s)))

/-- **Source:** Jech, Chapter 4, positive cylinder probabilities, p.44.
**Statement:** Every cylinder weight is a finite, strictly positive real.
**Proof:** A positive power of two has a positive reciprocal.
**Formalization:** The positivity statement uses the internal real order. -/
theorem cantorCylinderWeight_pos (s : V) :
    cantorCylinderWeight s ∈ˢ (realSet : V) ∧ RealLT realZero (cantorCylinderWeight s) := by
  refine ⟨realOfRat_mem _, (realOfRat_lt_iff 0 _).mpr ?_⟩
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))

/-- **Source:** Jech, Chapter 4, nonnegative cylinder probabilities, p.44.
**Statement:** Cylinder weights belong to the internal extended nonnegative carrier.
**Proof:** Their finite real values are positive.
**Formalization:** This gives the codomain condition for the cost graph. -/
theorem cantorCylinderWeight_mem (s : V) :
    cantorCylinderWeight s ∈ˢ (ennrealSet : V) :=
  mem_ennrealSet.mpr (Or.inl ⟨(cantorCylinderWeight_pos s).1,
    (cantorCylinderWeight_pos s).2.1⟩)

private theorem cylinderWeight_word {s : V} (hs : s ∈ˢ finiteSequences (vnat 2 : V)) :
    cantorCylinderWeight s = realOfRat (wordWeight (binaryWord s)) := by
  rw [cantorCylinderWeight, binaryWord_dom hs, naturalValue_vnat, wordWeight_formula]

/-- **Source:** Jech, Chapter 4, probability normalization, p.44.
**Statement:** The cylinder with empty prefix has weight one.
**Proof:** Its domain has length zero.
**Formalization:** The empty prefix denotes all Cantor points. -/
theorem cantorCylinderWeight_empty : cantorCylinderWeight (empty : V) = realOne := by
  have hd : dom (empty : V) = empty := eq_empty_iff.mpr (by
    intro x hx
    obtain ⟨y, hy⟩ := mem_dom.mp hx
    exact not_mem_empty _ hy)
  rw [cantorCylinderWeight, hd]
  change realOfRat (1 / (2 ^ naturalValue (vnat 0 : V))) = realOfRat 1
  rw [naturalValue_vnat]
  congr 1
  change (1 : Rat) / 1 = 1
  grind

/-- **Source:** Jech, Chapter 4, codes for countable cylinder covers, p.44.
**Definition:** Cover codes consist of a separate empty-set code and tagged
finite binary prefix graphs.
**Rationale:** Zero-cost padding must be distinct from the unit-cost empty prefix.
**Formalization:** A singleton union a tagged copy gives an actual internal set. -/
noncomputable def cantorCoverCodes : V :=
  binUnion (sing empty) (taggedCopy (vsucc empty) (finiteSequences (vnat 2)))

/-- **Source:** Jech, Chapter 4, cylinder cover codes, p.44.
**Statement:** A code is either the empty-set code or the tag of a finite binary prefix.
**Proof:** Unpack union, singleton and tagged-copy membership.
**Formalization:** The disjunction identifies each permitted code explicitly. -/
theorem mem_cantorCoverCodes {z : V} :
    z ∈ˢ (cantorCoverCodes : V) ↔
      z = empty ∨ ∃ s, s ∈ˢ finiteSequences (vnat 2 : V) ∧ z = kpair (vsucc empty) s := by
  rw [cantorCoverCodes, mem_binUnion, mem_sing, mem_taggedCopy]

private theorem taggedPrefix_ne_empty (s : V) : kpair (vsucc empty) s ≠ (empty : V) := by
  intro h
  have hm : sing (vsucc empty) ∈ˢ kpair (vsucc empty) s := mem_upair.mpr (Or.inl rfl)
  rw [h] at hm
  exact not_mem_empty _ hm

/-- **Source:** Jech, Chapter 4, interpretation of cylinder-cover codes, p.44.
**Definition:** The empty code represents the empty set; a tagged code
represents the cylinder of its second coordinate.
**Rationale:** Countable covers may then include harmless zero terms.
**Formalization:** This is a total assignment, used on the exact code carrier. -/
noncomputable def cantorCoverSet (z : V) : V := by
  classical
  exact if z = empty then empty else cantorCylinder (pairSecond z)

/-- **Source:** Jech, Chapter 4, costs of cylinder-cover codes, p.44.
**Definition:** The empty code costs zero; a tagged prefix costs its cylinder weight.
**Rationale:** Infima of total cover costs will define the outer measure.
**Formalization:** Values are the existing real cuts. -/
noncomputable def cantorCoverCost (z : V) : V := by
  classical
  exact if z = empty then realZero else cantorCylinderWeight (pairSecond z)

/-- **Source:** Jech, Chapter 4, zero-cost padding, p.44.
**Statement:** The empty-set code is permitted and has empty interpretation and zero cost.
**Proof:** Evaluate both defining branches.
**Formalization:** The result distinguishes padding from the empty-prefix cylinder. -/
theorem cantorCover_empty :
    (empty : V) ∈ˢ cantorCoverCodes ∧
      cantorCoverSet (empty : V) = empty ∧ cantorCoverCost (empty : V) = realZero := by
  classical
  exact ⟨mem_cantorCoverCodes.mpr (Or.inl rfl), by simp [cantorCoverSet],
    by simp [cantorCoverCost]⟩

/-- **Source:** Jech, Chapter 4, tagged cylinder-cover interpretation, p.44.
**Statement:** A tagged finite binary prefix is a permitted code with exactly
its cylinder and assigned weight.
**Proof:** Tags are nonempty, and their second projection is the original prefix.
**Formalization:** This verifies both graphs against the actual prefix representation. -/
theorem cantorCover_tag {s : V} (hs : s ∈ˢ finiteSequences (vnat 2 : V)) :
    kpair (vsucc empty) s ∈ˢ (cantorCoverCodes : V) ∧
      cantorCoverSet (kpair (vsucc empty) s) = cantorCylinder s ∧
      cantorCoverCost (kpair (vsucc empty) s) = cantorCylinderWeight s := by
  classical
  refine ⟨mem_cantorCoverCodes.mpr (Or.inr ⟨s, hs, rfl⟩), ?_, ?_⟩ <;>
    simp [cantorCoverSet, cantorCoverCost, taggedPrefix_ne_empty, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, typed cylinder-cover interpretations, p.44.
**Statement:** Every permitted code represents a subset of Cantor space and has
an extended nonnegative cost.
**Proof:** Separate the empty-set and tagged-cylinder cases.
**Formalization:** Supplies the two codomain facts needed to form internal cover graphs. -/
theorem cantorCover_typed {z : V} (hz : z ∈ˢ (cantorCoverCodes : V)) :
    cantorCoverSet z ⊆ˢ (cantorSpace : V) ∧ cantorCoverCost z ∈ˢ (ennrealSet : V) := by
  rcases mem_cantorCoverCodes.mp hz with rfl | ⟨s, hs, rfl⟩
  · rw [cantorCover_empty.2.1, cantorCover_empty.2.2]
    exact ⟨empty_subset _, realZero_mem_ennrealSet⟩
  · rw [(cantorCover_tag hs).2.1, (cantorCover_tag hs).2.2]
    exact ⟨sep_subset, cantorCylinderWeight_mem s⟩

private theorem wordWeightSum_append (L M : List (List Bool)) :
    wordWeightSum (L ++ M) = wordWeightSum L + wordWeightSum M := by
  induction L with
  | nil => change _ = 0 + _; grind
  | cons s L ih =>
    simp only [List.cons_append, wordWeightSum, ih]
    grind

private noncomputable def codeWords (z : V) : List (List Bool) := by
  classical
  exact if z = empty then [] else [binaryWord (pairSecond z)]

private noncomputable def coverWords (F : V) : Nat → List (List Bool)
  | 0 => []
  | n+1 => coverWords F n ++ codeWords (value F (vnat n))

private theorem codeWords_mem {z : V} {p : List Bool} :
    p ∈ codeWords z ↔ z ≠ empty ∧ p = binaryWord (pairSecond z) := by
  classical
  by_cases hz : z = empty
  · simp [codeWords, hz]
  · simp [codeWords, hz]

private theorem coverWords_mem {F : V} {n : Nat} {p : List Bool} :
    p ∈ coverWords F n ↔ ∃ i, i < n ∧ value F (vnat i) ≠ empty ∧
      p = binaryWord (pairSecond (value F (vnat i))) := by
  induction n with
  | zero => simp [coverWords]
  | succ n ih =>
    rw [coverWords, List.mem_append, ih, codeWords_mem]
    constructor
    · rintro (⟨i, hi, hz, hp⟩ | ⟨hz, hp⟩)
      · exact ⟨i, Nat.lt_succ_of_lt hi, hz, hp⟩
      · exact ⟨n, Nat.lt_succ_self n, hz, hp⟩
    · rintro ⟨i, hi, hz, hp⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact Or.inl ⟨i, hi, hz, hp⟩
      · exact Or.inr ⟨hz, hp⟩

private theorem codeWords_sum {z : V} (hz : z ∈ˢ (cantorCoverCodes : V)) :
    realOfRat (wordWeightSum (codeWords z)) = cantorCoverCost z := by
  classical
  rcases mem_cantorCoverCodes.mp hz with rfl | ⟨s, hs, rfl⟩
  · rw [cantorCover_empty.2.2]
    simp only [codeWords, ite_true, wordWeightSum]
    rfl
  · rw [(cantorCover_tag hs).2.2, cylinderWeight_word hs]
    simp only [codeWords, ite_eq_right (taggedPrefix_ne_empty s),
      pairSecond_kpair, wordWeightSum, Rat.add_zero]

private theorem coverWords_sum {F : V}
    (hF : IsFunctionFrom F omega (cantorCoverCodes : V)) (n : Nat) :
    realOfRat (wordWeightSum (coverWords F n)) =
      ennPartialSum (graph omega (fun i => cantorCoverCost (value F i))) (vnat n) := by
  induction n with
  | zero =>
    rw [show (vnat 0 : V) = empty from rfl, ennPartialSum_zero]
    rfl
  | succ n ih =>
    rw [coverWords, wordWeightSum_append, ← realAdd_realOfRat, ih,
      codeWords_sum (function_value_mem hF (vnat_mem_omega n))]
    change ennAdd _ _ = ennPartialSum _ (vsucc (vnat n))
    rw [ennPartialSum_succ _ (vnat_mem_omega n), value_graph_on _ _ (vnat_mem_omega n)]

private theorem word_lengths_bounded (s : List Bool) (L : List (List Bool)) :
    ∃ N, s.length ≤ N ∧ ∀ p, p ∈ L → p.length ≤ N := by
  induction L with
  | nil => exact ⟨s.length, Nat.le_refl _, fun _ h => (List.not_mem_nil h).elim⟩
  | cons p L ih =>
    obtain ⟨N, hs, hL⟩ := ih
    refine ⟨max N p.length, Nat.le_trans hs (Nat.le_max_left ..), ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Nat.le_max_right ..
    · exact Nat.le_trans (hL q hq) (Nat.le_max_left ..)

private theorem binaryWord_prefix_completion {s : V} {w : List Bool}
    (hs : s ∈ˢ finiteSequences (vnat 2 : V))
    (hsw : s ⊆ˢ baireExtend (binaryPrefix w) empty)
    (hlen : (binaryWord s).length ≤ w.length) : binaryWord s <+: w := by
  have hw := binaryPrefix_mem (V := V) w
  obtain ⟨n, hn, hfn⟩ := mem_finiteSequences.mp hs
  obtain ⟨m, hm, hfm⟩ := mem_finiteSequences.mp hw
  have hext := mem_cantorSpace.mp (cantorZeroExtend_mem hw)
  have hvals := ((function_subset_iff hfn.1 hext.1).mp hsw).2
  have hsub : s ⊆ˢ binaryPrefix w := by
    apply (function_subset_iff hfn.1 hfm.1).mpr
    have hd : dom s ⊆ˢ dom (binaryPrefix w : V) := by
      rw [binaryWord_dom hs, binaryPrefix_dom]
      exact numeral_subset_iff.mpr hlen
    refine ⟨hd, ?_⟩
    intro i hi
    have hiω : i ∈ˢ (omega : V) := ordinal_omega.transitive _ _ hn (hfn.2.1 ▸ hi)
    rw [hvals i hi, baireExtend_value _ _ hiω, ite_eq_left (hd i hi)]
  rw [← binaryPrefix_word hs] at hsub
  exact binaryPrefix_subset_iff.mp hsub

/-- **Source:** Jech, Chapter 4, finite-cover lower bound for product probability,
p.44. **Statement:** If the first n coded cylinders cover a binary cylinder,
their summed costs are at least the weight of that cylinder.
**Proof:** Encode the finite cover by binary words, refine to one common length,
apply the verified finite binary covering inequality, and transfer rational
weights and their finite sum back to the exact internal real cuts.
**Formalization:** All cover codes, sets, graphs and sums in the conclusion
are the actual internal constructions; zero codes contribute no words or cost.
**Axiom note:** The finite argument uses no Choice principle. -/
theorem cantor_finite_cover_weight {s F n : V}
    (hs : s ∈ˢ finiteSequences (vnat 2 : V))
    (hF : IsFunctionFrom F omega (cantorCoverCodes : V)) (hn : n ∈ˢ (omega : V))
    (hcover : cantorCylinder s ⊆ˢ
      setPrefixUnion (graph omega (fun i => cantorCoverSet (value F i))) n) :
    cantorCylinderWeight s ⊆ˢ
      ennPartialSum (graph omega (fun i => cantorCoverCost (value F i))) n := by
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
  obtain ⟨N, hsN, hLN⟩ := word_lengths_bounded (binaryWord s) (coverWords F k)
  have hwords : ∀ w : List Bool, w.length = N → binaryWord s <+: w →
      ∃ p, p ∈ coverWords F k ∧ p <+: w := by
    intro w hw hsw
    have hwmem := binaryPrefix_mem (V := V) w
    have hsin : s ⊆ˢ binaryPrefix w := by
      rw [← binaryPrefix_word hs]
      exact binaryPrefix_subset_iff.mpr hsw
    have hpoint : baireExtend (binaryPrefix w) empty ∈ˢ cantorCylinder s :=
      mem_cantorCylinder.mpr ⟨cantorZeroExtend_mem hwmem,
        Subset.trans hsin (subset_baireExtend
          (binarySequences_subset_natural _ hwmem) empty_mem_omega)⟩
    obtain ⟨i, hi, hpoint⟩ := mem_setPrefixUnion.mp (hcover _ hpoint)
    obtain ⟨j, hj, rfl⟩ := mem_finiteOrdinal_iff.mp hi
    rw [value_graph_on _ _ (vnat_mem_omega j)] at hpoint
    have hz := function_value_mem hF (vnat_mem_omega j)
    rcases mem_cantorCoverCodes.mp hz with hzero | ⟨t, ht, htag⟩
    · rw [hzero, cantorCover_empty.2.1] at hpoint
      exact (not_mem_empty _ hpoint).elim
    have hp : binaryWord t ∈ coverWords F k := by
      apply coverWords_mem.mpr
      refine ⟨j, hj, ?_, ?_⟩
      · rw [htag]
        exact taggedPrefix_ne_empty t
      · rw [htag, pairSecond_kpair]
    refine ⟨binaryWord t, hp, ?_⟩
    rw [htag, (cantorCover_tag ht).2.1] at hpoint
    apply binaryWord_prefix_completion ht (mem_cantorCylinder.mp hpoint).2
    rw [hw]
    exact hLN _ hp
  have hbound := rationalCut_mono (V := V)
    (word_cover_weight N (coverWords F k) (binaryWord s) hsN hwords)
  rw [← cylinderWeight_word hs, coverWords_sum hF k] at hbound
  exact hbound

/-!
## Passing from finite covers to countable covers

Each binary cylinder is closed in compact Cantor space, and hence is
compact. The coded cylinders are open, including the empty-set code.
Consequently, a countable coded cover already covers its target
cylinder in some finite initial part. Its finite cost is bounded by
the full nonnegative series, so the same lower bound holds for every
countable cover.

This is the calibration step for the outer measure. Covering a
cylinder by itself and padding with empty codes gives the opposite
inequality. Once the outer measure is formed, its value on a cylinder
is therefore exactly the prescribed dyadic weight.
-/

/-- **Source:** Jech, Chapter 4, compact cylinder calibration for product probability,
p.44. **Statement:** Every finite-prefix binary cylinder is compact.
**Proof:** It is closed in the already proved compact Cantor space.
**Formalization:** Uses the actual ambient topology and internal compact-cover definition. -/
theorem cantorCylinder_compact {s : V} (hs : s ∈ˢ finiteSequences (vnat 2 : V)) :
    IsCompactSet cantorTopology cantorSpace (cantorCylinder s) :=
  cantor_compact.closed_subset (cantorCylinder_closed hs) sep_subset

/-- **Source:** Jech, Chapter 4, openness of cylinder-cover generators, p.44.
**Statement:** Every permitted cover code represents an open subset of Cantor space.
**Proof:** The empty set is open, and tagged codes represent basic cylinders.
**Formalization:** Includes the zero-padding case required by countable covers. -/
theorem cantorCover_open {z : V} (hz : z ∈ˢ (cantorCoverCodes : V)) :
    cantorCoverSet z ∈ˢ (cantorTopology : V) := by
  rcases mem_cantorCoverCodes.mp hz with rfl | ⟨s, hs, rfl⟩
  · rw [cantorCover_empty.2.1]
    exact cantor_isTopology.empty_mem
  · rw [(cantorCover_tag hs).2.1]
    exact cantorCylinder_open hs

/-- **Source:** Jech, Chapter 4, countable-cover lower bound for product probability,
p.44. **Statement:** Every countable coded-cylinder cover of a binary cylinder
has total cost at least its assigned weight.
**Proof:** Compactness extracts a finite initial subcover; the finite bound and
the inclusion of partial sums in the whole series give the result.
**Formalization:** The cover and cost sequence are internal omega-domain graphs.
**Axiom note:** Compactness here was proved by explicit binary-tree recursion;
no countable-choice hypothesis is needed for this lower bound. -/
theorem cantor_countable_cover_weight {s F : V}
    (hs : s ∈ˢ finiteSequences (vnat 2 : V))
    (hF : IsFunctionFrom F omega (cantorCoverCodes : V))
    (hcover : cantorCylinder s ⊆ˢ
      sUnion (ran (graph omega (fun i => cantorCoverSet (value F i))))) :
    cantorCylinderWeight s ⊆ˢ
      ennSum (graph omega (fun i => cantorCoverCost (value F i))) := by
  have hO : IsFunctionFrom (graph omega (fun i => cantorCoverSet (value F i)))
      omega (cantorTopology : V) :=
    graph_isFunctionFrom (fun _ hi => cantorCover_open (function_value_mem hF hi))
  obtain ⟨n, hn, hfinite⟩ :=
    compact_countable_cover_prefix (cantorCylinder_compact hs) hO hcover
  exact Subset.trans (cantor_finite_cover_weight hs hF hn hfinite)
    (ennPartialSum_subset_sum hn)

private theorem cylinderWeight_append {s : V}
    (hs : s ∈ˢ finiteSequences (vnat 2 : V)) (a : V) :
    cantorCylinderWeight (sequenceAppend s (dom s) a) =
      realOfRat (1 / (2 ^ (naturalValue (dom s) + 1))) := by
  obtain ⟨n, hn, hf⟩ := mem_finiteSequences.mp hs
  have hseq : IsSequence s (dom s) := ⟨hf.2.1.symm ▸ ordinal_natural hn, hf.1, rfl⟩
  rw [cantorCylinderWeight, (hseq.append a).2.2]
  obtain ⟨k, hk⟩ := mem_omega_iff.mp hn
  rw [hf.2.1, hk]
  change realOfRat (1 / (2 ^ naturalValue (vnat (k+1) : V))) =
    realOfRat (1 / (2 ^ (naturalValue (vnat k : V) + 1)))
  rw [naturalValue_vnat, naturalValue_vnat]

/-- **Source:** Jech, Chapter 4, consistency of binary cylinder probabilities,
p.44. **Statement:** The weights of the two one-bit children add to the
weight of their parent cylinder.
**Proof:** Appending a bit increases the natural length by one, so both
weights are half the parent's rational weight.
**Formalization:** The identity is in the actual internal real addition,
using the same sequenceAppend and cylinder weight as the covering theorem. -/
theorem cantorCylinderWeight_children {s : V}
    (hs : s ∈ˢ finiteSequences (vnat 2 : V)) :
    ennAdd (cantorCylinderWeight (sequenceAppend s (dom s) empty))
      (cantorCylinderWeight (sequenceAppend s (dom s) (vsucc empty))) =
      cantorCylinderWeight s := by
  rw [cylinderWeight_append hs empty, cylinderWeight_append hs (vsucc empty)]
  change realAdd _ _ = realOfRat _
  rw [realAdd_realOfRat]
  congr 1
  rw [Rat.pow_succ, Rat.div_def, Rat.inv_mul_rev]
  grind

end Jech.Chapter04
