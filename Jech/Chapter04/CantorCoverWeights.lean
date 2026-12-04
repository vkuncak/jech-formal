import Jech.Chapter04.CantorSpace
import Jech.Chapter04.DyadicCylinderWeightsBridge
import Jech.Chapter02.FiniteOrdinalArithmetic
import Jech.Chapter04.NonnegativeSeries
import Jech.Chapter04.CompactCovers
import Jech.Chapter04.CompactHomeomorphisms

/-!
# The cost of covering binary cylinders

A binary prefix of length $n$ fixes $n$ independent two-way decisions,
so its fair-cylinder weight is $2^{-n}$. The empty prefix fixes no
decisions and has weight one. Splitting a prefix into its two
one-bit extensions splits its weight into two equal halves.

For finite covers this splitting law gives the lower bound. A
cover member whose prefix is an initial segment of the target
already has sufficient weight. Otherwise, separate the
members useful to each of the target's two immediate children.
The two groups are disjoint. Recurse at those longer target prefixes
until the finite common bound for all the cover lengths is reached.
Zero-cost padding keeps every indexed subcover on its original
internal domain.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, binary cylinder weights, p.44.
**Definition:** A cylinder receives the dyadic cut at the internal length of its prefix, with the unit as fallback outside natural domains.
**Rationale:** Each specified binary position halves the weight.
**Formalization:** The exponent is the actual domain of the prefix graph. -/
noncomputable def cantorCylinderWeight (s : V) : V := by
  classical
  exact if dom s ∈ˢ (omega : V) then dyadicCylinderCut (dom s) else realOne

/-- **Source:** Jech, Chapter 4, binary cylinder weights, p.44.
**Statement:** A prefix of natural domain has the corresponding ordinal dyadic cut as its weight.
**Proof:** Its domain passes the internal natural-length test.
**Formalization:** Used on finite binary prefixes and their immediate extensions. -/
theorem cantorCylinderWeight_of_domain {s : V} (hs : dom s ∈ˢ (omega : V)) :
    cantorCylinderWeight s = dyadicCylinderCut (dom s) := by
  classical
  rw [cantorCylinderWeight, ite_eq_left hs]

/-- **Source:** Jech, Chapter 4, numerical binary cylinder weights, p.44.
**Statement:** The internal cylinder weight agrees with the numerical reciprocal power rule.
**Proof:** Natural lengths use the dyadic comparison and all other domains give the unit in both formulas.
**Formalization:** The numerical value is recovered from the same internal weight. -/
theorem cantorCylinderWeight_numerical (s : V) :
    cantorCylinderWeight s = realOfRat (1 / (2 ^ naturalValue (dom s))) := by
  classical
  by_cases hn : dom s ∈ˢ (omega : V)
  · rw [cantorCylinderWeight_of_domain hn, dyadicCylinderCut_numeral hn]
  · have hzero : naturalValue (dom s) = 0 := by
      rw [naturalValue, dite_eq_right (fun ⟨n, he⟩ => hn (he.symm ▸ vnat_mem_omega n))]
    rw [cantorCylinderWeight, ite_eq_right hn, hzero]
    exact dyadicCylinderCut_zero.symm.trans (dyadicCylinderCut_numeral empty_mem_omega) |>.trans (by
      rw [show naturalValue (empty : V) = 0 from naturalValue_vnat 0])

/-- **Source:** Jech, Chapter 4, positive cylinder probabilities, p.44.
**Statement:** Every cylinder weight is a finite, strictly positive real.
**Proof:** Every dyadic cut and the fallback unit are positive real members.
**Formalization:** The positivity statement uses the internal real order. -/
theorem cantorCylinderWeight_pos (s : V) :
    cantorCylinderWeight s ∈ˢ (realSet : V) ∧ RealLT realZero (cantorCylinderWeight s) := by
  classical
  by_cases hn : dom s ∈ˢ (omega : V)
  · rw [cantorCylinderWeight_of_domain hn]
    exact ⟨dyadicCylinderCut_mem hn, dyadicCylinderCut_pos hn⟩
  · rw [cantorCylinderWeight, ite_eq_right hn]
    exact ⟨real_zero_one_mem.2, (real_orderedField (V := V)).zero_lt_one⟩

/-- **Source:** Jech, Chapter 4, nonnegative cylinder probabilities, p.44.
**Statement:** Cylinder weights belong to the internal extended nonnegative carrier.
**Proof:** Their finite real values are positive.
**Formalization:** This gives the codomain condition for the cost graph. -/
theorem cantorCylinderWeight_mem (s : V) :
    cantorCylinderWeight s ∈ˢ (ennrealSet : V) :=
  mem_ennrealSet.mpr (Or.inl ⟨(cantorCylinderWeight_pos s).1,
    (cantorCylinderWeight_pos s).2.1⟩)

private theorem binaryPrefix_dom_mem {s : V} (hs : s ∈ˢ finiteSequences (vnat 2 : V)) :
    dom s ∈ˢ (omega : V) := by
  obtain ⟨n, hn, h⟩ := mem_finiteSequences.mp hs
  exact h.2.1.symm ▸ hn

private theorem binaryPrefix_sequence {s : V} (hs : s ∈ˢ finiteSequences (vnat 2 : V)) :
    IsSequence s (dom s) := by
  obtain ⟨n, hn, h⟩ := mem_finiteSequences.mp hs
  exact ⟨h.2.1.symm ▸ ordinal_natural hn, h.1, rfl⟩

/-- **Source:** Jech, Chapter 4, probability normalization, p.44.
**Statement:** The cylinder with empty prefix has weight one.
**Proof:** Its domain and dyadic length are zero.
**Formalization:** The empty prefix denotes all Cantor points. -/
theorem cantorCylinderWeight_empty : cantorCylinderWeight (empty : V) = realOne := by
  have hd : dom (empty : V) = empty := eq_empty_iff.mpr (by
    intro x hx
    obtain ⟨y, hy⟩ := mem_dom.mp hx
    exact not_mem_empty _ hy)
  rw [cantorCylinderWeight_of_domain (hd.symm ▸ empty_mem_omega), hd, dyadicCylinderCut_zero]

private theorem cylinderWeight_append {s : V}
    (hs : s ∈ˢ finiteSequences (vnat 2 : V)) (a : V) :
    cantorCylinderWeight (sequenceAppend s (dom s) a) = dyadicCylinderCut (vsucc (dom s)) := by
  have hd := ((binaryPrefix_sequence hs).append a).2.2
  rw [cantorCylinderWeight_of_domain (hd.symm ▸ vsucc_mem_omega (binaryPrefix_dom_mem hs)), hd]

/-- **Source:** Jech, Chapter 4, consistency of binary cylinder probabilities, p.44.
**Statement:** The weights of two immediate binary children add to the weight of their parent.
**Proof:** Both children have the successor of the parent length, so ordinal dyadic doubling gives the parent weight.
**Formalization:** The equality concerns the actual real cuts of the actual internal prefix graphs. -/
theorem cantorCylinderWeight_children {s : V}
    (hs : s ∈ˢ finiteSequences (vnat 2 : V)) :
    ennAdd (cantorCylinderWeight (sequenceAppend s (dom s) empty))
      (cantorCylinderWeight (sequenceAppend s (dom s) (vsucc empty))) =
      cantorCylinderWeight s := by
  have hn := binaryPrefix_dom_mem hs
  rw [cylinderWeight_append hs empty, cylinderWeight_append hs (vsucc empty),
    cantorCylinderWeight_of_domain hn]
  exact dyadicCylinderCut_double hn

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

private noncomputable def coverPrefixSets (F : V) : V :=
  graph omega (fun i => cantorCoverSet (value F i))

private noncomputable def coverPrefixCosts (F : V) : V :=
  graph omega (fun i => cantorCoverCost (value F i))

private theorem coverPrefixCosts_function {F : V} (hF : IsFunctionFrom F omega (cantorCoverCodes : V)) :
    IsFunctionFrom (coverPrefixCosts F) omega ennrealSet :=
  graph_isFunctionFrom (fun _ hi => (cantorCover_typed (function_value_mem hF hi)).2)

private theorem binaryPrefix_subset_of_domains {s t f : V}
    (hs : s ∈ˢ finiteSequences (vnat 2 : V)) (ht : t ∈ˢ finiteSequences (vnat 2 : V))
    (hf : IsFunction f) (hsf : s ⊆ˢ f) (htf : t ⊆ˢ f) (hle : dom s ⊆ˢ dom t) : s ⊆ˢ t := by
  have hS := (binaryPrefix_sequence hs).2.1
  have hT := (binaryPrefix_sequence ht).2.1
  have hsv := (function_subset_iff hS hf).mp hsf
  have htv := (function_subset_iff hT hf).mp htf
  exact (function_subset_iff hS hT).mpr ⟨hle, fun i hi =>
    (hsv.2 i hi).trans (htv.2 i (hle i hi)).symm⟩

private theorem coverPrefix_hit {f F n : V}
    (hF : IsFunctionFrom F omega (cantorCoverCodes : V)) (hn : n ∈ˢ (omega : V))
    (hf : f ∈ˢ setPrefixUnion (coverPrefixSets F) n) :
    ∃ i, i ∈ˢ n ∧ ∃ t, t ∈ˢ finiteSequences (vnat 2 : V) ∧
      value F i = kpair (vsucc empty) t ∧ t ⊆ˢ f := by
  obtain ⟨i, hi, h⟩ := mem_setPrefixUnion.mp hf
  have hiω := omega_transitive n i hn hi
  rw [coverPrefixSets, value_graph_on _ _ hiω] at h
  rcases mem_cantorCoverCodes.mp (function_value_mem hF hiω) with hzero | ⟨t, ht, htag⟩
  · rw [hzero, cantorCover_empty.2.1] at h
    exact (not_mem_empty f h).elim
  · rw [htag, (cantorCover_tag ht).2.1] at h
    exact ⟨i, hi, t, ht, htag, (mem_cantorCylinder.mp h).2⟩

private def shortCoverPrefix (s F n : V) : Prop :=
  ∃ i, i ∈ˢ n ∧ ∃ t, t ∈ˢ finiteSequences (vnat 2 : V) ∧
    value F i = kpair (vsucc empty) t ∧ t ⊆ˢ s

private theorem shortCoverPrefix_weight {s F n : V}
    (hs : s ∈ˢ finiteSequences (vnat 2 : V))
    (hF : IsFunctionFrom F omega (cantorCoverCodes : V))
    (hn : n ∈ˢ (omega : V)) (hshort : shortCoverPrefix s F n) :
    cantorCylinderWeight s ⊆ˢ ennPartialSum (coverPrefixCosts F) n := by
  obtain ⟨i, hi, t, ht, htag, hts⟩ := hshort
  have hiω := omega_transitive n i hn hi
  have hA := coverPrefixCosts_function hF
  have hcost : value (coverPrefixCosts F) i = cantorCylinderWeight t := by
    rw [coverPrefixCosts, value_graph_on _ _ hiω, htag, (cantorCover_tag ht).2.2]
  have hterm : value (coverPrefixCosts F) i ⊆ˢ ennPartialSum (coverPrefixCosts F) (vsucc i) := by
    rw [ennPartialSum_succ _ hiω]
    exact subset_ennAdd_right (ennPartialSum_mem hA hiω) (function_value_mem hA hiω)
  have hweights : cantorCylinderWeight s ⊆ˢ cantorCylinderWeight t := by
    rw [cantorCylinderWeight_of_domain (binaryPrefix_dom_mem hs),
      cantorCylinderWeight_of_domain (binaryPrefix_dom_mem ht)]
    exact dyadicCylinderCut_antitone (binaryPrefix_dom_mem ht) (binaryPrefix_dom_mem hs) (dom_mono hts)
  rw [hcost] at hterm
  exact hweights.trans (hterm.trans (ennPartialSum_mono hA (vsucc_mem_omega hiω) hn
    ((ordinal_natural hn).succ_subset_iff.mpr hi)))

private def coverPrefixed (F u i : V) : Prop :=
  value F i ≠ empty ∧ u ⊆ˢ pairSecond (value F i)

private noncomputable def coverPrune (F u : V) : V := by
  classical
  exact graph omega (fun i => if coverPrefixed F u i then value F i else empty)

private theorem coverPrune_value (F u : V) {i : V} (hi : i ∈ˢ (omega : V)) :
    value (coverPrune F u) i =
      (by classical exact if coverPrefixed F u i then value F i else empty) :=
  value_graph_on _ _ hi

private theorem coverPrune_function {F : V} (hF : IsFunctionFrom F omega (cantorCoverCodes : V)) (u : V) :
    IsFunctionFrom (coverPrune F u) omega cantorCoverCodes := by
  classical
  apply graph_isFunctionFrom
  intro i hi
  split
  · exact function_value_mem hF hi
  · exact cantorCover_empty.1

private theorem coverPrune_covers_child {s F n b : V}
    (hs : s ∈ˢ finiteSequences (vnat 2 : V))
    (hb : b ∈ˢ (vnat 2 : V)) (hF : IsFunctionFrom F omega (cantorCoverCodes : V))
    (hn : n ∈ˢ (omega : V)) (hcover : cantorCylinder s ⊆ˢ setPrefixUnion (coverPrefixSets F) n)
    (hno : ¬ shortCoverPrefix s F n) :
    let u := sequenceAppend s (dom s) b
    cantorCylinder u ⊆ˢ setPrefixUnion (coverPrefixSets (coverPrune F u)) n := by
  classical
  let u := sequenceAppend s (dom s) b
  have hu : u ∈ˢ finiteSequences (vnat 2 : V) := binarySequence_append hs hb
  have hus : s ⊆ˢ u := fun p hp => mem_binUnion.mpr (Or.inl hp)
  change cantorCylinder u ⊆ˢ setPrefixUnion (coverPrefixSets (coverPrune F u)) n
  intro f hf
  have hfC := (mem_cantorCylinder.mp hf).1
  have huf := (mem_cantorCylinder.mp hf).2
  have hsf := hus.trans huf
  obtain ⟨i, hi, t, ht, htag, htf⟩ := coverPrefix_hit hF hn
    (hcover f (mem_cantorCylinder.mpr ⟨hfC, hsf⟩))
  have hTf := (mem_cantorSpace.mp hfC).1
  have hno' : ¬ dom t ⊆ˢ dom s := fun hle =>
    hno ⟨i, hi, t, ht, htag, binaryPrefix_subset_of_domains ht hs hTf htf hsf hle⟩
  have hS := (binaryPrefix_sequence hs).1
  have hT := (binaryPrefix_sequence ht).1
  have hlt : dom s ∈ˢ dom t := by
    rcases hS.trichotomy hT with hlt | he | hgt
    · exact hlt
    · exact (hno' (he ▸ Subset.refl _)).elim
    · exact (hno' (hS.subset_of_mem hgt)).elim
  have hdu : dom u ⊆ˢ dom t := by
    rw [show dom u = vsucc (dom s) from ((binaryPrefix_sequence hs).append b).2.2]
    exact hT.succ_subset_iff.mpr hlt
  have hut := binaryPrefix_subset_of_domains hu ht hTf huf htf hdu
  have hiω := omega_transitive n i hn hi
  have hkeep : coverPrefixed F u i := by
    unfold coverPrefixed
    rw [htag, pairSecond_kpair]
    exact ⟨taggedPrefix_ne_empty t, hut⟩
  apply mem_setPrefixUnion.mpr
  refine ⟨i, hi, ?_⟩
  rw [coverPrefixSets, value_graph_on _ _ hiω, coverPrune_value _ _ hiω, ite_eq_left hkeep,
    htag, (cantorCover_tag ht).2.1]
  exact mem_cantorCylinder.mpr ⟨hfC, htf⟩

private theorem coverPrune_add_children {s F n : V}
    (hF : IsFunctionFrom F omega (cantorCoverCodes : V)) (hn : n ∈ˢ (omega : V)) :
    let s₀ := sequenceAppend s (dom s) empty
    let s₁ := sequenceAppend s (dom s) (vsucc empty)
    ennAdd (ennPartialSum (coverPrefixCosts (coverPrune F s₀)) n)
      (ennPartialSum (coverPrefixCosts (coverPrune F s₁)) n) ⊆ˢ ennPartialSum (coverPrefixCosts F) n := by
  classical
  let s₀ := sequenceAppend s (dom s) empty
  let s₁ := sequenceAppend s (dom s) (vsucc empty)
  let A₀ := coverPrefixCosts (coverPrune F s₀)
  let A₁ := coverPrefixCosts (coverPrune F s₁)
  have hi (i : V) (hiω : i ∈ˢ (omega : V)) :
      value (ennSequenceAdd A₀ A₁) i ⊆ˢ value (coverPrefixCosts F) i := by
    have hdisjoint : coverPrefixed F s₀ i → ¬ coverPrefixed F s₁ i := by
      intro h₀ h₁
      rcases mem_cantorCoverCodes.mp (function_value_mem hF hiω) with he | ⟨t, ht, he⟩
      · exact h₀.1 he
      have hT := (binaryPrefix_sequence ht).2.1
      have ht₀ := h₀.2
      have ht₁ := h₁.2
      rw [he, pairSecond_kpair] at ht₀ ht₁
      have hz := hT.2 (dom s) empty (vsucc empty)
        (ht₀ _ (kpair_mem_sequenceAppend.mpr (Or.inr ⟨rfl, rfl⟩)))
        (ht₁ _ (kpair_mem_sequenceAppend.mpr (Or.inr ⟨rfl, rfl⟩)))
      exact vsucc_ne_empty empty hz.symm
    have ha := (cantorCover_typed (function_value_mem hF hiω)).2
    dsimp only [A₀, A₁]
    simp only [ennSequenceAdd, coverPrefixCosts, value_graph_on _ _ hiω,
      coverPrune_value F s₀ hiω, coverPrune_value F s₁ hiω]
    by_cases h₀ : coverPrefixed F s₀ i
    · rw [ite_eq_left h₀, ite_eq_right (hdisjoint h₀), cantorCover_empty.2.2, ennAdd_zero ha]
      exact Subset.refl _
    · rw [ite_eq_right h₀, cantorCover_empty.2.2]
      by_cases h₁ : coverPrefixed F s₁ i
      · rw [ite_eq_left h₁, ennZero_add ha]
        exact Subset.refl _
      · rw [ite_eq_right h₁, cantorCover_empty.2.2, ennZero_add realZero_mem_ennrealSet]
        exact enn_nonnegative ha
  have h := ennPartialSum_mono_values hi hn
  rwa [ennPartialSum_add] at h

private theorem coverLengths_bounded {F n : V}
    (hF : IsFunctionFrom F omega (cantorCoverCodes : V)) (hn : n ∈ˢ (omega : V)) :
    ∃ k, k ∈ˢ (omega : V) ∧ ∀ i, i ∈ˢ n → ∀ t, t ∈ˢ finiteSequences (vnat 2 : V) →
      value F i = kpair (vsucc empty) t → dom t ⊆ˢ k := by
  refine natural_induction (fun n => ∃ k, k ∈ˢ (omega : V) ∧
    ∀ i, i ∈ˢ n → ∀ t, t ∈ˢ finiteSequences (vnat 2 : V) →
      value F i = kpair (vsucc empty) t → dom t ⊆ˢ k) ?_ ?_ hn
  · exact ⟨empty, empty_mem_omega, fun i hi => (not_mem_empty i hi).elim⟩
  · rintro n hn ⟨k, hk, hbound⟩
    obtain ⟨l, hl, hkl, hlast⟩ :
        ∃ l, l ∈ˢ (omega : V) ∧ k ⊆ˢ l ∧ ∀ t, t ∈ˢ finiteSequences (vnat 2 : V) →
          value F n = kpair (vsucc empty) t → dom t ⊆ˢ l := by
      rcases mem_cantorCoverCodes.mp (function_value_mem hF hn) with hz | ⟨s, hs, he⟩
      · exact ⟨k, hk, Subset.refl _, fun t _ h => (taggedPrefix_ne_empty t (h.symm.trans hz)).elim⟩
      have hsω := binaryPrefix_dom_mem hs
      obtain ⟨l, hl, hkl, hsl⟩ : ∃ l, l ∈ˢ (omega : V) ∧ k ⊆ˢ l ∧ dom s ⊆ˢ l := by
        rcases (ordinal_natural hk).trichotomy (ordinal_natural hsω) with hlt | heq | hgt
        · exact ⟨dom s, hsω, (ordinal_natural hsω).subset_of_mem hlt, Subset.refl _⟩
        · exact ⟨dom s, hsω, heq.symm ▸ Subset.refl _, Subset.refl _⟩
        · exact ⟨k, hk, Subset.refl _, (ordinal_natural hk).subset_of_mem hgt⟩
      refine ⟨l, hl, hkl, fun t _ h => ?_⟩
      have het : s = t := by
        have hpair := congrArg pairSecond (he.symm.trans h)
        rwa [pairSecond_kpair, pairSecond_kpair] at hpair
      exact het ▸ hsl
    refine ⟨l, hl, ?_⟩
    intro i hi t ht he
    rcases mem_vsucc.mp hi with hi | rfl
    · exact (hbound i hi t ht he).trans hkl
    · exact hlast t ht he

private def coverBoundedBy (s F n k : V) : Prop :=
  ∀ i, i ∈ˢ n → ∀ t, t ∈ˢ finiteSequences (vnat 2 : V) →
    value F i = kpair (vsucc empty) t → dom t ⊆ˢ ordinalAdd (dom s) k

private theorem coverPrune_bounded_child {s F n k b : V}
    (hk : k ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V))
    (hs : s ∈ˢ finiteSequences (vnat 2 : V))
    (hbound : coverBoundedBy s F n (vsucc k)) :
    let u := sequenceAppend s (dom s) b
    coverBoundedBy u (coverPrune F u) n k := by
  classical
  let u := sequenceAppend s (dom s) b
  change coverBoundedBy u (coverPrune F u) n k
  intro i hi t ht he
  have hiω := omega_transitive n i hn hi
  rw [coverPrune_value F u hiω] at he
  by_cases hkeep : coverPrefixed F u i
  · rw [ite_eq_left hkeep] at he
    have h := hbound i hi t ht he
    rw [show dom u = vsucc (dom s) from ((binaryPrefix_sequence hs).append b).2.2,
      ordinalAdd_succ_left_finite _ hk, ← ordinalAdd_succ _ (ordinal_natural hk)]
    exact h
  · rw [ite_eq_right hkeep] at he
    exact (taggedPrefix_ne_empty t he.symm).elim

private theorem cantor_finite_cover_bounded {n k : V} (hn : n ∈ˢ (omega : V)) (hk : k ∈ˢ (omega : V)) :
    ∀ s F, s ∈ˢ finiteSequences (vnat 2 : V) → IsFunctionFrom F omega (cantorCoverCodes : V) →
      coverBoundedBy s F n k → cantorCylinder s ⊆ˢ setPrefixUnion (coverPrefixSets F) n →
      cantorCylinderWeight s ⊆ˢ ennPartialSum (coverPrefixCosts F) n := by
  classical
  refine natural_induction (fun k => ∀ s F, s ∈ˢ finiteSequences (vnat 2 : V) →
    IsFunctionFrom F omega (cantorCoverCodes : V) → coverBoundedBy s F n k →
    cantorCylinder s ⊆ˢ setPrefixUnion (coverPrefixSets F) n →
    cantorCylinderWeight s ⊆ˢ ennPartialSum (coverPrefixCosts F) n) ?_ ?_ hk
  · intro s F hs hF hbound hcover
    obtain ⟨f, hf⟩ := cantorCylinder_inhabited hs
    obtain ⟨i, hi, t, ht, he, htf⟩ := coverPrefix_hit hF hn (hcover f hf)
    have h := hbound i hi t ht he
    rw [ordinalAdd_zero] at h
    have hf' := mem_cantorCylinder.mp hf
    have hts := binaryPrefix_subset_of_domains ht hs (mem_cantorSpace.mp hf'.1).1 htf hf'.2 h
    exact shortCoverPrefix_weight hs hF hn ⟨i, hi, t, ht, he, hts⟩
  · intro k hk ih s F hs hF hbound hcover
    by_cases hshort : shortCoverPrefix s F n
    · exact shortCoverPrefix_weight hs hF hn hshort
    · let s₀ := sequenceAppend s (dom s) empty
      let s₁ := sequenceAppend s (dom s) (vsucc empty)
      have h₀ : (empty : V) ∈ˢ vnat 2 := mem_two_iff.mpr (Or.inl rfl)
      have h₁ : vsucc empty ∈ˢ (vnat 2 : V) := mem_two_iff.mpr (Or.inr rfl)
      have hleft := ih s₀ (coverPrune F s₀) (binarySequence_append hs h₀)
        (coverPrune_function hF s₀) (coverPrune_bounded_child hk hn hs hbound)
        (coverPrune_covers_child hs h₀ hF hn hcover hshort)
      have hright := ih s₁ (coverPrune F s₁) (binarySequence_append hs h₁)
        (coverPrune_function hF s₁) (coverPrune_bounded_child hk hn hs hbound)
        (coverPrune_covers_child hs h₁ hF hn hcover hshort)
      have hsum := ennAdd_mono hleft hright
      rw [show ennAdd (cantorCylinderWeight s₀) (cantorCylinderWeight s₁) = cantorCylinderWeight s from
        cantorCylinderWeight_children hs] at hsum
      exact hsum.trans (coverPrune_add_children (s := s) hF hn)

/-- **Source:** Jech, Chapter 4, finite-cover lower bound for product probability, p.44.
**Statement:** If the first n coded cylinders cover a binary cylinder, their summed costs are at least its weight.
**Proof:** Recurse on the finite remaining height. A cover member containing the target suffices, or the two immediate children inherit disjoint indexed subcovers.
**Formalization:** The cover bounds, child extensions, zero padding and partial sums all use actual internal graphs and natural ordinals. -/
theorem cantor_finite_cover_weight {s F n : V}
    (hs : s ∈ˢ finiteSequences (vnat 2 : V))
    (hF : IsFunctionFrom F omega (cantorCoverCodes : V)) (hn : n ∈ˢ (omega : V))
    (hcover : cantorCylinder s ⊆ˢ
      setPrefixUnion (graph omega (fun i => cantorCoverSet (value F i))) n) :
    cantorCylinderWeight s ⊆ˢ
      ennPartialSum (graph omega (fun i => cantorCoverCost (value F i))) n := by
  obtain ⟨k, hk, h⟩ := coverLengths_bounded hF hn
  have hbound : coverBoundedBy s F n k := fun i hi t ht he =>
    (h i hi t ht he).trans (ordinalAdd_right_subset (binaryPrefix_sequence hs).1 (ordinal_natural hk))
  exact cantor_finite_cover_bounded hn hk s F hs hF hbound hcover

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

end Jech.Chapter04
