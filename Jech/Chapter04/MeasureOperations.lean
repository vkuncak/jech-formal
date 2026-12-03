import Jech.Chapter04.Caratheodory

/-!
# Null exceptions and transporting a measure

## Changes on sets of measure zero

The probability construction will use a coding that is exact away from
a countable exceptional set. Once singletons have outer measure zero,
that exceptional set is null. Completeness then makes every one of its
subsets measurable, so an arbitrary specified extension of the coding
across those exceptional points does not change the resulting values.

There is no countable selection hidden in this step. An injection of
the exceptional set into omega already supplies a single enumeration
of its singletons, with empty sets at unused indices. Countable
subadditivity applies to this actual graph. Likewise, changing a set
on a null set uses only finite unions, differences, and completeness.

<details class="proof" markdown="1">
<summary>Countable null sets and null modifications</summary>

Invert an injection of a countable set into omega on its range, and
put the singleton of that inverse value at each occupied index.
Every term has value zero, and the union contains the original set;
outer subadditivity and nonnegativity give value zero for the union
and for the original set. If two sets agree outside a null set,
each is contained in the other together with that null set. Binary
subadditivity proves equality of their outer values. Measurability
is preserved because the common outside part is measurable and the
remaining part is a subset of a null set.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, null exceptions in completing the
product probability, p.44. **Statement:** An at most countable carrier
subset is outer-null if each of its singletons is outer-null.
**Proof:** The inverse of one injection into omega gives a sequence
of null singletons padded by empty sets; use countable subadditivity.
**Formalization:** The witness sequence is an actual internal graph.
**Axiom note:** No additional CountableChoice premise is needed once
the outer measure and the countability witness have been supplied. -/
theorem IsOuterMeasure.countable_null {m X A : V} (hm : IsOuterMeasure m X)
    (hAX : A ⊆ˢ X) (hA : AtMostCountable A)
    (hpoint : ∀ x, x ∈ˢ A → value m (sing x) = realZero) :
    value m A = realZero := by
  classical
  obtain ⟨f, hf⟩ := hA.cardinalLE
  have hfR : IsBijectionFrom f A (ran f) :=
    ⟨⟨hf.1.1, hf.1.2.1, Subset.refl _⟩, hf.2, rfl⟩
  have hi := inverse_isBijectionFrom hfR
  let F : V := graph omega (fun n => if n ∈ˢ ran f then sing (value (inverse f) n) else empty)
  have hF : IsFunctionFrom F omega (power X) := by
    apply graph_isFunctionFrom
    intro n _
    by_cases hn : n ∈ˢ ran f
    · rw [ite_eq_left hn]
      exact mem_power.mpr (fun x hx => mem_sing.mp hx ▸ hAX _ (function_value_mem hi.1 hn))
    · rw [ite_eq_right hn]
      exact mem_power.mpr (empty_subset X)
  have hcover : A ⊆ˢ sUnion (ran F) := by
    intro x hx
    have hxf : x ∈ˢ dom f := hf.1.2.1.symm ▸ hx
    have hn := value_mem_ran hf.1.1 hxf
    have hnω := function_value_mem hf.1 hx
    have hv : value (inverse f) (value f x) = x :=
      value_inverse_of_pair hf.2 (pair_value_mem hf.1.1 hxf)
    have hterm : value F (value f x) = sing x := by
      rw [value_graph_on _ _ hnω, ite_eq_left hn, hv]
    refine mem_sUnion.mpr ⟨sing x, ?_, mem_sing.mpr rfl⟩
    rw [← hterm]
    exact value_mem_ran hF.1 (hF.2.1.symm ▸ hnω)
  have hzero : ennSum (graph omega (fun n => value m (value F n))) = realZero := by
    apply (ennSum_eq_zero_iff (hm.sequence_function hF)).mpr
    intro n hn
    rw [value_graph_on _ _ hn, value_graph_on _ _ hn]
    by_cases hnf : n ∈ˢ ran f
    · rw [ite_eq_left hnf]
      exact hpoint _ (function_value_mem hi.1 hnf)
    · rw [ite_eq_right hnf, hm.empty_eq]
  have h := Subset.trans
    (hm.monotone A _ hAX (setSequenceUnion_subset hF) hcover)
    (hm.countable_subadd F hF)
  rw [hzero] at h
  exact Subset.antisymm h (enn_nonnegative (hm.value_mem hAX))

/-- **Source:** Jech, Chapter 4, completion and null exceptions, pp.42,44.
**Statement:** Adding a null set does not change outer value.
**Proof:** Monotonicity supplies one inclusion; binary subadditivity
and addition of zero supply the other.
**Formalization:** Finite and infinite outer values are both allowed. -/
theorem IsOuterMeasure.union_null {m X A N : V} (hm : IsOuterMeasure m X)
    (hA : A ⊆ˢ X) (hN : N ⊆ˢ X) (hzero : value m N = realZero) :
    value m (binUnion A N) = value m A := by
  apply Subset.antisymm
  · have h := hm.binary_subadd hA hN
    rwa [hzero, ennAdd_zero (hm.value_mem hA)] at h
  · exact hm.monotone _ _ hA
      (fun x hx => (mem_binUnion.mp hx).elim (hA x) (hN x))
      (fun _ hx => mem_binUnion.mpr (Or.inl hx))

/-- **Source:** Jech, Chapter 4, invariance under null modifications,
pp.42,44. **Statement:** Two carrier subsets that agree outside a
null set have the same outer value.
**Proof:** Each is contained in the other with the null set adjoined.
**Formalization:** The hypothesis is pointwise agreement on the
specified complement and requires no symmetric-difference primitive. -/
theorem IsOuterMeasure.eq_of_agree_off_null {m X A B N : V}
    (hm : IsOuterMeasure m X) (hA : A ⊆ˢ X) (hB : B ⊆ˢ X)
    (hN : N ⊆ˢ X) (hzero : value m N = realZero)
    (he : ∀ x, x ∈ˢ X → ¬ x ∈ˢ N → (x ∈ˢ A ↔ x ∈ˢ B)) :
    value m A = value m B := by
  classical
  have hAB : A ⊆ˢ binUnion B N := by
    intro x hx
    by_cases hxN : x ∈ˢ N
    · exact mem_binUnion.mpr (Or.inr hxN)
    · exact mem_binUnion.mpr (Or.inl ((he x (hA x hx) hxN).mp hx))
  have hBA : B ⊆ˢ binUnion A N := by
    intro x hx
    by_cases hxN : x ∈ˢ N
    · exact mem_binUnion.mpr (Or.inr hxN)
    · exact mem_binUnion.mpr (Or.inl ((he x (hB x hx) hxN).mpr hx))
  apply Subset.antisymm
  · have h := hm.monotone _ _ hA
      (fun x hx => (mem_binUnion.mp hx).elim (hB x) (hN x)) hAB
    rwa [hm.union_null hB hN hzero] at h
  · have h := hm.monotone _ _ hB
      (fun x hx => (mem_binUnion.mp hx).elim (hA x) (hN x)) hBA
    rwa [hm.union_null hA hN hzero] at h

/-- **Source:** Jech, Chapter 4, completed measurable families,
pp.42,44. **Statement:** A carrier subset agreeing with a measurable
set outside an outer-null set is measurable.
**Proof:** Its common outside part is a measurable difference, and
its remaining part is a subset of the null set.
**Formalization:** Uses the proved completeness of the actual
Caratheodory family, without assuming a completed extension. -/
theorem IsCaratheodoryMeasurable.of_agree_off_null {m X A B N : V}
    (hm : IsOuterMeasure m X) (hA : IsCaratheodoryMeasurable m X A)
    (hB : B ⊆ˢ X) (hN : N ⊆ˢ X) (hzero : value m N = realZero)
    (he : ∀ x, x ∈ˢ X → ¬ x ∈ˢ N → (x ∈ˢ A ↔ x ∈ˢ B)) :
    IsCaratheodoryMeasurable m X B := by
  classical
  have hM := (caratheodory_sigmaAlgebra hm).toIsSetAlgebra
  have hNm := mem_caratheodorySets.mpr (hm.null_subset hN hzero (Subset.refl N)).1
  have hD := hM.diff_mem (mem_caratheodorySets.mpr hA) hNm
  have hI := mem_caratheodorySets.mpr (hm.null_subset hN hzero (inter_subset_right B N)).1
  have hU := hM.union_mem hD hI
  have heq : binUnion (diff A N) (inter B N) = B := by
    apply ext
    intro x
    constructor
    · intro hx
      rcases mem_binUnion.mp hx with hx | hx
      · obtain ⟨hxA, hxN⟩ := mem_diff.mp hx
        exact (he x (hA.1 x hxA) hxN).mp hxA
      · exact (mem_inter.mp hx).1
    · intro hx
      by_cases hxN : x ∈ˢ N
      · exact mem_binUnion.mpr (Or.inr (mem_inter.mpr ⟨hx, hxN⟩))
      · exact mem_binUnion.mpr (Or.inl
          (mem_diff.mpr ⟨(he x (hB x hx) hxN).mpr hx, hxN⟩))
  rw [heq] at hU
  exact mem_caratheodorySets.mp hU

/-!
## Transporting a measure by taking inverse images

Let a specified function send the measured carrier $X$ into $Y$.
Declare a subset of $Y$ measurable precisely when its inverse image
is measurable in $X$, and assign it the measure of that inverse image.
This is the **pushforward measure**. It records the distribution of
the output of the function.

Inverse images preserve complements, unions, and disjointness. These
identities prove the sigma-algebra and countable-additivity laws for
the new graphs. A probability measure stays a probability measure,
because the inverse image of the whole target is the whole source.
A complete source measure also produces a complete target measure
on this full inverse-image family. No surjectivity or injectivity
assumption is needed for these assertions.

<details class="proof" markdown="1">
<summary>Verification of the transported measure</summary>

Given a sequence of target sets, form the actual sequence of their
inverse images by Replacement. Its union is the inverse image of
the original union. If the target sets are disjoint, any point in
two inverse images would have its one function value in two target
sets, so the inverse images are disjoint. Countable additivity of
the source measure therefore gives countable additivity on the
target. For completeness, the inverse image of a subset of a null
set is a subset of its null inverse image. Completeness on the source
puts that smaller inverse image in the measurable family.

</details>
-/

/-- **Source:** Jech, Chapter 4, transfer of the probability construction,
p.44. **Definition:** The target measurable family consists of precisely
the carrier subsets with measurable inverse image.
**Rationale:** This is the largest natural domain of the specified
pushforward construction.
**Formalization:** Separation on the actual target power set forms the family. -/
noncomputable def pushforwardMeasurableSets (f M Y : V) : V :=
  sep (power Y) (fun A => inverseImage f A ∈ˢ M)

/-- **Source:** Jech, Chapter 4, inverse-image measurable sets, p.44.
**Statement:** Membership is exactly target inclusion and source
measurability of the inverse image.
**Proof:** Unpack Separation and Power Set.
**Formalization:** Both carrier and measurability clauses are retained. -/
theorem mem_pushforwardMeasurableSets {f M Y A : V} :
    A ∈ˢ pushforwardMeasurableSets f M Y ↔ A ⊆ˢ Y ∧ inverseImage f A ∈ˢ M := by
  constructor
  · intro h
    exact ⟨mem_power.mp (mem_sep.mp h).1, (mem_sep.mp h).2⟩
  · intro h
    exact mem_sep.mpr ⟨mem_power.mpr h.1, h.2⟩

/-- **Source:** Jech, Chapter 4, measurable families in the probability
construction, p.44. **Statement:** The full inverse-image measurable
family is a sigma-algebra on the target.
**Proof:** Inverse images preserve the whole set, relative complements,
binary unions, and unions of actual countable sequences.
**Formalization:** The sequence of inverse images is `mapFamily` from
the already proved internal sigma-algebra construction. -/
theorem pushforward_sigmaAlgebra {f M X Y : V} (hf : IsFunctionFrom f X Y)
    (hM : IsSigmaAlgebra M X) : IsSigmaAlgebra (pushforwardMeasurableSets f M Y) Y := by
  refine ⟨⟨sep_subset, ?_, ?_, ?_⟩, ?_⟩
  · exact mem_pushforwardMeasurableSets.mpr ⟨Subset.refl _,
      (preimage_whole hf).symm ▸ hM.whole_mem⟩
  · intro A B hA hB
    obtain ⟨hAY, hAm⟩ := mem_pushforwardMeasurableSets.mp hA
    obtain ⟨hBY, hBm⟩ := mem_pushforwardMeasurableSets.mp hB
    refine mem_pushforwardMeasurableSets.mpr
      ⟨fun x hx => (mem_binUnion.mp hx).elim (hAY x) (hBY x), ?_⟩
    rw [preimage_binUnion hf]
    exact hM.union_mem hAm hBm
  · intro A hA
    refine mem_pushforwardMeasurableSets.mpr ⟨sep_subset, ?_⟩
    rw [preimage_relativeComplement hf]
    exact hM.complement_mem (mem_pushforwardMeasurableSets.mp hA).2
  · intro F hF
    have hFp : IsFunctionFrom F omega (power Y) :=
      ⟨hF.1, hF.2.1, fun A hA => (mem_sep.mp (hF.2.2 A hA)).1⟩
    refine mem_pushforwardMeasurableSets.mpr ⟨setSequenceUnion_subset hFp, ?_⟩
    have hG := mapFamily_isFunctionFrom hF (inverseImage f)
      (fun _ hA => (mem_pushforwardMeasurableSets.mp hA).2)
    have hU := hM.countable_union_mem _ hG
    rw [mapFamily_range hF.1] at hU
    rw [preimage_sUnion hf]
    exact hU

/-- **Source:** Jech, Chapter 4, transported product measure, p.44.
**Definition:** The pushforward graph assigns a target measurable
set the source measure of its inverse image.
**Rationale:** Defines an actual function on the constructed family.
**Formalization:** The values remain internal extended nonnegative cuts. -/
noncomputable def pushforwardMeasure (m M f Y : V) : V :=
  graph (pushforwardMeasurableSets f M Y) (fun A => value m (inverseImage f A))

/-- **Source:** Jech, Chapter 4, evaluation of the transported measure,
p.44. **Statement:** A measurable target set has exactly its inverse
image's source value.
**Proof:** Evaluate the defining graph on its actual domain.
**Formalization:** Values outside the measurable family are not used. -/
theorem pushforwardMeasure_value {m M f Y A : V}
    (hA : A ∈ˢ pushforwardMeasurableSets f M Y) :
    value (pushforwardMeasure m M f Y) A = value m (inverseImage f A) :=
  value_graph_on _ _ hA

/-- **Source:** Jech, Chapter 4, exact measure graph domain, p.44.
**Statement:** The pushforward is a function from its actual target
measurable family into the extended nonnegative values.
**Proof:** A target-family member has source-measurable inverse image.
**Formalization:** Establishes exact domain and the internal range bound. -/
theorem pushforwardMeasure_function {m M f X Y : V} (hm : IsMeasureOn m M X) :
    IsFunctionFrom (pushforwardMeasure m M f Y)
      (pushforwardMeasurableSets f M Y) ennrealSet :=
  graph_isFunctionFrom (fun _ hA =>
    function_value_mem hm.function (mem_pushforwardMeasurableSets.mp hA).2)

private theorem preimage_empty_set {f X Y : V} (hf : IsFunctionFrom f X Y) :
    inverseImage f empty = (empty : V) := eq_empty_iff.mpr (by
  intro x hx
  exact not_mem_empty _ ((preimage_mem_iff hf).mp hx).2)

/-- **Source:** Jech, Chapter 4, genuine probability transfer, p.44.
**Statement:** The pushforward graph is a countably additive measure
on the full inverse-image measurable family.
**Proof:** Transport disjoint sequences by inverse image and apply the
source measure's countable-additivity equality.
**Formalization:** The new family, graph, and all sequences are actual
sets in the same universe, not an assumed external measure object. -/
theorem pushforward_isMeasure {m M f X Y : V} (hm : IsMeasureOn m M X)
    (hf : IsFunctionFrom f X Y) :
    IsMeasureOn (pushforwardMeasure m M f Y) (pushforwardMeasurableSets f M Y) Y := by
  have hM := pushforward_sigmaAlgebra hf hm.sigmaAlgebra
  refine ⟨hM, pushforwardMeasure_function hm, ?_, ?_⟩
  · rw [pushforwardMeasure_value hM.toIsSetAlgebra.empty_mem,
      preimage_empty_set hf, hm.empty_eq]
  · intro F hF hdis
    let G := mapFamily F (inverseImage f)
    have hG : IsFunctionFrom G omega M :=
      mapFamily_isFunctionFrom hF (inverseImage f)
        (fun _ hA => (mem_pushforwardMeasurableSets.mp hA).2)
    have hvG : ∀ n, n ∈ˢ omega → value G n = inverseImage f (value F n) := by
      intro n hn
      change value (graph (dom F) (fun i => inverseImage f (value F i))) n = _
      rw [hF.2.1, value_graph_on _ _ hn]
    have hGdis : IsDisjointSetSequence G := by
      intro i hi j hj hij x hxi hxj
      rw [hvG i hi] at hxi
      rw [hvG j hj] at hxj
      exact hdis i hi j hj hij _ ((preimage_mem_iff hf).mp hxi).2
        ((preimage_mem_iff hf).mp hxj).2
    have hUnion : inverseImage f (sUnion (ran F)) = sUnion (ran G) := by
      rw [preimage_sUnion hf]
      change _ = sUnion (ran (mapFamily F (inverseImage f)))
      rw [mapFamily_range hF.1]
    rw [pushforwardMeasure_value (hM.countable_union_mem F hF), hUnion,
      hm.countable_add G hG hGdis]
    apply congrArg ennSum
    apply graph_congr_on
    intro n hn
    rw [hvG n hn, pushforwardMeasure_value (function_value_mem hF hn)]

/-- **Source:** Jech, Chapter 4, completed probability extension,
p.44. **Statement:** The full pushforward of a complete measure is
a complete measure.
**Proof:** The inverse image of a subset of a null measurable set
is a subset of its null inverse image.
**Formalization:** Completeness is proved for the actual full target
family, rather than asserted for its Borel restriction. -/
theorem pushforward_complete {m M f X Y : V} (hm : IsCompleteMeasureOn m M X)
    (hf : IsFunctionFrom f X Y) :
    IsCompleteMeasureOn (pushforwardMeasure m M f Y) (pushforwardMeasurableSets f M Y) Y := by
  refine ⟨pushforward_isMeasure hm.1 hf, ?_⟩
  intro A hA hzero B hBA
  obtain ⟨hAY, hAm⟩ := mem_pushforwardMeasurableSets.mp hA
  rw [pushforwardMeasure_value hA] at hzero
  refine mem_pushforwardMeasurableSets.mpr ⟨Subset.trans hBA hAY, ?_⟩
  apply hm.2 _ hAm hzero
  intro x hx
  obtain ⟨hxX, hv⟩ := (preimage_mem_iff hf).mp hx
  exact (preimage_mem_iff hf).mpr ⟨hxX, hBA _ hv⟩

/-- **Source:** Jech, Chapter 4, probability normalization, p.44.
**Statement:** The pushforward of a probability measure is a
probability measure on the target.
**Proof:** The whole target has the whole source as inverse image.
**Formalization:** Totality on the declared source is used explicitly. -/
theorem pushforward_probability {m M f X Y : V} (hm : IsProbabilityMeasureOn m M X)
    (hf : IsFunctionFrom f X Y) :
    IsProbabilityMeasureOn (pushforwardMeasure m M f Y) (pushforwardMeasurableSets f M Y) Y := by
  refine ⟨pushforward_isMeasure hm.1 hf, ?_⟩
  rw [pushforwardMeasure_value (pushforward_sigmaAlgebra hf hm.1.sigmaAlgebra).whole_mem,
    preimage_whole hf, hm.2]

/-- **Source:** Jech, Chapter 4, Borel probability on sequence space,
p.44. **Statement:** If every open target set has measurable inverse
image, every Borel target set belongs to the pushforward family.
**Proof:** Apply the universal property of the generated Borel sigma-algebra.
**Formalization:** Open-set measurability is verified for the eventual
coding map; it is not replaced by a measure existence assumption. -/
theorem pushforward_borel {f M X Y T : V} (hf : IsFunctionFrom f X Y)
    (hM : IsSigmaAlgebra M X) (hT : IsTopologyOn T Y)
    (hopen : ∀ U, U ∈ˢ T → inverseImage f U ∈ˢ M) :
    borelSets T Y ⊆ˢ pushforwardMeasurableSets f M Y :=
  borel_minimal (pushforward_sigmaAlgebra hf hM) (fun U hU =>
    mem_pushforwardMeasurableSets.mpr ⟨hT.open_subset hU, hopen U hU⟩)

end Jech.Chapter04
