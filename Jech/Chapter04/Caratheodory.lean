import Jech.Chapter04.OuterMeasure
import Jech.Chapter04.Borel
import Jech.Chapter04.MeasureSequences

/-!
# From outer measure to a complete measure

An outer measure assigns a size to every subset, but it need not add
on disjoint sets. A set $A\subseteq X$ is **Carathéodory measurable**
when it splits every test set without loss:

$$m^*(E)=m^*(E\cap A)+m^*(E\setminus A)
\qquad(E\subseteq X).$$

Outer subadditivity always gives the inequality from left to right.
Measurability asks for the converse as well. The condition is
symmetric in a set and its relative complement. It also survives
finite unions: split a test set first by one measurable set and then
split the remaining piece by the other.

The measurable sets form an actual bounded family in the power set
of $X$. We prove that this family is a sigma-algebra and that the
restriction of the actual outer-measure graph is countably additive
there. Every subset of an outer-null set is measurable, so the
constructed measure is complete. This theorem consumes an established
outer measure; any countable-choice assumption needed to construct
that outer measure remains visible in the earlier theorem supplying it.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, extended measure values, pp. 42, 44.
**Statement:** The outer measure of a carrier subset is an extended
nonnegative value.
**Proof:** Evaluate the actual outer-measure graph at a power-set member.
**Formalization:** Carrier inclusion is required at every measure evaluation. -/
theorem IsOuterMeasure.value_mem {m X A : V} (hm : IsOuterMeasure m X) (hA : A ⊆ˢ X) :
    value m A ∈ˢ (ennrealSet : V) := function_value_mem hm.function (mem_power.mpr hA)

/-- **Source:** Jech, Chapter 4, sequences of outer-measure values,
pp. 42, 44. **Statement:** Evaluating an outer measure on an internal
subset sequence gives an internal nonnegative-value sequence.
**Proof:** Compose the sequence's power-set range with the measure's codomain.
**Formalization:** The result is an actual graph with exact domain omega. -/
theorem IsOuterMeasure.sequence_function {m X F : V} (hm : IsOuterMeasure m X)
    (hF : IsFunctionFrom F omega (power X)) :
    IsFunctionFrom (graph omega (fun n => value m (value F n))) omega ennrealSet :=
  graph_isFunctionFrom (fun _ hn => function_value_mem hm.function (function_value_mem hF hn))

/-- **Source:** Jech, Chapter 4, finite outer-measure subadditivity,
pp. 42, 44. **Statement:** The outer measure of a binary union is at
most the sum of the two outer measures.
**Proof:** Pad the two-set family by empty sets, apply countable
subadditivity, and identify its value series as two one-term spikes.
**Formalization:** Derives finite subadditivity from the actual internal
countable-sequence law, including infinite values. -/
theorem IsOuterMeasure.binary_subadd {m X A B : V} (hm : IsOuterMeasure m X)
    (hA : A ⊆ˢ X) (hB : B ⊆ˢ X) :
    value m (binUnion A B) ⊆ˢ ennAdd (value m A) (value m B) := by
  classical
  let F : V := graph omega (fun n => if n = empty then A else if n = vsucc empty then B else empty)
  have hF : IsFunctionFrom F omega (power X) := by
    apply graph_isFunctionFrom
    intro n _
    split
    · exact mem_power.mpr hA
    · split
      · exact mem_power.mpr hB
      · exact mem_power.mpr (empty_subset X)
  have hFU : sUnion (ran F) = binUnion A B := by
    change sUnion (ran (graph omega (fun n => if n = empty then A else if n = vsucc empty then B else empty))) = _
    rw [ran_graph_eq_image]
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨D, hD, hx⟩ := mem_sUnion.mp hx
      obtain ⟨n, _, rfl⟩ := mem_image.mp hD
      split at hx
      · exact mem_binUnion.mpr (Or.inl hx)
      · split at hx
        · exact mem_binUnion.mpr (Or.inr hx)
        · exact False.elim (not_mem_empty x hx)
    · intro hx
      rcases mem_binUnion.mp hx with hx | hx
      · refine mem_sUnion.mpr ⟨A, mem_image.mpr ⟨empty, empty_mem_omega, ?_⟩, hx⟩
        rw [ite_eq_left rfl]
      · refine mem_sUnion.mpr ⟨B, mem_image.mpr ⟨vsucc empty, vsucc_mem_omega empty_mem_omega, ?_⟩, hx⟩
        rw [ite_eq_right (vsucc_ne_empty empty), ite_eq_left rfl]
  have hAVal := hm.value_mem hA
  have hBVal := hm.value_mem hB
  have hS := ennSequenceAdd_function (ennSpike_function hAVal empty) (ennSpike_function hBVal (vsucc empty))
  have hsum : ennSum (graph omega (fun n => value m (value F n))) =
      ennAdd (value m A) (value m B) := by
    have he : ennSum (graph omega (fun n => value m (value F n))) =
        ennSum (ennSequenceAdd (ennSpike empty (value m A)) (ennSpike (vsucc empty) (value m B))) := by
      apply ennSum_congr (hm.sequence_function hF) hS
      intro n hn
      rw [value_graph_on _ _ hn]
      have hvF : value F n = (if n = empty then A else if n = vsucc empty then B else empty) :=
        value_graph_on _ _ hn
      have hvS : value (ennSequenceAdd (ennSpike empty (value m A)) (ennSpike (vsucc empty) (value m B))) n =
          ennAdd (value (ennSpike empty (value m A)) n) (value (ennSpike (vsucc empty) (value m B)) n) :=
        value_graph_on _ _ hn
      have hv0 : value (ennSpike empty (value m A)) n =
          (if n = empty then value m A else realZero) := value_graph_on _ _ hn
      have hv1 : value (ennSpike (vsucc empty) (value m B)) n =
          (if n = vsucc empty then value m B else realZero) := value_graph_on _ _ hn
      rw [hvF, hvS, hv0, hv1]
      by_cases hn0 : n = empty
      · have hn1 : n ≠ vsucc empty := by
          rw [hn0]
          exact Ne.symm (vsucc_ne_empty empty)
        rw [ite_eq_left hn0, ite_eq_left hn0, ite_eq_right hn1, ennAdd_zero hAVal]
      · by_cases hn1 : n = vsucc empty
        · rw [ite_eq_right hn0, ite_eq_left hn1, ite_eq_right hn0, ite_eq_left hn1, ennZero_add hBVal]
        · rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_right hn0, ite_eq_right hn1,
            hm.empty_eq, ennAdd_zero realZero_mem_ennrealSet]
    rw [he, ennSum_add (ennSpike_function hAVal empty) (ennSpike_function hBVal (vsucc empty)),
      ennSum_spike hAVal empty_mem_omega, ennSum_spike hBVal (vsucc_mem_omega empty_mem_omega)]
  have h := hm.countable_subadd F hF
  rw [hFU, hsum] at h
  exact h

/-- **Source:** Jech, Chapter 4, measurable-set construction underlying
the Lebesgue sigma-algebra, p. 42.
**Definition:** A carrier subset is Carathéodory measurable when it
splits the outer value of every carrier test set into its inside and
outside values with exact equality.
**Rationale:** This splitting condition recovers countable additivity.
**Formalization:** Every test set and every value remains internal. -/
def IsCaratheodoryMeasurable (m X A : V) : Prop :=
  A ⊆ˢ X ∧ ∀ E, E ⊆ˢ X →
    value m E = ennAdd (value m (inter E A)) (value m (diff E A))

/-- **Source:** Jech, Chapter 4, the actual measurable-set family,
p. 42. **Definition:** Separate the measurable subsets from the power set.
**Rationale:** The measurable collection is a bounded internal family.
**Formalization:** This is the carrier later proved to be a sigma-algebra. -/
noncomputable def caratheodorySets (m X : V) : V :=
  sep (power X) (IsCaratheodoryMeasurable m X)

/-- **Source:** Jech, Chapter 4, measurable-family specification, p. 42.
**Statement:** Membership in the constructed family is exactly the
Carathéodory splitting predicate.
**Proof:** The predicate already includes the necessary power-set bound.
**Formalization:** Exposes both the carrier inclusion and the test-set law. -/
theorem mem_caratheodorySets {m X A : V} :
    A ∈ˢ caratheodorySets m X ↔ IsCaratheodoryMeasurable m X A := by
  constructor
  · intro h
    exact (mem_sep.mp h).2
  · intro h
    exact mem_sep.mpr ⟨mem_power.mpr h.1, h⟩

/-- **Source:** Jech, Chapter 4, the automatic half of measurable
splitting, p. 42. **Statement:** Outer subadditivity bounds every test
set by the sum of its inside and outside pieces.
**Proof:** Those two pieces have union equal to the test set.
**Formalization:** No measurability assumption is used in this direction. -/
theorem IsOuterMeasure.split_subadd {m X E A : V} (hm : IsOuterMeasure m X)
    (hE : E ⊆ˢ X) :
    value m E ⊆ˢ ennAdd (value m (inter E A)) (value m (diff E A)) := by
  have hsplit : binUnion (inter E A) (diff E A) = E := by
    apply ext
    intro x
    simp only [mem_binUnion, mem_inter, mem_diff]
    grind
  have h := hm.binary_subadd (B := diff E A) (Subset.trans (inter_subset_left E A) hE)
    (Subset.trans sep_subset hE)
  rw [hsplit] at h
  exact h

/-- **Source:** Jech, Chapter 4, measurable splitting criterion,
p. 42. **Statement:** A carrier subset is measurable if the sum of
its two test-set pieces never exceeds the unsplit outer value.
**Proof:** Outer subadditivity supplies the reverse inclusion.
**Formalization:** Equality is recovered from two lower-cut inclusions. -/
theorem IsOuterMeasure.measurable_of_split_le {m X A : V} (hm : IsOuterMeasure m X)
    (hA : A ⊆ˢ X)
    (hsplit : ∀ E, E ⊆ˢ X → ennAdd (value m (inter E A)) (value m (diff E A)) ⊆ˢ value m E) :
    IsCaratheodoryMeasurable m X A :=
  ⟨hA, fun E hE => Subset.antisymm (hm.split_subadd hE) (hsplit E hE)⟩

/-- **Source:** Jech, Chapter 4, the empty measurable set, p. 42.
**Statement:** The empty set satisfies every measurable splitting test.
**Proof:** Its inside piece is empty and its outside piece is unchanged.
**Formalization:** Uses the proved zero value of an outer measure. -/
theorem caratheodory_empty {m X : V} (hm : IsOuterMeasure m X) :
    IsCaratheodoryMeasurable m X empty := by
  refine ⟨empty_subset X, ?_⟩
  intro E hE
  have hi : inter E (empty : V) = empty := eq_empty
    (fun x hx => not_mem_empty x (mem_inter.mp hx).2)
  have hd : diff E (empty : V) = E := by
    apply ext
    intro x
    simp only [mem_diff, not_mem_empty, not_false_eq_true, and_true]
  rw [hi, hd, hm.empty_eq, ennZero_add (hm.value_mem hE)]

/-- **Source:** Jech, Chapter 4, complement closure of measurable sets,
p. 42. **Statement:** The relative complement of a measurable set is measurable.
**Proof:** The complement exchanges the two pieces of every test set,
and addition is commutative.
**Formalization:** Test-set inclusion justifies the relative-complement identities. -/
theorem IsCaratheodoryMeasurable.complement {m X A : V}
    (hA : IsCaratheodoryMeasurable m X A) : IsCaratheodoryMeasurable m X (diff X A) := by
  refine ⟨sep_subset, ?_⟩
  intro E hE
  have hi : inter E (diff X A) = diff E A := by
    apply ext
    intro x
    constructor
    · intro hx
      exact mem_diff.mpr ⟨(mem_inter.mp hx).1, (mem_diff.mp (mem_inter.mp hx).2).2⟩
    · intro hx
      have h := mem_diff.mp hx
      exact mem_inter.mpr ⟨h.1, mem_diff.mpr ⟨hE x h.1, h.2⟩⟩
  have hd : diff E (diff X A) = inter E A := by
    apply ext
    intro x
    simp only [mem_diff, mem_inter]
    have hEx : x ∈ˢ E → x ∈ˢ X := hE x
    grind
  rw [hi, hd, ennAdd_comm]
  exact hA.2 E hE

/-- **Source:** Jech, Chapter 4, finite union closure of measurable
sets, p. 42. **Statement:** A binary union of measurable sets is measurable.
**Proof:** Split first by A and then split its complement piece by B;
splitting the union piece by A identifies the same three summands.
**Formalization:** Exact set identities and associative extended addition
avoid subtraction, including at infinite outer values. -/
theorem IsCaratheodoryMeasurable.union {m X A B : V}
    (hA : IsCaratheodoryMeasurable m X A) (hB : IsCaratheodoryMeasurable m X B) :
    IsCaratheodoryMeasurable m X (binUnion A B) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    exact (mem_binUnion.mp hx).elim (hA.1 x) (hB.1 x)
  intro E hE
  have hEA : diff E A ⊆ˢ X := Subset.trans sep_subset hE
  have hEU : inter E (binUnion A B) ⊆ˢ X := Subset.trans (inter_subset_left _ _) hE
  have h1 : inter (inter E (binUnion A B)) A = inter E A := by
    apply ext
    intro x
    simp only [mem_inter, mem_binUnion]
    grind
  have h2 : diff (inter E (binUnion A B)) A = inter (diff E A) B := by
    apply ext
    intro x
    simp only [mem_inter, mem_binUnion, mem_diff]
    grind
  have h3 : diff (diff E A) B = diff E (binUnion A B) := by
    apply ext
    intro x
    simp only [mem_diff, mem_binUnion]
    grind
  have hsplitU := hA.2 (inter E (binUnion A B)) hEU
  rw [h1, h2] at hsplitU
  rw [hA.2 E hE, hB.2 (diff E A) hEA, h3, hsplitU, ennAdd_assoc]

/-- **Source:** Jech, Chapter 4, measurable algebra before countable
closure, p. 42. **Statement:** The constructed measurable family is an
algebra of subsets of the actual carrier.
**Proof:** Use the power-set bound, complement of the empty set, binary
union closure, and relative complement closure.
**Formalization:** This is the same internal algebra structure as Definition 4.9. -/
theorem caratheodory_algebra {m X : V} (hm : IsOuterMeasure m X) :
    IsSetAlgebra (caratheodorySets m X) X := by
  refine ⟨sep_subset, ?_, ?_, ?_⟩
  · have h := (caratheodory_empty hm).complement
    have he : diff X (empty : V) = X := by
      apply ext
      intro x
      simp only [mem_diff, not_mem_empty, not_false_eq_true, and_true]
    rw [he] at h
    exact mem_caratheodorySets.mpr h
  · intro A B hA hB
    exact mem_caratheodorySets.mpr ((mem_caratheodorySets.mp hA).union (mem_caratheodorySets.mp hB))
  · intro A hA
    exact mem_caratheodorySets.mpr (mem_caratheodorySets.mp hA).complement

/-!
## Countable unions and countable additivity

For a disjoint measurable family, a finite prefix splits any test set
into its pieces in those finitely many members and its remaining
outside part. The sum of the inside-piece values is exactly a finite
partial sum. The part outside the entire union is contained in every
finite remainder, so adding its value still gives a bound by the
original test value. Passing to the supremum of the partial sums
retains that bound. Countable subadditivity bounds the whole inside
part by the series of inside-piece values. This proves the measurable
splitting law for the disjoint union.

For an arbitrary measurable sequence, replace each term by its part
outside the earlier prefix. The preceding algebra laws show that the
new pieces remain measurable. The explicit disjointification theorem
shows that they are disjoint and have the same union. Thus the
measurable family is a sigma-algebra.

<details class="proof" markdown="1">
<summary>Proof of countable closure and additivity</summary>

Fix a test set and a disjoint sequence of measurable sets. Inductively
split its intersection with a finite prefix to obtain the sum of the
individual intersection values. The finite-prefix splitting equality,
together with monotonicity for its outside part, bounds this partial
sum plus the value outside the full union by the original test value.
Continuity of addition through nonnegative-series suprema gives the
same inequality for the full series. Countable subadditivity of the
inside intersections completes the required splitting inequality.
The reverse inequality is automatic for an outer measure.

For countable additivity itself, finite prefix sums are bounded by
the value of the full union by monotonicity. Their supremum therefore
is no larger than that union's value. Countable subadditivity supplies
the opposite inequality. None of these steps uses subtraction, so
infinite values cause no exceptional cancellation case.

</details>
-/

/-- **Source:** Jech, Chapter 4, measurable test-set decomposition,
p. 42. **Statement:** A measurable set splits the test portion of a
disjoint binary union into its two intersection values.
**Proof:** Apply measurable splitting to the test portion of the union;
disjointness identifies its inside and outside pieces.
**Formalization:** The second set need only be a carrier subset. -/
theorem IsCaratheodoryMeasurable.disjoint_test_add {m X A B E : V}
    (hA : IsCaratheodoryMeasurable m X A) (_hB : B ⊆ˢ X)
    (hAB : DisjointSets A B) (hE : E ⊆ˢ X) :
    value m (inter E (binUnion A B)) =
      ennAdd (value m (inter E A)) (value m (inter E B)) := by
  have htest : inter E (binUnion A B) ⊆ˢ X := Subset.trans (inter_subset_left _ _) hE
  have hi : inter (inter E (binUnion A B)) A = inter E A := by
    apply ext
    intro x
    simp only [mem_inter, mem_binUnion]
    grind
  have hd : diff (inter E (binUnion A B)) A = inter E B := by
    apply ext
    intro x
    simp only [mem_diff, mem_inter, mem_binUnion]
    have hdis : x ∈ˢ A → x ∈ˢ B → False := hAB x
    grind
  have h := hA.2 _ htest
  rw [hi, hd] at h
  exact h

/-- **Source:** Jech, Chapter 4, carrier bounds for measurable
sequences, p. 42. **Statement:** A sequence in the Carathéodory family
is a sequence of subsets of the carrier.
**Proof:** Every family member belongs to the bounding power set.
**Formalization:** This converts the declared codomain without changing the graph. -/
theorem caratheodorySequence_subsets {m X F : V}
    (hF : IsFunctionFrom F omega (caratheodorySets m X)) :
    IsFunctionFrom F omega (power X) :=
  ⟨hF.1, hF.2.1, fun A hA => (mem_sep.mp (hF.2.2 A hA)).1⟩

/-- **Source:** Jech, Chapter 4, finite disjoint test sums,
p. 42. **Statement:** Intersecting a test set with a finite prefix of
a disjoint measurable sequence has outer value equal to the partial
sum of the individual intersection values.
**Proof:** Natural induction uses measurable disjoint-test splitting
at each finite prefix and the exact prefix successor identity.
**Formalization:** The test set need not itself be measurable. -/
theorem caratheodory_inter_prefix_sum {m X F E n : V} (hm : IsOuterMeasure m X)
    (hF : IsFunctionFrom F omega (caratheodorySets m X))
    (hdis : IsDisjointSetSequence F) (hE : E ⊆ˢ X) (hn : n ∈ˢ (omega : V)) :
    value m (inter E (setPrefixUnion F n)) =
      ennPartialSum (graph omega (fun i => value m (inter E (value F i)))) n := by
  have hM := caratheodory_algebra hm
  have hFp := caratheodorySequence_subsets hF
  apply natural_induction (fun n => value m (inter E (setPrefixUnion F n)) =
    ennPartialSum (graph omega (fun i => value m (inter E (value F i)))) n) _ _ hn
  · have hi : inter E (empty : V) = empty := eq_empty
      (fun x hx => not_mem_empty x (mem_inter.mp hx).2)
    rw [setPrefixUnion_zero, hi, hm.empty_eq, ennPartialSum_zero]
  · intro k hk ih
    have hprefix := mem_caratheodorySets.mp (hM.prefix_mem hF hk)
    rw [setPrefixUnion_succ,
      hprefix.disjoint_test_add (mem_power.mp (function_value_mem hFp hk))
        (hdis.prefix_disjoint hk) hE,
      ennPartialSum_succ _ hk, value_graph_on _ _ hk, ih]

/-- **Source:** Jech, Chapter 4, countable disjoint measurable unions,
p. 42. **Statement:** A countable union of a disjoint internal
sequence of measurable sets is measurable.
**Proof:** Finite prefix splitting bounds each partial inside sum plus
the full outside value. Pass to the sum supremum, then use countable
subadditivity on the inside pieces.
**Formalization:** All intersection families are explicit omega graphs;
the proof adds extended values and never subtracts infinity. -/
theorem caratheodory_disjoint_union {m X F : V} (hm : IsOuterMeasure m X)
    (hF : IsFunctionFrom F omega (caratheodorySets m X))
    (hdis : IsDisjointSetSequence F) :
    IsCaratheodoryMeasurable m X (sUnion (ran F)) := by
  have hM := caratheodory_algebra hm
  have hFp := caratheodorySequence_subsets hF
  have hU := setSequenceUnion_subset hFp
  apply hm.measurable_of_split_le hU
  intro E hE
  let H : V := graph omega (fun i => inter E (value F i))
  have hH : IsFunctionFrom H omega (power X) := graph_isFunctionFrom
    (fun _ _ => mem_power.mpr (Subset.trans (inter_subset_left _ _) hE))
  let g : V := graph omega (fun i => value m (inter E (value F i)))
  have hg : IsFunctionFrom g omega ennrealSet := graph_isFunctionFrom
    (fun _ _ => hm.value_mem (Subset.trans (inter_subset_left _ _) hE))
  have hout : diff E (sUnion (ran F)) ⊆ˢ X := Subset.trans sep_subset hE
  have hfinite : ∀ n, n ∈ˢ (omega : V) →
      ennAdd (ennPartialSum g n) (value m (diff E (sUnion (ran F)))) ⊆ˢ value m E := by
    intro n hn
    have hprefix := mem_caratheodorySets.mp (hM.prefix_mem hF hn)
    have hsplit := hprefix.2 E hE
    have hp := caratheodory_inter_prefix_sum hm hF hdis hE hn
    change value m (inter E (setPrefixUnion F n)) = ennPartialSum g n at hp
    rw [hp] at hsplit
    have hdiff : diff E (sUnion (ran F)) ⊆ˢ diff E (setPrefixUnion F n) := by
      intro x hx
      have hx' := mem_diff.mp hx
      exact mem_diff.mpr ⟨hx'.1, fun hxp => hx'.2 (setPrefixUnion_subset_full hF hn x hxp)⟩
    have hcmp : value m (diff E (sUnion (ran F))) ⊆ˢ value m (diff E (setPrefixUnion F n)) :=
      hm.monotone _ _ hout (Subset.trans sep_subset hE) hdiff
    have h := ennAdd_mono (Subset.refl (ennPartialSum g n)) hcmp
    rw [← hsplit] at h
    exact h
  have hsum : ennAdd (ennSum g) (value m (diff E (sUnion (ran F)))) ⊆ˢ value m E := by
    rw [ennAdd_comm]
    apply (ennAdd_sum_subset_iff hg (hm.value_mem hout) (hm.value_mem hE)).mpr
    intro n hn
    rw [ennAdd_comm]
    exact hfinite n hn
  have hHU : sUnion (ran H) = inter E (sUnion (ran F)) := by
    change sUnion (ran (graph omega (fun i => inter E (value F i)))) = _
    rw [ran_graph_eq_image]
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨A, hA, hx⟩ := mem_sUnion.mp hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
      have hx' := mem_inter.mp hx
      exact mem_inter.mpr ⟨hx'.1,
        mem_sUnion.mpr ⟨value F i, value_mem_ran hF.1 (hF.2.1.symm ▸ hi), hx'.2⟩⟩
    · intro hx
      have hx' := mem_inter.mp hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx'.2
      obtain ⟨i, hip⟩ := mem_ran.mp hA
      have hi : i ∈ˢ (omega : V) := hF.2.1 ▸ mem_dom.mpr ⟨A, hip⟩
      have he : value F i = A := value_eq_of_pair hF.1 hip
      exact mem_sUnion.mpr ⟨inter E (value F i), mem_image.mpr ⟨i, hi, rfl⟩,
        mem_inter.mpr ⟨hx'.1, he.symm ▸ hxA⟩⟩
  have hinside := hm.countable_subadd H hH
  have hvalues : graph omega (fun i => value m (value H i)) = g := by
    apply graph_congr_on
    intro i hi
    have hv : value H i = inter E (value F i) := value_graph_on _ _ hi
    rw [hv]
  rw [hHU, hvalues] at hinside
  exact Subset.trans (ennAdd_mono hinside (Subset.refl _)) hsum

/-- **Source:** Jech, Chapter 4, the Lebesgue measurable sigma-algebra
prerequisite, p. 42. **Statement:** The Carathéodory family of every
actual outer measure is an internal sigma-algebra.
**Proof:** Disjointify any measurable sequence inside the already
proved algebra, apply measurable disjoint-union closure, and use the
exact equality of the original and disjointified unions.
**Formalization:** The closure operation is precisely the internal
omega-sequence operation of Definition 4.9. No extra Choice is used. -/
theorem caratheodory_sigmaAlgebra {m X : V} (hm : IsOuterMeasure m X) :
    IsSigmaAlgebra (caratheodorySets m X) X := by
  have hM := caratheodory_algebra hm
  refine ⟨hM, ?_⟩
  intro F hF
  have h := caratheodory_disjoint_union hm (hM.disjointify_function hF) (disjointify_disjoint F)
  rw [disjointify_union (caratheodorySequence_subsets hF)] at h
  exact mem_caratheodorySets.mpr h

/-- **Source:** Jech, Chapter 4, finite additivity of measurable
prefixes, p. 42. **Statement:** A finite prefix of a disjoint measurable
sequence has value equal to the corresponding partial sum of values.
**Proof:** Specialize the test-set prefix identity to the whole carrier;
intersection with that carrier leaves every subset unchanged.
**Formalization:** The value sequence is the actual omega evaluation graph. -/
theorem caratheodory_prefix_sum {m X F n : V} (hm : IsOuterMeasure m X)
    (hF : IsFunctionFrom F omega (caratheodorySets m X))
    (hdis : IsDisjointSetSequence F) (hn : n ∈ˢ (omega : V)) :
    value m (setPrefixUnion F n) = ennPartialSum (graph omega (fun i => value m (value F i))) n := by
  have hFp := caratheodorySequence_subsets hF
  have hi : ∀ A, A ⊆ˢ X → inter X A = A := by
    intro A hA
    apply ext
    intro x
    constructor
    · intro hx
      exact (mem_inter.mp hx).2
    · intro hx
      exact mem_inter.mpr ⟨hA x hx, hx⟩
  have h := caratheodory_inter_prefix_sum hm hF hdis (Subset.refl X) hn
  have he : graph omega (fun i => value m (inter X (value F i))) =
      graph omega (fun i => value m (value F i)) := by
    apply graph_congr_on
    intro i hiω
    rw [hi _ (mem_power.mp (function_value_mem hFp hiω))]
  rw [hi _ (setPrefixUnion_subset hFp hn), he] at h
  exact h

/-- **Source:** Jech, Chapter 4, countable measure additivity,
p. 42. **Statement:** On a disjoint sequence of Carathéodory measurable
sets, the outer value of the union equals the series of their values.
**Proof:** Countable subadditivity gives one inequality. Finite prefix
additivity and monotonicity bound every partial sum by the union value,
so the series supremum gives the reverse inequality.
**Formalization:** The theorem applies to infinite series and infinite values. -/
theorem caratheodory_countable_add {m X F : V} (hm : IsOuterMeasure m X)
    (hF : IsFunctionFrom F omega (caratheodorySets m X))
    (hdis : IsDisjointSetSequence F) :
    value m (sUnion (ran F)) = ennSum (graph omega (fun n => value m (value F n))) := by
  have hFp := caratheodorySequence_subsets hF
  apply Subset.antisymm (hm.countable_subadd F hFp)
  apply (ennSum_subset_iff (hm.value_mem (setSequenceUnion_subset hFp))).mpr
  intro n hn
  rw [← caratheodory_prefix_sum hm hF hdis hn]
  exact hm.monotone _ _ (setPrefixUnion_subset hFp hn) (setSequenceUnion_subset hFp)
    (setPrefixUnion_subset_full hF hn)

/-!
## The actual complete measure graph

Restrict the outer-measure graph to the just-constructed measurable
family. Its values are unchanged there, and its domain is exactly
that family. The proved disjoint-union equality is therefore the
countable-additivity law for this new graph.

Completeness means that every subset of a measurable set of measure
zero is measurable. In fact the stronger statement holds: every
subset of any outer-null set passes the splitting test. Its
intersection with every test set has outer value zero by monotonicity.
The remaining outside part has no larger value than the whole test
set, giving the nonautomatic splitting inequality.

Once a particular cover construction is shown to make its open sets
measurable, the sigma-algebra theorem and the universal property of
Borel sets put every Borel set into this actual complete measure's
domain. Identifying its interval or cylinder values is a separate
calibration step; the general extension theorem does not assume those
values on behalf of the examples.

<details class="proof" markdown="1">
<summary>Proof of completeness and the Borel bridge</summary>

If a set has outer value zero, every subset has value between zero
and zero. Every intersection of a test set with such a subset also
has zero value. Its complementary test piece is included in the
test set, so the sum of the two piece values is at most the original
value. The splitting criterion proves measurability. Restriction of
the outer graph preserves these values, giving completeness of the
measure. Finally, any sigma-algebra containing the open sets contains
the sigma-algebra they generate, which is the already constructed
Borel family.

</details>
-/

/-- **Source:** Jech, Chapter 4, null sets and Lebesgue completeness,
p. 42. **Statement:** Every subset of an outer-null carrier subset
is measurable and has outer value zero.
**Proof:** Monotonicity bounds its value and each test intersection by
zero. The outside test piece is bounded by the whole test set, giving
the measurable splitting inequality.
**Formalization:** The null set need not be assumed measurable in advance. -/
theorem IsOuterMeasure.null_subset {m X A B : V} (hm : IsOuterMeasure m X)
    (hA : A ⊆ˢ X) (hzero : value m A = realZero) (hBA : B ⊆ˢ A) :
    IsCaratheodoryMeasurable m X B ∧ value m B = realZero := by
  have hB := Subset.trans hBA hA
  have hBzero : value m B = realZero := by
    have h := hm.monotone _ _ hB hA hBA
    rw [hzero] at h
    exact Subset.antisymm h (enn_nonnegative (hm.value_mem hB))
  refine ⟨hm.measurable_of_split_le hB ?_, hBzero⟩
  intro E hE
  have hI : inter E B ⊆ˢ X := Subset.trans (inter_subset_left _ _) hE
  have hIz : value m (inter E B) = realZero := by
    have h := hm.monotone _ _ hI hB (inter_subset_right E B)
    rw [hBzero] at h
    exact Subset.antisymm h (enn_nonnegative (hm.value_mem hI))
  have hD : diff E B ⊆ˢ X := Subset.trans sep_subset hE
  rw [hIz, ennZero_add (hm.value_mem hD)]
  exact hm.monotone _ _ hD hE sep_subset

/-- **Source:** Jech, Chapter 4, actual measures on measurable
families, pp. 42, 44. **Definition:** A measure consists of an internal
sigma-algebra, an actual graph into the extended nonnegative carrier,
zero empty value, and countable additivity on indexed disjoint families.
**Rationale:** Packages the full meaning of measure before constructing
the two source examples.
**Formalization:** Every family, function, disjointness test, and series
uses the same internal set universe. -/
structure IsMeasureOn (m M X : V) : Prop where
  sigmaAlgebra : IsSigmaAlgebra M X
  function : IsFunctionFrom m M ennrealSet
  empty_eq : value m empty = realZero
  countable_add : ∀ F, IsFunctionFrom F omega M → IsDisjointSetSequence F →
    value m (sUnion (ran F)) = ennSum (graph omega (fun n => value m (value F n)))

/-- **Source:** Jech, Chapter 4, complete Lebesgue and completed
product measures, pp. 42, 44. **Definition:** A complete measure is a
measure whose measurable family contains every subset of a measurable
zero-measure set.
**Rationale:** Distinguishes completeness from mere Borel measurability.
**Formalization:** Completeness is an explicit property of the actual
internal measurable family and measure graph. -/
def IsCompleteMeasureOn (m M X : V) : Prop :=
  IsMeasureOn m M X ∧ ∀ A, A ∈ˢ M → value m A = realZero → ∀ B, B ⊆ˢ A → B ∈ˢ M

/-- **Source:** Jech, Chapter 4, Baire product probability, p. 44.
**Definition:** A probability measure is a measure whose whole-carrier
value is one.
**Rationale:** Cylinder weights alone do not establish this full property.
**Formalization:** Probability includes the actual graph, sigma-algebra,
and proved countable-additivity interface. -/
def IsProbabilityMeasureOn (m M X : V) : Prop := IsMeasureOn m M X ∧ value m X = realOne

/-- **Source:** Jech, Chapter 4, measurable restriction of an outer
measure, p. 42. **Definition:** Restrict the actual outer-measure graph
to its constructed Carathéodory family.
**Rationale:** Produces a measure graph with precisely the measurable domain.
**Formalization:** This is Chapter 1's internal graph restriction operation. -/
noncomputable def caratheodoryMeasure (m X : V) : V := restrict m (caratheodorySets m X)

/-- **Source:** Jech, Chapter 4, exact domain of the constructed
measure, p. 42. **Statement:** The restricted graph is a function from
the measurable family to the extended nonnegative carrier.
**Proof:** The measurable family is a subset of the outer graph's
power-set domain; restriction preserves its value range.
**Formalization:** Proves domain equality, not only inclusion. -/
theorem caratheodoryMeasure_function {m X : V} (hm : IsOuterMeasure m X) :
    IsFunctionFrom (caratheodoryMeasure m X) (caratheodorySets m X) ennrealSet := by
  have hsub : caratheodorySets m X ⊆ˢ dom m := by
    rw [hm.function.2.1]
    exact sep_subset
  exact ⟨restrict_isFunction hm.function.1 _, dom_restrict_eq_of_subset hsub,
    Subset.trans (ran_mono (restrict_subset m _)) hm.function.2.2⟩

/-- **Source:** Jech, Chapter 4, preservation of outer values on
measurable sets, p. 42. **Statement:** The constructed measure agrees
with the outer measure at every measurable set.
**Proof:** Restriction preserves evaluations at retained domain members.
**Formalization:** The measurable membership proof supplies both required
domain conditions. -/
theorem caratheodoryMeasure_value {m X A : V} (hm : IsOuterMeasure m X)
    (hA : A ∈ˢ caratheodorySets m X) : value (caratheodoryMeasure m X) A = value m A :=
  value_restrict hm.function.1 (hm.function.2.1.symm ▸ (mem_sep.mp hA).1) hA

/-- **Source:** Jech, Chapter 4, measure existence from outer measure,
p. 42. **Statement:** The actual restricted graph is a countably
additive measure on the actual Carathéodory sigma-algebra.
**Proof:** Combine the sigma-algebra theorem, exact restriction domain,
zero value, and the established disjoint countable-additivity theorem.
**Formalization:** The graph and family are defined constructions;
their measure properties are proved rather than postulated. -/
theorem caratheodoryMeasure_isMeasure {m X : V} (hm : IsOuterMeasure m X) :
    IsMeasureOn (caratheodoryMeasure m X) (caratheodorySets m X) X := by
  have hM := caratheodory_sigmaAlgebra hm
  have hmeasure := caratheodoryMeasure_function hm
  refine ⟨hM, hmeasure, ?_, ?_⟩
  · rw [caratheodoryMeasure_value hm hM.toIsSetAlgebra.empty_mem, hm.empty_eq]
  · intro F hF hdis
    have hU := hM.countable_union_mem F hF
    have he : ennSum (graph omega (fun n => value (caratheodoryMeasure m X) (value F n))) =
        ennSum (graph omega (fun n => value m (value F n))) := by
      apply ennSum_congr
        (graph_isFunctionFrom (fun _ hn => function_value_mem hmeasure (function_value_mem hF hn)))
        (hm.sequence_function (caratheodorySequence_subsets hF))
      intro n hn
      rw [value_graph_on _ _ hn, value_graph_on _ _ hn]
      exact caratheodoryMeasure_value hm (function_value_mem hF hn)
    rw [caratheodoryMeasure_value hm hU, he]
    exact caratheodory_countable_add hm hF hdis

/-- **Source:** Jech, Chapter 4, completeness of the constructed
measure, p. 42. **Statement:** The Carathéodory measure is complete.
**Proof:** Transfer a measurable zero value back to the outer graph,
apply the outer-null subset theorem, and re-enter the measurable family.
**Formalization:** Completeness is established for every actual subset
of a null set, with no enumeration or Choice assumption. -/
theorem caratheodoryMeasure_complete {m X : V} (hm : IsOuterMeasure m X) :
    IsCompleteMeasureOn (caratheodoryMeasure m X) (caratheodorySets m X) X := by
  refine ⟨caratheodoryMeasure_isMeasure hm, ?_⟩
  intro A hA hzero B hBA
  rw [caratheodoryMeasure_value hm hA] at hzero
  exact mem_caratheodorySets.mpr (hm.null_subset (mem_caratheodorySets.mp hA).1 hzero hBA).1

/-- **Source:** Jech, Chapter 4, Borel sets inside a constructed
measurable family, pp. 41–42. **Statement:** If the open sets pass the
Carathéodory tests, every Borel set belongs to the actual complete
measure's domain.
**Proof:** Apply Borel minimality to the proved Carathéodory sigma-algebra.
**Formalization:** Example-specific open-set measurability is an explicit
calibration premise, not silently assumed for Lebesgue or product measure. -/
theorem borel_subset_caratheodory {m X T : V} (hm : IsOuterMeasure m X)
    (hopen : ∀ U, U ∈ˢ T → IsCaratheodoryMeasurable m X U) :
    borelSets T X ⊆ˢ caratheodorySets m X :=
  borel_minimal (caratheodory_sigmaAlgebra hm) (fun U hU => mem_caratheodorySets.mpr (hopen U hU))

end Jech.Chapter04
