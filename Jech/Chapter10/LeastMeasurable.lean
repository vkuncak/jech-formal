import Jech.Chapter10.CompleteFilterTransport
import Jech.Chapter10.CardinalMeasures
import Jech.Chapter10.TwoValuedMeasures
import Jech.Chapter07.FunctionPartitions

/-!
# The least countably complete ultrafilter cardinal

## Lemma 10.2: leastness upgrades completeness

**Lemma 10.2.** Let $\kappa$ be the least cardinal carrying a
nonprincipal countably complete ultrafilter. Every countably
complete ultrafilter on $\kappa$ is then $\kappa$-complete.

The force of leastness is that a failure of stronger completeness
can be turned into the same kind of ultrafilter on a smaller
carrier. Suppose a family $H\subseteq U$ of size less than
$\kappa$ has an intersection $K$ that is not in $U$. Enumerate
$H$ by a smaller cardinal $\gamma$, as
$\langle X_\alpha:\alpha<\gamma\rangle$. Since $K$ is small,
$S\setminus K$ is large.

For each point outside $K$, record the least index of a requirement
it fails. Give points of $K$ one fixed label. This is an actual
function $f:S\to\gamma$. No fibre is large: after intersecting
that fibre with the large set $S\setminus K$, it is disjoint
from the corresponding large requirement $X_\alpha$.

The nonempty fibres give a genuine partition into fewer than
$\kappa$ small parts. The function need not use every label in
$\gamma$; unused labels simply have empty fibres. Its pushforward
$f_*(U)$ is nevertheless a countably complete ultrafilter on
$\gamma$, because transport does not require surjectivity. It is
nonprincipal, since the inverse image of any singleton is one
of the small fibres. This contradicts the minimality of
$\kappa$.

<details class="proof" markdown="1">
<summary>Proof of the smaller-carrier construction and Lemma 10.2</summary>

The pointwise least failed index exists because each point outside
$K$ misses some member of the enumeration. The well-order of
$\gamma$ makes the choice unique. Replacement therefore supplies
the internal label graph without an extra Choice assumption.
The fixed default label exists because a failed intersection
cannot come from an empty family.

If a fibre were large, intersect it with $S\setminus K$ and
with its corresponding $X_\alpha$. All three sets would be
large, but their intersection is empty by the label specification.
The actual nonempty fibre family partitions $S$ and has size
less than $\kappa$, as an image of the function's smaller range.

Pushforward preserves the ultrafilter and countable-completeness
properties already proved. A principal pushforward would contain
a singleton, forcing its fibre to be large in the original
ultrafilter. Thus the pushforward contradicts leastness. The
resulting least cardinal is uncountable, since every countably
complete filter on an at most countable carrier is principal.
Together these facts show that this least cardinal is measurable
in Definition 10.3.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, the carrier property preceding Lemma 10.2, p.127.
**Definition:** A set carries a nonprincipal countably complete ultrafilter when such an actual family exists on it.
**Rationale:** This is the property whose least cardinal is studied in Lemma 10.2.
**Formalization:** Keeps ultrafilterhood, countable completeness and nonprincipality as separate checked clauses. -/
def HasNonprincipalCountablyCompleteUltrafilter (S : V) : Prop :=
  ∃ U, IsUltrafilterOn U S ∧ IsCountablyCompleteFilterOn U S ∧ ¬ IsPrincipalFilterOn U S

/-- **Source:** Jech, Chapter 10, least carrier in Lemma 10.2, p.127.
**Definition:** The least cardinal with a nonprincipal countably complete ultrafilter has the property itself and no smaller cardinal has it.
**Rationale:** Leastness will rule out the smaller pushforward constructed from a failure of completeness.
**Formalization:** Does not assert that any such cardinal exists. -/
def IsLeastCountablyCompleteUltrafilterCardinal (k : V) : Prop :=
  IsCardinal k ∧ HasNonprincipalCountablyCompleteUltrafilter k ∧
    ∀ a, IsCardinal a → a ∈ˢ k → ¬ HasNonprincipalCountablyCompleteUltrafilter a

/-- **Source:** Jech, Chapter 10, partition map in the proof of Lemma 10.2, p.127.
**Statement:** A failure of kappa-completeness gives an actual function to a smaller cardinal all of whose fibres are absent from the ultrafilter.
**Proof:** Enumerate a small family with nonlarge intersection, label points outside that intersection by their least failed requirement, and put the intersection in one default fibre.
**Formalization:** The least-index selection is bounded by an ordinal and the resulting function is an internal graph.
**Axiom note:** No additional Choice or countable completeness is needed for this construction. -/
theorem not_kappaComplete_ultrafilter_small_map {U S k : V} (hk : IsCardinal k)
    (hU : IsUltrafilterOn U S) (hnc : ¬ IsKappaCompleteFilterOn U S k) :
    ∃ a, IsCardinal a ∧ a ∈ˢ k ∧ ∃ f, IsFunctionFrom f S a ∧
      ∀ i, i ∈ˢ a → ¬ inverseImage f (sing i) ∈ˢ U := by
  classical
  have hex : ∃ H, H ⊆ˢ U ∧ CardinalLT H k ∧ ¬ familyInter S H ∈ˢ U := by
    apply Classical.byContradiction
    intro hn
    apply hnc
    refine ⟨hU.toIsFilterOn, ?_⟩
    intro H hH hs
    exact Classical.byContradiction (fun hno => hn ⟨H, hH, hs, hno⟩)
  obtain ⟨H, hHU, hsmall, hKnot⟩ := hex
  obtain ⟨a, ha, hak, e, he⟩ := small_family_cardinal_enumeration hk hsmall
  let K := familyInter S H
  let Y := diff S K
  have hY : Y ∈ˢ U := (hU.not_mem_iff_complement (familyInter_subset S H)).mp hKnot
  have hfirst : ∀ x, x ∈ˢ Y → ∃ i, i ∈ˢ a ∧ ¬ x ∈ˢ value e i ∧
      ∀ j, j ∈ˢ a → ¬ x ∈ˢ value e j → j = i ∨ i ∈ˢ j := by
    intro x hx
    have hxY := mem_diff.mp hx
    have hbad : ∃ i, i ∈ˢ a ∧ ¬ x ∈ˢ value e i := by
      apply Classical.byContradiction
      intro hn
      apply hxY.2
      apply mem_familyInter.mpr
      refine ⟨hxY.1, ?_⟩
      intro X hX
      obtain ⟨i, hi, hei⟩ := surjection_value_surjective ⟨he.1, he.2.2⟩ hX
      rw [← hei]
      exact Classical.byContradiction (fun hno => hn ⟨i, hi, hno⟩)
    exact ha.ordinal.2.least_of_predicate (fun i => ¬ x ∈ˢ value e i) hbad
  obtain ⟨x0, hx0⟩ := nonempty_iff_ne_empty.mpr (hU.member_ne_empty hY)
  obtain ⟨i0, hi0, _⟩ := hfirst x0 hx0
  let label : V → V := fun x => if hx : x ∈ˢ Y then Classical.choose (hfirst x hx) else i0
  have hlabel : ∀ x, x ∈ˢ S → label x ∈ˢ a := by
    intro x _
    by_cases hx : x ∈ˢ Y
    · simpa only [label, dite_eq_left hx] using (Classical.choose_spec (hfirst x hx)).1
    · simpa only [label, dite_eq_right hx] using hi0
  have hfail : ∀ x, x ∈ˢ Y → ¬ x ∈ˢ value e (label x) := by
    intro x hx
    simpa only [label, dite_eq_left hx] using (Classical.choose_spec (hfirst x hx)).2.1
  let f := graph S label
  have hf : IsFunctionFrom f S a := graph_isFunctionFrom hlabel
  refine ⟨a, ha, hak, f, hf, ?_⟩
  intro i hi hlarge
  have hXi : value e i ∈ˢ U := hHU _ (function_value_mem he.1 hi)
  have hZ := hU.inter_mem (hU.inter_mem hlarge hY) hXi
  have hz : inter (inter (inverseImage f (sing i)) Y) (value e i) = empty := by
    apply eq_empty
    intro x hx
    have h := mem_inter.mp hx
    have hxy := mem_inter.mp h.1
    have hxf := (preimage_mem_iff hf).mp hxy.1
    have hlabeli : label x = i := by
      have hval := mem_sing.mp hxf.2
      rwa [value_graph_on _ _ hxf.1] at hval
    exact hfail x hxy.2 (hlabeli.symm ▸ h.2)
  exact hU.empty_not_mem (hz ▸ hZ)

/-- **Source:** Jech, Chapter 10, genuine small-piece partition in Lemma 10.2, p.127.
**Statement:** Failure of kappa-completeness produces an actual partition into fewer than kappa nonlarge parts.
**Proof:** Take the nonempty fibres of the least-failure map and bound their family by its smaller ordinal range.
**Formalization:** Empty fibres are omitted by the proved function-fibre partition construction. -/
theorem not_kappaComplete_ultrafilter_small_partition {U S k : V} (hk : IsCardinal k)
    (hU : IsUltrafilterOn U S) (hnc : ¬ IsKappaCompleteFilterOn U S k) :
    ∃ P, IsPartition P S ∧ CardinalLT P k ∧ ∀ X, X ∈ˢ P → ¬ X ∈ˢ U := by
  obtain ⟨a, _ha, hak, f, hf, hsmall⟩ := not_kappaComplete_ultrafilter_small_map hk hU hnc
  have hr := cardinalLE_of_subset hf.2.2
  have hrk : CardinalLT (ran f) k := cardinalLT_iff.mpr
    ⟨hr.trans (cardinalLE_of_subset (hk.ordinal.subset_of_mem hak)),
      fun h => hk.not_cardinalLE_smaller hak (h.trans hr)⟩
  refine ⟨functionFibres f, functionFibres_isPartition hf,
    cardinalSmall_image hk hrk (fun i => inverseImage f (sing i)), ?_⟩
  intro X hX
  obtain ⟨i, hi, rfl⟩ := mem_functionFibres.mp hX
  exact hsmall i (hf.2.2 i hi)

/-- **Source:** Jech, Chapter 10, the smaller nonprincipal ultrafilter in Lemma 10.2, p.127.
**Statement:** A countably complete ultrafilter failing kappa-completeness induces a nonprincipal countably complete ultrafilter on a smaller cardinal.
**Proof:** Push forward along the least-failure graph; countable completeness transfers and any large singleton would contradict the small-fibre property.
**Formalization:** The induced family is exactly the inverse-image family in (10.6). -/
theorem not_kappaComplete_smaller_ultrafilter {U S k : V} (hk : IsCardinal k)
    (hU : IsUltrafilterOn U S) (hC : IsCountablyCompleteFilterOn U S)
    (hnc : ¬ IsKappaCompleteFilterOn U S k) :
    ∃ a, IsCardinal a ∧ a ∈ˢ k ∧ HasNonprincipalCountablyCompleteUltrafilter a := by
  obtain ⟨a, ha, hak, f, hf, hsmall⟩ := not_kappaComplete_ultrafilter_small_map hk hU hnc
  have hp := exercise_7_5 hU hf
  refine ⟨a, ha, hak, pushforwardFilter f U a, hp,
    countablyCompleteFilter_pushforward hC hf, ?_⟩
  intro hprin
  obtain ⟨i, hi, hei⟩ := hp.principal_iff_point.mp hprin
  have hs : sing i ∈ˢ pushforwardFilter f U a := hei.symm ▸ mem_principalFilter.mpr
    ⟨fun _ hx => (mem_sing.mp hx).symm ▸ hi, Subset.refl _⟩
  exact hsmall i hi (mem_pushforwardFilter.mp hs).2

/-- **Source:** Jech, Chapter 10, Lemma 10.2, p.127.
**Statement:** Every countably complete ultrafilter on the least cardinal with a nonprincipal countably complete ultrafilter is kappa-complete.
**Proof:** A failure produces a nonprincipal countably complete pushforward on a smaller cardinal, contradicting leastness.
**Formalization:** Uses the actual smaller-carrier graph and filter construction, rather than assuming a completeness upgrade.
**Axiom note:** No additional Choice is required. -/
theorem lemma_10_2 {k U : V} (hk : IsLeastCountablyCompleteUltrafilterCardinal k)
    (hU : IsUltrafilterOn U k) (hC : IsCountablyCompleteFilterOn U k) :
    IsKappaCompleteFilterOn U k k := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨a, ha, hak, hprop⟩ := not_kappaComplete_smaller_ultrafilter hk.1 hU hC hn
  exact hk.2.2 a ha hak hprop

/-- **Source:** Jech, Chapter 10, the least measure-carrying cardinal after Definition 10.3, p.127.
**Statement:** The least cardinal carrying a nonprincipal countably complete ultrafilter is measurable.
**Proof:** Lemma 10.2 gives kappa-completeness; principality on countable carriers rules out all cardinals at most omega.
**Formalization:** Both uncountability and the actual cardinal-measure witness are supplied. -/
theorem IsLeastCountablyCompleteUltrafilterCardinal.measurable {k : V}
    (hk : IsLeastCountablyCompleteUltrafilterCardinal k) : IsMeasurableCardinal k := by
  obtain ⟨U, hU, hC, hnp⟩ := hk.2.1
  have hunc : (omega : V) ∈ˢ k := by
    rcases hk.1.ordinal.trichotomy ordinal_omega with hkω | he | hωk
    · exact (hnp (hC.principal_of_countable (Or.inl (natural_finiteSet hkω)))).elim
    · exact (hnp (hC.principal_of_countable (he.symm ▸ Or.inr omega_countable))).elim
    · exact hωk
  exact ⟨hk.1, hunc, U,
    { hU with small_inter_mem := (lemma_10_2 hk hU hC).small_inter_mem, nonprincipal := hnp }⟩

end Jech.Chapter10
