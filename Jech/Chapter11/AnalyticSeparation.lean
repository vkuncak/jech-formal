import Jech.Chapter11.SeparationBranches

/-!
# The analytic separation principle

## Lemma 11.11 — disjoint analytic sets have a Borel separator

Let $A$ and $B$ be disjoint analytic subsets of a Polish space.
There is a Borel set containing $A$ and disjoint from $B$. The
separator need not equal either set; its role is to distinguish
two disjoint sets whose individual descriptions may be more
complicated than Borel descriptions.

The argument combines the two preceding constructions. Failure of
separation would give a pair of infinite branches whose corresponding
cylinder images are inseparable at every finite length. But the two
image points are distinct, because they belong to disjoint ranges.
Disjoint neighborhoods and continuity then separate sufficiently
small cylinder images, contradicting the branch property.

<details class="proof" markdown="1">
<summary>Proof of Lemma 11.11</summary>

Empty analytic sets are separated immediately. Otherwise choose
the two continuous Baire parametrizations supplied by analyticity.
If their ranges were inseparable, the deterministic bad-prefix
recursion would yield Baire points $a,b$ all of whose corresponding
prefix images are inseparable. Their values $f(a)$ and $g(b)$ are
distinct. Choose disjoint open neighborhoods of those values.
Continuity gives a prefix cylinder of $a$ mapping into the first
neighborhood and a prefix cylinder of $b$ mapping into the second.
Pass to the greater of the two natural lengths so that both
inclusions hold at one stage. The first open neighborhood is then
a Borel separator of those two cylinder images, a contradiction.

</details>

## Theorem 11.10 — Suslin's characterization of Borel sets

Every analytic set whose complement is analytic is Borel.
Apply separation to the set and its complement. A separating Borel
set must contain the former and exclude every point of the latter,
so it equals the original set. Conversely, a Borel set and its
complement are both analytic by the earlier Borel-analytic theorem.
Thus Borel sets are exactly the sets that are simultaneously analytic
and coanalytic.

<details class="proof" markdown="1">
<summary>Proof of Theorem 11.10</summary>

Let $D$ separate $A$ from $X\setminus A$. The first inclusion gives
$A\subseteq D$. If a point of $D$ were outside $A$, it would belong
to $X\setminus A$, whose points are all outside $D$. Hence
$D\subseteq A$ and $D=A$. The separator is Borel, so $A$ is Borel.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, continuity refinement in Lemma 11.11, p.146.
**Statement:** An open neighborhood of a continuous Baire image point
contains the image of some finite-prefix cylinder of that branch.
**Proof:** Pull the neighborhood back and refine it by the actual Baire-prefix basis.
**Formalization:** The conclusion is an inclusion of the corresponding exact image-scheme value. -/
theorem cylinderImage_in_neighborhood {T X f a U : V}
    (hf : IsContinuousFrom f baireSpace baireTopology X T)
    (ha : a ∈ˢ (baireSpace : V)) (hU : U ∈ˢ T) (hfa : value f a ∈ˢ U) :
    ∃ n, n ∈ˢ (omega : V) ∧ value (baireImageScheme f) (bairePrefix a n) ⊆ˢ U := by
  obtain ⟨n, hn, hcyl⟩ := baire_open_prefix (hf.2 U hU)
    ((preimage_mem_iff hf.1).mpr ⟨ha, hfa⟩)
  refine ⟨n, hn, ?_⟩
  rw [value_baireImageScheme (bairePrefix_mem ha hn)]
  intro x hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
  exact ((preimage_mem_iff hf.1).mp (hcyl b hb)).2

/-- **Source:** Jech, the open separators used in Lemma 11.11, p.146.
**Statement:** Subsets of disjoint open sets are Borel-separated.
**Proof:** Use the first open set as the Borel separator; the second is
a carrier subset disjoint from it.
**Formalization:** The open carrier bounds and actual empty intersection are both used. -/
theorem disjoint_open_borelSeparated {T X A B U W : V} (hT : IsTopologyOn T X)
    (hU : U ∈ˢ T) (hW : W ∈ˢ T) (hdisj : inter U W = empty)
    (hA : A ⊆ˢ U) (hB : B ⊆ˢ W) : IsBorelSeparated T X A B := by
  refine ⟨U, open_isBorel hT hU, hA, ?_⟩
  intro x hx
  refine mem_diff.mpr ⟨hT.open_subset hW x (hB x hx), ?_⟩
  intro hxU
  exact not_mem_empty x (hdisj ▸ mem_inter.mpr ⟨hxU, hB x hx⟩)

/-- **Source:** Jech, the parametrized proof of Lemma 11.11, p.146.
**Statement:** Disjoint ranges of two continuous Baire maps into a
Hausdorff topological space are Borel-separated.
**Proof:** An inseparable pair of ranges would generate two bad branches;
Hausdorff neighborhoods and continuity give a common finite stage with an open separator, a contradiction.
**Formalization:** Uses the actual least-choice branch recursion and exact prefix-image inclusions. -/
theorem continuous_disjoint_ranges_separated (hCC : CountableChoice V) {T X f g : V}
    (hT : IsTopologyOn T X) (hHaus : IsHausdorffSpace T X)
    (hf : IsContinuousFrom f baireSpace baireTopology X T)
    (hg : IsContinuousFrom g baireSpace baireTopology X T)
    (hdisj : inter (ran f) (ran g) = empty) : IsBorelSeparated T X (ran f) (ran g) := by
  classical
  apply Classical.byContradiction
  intro hbad
  obtain ⟨a, ha, b, hb, hbranches⟩ := inseparable_baire_branches hCC hf.1 hg.1 hbad
  have hne : value f a ≠ value g b := by
    intro he
    have hfa := value_mem_ran hf.1.1 (hf.1.2.1.symm ▸ ha)
    have hgb := value_mem_ran hg.1.1 (hg.1.2.1.symm ▸ hb)
    exact not_mem_empty _ (hdisj ▸ mem_inter.mpr ⟨hfa, he.symm ▸ hgb⟩)
  obtain ⟨U, W, hU, hW, hfa, hgb, hUW⟩ := hHaus _ (function_value_mem hf.1 ha)
    _ (function_value_mem hg.1 hb) hne
  obtain ⟨n, hn, hnU⟩ := cylinderImage_in_neighborhood hf ha hU hfa
  obtain ⟨m, hm, hmW⟩ := cylinderImage_in_neighborhood hg hb hW hgb
  rcases (ordinal_natural hn).subset_total (ordinal_natural hm) with hnm | hmn
  · have hmU := Subset.trans ((baireImageScheme_normalized hf.1).2 _
      (bairePrefix_mem ha hn) _ (bairePrefix_mem ha hm) (bairePrefix_length_mono a hnm)) hnU
    exact hbranches m hm (disjoint_open_borelSeparated hT hU hW hUW hmU hmW)
  · have hnW := Subset.trans ((baireImageScheme_normalized hg.1).2 _
      (bairePrefix_mem hb hm) _ (bairePrefix_mem hb hn) (bairePrefix_length_mono b hmn)) hmW
    exact hbranches n hn (disjoint_open_borelSeparated hT hU hW hUW hnU hnW)

/-- **Source:** Jech, Lemma 11.11, the Sigma-one-one Separation Principle, p.146.
**Statement:** Every pair of disjoint analytic subsets of a Polish space is separated by an actual Borel set.
**Proof:** Empty cases are immediate; otherwise apply the proved
parametrized separation theorem to their continuous Baire maps.
**Formalization:** Returns the source's exact two containment conditions and includes all empty cases.
**Axiom note:** Uses the stated CountableChoice assumption, with no Dependent Choice strengthening. -/
theorem lemma_11_11 (hCC : CountableChoice V) {T X A B : V}
    (hP : IsPolishSpace T X) (hA : IsAnalytic T X A) (hB : IsAnalytic T X B)
    (hdisj : inter A B = empty) : IsBorelSeparated T X A B := by
  rcases hA.2 with he | ⟨f, hf, hr⟩
  · exact he.symm ▸ empty_borelSeparated hB.1
  rcases hB.2 with he | ⟨g, hg, hs⟩
  · exact he.symm ▸ (empty_borelSeparated hA.1).symm
  rw [← hr, ← hs] at hdisj ⊢
  exact continuous_disjoint_ranges_separated hCC hP.1 (polish_hausdorff hP) hf hg hdisj

/-- **Source:** Jech, Theorem 11.10 (Suslin), p.145.
**Statement:** An analytic set in a Polish space whose complement is analytic is Borel.
**Proof:** Separate the set from its complement; the separating Borel set must equal the original set.
**Formalization:** The equality follows from both proved containment conditions of Lemma 11.11. -/
theorem theorem_11_10 (hCC : CountableChoice V) {T X A : V}
    (hP : IsPolishSpace T X) (hA : IsAnalytic T X A)
    (hAc : IsAnalytic T X (diff X A)) : IsBorel T X A := by
  classical
  have hdisj : inter A (diff X A) = empty := by
    apply ext
    intro x
    constructor
    · intro hx
      exact ((mem_diff.mp (mem_inter.mp hx).2).2 (mem_inter.mp hx).1).elim
    · exact fun hx => (not_mem_empty x hx).elim
  obtain ⟨D, hD, hAD, hAcD⟩ := lemma_11_11 hCC hP hA hAc hdisj
  have he : D = A := by
    apply Subset.antisymm _ hAD
    intro x hx
    apply Classical.byContradiction
    intro hxA
    exact (mem_diff.mp (hAcD x (mem_diff.mpr ⟨hD.subset x hx, hxA⟩))).2 hx
  exact he ▸ hD

/-- **Source:** Jech, the Borel/analytic/coanalytic characterization following Theorem 11.10, p.145.
**Statement:** A subset of a Polish space is Borel exactly when it and its complement are analytic.
**Proof:** Borel sets and their Borel complements are analytic; Suslin's theorem proves the converse.
**Formalization:** This exact predicate equivalence will identify the first ambiguous projective level with the Borel family. -/
theorem borel_iff_analytic_complement (hCC : CountableChoice V) {T X A : V}
    (hP : IsPolishSpace T X) :
    IsBorel T X A ↔ IsAnalytic T X A ∧ IsAnalytic T X (diff X A) := by
  constructor
  · intro hA
    exact ⟨borel_analytic hCC hP hA,
      borel_analytic hCC hP ((borel_isSigmaAlgebra T X).complement_mem hA)⟩
  · rintro ⟨hA, hAc⟩
    exact theorem_11_10 hCC hP hA hAc

end Jech.Chapter11
