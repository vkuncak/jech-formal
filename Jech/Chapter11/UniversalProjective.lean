import Jech.Chapter11.ProjectiveUniversalMaps
import Jech.Chapter11.UniversalOpen

/-!
# Universal projective sets and diagonalization

## Lemma 11.8 — one set codes a whole projective level

For every positive natural number $n$, there is a
$\Sigma^1_n$ subset $U$ of $\mathcal N^2$ such that every
$\Sigma^1_n$ subset $A$ of $\mathcal N$ occurs as a section:

$$A=\{x\in\mathcal N:(x,y)\in U\}$$

for some $y\in\mathcal N$. Thus the parameter ranges over a fixed
space while the encoded sets range over the entire level.

The same explicit construction works at the first and every later
stage. At the first stage, begin with the universal open set already
constructed for the Borel hierarchy. A closed relation becomes an
open set after interleaving its coordinates and complementing, so
that universal open set can code its complement. At a later stage,
a preceding universal projective set plays the same role.

<details class="proof" markdown="1">
<summary>Proof of Lemma 11.8</summary>

Let $V$ be universal open at the first stage, or universal
$\Sigma^1_n$ at a later stage. Form

$$U=\{(x,y):\exists a\in\mathcal N\;(h(x,a),y)\notin V\},$$

using the actual interleaving homeomorphism. In the first case the
three-coordinate witness relation is closed, so $U$ is analytic.
In the later case the relation is $\Pi^1_n$ by continuous
inverse-image closure, so its projection is $\Sigma^1_{n+1}$.

An arbitrary set at the new level is the projection of a closed
relation $B$ at the first stage, or a $\Pi^1_n$ relation later.
This is exactly the normal form (11.14), including the empty case.
The complement of $h(B)$ is open or $\Sigma^1_n$, respectively.
Choose its one parameter in $V$. The checked section identity for
the displayed construction says that the same parameter codes the
projection of $B$ in $U$. Finite induction now gives every positive
natural level. Each step uses one supplied relation and one supplied
universal set; no countable family of choices is required.

</details>

## Corollary 11.9 — a level differs from its complement dual

For every positive natural $n$, some $\Sigma^1_n$ subset of Baire
space is not $\Pi^1_n$. The distinction is witnessed by the diagonal
of the actual universal set, rather than by a cardinality comparison.

<details class="proof" markdown="1">
<summary>Proof of Corollary 11.9</summary>

Let $D=\{x:(x,x)\in U\}$. The diagonal map is continuous, so
$D$ remains $\Sigma^1_n$. If it were also $\Pi^1_n$, its
complement would be $\Sigma^1_n$ and therefore a section of $U$
at some parameter $y$. At that very point, $y\in D$ would hold
exactly when $y\notin D$, a contradiction. In particular, analytic
sets in Baire space are not closed under complementation.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, the universal property in Lemma 11.8, p.145.
**Definition:** A Sigma-level subset of a square whose sections enumerate every same-level subset of its factor.
**Rationale:** Records both the complexity of the code set and the completeness of its parameterization.
**Formalization:** The universal set, sections, parameters, and level are internal sets. -/
def IsUniversalProjectiveSigma (T X n U : V) : Prop :=
  U ∈ˢ projectiveSigma (productTopology T X T X) (prod X X) n ∧
    ∀ A, A ∈ˢ projectiveSigma T X n → ∃ y, y ∈ˢ X ∧ A = horizontalSection X U y

/-- **Source:** Jech, the first-stage complexity calculation in Lemma 11.8, p.145.
**Statement:** Applying the explicit complement-projection step to an open Baire-square set gives an analytic set.
**Proof:** The witness relation is a continuous inverse image of a closed complement.
**Formalization:** Constructs a closed projection on the unchanged Baire-square carrier. -/
theorem projectiveUniversalStep_analytic {U : V}
    (hU : U ∈ˢ productTopology baireTopology baireSpace baireTopology baireSpace) :
    IsAnalytic (productTopology baireTopology baireSpace baireTopology baireSpace)
      (prod baireSpace baireSpace) (projectiveUniversalStep U) := by
  apply closedProjection_analytic (polish_product baire_polish baire_polish)
  exact ⟨inverseImage projectiveWitnessMap (diff (prod baireSpace baireSpace) U),
    projectiveWitnessMap_continuous.closed_preimage
      ((productTopology_isTopology baire_isTopology baire_isTopology).closed_complement hU), rfl⟩

/-- **Source:** Jech, the later-stage complexity calculation in Lemma 11.8, p.145.
**Statement:** The explicit step sends a Sigma-n code set to a Sigma-(n+1) code set.
**Proof:** Its witness relation is Pi-n by complement duality and continuous inverse-image preservation.
**Formalization:** Uses the defining projection equation at a nonzero internal natural level. -/
theorem projectiveUniversalStep_sigma {U n : V} (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty)
    (hU : U ∈ˢ projectiveSigma
      (productTopology baireTopology baireSpace baireTopology baireSpace)
      (prod baireSpace baireSpace) n) :
    projectiveUniversalStep U ∈ˢ projectiveSigma
      (productTopology baireTopology baireSpace baireTopology baireSpace)
      (prod baireSpace baireSpace) (vsucc n) := by
  rw [projectiveSigma_succ hn hn0]
  apply mem_projectionFamily.mpr
  refine ⟨inverseImage projectiveWitnessMap (diff (prod baireSpace baireSpace) U), ?_, rfl⟩
  exact continuous_projectivePi_preimage
    (polish_product (polish_product baire_polish baire_polish) baire_polish)
    (polish_product baire_polish baire_polish) projectiveWitnessMap_continuous hn
    (projectiveSigma_complement hU)

/-- **Source:** Jech, the n=1 case of Lemma 11.8 and equation (11.14), p.145.
**Statement:** The explicit step applied to a universal open set is universal analytic.
**Proof:** Express each analytic set as a closed projection, complement its interleaved image,
and use the supplied open parameter and the exact section identity.
**Formalization:** Handles the empty analytic set through its actual empty closed relation. -/
theorem projectiveUniversalStep_one {U : V}
    (hU : IsUniversalBorelSigma baireTopology baireSpace (vsucc empty) U) :
    IsUniversalProjectiveSigma baireTopology baireSpace (vsucc empty) (projectiveUniversalStep U) := by
  refine ⟨?_, ?_⟩
  · rw [projectiveSigma_one]
    have hopen := hU.1
    rw [borelSigma_one] at hopen
    exact mem_analyticSets.mpr (projectiveUniversalStep_analytic hopen)
  · intro A hA
    rw [projectiveSigma_one] at hA
    obtain ⟨B, hB, hAB⟩ := (analytic_iff_closedProjection baire_polish).mp (mem_analyticSets.mp hA)
    have hC := (baireInterleave_product_homeomorphism.closed_image hB).2
    have hc : diff baireSpace (image (value baireInterleaveMap) B) ∈ˢ
        borelSigma baireTopology baireSpace (vsucc empty) := by
      rw [borelSigma_one]
      exact hC
    obtain ⟨y, hy, hcode⟩ := hU.2 _ hc
    exact ⟨y, hy, hAB.trans (projectiveUniversalStep_section hB.1 hy hcode)⟩

/-- **Source:** Jech, the induction step of Lemma 11.8 and equations (11.13)–(11.14), p.145.
**Statement:** The explicit step upgrades a universal Sigma-n set to a universal Sigma-(n+1) set.
**Proof:** Transport each supplied Pi-n projection relation by interleaving, complement it,
code that Sigma-n set with the preceding universal set, and recover its projection as a section.
**Formalization:** Both the membership rank and the full parameter-surjectivity property are proved. -/
theorem projectiveUniversalStep_successor {U n : V}
    (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty)
    (hU : IsUniversalProjectiveSigma baireTopology baireSpace n U) :
    IsUniversalProjectiveSigma baireTopology baireSpace (vsucc n) (projectiveUniversalStep U) := by
  refine ⟨projectiveUniversalStep_sigma hn hn0 hU.1, ?_⟩
  intro A hA
  rw [projectiveSigma_succ hn hn0] at hA
  obtain ⟨B, hB, hAB⟩ := mem_projectionFamily.mp hA
  have hBi := projectivePi_homeomorphism_image (polish_product baire_polish baire_polish)
    baire_polish baireInterleave_product_homeomorphism hn hB
  obtain ⟨y, hy, hcode⟩ := hU.2 _ (projectivePi_complement hBi)
  exact ⟨y, hy, hAB.trans (projectiveUniversalStep_section
    (mem_power.mp (projectivePi_subset _ _ _ _ hB)) hy hcode)⟩

/-- **Source:** Jech, Lemma 11.8, p.145.
**Statement:** Every positive internal natural projective Sigma level on Baire space has an actual universal set.
**Proof:** Start with the constructed universal open set and iterate the proved complement-projection step.
**Formalization:** This is unconditional existence at every source level, not a conditional universal-property wrapper.
**Axiom note:** No additional Choice premise is needed for the finite induction. -/
theorem lemma_11_8 {n : V} (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) :
    ∃ U, IsUniversalProjectiveSigma baireTopology baireSpace n U := by
  classical
  have h : ∀ m, m ∈ˢ (omega : V) → m ≠ empty →
      ∃ U, IsUniversalProjectiveSigma baireTopology baireSpace m U := by
    intro m hm
    apply natural_induction (fun m => m ≠ empty →
      ∃ U, IsUniversalProjectiveSigma baireTopology baireSpace m U) ?_ ?_ hm
    · intro hz
      exact (hz rfl).elim
    · intro m hm ih _
      by_cases hz : m = empty
      · subst m
        obtain ⟨U, hU⟩ := universalBorelSigma_one (V := V)
        exact ⟨projectiveUniversalStep U, projectiveUniversalStep_one hU⟩
      · obtain ⟨U, hU⟩ := ih hz
        exact ⟨projectiveUniversalStep U, projectiveUniversalStep_successor hm hz hU⟩
  exact h n hn hn0

/-- **Source:** Jech, diagonal argument for Corollary 11.9, p.145.
**Statement:** The diagonal of a universal projective Sigma set is at that level but outside its Pi dual.
**Proof:** Continuous inverse image preserves Sigma membership, while a parameter coding its complement contradicts itself.
**Formalization:** Valid for any Polish carrier supplied with an actual universal set. -/
theorem universalProjectiveSigma_diagonal {T X n U : V} (hP : IsPolishSpace T X)
    (hn : n ∈ˢ (omega : V)) (hU : IsUniversalProjectiveSigma T X n U) :
    diagonalSection X U ∈ˢ projectiveSigma T X n ∧
      ¬ diagonalSection X U ∈ˢ projectivePi T X n := by
  refine ⟨?_, ?_⟩
  · rw [diagonalSection_eq_preimage]
    exact continuous_projectiveSigma_preimage hP (polish_product hP hP)
      (diagonalMap_continuous hP.1) hn hU.1
  · intro hD
    obtain ⟨y, hy, he⟩ := hU.2 _ (projectivePi_complement hD)
    classical
    by_cases hyD : y ∈ˢ diagonalSection X U
    · have hs := mem_horizontalSection.mpr ⟨hy, (mem_diagonalSection.mp hyD).2⟩
      exact (mem_diff.mp (he.symm ▸ hs)).2 hyD
    · have hs : y ∈ˢ horizontalSection X U y := he ▸ mem_diff.mpr ⟨hy, hyD⟩
      exact hyD (mem_diagonalSection.mpr ⟨hy, (mem_horizontalSection.mp hs).2⟩)

/-- **Source:** Jech, Corollary 11.9, p.145.
**Statement:** At every positive natural level a Sigma projective subset of Baire space fails the corresponding Pi property.
**Proof:** Take the diagonal of the actual universal set supplied by Lemma 11.8.
**Formalization:** The witness is an actual subset with a proved negative membership assertion. -/
theorem corollary_11_9 {n : V} (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) :
    ∃ A, A ∈ˢ projectiveSigma baireTopology baireSpace n ∧
      ¬ A ∈ˢ projectivePi baireTopology baireSpace n := by
  obtain ⟨U, hU⟩ := lemma_11_8 hn hn0
  exact ⟨diagonalSection baireSpace U, universalProjectiveSigma_diagonal baire_polish hn hU⟩

end Jech.Chapter11
