import Jech.Chapter11.ProjectivePreimages

/-!
# Comparing adjacent projective levels

The operations defining the hierarchy also explain how its levels
fit together. For every positive natural $n$,

$$\Delta^1_n(X)\subseteq\Sigma^1_n(X)\subseteq\Delta^1_{n+1}(X),
\qquad
\Delta^1_n(X)\subseteq\Pi^1_n(X)\subseteq\Delta^1_{n+1}(X).$$

The first inclusions come directly from the intersection defining
$\Delta^1_n$. The later inclusions contain two different facts:
preservation when the level rises without changing the letter, and
containment in the opposite-letter family at the next level.

A $\Pi^1_n$ set can be projected without changing it: take its
product with the nonempty Baire space. Continuous inverse-image
preservation gives that product the same Pi level. Thus
$\Pi^1_n\subseteq\Sigma^1_{n+1}$; complementing gives
$\Sigma^1_n\subseteq\Pi^1_{n+1}$.

For the same-letter inclusion, begin with a closed-projection
description of an analytic set. Its closed relation is coanalytic,
because its open complement is analytic. At a later stage, apply
the preceding same-letter inclusion to the complementary witness
relation before projecting. This proves both remaining inclusions
by finite induction. Countable Choice enters through the established
fact that open subsets of Polish spaces are analytic.

<details class="proof" markdown="1">
<summary>Proof of the adjacent-level containments</summary>

For a carrier subset $A$ and an inhabited witness space $Y$, the
projection of $A\times Y$ is exactly $A$: keep the first coordinate
in one direction and use a single supplied member of $Y$ in the
other. Apply this identity to the inverse image of $A$ under the
first projection. This proves the cross-letter inclusion without
selecting witnesses separately for different points.

Induct simultaneously over all Polish carriers to prove the
Sigma-to-next-Sigma inclusion. The base case uses the closed witness
relation of an analytic set. At the successor step, write the set
as a projection of a Pi relation. Complement that relation, raise
its Sigma level by induction in the Polish product, and complement
back. The original relation is now in the next Pi family, and its
unchanged projection belongs to the next Sigma family. Complementing
establishes the Pi-to-next-Pi version. Pair the two inclusions to
obtain membership in the next Delta family.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, the elementary projective inclusions following (11.12), p.145.
**Statement:** Projecting a rectangle with nonempty second factor recovers its first factor.
**Proof:** A pair supplies first-factor membership; a fixed second-factor member supplies the reverse witness.
**Formalization:** The first factor is explicitly bounded by the projection carrier. -/
theorem firstProjectionSet_product {X Y A : V} (hA : A ⊆ˢ X) (hne : ∃ y, y ∈ˢ Y) :
    firstProjectionSet X Y (prod A Y) = A := by
  obtain ⟨y, hy⟩ := hne
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨_, z, _, hxz⟩ := mem_firstProjectionSet.mp hx
    exact (kpair_mem_prod.mp hxz).1
  · intro hx
    exact mem_firstProjectionSet.mpr ⟨hA x hx, y, hy, kpair_mem_prod.mpr ⟨hx, hy⟩⟩

/-- **Source:** Jech, Pi-to-next-Sigma inclusion following (11.12), p.145.
**Statement:** Every Pi-n subset of a Polish space is Sigma-(n+1), for positive natural n.
**Proof:** Pull it back under the first projection and project the resulting rectangle again.
**Formalization:** Uses the actual constant-zero Baire point as the single nonempty witness. -/
theorem projectivePi_subset_nextSigma {T X n : V} (hP : IsPolishSpace T X)
    (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) :
    projectivePi T X n ⊆ˢ projectiveSigma T X (vsucc n) := by
  intro A hA
  have hAX := mem_power.mp (projectivePi_subset T X n A hA)
  have hrel := continuous_projectivePi_preimage (polish_product hP baire_polish) hP
    (firstProjection_continuous hP.1 baire_isTopology) hn hA
  rw [projectiveSigma_succ hn hn0]
  refine mem_projectionFamily.mpr ⟨inverseImage (firstProjection X baireSpace) A, hrel, ?_⟩
  rw [firstProjection_preimage hAX, firstProjectionSet_product hAX
    ⟨graph omega (fun _ : V => empty),
      mem_baireSpace.mpr (graph_isFunctionFrom (fun _ _ => empty_mem_omega))⟩]

/-- **Source:** Jech, Sigma-to-next-Pi inclusion following (11.12), p.145.
**Statement:** Every Sigma-n subset of a Polish space is Pi-(n+1), for positive natural n.
**Proof:** Apply the opposite inclusion to its complement and complement back.
**Formalization:** Double complementation uses the proved projective carrier bound. -/
theorem projectiveSigma_subset_nextPi {T X n : V} (hP : IsPolishSpace T X)
    (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) :
    projectiveSigma T X n ⊆ˢ projectivePi T X (vsucc n) := by
  intro A hA
  have hc := projectivePi_subset_nextSigma hP hn hn0 _ (projectiveSigma_complement hA)
  have h := projectiveSigma_complement hc
  rwa [relativeComplement_involution (mem_power.mp (projectiveSigma_subset T X n A hA))] at h

/-- **Source:** Jech, Sigma-level nesting after equation (11.12), p.145.
**Statement:** Raising a positive natural projective Sigma level preserves membership in a Polish space.
**Proof:** Start with a closed projection, then inductively raise the complementary witness relation in the product space.
**Formalization:** The induction is simultaneous over all actual Polish carriers.
**Axiom note:** CountableChoice is explicit in the open-analytic base step. -/
theorem projectiveSigma_subset_nextSigma (hCC : CountableChoice V) {T X n : V}
    (hP : IsPolishSpace T X) (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) :
    projectiveSigma T X n ⊆ˢ projectiveSigma T X (vsucc n) := by
  classical
  have h : ∀ n, n ∈ˢ (omega : V) → n ≠ empty → ∀ T X : V,
      IsPolishSpace T X → projectiveSigma T X n ⊆ˢ projectiveSigma T X (vsucc n) := by
    intro n hn
    apply natural_induction (fun n => n ≠ empty → ∀ T X : V,
      IsPolishSpace T X → projectiveSigma T X n ⊆ˢ projectiveSigma T X (vsucc n)) ?_ ?_ hn
    · intro hz
      exact (hz rfl).elim
    · intro n hn ih _ T X hP A hA
      by_cases hz : n = empty
      · subst n
        rw [projectiveSigma_one] at hA
        obtain ⟨B, hB, hAB⟩ := (analytic_iff_closedProjection hP).mp (mem_analyticSets.mp hA)
        rw [projectiveSigma_succ (vsucc_mem_omega empty_mem_omega) (vsucc_ne_empty empty)]
        refine mem_projectionFamily.mpr ⟨B, ?_, hAB⟩
        exact mem_projectivePi_one.mpr ⟨hB.1,
          open_analytic hCC (polish_product hP baire_polish) hB.2⟩
      · rw [projectiveSigma_succ hn hz] at hA
        obtain ⟨B, hB, hAB⟩ := mem_projectionFamily.mp hA
        rw [projectiveSigma_succ (vsucc_mem_omega hn) (vsucc_ne_empty n)]
        refine mem_projectionFamily.mpr ⟨B, ?_, hAB⟩
        exact mem_projectivePi.mpr ⟨mem_power.mp (projectivePi_subset _ _ _ _ hB),
          ih hz _ _ (polish_product hP baire_polish) _ (projectivePi_complement hB)⟩
  exact h n hn hn0 T X hP

/-- **Source:** Jech, Pi-level nesting after equation (11.12), p.145.
**Statement:** Raising a positive natural Pi level preserves membership in a Polish space.
**Proof:** Raise the Sigma level of its complement and use the Pi membership equivalence.
**Formalization:** Same-carrier complementation keeps all set bounds explicit. -/
theorem projectivePi_subset_nextPi (hCC : CountableChoice V) {T X n : V}
    (hP : IsPolishSpace T X) (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) :
    projectivePi T X n ⊆ˢ projectivePi T X (vsucc n) := by
  intro A hA
  exact mem_projectivePi.mpr ⟨mem_power.mp (projectivePi_subset T X n A hA),
    projectiveSigma_subset_nextSigma hCC hP hn hn0 _ (projectivePi_complement hA)⟩

/-- **Source:** Jech, the first inclusion in each chain following (11.12), p.145.
**Statement:** Each Delta family is contained in its Sigma and Pi families.
**Proof:** Both containments are the two projections of intersection membership.
**Formalization:** Valid at every totalized level. -/
theorem projectiveDelta_subsets (T X n : V) :
    projectiveDelta T X n ⊆ˢ projectiveSigma T X n ∧
      projectiveDelta T X n ⊆ˢ projectivePi T X n :=
  ⟨inter_subset_left _ _, inter_subset_right _ _⟩

/-- **Source:** Jech, Sigma-to-next-Delta inclusion following (11.12), p.145.
**Statement:** Every Sigma-n set belongs to both families at the next level.
**Proof:** Combine the same-letter and cross-letter inclusions.
**Formalization:** The target is the actual intersection defining Delta. -/
theorem projectiveSigma_subset_nextDelta (hCC : CountableChoice V) {T X n : V}
    (hP : IsPolishSpace T X) (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) :
    projectiveSigma T X n ⊆ˢ projectiveDelta T X (vsucc n) := by
  intro A hA
  exact mem_projectiveDelta.mpr ⟨projectiveSigma_subset_nextSigma hCC hP hn hn0 A hA,
    projectiveSigma_subset_nextPi hP hn hn0 A hA⟩

/-- **Source:** Jech, Pi-to-next-Delta inclusion following (11.12), p.145.
**Statement:** Every Pi-n set belongs to both families at the next level.
**Proof:** Combine the cross-letter and same-letter inclusions.
**Formalization:** Includes every positive internal natural level. -/
theorem projectivePi_subset_nextDelta (hCC : CountableChoice V) {T X n : V}
    (hP : IsPolishSpace T X) (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) :
    projectivePi T X n ⊆ˢ projectiveDelta T X (vsucc n) := by
  intro A hA
  exact mem_projectiveDelta.mpr ⟨projectivePi_subset_nextSigma hP hn hn0 A hA,
    projectivePi_subset_nextPi hCC hP hn hn0 A hA⟩

end Jech.Chapter11
