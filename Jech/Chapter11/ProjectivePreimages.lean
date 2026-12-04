import Jech.Chapter11.ProjectiveHierarchy
import Jech.Chapter11.BorelSubspaces

/-!
# Projective descriptions survive continuous changes of coordinates

Suppose membership in $A\subseteq Y$ is described by a projective
formula, and a continuous map $f:X\to Y$ tells us which point of $Y$
to observe. Replacing that observed point by $f(x)$ preserves the
projective level. This is the continuous inverse-image principle.

At the first level we already proved the principle for analytic sets.
For a later Sigma level, write $A$ as the projection of a preceding
Pi relation $C\subseteq Y\times\mathcal N$. The pulled-back relation
tests $(f(x),a)\in C$, keeping the same Baire witness $a$. Its
projection is exactly $f^{-1}(A)$. Complement commutes with inverse
image, so the Pi case follows from the Sigma case at every level.

Consequently a homeomorphism preserves projective rank in both
directions: its direct image is the inverse image under its continuous
inverse. Sections and diagonals also retain their projective levels.
Those two special coordinate maps will be used in the universal-set
construction and its diagonal contradiction.

<details class="proof" markdown="1">
<summary>Proof of preservation at every finite level</summary>

Induct on the internal natural level, simultaneously for all Polish
source and target spaces. The simultaneous formulation is necessary:
the successor step applies the induction hypothesis to the product
spaces $X\times\mathcal N$ and $Y\times\mathcal N$. Products remain
Polish, and the product of $f$ with the identity is continuous.
Unpack the one relation witnessing membership at the successor level,
take its coordinate inverse image, and use the exact projection
identity proved earlier. No sequence of independently chosen witnesses
is needed, so this preservation theorem uses no additional Choice
assumption. The auxiliary level zero is empty and causes no exception.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, continuous inverse images in the projective hierarchy, pp.144–145.
**Statement:** A continuous map between Polish spaces preserves every natural Sigma level under inverse image.
**Proof:** Natural induction, simultaneously in both spaces, pulls the witnessing
Pi relation back under the product of the map and the identity of Baire space.
**Formalization:** Uses an actual coordinate graph and the exact projection/preimage equality.
**Axiom note:** No additional CountableChoice premise is needed. -/
theorem continuous_projectiveSigma_preimage {T X S Y f n A : V}
    (hP : IsPolishSpace T X) (hQ : IsPolishSpace S Y)
    (hf : IsContinuousFrom f X T Y S) (hn : n ∈ˢ (omega : V))
    (hA : A ∈ˢ projectiveSigma S Y n) :
    inverseImage f A ∈ˢ projectiveSigma T X n := by
  classical
  have hpres : ∀ n, n ∈ˢ (omega : V) → ∀ T X S Y f A : V,
      IsPolishSpace T X → IsPolishSpace S Y → IsContinuousFrom f X T Y S →
        A ∈ˢ projectiveSigma S Y n → inverseImage f A ∈ˢ projectiveSigma T X n := by
    intro n hn
    apply natural_induction (fun n => ∀ T X S Y f A : V,
      IsPolishSpace T X → IsPolishSpace S Y → IsContinuousFrom f X T Y S →
        A ∈ˢ projectiveSigma S Y n → inverseImage f A ∈ˢ projectiveSigma T X n) ?_ ?_ hn
    · intro T X S Y f A _ _ _ hA
      rw [projectiveSigma_zero] at hA
      exact (not_mem_empty A hA).elim
    · intro n hn ih T X S Y f A hP hQ hf hA
      by_cases hz : n = empty
      · subst n
        rw [projectiveSigma_one] at hA ⊢
        exact mem_analyticSets.mpr
          (analytic_continuous_preimage hP hQ hf (mem_analyticSets.mp hA))
      rw [projectiveSigma_succ hn hz] at hA ⊢
      obtain ⟨C, hC, rfl⟩ := mem_projectionFamily.mp hA
      let p := coordinateProductMap X baireSpace f (identityOrderMap baireSpace)
      have hp : IsContinuousFrom p (prod X baireSpace)
          (productTopology T X baireTopology baireSpace) (prod Y baireSpace)
          (productTopology S Y baireTopology baireSpace) :=
        coordinateProductMap_continuous hP.1 baire_isTopology hf
          (continuous_identityMap baire_isTopology)
      refine mem_projectionFamily.mpr ⟨inverseImage p C, ?_,
        (firstProjectionSet_coordinatePreimage hf.1).symm⟩
      obtain ⟨D, hD, rfl⟩ := mem_complementFamily.mp hC
      rw [preimage_relativeComplement hp.1]
      exact projectiveSigma_complement (ih _ _ _ _ _ _
        (polish_product hP baire_polish) (polish_product hQ baire_polish) hp hD)
  exact hpres n hn T X S Y f A hP hQ hf hA

/-- **Source:** Jech, continuous-preimage duality in the projective hierarchy, pp.144–145.
**Statement:** Continuous inverse images between Polish spaces preserve each natural Pi level.
**Proof:** Complement a Sigma witness and commute inverse image with relative complement.
**Formalization:** The source and target carriers are those of the actual continuous graph. -/
theorem continuous_projectivePi_preimage {T X S Y f n A : V}
    (hP : IsPolishSpace T X) (hQ : IsPolishSpace S Y)
    (hf : IsContinuousFrom f X T Y S) (hn : n ∈ˢ (omega : V))
    (hA : A ∈ˢ projectivePi S Y n) : inverseImage f A ∈ˢ projectivePi T X n := by
  obtain ⟨B, hB, rfl⟩ := mem_complementFamily.mp hA
  rw [preimage_relativeComplement hf.1]
  exact projectiveSigma_complement (continuous_projectiveSigma_preimage hP hQ hf hn hB)

/-- **Source:** Jech, coordinate invariance of the projective hierarchy, pp.144–145.
**Statement:** Continuous inverse images preserve every natural Delta level.
**Proof:** Preserve its Sigma and Pi memberships separately.
**Formalization:** Uses the actual intersection definition of the ambiguous level. -/
theorem continuous_projectiveDelta_preimage {T X S Y f n A : V}
    (hP : IsPolishSpace T X) (hQ : IsPolishSpace S Y)
    (hf : IsContinuousFrom f X T Y S) (hn : n ∈ˢ (omega : V))
    (hA : A ∈ˢ projectiveDelta S Y n) : inverseImage f A ∈ˢ projectiveDelta T X n := by
  have ha := mem_projectiveDelta.mp hA
  exact mem_projectiveDelta.mpr ⟨continuous_projectiveSigma_preimage hP hQ hf hn ha.1,
    continuous_projectivePi_preimage hP hQ hf hn ha.2⟩

/-- **Source:** Jech, homeomorphic coding in the proof of Lemma 11.8, p.145.
**Statement:** A homeomorphism between Polish spaces preserves every natural Sigma level under direct image.
**Proof:** Rewrite the image as the inverse image under the continuous inverse graph.
**Formalization:** Both the Replacement image and its set-coded inverse are retained. -/
theorem projectiveSigma_homeomorphism_image {T X S Y f n A : V}
    (hP : IsPolishSpace T X) (hQ : IsPolishSpace S Y)
    (hf : IsHomeomorphismFrom f X T Y S) (hn : n ∈ˢ (omega : V))
    (hA : A ∈ˢ projectiveSigma T X n) : image (value f) A ∈ˢ projectiveSigma S Y n := by
  rw [bijection_image_eq_inverse_preimage hf.1
    (mem_power.mp (projectiveSigma_subset T X n A hA))]
  exact continuous_projectiveSigma_preimage hQ hP hf.2.2 hn hA

/-- **Source:** Jech, the Pi relation transported in equation (11.14), p.145.
**Statement:** A homeomorphism between Polish spaces preserves each natural Pi level under direct image.
**Proof:** Apply Pi inverse-image closure to the continuous inverse graph.
**Formalization:** The image stays in the corresponding actual target family. -/
theorem projectivePi_homeomorphism_image {T X S Y f n A : V}
    (hP : IsPolishSpace T X) (hQ : IsPolishSpace S Y)
    (hf : IsHomeomorphismFrom f X T Y S) (hn : n ∈ˢ (omega : V))
    (hA : A ∈ˢ projectivePi T X n) : image (value f) A ∈ˢ projectivePi S Y n := by
  rw [bijection_image_eq_inverse_preimage hf.1
    (mem_power.mp (projectivePi_subset T X n A hA))]
  exact continuous_projectivePi_preimage hQ hP hf.2.2 hn hA

/-- **Source:** Jech, sections in the universal projective construction, p.145.
**Statement:** Fixing a parameter in a Polish product preserves each natural Sigma level.
**Proof:** The section is the inverse image under the continuous fixed-coordinate embedding.
**Formalization:** The parameter has an explicit membership proof in the second carrier. -/
theorem projectiveSigma_horizontalSection {T X S Y n U y : V}
    (hP : IsPolishSpace T X) (hQ : IsPolishSpace S Y) (hn : n ∈ˢ (omega : V))
    (hy : y ∈ˢ Y)
    (hU : U ∈ˢ projectiveSigma (productTopology T X S Y) (prod X Y) n) :
    horizontalSection X U y ∈ˢ projectiveSigma T X n := by
  rw [horizontalSection_eq_preimage]
  exact continuous_projectiveSigma_preimage hP (polish_product hP hQ)
    (sectionEmbedding_continuous hP.1 hy) hn hU

/-- **Source:** Jech, complementary sections in Lemma 11.8, p.145.
**Statement:** A section of a natural Pi-level set has the same Pi level.
**Proof:** Apply Pi inverse-image closure to the fixed-coordinate embedding.
**Formalization:** Both factors are actual Polish spaces. -/
theorem projectivePi_horizontalSection {T X S Y n U y : V}
    (hP : IsPolishSpace T X) (hQ : IsPolishSpace S Y) (hn : n ∈ˢ (omega : V))
    (hy : y ∈ˢ Y)
    (hU : U ∈ˢ projectivePi (productTopology T X S Y) (prod X Y) n) :
    horizontalSection X U y ∈ˢ projectivePi T X n := by
  rw [horizontalSection_eq_preimage]
  exact continuous_projectivePi_preimage hP (polish_product hP hQ)
    (sectionEmbedding_continuous hP.1 hy) hn hU

end Jech.Chapter11
