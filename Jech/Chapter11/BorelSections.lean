import Jech.Chapter11.BorelClosure
import Jech.Chapter11.PolishProducts

/-!
# Sections, diagonals, and universal descriptions

## A parameter turns one set into many sets

For a set $U\subseteq X\times Y$ and a parameter $y\in Y$, its
horizontal section is

$$U^y=\{x\in X:(x,y)\in U\}.$$

A universal set packages many subsets of $X$ into one subset of a
product: varying the parameter produces every set in the desired
pointclass. Before constructing such a package, we check that taking
a section does not increase its descriptive rank. The section is the
inverse image under $x\mapsto(x,y)$, and this map is continuous.
The level-preservation theorem from the preceding module therefore
applies directly.

There is another continuous map on a square, the **diagonal map**
$x\mapsto(x,x)$. Once a universal Sigma set has been constructed,
its diagonal section will distinguish the Sigma and Pi levels. This
is a precise form of the familiar diagonal argument: if the
complement of the diagonal set were one of the encoded sections,
evaluate that section at its own parameter.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, sections in equation (11.4), p.140.
**Definition:** Fix the second coordinate of a product subset.
**Rationale:** Parameters of a universal set enumerate its horizontal sections.
**Formalization:** Separation from the first carrier constructs the actual subset. -/
noncomputable def horizontalSection (X U y : V) : V := sep X (fun x => kpair x y ∈ˢ U)

/-- **Source:** Jech, exact universal-section equation (11.4), p.140.
**Statement:** A point belongs to a horizontal section exactly when its pair belongs to U.
**Proof:** Unfold Separation.
**Formalization:** Retains the first-coordinate carrier condition. -/
theorem mem_horizontalSection {X U y x : V} :
    x ∈ˢ horizontalSection X U y ↔ x ∈ˢ X ∧ kpair x y ∈ˢ U := mem_sep

/-- **Source:** Jech, sections as subsets of the first factor, p.140.
**Statement:** Each horizontal section lies in its stated first carrier.
**Proof:** It is a separated subset of that carrier.
**Formalization:** Valid also for parameters outside the second carrier. -/
theorem horizontalSection_subset (X U y : V) : horizontalSection X U y ⊆ˢ X := sep_subset

/-- **Source:** Jech, sections and continuous preimages, pp.140–143.
**Definition:** The actual graph sending x to the pair with a fixed second coordinate.
**Rationale:** Identifies sections as inverse images under a continuous map.
**Formalization:** The graph's exact domain is X. -/
noncomputable def sectionEmbedding (X y : V) : V := graph X (fun x => kpair x y)

/-- **Source:** Jech, fixed-coordinate maps, pp.140–143.
**Statement:** A parameter in Y gives a function from X to X times Y.
**Proof:** Both coordinates satisfy the product membership rule.
**Formalization:** Uses the actual set-coded graph. -/
theorem sectionEmbedding_function {X Y y : V} (hy : y ∈ˢ Y) :
    IsFunctionFrom (sectionEmbedding X y) X (prod X Y) :=
  graph_isFunctionFrom (fun _ hx => kpair_mem_prod.mpr ⟨hx, hy⟩)

/-- **Source:** Jech, continuous sections in the Borel hierarchy, p.140.
**Statement:** Fixing one coordinate gives a continuous map into a product.
**Proof:** Around an image point choose a rectangle; its first factor is a
source-open neighborhood whose image remains inside the rectangle.
**Formalization:** No metric or nonempty-source assumption is needed. -/
theorem sectionEmbedding_continuous {T X S Y y : V} (hT : IsTopologyOn T X)
    (hy : y ∈ˢ Y) :
    IsContinuousFrom (sectionEmbedding X y) X T (prod X Y) (productTopology T X S Y) := by
  have hf := sectionEmbedding_function (X := X) hy
  refine ⟨hf, ?_⟩
  intro U hU
  apply hT.open_of_local
  intro x hx
  obtain ⟨hxX, hxy⟩ := (preimage_mem_iff hf).mp hx
  rw [sectionEmbedding, value_graph_on _ _ hxX] at hxy
  obtain ⟨A, B, hA, _, hxyAB, hAB⟩ := (mem_productTopology.mp hU).2 _ hxy
  have hp := kpair_mem_prod.mp hxyAB
  refine ⟨A, hA, hp.1, ?_⟩
  intro z hz
  have hzX := hT.open_subset hA z hz
  apply (preimage_mem_iff hf).mpr
  refine ⟨hzX, ?_⟩
  rw [sectionEmbedding, value_graph_on _ _ hzX]
  exact hAB _ (kpair_mem_prod.mpr ⟨hz, hp.2⟩)

/-- **Source:** Jech, sections as preimages in equation (11.4), p.140.
**Statement:** A horizontal section equals the inverse image under its fixed-coordinate map.
**Proof:** Evaluate the map at each member of its exact domain.
**Formalization:** An equality of actual subsets, valid for any parameter and any U. -/
theorem horizontalSection_eq_preimage (X U y : V) :
    horizontalSection X U y = inverseImage (sectionEmbedding X y) U := by
  have hf : IsFunctionFrom (sectionEmbedding X y) X (prod X (sing y)) :=
    sectionEmbedding_function (mem_sing.mpr rfl)
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxX, hp⟩ := mem_horizontalSection.mp hx
    apply (preimage_mem_iff hf).mpr
    exact ⟨hxX, (value_graph_on _ _ hxX).symm ▸ hp⟩
  · intro hx
    obtain ⟨hxX, hp⟩ := (preimage_mem_iff hf).mp hx
    rw [sectionEmbedding, value_graph_on _ _ hxX] at hp
    exact mem_horizontalSection.mpr ⟨hxX, hp⟩

/-- **Source:** Jech, sections of Sigma-level product sets, p.140.
**Statement:** A section of a Sigma product set has the same Sigma rank.
**Proof:** Use continuous inverse-image preservation for the fixed-coordinate map.
**Formalization:** The parameter belongs to the actual second carrier. -/
theorem horizontalSection_borelSigma {T X S Y y a U : V}
    (hT : IsTopologyOn T X) (hy : y ∈ˢ Y) (ha : IsOrdinal a)
    (hU : U ∈ˢ borelSigma (productTopology T X S Y) (prod X Y) a) :
    horizontalSection X U y ∈ˢ borelSigma T X a := by
  rw [horizontalSection_eq_preimage]
  exact continuous_borelSigma_preimage (sectionEmbedding_continuous hT hy) ha hU

/-- **Source:** Jech, sections of Pi-level product sets, p.140.
**Statement:** Taking a section preserves the Pi rank as well.
**Proof:** Apply the Pi inverse-image theorem to the same continuous map.
**Formalization:** Uses the defined actual section rather than a substituted predicate. -/
theorem horizontalSection_borelPi {T X S Y y a U : V}
    (hT : IsTopologyOn T X) (hy : y ∈ˢ Y) (ha : IsOrdinal a)
    (hU : U ∈ˢ borelPi (productTopology T X S Y) (prod X Y) a) :
    horizontalSection X U y ∈ˢ borelPi T X a := by
  rw [horizontalSection_eq_preimage]
  exact continuous_borelPi_preimage (sectionEmbedding_continuous hT hy) ha hU

/-- **Source:** Jech, Borel sections in product representations, pp.142–145.
**Statement:** A horizontal section of a Borel product set is Borel.
**Proof:** It is the continuous inverse image of that Borel set.
**Formalization:** Uses the existing Borel sigma algebra on each carrier. -/
theorem horizontalSection_borel {T X S Y y U : V} (hT : IsTopologyOn T X)
    (hS : IsTopologyOn S Y) (hy : y ∈ˢ Y)
    (hU : IsBorel (productTopology T X S Y) (prod X Y) U) :
    IsBorel T X (horizontalSection X U y) := by
  rw [horizontalSection_eq_preimage]
  exact exercise_4_15 hT (productTopology_isTopology hT hS)
    (sectionEmbedding_continuous hT hy) hU

/-- **Source:** Jech, diagonal argument (11.8), p.141.
**Definition:** The internal map assigning the equal-coordinate pair to a point.
**Rationale:** Converts one universal product set into a set of its own parameters.
**Formalization:** A graph on the actual carrier. -/
noncomputable def diagonalMap (X : V) : V := graph X (fun x => kpair x x)

/-- **Source:** Jech, equation (11.8), p.141.
**Statement:** The diagonal map is a function from a carrier into its square.
**Proof:** Both coordinates are the same carrier point.
**Formalization:** Includes exact graph domain and target bounds. -/
theorem diagonalMap_function (X : V) : IsFunctionFrom (diagonalMap X) X (prod X X) :=
  graph_isFunctionFrom (fun _ hx => kpair_mem_prod.mpr ⟨hx, hx⟩)

/-- **Source:** Jech, continuity of the diagonal in Corollary 11.3, p.141.
**Statement:** The diagonal map is continuous for every topology.
**Proof:** A rectangle around a diagonal point pulls back locally to the
intersection of its two open factors.
**Formalization:** The square uses the proved actual product topology. -/
theorem diagonalMap_continuous {T X : V} (hT : IsTopologyOn T X) :
    IsContinuousFrom (diagonalMap X) X T (prod X X) (productTopology T X T X) := by
  have hf := diagonalMap_function X
  refine ⟨hf, ?_⟩
  intro U hU
  apply hT.open_of_local
  intro x hx
  obtain ⟨hxX, hxx⟩ := (preimage_mem_iff hf).mp hx
  rw [diagonalMap, value_graph_on _ _ hxX] at hxx
  obtain ⟨A, B, hA, hB, hxxAB, hAB⟩ := (mem_productTopology.mp hU).2 _ hxx
  have hp := kpair_mem_prod.mp hxxAB
  refine ⟨inter A B, hT.inter_mem hA hB, mem_inter.mpr hp, ?_⟩
  intro z hz
  have hzX := hT.open_subset hA z (mem_inter.mp hz).1
  apply (preimage_mem_iff hf).mpr
  refine ⟨hzX, ?_⟩
  rw [diagonalMap, value_graph_on _ _ hzX]
  exact hAB _ (kpair_mem_prod.mpr (mem_inter.mp hz))

/-- **Source:** Jech, equation (11.8), p.141.
**Definition:** The carrier points whose diagonal pairs belong to U.
**Rationale:** This is the diagonal set used in both hierarchy strictness proofs.
**Formalization:** Separation constructs an actual subset of the parameter carrier. -/
noncomputable def diagonalSection (X U : V) : V := sep X (fun x => kpair x x ∈ˢ U)

/-- **Source:** Jech, exact diagonal equation (11.8), p.141.
**Statement:** Diagonal membership is carrier membership and membership of the equal-coordinate pair.
**Proof:** Unfold Separation.
**Formalization:** Both sides describe the actual defined set. -/
theorem mem_diagonalSection {X U x : V} :
    x ∈ˢ diagonalSection X U ↔ x ∈ˢ X ∧ kpair x x ∈ˢ U := mem_sep

/-- **Source:** Jech, diagonal preimage in Corollary 11.3, p.141.
**Statement:** The diagonal section is exactly the preimage under the diagonal map.
**Proof:** Evaluate that graph on its domain.
**Formalization:** No hypothesis on U beyond its being a set is needed. -/
theorem diagonalSection_eq_preimage (X U : V) :
    diagonalSection X U = inverseImage (diagonalMap X) U := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxX, hp⟩ := mem_diagonalSection.mp hx
    exact (preimage_mem_iff (diagonalMap_function X)).mpr
      ⟨hxX, (value_graph_on _ _ hxX).symm ▸ hp⟩
  · intro hx
    obtain ⟨hxX, hp⟩ := (preimage_mem_iff (diagonalMap_function X)).mp hx
    rw [diagonalMap, value_graph_on _ _ hxX] at hp
    exact mem_diagonalSection.mpr ⟨hxX, hp⟩

/-- **Source:** Jech, Lemma 11.2 and equation (11.4), p.140.
**Definition:** A universal Sigma set has the stated product rank and every
same-rank first-carrier set occurs as one of its sections.
**Rationale:** Separates the precise universal property from its forthcoming construction.
**Formalization:** The product set, parameter, and section equalities are internal. -/
def IsUniversalBorelSigma (T X a U : V) : Prop :=
  U ∈ˢ borelSigma (productTopology T X T X) (prod X X) a ∧
    ∀ A, A ∈ˢ borelSigma T X a → ∃ y, y ∈ˢ X ∧ A = horizontalSection X U y

/-!
## Why universality forces a strict distinction

The diagonal tests a universal description against its own parameter.
This turns the universal property into a concrete witness separating
the Sigma and Pi levels.

<details class="proof" markdown="1">
<summary>Proof of the diagonal contradiction</summary>

Let $U$ be universal at a fixed Sigma level and let
$D=\{x:(x,x)\in U\}$. Continuity of the diagonal keeps $D$ in
the same Sigma level. Suppose it were also in the Pi level. Then
$X\setminus D$ would have the original Sigma rank, so universality
would give a parameter $y$ whose section is precisely that complement.
At this parameter,

$$y\in D\quad\Longleftrightarrow\quad(y,y)\in U
\quad\Longleftrightarrow\quad y\in X\setminus D,$$

a contradiction.

</details>

The next construction supplies such universal sets
at every positive countable Borel rank in Baire space. The argument
below records this consequence for any space where a universal set
has actually been supplied; it does not assert that such a set
exists on an arbitrary carrier.
-/

/-- **Source:** Jech, proof of Corollary 11.3 and equation (11.8), p.141.
**Statement:** A supplied universal Sigma set has a diagonal section at that
Sigma rank which is not at the corresponding Pi rank.
**Proof:** If the diagonal complement were a same-rank section, evaluating
at its own parameter contradicts its defining membership condition.
**Formalization:** Existence of the universal set is a separate construction,
not an assumed global pointclass principle. -/
theorem universalBorelSigma_diagonal {T X a U : V} (hT : IsTopologyOn T X)
    (ha : IsOrdinal a) (hU : IsUniversalBorelSigma T X a U) :
    diagonalSection X U ∈ˢ borelSigma T X a ∧
      ¬ diagonalSection X U ∈ˢ borelPi T X a := by
  refine ⟨?_, ?_⟩
  · rw [diagonalSection_eq_preimage]
    exact continuous_borelSigma_preimage (diagonalMap_continuous hT) ha hU.1
  · intro hD
    obtain ⟨y, hy, he⟩ := hU.2 _ (borelPi_complement hT ha hD)
    classical
    by_cases hyD : y ∈ˢ diagonalSection X U
    · have hs := mem_horizontalSection.mpr ⟨hy, (mem_diagonalSection.mp hyD).2⟩
      have hn := mem_diff.mp (he.symm ▸ hs)
      exact hn.2 hyD
    · have hs : y ∈ˢ horizontalSection X U y := he ▸ mem_diff.mpr ⟨hy, hyD⟩
      exact hyD (mem_diagonalSection.mpr ⟨hy, (mem_horizontalSection.mp hs).2⟩)

end Jech.Chapter11
