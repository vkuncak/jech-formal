import Jech.Chapter09.ReflectedSequences
import Jech.Chapter09.FiniteConfigurationEnds

/-!
# Raising the arity by one binary exponent

The reflected sequence turns a coloring of $(n+1)$-element subsets
of $(2^\lambda)^+$ into a coloring of $n$-element subsets of
$\lambda^+$. Let $x$ be the injective sequence inside the reflection
set, and let $u$ be its fixed external comparison point. On index
configurations define

$$g(D)=f(x[D]\cup\{u\}),\qquad D\in[\lambda^+]^n.$$

If $Z$ is a successor-sized index configuration, remove its largest
index $\alpha$. Every point of the remaining image was chosen before
$x_\alpha$. The reflected-sequence identity therefore gives

$$f(x[Z])=g(Z\setminus\{\alpha\}).$$

A homogeneous index subset for $g$ consequently has an equally sized
image homogeneous for $f$. The sequence need not increase in the
source ordinal: only the construction indices are ordered, and the
injection preserves each configuration's exact size.

## The lifting step

**Statement.** Let $\lambda$ be infinite, let the color carrier $I$
have size at most $\lambda$, and let $n$ be finite. If

$$\lambda^+\longrightarrow(B)^n_{|I|},$$

then

$$(2^\lambda)^+\longrightarrow(B)^{n+1}_{|I|}.$$

Here $B$ can be any actual target carrier; when it is a cardinal this
is the usual cardinal arrow statement. The following induction will
apply the step repeatedly.

<details class="proof" markdown="1">
<summary>Reflection, index configurations, and the final image</summary>

Construct the proved reflection set $A$ of size $2^\lambda$ inside
its successor cardinal. Initiality leaves an actual point $u$ outside
$A$. The canonical recursion gives an injective $\lambda^+$-sequence
inside $A$ matching $u$ on every earlier configuration.

Its lower coloring $g$ is legitimate because the image of a finite
index configuration has the same size, and $u$ is absent from that
image. The assumed lower-arity relation gives an index subset $H$ of
the requested size. Every successor-sized configuration in $x[H]$
is the image of a unique equally sized configuration in $H$.
Remove the largest index in each of two such configurations and use
the displayed reduction. Homogeneity of $g$ equates the two resulting
values, proving homogeneity of $f$ on the whole image.

The image's exact size follows from restriction of the same internal
injection graph. Thus no identification of an arbitrary set with an
ordinal, and no silent change from size to inherited order type,
is used in the passage.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private theorem lifting_image_adjoin (F : V → V) (X a : V) :
    image F (binUnion X (sing a)) = binUnion (image F X) (sing (F a)) := by
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, hyx⟩ := mem_image.mp hy
    rcases mem_binUnion.mp hx with hx | hx
    · exact mem_binUnion.mpr (Or.inl (mem_image.mpr ⟨x, hx, hyx⟩))
    · exact mem_binUnion.mpr (Or.inr (mem_sing.mpr (hyx.trans (congrArg F (mem_sing.mp hx)))))
  · intro hy
    rcases mem_binUnion.mp hy with hy | hy
    · obtain ⟨x, hx, hyx⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨x, mem_binUnion.mpr (Or.inl hx), hyx⟩
    · exact mem_image.mpr ⟨a, mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)), mem_sing.mp hy⟩

/-- **Source:** Jech, Chapter 9, the lower-arity coloring G in the induction proof of Theorem 9.6, p.111.
**Definition:** Color an index configuration by the original color of its reflected-sequence image together with the external comparison point.
**Rationale:** The reflected extension equation will recover every successor-configuration color from this lower-arity value.
**Formalization:** The graph has exact domain the n-subsets of l-successor, and its point-image uses the actual recursive assignment. -/
noncomputable def reflectedLowerColoring (k A l n f u : V) : V :=
  graph (subsetsOfSize (cardinalSuccessor l) n) (fun D =>
    value f (binUnion (image (reflectedEndpointValue k A n f u) D) (sing u)))

/-- **Source:** Jech, Chapter 9, typing of G in the proof of Theorem 9.6.
**Statement:** The reflected lower coloring is a legitimate n-arity coloring into the original color carrier.
**Proof:** Injectivity preserves the finite index-configuration size, all image points lie in the reflection set, and the external point is fresh, so adjoining it gives a legitimate original configuration.
**Formalization:** All domain and codomain claims concern actual internal graphs and exact finite sizes. -/
theorem reflectedLowerColoring_isColoring (hAC : AxiomOfChoice V) {k A l n f u I : V}
    (hk : IsOrdinal k) (hR : IsReflectionSet k l n f A)
    (hu : u ∈ˢ k) (huA : ¬ u ∈ˢ A) (hn : n ∈ˢ (omega : V))
    (hf : IsColoring f k (vsucc n) I) :
    IsColoring (reflectedLowerColoring k A l n f u) (cardinalSuccessor l) n I := by
  apply graph_isFunctionFrom
  intro D hD
  have hD' := mem_subsetsOfSize.mp hD
  let F := reflectedEndpointValue k A n f u
  have hsize : HasSize (image F D) n := hasSize_image_injective hD'.2
    (fun a ha b hb he => reflectedEndpointValue_injective hAC hk hR hu huA
      (hD'.1 a ha) (hD'.1 b hb) he)
  have him : image F D ⊆ˢ A := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact (reflectedEndpointValue_spec hAC hk hR hu huA (hD'.1 a ha)).1
  apply function_value_mem hf
  refine mem_subsetsOfSize.mpr ⟨?_, hasSize_adjoin hsize hn (fun h => huA (him u h))⟩
  intro x hx
  rcases mem_binUnion.mp hx with hx | hx
  · exact hR.1 x (him x hx)
  · exact (mem_sing.mp hx).symm ▸ hu

/-- **Source:** Jech, Chapter 9, the configuration reduction in the proof of Theorem 9.6, p.111.
**Statement:** Every successor-sized index configuration has a predecessor-sized subset whose lower color equals the original color of the whole reflected image.
**Proof:** Remove the largest construction index, use the reflected profile identity on the earlier image, and identify the image of adjoining that largest index with adjoining its sequence value.
**Formalization:** The maximum belongs to the index order, not the potentially nonincreasing source-value order; all remaining configurations have proved exact sizes. -/
theorem reflected_configuration_reduction (hAC : AxiomOfChoice V) {k A l n f u Z : V}
    (hk : IsOrdinal k) (hR : IsReflectionSet k l n f A)
    (hu : u ∈ˢ k) (huA : ¬ u ∈ˢ A) (hn : n ∈ˢ (omega : V))
    (hZ : Z ∈ˢ subsetsOfSize (cardinalSuccessor l) (vsucc n)) :
    ∃ D, D ∈ˢ subsetsOfSize Z n ∧
      value f (image (reflectedEndpointValue k A n f u) Z) =
        value (reflectedLowerColoring k A l n f u) D := by
  let F := reflectedEndpointValue k A n f u
  have ht := (cardinalSuccessor_isCardinal l).ordinal
  have hZ' := mem_subsetsOfSize.mp hZ
  obtain ⟨a, haZ, hDsize, hmax⟩ := successor_subset_maximum ht hn hZ
  let D := diff Z (sing a)
  have hDZ : D ⊆ˢ Z := fun _ h => (mem_diff.mp h).1
  have hDt : D ⊆ˢ cardinalSuccessor l := Subset.trans hDZ hZ'.1
  have hDa : D ⊆ˢ a := by
    intro b hb
    rcases hmax b (hDZ b hb) with he | hlt
    · exact ((mem_diff.mp hb).2 (mem_sing.mpr he)).elim
    · exact hlt
  have hFDsize : HasSize (image F D) n := hasSize_image_injective hDsize
    (fun b hb c hc he => reflectedEndpointValue_injective hAC hk hR hu huA
      (hDt b hb) (hDt c hc) he)
  have hFD : image F D ⊆ˢ image F a := by
    intro x hx
    obtain ⟨b, hb, he⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨b, hDa b hb, he⟩
  have hagree := reflectedEndpoint_extension hAC hk hR hu huA (hZ'.1 a haZ)
    (mem_subsetsOfSize.mpr ⟨hFD, hFDsize⟩)
  have himage : image F Z = binUnion (image F D) (sing (F a)) := by
    rw [← finiteConfiguration_remove_adjoin haZ]
    exact lifting_image_adjoin F D a
  have hv : value (reflectedLowerColoring k A l n f u) D =
      value f (binUnion (image F D) (sing u)) :=
    value_graph_on _ _ (mem_subsetsOfSize.mpr ⟨hDt, hDsize⟩)
  exact ⟨D, mem_subsetsOfSize.mpr ⟨hDZ, hDsize⟩,
    (congrArg (value f) himage).trans (hagree.trans hv.symm)⟩

/-- **Source:** Jech, Chapter 9, the homogeneous image at the end of the induction step of Theorem 9.6.
**Statement:** A partition relation on l-successor at arity n yields a requested-size homogeneous set for a successor-arity coloring whenever its reflection set and external point are supplied.
**Proof:** Apply the relation to the actual reflected lower coloring; injectively map the homogeneous index set into the source and reduce every successor-sized image configuration by its largest construction index.
**Formalization:** The target is an arbitrary internal carrier, exact equinumerosity is transported by the proved image bijection, and the coloring graph remains the original one. -/
theorem reflection_partition_lift (hAC : AxiomOfChoice V) {k A l n f u I B : V}
    (hk : IsOrdinal k) (hR : IsReflectionSet k l n f A)
    (hu : u ∈ˢ k) (huA : ¬ u ∈ˢ A) (hn : n ∈ˢ (omega : V))
    (hf : IsColoring f k (vsucc n) I)
    (hpart : PartitionRelation (cardinalSuccessor l) B n I) :
    ∃ H, H ⊆ˢ k ∧ EquinumerousSets H B ∧ IsHomogeneousOn f H (vsucc n) := by
  let F := reflectedEndpointValue k A n f u
  obtain ⟨H, hH, hsize, hhom⟩ := hpart (reflectedLowerColoring k A l n f u)
    (reflectedLowerColoring_isColoring hAC hk hR hu huA hn hf)
  have hinj : ∀ a, a ∈ˢ H → ∀ b, b ∈ˢ H → F a = F b → a = b :=
    fun a ha b hb he => reflectedEndpointValue_injective hAC hk hR hu huA (hH a ha) (hH b hb) he
  have hequi : EquinumerousSets H (image F H) :=
    hasSize_image_injective (EquinumerousSets.refl H) hinj
  refine ⟨image F H, ?_, hequi.symm.trans hsize, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact hR.1 _ (reflectedEndpointValue_spec hAC hk hR hu huA (hH a ha)).1
  · intro X hX Y hY
    rw [subsetsOfSize_image hinj] at hX hY
    obtain ⟨Z, hZ, rfl⟩ := mem_image.mp hX
    obtain ⟨W, hW, rfl⟩ := mem_image.mp hY
    obtain ⟨D, hD, hvD⟩ := reflected_configuration_reduction hAC hk hR hu huA hn
      (subsetsOfSize_mono hH Z hZ)
    obtain ⟨E, hE, hvE⟩ := reflected_configuration_reduction hAC hk hR hu huA hn
      (subsetsOfSize_mono hH W hW)
    exact hvD.trans ((hhom D (subsetsOfSize_mono (mem_subsetsOfSize.mp hZ).1 D hD)
      E (subsetsOfSize_mono (mem_subsetsOfSize.mp hW).1 E hE)).trans hvE.symm)

/-- **Source:** Jech, Chapter 9, the lifting step in Theorem 9.6 and its cardinal generalization in Exercise 9.2, pp.111,121.
**Statement:** For an infinite cardinal l and at most l colors, an n-arity partition relation at l-successor lifts to the successor arity at the successor of two to l.
**Proof:** Construct the proved binary-power-sized reflection set, use initiality to choose a point outside it in the larger successor cardinal, and apply the reflected-sequence lifting theorem.
**Formalization:** This includes the source's reflection closure and recursive fresh endpoints as actual internal constructions, with the same explicit AC premise throughout. -/
theorem erdosRado_lifting (hAC : AxiomOfChoice V) {l n I B : V}
    (hl : IsCardinal l) (hω : (omega : V) ⊆ˢ l) (hn : n ∈ˢ (omega : V))
    (hI : CardinalLE I l) (hpart : PartitionRelation (cardinalSuccessor l) B n I) :
    PartitionRelation (cardinalSuccessor (continuum hAC l)) B (vsucc n) I := by
  intro f hf
  let m := continuum hAC l
  let k := cardinalSuccessor m
  have hm : IsCardinal m := continuum_isCardinal hAC l
  have hk : IsCardinal k := cardinalSuccessor_isCardinal m
  have hmk : m ∈ˢ k := cardinalSuccessor_gt hm.ordinal
  obtain ⟨A, hsize, hR⟩ := reflection_set_exists hAC hk.ordinal hl hω
    (hk.ordinal.subset_of_mem hmk) hf hn hI
  have hout : ∃ u, u ∈ˢ k ∧ ¬ u ∈ˢ A := by
    apply Classical.byContradiction
    intro hnone
    have hsub : k ⊆ˢ A := by
      intro u hu
      exact Classical.byContradiction (fun h => hnone ⟨u, hu, h⟩)
    exact hk.not_cardinalLE_smaller hmk ((cardinalLE_of_subset hsub).trans hsize.cardinalLE)
  obtain ⟨u, hu, huA⟩ := hout
  exact reflection_partition_lift hAC hk.ordinal hR hu huA hn hf hpart

end Jech.Chapter09
