import Jech.Chapter09.FiniteSubsets
import Jech.Chapter03.Countability

/-!
# Colorings and partition relations

## A partition viewed as a coloring

Assigning a color to every object divides the domain into its nonempty
color fibers. Conversely, a labeled partition determines the color of
each point. For finite configurations, a coloring is an ordinary internal
function

$$f:[A]^n\longrightarrow I.$$

A subset $H\subseteq A$ is **homogeneous** when all of its $n$-element
subsets have the same color. The color need not be fixed in advance.
For example, a two-coloring of pairs can be viewed as a graph: one color
means an edge is present, and the other means it is absent. A homogeneous
set is then either a complete subgraph or a set with no edges.

We initially state homogeneity as equality of all values on $[H]^n$.
Whenever that family is nonempty, this is equivalent to the existence
of a single color in the stated color carrier. The equality form also
handles an empty configuration family correctly.

## The arrow notation

The relation

$$\kappa\longrightarrow(\lambda)^n_m\tag{9.3}$$

means that every coloring of the $n$-subsets of $\kappa$ with colors in
$m$ has a homogeneous subset of cardinality $\lambda$. The subscript
is usually omitted when there are two colors. We define the relation
for arbitrary internal carriers as well; this makes transport through
bijections explicit. Cardinal parameters recover the displayed notation.

The size requirement is witnessed by an actual bijection. A homogeneous
subset with at least the desired size can be thinned using a supplied
injection; no unmentioned choice of cardinal representatives is needed.

<details class="proof" markdown="1">
<summary>Elementary monotonicity</summary>

Restrict a coloring when the source becomes larger. Restrict a homogeneous
set when its required size becomes smaller. When fewer colors are allowed,
compose with an injection into the old color set; injectivity ensures that
equality of the composed colors reflects equality of the original colors.
All of these operations produce internal function graphs and subsets.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, finite-configuration colorings, p.107.
**Definition:** A coloring is a set-coded function from the n-subsets of A into I.
**Rationale:** Function fibers encode the pieces of a partition.
**Formalization:** The graph has an exact internal domain and a stated internal color carrier. -/
def IsColoring (f A n I : V) : Prop := IsFunctionFrom f (subsetsOfSize A n) I

/-- **Source:** Jech, Chapter 9, homogeneous subsets, p.107.
**Definition:** A set is monochromatic in color i when every n-subset has value i.
**Rationale:** This fixes the color before asserting homogeneity.
**Formalization:** The coloring's typing and the inclusion H in its source are supplied separately. -/
def IsMonochromaticOn (f H n i : V) : Prop :=
  ∀ X, X ∈ˢ subsetsOfSize H n → value f X = i

/-- **Source:** Jech, Chapter 9, homogeneous subsets, p.107.
**Definition:** A set is homogeneous when the coloring agrees on all of its n-subsets.
**Rationale:** Homogeneity asks for some common color, rather than a prescribed one.
**Formalization:** Pairwise equality includes the vacuous empty-configuration boundary. -/
def IsHomogeneousOn (f H n : V) : Prop :=
  ∀ X, X ∈ˢ subsetsOfSize H n → ∀ Y, Y ∈ˢ subsetsOfSize H n → value f X = value f Y

/-- **Source:** Jech, Chapter 9, common color and homogeneity, p.107.
**Statement:** A monochromatic subset is homogeneous.
**Proof:** Both values equal the specified color.
**Formalization:** Valid also when there are no configurations. -/
theorem IsMonochromaticOn.homogeneous {f H n i : V}
    (h : IsMonochromaticOn f H n i) : IsHomogeneousOn f H n :=
  fun X hX Y hY => (h X hX).trans (h Y hY).symm

/-- **Source:** Jech, Chapter 9, restricting a homogeneous set, p.109.
**Statement:** Every subset of a homogeneous set is homogeneous.
**Proof:** Its configurations remain configurations of the original set.
**Formalization:** The same internal coloring graph is retained. -/
theorem IsHomogeneousOn.mono {f H K n : V} (h : IsHomogeneousOn f H n)
    (hKH : K ⊆ˢ H) : IsHomogeneousOn f K n :=
  fun X hX Y hY => h X (subsetsOfSize_mono hKH X hX) Y (subsetsOfSize_mono hKH Y hY)

/-- **Source:** Jech, Chapter 9, restricting a monochromatic set, p.109.
**Statement:** A subset of a monochromatic set retains its prescribed color.
**Proof:** Apply the original value equation to its configurations.
**Formalization:** No new graph or color is chosen. -/
theorem IsMonochromaticOn.mono {f H K n i : V} (h : IsMonochromaticOn f H n i)
    (hKH : K ⊆ˢ H) : IsMonochromaticOn f K n i :=
  fun X hX => h X (subsetsOfSize_mono hKH X hX)

/-- **Source:** Jech, Chapter 9, equality of coloring descriptions, p.107.
**Statement:** Pointwise agreement on a configuration family preserves homogeneity.
**Proof:** Rewrite both coloring values by the agreement hypothesis.
**Formalization:** Values away from the family are irrelevant. -/
theorem homogeneous_congr_values {f g H n : V}
    (he : ∀ X, X ∈ˢ subsetsOfSize H n → value f X = value g X) :
    IsHomogeneousOn f H n ↔ IsHomogeneousOn g H n := by
  constructor
  · intro h X hX Y hY
    exact (he X hX).symm.trans ((h X hX Y hY).trans (he Y hY))
  · intro h X hX Y hY
    exact (he X hX).trans ((h X hX Y hY).trans (he Y hY).symm)

/-- **Source:** Jech, Chapter 9, the color of a nonempty homogeneous family, p.107.
**Statement:** If a configuration exists, homogeneity is equivalent to monochromaticity in an actual member of the color carrier.
**Proof:** Evaluate the coloring at one configuration to obtain the common color.
**Formalization:** The required nonempty-domain hypothesis is explicit. -/
theorem homogeneous_iff_monochromatic {f A H n I : V} (hf : IsColoring f A n I)
    (hHA : H ⊆ˢ A) (hne : ∃ X, X ∈ˢ subsetsOfSize H n) :
    IsHomogeneousOn f H n ↔ ∃ i, i ∈ˢ I ∧ IsMonochromaticOn f H n i := by
  constructor
  · intro h
    obtain ⟨X, hX⟩ := hne
    refine ⟨value f X, function_value_mem hf (subsetsOfSize_mono hHA X hX), ?_⟩
    exact fun Y hY => h Y hY X hX
  · rintro ⟨i, _, h⟩
    exact h.homogeneous

/-- **Source:** Jech, Chapter 9, zero-arity boundary of Ramsey's theorem, p.107.
**Statement:** Every set is homogeneous at arity zero.
**Proof:** Its only zero-element subset is the empty set.
**Formalization:** Includes empty source and color carriers without an implicit inhabitedness assumption. -/
theorem homogeneous_zero (f H : V) : IsHomogeneousOn f H empty := by
  intro X hX Y hY
  have hXe := hasSize_zero_iff.mp (mem_subsetsOfSize.mp hX).2
  have hYe := hasSize_zero_iff.mp (mem_subsetsOfSize.mp hY).2
  rw [hXe, hYe]

/-- **Source:** Jech, Chapter 9, cardinal arrow relation (9.3), p.109.
**Definition:** Every coloring of the n-subsets of A into I has a homogeneous subset equinumerous with B.
**Rationale:** This realizes the source's cardinal arrow relation when A, B, and I are cardinal ordinals.
**Formalization:** Source, color domain, homogeneous set, and bijection witness are all internal sets. -/
def PartitionRelation (A B n I : V) : Prop :=
  ∀ f, IsColoring f A n I → ∃ H, H ⊆ˢ A ∧ EquinumerousSets H B ∧ IsHomogeneousOn f H n

/-- **Source:** Jech, Chapter 9, thinning a prescribed homogeneous size, p.109.
**Statement:** An injection into A realizes its source as an equinumerous subset of A.
**Proof:** The injection is a bijection onto its actual range.
**Formalization:** This is the explicit graph-based thinning operation used in target monotonicity. -/
theorem subset_equinumerous_of_cardinalLE {A B : V} (h : CardinalLE B A) :
    ∃ H, H ⊆ˢ A ∧ EquinumerousSets H B := by
  obtain ⟨f, hf⟩ := h
  exact ⟨ran f, hf.1.2.2, EquinumerousSets.symm ⟨f, hf.toRange⟩⟩

/-- **Source:** Jech, Chapter 9, decreasing the homogeneous cardinal in (9.3), p.109.
**Statement:** A cardinal arrow relation remains true when the requested homogeneous size injects into the old size.
**Proof:** Thin the supplied homogeneous set along that injection and restrict homogeneity.
**Formalization:** The thinned subset is an actual graph range. -/
theorem PartitionRelation.mono_target {A B C n I : V}
    (h : PartitionRelation A B n I) (hCB : CardinalLE C B) : PartitionRelation A C n I := by
  intro f hf
  obtain ⟨H, hHA, hHB, hhom⟩ := h f hf
  obtain ⟨K, hKH, hKC⟩ := subset_equinumerous_of_cardinalLE
    (hCB.trans hHB.symm.cardinalLE)
  exact ⟨K, fun x hx => hHA x (hKH x hx), hKC, hhom.mono hKH⟩

/-- **Source:** Jech, Chapter 9, increasing the source of (9.3), p.109.
**Statement:** An arrow relation remains true after enlarging its point carrier by inclusion.
**Proof:** Restrict the coloring to the old configuration domain and retain the resulting homogeneous subset.
**Formalization:** The restricted coloring is an internal graph of the old evaluation assignment. -/
theorem PartitionRelation.mono_source_subset {A B C n I : V}
    (h : PartitionRelation A B n I) (hAC : A ⊆ˢ C) : PartitionRelation C B n I := by
  intro f hf
  let g := graph (subsetsOfSize A n) (value f)
  have hg : IsColoring g A n I := graph_isFunctionFrom
    (fun X hX => function_value_mem hf (subsetsOfSize_mono hAC X hX))
  obtain ⟨H, hHA, hHB, hhom⟩ := h g hg
  refine ⟨H, fun x hx => hAC x (hHA x hx), hHB, ?_⟩
  apply (homogeneous_congr_values (f := g) (g := f) ?_).mp hhom
  intro X hX
  exact value_graph_on _ _ (subsetsOfSize_mono hHA X hX)

/-- **Source:** Jech, Chapter 9, increasing and relabeling the source of (9.3), p.109.
**Statement:** An arrow relation transfers along an internal injection of its source into a new carrier.
**Proof:** Pull back the coloring along direct image of finite configurations, find a homogeneous old subset, and map it forward injectively.
**Formalization:** The exact image characterization of finite-sized subsets supplies every configuration in the transported homogeneous set. -/
theorem PartitionRelation.mono_source {A B C n I : V}
    (h : PartitionRelation A B n I) (hAC : CardinalLE A C) : PartitionRelation C B n I := by
  intro f hf
  obtain ⟨e, he⟩ := hAC
  let F := value e
  have hinj : ∀ x, x ∈ˢ A → ∀ y, y ∈ˢ A → F x = F y → x = y :=
    fun _ hx _ hy hxy => he.value_injective hx hy hxy
  have hconfig : ∀ X, X ∈ˢ subsetsOfSize A n → image F X ∈ˢ subsetsOfSize C n := by
    intro X hX
    obtain ⟨hXA, hsize⟩ := mem_subsetsOfSize.mp hX
    refine mem_subsetsOfSize.mpr ⟨?_, hasSize_image_injective hsize ?_⟩
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact function_value_mem he.1 (hXA x hx)
    · intro x hx y hy hxy
      exact hinj x (hXA x hx) y (hXA y hy) hxy
  let g := graph (subsetsOfSize A n) (fun X => value f (image F X))
  have hg : IsColoring g A n I := graph_isFunctionFrom
    (fun X hX => function_value_mem hf (hconfig X hX))
  obtain ⟨H, hHA, hHB, hhom⟩ := h g hg
  have hHin : ∀ x, x ∈ˢ H → ∀ y, y ∈ˢ H → F x = F y → x = y :=
    fun x hx y hy hxy => hinj x (hHA x hx) y (hHA y hy) hxy
  have hequi : EquinumerousSets H (image F H) :=
    hasSize_image_injective (EquinumerousSets.refl H) hHin
  refine ⟨image F H, ?_, hequi.symm.trans hHB, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact function_value_mem he.1 (hHA x hx)
  · intro X hX Y hY
    rw [subsetsOfSize_image hHin] at hX hY
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hX
    obtain ⟨W, hW, rfl⟩ := mem_image.mp hY
    have hv := hhom U hU W hW
    change value (graph (subsetsOfSize A n) (fun X => value f (image F X))) U =
      value (graph (subsetsOfSize A n) (fun X => value f (image F X))) W at hv
    simpa only [value_graph_on _ _ (subsetsOfSize_mono hHA U hU),
      value_graph_on _ _ (subsetsOfSize_mono hHA W hW)] using hv

/-- **Source:** Jech, Chapter 9, cardinal invariance of (9.3), p.109.
**Statement:** Equinumerous source carriers satisfy exactly the same fixed-arity partition relations.
**Proof:** Apply injection transport in both directions of the supplied bijection.
**Formalization:** This permits concrete function carriers and cardinal representatives to share a coloring theorem. -/
theorem partitionRelation_congr_source {A C B n I : V} (hAC : EquinumerousSets A C) :
    PartitionRelation A B n I ↔ PartitionRelation C B n I :=
  ⟨fun h => h.mono_source hAC.cardinalLE, fun h => h.mono_source hAC.symm.cardinalLE⟩

/-- **Source:** Jech, Chapter 9, decreasing the number of colors in (9.3), p.109.
**Statement:** A coloring relation remains true when the new color set injects into the old one.
**Proof:** Compose colors with the injection and reflect equality using injectivity.
**Formalization:** Color composition is a newly formed internal graph on the same configuration domain. -/
theorem PartitionRelation.mono_colors {A B n I J : V}
    (h : PartitionRelation A B n J) (hIJ : CardinalLE I J) : PartitionRelation A B n I := by
  intro f hf
  obtain ⟨e, he⟩ := hIJ
  let g := graph (subsetsOfSize A n) (fun X => value e (value f X))
  have hg : IsColoring g A n J := graph_isFunctionFrom
    (fun X hX => function_value_mem he.1 (function_value_mem hf hX))
  obtain ⟨H, hHA, hHB, hhom⟩ := h g hg
  refine ⟨H, hHA, hHB, ?_⟩
  intro X hX Y hY
  have hXA := subsetsOfSize_mono hHA X hX
  have hYA := subsetsOfSize_mono hHA Y hY
  apply he.value_injective (function_value_mem hf hXA) (function_value_mem hf hYA)
  have hvalues := hhom X hX Y hY
  change value (graph (subsetsOfSize A n) (fun X => value e (value f X))) X =
    value (graph (subsetsOfSize A n) (fun X => value e (value f X))) Y at hvalues
  simpa only [value_graph_on _ _ hXA, value_graph_on _ _ hYA] using hvalues

/-- **Source:** Jech, Chapter 9, zero-arity case of (9.3), p.109.
**Statement:** At arity zero, any target size that injects into the source can be realized homogeneously.
**Proof:** Take an equinumerous source subset and use the unique empty configuration.
**Formalization:** This boundary is separated from positive-arity pigeonhole arguments. -/
theorem partitionRelation_zero {A B I : V} (hBA : CardinalLE B A) :
    PartitionRelation A B empty I := by
  intro f _
  obtain ⟨H, hHA, hHB⟩ := subset_equinumerous_of_cardinalLE hBA
  exact ⟨H, hHA, hHB, homogeneous_zero f H⟩

/-!
## Order type and unequal alternatives

Sometimes cardinality alone loses information. A countable increasing
set may have order type $\omega$, $\omega+1$, or a larger countable
ordinal. The notation

$$\kappa\longrightarrow(\alpha)^n_m\tag{9.5}$$

requires a homogeneous subset with order type exactly $\alpha$, measured
in the inherited ordinal order. We therefore use an internal order
isomorphism, not just a bijection, to express the requirement.

For two colors, the asymmetric relation

$$\kappa\longrightarrow(\alpha,\beta)^n\tag{9.6}$$

allows different outcomes: a set of type $\alpha$ entirely in color zero,
or a set of type $\beta$ entirely in color one. Dushnik–Miller's theorem
will show that an infinite source cardinal always gives its own size in
one color or an increasing countable sequence in the other.

Finally, the simultaneous relation

$$\kappa\longrightarrow(\alpha)^{<\omega}_m\tag{9.14}$$

uses one coloring of *all* finite subsets and asks for one subset that
is homogeneous separately in every arity. The common color may depend
on the arity. This distinction is essential: Ramsey's theorem for each
fixed arity does not immediately give the simultaneous property.
-/

/-- **Source:** Jech, Chapter 9, ordinal-target arrow relation (9.5), p.112.
**Definition:** Every n-subset coloring has a homogeneous subset with inherited membership order type a.
**Rationale:** Order type distinguishes subsets with the same cardinality but different order structure.
**Formalization:** The order isomorphism is an actual internal bijection graph preserving and reflecting membership. -/
def OrdinalPartitionRelation (A a n I : V) : Prop :=
  ∀ f, IsColoring f A n I → ∃ H, H ⊆ˢ A ∧
    OrderIsomorphic (fun x y : V => x ∈ˢ y) (fun x y : V => x ∈ˢ y) H a ∧
    IsHomogeneousOn f H n

/-- **Source:** Jech, Chapter 9, asymmetric arrow relation (9.6), p.112.
**Definition:** Every binary coloring gives either a color-zero subset of type a or a color-one subset of type b.
**Rationale:** The two colors need not offer homogeneous subsets of the same order type.
**Formalization:** The binary colors are the internal ordinals zero and one. -/
def AsymmetricPartitionRelation (A a b n : V) : Prop :=
  ∀ f, IsColoring f A n (vsucc (vsucc empty)) →
    (∃ H, H ⊆ˢ A ∧
      OrderIsomorphic (fun x y : V => x ∈ˢ y) (fun x y : V => x ∈ˢ y) H a ∧
      IsMonochromaticOn f H n empty) ∨
    (∃ H, H ⊆ˢ A ∧
      OrderIsomorphic (fun x y : V => x ∈ˢ y) (fun x y : V => x ∈ˢ y) H b ∧
      IsMonochromaticOn f H n (vsucc empty))

/-- **Source:** Jech, Chapter 9, simultaneous finite-arity arrow relation (9.14), p.121.
**Definition:** Every coloring of all finite subsets has one prescribed-order-type subset homogeneous in each finite arity.
**Rationale:** The same point set must work for every arity, while the color may vary with arity.
**Formalization:** The coloring domain is the actual internal finiteSubsets carrier already constructed in Chapter 1. -/
def SimultaneousPartitionRelation (A a I : V) : Prop :=
  ∀ f, IsFunctionFrom f (finiteSubsets A) I → ∃ H, H ⊆ˢ A ∧
    OrderIsomorphic (fun x y : V => x ∈ˢ y) (fun x y : V => x ∈ˢ y) H a ∧
    ∀ n, n ∈ˢ (omega : V) → IsHomogeneousOn f H n

/-- **Source:** Jech, Chapter 9, comparison of cardinal and ordinal arrows, pp.109–112.
**Statement:** An ordinal-target arrow relation implies the corresponding bijective-size arrow relation.
**Proof:** Forget order preservation from the supplied internal order isomorphism.
**Formalization:** No converse is asserted for arbitrary ordinal targets. -/
theorem OrdinalPartitionRelation.cardinal {A a n I : V}
    (h : OrdinalPartitionRelation A a n I) : PartitionRelation A a n I := by
  intro f hf
  obtain ⟨H, hHA, hiso, hhom⟩ := h f hf
  obtain ⟨g, hg⟩ := hiso
  exact ⟨H, hHA, ⟨g, hg.1⟩, hhom⟩

/-!
## The infinite pigeonhole principle

If an infinite set is divided into finitely many color fibers, some
fiber is infinite. Otherwise it would be a finite union of finite
sets, and therefore finite. This is the arity-one case of Ramsey's
theorem once points are identified with their singleton subsets.

<details class="proof" markdown="1">
<summary>Proof</summary>

For each color $i$, form the actual fiber
$A_i=\{x\in A:f(x)=i\}$. Replacement collects these fibers over
the finite color carrier, and every point of $A$ belongs to one of
them. If every fiber were finite, the proved finite-union theorem
would make their union—and thus $A$—finite. An infinite fiber gives
the required monochromatic point set.

For singleton configurations, color a point $x$ by the color assigned
to $\{x\}$. The resulting infinite fiber has all its one-element
subsets in the same color. On $\omega$, every infinite subset is
countable, so this gives the exact arrow target $\omega$.

</details>
-/

/-- **Source:** Jech, Chapter 9, infinite pigeonhole principle, p.107.
**Statement:** A map from an infinite set into a finite color carrier has an infinite fiber.
**Proof:** Otherwise its finite family of finite fibers would cover the domain by a finite set.
**Formalization:** Each fiber, their Replacement family, and its union are actual internal sets; AC is not assumed. -/
theorem infinite_pigeonhole {f A I : V} (hf : IsFunctionFrom f A I)
    (hA : InfiniteSet A) (hI : FiniteSet I) :
    ∃ i, i ∈ˢ I ∧ InfiniteSet (sep A (fun x => value f x = i)) := by
  classical
  apply Classical.byContradiction
  intro hnone
  have hfinite : ∀ i, i ∈ˢ I → FiniteSet (sep A (fun x => value f x = i)) := by
    intro i hi
    exact Classical.byContradiction (fun hbad => hnone ⟨i, hi, hbad⟩)
  let fibers := image (fun i => sep A (fun x => value f x = i)) I
  have hfamily : FiniteSet fibers := finiteSet_image hI _
  have hmembers : ∀ X, X ∈ˢ fibers → FiniteSet X := by
    intro X hX
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hX
    exact hfinite i hi
  apply hA
  apply finiteSet_subset (finiteSet_sUnion hfamily hmembers)
  intro x hx
  refine mem_sUnion.mpr ⟨sep A (fun y => value f y = value f x), ?_, ?_⟩
  · exact mem_image.mpr ⟨value f x, function_value_mem hf hx, rfl⟩
  · exact mem_sep.mpr ⟨hx, rfl⟩

/-- **Source:** Jech, Chapter 9, arity-one case of Theorem 9.1, p.107.
**Statement:** A finite coloring of singleton subsets of an infinite carrier has an infinite monochromatic subset.
**Proof:** Apply infinite pigeonhole to the point map sending x to the color of its singleton.
**Formalization:** The point coloring and the resulting fiber are internal graphs and sets. -/
theorem ramsey_one_subset {f A I : V} (hf : IsColoring f A (vsucc empty) I)
    (hA : InfiniteSet A) (hI : FiniteSet I) :
    ∃ H, H ⊆ˢ A ∧ InfiniteSet H ∧ IsHomogeneousOn f H (vsucc empty) := by
  let g := graph A (fun x => value f (sing x))
  have hg : IsFunctionFrom g A I := by
    apply graph_isFunctionFrom
    intro x hx
    apply function_value_mem hf
    refine mem_subsetsOfSize.mpr ⟨?_, hasSize_singleton x⟩
    intro y hy
    exact (mem_sing.mp hy).symm ▸ hx
  obtain ⟨i, _, hInfinite⟩ := infinite_pigeonhole hg hA hI
  let H := sep A (fun x => value g x = i)
  have hmono : IsMonochromaticOn f H (vsucc empty) i := by
    intro X hX
    obtain ⟨hXH, hsize⟩ := mem_subsetsOfSize.mp hX
    obtain ⟨x, rfl⟩ := hasSize_one_iff.mp hsize
    have hx := mem_sep.mp (hXH x (mem_sing.mpr rfl))
    have hv : value g x = value f (sing x) := value_graph_on _ _ hx.1
    exact hv.symm.trans hx.2
  exact ⟨H, sep_subset, hInfinite, hmono.homogeneous⟩

/-- **Source:** Jech, Chapter 9, the arity-one instance of (9.4), p.109.
**Statement:** Omega arrows itself in arity one for every finite color carrier.
**Proof:** Infinite pigeonhole gives an infinite subset of omega, which is equinumerous with omega.
**Formalization:** The countability conclusion uses the proved internal subset-enumeration theorem, without AC. -/
theorem ramsey_one {I : V} (hI : FiniteSet I) :
    PartitionRelation (omega : V) omega (vsucc empty) I := by
  intro f hf
  obtain ⟨H, hHω, hH, hhom⟩ := ramsey_one_subset hf omega_infiniteSet hI
  have hc : CountableSet H := countable_iff_atMostCountable_and_infinite.mpr
    ⟨atMostCountable_subset (Or.inr omega_countable) hHω, hH⟩
  exact ⟨H, hHω, hc, hhom⟩

end Jech.Chapter09
