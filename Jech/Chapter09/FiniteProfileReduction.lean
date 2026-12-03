import Jech.Chapter09.ConfigurationProfiles
import Jech.Chapter09.FiniteConfigurationEnds
import Jech.Chapter09.ArityMonotonicity

/-!
# Lowering an arity on an end-homogeneous profile set

Let $K\subseteq\kappa$ have no greatest point, and suppose its
pair-profile coloring is end-homogeneous. For a finite configuration
$X\subseteq K$, choose its extension point canonically: take the least
member of $K$ strictly above every point of $X$. Such a point exists
because a finite subset of an ordinal has a strict upper bound in
any containing set with no greatest point.

Color $X$ by the original color of $X$ together with this extension
point. This defines an actual internal coloring of one lower arity.
If $X$ is nonempty, its largest point belongs to $K$. End-homogeneity
of the profile at that point says that the new color does not depend
on which later point of $K$ was used. The canonical endpoint therefore
stands for every permitted extension of $X$.

Consequently, a homogeneous set for the lower-arity coloring is
homogeneous for the original coloring of successor-sized subsets.
Remove the largest point from each successor-sized configuration;
the remainder has the lower arity, and its canonical extension has
the same color as the removed point's actual extension.

<details class="proof" markdown="1">
<summary>Why the lowering step preserves every original color</summary>

The endpoint is defined by ordinal leastness inside the actual
source cardinal. Its defining property is proved from the finite
upper-bound lemma, so it is always an actual member of $K$ on the
required domain. Adjoining it raises the exact finite size by one.

For a nonempty $X$, let $b=\bigcup X$, its largest point. The whole
configuration is contained in $b+1$. Both its canonical endpoint
and any other permitted endpoint lie strictly above $b$. The two
pair profiles at $b$ are equal, and evaluation at $X$ equates the
original colors.

Finally, split two successor-sized configurations into their
largest points and their remaining lower-arity subsets. Apply the
agreement just proved on both sides and the assumed homogeneity
between the two remainders. No simultaneous selection of endpoints
is needed: the graph uses the single canonical least-point formula.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, endpoint selection in the finite-arity strengthening after Lemma 9.26, p.121.
**Definition:** The finite-profile endpoint is the least member of K strictly above all members of X.
**Rationale:** A canonical endpoint makes the lowered coloring one internal graph without a new choice of witnesses.
**Formalization:** Ordinal leastness is bounded by k; existence and the defining property are proved on the legitimate finite-configuration domain. -/
noncomputable def finiteProfileEndpoint (k K X : V) : V :=
  ordinalLeast k (fun a => a ∈ˢ K ∧ X ⊆ˢ a)

/-- **Source:** Jech, Chapter 9, legitimate endpoint selection in the finite-arity strengthening after Lemma 9.26.
**Statement:** In a nonempty ordinal subset with no greatest point, the finite-profile endpoint belongs to the subset and is strictly above every member of its given finite configuration.
**Proof:** Obtain a strict upper bound from finite-set induction, then apply the defining property of the least suitable ordinal.
**Formalization:** The argument uses no Choice; the empty configuration is allowed. -/
theorem finiteProfileEndpoint_spec {k K X : V} (hk : IsOrdinal k) (hK : K ⊆ˢ k)
    (hne : ∃ a, a ∈ˢ K) (hnext : ∀ a, a ∈ˢ K → ∃ b, b ∈ˢ K ∧ a ∈ˢ b)
    (hXfin : FiniteSet X) (hX : X ⊆ˢ K) :
    finiteProfileEndpoint k K X ∈ˢ K ∧ X ⊆ˢ finiteProfileEndpoint k K X := by
  obtain ⟨a, ha, hXa⟩ := finiteSupport_strict_upper hk hK hne hnext hXfin hX
  exact (ordinalLeast_spec hk (fun a => a ∈ˢ K ∧ X ⊆ˢ a)
    ⟨a, hK a ha, ha, hXa⟩).2.1

/-- **Source:** Jech, Chapter 9, the lowered coloring in the finite-arity strengthening after Lemma 9.26.
**Definition:** Color a finite configuration by the original color after adjoining its canonical later endpoint.
**Rationale:** End-homogeneous pair profiles will make this value equal to every possible later extension color.
**Formalization:** The exact domain is the internal n-subset family of K. -/
noncomputable def loweredProfileColoring (k K n f : V) : V :=
  graph (subsetsOfSize K n) (fun X =>
    value f (binUnion X (sing (finiteProfileEndpoint k K X))))

/-- **Source:** Jech, Chapter 9, typing of the lowered coloring in the finite-arity strengthening after Lemma 9.26.
**Statement:** A successor-arity coloring restricts to a legitimate lower-arity coloring through canonical later endpoints in a nonempty subset without a greatest point.
**Proof:** The endpoint is absent from the configuration, lies in the source, and raises the exact finite size by one; evaluate the original coloring there.
**Formalization:** All domains, endpoints, and configuration arguments are actual internal sets, and the natural arity is explicit. -/
theorem loweredProfileColoring_isColoring {k K n f I : V} (hk : IsOrdinal k)
    (hf : IsColoring f k (vsucc n) I) (hn : n ∈ˢ (omega : V)) (hK : K ⊆ˢ k)
    (hne : ∃ a, a ∈ˢ K) (hnext : ∀ a, a ∈ˢ K → ∃ b, b ∈ˢ K ∧ a ∈ˢ b) :
    IsColoring (loweredProfileColoring k K n f) K n I := by
  apply graph_isFunctionFrom
  intro X hX
  have hX' := mem_subsetsOfSize.mp hX
  have he := finiteProfileEndpoint_spec hk hK hne hnext ⟨n, hn, hX'.2⟩ hX'.1
  have hnot : ¬ finiteProfileEndpoint k K X ∈ˢ X := fun h =>
    (hk.mem (hK _ he.1)).not_mem_self (he.2 _ h)
  apply function_value_mem hf
  refine mem_subsetsOfSize.mpr ⟨?_, hasSize_adjoin hX'.2 hn hnot⟩
  intro x hx
  rcases mem_binUnion.mp hx with hx | hx
  · exact hK x (hX'.1 x hx)
  · exact (mem_sing.mp hx).symm ▸ hK _ he.1

/-- **Source:** Jech, Chapter 9, endpoint independence in the finite-arity strengthening after Lemma 9.26.
**Statement:** On an end-homogeneous pair-profile set, the lowered color of a nonempty finite configuration equals the original color after adjoining any later member of the set.
**Proof:** Its largest point is its union; compare the two equal pair profiles at that point and evaluate them on the configuration.
**Formalization:** The earlier profile includes its bound, so the configuration's largest point is legitimately in its domain; no spacing assumption is required. -/
theorem loweredProfileColoring_extension {k K n f X a : V} (hk : IsOrdinal k)
    (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) (hK : K ⊆ˢ k)
    (hne : ∃ b, b ∈ˢ K) (hnext : ∀ b, b ∈ˢ K → ∃ c, c ∈ˢ K ∧ b ∈ˢ c)
    (hend : IsEndHomogeneousPairOn (pairProfileColoring k n f) K)
    (hX : X ∈ˢ subsetsOfSize K n) (ha : a ∈ˢ K) (hXa : X ⊆ˢ a) :
    value (loweredProfileColoring k K n f) X = value f (binUnion X (sing a)) := by
  have hX' := mem_subsetsOfSize.mp hX
  have he := finiteProfileEndpoint_spec hk hK hne hnext ⟨n, hn, hX'.2⟩ hX'.1
  have hmax := finite_configuration_union_maximum hk hn hn0 (subsetsOfSize_mono hK X hX)
  have hagree := pairProfile_agreement hk hK hend (hX'.1 _ hmax.1) he.1 ha
    (he.2 _ hmax.1) (hXa _ hmax.1) (mem_subsetsOfSize.mpr ⟨hmax.2, hX'.2⟩)
  exact (value_graph_on _ _ hX).trans hagree

/-- **Source:** Jech, Chapter 9, the arity-lowering step in the finite-arity strengthening after Lemma 9.26.
**Statement:** Homogeneity for the lowered coloring inside an end-homogeneous profile set gives homogeneity for the original successor-arity coloring.
**Proof:** Remove the largest point from each successor-sized configuration; its remainder has the lower arity, and endpoint independence recovers the original color from the lowered one.
**Formalization:** The lower arity is explicitly positive; the separate one-point case will use regularity. -/
theorem homogeneous_successor_of_loweredProfile {k K L n f : V} (hk : IsOrdinal k)
    (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) (hK : K ⊆ˢ k)
    (hne : ∃ b, b ∈ˢ K) (hnext : ∀ b, b ∈ˢ K → ∃ c, c ∈ˢ K ∧ b ∈ˢ c)
    (hend : IsEndHomogeneousPairOn (pairProfileColoring k n f) K) (hL : L ⊆ˢ K)
    (hhom : IsHomogeneousOn (loweredProfileColoring k K n f) L n) :
    IsHomogeneousOn f L (vsucc n) := by
  intro X hX Y hY
  have hLk := Subset.trans hL hK
  obtain ⟨a, ha, hXa, hmaxX⟩ := successor_subset_maximum hk hn (subsetsOfSize_mono hLk X hX)
  obtain ⟨b, hb, hYb, hmaxY⟩ := successor_subset_maximum hk hn (subsetsOfSize_mono hLk Y hY)
  have hDL : diff X (sing a) ⊆ˢ L :=
    fun x hx => (mem_subsetsOfSize.mp hX).1 x (mem_diff.mp hx).1
  have hEL : diff Y (sing b) ⊆ˢ L :=
    fun x hx => (mem_subsetsOfSize.mp hY).1 x (mem_diff.mp hx).1
  have hDX := mem_subsetsOfSize.mpr ⟨hDL, hXa⟩
  have hEY := mem_subsetsOfSize.mpr ⟨hEL, hYb⟩
  have hDa : diff X (sing a) ⊆ˢ a := by
    intro x hx
    rcases hmaxX x (mem_diff.mp hx).1 with heq | hlt
    · exact ((mem_diff.mp hx).2 (mem_sing.mpr heq)).elim
    · exact hlt
  have hEb : diff Y (sing b) ⊆ˢ b := by
    intro x hx
    rcases hmaxY x (mem_diff.mp hx).1 with heq | hlt
    · exact ((mem_diff.mp hx).2 (mem_sing.mpr heq)).elim
    · exact hlt
  have hvX := loweredProfileColoring_extension hk hn hn0 hK hne hnext hend
    (subsetsOfSize_mono hL _ hDX) (hL _ ((mem_subsetsOfSize.mp hX).1 _ ha)) hDa
  have hvY := loweredProfileColoring_extension hk hn hn0 hK hne hnext hend
    (subsetsOfSize_mono hL _ hEY) (hL _ ((mem_subsetsOfSize.mp hY).1 _ hb)) hEb
  rw [finiteConfiguration_remove_adjoin ha] at hvX
  rw [finiteConfiguration_remove_adjoin hb] at hvY
  exact hvX.symm.trans ((hhom _ hDX _ hEY).trans hvY)

end Jech.Chapter09
