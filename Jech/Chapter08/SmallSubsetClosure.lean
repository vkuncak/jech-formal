import Jech.Chapter08.FiniteSubsetTools

/-!
# Closure under finite supports

## Closure points and the least closure hull

Let $f:[A]^{<\omega}\longrightarrow P_\kappa(A)$. A small set
$x$ is a **closure point** of $f$ if $f(e)\subseteq x$ for
every finite $e\subseteq x$. The empty support is included:
closure therefore also requires $f(\varnothing)\subseteq x$.
Write $C_f$ for the family of these closure points.

Starting with any small $x$, adjoin all values of $f$ on finite
subsets of $x$, and repeat this step through $\omega$. The union
is the least closure point containing $x$. At each stage there
are fewer than $\kappa$ finite supports, so regularity keeps the
stage small. Uncountability keeps the final countable union small.

**Proposition.** The family $C_f$ is closed unbounded in
$P_\kappa(A)$.

<details class="proof" markdown="1">
<summary>Closure and unboundedness</summary>

For closure, let an increasing nonempty chain consist of closure
points. A finite support in its union is included in one stage.
Its image under $f$ is therefore included in that stage and hence
in the union.

For unboundedness, use the countable hull construction just
described. A finite subset of the resulting union is included in
one finite stage, so its image appears at the next stage. Every
closed superset of the seed contains each stage by induction;
thus it contains their union. This also proves leastness and
monotonicity of the hull, facts needed for the projection theorem.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, finite-support closure points before Lemma 8.26, p.102.
**Definition:** Closure points are small sets containing every output on each of their finite supports.
**Rationale:** This is the source family C_f, including the empty support.
**Formalization:** Separation forms an actual family within the canonical small-subset carrier. -/
noncomputable def smallSubsetClosurePoints (hAC : AxiomOfChoice V) (k A f : V) : V :=
  sep (smallCardinalSubsets hAC A k) (fun x => ∀ e, e ∈ˢ finiteSubsets x → value f e ⊆ˢ x)

/-- **Source:** Jech, Chapter 8, closure-point membership, p.102.
**Statement:** Membership in C_f is precisely smallness and the finite-support closure condition.
**Proof:** Expand Separation.
**Formalization:** Exposes both the carrier condition and the exact quantified internal finite-subset family. -/
theorem mem_smallSubsetClosurePoints (hAC : AxiomOfChoice V) {k A f x : V} :
    x ∈ˢ smallSubsetClosurePoints hAC k A f ↔
      x ∈ˢ smallCardinalSubsets hAC A k ∧ ∀ e, e ∈ˢ finiteSubsets x → value f e ⊆ˢ x := mem_sep

/-- **Source:** Jech, Chapter 8, construction of closure hulls, p.102.
**Definition:** A closure step adjoins the union of the outputs on all finite supports of the current set.
**Rationale:** One more stage enforces the closure requirements already visible at the current stage.
**Formalization:** Uses the actual finite-subset carrier, Replacement image, and union. -/
noncomputable def finiteClosureStep (f x : V) : V :=
  binUnion x (sUnion (image (value f) (finiteSubsets x)))

/-- **Source:** Jech, Chapter 8, least closure points used in Theorem 8.27, p.102.
**Definition:** The closure hull is the union of the countable iteration of the finite-support closure step.
**Rationale:** Every finite-depth closure requirement appears at some stage.
**Formalization:** Reuses the set-coded omega recursion and its actual range union. -/
noncomputable def finiteClosureHull (f x : V) : V :=
  sequenceSup (omegaIteration (finiteClosureStep f) x)

/-- **Source:** Jech, Chapter 8, retention of the closure seed, p.102.
**Statement:** Every closure step contains its input.
**Proof:** The input is the left component of the defining binary union.
**Formalization:** No function hypothesis is needed for this inclusion. -/
theorem finiteClosureStep_extensive (f x : V) : x ⊆ˢ finiteClosureStep f x := subset_binUnion_left _ _

/-- **Source:** Jech, Chapter 8, monotonicity of closure construction, p.102.
**Statement:** The closure step preserves inclusion.
**Proof:** Every finite support of the smaller set is also a finite support of the larger one.
**Formalization:** Compares the actual image-union carriers pointwise. -/
theorem finiteClosureStep_mono (f : V) {x y : V} (hxy : x ⊆ˢ y) :
    finiteClosureStep f x ⊆ˢ finiteClosureStep f y := by
  intro z hz
  rcases mem_binUnion.mp hz with hz | hz
  · exact mem_binUnion.mpr (Or.inl (hxy z hz))
  · obtain ⟨w, hw, hzw⟩ := mem_sUnion.mp hz
    obtain ⟨e, he, rfl⟩ := mem_image.mp hw
    have he' := mem_finiteSubsets.mp he
    exact mem_binUnion.mpr (Or.inr (mem_sUnion.mpr ⟨_,
      mem_image.mpr ⟨e, mem_finiteSubsets.mpr ⟨Subset.trans he'.1 hxy, he'.2⟩, rfl⟩, hzw⟩))

/-- **Source:** Jech, Chapter 8, smallness of closure stages, p.102.
**Statement:** A finite-support closure step sends small sets to small sets.
**Proof:** There are fewer than k finite supports, their values are small, and the small-subset ideal is k-complete.
**Formalization:** Consumes the actual operation graph and the established cardinal-size bound on finite subsets. -/
theorem finiteClosureStep_mem (hAC : AxiomOfChoice V) {k A f x : V}
    (hk : IsRegularCardinal k) (hlarge : CardinalLE k A)
    (hf : IsFunctionFrom f (finiteSubsets A) (smallCardinalSubsets hAC A k))
    (hx : x ∈ˢ smallCardinalSubsets hAC A k) :
    finiteClosureStep f x ∈ˢ smallCardinalSubsets hAC A k := by
  apply (smallCardinalSubsets_kappaComplete hAC hk hlarge).union_mem hx
  apply smallSubsets_smallUnion_mem hAC hk hlarge
  · intro y hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    have he' := mem_finiteSubsets.mp he
    exact function_value_mem hf (mem_finiteSubsets.mpr
      ⟨Subset.trans he'.1 ((mem_smallCardinalSubsets hAC).mp hx).1, he'.2⟩)
  · exact smallSubsets_image_small hAC (smallSubsets_finiteSubsets_small hAC hk hx) _

/-- **Source:** Jech, Chapter 8, hull retention, p.102.
**Statement:** Every seed is included in its closure hull.
**Proof:** The seed is the zero stage of the countable iteration.
**Formalization:** Holds for all seeds and all set-coded operations. -/
theorem subset_finiteClosureHull (f x : V) : x ⊆ˢ finiteClosureHull f x := by
  have hs := omegaIteration_sequence (finiteClosureStep f) x
  have h := value_subset_sequenceSup hs.2.1 (hs.2.2.symm ▸ empty_mem_omega)
  rwa [omegaIteration_zero] at h

/-- **Source:** Jech, Chapter 8, monotone least closure hulls, p.102.
**Statement:** Increasing the seed increases the closure hull.
**Proof:** Compare iteration stages by natural induction, then compare their unions.
**Formalization:** The same operation graph is fixed throughout the comparison. -/
theorem finiteClosureHull_mono (f : V) {x y : V} (hxy : x ⊆ˢ y) :
    finiteClosureHull f x ⊆ˢ finiteClosureHull f y := by
  have hsx := omegaIteration_sequence (finiteClosureStep f) x
  have hsy := omegaIteration_sequence (finiteClosureStep f) y
  have hs : ∀ n, n ∈ˢ (omega : V) → value (omegaIteration (finiteClosureStep f) x) n ⊆ˢ
      value (omegaIteration (finiteClosureStep f) y) n := by
    apply natural_induction
    · simpa only [omegaIteration_zero] using hxy
    · intro n hn ih
      rw [omegaIteration_succ _ _ hn, omegaIteration_succ _ _ hn]
      exact finiteClosureStep_mono f ih
  intro z hz
  obtain ⟨n, hn, hzn⟩ := (mem_sequenceSup hsx.2.1).mp hz
  have hnw := hsx.2.2 ▸ hn
  exact (mem_sequenceSup hsy.2.1).mpr ⟨n, hsy.2.2.symm ▸ hnw, hs n hnw z hzn⟩

/-- **Source:** Jech, Chapter 8, leastness of closure points in Theorem 8.27, p.102.
**Statement:** A closure hull is included in every finite-support-closed superset of its seed.
**Proof:** Inductively show that the closed superset contains every iteration stage.
**Formalization:** Leastness is proved without any smallness assumption on the target superset. -/
theorem finiteClosureHull_least {f x y : V} (hxy : x ⊆ˢ y)
    (hy : ∀ e, e ∈ˢ finiteSubsets y → value f e ⊆ˢ y) : finiteClosureHull f x ⊆ˢ y := by
  have hs := omegaIteration_sequence (finiteClosureStep f) x
  have hst : ∀ n, n ∈ˢ (omega : V) → value (omegaIteration (finiteClosureStep f) x) n ⊆ˢ y := by
    apply natural_induction
    · simpa only [omegaIteration_zero] using hxy
    · intro n hn ih z hz
      rw [omegaIteration_succ _ _ hn] at hz
      rcases mem_binUnion.mp hz with hz | hz
      · exact ih z hz
      · obtain ⟨w, hw, hzw⟩ := mem_sUnion.mp hz
        obtain ⟨e, he, rfl⟩ := mem_image.mp hw
        have he' := mem_finiteSubsets.mp he
        exact hy e (mem_finiteSubsets.mpr ⟨Subset.trans he'.1 ih, he'.2⟩) z hzw
  intro z hz
  obtain ⟨n, hn, hzn⟩ := (mem_sequenceSup hs.2.1).mp hz
  exact hst n (hs.2.2 ▸ hn) z hzn

/-- **Source:** Jech, Chapter 8, small least closure hulls, p.102.
**Statement:** The closure hull of a small seed is a small closure point.
**Proof:** Regularity and uncountability bound the iteration union; each finite support occurs at one stage and has its output included at the next stage.
**Formalization:** Proves smallness and every closure condition for the actual omega-recursive hull. -/
theorem finiteClosureHull_mem (hAC : AxiomOfChoice V) {k A f x : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hlarge : CardinalLE k A)
    (hf : IsFunctionFrom f (finiteSubsets A) (smallCardinalSubsets hAC A k))
    (hx : x ∈ˢ smallCardinalSubsets hAC A k) :
    finiteClosureHull f x ∈ˢ smallSubsetClosurePoints hAC k A f := by
  let s := omegaIteration (finiteClosureStep f) x
  have hs : IsFunctionFrom s omega (smallCardinalSubsets hAC A k) :=
    inclusionIteration_isFunction _ hx (fun _ hy => finiteClosureStep_mem hAC hk hlarge hf hy)
  have hm : IsInclusionIncreasing s omega := inclusionIteration_increasing _ hx
    (fun _ hy => finiteClosureStep_mem hAC hk hlarge hf hy) (fun y _ => finiteClosureStep_extensive f y)
  refine (mem_smallSubsetClosurePoints hAC).mpr
    ⟨smallSubsets_sequenceUnion_mem hAC hk hlarge ordinal_omega hu hs, ?_⟩
  intro e he
  have he' := mem_finiteSubsets.mp he
  obtain ⟨n, hn, hen⟩ := finite_subset_inclusionChain_stage ordinal_omega (ne_empty_of_mem empty_mem_omega) hs hm he'.2 he'.1
  have hen' : e ∈ˢ finiteSubsets (value s n) := mem_finiteSubsets.mpr ⟨hen, he'.2⟩
  intro z hz
  apply (mem_sequenceSup hs.1).mpr
  refine ⟨vsucc n, hs.2.1.symm ▸ omega_inductive.2 n hn, ?_⟩
  rw [show value s (vsucc n) = finiteClosureStep f (value s n) from omegaIteration_succ _ _ hn]
  exact mem_binUnion.mpr (Or.inr (mem_sUnion.mpr ⟨value f e,
    mem_image.mpr ⟨e, hen', rfl⟩, hz⟩))

/-- **Source:** Jech, Chapter 8, closedness of C_f, p.102.
**Statement:** The family of finite-support closure points is closed in the small-subset space.
**Proof:** A finite subset of an increasing chain union occurs at one stage, where the closure condition already holds.
**Formalization:** Includes the nonempty-chain and smallness boundaries from Definition 8.21. -/
theorem smallSubsetClosurePoints_closed (hAC : AxiomOfChoice V) {k A f : V}
    (hk : IsRegularCardinal k) (hlarge : CardinalLE k A) :
    IsClosedOnSmallSubsets hAC k A (smallSubsetClosurePoints hAC k A f) := by
  refine ⟨sep_subset, ?_⟩
  intro a s ha han hak hs hm
  have hsP : IsFunctionFrom s a (smallCardinalSubsets hAC A k) :=
    ⟨hs.1, hs.2.1, Subset.trans hs.2.2 sep_subset⟩
  refine (mem_smallSubsetClosurePoints hAC).mpr
    ⟨smallSubsets_sequenceUnion_mem hAC hk hlarge ha hak hsP, ?_⟩
  intro e he
  have he' := mem_finiteSubsets.mp he
  obtain ⟨i, hi, hei⟩ := finite_subset_inclusionChain_stage ha han hs hm he'.2 he'.1
  have hc := ((mem_smallSubsetClosurePoints hAC).mp (function_value_mem hs hi)).2 e
    (mem_finiteSubsets.mpr ⟨hei, he'.2⟩)
  exact Subset.trans hc (value_subset_sequenceSup hs.1 (hs.2.1.symm ▸ hi))

/-- **Source:** Jech, Chapter 8, closure-point clubs before Lemma 8.26, p.102.
**Statement:** The closure points of every actual finite-support small-valued operation form a club.
**Proof:** Use finite-support chain closure and the least countable closure hull above each seed.
**Formalization:** The operation's exact domain and range are explicit hypotheses. -/
theorem smallSubsetClosurePoints_isClub (hAC : AxiomOfChoice V) {k A f : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hlarge : CardinalLE k A)
    (hf : IsFunctionFrom f (finiteSubsets A) (smallCardinalSubsets hAC A k)) :
    IsClubOnSmallSubsets hAC k A (smallSubsetClosurePoints hAC k A f) :=
  ⟨smallSubsetClosurePoints_closed hAC hk hlarge,
    fun x hx => ⟨finiteClosureHull f x, finiteClosureHull_mem hAC hk hu hlarge hf hx,
      subset_finiteClosureHull f x⟩⟩

/-- **Source:** Jech, Chapter 8, uniqueness of least closure points in Theorem 8.27, p.102.
**Statement:** The closure hull of an already closed small point is that point.
**Proof:** Seed retention gives one inclusion and leastness with the point itself gives the other.
**Formalization:** Identifies the explicitly constructed hull with the source's least closure point. -/
theorem finiteClosureHull_eq_of_closed {hAC : AxiomOfChoice V} {k A f x : V}
    (hx : x ∈ˢ smallSubsetClosurePoints hAC k A f) : finiteClosureHull f x = x := by
  apply Subset.antisymm
  · exact finiteClosureHull_least (Subset.refl _) ((mem_smallSubsetClosurePoints hAC).mp hx).2
  · exact subset_finiteClosureHull f x

/-- **Source:** Jech, Chapter 8, finite support of least closure points in Theorem 8.27, p.102.
**Statement:** The hull of a small set is the union of the hulls of all its finite subsets.
**Proof:** Those finite-seed hulls form a nonempty small directed family of closure points. Their union is closed by Lemma 8.25 and contains the seed; leastness and monotonicity give equality.
**Formalization:** The empty support is retained, so the formula also covers an empty original seed. -/
theorem finiteClosureHull_finite_supports (hAC : AxiomOfChoice V) {k A f x : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hlarge : CardinalLE k A)
    (hf : IsFunctionFrom f (finiteSubsets A) (smallCardinalSubsets hAC A k))
    (hx : x ∈ˢ smallCardinalSubsets hAC A k) :
    finiteClosureHull f x = sUnion (image (finiteClosureHull f) (finiteSubsets x)) := by
  let D := image (finiteClosureHull f) (finiteSubsets x)
  have hxA := ((mem_smallCardinalSubsets hAC).mp hx).1
  have hD : D ⊆ˢ smallSubsetClosurePoints hAC k A f := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    have he' := mem_finiteSubsets.mp he
    exact finiteClosureHull_mem hAC hk hu hlarge hf
      (finiteSubset_mem_smallSubsets hAC hk (mem_finiteSubsets.mpr ⟨Subset.trans he'.1 hxA, he'.2⟩))
  have hne : ∃ y, y ∈ˢ D := ⟨finiteClosureHull f empty,
    mem_image.mpr ⟨empty, mem_finiteSubsets.mpr ⟨empty_subset _, empty_finiteSet⟩, rfl⟩⟩
  have hdir : IsDirectedByInclusion D := by
    intro y hy z hz
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hz
    have he' := mem_finiteSubsets.mp he
    have hd' := mem_finiteSubsets.mp hd
    have hed : binUnion e d ∈ˢ finiteSubsets x := mem_finiteSubsets.mpr
      ⟨fun w hw => (mem_binUnion.mp hw).elim (he'.1 w) (hd'.1 w), finiteSet_binUnion he'.2 hd'.2⟩
    exact ⟨finiteClosureHull f (binUnion e d), mem_image.mpr ⟨_, hed, rfl⟩,
      finiteClosureHull_mono f (subset_binUnion_left _ _), finiteClosureHull_mono f (subset_binUnion_right _ _)⟩
  have hclosed := lemma_8_25 hAC hk hu (smallSubsetClosurePoints_closed hAC hk hlarge)
    hD hne hdir (smallSubsets_image_small hAC (smallSubsets_finiteSubsets_small hAC hk hx) _)
  have hxD : x ⊆ˢ sUnion D := by
    intro z hz
    have he : sing z ∈ˢ finiteSubsets x := mem_finiteSubsets.mpr
      ⟨fun w hw => (mem_sing.mp hw) ▸ hz, finiteSet_singleton z⟩
    exact mem_sUnion.mpr ⟨finiteClosureHull f (sing z), mem_image.mpr ⟨_, he, rfl⟩,
      subset_finiteClosureHull f (sing z) z (mem_sing.mpr rfl)⟩
  apply Subset.antisymm
  · exact finiteClosureHull_least hxD ((mem_smallSubsetClosurePoints hAC).mp hclosed).2
  · intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_sUnion.mp hz
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    exact finiteClosureHull_mono f (mem_finiteSubsets.mp he).1 z hzy

end Jech.Chapter08
