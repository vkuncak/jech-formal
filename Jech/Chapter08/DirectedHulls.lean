import Jech.Chapter08.SmallSubsetIntersections

/-!
# Small directed hulls

## Preparing the directed-union argument

A family $D$ is **directed by inclusion** when every two of
its members are contained in a common member of $D$. This
does not say that $D$ is a chain: two members may be
incomparable. The union of a small directed family must
therefore be connected to chain closure by a separate proof.

We first choose an actual binary upper-bound function on $D$.
Given a seed subfamily $X\subseteq D$, close it under this
one binary function by countably many steps. At a step, retain
all current members and add the selected upper bound of every
pair of them. The union of the stages is the **directed hull**
of $X$ for this selector.

The hull is a subfamily of $D$, contains its seed, is directed,
and increases when the seed increases. Its size is at most any
infinite cardinal which bounds the size of the seed. This last
bound uses the same cardinal at every finite stage, so it is
valid even when a later induction bound is singular.

<details class="proof" markdown="1">
<summary>Closure and the uniform size estimate</summary>

Two elements of the hull occur at two finite stages. Both
belong to the later stage, and their chosen upper bound enters
the next one. Monotonicity follows by induction because forming
the square, taking its image, and adjoining that image all
preserve inclusion.

If the current family has size at most an infinite cardinal
$\mu$, so do its square, the image of its square, and their
union. The range of the countable iteration has size at most
$\aleph_0\leq\mu$. The union bound from Chapter 5 then
keeps the entire hull of size at most $\mu$. All selector,
iteration, square and image objects in this argument are sets
of the original universe.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, directed families preceding Lemma 8.25, p.101.
**Definition:** A family is directed by inclusion if any two members are included in one common member of the family.
**Rationale:** Directedness permits incomparable members while providing finite upper bounds.
**Formalization:** Nonemptiness is kept separate and is required in the directed-union theorem; the empty family satisfies this binary condition vacuously. -/
def IsDirectedByInclusion (D : V) : Prop :=
  ∀ x, x ∈ˢ D → ∀ y, y ∈ˢ D → ∃ z, z ∈ˢ D ∧ x ⊆ˢ z ∧ y ⊆ˢ z

/-- **Source:** Jech, Chapter 8, selected directed bounds in the proof of Lemma 8.25, pp.101–102.
**Definition:** A binary upper selector is a function from the square of a family into that family, extending both coordinates of every pair.
**Rationale:** Fixes the choices used repeatedly while closing seed subfamilies.
**Formalization:** The selector is an actual internal function graph. -/
structure IsBinaryUpperSelector (b D : V) : Prop where
  function : IsFunctionFrom b (prod D D) D
  upper : ∀ x, x ∈ˢ D → ∀ y, y ∈ˢ D → x ⊆ˢ value b (kpair x y) ∧ y ⊆ˢ value b (kpair x y)

/-- **Source:** Jech, Chapter 8, directed upper-bound choices in Lemma 8.25, pp.101–102.
**Statement:** Every directed family has an actual binary upper selector under Choice.
**Proof:** Select one common upper bound for each ordered pair of family members.
**Formalization:** The bounded selection domain is the actual square of the family, and the codomain is the family itself. -/
theorem binaryUpperSelector_exists (hAC : AxiomOfChoice V) {D : V} (hD : IsDirectedByInclusion D) :
    ∃ b, IsBinaryUpperSelector b D := by
  obtain ⟨b, hb, hu⟩ := hAC.select (prod D D) D
    (fun p z => pairFirst p ⊆ˢ z ∧ pairSecond p ⊆ˢ z) (by
      intro p hp
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
      obtain ⟨z, hz, hxz, hyz⟩ := hD x hx y hy
      exact ⟨z, hz, by simpa only [pairFirst_kpair, pairSecond_kpair] using And.intro hxz hyz⟩)
  refine ⟨b, hb, ?_⟩
  intro x hx y hy
  simpa only [pairFirst_kpair, pairSecond_kpair] using hu _ (kpair_mem_prod.mpr ⟨hx, hy⟩)

/-- **Source:** Jech, Chapter 8, directed-hull construction in Lemma 8.25, pp.101–102.
**Definition:** One closure step adjoins the selected binary upper bound of every pair in the current seed family.
**Rationale:** Repetition of this operation closes the seed under the fixed selector.
**Formalization:** Uses an actual product, Replacement image, and binary union. -/
noncomputable def directedHullStep (b X : V) : V :=
  binUnion X (image (value b) (prod X X))

/-- **Source:** Jech, Chapter 8, directed-hull construction in Lemma 8.25, pp.101–102.
**Definition:** The directed hull is the union of the omega-iteration of the binary closure step from the seed.
**Rationale:** Every finite use of the selected operation appears at a stage.
**Formalization:** The iteration is the previously constructed set-coded recursive sequence. -/
noncomputable def directedHull (b X : V) : V := sequenceSup (omegaIteration (directedHullStep b) X)

/-- **Source:** Jech, Chapter 8, retention of earlier hull members, p.102.
**Statement:** Every closure step contains its input family.
**Proof:** It is the left component of the defining union.
**Formalization:** Holds for all arguments, including empty seeds. -/
theorem directedHullStep_extensive (b X : V) : X ⊆ˢ directedHullStep b X := subset_binUnion_left _ _

/-- **Source:** Jech, Chapter 8, monotone directed hulls in Lemma 8.25, p.102.
**Statement:** A closure step preserves inclusion of seed families.
**Proof:** Included seed squares have included images, and the old seed is also retained monotonically.
**Formalization:** Proves pointwise inclusion between the actual product-image carriers. -/
theorem directedHullStep_mono (b : V) {X Y : V} (hXY : X ⊆ˢ Y) :
    directedHullStep b X ⊆ˢ directedHullStep b Y := by
  intro z hz
  rcases mem_binUnion.mp hz with hz | hz
  · exact mem_binUnion.mpr (Or.inl (hXY z hz))
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    exact mem_binUnion.mpr (Or.inr (mem_image.mpr
      ⟨kpair x y, kpair_mem_prod.mpr ⟨hXY x hx, hXY y hy⟩, rfl⟩))

/-- **Source:** Jech, Chapter 8, hull containment in the original directed family, p.102.
**Statement:** A binary upper selector keeps a closure step inside its original family.
**Proof:** Old members remain inside, and selected pair bounds lie in the selector's codomain.
**Formalization:** Uses the exact internal function range condition. -/
theorem directedHullStep_subset {b D X : V} (hb : IsBinaryUpperSelector b D) (hX : X ⊆ˢ D) :
    directedHullStep b X ⊆ˢ D := by
  intro z hz
  rcases mem_binUnion.mp hz with hz | hz
  · exact hX z hz
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    exact function_value_mem hb.function (kpair_mem_prod.mpr ⟨hX x hx, hX y hy⟩)

private theorem directedHull_iteration_function {b D X : V} (hb : IsBinaryUpperSelector b D)
    (hX : X ⊆ˢ D) : IsFunctionFrom (omegaIteration (directedHullStep b) X) omega (power D) :=
  inclusionIteration_isFunction _ (mem_power.mpr hX)
    (fun _ hY => mem_power.mpr (directedHullStep_subset hb (mem_power.mp hY)))

/-- **Source:** Jech, Chapter 8, directed hulls in Lemma 8.25, p.102.
**Statement:** The directed hull stays inside the original family.
**Proof:** Every iteration stage lies in its power set, so every member of their union belongs to the original family.
**Formalization:** No transitivity of the family itself is assumed. -/
theorem directedHull_subset {b D X : V} (hb : IsBinaryUpperSelector b D) (hX : X ⊆ˢ D) :
    directedHull b X ⊆ˢ D := by
  have hf := directedHull_iteration_function hb hX
  intro z hz
  obtain ⟨n, hn, hzn⟩ := (mem_sequenceSup hf.1).mp hz
  exact mem_power.mp (function_value_mem hf (hf.2.1 ▸ hn)) z hzn

/-- **Source:** Jech, Chapter 8, seed retention in Lemma 8.25, p.102.
**Statement:** Every seed member belongs to its directed hull.
**Proof:** The seed is the initial value of the iteration and therefore a subset of its range union.
**Formalization:** Requires no selector hypothesis for this containment. -/
theorem subset_directedHull (b X : V) : X ⊆ˢ directedHull b X := by
  have hs := omegaIteration_sequence (directedHullStep b) X
  have h := value_subset_sequenceSup hs.2.1 (hs.2.2.symm ▸ empty_mem_omega)
  rwa [omegaIteration_zero] at h

/-- **Source:** Jech, Chapter 8, nested directed hulls in Lemma 8.25, p.102.
**Statement:** Increasing the seed increases the directed hull formed with the fixed selector.
**Proof:** Inductively compare all iteration stages using step monotonicity, then compare their unions.
**Formalization:** This monotonicity is the reason one selector is fixed for the whole family. -/
theorem directedHull_mono (b : V) {X Y : V} (hXY : X ⊆ˢ Y) : directedHull b X ⊆ˢ directedHull b Y := by
  have hsX := omegaIteration_sequence (directedHullStep b) X
  have hsY := omegaIteration_sequence (directedHullStep b) Y
  have hstages : ∀ n, n ∈ˢ (omega : V) →
      value (omegaIteration (directedHullStep b) X) n ⊆ˢ value (omegaIteration (directedHullStep b) Y) n := by
    apply natural_induction
    · rw [omegaIteration_zero, omegaIteration_zero]
      exact hXY
    · intro n hn ih
      rw [omegaIteration_succ _ _ hn, omegaIteration_succ _ _ hn]
      exact directedHullStep_mono b ih
  intro z hz
  obtain ⟨n, hn, hzn⟩ := (mem_sequenceSup hsX.2.1).mp hz
  have hnω := hsX.2.2 ▸ hn
  exact (mem_sequenceSup hsY.2.1).mpr ⟨n, hsY.2.2.symm ▸ hnω, hstages n hnω z hzn⟩

/-- **Source:** Jech, Chapter 8, closure of directed hulls, p.102.
**Statement:** The directed hull is closed under the chosen binary upper-bound function.
**Proof:** Put two hull members in a common finite stage using ordinal maximum; their chosen upper bound belongs to the next stage.
**Formalization:** Both stage indices and the selected pair are actual set-coded objects. -/
theorem directedHull_closed {b D X : V} (hb : IsBinaryUpperSelector b D) (hX : X ⊆ˢ D)
    {x y : V} (hx : x ∈ˢ directedHull b X) (hy : y ∈ˢ directedHull b X) :
    value b (kpair x y) ∈ˢ directedHull b X := by
  let f := omegaIteration (directedHullStep b) X
  have hf : IsFunctionFrom f omega (power D) := directedHull_iteration_function hb hX
  have hm : IsInclusionIncreasing f omega := inclusionIteration_increasing _ (mem_power.mpr hX)
    (fun Y hY => mem_power.mpr (directedHullStep_subset hb (mem_power.mp hY)))
    (fun Y _ => directedHullStep_extensive b Y)
  obtain ⟨n, hn, hxn⟩ := (mem_sequenceSup hf.1).mp hx
  obtain ⟨m, hm', hym⟩ := (mem_sequenceSup hf.1).mp hy
  have hnω := hf.2.1 ▸ hn
  have hmω := hf.2.1 ▸ hm'
  have hmax := (ordinalMax_mem_iff (ordinal_natural hnω) (ordinal_natural hmω) ordinal_omega).mpr ⟨hnω, hmω⟩
  have hxmax := hm.mono_le ordinal_omega hnω hmax (subset_binUnion_left _ _) x hxn
  have hymax := hm.mono_le ordinal_omega hmω hmax (subset_binUnion_right _ _) y hym
  apply (mem_sequenceSup hf.1).mpr
  refine ⟨vsucc (ordinalMax n m), hf.2.1.symm ▸ vsucc_mem_omega hmax, ?_⟩
  rw [show value f (vsucc (ordinalMax n m)) = directedHullStep b (value f (ordinalMax n m)) from
    omegaIteration_succ _ _ hmax]
  exact mem_binUnion.mpr (Or.inr (mem_image.mpr ⟨kpair x y, kpair_mem_prod.mpr ⟨hxmax, hymax⟩, rfl⟩))

/-- **Source:** Jech, Chapter 8, directedness of the hulls used in Lemma 8.25, p.102.
**Statement:** The hull of any subfamily is directed by inclusion.
**Proof:** The selector's upper bound stays in the hull by closure and extends both arguments.
**Formalization:** Nonempty seed hypotheses are unnecessary for the binary directedness predicate. -/
theorem directedHull_directed {b D X : V} (hb : IsBinaryUpperSelector b D) (hX : X ⊆ˢ D) :
    IsDirectedByInclusion (directedHull b X) := by
  intro x hx y hy
  have hu := hb.upper x (directedHull_subset hb hX x hx) y (directedHull_subset hb hX y hy)
  exact ⟨value b (kpair x y), directedHull_closed hb hX hx hy, hu.1, hu.2⟩

private theorem directedHull_binUnion_bound (hAC : AxiomOfChoice V) {X Y m : V}
    (hm : IsCardinal m) (hω : (omega : V) ⊆ˢ m) (hX : CardinalLE X m) (hY : CardinalLE Y m) :
    CardinalLE (binUnion X Y) m := by
  have hp : ProjectsOnto (cardinalSumCarrier X Y) (binUnion X Y) := by
    refine ⟨graph (cardinalSumCarrier X Y) pairSecond, graph_isFunctionOnto ?_ ?_⟩
    · intro p hp
      rcases mem_cardinalSumCarrier.mp hp with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · simpa only [sumLeft, pairSecond_kpair] using (mem_binUnion.mpr (Or.inl hx) : x ∈ˢ binUnion X Y)
      · simpa only [sumRight, pairSecond_kpair] using (mem_binUnion.mpr (Or.inr hy) : y ∈ˢ binUnion X Y)
    · intro z hz
      rcases mem_binUnion.mp hz with hx | hy
      · exact ⟨sumLeft z, sumLeft_mem hx, pairSecond_kpair _ _⟩
      · exact ⟨sumRight z, sumRight_mem hy, pairSecond_kpair _ _⟩
  exact (cardinalLE_of_projectsOnto hAC hp).trans (cardinalSum_le_infinite_cardinal hm hω hX hY)

/-- **Source:** Jech, Chapter 8, size estimate for directed hulls in Lemma 8.25, p.102.
**Statement:** If an infinite cardinal bounds a seed's size, it also bounds the size of one binary closure step.
**Proof:** The seed square and its image are bounded by the same infinite cardinal, as is their union with the seed.
**Formalization:** All size comparisons are witnessed by internal injections; the step bound does not depend on regularity of the bound. -/
theorem directedHullStep_cardinalLE (hAC : AxiomOfChoice V) {b X m : V}
    (hm : IsCardinal m) (hω : (omega : V) ⊆ˢ m) (hX : CardinalLE X m) :
    CardinalLE (directedHullStep b X) m := by
  have himg : CardinalLE (image (value b) (prod X X)) (prod X X) :=
    (cardinality_le_iff hAC).mp (cardinality_image_le hAC (prod X X) (value b))
  exact directedHull_binUnion_bound hAC hm hω hX
    (himg.trans (cardinalProduct_le_infinite_cardinal hm hω hX hX))

/-- **Source:** Jech, Chapter 8, uniform small directed-hull estimate for Lemma 8.25, p.102.
**Statement:** The directed hull has size at most any infinite cardinal bounding the seed's size.
**Proof:** Every finite stage satisfies that same bound, the range of the countable iteration has size at most omega, and the uniform union bound applies.
**Formalization:** The bound remains valid at singular cardinals; no regularity assumption on the size bound is used. -/
theorem directedHull_cardinalLE (hAC : AxiomOfChoice V) {b D X m : V}
    (hb : IsBinaryUpperSelector b D) (hXD : X ⊆ˢ D)
    (hm : IsCardinal m) (hω : (omega : V) ⊆ˢ m) (hX : CardinalLE X m) :
    CardinalLE (directedHull b X) m := by
  let P := sep (power D) (fun Y => CardinalLE Y m)
  have hXP : X ∈ˢ P := mem_sep.mpr ⟨mem_power.mpr hXD, hX⟩
  have hstep : ∀ Y, Y ∈ˢ P → directedHullStep b Y ∈ˢ P := by
    intro Y hY
    have hd := mem_sep.mp hY
    exact mem_sep.mpr ⟨mem_power.mpr (directedHullStep_subset hb (mem_power.mp hd.1)),
      directedHullStep_cardinalLE hAC hm hω hd.2⟩
  have hf := inclusionIteration_isFunction (directedHullStep b) hXP hstep
  have hRω : CardinalLE (ran (omegaIteration (directedHullStep b) X)) omega :=
    cardinalLE_of_ordinal_surjection ordinal_omega ⟨⟨hf.1, hf.2.1, Subset.refl _⟩, rfl⟩
  apply union_cardinalLE_infinite hAC hm hω (hRω.trans (cardinalLE_of_subset hω))
  intro Y hY
  exact (mem_sep.mp (hf.2.2 Y hY)).2

end Jech.Chapter08
