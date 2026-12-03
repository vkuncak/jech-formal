import Jech.Chapter08.SmallSubsetClosure

/-!
# A basis for the generalized club filter

## Lemma 8.26

**Statement.** For every club $C\subseteq P_\kappa(A)$ there
is an actual function $f:[A]^{<\omega}\to P_\kappa(A)$ such
that every closure point of $f$ belongs to $C$.

The construction chooses more than an arbitrary club extension
of each finite set. It makes the choices coherent under
inclusion: $e\subseteq f(e)$ and $e\subseteq d$ implies
$f(e)\subseteq f(d)$. Each value itself belongs to $C$.
One fixed small seed may also be included in every value.

<details class="proof" markdown="1">
<summary>Constructing coherent extensions and applying directed closure</summary>

Fix a function choosing a club extension of each small subset
of $A$. Recursively, to define $f(e)$, unite the fixed seed,
$e$, and all values already assigned to proper subsets of $e$;
apply the fixed club-extension function to that union. There
are only finitely many proper subsets of $e$, so the argument
is small. Proper finite inclusion is well-founded, as proved in
the preceding section. The recursion therefore produces one
actual graph on the full internal set $[A]^{<\omega}$.

If $x$ is a closure point, the family
$\{f(e):e\in[x]^{<\omega}\}$ lies in $C$. It is nonempty,
has size below $\kappa$, and is directed: the value at
$e\cup d$ contains the values at both $e$ and $d$. Its union
is $x$, since closure gives one inclusion and singleton
supports give the other. Lemma 8.25 puts this union in $C$.

Together with the preceding proof that every $C_f$ is club,
this proves that the finite-support closure families form a
basis for the club filter.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private theorem finiteRefinement_range_restrict {f D : V} (hf : IsFunction f)
    (hD : D ⊆ˢ dom f) : ran (restrict f D) = image (value f) D := by
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨e, he⟩ := mem_ran.mp hy
    have hp := kpair_mem_restrict.mp he
    exact mem_image.mpr ⟨e, hp.2, (value_eq_of_pair hf hp.1).symm⟩
  · intro hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    exact mem_ran.mpr ⟨e, kpair_mem_restrict.mpr ⟨pair_value_mem hf (hD e he), he⟩⟩

/-- **Source:** Jech, Chapter 8, finite-subset induction in Lemma 8.26, p.102.
**Statement:** A club has a monotone system of internal extensions of all finite subsets, with any fixed small seed included in every extension.
**Proof:** Use well-founded recursion over proper finite inclusion and a fixed club-extension selector; each recursive argument is a finite union of small sets.
**Formalization:** The final function and every predecessor history are actual graphs, and the selector consumes the explicit Choice hypothesis. -/
theorem finiteSubset_monotone_club_refinement (hAC : AxiomOfChoice V) {k A C b : V}
    (hk : IsRegularCardinal k) (hlarge : CardinalLE k A)
    (hC : IsClubOnSmallSubsets hAC k A C) (hb : b ∈ˢ smallCardinalSubsets hAC A k) :
    ∃ f, IsFunctionFrom f (finiteSubsets A) C ∧
      (∀ e, e ∈ˢ finiteSubsets A → binUnion b e ⊆ˢ value f e) ∧
      ∀ e, e ∈ˢ finiteSubsets A → ∀ d, d ∈ˢ finiteSubsets A → d ⊆ˢ e → value f d ⊆ˢ value f e := by
  classical
  let P := smallCardinalSubsets hAC A k
  obtain ⟨t, ht, htext⟩ := hAC.select P C (fun x y => x ⊆ˢ y) hC.unbounded
  let G : V → V → V := fun e h => value t (binUnion b (binUnion e (sUnion (ran h))))
  have hw := finiteSubsets_properSubset_wellFounded hAC A
  let f := wellFoundedRecursion ProperSubset G hw
  have hfun : IsFunctionOn f (finiteSubsets A) := wellFoundedRecursion_isFunctionOn _ _ hw
  have hall : ∀ e, e ∈ˢ finiteSubsets A → value f e ∈ˢ C ∧ binUnion b e ⊆ˢ value f e ∧
      ∀ d, d ∈ˢ finiteSubsets A → ProperSubset d e → value f d ⊆ˢ value f e := by
    intro e he
    apply hw.induction (fun e => value f e ∈ˢ C ∧ binUnion b e ⊆ˢ value f e ∧
      ∀ d, d ∈ˢ finiteSubsets A → ProperSubset d e → value f d ⊆ˢ value f e) ?_ he
    intro e he ih
    let D := initialSegment ProperSubset (finiteSubsets A) e
    have hDdom : D ⊆ˢ dom f := by
      intro d hd
      exact hfun.2.symm ▸ (mem_initialSegment.mp hd).1
    have hDfin : FiniteSet D := by
      apply finiteSet_subset (finiteSet_power (mem_finiteSubsets.mp he).2)
      intro d hd
      exact mem_power.mpr (mem_initialSegment.mp hd).2.1
    have hvals : image (value f) D ⊆ˢ P := by
      intro y hy
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hy
      have hd' := mem_initialSegment.mp hd
      exact hC.subset _ (ih d hd'.1 hd'.2).1
    have hsmall : sUnion (image (value f) D) ∈ˢ P :=
      smallSubsets_smallUnion_mem hAC hk hlarge hvals
        (smallSubsets_finite_family_small hAC hk (finiteSet_image hDfin _))
    have heP := finiteSubset_mem_smallSubsets hAC hk he
    have harg : binUnion b (binUnion e (sUnion (image (value f) D))) ∈ˢ P :=
      (smallCardinalSubsets_kappaComplete hAC hk hlarge).union_mem hb
        ((smallCardinalSubsets_kappaComplete hAC hk hlarge).union_mem heP hsmall)
    have hrec := wellFoundedRecursion_equation ProperSubset G hw he
    change value f e = value t (binUnion b (binUnion e (sUnion (ran (restrict f D))))) at hrec
    rw [finiteRefinement_range_restrict hfun.1 hDdom] at hrec
    have hext := htext _ harg
    refine ⟨hrec.symm ▸ function_value_mem ht harg, ?_, ?_⟩
    · rw [hrec]
      intro z hz
      apply hext z
      rcases mem_binUnion.mp hz with hz | hz
      · exact mem_binUnion.mpr (Or.inl hz)
      · exact mem_binUnion.mpr (Or.inr (mem_binUnion.mpr (Or.inl hz)))
    · intro d hd hde
      rw [hrec]
      intro z hz
      apply hext z
      exact mem_binUnion.mpr (Or.inr (mem_binUnion.mpr (Or.inr (mem_sUnion.mpr
        ⟨value f d, mem_image.mpr ⟨d, mem_initialSegment.mpr ⟨hd, hde⟩, rfl⟩, hz⟩))))
  refine ⟨f, ⟨hfun.1, hfun.2, ?_⟩, fun e he => (hall e he).2.1, ?_⟩
  · intro y hy
    obtain ⟨e, he⟩ := mem_ran.mp hy
    have heA : e ∈ˢ finiteSubsets A := hfun.2 ▸ mem_dom.mpr ⟨y, he⟩
    exact (value_eq_of_pair hfun.1 he) ▸ (hall e heA).1
  · intro e he d hd hde
    by_cases heq : d = e
    · subst d
      exact Subset.refl _
    · exact (hall e he).2.2 d hd ⟨hde, heq⟩

/-- **Source:** Jech, Chapter 8, Lemma 8.26, p.102.
**Statement:** Every generalized club contains the closure-point club of an actual finite-support small-valued function.
**Proof:** Construct monotone club extensions, then express each closure point as the small directed union of the extension values on its finite subsets.
**Formalization:** Gives the actual function graph, its exact domain and codomain, the closure-point inclusion, and the proved club property. -/
theorem lemma_8_26 (hAC : AxiomOfChoice V) {k A C : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hlarge : CardinalLE k A)
    (hC : IsClubOnSmallSubsets hAC k A C) :
    ∃ f, IsFunctionFrom f (finiteSubsets A) (smallCardinalSubsets hAC A k) ∧
      smallSubsetClosurePoints hAC k A f ⊆ˢ C ∧
      IsClubOnSmallSubsets hAC k A (smallSubsetClosurePoints hAC k A f) := by
  obtain ⟨f, hf, hext, hmono⟩ := finiteSubset_monotone_club_refinement hAC hk hlarge hC
    (smallCardinalSubsets_kappaComplete hAC hk hlarge).empty_mem
  have hfP : IsFunctionFrom f (finiteSubsets A) (smallCardinalSubsets hAC A k) :=
    ⟨hf.1, hf.2.1, Subset.trans hf.2.2 hC.subset⟩
  refine ⟨f, hfP, ?_, smallSubsetClosurePoints_isClub hAC hk hu hlarge hfP⟩
  intro x hx
  have hx' := (mem_smallSubsetClosurePoints hAC).mp hx
  have hxA := ((mem_smallCardinalSubsets hAC).mp hx'.1).1
  have hsupport : ∀ e, e ∈ˢ finiteSubsets x → e ∈ˢ finiteSubsets A := by
    intro e he
    have he' := mem_finiteSubsets.mp he
    exact mem_finiteSubsets.mpr ⟨Subset.trans he'.1 hxA, he'.2⟩
  let D := image (value f) (finiteSubsets x)
  have hD : D ⊆ˢ C := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    exact function_value_mem hf (hsupport e he)
  have hne : ∃ y, y ∈ˢ D :=
    ⟨value f empty, mem_image.mpr ⟨empty, mem_finiteSubsets.mpr ⟨empty_subset _, empty_finiteSet⟩, rfl⟩⟩
  have hdir : IsDirectedByInclusion D := by
    intro y hy z hz
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hz
    have he' := mem_finiteSubsets.mp he
    have hd' := mem_finiteSubsets.mp hd
    have hed : binUnion e d ∈ˢ finiteSubsets x := mem_finiteSubsets.mpr
      ⟨fun w hw => (mem_binUnion.mp hw).elim (he'.1 w) (hd'.1 w), finiteSet_binUnion he'.2 hd'.2⟩
    exact ⟨value f (binUnion e d), mem_image.mpr ⟨_, hed, rfl⟩,
      hmono _ (hsupport _ hed) e (hsupport e he) (subset_binUnion_left _ _),
      hmono _ (hsupport _ hed) d (hsupport d hd) (subset_binUnion_right _ _)⟩
  have hunion : sUnion D = x := by
    apply ext
    intro z
    constructor
    · intro hz
      obtain ⟨y, hy, hzy⟩ := mem_sUnion.mp hz
      obtain ⟨e, he, rfl⟩ := mem_image.mp hy
      exact hx'.2 e he z hzy
    · intro hz
      have he : sing z ∈ˢ finiteSubsets x := mem_finiteSubsets.mpr
        ⟨fun w hw => (mem_sing.mp hw) ▸ hz, finiteSet_singleton z⟩
      exact mem_sUnion.mpr ⟨value f (sing z), mem_image.mpr ⟨_, he, rfl⟩,
        hext _ (hsupport _ he) z (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)))⟩
  rw [← hunion]
  exact lemma_8_25 hAC hk hu hC.toIsClosedOnSmallSubsets hD hne hdir
    (smallSubsets_image_small hAC (smallSubsets_finiteSubsets_small hAC hk hx'.1) _)

end Jech.Chapter08
