import Jech.Chapter07.Ultrafilters

/-!
# Restricting, transporting, and multiplying filters

## Exercise 7.1: restrict the carrier to a large set

**Statement.** If $F$ is a filter on $S$ and $X\in F$, then
$\mathcal P(X)\cap F$ is a filter on $X$.

The new large sets are the old large sets that fit inside $X$.
The condition $X\in F$ ensures that the new carrier is itself
large. If this condition were omitted, there need not be any
proper filter on the proposed smaller carrier with these members.

<details class="proof" markdown="1">
<summary>Solution</summary>

The family contains $X$ and excludes the empty set because $F$
does. Intersections remain subsets of $X$ and remain in $F$.
If a member is enlarged within $X$, it is also enlarged within
$S$, so upward closure in $F$ applies. These are all the filter
axioms on the new carrier.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, Exercise 7.1, p.86.
**Statement:** Restricting a filter to one of its members gives a proper filter on that member.
**Proof:** Intersect with its power set and verify each axiom on the smaller carrier.
**Formalization:** The restricted filter is the source's exact internal intersection. -/
theorem exercise_7_1 {F S X : V} (hF : IsFilterOn F S) (hX : X ∈ˢ F) :
    IsFilterOn (inter (power X) F) X := by
  refine ⟨inter_subset_left _ _, mem_inter.mpr ⟨mem_power.mpr (Subset.refl X), hX⟩,
    fun h => hF.empty_not_mem (mem_inter.mp h).2, ?_, ?_⟩
  · intro A B hA hB
    have ha := mem_inter.mp hA
    have hb := mem_inter.mp hB
    exact mem_inter.mpr ⟨mem_power.mpr
      (Subset.trans (inter_subset_left A B) (mem_power.mp ha.1)), hF.inter_mem ha.2 hb.2⟩
  · intro A B hA hBX hAB
    exact mem_inter.mpr ⟨mem_power.mpr hBX,
      hF.upwards (mem_inter.mp hA).2 (Subset.trans hBX (hF.mem_subset hX)) hAB⟩

/-!
## Exercise 7.5: transport along a function

**Statement.** If $U$ is an ultrafilter on $S$ and $f:S\to T$,
then

$$f_*(U)=\{A\subseteq T:f^{-1}[A]\in U\}$$

is an ultrafilter on $T$.

The inverse image tests a target condition using the original
ultrafilter. Neither injectivity nor surjectivity is required.
A constant function, for example, transports every ultrafilter
to the point ultrafilter at its constant value. This construction
will underlie the Rudin–Keisler comparison of ultrafilters.

<details class="proof" markdown="1">
<summary>Solution</summary>

Inverse images preserve the empty set, the whole carrier, binary
intersections, and relative complements. They also preserve
inclusion. These identities transfer the filter axioms to the
target carrier. To decide a target subset $A$, decide its inverse
image in $U$. The other alternative is the inverse image of
$T\setminus A$, so exactly the required target decision follows.

</details>
-/

/-- **Source:** Jech, Chapter 7, Exercise 7.5, p.86.
**Definition:** The pushforward family tests target subsets by their inverse images.
**Rationale:** Transport largeness along an arbitrary internal function.
**Formalization:** The output is a bounded actual family of target subsets. -/
noncomputable def pushforwardFilter (f F T : V) : V :=
  sep (power T) (fun A => inverseImage f A ∈ˢ F)

/-- **Source:** Jech, Chapter 7, Exercise 7.5, p.86.
**Statement:** Pushforward membership is the target subset bound and inverse-image membership.
**Proof:** Expand bounded Separation.
**Formalization:** This identity precedes any function or filter assumptions. -/
theorem mem_pushforwardFilter {f F T A : V} :
    A ∈ˢ pushforwardFilter f F T ↔ A ⊆ˢ T ∧ inverseImage f A ∈ˢ F := by
  rw [pushforwardFilter, mem_sep, mem_power_iff_subset]

/-- **Source:** Jech, Chapter 7, filter part of Exercise 7.5, p.86.
**Statement:** An internal function pushes a proper filter to a proper filter.
**Proof:** Inverse images preserve the filter operations and inclusion.
**Formalization:** The domain and codomain of the graph are explicit. -/
theorem IsFilterOn.pushforward {F S T f : V} (hF : IsFilterOn F S)
    (hf : IsFunctionFrom f S T) : IsFilterOn (pushforwardFilter f F T) T := by
  refine ⟨sep_subset, ?_, ?_, ?_, ?_⟩
  · exact mem_pushforwardFilter.mpr ⟨Subset.refl T, (preimage_whole hf).symm ▸ hF.whole_mem⟩
  · intro h
    have he : inverseImage f empty = (empty : V) :=
      eq_empty (fun x hx => not_mem_empty (value f x) ((preimage_mem_iff hf).mp hx).2)
    exact hF.empty_not_mem (he ▸ (mem_pushforwardFilter.mp h).2)
  · intro A B hA hB
    have ha := mem_pushforwardFilter.mp hA
    have hb := mem_pushforwardFilter.mp hB
    exact mem_pushforwardFilter.mpr
      ⟨Subset.trans (inter_subset_left A B) ha.1,
        (preimage_inter hf A B).symm ▸ hF.inter_mem ha.2 hb.2⟩
  · intro A B hA hBT hAB
    apply mem_pushforwardFilter.mpr
    refine ⟨hBT, hF.upwards (mem_pushforwardFilter.mp hA).2 (preimage_subset hf B) ?_⟩
    intro x hx
    have hh := (preimage_mem_iff hf).mp hx
    exact (preimage_mem_iff hf).mpr ⟨hh.1, hAB _ hh.2⟩

/-- **Source:** Jech, Chapter 7, Exercise 7.5, p.86.
**Statement:** The pushforward of an ultrafilter along any internal function is an ultrafilter.
**Proof:** Decide the inverse image and use the relative-complement preimage identity.
**Formalization:** Neither injectivity nor surjectivity is assumed. -/
theorem exercise_7_5 {U S T f : V} (hU : IsUltrafilterOn U S)
    (hf : IsFunctionFrom f S T) : IsUltrafilterOn (pushforwardFilter f U T) T := by
  refine ⟨hU.toIsFilterOn.pushforward hf, ?_⟩
  intro A hAT
  rcases hU.decides (preimage_subset hf A) with ha | hc
  · exact Or.inl (mem_pushforwardFilter.mpr ⟨hAT, ha⟩)
  · exact Or.inr (mem_pushforwardFilter.mpr
      ⟨sep_subset, (preimage_relativeComplement hf A).symm ▸ hc⟩)

/-!
## Exercise 7.4: an iterated ultrafilter on a product

**Statement.** Given an ultrafilter $U$ on $S$, form the family
of subsets $X\subseteq S\times S$ such that

$$\{a\in S:\{b\in S:(a,b)\in X\}\in U\}\in U.$$

Show that this family is an ultrafilter on $S\times S$.

The inner test asks whether a vertical section is large. The
outer test asks whether this happens for a large set of first
coordinates. The order of the two tests is part of the definition;
the construction does not assert symmetry under swapping them.
We prove the same result for possibly different ultrafilters
on possibly different carriers, then specialize to the exercise.

<details class="proof" markdown="1">
<summary>Solution</summary>

The whole product has the whole second carrier as every vertical
section, while the empty set has empty sections. Sectionwise
intersection preserves largeness in the second filter; intersecting
the two sets of good first coordinates preserves largeness in
the first filter. Upward closure works at both levels.

For the ultrafilter decision, let $A$ be the set of first coordinates
whose section of $X$ is large in the second ultrafilter. If $A$ is
large in the first ultrafilter, then $X$ belongs to the product.
Otherwise its complement is large. At every point of this complement,
the complementary vertical section is large by the second
ultrafilter's decision property. Hence the complement of $X$
belongs to the product ultrafilter.

</details>
-/

/-- **Source:** Jech, Chapter 7, vertical sections in Exercise 7.4, p.86.
**Definition:** The vertical section at a contains second-carrier points paired into X.
**Rationale:** It converts a product subset into one condition on the second carrier.
**Formalization:** Bounded Separation constructs each actual section. -/
noncomputable def verticalSection (T X a : V) : V :=
  sep T (fun b => kpair a b ∈ˢ X)

/-- **Source:** Jech, Chapter 7, Exercise 7.4, p.86.
**Definition:** The good first coordinates are those with a section in G.
**Rationale:** This is the outer largeness condition of the product construction.
**Formalization:** The set is bounded by the first carrier S. -/
noncomputable def largeSections (S T G X : V) : V :=
  sep S (fun a => verticalSection T X a ∈ˢ G)

/-- **Source:** Jech, Chapter 7, Exercise 7.4, p.86.
**Definition:** The iterated filter tests large vertical sections by the first filter.
**Rationale:** It gives an ordered product construction for filters.
**Formalization:** The product family is an internal subset of the power set of the product. -/
noncomputable def fubiniFilter (S T F G : V) : V :=
  sep (power (prod S T)) (fun X => largeSections S T G X ∈ˢ F)

private theorem verticalSection_inter (T X Y a : V) :
    verticalSection T (inter X Y) a = inter (verticalSection T X a) (verticalSection T Y a) := by
  apply ext
  intro b
  simp only [verticalSection, mem_sep, mem_inter]
  constructor
  · exact fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩
  · exact fun h => ⟨h.1.1, h.1.2, h.2.2⟩

private theorem verticalSection_complement {S T a : V} (ha : a ∈ˢ S) (X : V) :
    verticalSection T (diff (prod S T) X) a = diff T (verticalSection T X a) := by
  apply ext
  intro b
  constructor
  · intro h
    have hh := mem_sep.mp h
    exact mem_diff.mpr ⟨hh.1, fun hb => (mem_diff.mp hh.2).2 (mem_sep.mp hb).2⟩
  · intro h
    have hh := mem_diff.mp h
    exact mem_sep.mpr ⟨hh.1, mem_diff.mpr ⟨kpair_mem_prod.mpr ⟨ha, hh.1⟩,
      fun hp => hh.2 (mem_sep.mpr ⟨hh.1, hp⟩)⟩⟩

/-- **Source:** Jech, Chapter 7, filter part of Exercise 7.4, p.86.
**Statement:** Iterating two proper filter tests gives a proper filter on the product.
**Proof:** Apply closure and upward inclusion first to sections, then to their good-coordinate sets.
**Formalization:** The two carriers and filters may be different. -/
theorem fubiniFilter_isFilter {F G S T : V} (hF : IsFilterOn F S) (hG : IsFilterOn G T) :
    IsFilterOn (fubiniFilter S T F G) (prod S T) := by
  refine ⟨sep_subset, ?_, ?_, ?_, ?_⟩
  · have he : largeSections S T G (prod S T) = S := by
      apply ext
      intro a
      constructor
      · exact fun h => (mem_sep.mp h).1
      · intro ha
        have hs : verticalSection T (prod S T) a = T := by
          apply ext
          intro b
          exact ⟨fun h => (mem_sep.mp h).1,
            fun hb => mem_sep.mpr ⟨hb, kpair_mem_prod.mpr ⟨ha, hb⟩⟩⟩
        exact mem_sep.mpr ⟨ha, hs.symm ▸ hG.whole_mem⟩
    exact mem_sep.mpr ⟨mem_power.mpr (Subset.refl _), he.symm ▸ hF.whole_mem⟩
  · intro h
    have he : largeSections S T G empty = empty := by
      apply eq_empty
      intro a ha
      have hs : verticalSection T empty a = empty :=
        eq_empty (fun b hb => not_mem_empty (kpair a b) (mem_sep.mp hb).2)
      exact hG.empty_not_mem (hs ▸ (mem_sep.mp ha).2)
    exact hF.empty_not_mem (he ▸ (mem_sep.mp h).2)
  · intro X Y hX hY
    have hx := mem_sep.mp hX
    have hy := mem_sep.mp hY
    refine mem_sep.mpr ⟨mem_power.mpr
      (Subset.trans (inter_subset_left X Y) (mem_power.mp hx.1)), ?_⟩
    apply hF.upwards (hF.inter_mem hx.2 hy.2) sep_subset
    intro a ha
    have hh := mem_inter.mp ha
    exact mem_sep.mpr ⟨(mem_sep.mp hh.1).1,
      (verticalSection_inter T X Y a).symm ▸
        hG.inter_mem (mem_sep.mp hh.1).2 (mem_sep.mp hh.2).2⟩
  · intro X Y hX hY hXY
    refine mem_sep.mpr ⟨mem_power.mpr hY, ?_⟩
    apply hF.upwards (mem_sep.mp hX).2 sep_subset
    intro a ha
    have hh := mem_sep.mp ha
    refine mem_sep.mpr ⟨hh.1, hG.upwards hh.2 sep_subset ?_⟩
    intro b hb
    exact mem_sep.mpr ⟨(mem_sep.mp hb).1, hXY _ (mem_sep.mp hb).2⟩

/-- **Source:** Jech, Chapter 7, generalized Exercise 7.4, p.86.
**Statement:** Iterating two ultrafilters gives an ultrafilter on the ordered product of their carriers.
**Proof:** Decide the set of good first coordinates and then decide every remaining vertical section.
**Formalization:** The proof constructs the exact source product family, with no Choice premise. -/
theorem fubiniFilter_isUltrafilter {F G S T : V}
    (hF : IsUltrafilterOn F S) (hG : IsUltrafilterOn G T) :
    IsUltrafilterOn (fubiniFilter S T F G) (prod S T) := by
  refine ⟨fubiniFilter_isFilter hF.toIsFilterOn hG.toIsFilterOn, ?_⟩
  intro X hX
  rcases hF.decides (sep_subset (a := S) (p := fun a => verticalSection T X a ∈ˢ G)) with hg | hn
  · exact Or.inl (mem_sep.mpr ⟨mem_power.mpr hX, hg⟩)
  · apply Or.inr
    refine mem_sep.mpr ⟨mem_power.mpr sep_subset, ?_⟩
    apply hF.upwards hn sep_subset
    intro a ha
    have hh := mem_diff.mp ha
    have hnot : ¬ verticalSection T X a ∈ˢ G := fun h =>
      hh.2 (mem_sep.mpr ⟨hh.1, h⟩)
    have hd := (hG.not_mem_iff_complement (sep_subset (a := T))).mp hnot
    exact mem_sep.mpr ⟨hh.1, (verticalSection_complement hh.1 X).symm ▸ hd⟩

/-- **Source:** Jech, Chapter 7, Exercise 7.4, p.86.
**Statement:** The iterated product of U with itself is an ultrafilter on S times S.
**Proof:** Specialize the two-carrier construction to the same ultrafilter twice.
**Formalization:** Membership is precisely the nested section condition in the exercise. -/
theorem exercise_7_4 {U S : V} (hU : IsUltrafilterOn U S) :
    IsUltrafilterOn (fubiniFilter S S U U) (prod S S) :=
  fubiniFilter_isUltrafilter hU hU

end Jech.Chapter07
