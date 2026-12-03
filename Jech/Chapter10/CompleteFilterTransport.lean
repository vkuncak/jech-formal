import Jech.Chapter07.FilterMaps
import Jech.Chapter07.IndexedCompleteness

/-!
# Transporting completeness to a new carrier

## The inverse-image construction

For a map $f:S\to T$, the pushforward of a filter $U$ is the
actual family

$$f_*(U)=\{Z\subseteq T:f^{-1}[Z]\in U\}. \tag{10.6}$$

Chapter 7 already proved that this construction preserves filters
and ultrafilters. It also preserves countable completeness. To
intersect a countable family of target conditions, pull every
condition back to $S$, intersect there, and apply the original
completeness assumption. Inverse images commute with that
intersection, including the empty family.

The same argument preserves $\kappa$-completeness for a cardinal
$\kappa$. The only additional point is a size bound: a family
of fewer than $\kappa$ target conditions gives fewer than
$\kappa$ different inverse images. Here that fact needs no
additional Choice. The original family is already well-orderable,
because its smallness includes an injection into $\kappa$.
Enumerate it by a smaller ordinal and assign each distinct
inverse image its least occurrence in that enumeration.

Neither argument requires the map to be onto. Surjectivity can
be useful when naming a partition's parts, but the filter
transport itself uses only a function with the specified domain
and codomain. Nonprincipality is different: a constant map gives
a principal pushforward. Later arguments therefore check the
inverse images of singleton sets explicitly.

<details class="proof" markdown="1">
<summary>Proof of the completeness transfer</summary>

Let $H$ be a family of members of $f_*(U)$ and put
$G=\{f^{-1}[Z]:Z\in H\}$. Then $G\subseteq U$ and

$$f^{-1}\left[\bigcap H\right]=\bigcap G,$$

with both intersections taken relative to their carriers.
Countable images remain at most countable. For a family smaller
than a cardinal, a bijective smaller-ordinal enumeration and
least preimages bound the image family by the same ordinal.
Thus the appropriate completeness law puts the right side in
$U$, which is exactly membership of the original intersection
in the pushforward.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, inverse-image construction (10.6), p.127.
**Statement:** The inverse image of a relative family intersection is the relative intersection of the inverse-image family.
**Proof:** Expand the universal membership conditions and use the function's exact source and target bounds.
**Formalization:** Includes empty families without an inhabited-index assumption. -/
theorem preimage_familyInter {f S T H : V} (hf : IsFunctionFrom f S T) :
    inverseImage f (familyInter T H) = familyInter S (image (inverseImage f) H) := by
  apply ext
  intro x
  constructor
  · intro hx
    have h := (preimage_mem_iff hf).mp hx
    have ht := mem_familyInter.mp h.2
    apply mem_familyInter.mpr
    refine ⟨h.1, ?_⟩
    intro A hA
    obtain ⟨Z, hZ, rfl⟩ := mem_image.mp hA
    exact (preimage_mem_iff hf).mpr ⟨h.1, ht.2 Z hZ⟩
  · intro hx
    have h := mem_familyInter.mp hx
    apply (preimage_mem_iff hf).mpr
    refine ⟨h.1, mem_familyInter.mpr ⟨function_value_mem hf h.1, ?_⟩⟩
    intro Z hZ
    exact ((preimage_mem_iff hf).mp (h.2 _ (mem_image.mpr ⟨Z, hZ, rfl⟩))).2

/-- **Source:** Jech, Chapter 10, countable completeness in Lemma 10.2, p.127.
**Statement:** The pushforward of a countably complete filter along an internal function is countably complete.
**Proof:** Pull the countable family back and use the exact intersection identity.
**Formalization:** The actual image family is at most countable, without additional CountableChoice. -/
theorem countablyCompleteFilter_pushforward {F S T f : V}
    (hF : IsCountablyCompleteFilterOn F S) (hf : IsFunctionFrom f S T) :
    IsCountablyCompleteFilterOn (pushforwardFilter f F T) T := by
  refine ⟨hF.toIsFilterOn.pushforward hf, ?_⟩
  intro H hH hc
  apply mem_pushforwardFilter.mpr
  refine ⟨familyInter_subset T H, ?_⟩
  rw [preimage_familyInter hf]
  apply hF.countable_inter_mem
  · intro A hA
    obtain ⟨Z, hZ, rfl⟩ := mem_image.mp hA
    exact (mem_pushforwardFilter.mp (hH Z hZ)).2
  · exact atMostCountable_image hc (inverseImage f)

/-- **Source:** Jech, Chapter 10, small index carriers in Lemma 10.2, p.127.
**Statement:** A family smaller than a cardinal admits a bijective enumeration by a smaller cardinal.
**Proof:** Its injection into the cardinal makes it well-orderable; use its least ordinal cardinal representative.
**Formalization:** Strengthens the earlier smaller-ordinal enumeration by retaining cardinalhood of the index set.
**Axiom note:** No additional Choice is required. -/
theorem small_family_cardinal_enumeration {H k : V} (hk : IsCardinal k)
    (hsmall : CardinalLT H k) :
    ∃ a, IsCardinal a ∧ a ∈ˢ k ∧ ∃ f, IsBijectionFrom f a H := by
  obtain ⟨g, hg⟩ := hsmall.1
  have hH := (HasOrdinalCardinality.of_ordinal hk.ordinal).of_injection hg
  have he := cardinalOf_equinumerous hH
  have hs : CardinalLT (cardinalOf H hH) k := by
    apply cardinalLT_iff.mpr
    exact ⟨he.symm.cardinalLE.trans hsmall.1,
      fun h => (cardinalLT_iff.mp hsmall).2 (h.trans he.symm.cardinalLE)⟩
  exact ⟨cardinalOf H hH, cardinalOf_cardinal hH,
    (cardinalLT_iff_mem_of_cardinals (cardinalOf_cardinal hH) hk).mp hs, he.symm⟩

/-- **Source:** Jech, Chapter 10, size of an inverse-image family in completeness transport, pp.127,135.
**Statement:** The Replacement image of a family smaller than a cardinal is smaller than that cardinal.
**Proof:** Enumerate the original family by a smaller ordinal; the image is its actual surjective image and has least-preimage labels in that ordinal.
**Formalization:** No arbitrary choice of image preimages is made. -/
theorem cardinalSmall_image {H k : V} (hk : IsCardinal k) (hsmall : CardinalLT H k)
    (F : V → V) : CardinalLT (image F H) k := by
  obtain ⟨a, ha, e, he⟩ := small_family_ordinal_enumeration hk hsmall
  have hs : ProjectsOnto a (image F H) := by
    refine ⟨graph a (fun i => F (value e i)), graph_isFunctionOnto ?_ ?_⟩
    · intro i hi
      exact mem_image.mpr ⟨value e i, function_value_mem he.1 hi, rfl⟩
    · intro y hy
      obtain ⟨Z, hZ, rfl⟩ := mem_image.mp hy
      obtain ⟨i, hi, hei⟩ := surjection_value_surjective ⟨he.1, he.2.2⟩ hZ
      exact ⟨i, hi, congrArg F hei⟩
  have hb := hs.cardinalLE_of_ordinal (hk.ordinal.mem ha)
  exact cardinalLT_iff.mpr ⟨hb.trans (cardinalLE_of_subset (hk.ordinal.subset_of_mem ha)),
    fun h => hk.not_cardinalLE_smaller ha (h.trans hb)⟩

/-- **Source:** Jech, Chapter 10, completeness of transported measures, pp.127,135.
**Statement:** The pushforward of a kappa-complete filter is kappa-complete when kappa is a cardinal.
**Proof:** Pull a small family back, bound the size of its image, and use completeness together with the inverse-image intersection identity.
**Formalization:** Surjectivity, regularity and additional Choice are unnecessary. -/
theorem kappaCompleteFilter_pushforward {F S T f k : V} (hk : IsCardinal k)
    (hF : IsKappaCompleteFilterOn F S k) (hf : IsFunctionFrom f S T) :
    IsKappaCompleteFilterOn (pushforwardFilter f F T) T k := by
  refine ⟨hF.toIsFilterOn.pushforward hf, ?_⟩
  intro H hH hsmall
  apply mem_pushforwardFilter.mpr
  refine ⟨familyInter_subset T H, ?_⟩
  rw [preimage_familyInter hf]
  apply hF.small_inter_mem
  · intro A hA
    obtain ⟨Z, hZ, rfl⟩ := mem_image.mp hA
    exact (mem_pushforwardFilter.mp (hH Z hZ)).2
  · exact cardinalSmall_image hk hsmall (inverseImage f)

end Jech.Chapter10
