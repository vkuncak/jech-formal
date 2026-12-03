import Jech.Chapter09.AlmostDisjoint

/-!
# Delta systems and their common root

## Definition 9.17

A family of finite sets is a **delta system** when all distinct
pairs have the same intersection. This fixed intersection is its
**root**. Thus the members look like a common core with disjoint
remainders attached to it:

$$X\cap Y=R\qquad(X,Y\in Z,\ X\ne Y).$$

The root is finite because it is contained in either member of
any distinct pair. For an empty or singleton family the
pairwise condition is vacuous; the definition still asks for
a finite root, and the empty set is available. Pairwise
disjoint families are the special case with empty root.

The later generalized delta lemma concerns sets of size below
an infinite cardinal, so its common root need not be finite.
We therefore first name the common-intersection property on
its own and then add finiteness for Definition 9.17. This
keeps the finite theorem and its cardinal generalization
mathematically distinct.

## Relabelling preserves common intersections

An injection of the point carrier preserves intersections of
its subsets. Therefore it transports a delta system to another
delta system, with the image of the root as root. Conversely,
a common root in an image family pulls back to the inverse
image of that root inside the original point carrier.

These facts justify reducing the later construction to subsets
of an ordinal. The reduction retains actual internal families
and bijections; after the ordinal construction, the selected
subfamily is pulled back to members of the original family.

<details class="proof" markdown="1">
<summary>Proof of the relabelling laws</summary>

If a point belongs to both images, injectivity identifies its
two preimages, placing that preimage in the original
intersection. The reverse inclusion follows directly from
membership in both sets. Thus direct image commutes with
intersection on subsets of the injection's domain.

For the converse, a carrier point belongs to the pulled-back
root exactly when its image belongs to the common image
intersection. Injectivity then places that point in each of
the two original sets. Selecting a subfamily after relabelling
is also reversible: separate out precisely those original
members whose images were selected. The same family-image
map is a bijection onto the selected image family.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, Definition 9.17 and Theorem 9.19, pp.117–118.
**Definition:** A family has root R when every two distinct members intersect in exactly R.
**Rationale:** This property applies both to finite delta systems and to the later small-cardinal generalization.
**Formalization:** The family, its root, and all intersections are actual internal sets. -/
def HasDeltaRoot (Z R : V) : Prop :=
  ∀ X, X ∈ˢ Z → ∀ Y, Y ∈ˢ Z → X ≠ Y → inter X Y = R

/-- **Source:** Jech, Chapter 9, Definition 9.17, p.117.
**Definition:** A delta system is a family of finite sets having a finite common pairwise-intersection root.
**Rationale:** The finite-root clause gives the intended definition even for empty and singleton families.
**Formalization:** Uses the existing graph-based internal notion of finiteness. -/
def IsDeltaSystem (Z : V) : Prop :=
  (∀ X, X ∈ˢ Z → FiniteSet X) ∧ ∃ R, FiniteSet R ∧ HasDeltaRoot Z R

/-- **Source:** Jech, Chapter 9, passing to subfamilies of a delta system, pp.117–118.
**Statement:** Any subfamily retains a given common intersection root.
**Proof:** Its distinct pairs are already distinct pairs in the original family.
**Formalization:** The root is unchanged, including for empty subfamilies. -/
theorem HasDeltaRoot.mono {Z W R : V} (hZ : HasDeltaRoot Z R) (hW : W ⊆ˢ Z) :
    HasDeltaRoot W R := fun X hX Y hY hne => hZ X (hW X hX) Y (hW Y hY) hne

/-- **Source:** Jech, Chapter 9, the disjoint case in the proof of Theorem 9.18, p.118.
**Statement:** A family has empty common root exactly when it is pairwise disjoint.
**Proof:** An intersection is empty precisely when no point belongs to both sets.
**Formalization:** Connects the new root predicate to the Chapter 1 disjoint-family predicate. -/
theorem deltaRoot_empty_iff {Z : V} : HasDeltaRoot Z empty ↔ PairwiseDisjoint Z := by
  constructor
  · intro h X Y hX hY hne x hx hy
    exact not_mem_empty x (h X hX Y hY hne ▸ mem_inter.mpr ⟨hx, hy⟩)
  · intro h X hX Y hY hne
    apply eq_empty
    intro x hx
    exact h X Y hX hY hne x (mem_inter.mp hx).1 (mem_inter.mp hx).2

/-- **Source:** Jech, Chapter 9, finiteness of the root in Definition 9.17, p.117.
**Statement:** The root of a family with a distinct pair and a finite member is finite.
**Proof:** Rewrite the root as that pair's intersection and use subset closure of finiteness.
**Formalization:** The distinct-pair hypothesis avoids inferring a root bound from a vacuous condition. -/
theorem HasDeltaRoot.finite_of_pair {Z R X Y : V} (hZ : HasDeltaRoot Z R)
    (hX : X ∈ˢ Z) (hY : Y ∈ˢ Z) (hne : X ≠ Y) (hfin : FiniteSet X) : FiniteSet R := by
  rw [← hZ X hX Y hY hne]
  exact finiteSet_subset hfin (inter_subset_left X Y)

/-- **Source:** Jech, Chapter 9, relabelling in the delta lemmas, p.118.
**Statement:** Direct image under a point injection sends a common-root family to a family with the image root.
**Proof:** Injectivity preserves intersections, and distinct image members come from distinct original members.
**Formalization:** Both the transported family and its root are actual Replacement images. -/
theorem deltaRoot_image {e U A Z R : V} (he : IsInjectionFrom e U A)
    (hZ : Z ⊆ˢ power U) (hroot : HasDeltaRoot Z R) :
    HasDeltaRoot (image (fun X => image (value e) X) Z) (image (value e) R) := by
  intro X hX Y hY hne
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hX
  obtain ⟨C, hC, rfl⟩ := mem_image.mp hY
  rw [image_inter_of_injection he (mem_power.mp (hZ B hB)) (mem_power.mp (hZ C hC))]
  exact congrArg (image (value e)) (hroot B hB C hC
    (fun hBC => hne (congrArg (image (value e)) hBC)))

/-- **Source:** Jech, Chapter 9, pulling the ordinal construction back in the delta lemmas, p.118.
**Statement:** A common root for an injectively relabelled family pulls back to the inverse-image root inside the original point carrier.
**Proof:** Image intersections identify membership in the root; injectivity recovers the original point from its two image preimages.
**Formalization:** The pulled-back root is an actual Separation subset of the original carrier. -/
theorem deltaRoot_of_image {e U A Z R : V} (he : IsInjectionFrom e U A)
    (hZ : Z ⊆ˢ power U)
    (hroot : HasDeltaRoot (image (fun X => image (value e) X) Z) R) :
    HasDeltaRoot Z (sep U (fun x => value e x ∈ˢ R)) := by
  intro X hX Y hY hne
  have hXU := mem_power.mp (hZ X hX)
  have hYU := mem_power.mp (hZ Y hY)
  have hneImage : image (value e) X ≠ image (value e) Y :=
    fun heq => hne (image_injective_on_subsets he hXU hYU heq)
  have hXY := hroot _ (mem_image.mpr ⟨X, hX, rfl⟩) _
    (mem_image.mpr ⟨Y, hY, rfl⟩) hneImage
  apply ext
  intro x
  constructor
  · intro hx
    have hx' := mem_inter.mp hx
    refine mem_sep.mpr ⟨hXU x hx'.1, ?_⟩
    exact hXY ▸ mem_inter.mpr ⟨mem_image.mpr ⟨x, hx'.1, rfl⟩,
      mem_image.mpr ⟨x, hx'.2, rfl⟩⟩
  · intro hx
    have hx' := mem_sep.mp hx
    have himages := mem_inter.mp (hXY.symm ▸ hx'.2)
    obtain ⟨y, hy, hxy⟩ := mem_image.mp himages.1
    obtain ⟨z, hz, hxz⟩ := mem_image.mp himages.2
    exact mem_inter.mpr ⟨(he.value_injective hx'.1 (hXU y hy) hxy).symm ▸ hy,
      (he.value_injective hx'.1 (hYU z hz) hxz).symm ▸ hz⟩

/-- **Source:** Jech, Chapter 9, transferring a selected subfamily back through relabelling in Theorems 9.18–9.19, p.118.
**Statement:** Any subfamily of an injectively transported family is the exact transported image of an equinumerous original subfamily.
**Proof:** Separate original members whose images were selected, then use injectivity of the family-image map and its exact range.
**Formalization:** Returns the actual pulled-back family, its original-family inclusion, the exact image identity, and an internal bijection witness. -/
theorem injective_subfamily_pullback {e U A W Z : V} (he : IsInjectionFrom e U A)
    (hW : W ⊆ˢ power U) (hZ : Z ⊆ˢ image (fun X => image (value e) X) W) :
    ∃ G, G ⊆ˢ W ∧ image (fun X => image (value e) X) G = Z ∧ EquinumerousSets G Z := by
  let G := sep W (fun X => image (value e) X ∈ˢ Z)
  have hGW : G ⊆ˢ W := sep_subset
  have himage : image (fun X => image (value e) X) G = Z := by
    apply ext
    intro X
    constructor
    · intro hX
      obtain ⟨Y, hY, rfl⟩ := mem_image.mp hX
      exact (mem_sep.mp hY).2
    · intro hX
      obtain ⟨Y, hY, heq⟩ := mem_image.mp (hZ X hX)
      exact mem_image.mpr ⟨Y, mem_sep.mpr ⟨hY, heq ▸ hX⟩, heq⟩
  exact ⟨G, hGW, himage, himage ▸ subsetFamily_image_equinumerous he (Subset.trans hGW hW)⟩

end Jech.Chapter09
