import Jech.Chapter07.UltrafilterLimits

/-!
# Compactness detected by ultrafilters

## Reusing Zorn through the ultrafilter extension theorem

An ultrafilter on a topological carrier converges to a point
when it contains every open neighborhood of that point.
Compactness guarantees such a point. The converse holds under
the Axiom of Choice: if every ultrafilter converges, every open
cover has a finite subcover.

We use the checked filter and ultrafilter development as
supporting mathematics for the named compact-product application
on page 50. Its extension theorem was itself proved from the
internal Zorn theorem. Thus the import records a proof reuse;
it does not assume Tikhonov's theorem or any compact-product
principle.

No Hausdorff hypothesis occurs. In a non-Hausdorff compact
space an ultrafilter can have several limits, which is harmless
for existence. The later product proof will state the Choice
needed to select one limit in each coordinate.

<details class="proof" markdown="1">
<summary>Proof of the ultrafilter criterion</summary>

The forward implication is the already checked compact
ultrafilter-limit theorem, with the compact subset equal to
the whole carrier. The trace of an open set on the whole
carrier is just that open set.

For the converse, suppose an open cover has no finite subcover.
The complements of its members have the finite intersection
property. To check this for an arbitrary finite subfamily of
complements, complement each member again. This recovers a
finite subfamily of the original open cover, since those
opens are carrier subsets. If the original finite intersection
were empty, the recovered opens would cover the carrier,
a contradiction.

Extend the complement family to an ultrafilter by the proved
AC-based extension theorem. By hypothesis it converges to a
point. An open member of the cover containing that point
belongs to the ultrafilter, but so does its complement.
Properness rules this out. The finite-subcover conclusion
therefore follows.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, ultrafilter proof of the named compact-product application, p.50.
**Statement:** Every ultrafilter on a compact topological carrier contains all open neighborhoods of some point.
**Proof:** Apply the checked compact-subset limit theorem and identify the whole-carrier traces with the opens themselves.
**Formalization:** Uses actual ultrafilter and open-set families and requires no Hausdorff condition or additional Choice. -/
theorem compact_ultrafilter_convergence {T X U : V} (hT : IsTopologyOn T X)
    (hc : IsCompactSet T X X) (hU : IsUltrafilterOn U X) :
    ∃ x, x ∈ˢ X ∧ ∀ O, O ∈ˢ T → x ∈ˢ O → O ∈ˢ U := by
  obtain ⟨x, hx, hlim⟩ := compact_ultrafilter_limit hc hU
  refine ⟨x, hx, ?_⟩
  intro O hO hxO
  have he : inter X O = O := by
    apply ext
    intro y
    exact ⟨fun h => (mem_inter.mp h).2,
      fun h => mem_inter.mpr ⟨hT.open_subset hO y h, h⟩⟩
  exact he ▸ hlim O hO hxO

/-- **Source:** Jech, Chapter 5, compactness criterion in the compact-product application, p.50.
**Statement:** Under AC a topological carrier is compact if each of its ultrafilters converges to a point.
**Proof:** A cover with no finite subcover gives a finitely consistent complement family,
which extends to an ultrafilter whose supposed limit contradicts properness.
**Formalization:** The complement family, finite double-complement image, and extending ultrafilter are actual sets.
**Axiom note:** AC is used only through the proved ultrafilter-extension theorem. -/
theorem compact_of_ultrafilter_convergence {T X : V} (hAC : AxiomOfChoice V)
    (hT : IsTopologyOn T X)
    (hlim : ∀ U, IsUltrafilterOn U X →
      ∃ x, x ∈ˢ X ∧ ∀ O, O ∈ˢ T → x ∈ˢ O → O ∈ˢ U) :
    IsCompactSet T X X := by
  classical
  refine ⟨Subset.refl _, ?_⟩
  intro C hCT hcover
  apply Classical.byContradiction
  intro hnofin
  let G := image (diff X) C
  have hG : HasFiniteIntersectionProperty G X := by
    refine ⟨?_, ?_⟩
    · intro A hA
      obtain ⟨O, _, rfl⟩ := mem_image.mp hA
      exact mem_power.mpr (relativeComplement_subset X O)
    · intro H hHfin hHG hempty
      let D := image (diff X) H
      have hDC : D ⊆ˢ C := by
        intro O hO
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hO
        obtain ⟨U, hU, rfl⟩ := mem_image.mp (hHG A hA)
        simpa only [relativeComplement_involution (hT.open_subset (hCT U hU))] using hU
      have hXD : X ⊆ˢ sUnion D := by
        intro x hx
        apply Classical.byContradiction
        intro hn
        have hxH : x ∈ˢ familyInter X H := by
          refine mem_familyInter.mpr ⟨hx, ?_⟩
          intro A hA
          apply Classical.byContradiction
          intro hnot
          exact hn (mem_sUnion.mpr ⟨diff X A, mem_image.mpr ⟨A, hA, rfl⟩,
            mem_diff.mpr ⟨hx, hnot⟩⟩)
        exact not_mem_empty x (hempty ▸ hxH)
      exact hnofin ⟨D, finiteSet_image hHfin (diff X), hDC, hXD⟩
  obtain ⟨U, hU, hGU⟩ := ultrafilter_of_finiteIntersectionProperty hAC hG
  obtain ⟨x, hx, hxlim⟩ := hlim U hU
  obtain ⟨O, hO, hxO⟩ := mem_sUnion.mp (hcover x hx)
  exact hU.toIsFilterOn.complement_not_mem (hxlim O (hCT O hO) hxO)
    (hGU (diff X O) (mem_image.mpr ⟨O, hO, rfl⟩))

/-- **Source:** Jech, Chapter 5, ultrafilter characterization used for Tikhonov's theorem, p.50.
**Statement:** Under AC compactness is equivalent to convergence of every ultrafilter on the carrier.
**Proof:** Combine the two proved implications.
**Formalization:** Applies also to an empty carrier and does not impose any separation axiom. -/
theorem compact_iff_ultrafilter_convergence {T X : V} (hAC : AxiomOfChoice V)
    (hT : IsTopologyOn T X) :
    IsCompactSet T X X ↔
      ∀ U, IsUltrafilterOn U X →
        ∃ x, x ∈ˢ X ∧ ∀ O, O ∈ˢ T → x ∈ˢ O → O ∈ˢ U :=
  ⟨fun hc _ hU => compact_ultrafilter_convergence hT hc hU,
    compact_of_ultrafilter_convergence hAC hT⟩

end Jech.Chapter05
