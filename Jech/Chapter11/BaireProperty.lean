import Jech.Chapter07.MeagerIdeals
import Jech.Chapter04.CantorBendixson

/-!
# The Baire property

A subset has the Baire property when it agrees with an open set away
from a meager set. Closed sets agree with their interiors in this
sense, since the part of a closed set outside its interior is nowhere
dense. This supplies the open approximation for a complement.

For a countable union, choose one open approximation to each input
using Countable Choice. The symmetric difference of the two unions
lies in the union of the individual symmetric differences. Meager
sets therefore remain negligible in the resulting countable union.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
  Jech.Chapter04 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 11, Definition 11.14, p.148.
**Definition:** A carrier subset has the Baire property if its symmetric difference with an open set is meager.
**Rationale:** The open set describes the subset up to a set of first category.
**Formalization:** The ambient carrier is explicit and the meager witness is a countable internal decomposition. -/
def HasBaireProperty (T X A : V) : Prop :=
  A ⊆ˢ X ∧ ∃ U, U ∈ˢ T ∧ IsFirstCategory T X (symmDiff A U)

/-- **Source:** Jech, Chapter 11, the family in Lemma 11.15, p.149.
**Definition:** Collect all subsets having the Baire property.
**Rationale:** Complement and union act on this family.
**Formalization:** Separation bounds the family by the internal power set. -/
noncomputable def bairePropertySets (T X : V) : V :=
  sep (power X) (HasBaireProperty T X)

/-- **Source:** Jech, Chapter 11, Definition 11.14, p.148.
**Statement:** Membership in the Baire-property family is equivalent to the Baire property.
**Proof:** The predicate already includes the ambient carrier bound.
**Formalization:** This removes the repeated power-set test. -/
theorem mem_bairePropertySets {T X A : V} :
    A ∈ˢ bairePropertySets T X ↔ HasBaireProperty T X A :=
  ⟨fun h => (mem_sep.mp h).2, fun h => mem_sep.mpr ⟨mem_power.mpr h.1, h⟩⟩

/-- **Source:** Jech, Chapter 11, meager sets as a sigma-ideal, p.148.
**Statement:** The binary union of two meager sets is meager.
**Proof:** Apply countable-union closure to the pair of sets.
**Formalization:** The family of two terms is the internal union of their singletons. -/
theorem firstCategory_binUnion {T X A B : V} (hT : IsTopologyOn T X)
    (hCC : CountableChoice V) (hA : IsFirstCategory T X A) (hB : IsFirstCategory T X B) :
    IsFirstCategory T X (binUnion A B) := by
  have hc := atMostCountable_binUnion (Or.inl (finiteSet_singleton A))
    (Or.inl (finiteSet_singleton B))
  have hm : ∀ C, C ∈ˢ binUnion (sing A) (sing B) → IsFirstCategory T X C := by
    intro C hC
    rcases mem_binUnion.mp hC with h | h
    · exact (mem_sing.mp h).symm ▸ hA
    · exact (mem_sing.mp h).symm ▸ hB
  apply firstCategory_subset hT (firstCategory_countable_union hT hCC hc hm)
  intro x hx
  rcases mem_binUnion.mp hx with h | h
  · exact mem_sUnion.mpr ⟨A, mem_binUnion.mpr (Or.inl (mem_sing.mpr rfl)), h⟩
  · exact mem_sUnion.mpr ⟨B, mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)), h⟩

private theorem symmDiff_triangle (A B C : V) :
    symmDiff A C ⊆ˢ binUnion (symmDiff A B) (symmDiff B C) := by
  classical
  intro x hx
  rcases mem_symmDiff.mp hx with ⟨ha, hc⟩ | ⟨hc, ha⟩
  · by_cases hb : x ∈ˢ B
    · exact mem_binUnion.mpr (Or.inr (mem_symmDiff.mpr (Or.inl ⟨hb, hc⟩)))
    · exact mem_binUnion.mpr (Or.inl (mem_symmDiff.mpr (Or.inl ⟨ha, hb⟩)))
  · by_cases hb : x ∈ˢ B
    · exact mem_binUnion.mpr (Or.inl (mem_symmDiff.mpr (Or.inr ⟨hb, ha⟩)))
    · exact mem_binUnion.mpr (Or.inr (mem_symmDiff.mpr (Or.inr ⟨hc, hb⟩)))

/-- **Source:** Jech, Chapter 11, open and meager sets, pp.148–149.
**Statement:** Every open set has the Baire property.
**Proof:** Use itself as the open approximation.
**Formalization:** Its symmetric difference with itself is the empty set. -/
theorem open_hasBaireProperty {T X U : V} (hT : IsTopologyOn T X) (hU : U ∈ˢ T) :
    HasBaireProperty T X U := by
  refine ⟨hT.open_subset hU, U, hU, ?_⟩
  apply firstCategory_subset hT (firstCategory_empty hT)
  intro x hx
  rcases mem_symmDiff.mp hx with ⟨ha, hn⟩ | ⟨ha, hn⟩
  · exact False.elim (hn ha)
  · exact False.elim (hn ha)

/-- **Source:** Jech, Chapter 11, meager sets and the Baire property, p.149.
**Statement:** Every meager set has the Baire property.
**Proof:** Use the empty open set as the approximation.
**Formalization:** The exact meager decomposition supplies the carrier bound. -/
theorem firstCategory_hasBaireProperty {T X A : V} (hT : IsTopologyOn T X)
    (hA : IsFirstCategory T X A) : HasBaireProperty T X A := by
  refine ⟨firstCategory_subset_carrier hA, empty, hT.empty_mem, ?_⟩
  apply firstCategory_subset hT hA
  intro x hx
  exact (mem_symmDiff.mp hx).elim And.left (fun h => (not_mem_empty x h.1).elim)

/-- **Source:** Jech, Chapter 11, the nowhere dense boundary of open and closed sets, p.149.
**Statement:** The part of a closed set outside its interior is nowhere dense.
**Proof:** It is closed, and every open subset of it would lie in the interior of the original set.
**Formalization:** Both closure and interior are the internal topological operations. -/
theorem closed_diff_interior_nowhereDense {T X C : V} (hT : IsTopologyOn T X)
    (hC : IsClosed T X C) : IsNowhereDense T X (diff C (topologicalInterior T C)) := by
  let U := topologicalInterior T C
  have hU : U ∈ˢ T := hT.interior_open C
  have he : diff C U = inter C (diff X U) := by
    apply ext
    intro x
    rw [mem_diff, mem_inter, mem_diff]
    exact ⟨fun h => ⟨h.1, hC.1 x h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hclosed : IsClosed T X (diff C U) :=
    he.symm ▸ hT.closed_inter hC (hT.closed_complement hU)
  refine ⟨hclosed.1, ?_⟩
  rw [closure_eq_of_closed hT hclosed]
  apply eq_empty
  intro x hx
  have hx' := topologicalInterior_subset T (diff C U) x hx
  have hsub : topologicalInterior T (diff C U) ⊆ˢ U :=
    open_subset_interior (hT.interior_open _) (fun y hy =>
      (mem_diff.mp (topologicalInterior_subset T (diff C U) y hy)).1)
  exact (mem_diff.mp hx').2 (hsub x hx)

/-- **Source:** Jech, Chapter 11, nowhere dense and meager sets, p.148.
**Statement:** A nowhere dense set is meager.
**Proof:** Use the constant sequence of the same set.
**Formalization:** The sequence domain is the actual internal natural-number set. -/
theorem nowhereDense_firstCategory {T X C : V} (hC : IsNowhereDense T X C) :
    IsFirstCategory T X C := by
  let F := graph (omega : V) (fun _ => C)
  have hF : IsFunctionFrom F omega (power X) :=
    graph_isFunctionFrom (fun _ _ => mem_power.mpr hC.1)
  refine ⟨F, hF, ?_, ?_⟩
  · intro n hn
    rwa [value_graph_on _ _ hn]
  · apply ext
    intro x
    constructor
    · intro hx
      exact (mem_sequenceSup hF.1).mpr ⟨empty, hF.2.1.symm ▸ empty_mem_omega,
        (value_graph_on (omega : V) (fun _ => C) empty_mem_omega).symm ▸ hx⟩
    · intro hx
      obtain ⟨n, hn, hx⟩ := (mem_sequenceSup hF.1).mp hx
      rwa [value_graph_on _ _ (hF.2.1 ▸ hn)] at hx

/-- **Source:** Jech, Chapter 11, closed sets and the Baire property, p.149.
**Statement:** Every closed set has the Baire property.
**Proof:** Its difference from its interior is nowhere dense.
**Formalization:** The approximation is the actual interior rather than a separately chosen set. -/
theorem closed_hasBaireProperty {T X C : V} (hT : IsTopologyOn T X)
    (hC : IsClosed T X C) : HasBaireProperty T X C := by
  refine ⟨hC.1, topologicalInterior T C, hT.interior_open C, ?_⟩
  apply firstCategory_subset hT (nowhereDense_firstCategory (closed_diff_interior_nowhereDense hT hC))
  intro x hx
  rcases mem_symmDiff.mp hx with h | h
  · exact mem_diff.mpr h
  · exact (h.2 (topologicalInterior_subset T C x h.1)).elim

/-- **Source:** Jech, Chapter 11, Baire approximation modulo meager sets, p.149.
**Statement:** Changing a Baire-property set by a meager symmetric difference preserves the Baire property.
**Proof:** Both contributions to the new approximation error lie in a meager union.
**Formalization:** The original open approximation remains a witness. -/
theorem HasBaireProperty.congr {T X A B : V} (hT : IsTopologyOn T X)
    (hCC : CountableChoice V) (hA : HasBaireProperty T X A) (hB : B ⊆ˢ X)
    (hBA : IsFirstCategory T X (symmDiff B A)) : HasBaireProperty T X B := by
  obtain ⟨_, U, hU, hAU⟩ := hA
  exact ⟨hB, U, hU, firstCategory_subset hT (firstCategory_binUnion hT hCC hBA hAU)
    (symmDiff_triangle B A U)⟩

private theorem baireProperty_complement {T X A : V} (hT : IsTopologyOn T X)
    (hCC : CountableChoice V) (hA : HasBaireProperty T X A) :
    HasBaireProperty T X (diff X A) := by
  classical
  obtain ⟨hAs, U, hU, hAU⟩ := hA
  apply HasBaireProperty.congr hT hCC (closed_hasBaireProperty hT (hT.closed_complement hU))
    (relativeComplement_subset X A)
  apply firstCategory_subset hT hAU
  intro x hx
  rcases mem_symmDiff.mp hx with ⟨hx, hn⟩ | ⟨hx, hn⟩
  · obtain ⟨hxX, hxA⟩ := mem_diff.mp hx
    have hxU : x ∈ˢ U := Classical.byContradiction (fun h => hn (mem_diff.mpr ⟨hxX, h⟩))
    exact mem_symmDiff.mpr (Or.inr ⟨hxU, hxA⟩)
  · obtain ⟨hxX, hxU⟩ := mem_diff.mp hx
    have hxA : x ∈ˢ A := Classical.byContradiction (fun h => hn (mem_diff.mpr ⟨hxX, h⟩))
    exact mem_symmDiff.mpr (Or.inl ⟨hxA, hxU⟩)

private theorem mem_omegaUnion {F B x : V} (hF : IsFunctionFrom F omega B) :
    x ∈ˢ sUnion (ran F) ↔ ∃ n, n ∈ˢ (omega : V) ∧ x ∈ˢ value F n := by
  simpa only [hF.2.1, sequenceSup] using (mem_sequenceSup hF.1 (z := x))

private theorem baireProperty_sequence_union {T X F : V} (hT : IsTopologyOn T X)
    (hCC : CountableChoice V) (hF : IsFunctionFrom F omega (bairePropertySets T X)) :
    HasBaireProperty T X (sUnion (ran F)) := by
  obtain ⟨G, hG, hsmall⟩ := hCC.select T
    (fun n U => IsFirstCategory T X (symmDiff (value F n) U)) (by
      intro n hn
      exact (mem_bairePropertySets.mp (function_value_mem hF hn)).2)
  let H := graph (omega : V) (fun n => symmDiff (value F n) (value G n))
  have hH : IsFunctionFrom H omega (power X) :=
    graph_isFunctionFrom (fun n hn => mem_power.mpr (firstCategory_subset_carrier (hsmall n hn)))
  have hHmeager := firstCategory_sequence_union hCC hH (by
    intro n hn
    rw [value_graph_on _ _ hn]
    exact hsmall n hn)
  refine ⟨?_, sUnion (ran G), hT.union_mem (ran G) hG.2.2, ?_⟩
  · intro x hx
    obtain ⟨n, hn, hx⟩ := (mem_omegaUnion hF).mp hx
    exact (mem_bairePropertySets.mp (function_value_mem hF hn)).1 x hx
  · apply firstCategory_subset hT hHmeager
    intro x hx
    rcases mem_symmDiff.mp hx with ⟨hx, hn⟩ | ⟨hx, hn⟩
    · obtain ⟨n, hno, hxn⟩ := (mem_omegaUnion hF).mp hx
      apply (mem_omegaUnion hH).mpr
      refine ⟨n, hno, ?_⟩
      rw [value_graph_on _ _ hno]
      exact mem_symmDiff.mpr (Or.inl ⟨hxn, fun h => hn ((mem_omegaUnion hG).mpr ⟨n, hno, h⟩)⟩)
    · obtain ⟨n, hno, hxn⟩ := (mem_omegaUnion hG).mp hx
      apply (mem_omegaUnion hH).mpr
      refine ⟨n, hno, ?_⟩
      rw [value_graph_on _ _ hno]
      exact mem_symmDiff.mpr (Or.inr ⟨hxn, fun h => hn ((mem_omegaUnion hF).mpr ⟨n, hno, h⟩)⟩)

private theorem baireProperty_binUnion {T X A B : V} (hT : IsTopologyOn T X)
    (hCC : CountableChoice V) (hA : HasBaireProperty T X A) (hB : HasBaireProperty T X B) :
    HasBaireProperty T X (binUnion A B) := by
  obtain ⟨hAs, U, hU, hAU⟩ := hA
  obtain ⟨hBs, W, hW, hBW⟩ := hB
  refine ⟨fun x hx => (mem_binUnion.mp hx).elim (hAs x) (hBs x),
    binUnion U W, hT.binUnion_mem hU hW, ?_⟩
  apply firstCategory_subset hT (firstCategory_binUnion hT hCC hAU hBW)
  intro x hx
  rcases mem_symmDiff.mp hx with ⟨hx, hn⟩ | ⟨hx, hn⟩
  · rcases mem_binUnion.mp hx with h | h
    · exact mem_binUnion.mpr (Or.inl (mem_symmDiff.mpr (Or.inl
        ⟨h, fun h => hn (mem_binUnion.mpr (Or.inl h))⟩)))
    · exact mem_binUnion.mpr (Or.inr (mem_symmDiff.mpr (Or.inl
        ⟨h, fun h => hn (mem_binUnion.mpr (Or.inr h))⟩)))
  · rcases mem_binUnion.mp hx with h | h
    · exact mem_binUnion.mpr (Or.inl (mem_symmDiff.mpr (Or.inr
        ⟨h, fun h => hn (mem_binUnion.mpr (Or.inl h))⟩)))
    · exact mem_binUnion.mpr (Or.inr (mem_symmDiff.mpr (Or.inr
        ⟨h, fun h => hn (mem_binUnion.mpr (Or.inr h))⟩)))

/-- **Source:** Jech, Chapter 11, Lemma 11.15, p.149.
**Statement:** The subsets with the Baire property form a sigma-algebra and contain every Borel subset.
**Proof:** Closed sets differ from their interiors by a nowhere dense set, giving complement closure.
For countable unions take the union of the open approximations. Borel containment is sigma-algebra minimality.
**Formalization:** The ambient space can be any topology. CountableChoice supplies the simultaneous open and meager approximations. -/
theorem lemma_11_15 {T X : V} (hT : IsTopologyOn T X) (hCC : CountableChoice V) :
    IsSigmaAlgebra (bairePropertySets T X) X ∧ borelSets T X ⊆ˢ bairePropertySets T X := by
  have h : IsSigmaAlgebra (bairePropertySets T X) X := {
    subsets := sep_subset
    whole_mem := mem_bairePropertySets.mpr (open_hasBaireProperty hT hT.whole_mem)
    union_mem hA hB := mem_bairePropertySets.mpr
      (baireProperty_binUnion hT hCC (mem_bairePropertySets.mp hA) (mem_bairePropertySets.mp hB))
    complement_mem hA := mem_bairePropertySets.mpr
      (baireProperty_complement hT hCC (mem_bairePropertySets.mp hA))
    countable_union_mem _ hF := mem_bairePropertySets.mpr (baireProperty_sequence_union hT hCC hF) }
  exact ⟨h, borel_minimal h (fun _ hU => mem_bairePropertySets.mpr (open_hasBaireProperty hT hU))⟩

end Jech.Chapter11
