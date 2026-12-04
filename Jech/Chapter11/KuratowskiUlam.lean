import Jech.Chapter11.BaireProperty
import Jech.Chapter11.PolishProducts

/-!
# Kuratowski–Ulam for vertical sections

Consider a closed nowhere dense set in a product. For a nonempty basic
open set in the second factor, the first coordinates whose sections
contain that basic set form a closed nowhere dense set. Closedness
comes from looking at a point of the section's complement. An open
subset of the exceptional coordinates would give a nonempty open
rectangle inside the original nowhere dense set.

A countable basis and then a countable nowhere dense decomposition
give the implication from meagerness in the product to meagerness
outside an exceptional set of coordinates. Conversely, an open
approximation to a set with the Baire property must be empty if almost
all its sections are meager. Any nonempty rectangle in that
approximation would give a nonempty open section outside both
exceptional sets.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
  Jech.Chapter04 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 11, sections in Lemmas 11.12 and 11.16, pp.148–149.
**Definition:** The vertical section at a first coordinate contains second coordinates paired with it in the given set.
**Rationale:** Fixing the first coordinate turns a product subset into a subset of one factor.
**Formalization:** Separation bounds the section by the actual second carrier. -/
noncomputable def verticalSection (Y A x : V) : V := sep Y (fun y => kpair x y ∈ˢ A)

/-- **Source:** Jech, Chapter 11, vertical sections, pp.148–149.
**Statement:** Section membership is second-carrier membership and membership of the pair.
**Proof:** Unpack the bounding Separation.
**Formalization:** The formula holds for arbitrary first coordinates. -/
theorem mem_verticalSection {Y A x y : V} :
    y ∈ˢ verticalSection Y A x ↔ y ∈ˢ Y ∧ kpair x y ∈ˢ A := mem_sep

/-- **Source:** Jech, Chapter 11, vertical sections, pp.148–149.
**Statement:** Section formation preserves inclusion.
**Proof:** Enlarge the set of allowed pairs.
**Formalization:** The second-coordinate carrier remains fixed. -/
theorem verticalSection_mono {Y A B x : V} (h : A ⊆ˢ B) :
    verticalSection Y A x ⊆ˢ verticalSection Y B x :=
  fun _ hy => mem_verticalSection.mpr ⟨(mem_verticalSection.mp hy).1, h _ (mem_verticalSection.mp hy).2⟩

/-- **Source:** Jech, Chapter 11, closed sets and their sections in Lemma 11.16, p.149.
**Statement:** Each vertical section of a closed product subset is closed in the second factor.
**Proof:** An open rectangle around a pair in the complement supplies a complementary neighborhood in the section.
**Formalization:** The first coordinate belongs to the actual first carrier. -/
theorem verticalSection_closed {T X S Y A x : V} (hS : IsTopologyOn S Y)
    (hx : x ∈ˢ X) (hA : IsClosed (productTopology T X S Y) (prod X Y) A) :
    IsClosed S Y (verticalSection Y A x) := by
  refine ⟨sep_subset, hS.open_of_local ?_⟩
  intro y hy
  obtain ⟨hyY, hyC⟩ := mem_diff.mp hy
  have hpair : kpair x y ∈ˢ diff (prod X Y) A := mem_diff.mpr
    ⟨kpair_mem_prod.mpr ⟨hx, hyY⟩, fun h => hyC (mem_verticalSection.mpr ⟨hyY, h⟩)⟩
  obtain ⟨W, U, _, hU, hmem, hsub⟩ := (mem_productTopology.mp hA.2).2 _ hpair
  obtain ⟨hxW, hyU⟩ := kpair_mem_prod.mp hmem
  refine ⟨U, hU, hyU, ?_⟩
  intro z hz
  exact mem_diff.mpr ⟨hS.open_subset hU z hz, fun h =>
    (mem_diff.mp (hsub _ (kpair_mem_prod.mpr ⟨hxW, hz⟩))).2 (mem_verticalSection.mp h).2⟩

private noncomputable def obstruction (X A U : V) : V :=
  sep X (fun x => ∀ y, y ∈ˢ U → kpair x y ∈ˢ A)

private theorem obstruction_nowhereDense {T X S Y A U : V} (hT : IsTopologyOn T X)
    (hS : IsTopologyOn S Y) (hA : IsClosed (productTopology T X S Y) (prod X Y) A)
    (hNd : IsNowhereDense (productTopology T X S Y) (prod X Y) A)
    (hU : U ∈ˢ S) (hne : U ≠ empty) :
    IsNowhereDense T X (obstruction X A U) := by
  classical
  have hclosed : IsClosed T X (obstruction X A U) := by
    refine ⟨sep_subset, hT.open_of_local ?_⟩
    intro x hx
    obtain ⟨hxX, hn⟩ := mem_diff.mp hx
    have hex : ∃ y, y ∈ˢ U ∧ ¬ kpair x y ∈ˢ A := by
      apply Classical.byContradiction
      intro hc
      apply hn
      exact mem_sep.mpr ⟨hxX, fun y hy => Classical.byContradiction (fun h => hc ⟨y, hy, h⟩)⟩
    obtain ⟨y, hyU, hy⟩ := hex
    have hpair : kpair x y ∈ˢ diff (prod X Y) A :=
      mem_diff.mpr ⟨kpair_mem_prod.mpr ⟨hxX, hS.open_subset hU y hyU⟩, hy⟩
    obtain ⟨W, D, hW, _, hxy, hWD⟩ := (mem_productTopology.mp hA.2).2 _ hpair
    obtain ⟨hxW, hyD⟩ := kpair_mem_prod.mp hxy
    refine ⟨W, hW, hxW, ?_⟩
    intro z hz
    refine mem_diff.mpr ⟨hT.open_subset hW z hz, fun h => ?_⟩
    exact (mem_diff.mp (hWD _ (kpair_mem_prod.mpr ⟨hz, hyD⟩))).2 ((mem_sep.mp h).2 y hyU)
  refine ⟨hclosed.1, ?_⟩
  rw [closure_eq_of_closed hT hclosed]
  apply eq_empty
  intro x hx
  obtain ⟨W, hW, hxW, hWo⟩ := mem_topologicalInterior.mp hx
  obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hne
  have hWA : prod W U ⊆ˢ A := by
    intro p hp
    obtain ⟨z, hz, w, hw, rfl⟩ := mem_prod.mp hp
    exact (mem_sep.mp (hWo z hz)).2 w hw
  have hxi := open_subset_interior (product_rectangle_open hT hS hW hU) hWA
    (kpair x y) (kpair_mem_prod.mpr ⟨hxW, hy⟩)
  have he := hNd.2
  rw [closure_eq_of_closed (productTopology_isTopology hT hS) hA] at he
  exact not_mem_empty _ (he ▸ hxi)

/-- **Source:** Jech, Chapter 11, exceptional sections in Lemma 11.16, p.149.
**Definition:** The exceptional coordinates of a product subset are those whose vertical sections are nonmeager.
**Rationale:** This expresses the source's exceptional-set qualification.
**Formalization:** The exceptional set is separated within the first carrier. -/
noncomputable def nonmeagerSectionCoordinates (X S Y A : V) : V :=
  sep X (fun x => ¬ IsFirstCategory S Y (verticalSection Y A x))

private theorem closedNowhereDense_nonmeagerSections {T X S Y A : V}
    (hT : IsTopologyOn T X) (hS : IsTopologyOn S Y) (hSC : IsSecondCountable S Y)
    (hCC : CountableChoice V) (hA : IsClosed (productTopology T X S Y) (prod X Y) A)
    (hNd : IsNowhereDense (productTopology T X S Y) (prod X Y) A) :
    IsFirstCategory T X (nonmeagerSectionCoordinates X S Y A) := by
  classical
  obtain ⟨B, hB, hc⟩ := hSC
  let D := sep B (fun U => U ≠ empty)
  let H := image (obstruction X A) D
  have hH : AtMostCountable H :=
    atMostCountable_image (atMostCountable_subset hc (show D ⊆ˢ B from sep_subset)) _
  have hs : ∀ M, M ∈ˢ H → IsFirstCategory T X M := by
    intro M hM
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hM
    exact nowhereDense_firstCategory (obstruction_nowhereDense hT hS hA hNd
      (hB.1 _ (mem_sep.mp hU).1) (mem_sep.mp hU).2)
  apply firstCategory_subset hT (firstCategory_countable_union hT hCC hH hs)
  intro x hx
  obtain ⟨hxX, hxN⟩ := mem_sep.mp hx
  apply Classical.byContradiction
  intro hnone
  apply hxN
  apply nowhereDense_firstCategory
  have hC := verticalSection_closed hS hxX hA
  refine ⟨hC.1, ?_⟩
  rw [closure_eq_of_closed hS hC]
  apply eq_empty
  intro y hy
  obtain ⟨O, hO, hyO, hOs⟩ := mem_topologicalInterior.mp hy
  obtain ⟨U, hUB, hyU, hUO⟩ := hB.2.2 O hO y hyO
  have hU : U ∈ˢ D := mem_sep.mpr ⟨hUB, nonempty_iff_ne_empty.mp ⟨y, hyU⟩⟩
  have hxu : x ∈ˢ obstruction X A U := mem_sep.mpr
    ⟨hxX, fun z hz => (mem_verticalSection.mp (hOs z (hUO z hz))).2⟩
  exact hnone (mem_sUnion.mpr ⟨_, mem_image.mpr ⟨U, hU, rfl⟩, hxu⟩)

private theorem nowhereDense_nonmeagerSections {T X S Y A : V}
    (hT : IsTopologyOn T X) (hS : IsTopologyOn S Y) (hSC : IsSecondCountable S Y)
    (hCC : CountableChoice V) (hA : IsNowhereDense (productTopology T X S Y) (prod X Y) A) :
    IsFirstCategory T X (nonmeagerSectionCoordinates X S Y A) := by
  let P := productTopology T X S Y
  let C := topologicalClosure P (prod X Y) A
  have hp := productTopology_isTopology hT hS
  have hC : IsClosed P (prod X Y) C := hp.closure_closed A
  have hCN : IsNowhereDense P (prod X Y) C := by
    refine ⟨hC.1, ?_⟩
    rw [closure_eq_of_closed hp hC]
    exact hA.2
  apply firstCategory_subset hT (closedNowhereDense_nonmeagerSections hT hS hSC hCC hC hCN)
  intro x hx
  obtain ⟨hX, hnot⟩ := mem_sep.mp hx
  exact mem_sep.mpr ⟨hX, fun h => hnot
    (firstCategory_subset hS h (verticalSection_mono (subset_topologicalClosure hp hA.1)))⟩

/-- **Source:** Jech, Chapter 11, the forward implication of Lemma 11.16, p.149.
**Statement:** A meager product set has meager vertical sections outside a meager set of coordinates.
**Proof:** Apply the nowhere dense argument termwise to a meager decomposition and combine the exceptional sets.
**Formalization:** The exceptional sets form an actual omega-domain sequence of carrier subsets. -/
theorem firstCategory_nonmeagerSections {T X S Y A : V}
    (hT : IsTopologyOn T X) (hS : IsTopologyOn S Y) (hSC : IsSecondCountable S Y)
    (hCC : CountableChoice V) (hA : IsFirstCategory (productTopology T X S Y) (prod X Y) A) :
    IsFirstCategory T X (nonmeagerSectionCoordinates X S Y A) := by
  classical
  obtain ⟨F, hF, hNd, hFA⟩ := hA
  let G := graph (omega : V) (fun n => nonmeagerSectionCoordinates X S Y (value F n))
  have hG : IsFunctionFrom G omega (power X) :=
    graph_isFunctionFrom (fun _ _ => mem_power.mpr sep_subset)
  have hGsmall (n : V) (hn : n ∈ˢ (omega : V)) : IsFirstCategory T X (value G n) := by
    rw [value_graph_on _ _ hn]
    exact nowhereDense_nonmeagerSections hT hS hSC hCC (hNd n hn)
  apply firstCategory_subset hT (firstCategory_sequence_union hCC hG hGsmall)
  intro x hx
  obtain ⟨hxX, hnot⟩ := mem_sep.mp hx
  apply Classical.byContradiction
  intro hn
  apply hnot
  let W := graph (omega : V) (fun n => verticalSection Y (value F n) x)
  have hW : IsFunctionFrom W omega (power Y) := graph_isFunctionFrom (fun _ _ =>
    mem_power.mpr (show verticalSection Y _ x ⊆ˢ Y from sep_subset))
  have hWsmall (n : V) (hnω : n ∈ˢ (omega : V)) : IsFirstCategory S Y (value W n) := by
    rw [value_graph_on _ _ hnω]
    apply Classical.byContradiction
    intro h
    apply hn
    apply (mem_sequenceSup hG.1).mpr
    refine ⟨n, hG.2.1.symm ▸ hnω, ?_⟩
    rw [value_graph_on _ _ hnω]
    exact mem_sep.mpr ⟨hxX, h⟩
  apply firstCategory_subset hS (firstCategory_sequence_union hCC hW hWsmall)
  intro y hy
  obtain ⟨hyY, hpair⟩ := mem_verticalSection.mp hy
  obtain ⟨n, hno, hp⟩ := (mem_sequenceSup hF.1).mp (hFA ▸ hpair)
  have hnω : n ∈ˢ (omega : V) := hF.2.1 ▸ hno
  apply (mem_sequenceSup hW.1).mpr
  refine ⟨n, hW.2.1.symm ▸ hnω, ?_⟩
  rw [value_graph_on _ _ hnω]
  exact mem_verticalSection.mpr ⟨hyY, hp⟩

/-- **Source:** Jech, Chapter 11, Kuratowski–Ulam in Lemma 11.16, p.149.
**Statement:** In a product whose factors have nonmeager nonempty open sets, with a second-countable second factor,
a Baire-property set is meager exactly when its exceptional vertical-section set is meager.
**Proof:** Use the forward implication for the error in an open approximation. A nonempty open rectangle
in the approximation would retain one nonmeager section after discarding the two meager exceptional sets.
**Formalization:** The two category hypotheses concern actual open subsets, and the section exceptions are internal sets. -/
theorem kuratowskiUlam {T X S Y A : V}
    (hT : IsTopologyOn T X) (hS : IsTopologyOn S Y) (hSC : IsSecondCountable S Y)
    (hBaireX : ∀ U, U ∈ˢ T → U ≠ empty → ¬ IsFirstCategory T X U)
    (hBaireY : ∀ U, U ∈ˢ S → U ≠ empty → ¬ IsFirstCategory S Y U)
    (hCC : CountableChoice V) (hA : HasBaireProperty (productTopology T X S Y) (prod X Y) A) :
    IsFirstCategory (productTopology T X S Y) (prod X Y) A ↔
      IsFirstCategory T X (nonmeagerSectionCoordinates X S Y A) := by
  classical
  refine ⟨firstCategory_nonmeagerSections hT hS hSC hCC, ?_⟩
  rintro hbad
  obtain ⟨_, O, hO, hsmall⟩ := hA
  let C := symmDiff A O
  have hC := firstCategory_nonmeagerSections hT hS hSC hCC hsmall
  let E := binUnion (nonmeagerSectionCoordinates X S Y A) (nonmeagerSectionCoordinates X S Y C)
  have hE : IsFirstCategory T X E := firstCategory_binUnion hT hCC hbad hC
  have he : O = empty := by
    apply eq_empty
    intro p hp
    obtain ⟨W, U, hW, hU, hp, hsub⟩ := (mem_productTopology.mp hO).2 p hp
    obtain ⟨x, hx, y, hy, _⟩ := mem_prod.mp hp
    have hWne := nonempty_iff_ne_empty.mp ⟨x, hx⟩
    have hUne := nonempty_iff_ne_empty.mp ⟨y, hy⟩
    have hex : ∃ z, z ∈ˢ W ∧ ¬ z ∈ˢ E := by
      apply Classical.byContradiction
      intro h
      apply hBaireX W hW hWne (firstCategory_subset hT hE (fun z hz =>
        Classical.byContradiction (fun hn => h ⟨z, hz, hn⟩)))
    obtain ⟨z, hzW, hzE⟩ := hex
    have hzX := hT.open_subset hW z hzW
    have ha : IsFirstCategory S Y (verticalSection Y A z) :=
      Classical.byContradiction (fun h => hzE (mem_binUnion.mpr (Or.inl (mem_sep.mpr ⟨hzX, h⟩))))
    have hc : IsFirstCategory S Y (verticalSection Y C z) :=
      Classical.byContradiction (fun h => hzE (mem_binUnion.mpr (Or.inr (mem_sep.mpr ⟨hzX, h⟩))))
    apply hBaireY U hU hUne (firstCategory_subset hS (firstCategory_binUnion hS hCC ha hc) ?_)
    intro w hwU
    have hwY := hS.open_subset hU w hwU
    have hpO := hsub _ (kpair_mem_prod.mpr ⟨hzW, hwU⟩)
    by_cases hPA : kpair z w ∈ˢ A
    · exact mem_binUnion.mpr (Or.inl (mem_verticalSection.mpr ⟨hwY, hPA⟩))
    · exact mem_binUnion.mpr (Or.inr (mem_verticalSection.mpr
        ⟨hwY, mem_symmDiff.mpr (Or.inr ⟨hpO, hPA⟩)⟩))
  apply firstCategory_subset (productTopology_isTopology hT hS) hsmall
  intro p hp
  exact mem_symmDiff.mpr (Or.inl ⟨hp, fun h => not_mem_empty p (he ▸ h)⟩)

/-- **Source:** Jech, Chapter 11, the category theorem for the real line, pp.148–149.
**Statement:** A nonempty open subset of the real line is nonmeager in the real topology.
**Proof:** A Baire intersection of open complements of the proposed nowhere dense closures meets the open set,
contradicting its decomposition.
**Formalization:** The dense complements form an internal omega-domain sequence. -/
theorem real_open_nonmeager {U : V} (hU : U ∈ˢ (realTopology : V)) (hUne : U ≠ empty) :
    ¬ IsFirstCategory realTopology realSet U := by
  rintro ⟨F, hF, hnd, he⟩
  let C := fun n => diff realSet (topologicalClosure realTopology realSet (value F n))
  let G := graph omega C
  have hC (n : V) (hn : n ∈ˢ (omega : V)) :
      C n ∈ˢ realTopology ∧ IsTopologicallyDense realTopology realSet (C n) :=
    (hnd n hn).open_dense_complement_closure real_topology
  have hG : IsFunctionFrom G omega realTopology := graph_isFunctionFrom (fun n hn => (hC n hn).1)
  have hD := real_baire_category hG (fun n hn => (value_graph_on omega C hn).symm ▸ (hC n hn).2)
  obtain ⟨x, hxU, hxG⟩ := hD.2 U hU hUne
  obtain ⟨n, hn, hxF⟩ := (mem_sequenceSup hF.1).mp (he ▸ hxU)
  have hnω : n ∈ˢ (omega : V) := hF.2.1 ▸ hn
  have hxC := (mem_familyInter.mp hxG).2 (C n)
    (mem_ran.mpr ⟨n, kpair_mem_graph.mpr ⟨hnω, rfl⟩⟩)
  exact (mem_diff.mp hxC).2 (subset_topologicalClosure real_topology
    (mem_power.mp (function_value_mem hF hnω)) x hxF)

/-- **Source:** Jech, Chapter 11, Lemma 11.16, p.149.
**Statement:** A subset of the real plane with the Baire property is meager exactly when its vertical sections
are meager outside a meager subset of the real line.
**Proof:** Specialize Kuratowski–Ulam to the real product topology, using its countable basis and the Baire theorem.
**Formalization:** The plane is the Cartesian square of the actual real carrier. -/
theorem lemma_11_16 {A : V} (hCC : CountableChoice V)
    (hA : HasBaireProperty (productTopology realTopology realSet realTopology realSet)
      (prod realSet realSet) A) :
    IsFirstCategory (productTopology realTopology realSet realTopology realSet) (prod realSet realSet) A ↔
      IsFirstCategory realTopology realSet (nonmeagerSectionCoordinates realSet realTopology realSet A) :=
  kuratowskiUlam real_topology real_topology real_secondCountable
    (fun _ => real_open_nonmeager) (fun _ => real_open_nonmeager) hCC hA

end Jech.Chapter11
