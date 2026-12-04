import Jech.Chapter11.BaireProperty

/-!
# Envelopes for the Baire property

The local nonmeagerness locus of a set consists of the points where
every open neighborhood meets the set in a nonmeager set. The locus is
closed. Outside it, the original set is covered by the meager pieces
obtained from a countable basis. Adjoin the closed locus to the original
set. The resulting set has the Baire property.

A Baire-property subset of the excess cannot be nonmeager. An open
approximation to such a subset would meet the locus, but its intersection
with the original set would be confined to the meager approximation
error. This contradicts the defining neighborhood condition.

The countable basis argument gives that the part of the original set
outside the locus is meager. The printed proof has a slip in its
sentence naming that part.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
  Jech.Chapter04 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def smallOpens (T X S : V) : V :=
  sep T (fun U => IsFirstCategory T X (inter U S))

/-- **Source:** Jech, Chapter 11, the local locus in the proof of Lemma 11.17, pp.149–150.
**Definition:** The category locus consists of carrier points whose every open neighborhood meets the given set in a nonmeager set.
**Rationale:** The locus records the points where the original set cannot be discarded locally as small.
**Formalization:** It is the relative complement of the union of all open sets with a meager intersection. -/
noncomputable def categoryLocus (T X S : V) : V :=
  diff X (sUnion (smallOpens T X S))

/-- **Source:** Jech, Chapter 11, membership in the locus in Lemma 11.17, pp.149–150.
**Statement:** A carrier point belongs to the category locus exactly when no open neighborhood has a meager intersection with the set.
**Proof:** Expand the bounding Separation and the complement of its union.
**Formalization:** The condition is independent of any choice of basis. -/
theorem mem_categoryLocus {T X S x : V} :
    x ∈ˢ categoryLocus T X S ↔ x ∈ˢ X ∧ ∀ U, U ∈ˢ T → x ∈ˢ U →
      ¬ IsFirstCategory T X (inter U S) := by
  constructor
  · intro hx
    obtain ⟨hxX, hn⟩ := mem_diff.mp hx
    exact ⟨hxX, fun U hU hxU hm => hn (mem_sUnion.mpr ⟨U, mem_sep.mpr ⟨hU, hm⟩, hxU⟩)⟩
  · rintro ⟨hx, ht⟩
    apply mem_diff.mpr
    refine ⟨hx, ?_⟩
    intro h
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp h
    exact ht U (mem_sep.mp hU).1 hxU (mem_sep.mp hU).2

/-- **Source:** Jech, Chapter 11, closedness of the locus in Lemma 11.17, p.149.
**Statement:** The category locus is closed.
**Proof:** Its complement is a union of open sets.
**Formalization:** The union and its complement are actual sets in the specified topology. -/
theorem categoryLocus_closed {T X : V} (hT : IsTopologyOn T X) (S : V) :
    IsClosed T X (categoryLocus T X S) :=
  hT.closed_complement (hT.union_mem (smallOpens T X S) sep_subset)

/-- **Source:** Jech, Chapter 11, countable-basis step of Lemma 11.17, pp.149–150.
**Statement:** The part of a carrier subset outside its category locus is meager in a second-countable space.
**Proof:** Every point of that part lies in a basic neighborhood whose intersection with the original set is meager.
Only countably many basic neighborhoods occur, so their meager pieces have a meager union.
**Formalization:** The family of neighborhoods is separated within one fixed countable basis. -/
theorem diff_categoryLocus_firstCategory {T X S : V} (hT : IsTopologyOn T X)
    (hSC : IsSecondCountable T X) (hCC : CountableChoice V) (hS : S ⊆ˢ X) :
    IsFirstCategory T X (diff S (categoryLocus T X S)) := by
  classical
  obtain ⟨B, hB, hcount⟩ := hSC
  let Bsmall := sep B (fun U => IsFirstCategory T X (inter U S))
  let C := image (fun U => inter U S) Bsmall
  have hCc : AtMostCountable C := atMostCountable_image
    (atMostCountable_subset hcount (show Bsmall ⊆ˢ B from sep_subset)) _
  have hc : ∀ A, A ∈ˢ C → IsFirstCategory T X A := by
    intro A hA
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hA
    exact (mem_sep.mp hU).2
  apply firstCategory_subset hT (firstCategory_countable_union hT hCC hCc hc)
  intro x hx
  obtain ⟨hxS, hn⟩ := mem_diff.mp hx
  have hxOpen : x ∈ˢ sUnion (smallOpens T X S) :=
    Classical.byContradiction (fun h => hn (mem_diff.mpr ⟨hS x hxS, h⟩))
  obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hxOpen
  obtain ⟨W, hWB, hxW, hWU⟩ := hB.2.2 U (mem_sep.mp hU).1 x hxU
  have hWsmall : IsFirstCategory T X (inter W S) :=
    firstCategory_subset hT (mem_sep.mp hU).2 (fun y hy =>
      mem_inter.mpr ⟨hWU y (mem_inter.mp hy).1, (mem_inter.mp hy).2⟩)
  exact mem_sUnion.mpr ⟨inter W S, mem_image.mpr ⟨W, mem_sep.mpr ⟨hWB, hWsmall⟩, rfl⟩,
    mem_inter.mpr ⟨hxW, hxS⟩⟩

/-- **Source:** Jech, Chapter 11, the envelope in Lemma 11.17, pp.149–150.
**Definition:** The category envelope is the union of the original set and its local nonmeagerness locus.
**Rationale:** This includes the original set and differs from a closed set only by a meager set.
**Formalization:** The definition is canonical on the original carrier, topology, and subset. -/
noncomputable def categoryEnvelope (T X S : V) : V := binUnion S (categoryLocus T X S)

/-- **Source:** Jech, Chapter 11, Lemma 11.17, pp.149–150.
**Statement:** Every subset of a second-countable space has a Baire-property envelope containing it,
and every Baire-property subset of the excess is meager.
**Proof:** The original set outside its closed category locus is meager. In the excess, an open
approximation cannot meet the locus, since that open set meets the original set only inside the
meager approximation error. The excess subset is therefore confined to that error.
**Formalization:** The witness is the actual union with the locus. CountableChoice is used for
the countable meager union. Second countability is the only topological property needed here. -/
theorem lemma_11_17 {T X S : V} (hT : IsTopologyOn T X) (hSC : IsSecondCountable T X)
    (hCC : CountableChoice V) (hS : S ⊆ˢ X) :
    HasBaireProperty T X (categoryEnvelope T X S) ∧ S ⊆ˢ categoryEnvelope T X S ∧
      ∀ Z, HasBaireProperty T X Z → Z ⊆ˢ diff (categoryEnvelope T X S) S →
        IsFirstCategory T X Z := by
  let D := categoryLocus T X S
  have hD := categoryLocus_closed hT S
  have hE : categoryEnvelope T X S ⊆ˢ X :=
    fun x hx => (mem_binUnion.mp hx).elim (hS x) (hD.1 x)
  refine ⟨HasBaireProperty.congr hT hCC (closed_hasBaireProperty hT hD) hE ?_,
    fun _ hx => mem_binUnion.mpr (Or.inl hx), ?_⟩
  · apply firstCategory_subset hT (diff_categoryLocus_firstCategory hT hSC hCC hS)
    intro x hx
    rcases mem_symmDiff.mp hx with ⟨hA, hn⟩ | ⟨hIn, hn⟩
    · exact mem_diff.mpr ⟨(mem_binUnion.mp hA).resolve_right hn, hn⟩
    · exact (hn (mem_binUnion.mpr (Or.inr hIn))).elim
  · rintro Z ⟨_, U, hU, hsmall⟩ hZ
    have hUS : IsFirstCategory T X (inter U S) := by
      apply firstCategory_subset hT hsmall
      intro x hx
      have hm := mem_inter.mp hx
      exact mem_symmDiff.mpr (Or.inr ⟨hm.1, fun h => (mem_diff.mp (hZ x h)).2 hm.2⟩)
    apply firstCategory_subset hT hsmall
    intro x hx
    have h := mem_diff.mp (hZ x hx)
    have hxD : x ∈ˢ D := (mem_binUnion.mp h.1).resolve_left h.2
    have hxU : ¬ x ∈ˢ U := fun h => (mem_categoryLocus.mp hxD).2 U hU h hUS
    exact mem_symmDiff.mpr (Or.inl ⟨hx, hxU⟩)

/-- **Source:** Jech, Chapter 11, Lemma 11.17, pp.149–150.
**Statement:** A second-countable space admits a Baire-property envelope of every subset.
**Proof:** Use the canonical envelope of the source subset and its category locus.
**Formalization:** This existential form is convenient for bounded choice over families of subsets. -/
theorem exists_categoryEnvelope {T X S : V} (hT : IsTopologyOn T X) (hSC : IsSecondCountable T X)
    (hCC : CountableChoice V) (hS : S ⊆ˢ X) :
    ∃ A, HasBaireProperty T X A ∧ S ⊆ˢ A ∧
      ∀ Z, HasBaireProperty T X Z → Z ⊆ˢ diff A S → IsFirstCategory T X Z :=
  ⟨categoryEnvelope T X S, lemma_11_17 hT hSC hCC hS⟩

end Jech.Chapter11
