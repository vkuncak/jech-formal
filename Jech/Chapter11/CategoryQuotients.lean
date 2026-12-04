import Jech.Chapter11.SetSubalgebraQuotients
import Jech.Chapter11.BaireProperty
import Jech.Chapter07.BorelBooleanIdeals
import Jech.Chapter07.SetIdealQuotients
import Jech.Chapter07.BooleanDenseSubsets
import Jech.Chapter07.BooleanAntichains

/-!
# The category quotient

Every set with the Baire property agrees with a Borel set modulo a
meager error, since its open approximation is already Borel.
Intersecting its equivalence class with the Borel family gives the
class in the Borel quotient. This correspondence is a Boolean
isomorphism between the two actual class carriers.

The classes of a countable basis form a dense subset of the quotient.
A positive class has a nonempty open representative modulo meager
sets. In a Baire space any nonempty basic open subset of that
representative has positive class.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
  Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private noncomputable abbrev qClass (X F I a : V) :=
  booleanIdealClass F (inter F I) binUnion inter (diff X) a

private noncomputable abbrev qJoin (X F I : V) :=
  booleanIdealJoin F (inter F I) binUnion inter (diff X)

private noncomputable abbrev qMeet (X F I : V) :=
  booleanIdealMeet F (inter F I) binUnion inter (diff X)

private noncomputable abbrev qNeg (X F I : V) :=
  booleanIdealNeg F (inter F I) binUnion inter (diff X)

/-- **Source:** Jech, Chapter 11, the category quotient after Lemma 11.15, p.149.
**Definition:** The quotient of a carrier algebra identifies members whose symmetric difference is meager.
**Rationale:** Category-small changes become equality in the quotient.
**Formalization:** The carrier consists of genuine equivalence classes restricted to the original algebra. -/
noncomputable def categoryQuotient (T X F : V) : V :=
  booleanIdealQuotient F (inter F (meagerFamily T X)) binUnion inter (diff X)

/-- **Source:** Jech, Chapter 11, the category algebra, p.149.
**Statement:** A set algebra on a nonmeager space has a Boolean quotient modulo its meager members.
**Proof:** Restrict the meager ideal to the set algebra and form its checked ideal quotient.
**Formalization:** The operations are the induced operations on the actual quotient classes. -/
theorem categoryQuotient_isBoolean {T X F : V} (hI : IsIdealOn (meagerFamily T X) X)
    (hF : IsSetAlgebra F X) :
    IsBooleanAlgebraOn (categoryQuotient T X F)
      (qClass X F (meagerFamily T X) empty) (qClass X F (meagerFamily T X) X)
      (qJoin X F (meagerFamily T X)) (qMeet X F (meagerFamily T X)) (qNeg X F (meagerFamily T X)) :=
  (hI.restrict_boolean hF).quotientAlgebra

private theorem class_eq_of_meager {T X F a b : V} (hI : IsIdealOn (meagerFamily T X) X)
    (hF : IsSetAlgebra F X) (ha : a ∈ˢ F) (hb : b ∈ˢ F)
    (h : IsFirstCategory T X (symmDiff a b)) :
    qClass X F (meagerFamily T X) a = qClass X F (meagerFamily T X) b := by
  apply ((hI.restrict_boolean hF).class_eq_iff ha hb).mpr
  refine mem_inter.mpr ⟨(setAlgebra_isBoolean hF hI.carrier_ne_empty).symmetricDifference_closed ha hb, ?_⟩
  unfold booleanSymmetricDifference
  rw [booleanDifference_set (hF.member_subset ha), booleanDifference_set (hF.member_subset hb)]
  exact mem_meagerFamily.mpr h

/-- **Source:** Jech, Chapter 11, equality of the Borel and Baire-property quotients, p.149.
**Statement:** The actual Baire-property and Borel category quotients are canonically Boolean isomorphic.
**Proof:** Each Baire-property class has an open representative. Intersect the class with the Borel algebra.
This remembers the representative's Borel class, is bijective, and preserves all operations on these representatives.
**Formalization:** The comparison is a graph between the two independently formed class carriers. -/
theorem categoryQuotients_isomorphic {T X : V} (hT : IsTopologyOn T X) (hCC : CountableChoice V)
    (hX : ¬ IsFirstCategory T X X) :
    let hI := (meagerFamily_countablyComplete hT hCC hX).toIsIdealOn
    ∃ f, IsBooleanIsomorphism
      (categoryQuotient_isBoolean hI (lemma_11_15 hT hCC).1.toIsSetAlgebra)
      (categoryQuotient_isBoolean hI (borel_isSigmaAlgebra T X).toIsSetAlgebra) f := by
  dsimp only
  let I := meagerFamily T X
  let F := borelSets T X
  let G := bairePropertySets T X
  have hI : IsIdealOn I X := (meagerFamily_countablyComplete hT hCC hX).toIsIdealOn
  have hF : IsSetAlgebra F X := (borel_isSigmaAlgebra T X).toIsSetAlgebra
  have hG : IsSetAlgebra G X := (lemma_11_15 hT hCC).1.toIsSetAlgebra
  have hFG : F ⊆ˢ G := (lemma_11_15 hT hCC).2
  refine ⟨setSubalgebraQuotientRestriction X F G I,
    setSubalgebraQuotientRestriction_isomorphic hI hF hG hFG ?_⟩
  intro Z hZ
  obtain ⟨_, U, hU, hm⟩ := mem_bairePropertySets.mp hZ
  exact ⟨U, open_isBorel hT hU, mem_meagerFamily.mpr hm⟩


private theorem category_class_le_iff {T X F a b : V} (hI : IsIdealOn (meagerFamily T X) X)
    (hF : IsSetAlgebra F X) (ha : a ∈ˢ F) (hb : b ∈ˢ F) :
    BooleanLE (qClass X F (meagerFamily T X) empty) (qMeet X F (meagerFamily T X))
      (qNeg X F (meagerFamily T X)) (qClass X F (meagerFamily T X) a)
      (qClass X F (meagerFamily T X) b) ↔ IsFirstCategory T X (diff a b) := by
  have h := (hI.restrict_boolean hF).quotient_le_iff ha hb
  rw [booleanDifference_set (hF.member_subset ha)] at h
  have hd : diff a b ∈ˢ F := by
    rw [← booleanDifference_set (hF.member_subset ha)]
    exact (setAlgebra_isBoolean hF hI.carrier_ne_empty).difference_closed ha hb
  exact h.trans ⟨fun hm => mem_meagerFamily.mp (mem_inter.mp hm).2,
    fun hm => mem_inter.mpr ⟨hd, mem_meagerFamily.mpr hm⟩⟩

private theorem open_rep_borelClass {T X a : V} (hT : IsTopologyOn T X) (hCC : CountableChoice V)
    (hI : IsIdealOn (meagerFamily T X) X) (ha : IsBorel T X a) :
    ∃ U, U ∈ˢ T ∧ qClass X (borelSets T X) (meagerFamily T X) a =
      qClass X (borelSets T X) (meagerFamily T X) U := by
  obtain ⟨_, U, hU, hsmall⟩ := mem_bairePropertySets.mp ((lemma_11_15 hT hCC).2 a ha)
  exact ⟨U, hU, class_eq_of_meager hI (borel_isSigmaAlgebra T X).toIsSetAlgebra
    ha (open_isBorel hT hU) hsmall⟩

private theorem category_class_le_of_subset {T X F a b : V} (hT : IsTopologyOn T X)
    (hI : IsIdealOn (meagerFamily T X) X) (hF : IsSetAlgebra F X)
    (ha : a ∈ˢ F) (hb : b ∈ˢ F) (hab : a ⊆ˢ b) :
    BooleanLE (qClass X F (meagerFamily T X) empty) (qMeet X F (meagerFamily T X))
      (qNeg X F (meagerFamily T X)) (qClass X F (meagerFamily T X) a)
      (qClass X F (meagerFamily T X) b) := by
  apply (category_class_le_iff hI hF ha hb).mpr
  apply firstCategory_subset hT (firstCategory_empty hT)
  intro x hx
  exact ((mem_diff.mp hx).2 (hab x (mem_diff.mp hx).1)).elim

/-- **Source:** Jech, Chapter 11, the dense family of category classes, p.149.
**Statement:** The Borel category quotient of a nonmeager second-countable space has an at most countable dense subset.
**Proof:** Represent a positive class by an open set. If every basic open subset of it were meager,
their countable union would be meager. The class of a nonmeager basic subset is a positive refinement.
**Formalization:** The dense subset is the internal image of the chosen topological basis under the class map. -/
theorem borelCategoryQuotient_countableDense {T X : V} (hT : IsTopologyOn T X)
    (hSC : IsSecondCountable T X) (hCC : CountableChoice V) (hX : ¬ IsFirstCategory T X X) :
    let hI := (meagerFamily_countablyComplete hT hCC hX).toIsIdealOn
    ∃ D, AtMostCountable D ∧
      IsDenseBooleanSubset (categoryQuotient_isBoolean hI (borel_isSigmaAlgebra T X).toIsSetAlgebra) D := by
  dsimp only
  classical
  let I := meagerFamily T X
  let F := borelSets T X
  have hF : IsSetAlgebra F X := (borel_isSigmaAlgebra T X).toIsSetAlgebra
  have hI : IsIdealOn I X := (meagerFamily_countablyComplete hT hCC hX).toIsIdealOn
  have hIF := hI.restrict_boolean hF
  obtain ⟨B, hB, hBc⟩ := hSC
  let D := image (qClass X F I) B
  refine ⟨D, atMostCountable_image hBc _, ?_, ?_⟩
  · intro d hd
    obtain ⟨W, hWB, rfl⟩ := mem_image.mp hd
    exact booleanIdealClass_mem (open_isBorel hT (hB.1 W hWB))
  · intro d hd hne
    obtain ⟨a, ha, rfl⟩ := mem_quotient.mp hd
    obtain ⟨U, hU, he⟩ := open_rep_borelClass hT hCC hI ha
    have hUF := open_isBorel hT hU
    have hUlarge : ¬ IsFirstCategory T X U := fun h =>
      hne (he.trans ((hIF.class_zero_iff hUF).mpr (mem_inter.mpr ⟨hUF, mem_meagerFamily.mpr h⟩)))
    let Wset := sep B (fun W => W ⊆ˢ U)
    have hWc : AtMostCountable Wset := atMostCountable_subset hBc sep_subset
    have hWlarge : ∃ W, W ∈ˢ Wset ∧ ¬ IsFirstCategory T X W := by
      apply Classical.byContradiction
      intro hn
      have hsmall := firstCategory_countable_union hT hCC hWc (fun W hW =>
        Classical.byContradiction (fun h => hn ⟨W, hW, h⟩))
      apply hUlarge (firstCategory_subset hT hsmall ?_)
      intro x hx
      obtain ⟨W, hWB, hxW, hWU⟩ := hB.2.2 U hU x hx
      exact mem_sUnion.mpr ⟨W, mem_sep.mpr ⟨hWB, hWU⟩, hxW⟩
    obtain ⟨W, hW, hWlarge⟩ := hWlarge
    obtain ⟨hWB, hWU⟩ := mem_sep.mp hW
    have hWF := open_isBorel hT (hB.1 W hWB)
    refine ⟨qClass X F I W, mem_image.mpr ⟨W, hWB, rfl⟩, fun h => ?_, ?_⟩
    · exact hWlarge (mem_meagerFamily.mp (mem_inter.mp ((hIF.class_zero_iff hWF).mp h)).2)
    · change BooleanLE (qClass X F I empty) (qMeet X F I) (qNeg X F I)
        (qClass X F I W) (qClass X F I a)
      rw [he]
      exact category_class_le_of_subset hT hI hF hWF hUF hWU

/-- **Source:** Jech, Chapter 11, sigma saturation of the category quotient, p.149.
**Statement:** Every antichain in the Borel category quotient of a nonmeager second-countable space is at most countable.
**Proof:** Take the least natural index of a positive dense member below each antichain member.
Distinct antichain members admit no common positive refinement.
**Formalization:** The graph of least indices is an actual injection into omega. Countable Choice suffices for the meager ideal. -/
theorem borelCategoryQuotient_antichains_countable {T X : V} (hT : IsTopologyOn T X)
    (hSC : IsSecondCountable T X) (hCC : CountableChoice V)
    (hX : ¬ IsFirstCategory T X X) :
    let hI := (meagerFamily_countablyComplete hT hCC hX).toIsIdealOn
    ∀ W, IsBooleanAntichain (categoryQuotient_isBoolean hI (borel_isSigmaAlgebra T X).toIsSetAlgebra) W →
      AtMostCountable W := by
  dsimp only
  let I := meagerFamily T X
  let F := borelSets T X
  let Q := categoryQuotient T X F
  let z := qClass X F I empty
  let meet := qMeet X F I
  let neg := qNeg X F I
  have hQ := categoryQuotient_isBoolean (meagerFamily_countablyComplete hT hCC hX).toIsIdealOn
    (borel_isSigmaAlgebra T X).toIsSetAlgebra
  obtain ⟨D, hDc, hD⟩ := borelCategoryQuotient_countableDense hT hSC hCC hX
  intro W hW
  let R := fun x d => d ≠ z ∧ BooleanLE z meet neg d x
  have hpos (x : V) (hx : x ∈ˢ W) : x ∈ˢ Q ∧ x ≠ z := mem_diff.mp (hW.1 x hx) |>.imp_right
    (fun h he => h (mem_sing.mpr he))
  classical
  obtain ⟨e, he⟩ := hDc.cardinalLE
  let suitable := fun x n => n ∈ˢ (omega : V) ∧ ∃ d, d ∈ˢ D ∧ R x d ∧ value e d = n
  have hex (x : V) (hx : x ∈ˢ W) : ∃ n, suitable x n := by
    obtain ⟨d, hd, hne, hle⟩ := hD.2 x (hpos x hx).1 (hpos x hx).2
    exact ⟨value e d, function_value_mem he.1 hd, d, hd, ⟨hne, hle⟩, rfl⟩
  let pick := fun x => if hx : x ∈ˢ W then Classical.choose
    (ordinal_class_least (suitable x) (fun _ hn => ordinal_natural hn.1) (hex x hx)) else empty
  have hpick (x : V) (hx : x ∈ˢ W) : suitable x (pick x) := by
    dsimp only [pick]
    rw [dite_eq_left hx]
    exact (Classical.choose_spec (ordinal_class_least (suitable x)
      (fun _ hn => ordinal_natural hn.1) (hex x hx))).1
  apply atMostCountable_iff_cardinalLE_omega.mpr
  refine ⟨graph W pick, graph_isInjectionFrom (fun x hx => (hpick x hx).1) ?_⟩
  intro x y hx hy hxy
  obtain ⟨_, d, hd, hxd, hcode⟩ := hpick x hx
  obtain ⟨_, c, hc, hyc, hcode'⟩ := hpick y hy
  obtain ⟨hneq, hdx⟩ := hxd
  obtain ⟨_, hcy⟩ := hyc
  have heq : d = c := he.value_injective hd hc (hcode.trans (hxy.trans hcode'.symm))
  rw [← heq] at hcy
  apply Classical.byContradiction
  intro hne
  have hdQ := hD.1 d hd
  have hle := hQ.le_meet hdQ (hpos x hx).1 (hpos y hy).1 hdx hcy
  rw [hW.2 x hx y hy hne] at hle
  exact hneq ((hQ.le_zero_iff hdQ).mp hle)

/-- **Source:** Jech, Chapter 11, completeness of the category algebra, p.149.
**Statement:** The Borel category quotient of a nonmeager second-countable space is complete.
**Proof:** Take the open union of all basic open sets whose classes lie below some member of the given family.
This class bounds every member using an open representative. Any other upper bound contains each selected
basic open set modulo meager sets, hence contains their countable union modulo a meager set.
**Formalization:** The supremum uses a separated subfamily of the actual countable basis. Infima are suprema of lower bounds. -/
theorem borelCategoryQuotient_complete {T X : V} (hT : IsTopologyOn T X)
    (hSC : IsSecondCountable T X) (hCC : CountableChoice V) (hX : ¬ IsFirstCategory T X X) :
    let hI := (meagerFamily_countablyComplete hT hCC hX).toIsIdealOn
    IsCompleteBooleanAlgebra (categoryQuotient_isBoolean hI (borel_isSigmaAlgebra T X).toIsSetAlgebra) := by
  dsimp only
  let I := meagerFamily T X
  let F := borelSets T X
  let Q := categoryQuotient T X F
  let z := qClass X F I empty
  let meet := qMeet X F I
  let neg := qNeg X F I
  have hI : IsIdealOn I X := (meagerFamily_countablyComplete hT hCC hX).toIsIdealOn
  have hF : IsSetAlgebra F X := (borel_isSigmaAlgebra T X).toIsSetAlgebra
  have hQ := categoryQuotient_isBoolean hI hF
  obtain ⟨B, hB, hBc⟩ := hSC
  apply (exercise_7_26 (hB := hQ)).mpr
  intro J hJ
  let D' := sep B (fun W => ∃ u, u ∈ˢ J ∧ BooleanLE z meet neg (qClass X F I W) u)
  let O := sUnion D'
  have hO : O ∈ˢ T := hT.union_mem D' (fun W hW => hB.1 W (mem_sep.mp hW).1)
  have hOF := open_isBorel hT hO
  refine ⟨qClass X F I O, hJ, booleanIdealClass_mem hOF, ?_, ?_⟩
  · intro u hu
    obtain ⟨a, ha, rfl⟩ := mem_quotient.mp (hJ u hu)
    obtain ⟨U, hU, he⟩ := open_rep_borelClass hT hCC hI ha
    have hUF := open_isBorel hT hU
    change BooleanLE z meet neg (qClass X F I a) (qClass X F I O)
    rw [he]
    apply category_class_le_of_subset hT hI hF hUF hOF
    intro x hx
    obtain ⟨W, hWB, hxW, hWU⟩ := hB.2.2 U hU x hx
    have hWF := open_isBorel hT (hB.1 W hWB)
    have hle := category_class_le_of_subset hT hI hF hWF hUF hWU
    have hl : BooleanLE z meet neg (qClass X F I W) (qClass X F I a) := by
      rw [he]
      exact hle
    exact mem_sUnion.mpr ⟨W, mem_sep.mpr ⟨hWB, qClass X F I a, hu, hl⟩, hxW⟩
  · intro b hb hUpper
    obtain ⟨a, ha, rfl⟩ := mem_quotient.mp hb
    apply (category_class_le_iff hI hF hOF ha).mpr
    let C := image (fun W => diff W a) D'
    have hDc : AtMostCountable D' := atMostCountable_subset hBc sep_subset
    have hc : ∀ Z, Z ∈ˢ C → IsFirstCategory T X Z := by
      intro Z hZ
      obtain ⟨W, hW, rfl⟩ := mem_image.mp hZ
      obtain ⟨hWB, u, hu, huW⟩ := mem_sep.mp hW
      have hWF := open_isBorel hT (hB.1 W hWB)
      exact (category_class_le_iff hI hF hWF ha).mp
        (hQ.le_trans (booleanIdealClass_mem hWF) (hJ u hu) (booleanIdealClass_mem ha) huW (hUpper u hu))
    apply firstCategory_subset hT
      (firstCategory_countable_union hT hCC (atMostCountable_image hDc _) hc)
    intro x hx
    obtain ⟨hxO, hxA⟩ := mem_diff.mp hx
    obtain ⟨W, hW, hxW⟩ := mem_sUnion.mp hxO
    exact mem_sUnion.mpr ⟨diff W a, mem_image.mpr ⟨W, hW, rfl⟩, mem_diff.mpr ⟨hxW, hxA⟩⟩

end Jech.Chapter11
