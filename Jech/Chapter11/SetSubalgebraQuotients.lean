import Jech.Chapter07.BorelBooleanIdeals
import Jech.Chapter07.SetIdealQuotients
import Jech.Chapter07.BooleanQuotientCompleteness

/-!
# Restricting quotient classes to a subalgebra

Let $\mathcal F\subseteq\mathcal G$ be algebras of subsets of $X$, and
let $I$ be an ideal on $X$. Each quotient identifies sets whose
symmetric difference is in $I$. Suppose every member of $\mathcal G$
agrees modulo $I$ with some member of $\mathcal F$.

<details class="proof" markdown="1">
<summary>Proof of the quotient comparison</summary>

Intersect each class in $\mathcal G/I$ with $\mathcal F$. It is the
class in $\mathcal F/I$ of any representative from $\mathcal F$. Such
representatives exist by hypothesis. Two classes with the same
intersection have equivalent representatives and therefore coincide.
Every class of $\mathcal F/I$ results from its representative's class
in $\mathcal G/I$. Unions, intersections, and complements can be
computed on the representatives in $\mathcal F$, so the restriction
map preserves the Boolean operations.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04 Jech.Chapter05
  Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 11, Borel quotient comparisons, pp.147,149.
**Definition:** Quotient a set algebra modulo those of its members in an ideal.
**Rationale:** Its classes are subsets of the particular set algebra.
**Formalization:** Restrict the ambient ideal to the algebra before applying
the checked Boolean quotient construction. -/
noncomputable def setSubalgebraQuotient (X F I : V) : V :=
  booleanIdealQuotient F (inter F I) binUnion inter (diff X)

/-- **Source:** Jech, Chapter 11, Borel quotient comparisons, pp.147,149.
**Definition:** The class of a representative in a set algebra modulo an
ideal on the underlying space.
**Rationale:** The carrier bound distinguishes classes formed in different
subalgebras.
**Formalization:** This is the actual bounded equivalence class. -/
noncomputable def setSubalgebraClass (X F I a : V) : V :=
  booleanIdealClass F (inter F I) binUnion inter (diff X) a

private noncomputable abbrev qJoin (X F I : V) :=
  booleanIdealJoin F (inter F I) binUnion inter (diff X)

private noncomputable abbrev qMeet (X F I : V) :=
  booleanIdealMeet F (inter F I) binUnion inter (diff X)

private noncomputable abbrev qNeg (X F I : V) :=
  booleanIdealNeg F (inter F I) binUnion inter (diff X)

/-- **Source:** Jech, Chapter 11, Borel quotient comparisons, pp.147,149.
**Statement:** The set-subalgebra quotient has the induced Boolean
operations and constants.
**Proof:** The ideal restricts to a Boolean ideal on the family.
**Formalization:** The operations use the actual independently constructed
quotient classes. -/
theorem setSubalgebraQuotient_isBoolean {X F I : V} (hI : IsIdealOn I X)
    (hF : IsSetAlgebra F X) :
    IsBooleanAlgebraOn (setSubalgebraQuotient X F I)
      (setSubalgebraClass X F I empty) (setSubalgebraClass X F I X)
      (qJoin X F I) (qMeet X F I) (qNeg X F I) :=
  (hI.restrict_boolean hF).quotientAlgebra

/-- **Source:** Jech, Chapter 11, Borel quotient comparisons, pp.147,149.
**Statement:** Two representatives have equal classes precisely when
their set symmetric difference belongs to the ambient ideal.
**Proof:** Boolean differences of subsets of the ambient set are ordinary
set differences, and the symmetric difference belongs to the algebra.
**Formalization:** The criterion applies in either subalgebra using the
same ambient ideal. -/
theorem setSubalgebraClass_eq_iff {X F I a b : V} (hI : IsIdealOn I X)
    (hF : IsSetAlgebra F X) (ha : a ∈ˢ F) (hb : b ∈ˢ F) :
    setSubalgebraClass X F I a = setSubalgebraClass X F I b ↔ symmDiff a b ∈ˢ I := by
  have h := (hI.restrict_boolean hF).class_eq_iff ha hb
  have hset : booleanSymmetricDifference binUnion inter (diff X) a b = symmDiff a b := by
    unfold booleanSymmetricDifference symmDiff
    rw [booleanDifference_set (hF.member_subset ha), booleanDifference_set (hF.member_subset hb)]
  exact h.trans ⟨fun he => hset ▸ (mem_inter.mp he).2,
    fun he => mem_inter.mpr ⟨(setAlgebra_isBoolean hF hI.carrier_ne_empty).symmetricDifference_closed ha hb,
      hset.symm ▸ he⟩⟩

/-- **Source:** Jech, Chapter 11, Borel quotient comparisons, pp.147,149.
**Statement:** The restriction of a large-algebra class of a small-algebra
element is the small-algebra class of that element.
**Proof:** In either algebra the relation restricts to the same
symmetric-difference test on smaller members.
**Formalization:** The equality is literal equality of internal class sets. -/
theorem setSubalgebraClass_inter {X F G I a : V} (hI : IsIdealOn I X)
    (hF : IsSetAlgebra F X) (hFG : F ⊆ˢ G) (ha : a ∈ˢ F) :
    inter F (setSubalgebraClass X G I a) = setSubalgebraClass X F I a := by
  apply ext
  intro b
  change b ∈ˢ inter F (equivClass _ G a) ↔ b ∈ˢ equivClass _ F a
  rw [mem_inter, mem_equivClass, mem_equivClass]
  constructor
  · rintro ⟨hb, hbG, he⟩
    have hd := mem_inter.mp ((booleanIdealRelation_iff hbG (hFG a ha)).mp he)
    exact ⟨hb, (booleanIdealRelation_iff hb ha).mpr (mem_inter.mpr
      ⟨(setAlgebra_isBoolean hF hI.carrier_ne_empty).symmetricDifference_closed hb ha, hd.2⟩)⟩
  · rintro ⟨hb, he⟩
    have hd := mem_inter.mp ((booleanIdealRelation_iff hb ha).mp he)
    exact ⟨hb, hFG b hb, (booleanIdealRelation_iff (hFG b hb) (hFG a ha)).mpr
      (mem_inter.mpr ⟨hFG _ hd.1, hd.2⟩)⟩

/-- **Source:** Jech, Chapter 11, Borel quotient comparisons, pp.147,149.
**Definition:** The graph restricting each class of the larger algebra to
the smaller algebra.
**Rationale:** This sends classes to classes when the smaller algebra
supplies a representative for each class.
**Formalization:** Its value is class intersection, independently of any
simultaneous choice of representatives. -/
noncomputable def setSubalgebraQuotientRestriction (X F G I : V) : V :=
  graph (setSubalgebraQuotient X G I) (inter F)

/-- **Source:** Jech, Chapter 11, Borel quotient comparisons, pp.147,149.
**Statement:** If the subalgebra supplies a representative modulo the ideal
for each larger member, its class-restriction graph is a Boolean
isomorphism from the larger quotient to the smaller one.
**Proof:** Express each input class by a smaller representative. The
intersection formula proves bijectivity and lets us compute Boolean
operations on those representatives.
**Formalization:** The graph is canonical and defined independently
of the witnesses used to justify its values. -/
theorem setSubalgebraQuotientRestriction_isomorphic {X F G I : V} (hI : IsIdealOn I X)
    (hF : IsSetAlgebra F X) (hG : IsSetAlgebra G X) (hFG : F ⊆ˢ G)
    (hRep : ∀ a, a ∈ˢ G → ∃ b, b ∈ˢ F ∧ symmDiff a b ∈ˢ I) :
    IsBooleanIsomorphism (setSubalgebraQuotient_isBoolean hI hG)
      (setSubalgebraQuotient_isBoolean hI hF) (setSubalgebraQuotientRestriction X F G I) := by
  let P := setSubalgebraQuotient X F I
  let Q := setSubalgebraQuotient X G I
  let f := setSubalgebraQuotientRestriction X F G I
  let cls := setSubalgebraClass X
  have hIF := hI.restrict_boolean hF
  have hIG := hI.restrict_boolean hG
  have rep (C : V) (hC : C ∈ˢ Q) : ∃ a, a ∈ˢ F ∧ C = cls G I a := by
    obtain ⟨Z, hZ, rfl⟩ := mem_quotient.mp hC
    obtain ⟨a, ha, he⟩ := hRep Z hZ
    exact ⟨a, ha, (setSubalgebraClass_eq_iff hI hG hZ (hFG a ha)).mpr he⟩
  have hE (a : V) (ha : a ∈ˢ F) : inter F (cls G I a) = cls F I a :=
    setSubalgebraClass_inter hI hF hFG ha
  have hf : IsBijectionFrom f Q P := by
    apply graph_isBijectionFrom
    · intro C hC
      obtain ⟨a, ha, rfl⟩ := rep C hC
      rw [hE a ha]
      exact booleanIdealClass_mem ha
    · intro C D hC hD he
      obtain ⟨a, ha, rfl⟩ := rep C hC
      obtain ⟨b, hb, rfl⟩ := rep D hD
      rw [hE a ha, hE b hb] at he
      exact (setSubalgebraClass_eq_iff hI hG (hFG a ha) (hFG b hb)).mpr
        ((setSubalgebraClass_eq_iff hI hF ha hb).mp he)
    · intro C hC
      obtain ⟨a, ha, rfl⟩ := mem_quotient.mp hC
      exact ⟨cls G I a, booleanIdealClass_mem (hFG a ha), hE a ha⟩
  have hv (a : V) (ha : a ∈ˢ F) : value f (cls G I a) = cls F I a :=
    (value_graph_on _ _ (booleanIdealClass_mem (hFG a ha))).trans (hE a ha)
  refine ⟨⟨hf.1, hv empty hF.empty_mem, hv X hF.whole_mem, ?_, ?_, ?_⟩, hf⟩
  · intro C D hC hD
    obtain ⟨a, ha, rfl⟩ := rep C hC
    obtain ⟨b, hb, rfl⟩ := rep D hD
    change value f (qJoin X G I (cls G I a) (cls G I b)) =
      qJoin X F I (value f (cls G I a)) (value f (cls G I b))
    have hGop : qJoin X G I (cls G I a) (cls G I b) = cls G I (binUnion a b) :=
      hIG.congruence.join_class (hFG a ha) (hFG b hb)
    have hFop : qJoin X F I (cls F I a) (cls F I b) = cls F I (binUnion a b) :=
      hIF.congruence.join_class ha hb
    rw [hGop, hv _ (hF.union_mem ha hb), hv _ ha, hv _ hb, hFop]
  · intro C D hC hD
    obtain ⟨a, ha, rfl⟩ := rep C hC
    obtain ⟨b, hb, rfl⟩ := rep D hD
    change value f (qMeet X G I (cls G I a) (cls G I b)) =
      qMeet X F I (value f (cls G I a)) (value f (cls G I b))
    have hGop : qMeet X G I (cls G I a) (cls G I b) = cls G I (inter a b) :=
      hIG.congruence.meet_class (hFG a ha) (hFG b hb)
    have hFop : qMeet X F I (cls F I a) (cls F I b) = cls F I (inter a b) :=
      hIF.congruence.meet_class ha hb
    rw [hGop, hv _ (hF.inter_mem ha hb), hv _ ha, hv _ hb, hFop]
  · intro C hC
    obtain ⟨a, ha, rfl⟩ := rep C hC
    change value f (qNeg X G I (cls G I a)) = qNeg X F I (value f (cls G I a))
    have hGop : qNeg X G I (cls G I a) = cls G I (diff X a) := hIG.congruence.neg_class (hFG a ha)
    have hFop : qNeg X F I (cls F I a) = cls F I (diff X a) := hIF.congruence.neg_class ha
    rw [hGop, hv _ (hF.complement_mem ha), hv _ ha, hFop]

/-- **Source:** Jech, Chapter 11, countable completeness of the Borel
quotients, pp.147,149.
**Statement:** Quotienting a sigma-algebra by the restriction of a
countably complete ideal gives a countably complete Boolean algebra.
**Proof:** Countable unions are suprema in the sigma-algebra and
preserve membership in the restricted ideal. Apply the quotient
completeness theorem at the first uncountable ordinal.
**Formalization:** The countability comparison is for actual internal
families. Choice supplies representatives of quotient classes. -/
theorem setSubalgebraQuotient_countablyComplete (hAC : AxiomOfChoice V) {X F I : V}
    (hI : IsCountablyCompleteIdealOn I X) (hF : IsSigmaAlgebra F X) :
    IsCountablyCompleteBooleanAlgebra (setSubalgebraQuotient_isBoolean hI.toIsIdealOn hF.toIsSetAlgebra) := by
  let k : V := hartogs omega
  have hB := sigmaAlgebra_countablyComplete hF hI.carrier_ne_empty
  have hJ := hI.restrict_boolean hF
  have hBk : IsKappaCompleteBooleanAlgebra (setAlgebra_isBoolean hF.toIsSetAlgebra
      hI.carrier_ne_empty) k := by
    intro A hA hc
    exact hB A hA ((small_omegaSuccessor_iff_countable hAC).mp hc)
  have hJk : IsKappaCompleteBooleanIdeal (setAlgebra_isBoolean hF.toIsSetAlgebra
      hI.carrier_ne_empty) (inter F I) k :=
    ⟨hJ.toIsBooleanIdeal, fun hA hsmall hsup =>
      hJ.countable_sup_mem hA ((small_omegaSuccessor_iff_countable hAC).mp hsmall) hsup⟩
  have hQk := hJk.quotient_complete (hartogs_ordinal omega) hBk hAC
  intro A hA hc
  exact hQk A hA ((small_omegaSuccessor_iff_countable hAC).mpr hc)

end Jech.Chapter11
