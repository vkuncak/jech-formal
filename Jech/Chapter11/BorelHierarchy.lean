import Jech.Chapter11.BorelOperations
import Jech.Chapter02.Recursion

/-!
# The Borel hierarchy

## Recording the complexity of a description

Being Borel tells us that a set can be described from open sets by
countable unions and complements. The **Borel hierarchy** records the
stage at which such a description becomes available. Its first two
families are

$$\Sigma^0_1=\{\text{open sets}\},\qquad
  \Pi^0_1=\{\text{closed sets}\}.$$

For a larger ordinal $\alpha$, a $\Sigma^0_\alpha$ description is a
countable union of sets from complementary levels of smaller positive
rank. The family $\Pi^0_\alpha$ consists of the complements of those
sets. Equivalently, it consists of countable intersections of smaller
positive $\Sigma$ levels. Only positive ranks occur in these clauses.
The source has not defined a descriptive level zero.

We construct the families by the already proved ordinal recursion
theorem. At a stage, the previous values form one internal function
graph. The recursion can therefore collect their complements and apply
the countable-union operation. A harmless empty value at zero makes
the class assignment total; it contributes no set to any positive
stage and is not a source hierarchy level. The construction is defined
at all ordinal inputs, while the chapter's hierarchy statements use
the positive countable ordinals.

<details class="proof" markdown="1">
<summary>Proof that the recursive clauses are well defined</summary>

The earlier graph has an ordinal domain, and its positive indices form
a separated subset of that domain. Replacement collects the complement
family at each such index. Their union is a set of subsets of the
ambient carrier. All possible countable sequences from this family
also form a set, so their possible unions form the previously defined
countable-union family. Ordinal recursion supplies the actual stage
assignment. Substituting its earlier graph proves the displayed
equations; no new recursion principle is assumed.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, positive lower ranks in equation (11.2), p.140.
**Definition:** The nonzero members of an ordinal index.
**Rationale:** Excludes the undefined source level zero from the recursion.
**Formalization:** Separation gives the actual bounded index set. -/
noncomputable def positivePredecessors (a : V) : V := sep a (fun b => b ≠ empty)

/-- **Source:** Jech, lower-rank indexing in (11.2), p.140.
**Statement:** A positive predecessor is precisely a nonzero member of the index.
**Proof:** Unfold Separation.
**Formalization:** Positivity is inequality with the empty ordinal. -/
theorem mem_positivePredecessors {a b : V} :
    b ∈ˢ positivePredecessors a ↔ b ∈ˢ a ∧ b ≠ empty := mem_sep

private noncomputable def borelSigmaRule (T X f : V) : V := by
  classical
  exact if dom f = empty then empty else if dom f = vsucc empty then T else
    countableUnions X (sUnion (image (fun b => complementFamily X (value f b))
      (positivePredecessors (dom f))))

/-- **Source:** Jech, Sigma levels in equation (11.2), p.140.
**Definition:** The ordinal-recursive family of Sigma-zero-alpha subsets.
**Rationale:** Assigns actual families to descriptive ranks.
**Formalization:** Level zero is an empty auxiliary value, omitted from every
positive predecessor family; positive levels use the source's recursion. -/
noncomputable def borelSigma (T X a : V) : V := ordinalRecursion (borelSigmaRule T X) a

/-- **Source:** Jech, Pi levels in equation (11.2), p.140.
**Definition:** Pi-zero-alpha is the complement family of Sigma-zero-alpha.
**Rationale:** Complement gives the dual descriptions.
**Formalization:** An actual Replacement image relative to the same carrier. -/
noncomputable def borelPi (T X a : V) : V := complementFamily X (borelSigma T X a)

/-- **Source:** Jech, lower Pi levels in equation (11.2), p.140.
**Definition:** The union of all positive Pi families below an index.
**Rationale:** A countable union at the new stage may mix smaller ranks.
**Formalization:** Replacement over the actual positive-predecessor set. -/
noncomputable def lowerBorelPi (T X a : V) : V :=
  sUnion (image (borelPi T X) (positivePredecessors a))

/-- **Source:** Jech, lower Sigma levels in equation (11.2), p.140.
**Definition:** The union of all positive Sigma families below an index.
**Rationale:** Supplies the dual countable-intersection clause.
**Formalization:** No class-sized union is used. -/
noncomputable def lowerBorelSigma (T X a : V) : V :=
  sUnion (image (borelSigma T X) (positivePredecessors a))

/-- **Source:** Jech, the positive-rank convention in (11.2), p.140.
**Statement:** The auxiliary zero stage is empty.
**Proof:** Evaluate the empty-history branch of ordinal recursion.
**Formalization:** This value is excluded from all source hierarchy clauses. -/
theorem borelSigma_zero (T X : V) : borelSigma T X empty = empty := by
  rw [borelSigma, ordinalRecursion_equation _ ordinal_empty]
  unfold borelSigmaRule
  rw [dom_graph, ite_eq_left rfl]

/-- **Source:** Jech, the first Sigma clause of (11.2), p.140.
**Statement:** Sigma-zero-one is exactly the given open-set family.
**Proof:** The one-stage recursion history selects the initial topology branch.
**Formalization:** Uses the actual ordinal successor of zero as rank one. -/
theorem borelSigma_one (T X : V) : borelSigma T X (vsucc empty) = T := by
  rw [borelSigma, ordinalRecursion_equation _ ordinal_empty.succ]
  unfold borelSigmaRule
  rw [dom_graph, ite_eq_right (vsucc_ne_empty empty), ite_eq_left rfl]

/-- **Source:** Jech, the higher Sigma clause of (11.2), p.140.
**Statement:** Every ordinal stage above one is the countable-union family
of its smaller positive Pi levels.
**Proof:** Substitute the canonical earlier-value graph into the recursion rule.
**Formalization:** Both the ordinal and the two excluded initial cases are explicit. -/
theorem borelSigma_equation {T X a : V} (ha : IsOrdinal a) (hne : a ≠ empty)
    (hone : a ≠ vsucc empty) :
    borelSigma T X a = countableUnions X (lowerBorelPi T X a) := by
  rw [borelSigma, ordinalRecursion_equation _ ha]
  unfold borelSigmaRule
  rw [dom_graph, ite_eq_right hne, ite_eq_right hone]
  apply congrArg (countableUnions X)
  apply congrArg sUnion
  apply image_congr
  intro b hb
  rw [value_graph_on _ _ (mem_positivePredecessors.mp hb).1]
  rfl

/-- **Source:** Jech, actual Borel level families, p.140.
**Statement:** Every ordinal Sigma level consists of subsets of the carrier.
**Proof:** Inspect the empty, open, and countable-union branches.
**Formalization:** Requires only the topology's carrier bound, not Choice. -/
theorem borelSigma_subset {T X a : V} (hT : IsTopologyOn T X) (ha : IsOrdinal a) :
    borelSigma T X a ⊆ˢ power X := by
  classical
  by_cases hz : a = empty
  · rw [hz, borelSigma_zero]
    exact empty_subset _
  by_cases ho : a = vsucc empty
  · rw [ho, borelSigma_one]
    exact hT.subsets
  rw [borelSigma_equation ha hz ho]
  exact sep_subset

/-- **Source:** Jech, actual Borel level families, p.140.
**Statement:** Every Pi family consists of carrier subsets.
**Proof:** All relative complements are carrier subsets.
**Formalization:** The bound holds even for totalized off-ordinal inputs. -/
theorem borelPi_subset (T X a : V) : borelPi T X a ⊆ˢ power X :=
  complementFamily_subset _ _

/-- **Source:** Jech, the first Pi clause of (11.2), p.140.
**Statement:** Pi-zero-one is precisely the closed-set family.
**Proof:** A closed set is the complement of its open complement; conversely
the complement of an open set is closed.
**Formalization:** Uses double complementation only on actual carrier subsets. -/
theorem borelPi_one {T X : V} (hT : IsTopologyOn T X) :
    borelPi T X (vsucc empty) = closedSets T X := by
  rw [borelPi, borelSigma_one]
  apply ext
  intro A
  constructor
  · intro hA
    obtain ⟨B, hB, rfl⟩ := mem_complementFamily.mp hA
    exact mem_closedSets.mpr (hT.closed_complement hB)
  · intro hA
    have h := mem_closedSets.mp hA
    exact mem_complementFamily.mpr ⟨diff X A, h.2,
      (relativeComplement_involution h.1).symm⟩

/-- **Source:** Jech, lower-rank descriptions in (11.2), p.140.
**Statement:** A lower-Pi member has a positive earlier ordinal rank.
**Proof:** Unpack the union, Replacement image, and separated indices.
**Formalization:** Retains the exact rank witness. -/
theorem mem_lowerBorelPi {T X a A : V} : A ∈ˢ lowerBorelPi T X a ↔
    ∃ b, b ∈ˢ a ∧ b ≠ empty ∧ A ∈ˢ borelPi T X b := by
  constructor
  · intro hA
    obtain ⟨C, hC, hAC⟩ := mem_sUnion.mp hA
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hC
    exact ⟨b, (mem_positivePredecessors.mp hb).1, (mem_positivePredecessors.mp hb).2, hAC⟩
  · rintro ⟨b, hb, hbn, hA⟩
    exact mem_sUnion.mpr ⟨borelPi T X b,
      mem_image.mpr ⟨b, mem_positivePredecessors.mpr ⟨hb, hbn⟩, rfl⟩, hA⟩

/-- **Source:** Jech, lower-rank descriptions in (11.2), p.140.
**Statement:** A lower-Sigma member has a positive earlier rank.
**Proof:** Unpack the defining union of the previous stage families.
**Formalization:** The stage witness is an actual member of the index ordinal. -/
theorem mem_lowerBorelSigma {T X a A : V} : A ∈ˢ lowerBorelSigma T X a ↔
    ∃ b, b ∈ˢ a ∧ b ≠ empty ∧ A ∈ˢ borelSigma T X b := by
  constructor
  · intro hA
    obtain ⟨C, hC, hAC⟩ := mem_sUnion.mp hA
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hC
    exact ⟨b, (mem_positivePredecessors.mp hb).1, (mem_positivePredecessors.mp hb).2, hAC⟩
  · rintro ⟨b, hb, hbn, hA⟩
    exact mem_sUnion.mpr ⟨borelSigma T X b,
      mem_image.mpr ⟨b, mem_positivePredecessors.mpr ⟨hb, hbn⟩, rfl⟩, hA⟩

/-- **Source:** Jech, carrier bounds for the hierarchy recursion, p.140.
**Statement:** The lower-Pi family consists of carrier subsets.
**Proof:** Each member lies in some previous Pi family.
**Formalization:** Bounds the codomain of the defining countable sequences. -/
theorem lowerBorelPi_subset (T X a : V) : lowerBorelPi T X a ⊆ˢ power X := by
  intro A hA
  obtain ⟨b, _, _, hA⟩ := mem_lowerBorelPi.mp hA
  exact borelPi_subset T X b A hA

/-- **Source:** Jech, dual recursive clauses in (11.2), p.140.
**Statement:** Complementing the lower-Pi family gives exactly the lower-Sigma family.
**Proof:** Keep the same earlier rank and use double complementation within it.
**Formalization:** The index is an ordinal, so its earlier Sigma levels have carrier bounds. -/
theorem complement_lowerBorelPi {T X a : V} (hT : IsTopologyOn T X) (ha : IsOrdinal a) :
    complementFamily X (lowerBorelPi T X a) = lowerBorelSigma T X a := by
  apply ext
  intro A
  constructor
  · intro hA
    obtain ⟨B, hB, rfl⟩ := mem_complementFamily.mp hA
    obtain ⟨b, hb, hbn, hB⟩ := mem_lowerBorelPi.mp hB
    obtain ⟨C, hC, rfl⟩ := mem_complementFamily.mp hB
    rw [relativeComplement_involution (mem_power.mp (borelSigma_subset hT (ha.mem hb) C hC))]
    exact mem_lowerBorelSigma.mpr ⟨b, hb, hbn, hC⟩
  · intro hA
    obtain ⟨b, hb, hbn, hA⟩ := mem_lowerBorelSigma.mp hA
    exact mem_complementFamily.mpr ⟨diff X A,
      mem_lowerBorelPi.mpr ⟨b, hb, hbn, mem_complementFamily.mpr ⟨A, hA, rfl⟩⟩,
      (relativeComplement_involution (mem_power.mp (borelSigma_subset hT (ha.mem hb) A hA))).symm⟩

/-- **Source:** Jech, the higher Pi clause of (11.2), p.140.
**Statement:** A Pi level above one is the countable-intersection family of
the smaller positive Sigma levels.
**Proof:** Complement the Sigma recursion and apply the proved countable De Morgan law.
**Formalization:** Establishes the source's equivalent recursive clause as an equality of sets. -/
theorem borelPi_equation {T X a : V} (hT : IsTopologyOn T X) (ha : IsOrdinal a)
    (hne : a ≠ empty) (hone : a ≠ vsucc empty) :
    borelPi T X a = countableIntersections X (lowerBorelSigma T X a) := by
  rw [borelPi, borelSigma_equation ha hne hone,
    complement_countableUnions (lowerBorelPi_subset T X a), complement_lowerBorelPi hT ha]

private theorem above_positive_ne_one {a b : V} (hab : a ∈ˢ b) (ha : a ≠ empty) :
    b ≠ vsucc empty := by
  intro hb
  rw [hb] at hab
  rcases mem_vsucc.mp hab with h | h
  · exact not_mem_empty a h
  · exact ha h

/-!
## Moving to a larger rank

There are four useful inclusions when $1\leq\alpha<\beta$.
Each $\Pi^0_\alpha$ set belongs to $\Sigma^0_\beta$: simply
repeat it in the sequence defining the larger level. Complementing
gives the inclusion of $\Sigma^0_\alpha$ in $\Pi^0_\beta$.

Descriptions of the same kind also persist at larger ranks. Above
level one, a sequence whose terms have ranks below $\alpha$ still
has terms below $\beta$. At level one we use the metric fact proved
in the preceding module: an open set is F-sigma. This is the one
place where the same-kind inclusion needs more than arbitrary
topology axioms. All four inclusions hold for Polish spaces.
-/

/-- **Source:** Jech, Borel-level inclusions following (11.2), p.140.
**Statement:** A positive earlier Pi level is contained in a later Sigma level.
**Proof:** Use a constant sequence from the earlier family in the later recursion.
**Formalization:** Positivity prevents the auxiliary zero stage from entering the statement. -/
theorem borelPi_subset_sigma {T X a b : V} (hb : IsOrdinal b)
    (hab : a ∈ˢ b) (han : a ≠ empty) : borelPi T X a ⊆ˢ borelSigma T X b := by
  rw [borelSigma_equation hb (ne_empty_of_mem hab) (above_positive_ne_one hab han)]
  intro A hA
  exact subset_countableUnions (lowerBorelPi_subset T X b) A
    (mem_lowerBorelPi.mpr ⟨a, hab, han, hA⟩)

/-- **Source:** Jech, complementary Borel-level inclusions, p.140.
**Statement:** A positive earlier Sigma level lies in a later Pi level.
**Proof:** Complement the preceding cross-level inclusion twice.
**Formalization:** Carrier bounds justify the double complement. -/
theorem borelSigma_subset_pi {T X a b : V} (hT : IsTopologyOn T X) (hb : IsOrdinal b)
    (hab : a ∈ˢ b) (han : a ≠ empty) : borelSigma T X a ⊆ˢ borelPi T X b := by
  intro A hA
  have h := borelPi_subset_sigma hb hab han (diff X A) (mem_complementFamily.mpr ⟨A, hA, rfl⟩)
  exact mem_complementFamily.mpr ⟨diff X A, h,
    (relativeComplement_involution (mem_power.mp (borelSigma_subset hT (hb.mem hab) A hA))).symm⟩

/-- **Source:** Jech, same-kind Borel-level inclusions, p.140.
**Statement:** Sigma levels of a Polish space increase with positive ordinal rank.
**Proof:** Earlier lower-rank descriptions remain available; the initial open
case uses the proved F-sigma approximation.
**Formalization:** Inclusion rather than strict membership also covers equal ranks. -/
theorem borelSigma_mono {T X a b : V} (hP : IsPolishSpace T X) (ha : IsOrdinal a)
    (hb : IsOrdinal b) (han : a ≠ empty) (hab : a ⊆ˢ b) :
    borelSigma T X a ⊆ˢ borelSigma T X b := by
  classical
  by_cases he : a = b
  · exact he ▸ Subset.refl (borelSigma T X a)
  have hlt := ha.mem_of_subset_of_ne hb hab he
  rw [borelSigma_equation hb (ne_empty_of_mem hlt) (above_positive_ne_one hlt han)]
  by_cases ho : a = vsucc empty
  · subst a
    rw [borelSigma_one]
    intro A hA
    obtain ⟨F, hF, hAF⟩ := polish_open_isFSigma hP hA
    refine mem_countableUnions.mpr ⟨hP.1.open_subset hA, F,
      ⟨hF.1, hF.2.1, ?_⟩, hAF⟩
    intro B hB
    apply mem_lowerBorelPi.mpr
    refine ⟨vsucc empty, hlt, vsucc_ne_empty _, ?_⟩
    rw [borelPi_one hP.1]
    exact hF.2.2 B hB
  · rw [borelSigma_equation ha han ho]
    apply countableUnions_mono
    intro A hA
    obtain ⟨c, hc, hcn, hA⟩ := mem_lowerBorelPi.mp hA
    exact mem_lowerBorelPi.mpr ⟨c, hab c hc, hcn, hA⟩

/-- **Source:** Jech, same-kind Borel-level inclusions, p.140.
**Statement:** Pi levels of a Polish space increase with positive ordinal rank.
**Proof:** Complement the monotone Sigma families member by member.
**Formalization:** Uses the same internal complement operation as the definition. -/
theorem borelPi_mono {T X a b : V} (hP : IsPolishSpace T X) (ha : IsOrdinal a)
    (hb : IsOrdinal b) (han : a ≠ empty) (hab : a ⊆ˢ b) :
    borelPi T X a ⊆ˢ borelPi T X b := by
  intro A hA
  obtain ⟨B, hB, rfl⟩ := mem_complementFamily.mp hA
  exact mem_complementFamily.mpr ⟨B, borelSigma_mono hP ha hb han hab B hB, rfl⟩

/-!
## Every described set is Borel

Each stage uses only operations already allowed in a sigma algebra.
Transfinite induction therefore proves that every member of every
ordinal level is Borel. In the reverse direction we will need a
countable-rank bound: a countable list of Borel descriptions must fit
below one countable ordinal. That is where Countable Choice enters
the identification with all Borel sets, rather than in the recursive
definition or the following inclusion.
-/

/-- **Source:** Jech, the inclusion toward equation (11.3), p.140.
**Statement:** Every ordinal Sigma level consists of Borel subsets.
**Proof:** Transfinite induction uses openness at one, complements of earlier
Borel sets, and the Borel sigma algebra's countable-union closure.
**Formalization:** No Choice premise is used for this direction. -/
theorem borelSigma_borel {T X a : V} (hT : IsTopologyOn T X) (ha : IsOrdinal a) :
    borelSigma T X a ⊆ˢ borelSets T X := by
  classical
  apply ordinal_induction (fun a => borelSigma T X a ⊆ˢ borelSets T X) ?_ a ha
  intro b hb ih
  by_cases hz : b = empty
  · rw [hz, borelSigma_zero]
    exact empty_subset _
  by_cases ho : b = vsucc empty
  · rw [ho, borelSigma_one]
    exact fun _ h => open_isBorel hT h
  rw [borelSigma_equation hb hz ho]
  intro A hA
  obtain ⟨_, F, hF, rfl⟩ := mem_countableUnions.mp hA
  apply borel_countable_union
  refine ⟨hF.1, hF.2.1, ?_⟩
  intro B hB
  obtain ⟨c, hc, _, hBc⟩ := mem_lowerBorelPi.mp (hF.2.2 B hB)
  obtain ⟨D, hD, rfl⟩ := mem_complementFamily.mp hBc
  exact IsBorel.complement (ih c hc D hD)

/-- **Source:** Jech, the inclusion toward equation (11.3), p.140.
**Statement:** Every ordinal Pi level consists of Borel subsets.
**Proof:** Complement its Sigma witness and use Borel complement closure.
**Formalization:** The two pointclasses use the same carrier and original Borel family. -/
theorem borelPi_borel {T X a : V} (hT : IsTopologyOn T X) (ha : IsOrdinal a) :
    borelPi T X a ⊆ˢ borelSets T X := by
  intro A hA
  obtain ⟨B, hB, rfl⟩ := mem_complementFamily.mp hA
  exact IsBorel.complement (borelSigma_borel hT ha B hB)

end Jech.Chapter11
