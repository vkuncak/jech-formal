import Jech.Chapter04.DedekindCompletion
import Jech.Chapter04.RationalOrdinalOrder

/-!
# Real cuts over the ordinal rational field

Use the reduced ordinal fractions as the ground order of the Dedekind
construction. A real sum contains the sums of one rational member from
each input cut. A real negative contains the rationals strictly below
the negatives of excluded rational points. Each operation separates a
subset of the ordinal rational carrier using its arithmetic.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, Dedekind completion, pp. 37–39.
**Definition:** Take the rounded lower cuts of the ordinal rational order.
**Rationale:** The cuts complete the ordered rational carrier.
**Formalization:** The carrier is bounded by the power set of the rationals. -/
noncomputable def realOrdinalSet : V := dedekindCuts RationalOrdinalLT rationalOrdinalSet

/-- **Source:** Jech, Chapter 4, Dedekind completion, Theorem 4.4,
p. 39. **Statement:** The ordinal rational cut carrier is a complete
linear order under proper inclusion. **Proof:** The ordinal rationals
give a linear order, and the union of a nonempty bounded family of
cuts is its supremum. **Formalization:** The supremum is an internal
union, and the ground order is the ordinal cross-product order. -/
theorem realOrdinalSet_complete : IsCompleteOrderOn CutLT (realOrdinalSet : V) :=
  dedekindCuts_complete rationalOrdinalLT_linearOrder

/-- **Source:** Jech, Chapter 4, Dedekind completion, pp. 37–39.
**Definition:** A rational represents its principal lower cut.
**Rationale:** The cut contains precisely the rational predecessors.
**Formalization:** The order and carrier are the ordinal rational ones. -/
noncomputable def rationalOrdinalReal (q : V) : V := principalCut RationalOrdinalLT rationalOrdinalSet q

/-- **Source:** Jech, Chapter 4, Dedekind completion, pp. 37–39.
**Definition:** The zero cut is the principal cut at the fraction zero
over one. **Rationale:** It is the additive identity.
**Formalization:** The fraction uses tagged finite ordinals. -/
noncomputable def realOrdinalZero : V := rationalOrdinalReal (kpair (sumLeft empty) (vsucc empty))

/-- **Source:** Jech, Chapter 4, Dedekind completion, pp. 37–39.
**Definition:** The unit cut is the principal cut at one over one.
**Rationale:** It is the multiplicative identity.
**Formalization:** Both coordinates use the first successor ordinal. -/
noncomputable def realOrdinalOne : V := rationalOrdinalReal (kpair (sumLeft (vsucc empty)) (vsucc empty))

/-- **Source:** Jech, Chapter 4, arithmetic of real cuts, pp. 37–39.
**Definition:** A sum cut contains the ordinal rational sums of one
member of each operand. **Rationale:** Sums of rational lower bounds
give the lower bounds of the real sum.
**Formalization:** The witnesses are members of actual rational sets. -/
noncomputable def realOrdinalAdd (x y : V) : V :=
  sep rationalOrdinalSet (fun q => ∃ a, a ∈ˢ rationalOrdinalSet ∧ a ∈ˢ x ∧
    ∃ b, b ∈ˢ rationalOrdinalSet ∧ b ∈ˢ y ∧ q = rationalOrdinalAdd a b)

/-- **Source:** Jech, Chapter 4, arithmetic of real cuts, pp. 37–39.
**Definition:** A negative cut contains the ordinal rationals strictly
below the negative of an excluded rational. **Rationale:** The strict
comparison gives a rounded lower part.
**Formalization:** The excluded point is a member of the rational carrier. -/
noncomputable def realOrdinalNeg (x : V) : V :=
  sep rationalOrdinalSet (fun q => ∃ b, b ∈ˢ rationalOrdinalSet ∧
    ¬ b ∈ˢ x ∧ RationalOrdinalLT q (rationalOrdinalNeg b))

/-- **Source:** Jech, Chapter 4, arithmetic of real cuts, pp. 37–39.
**Statement:** The sum cut consists exactly of sums of the indicated
rational members. **Proof:** The prescribed rational sum belongs to
the carrier by normalization. **Formalization:** The two input cuts
are viewed as sets of rational lower bounds. -/
theorem mem_realOrdinalAdd {x y q : V} : q ∈ˢ realOrdinalAdd x y ↔
    ∃ a, a ∈ˢ rationalOrdinalSet ∧ a ∈ˢ x ∧
      ∃ b, b ∈ˢ rationalOrdinalSet ∧ b ∈ˢ y ∧ q = rationalOrdinalAdd a b := by
  constructor
  · exact fun h => (mem_sep.mp h).2
  · rintro ⟨a, ha, hax, b, hb, hby, rfl⟩
    exact mem_sep.mpr ⟨rationalOrdinalAdd_mem ha hb, a, ha, hax, b, hb, hby, rfl⟩

end Jech.Chapter04
