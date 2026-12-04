import Jech.Chapter04.RealOrdinalSignedProducts
import Jech.Chapter02.BoundedGraphs

/-!
# Translations of ordinal real cuts

The translated set is the image under ordinal real addition. An actual
bounded graph represents translation on the entire ordinal real carrier.
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, translations in (10.2), p. 125.
**Definition:** Translate a set by applying ordinal real addition to each point.
**Rationale:** The whole translate is an internal image of the original set.
**Formalization:** The values are cuts over the normalized ordinal rationals. -/
noncomputable def ordinalRealTranslate (t A : V) : V := image (fun x => realOrdinalAdd x t) A

/-- **Source:** Jech, Chapter 10, translations in (10.2), p. 125.
**Definition:** The point translation graph pairs each ordinal real with its translate.
**Rationale:** This gives a set graph for translation of all real points.
**Formalization:** Separation bounds the graph by the square of the real cut carrier. -/
noncomputable def ordinalRealTranslationGraph (t : V) : V :=
  boundedGraph realOrdinalSet realOrdinalSet (fun x => realOrdinalAdd x t)

/-- **Source:** Jech, Chapter 10, inverse translations, pp. 125, 137.
**Statement:** Subtracting the shift from a translated point recovers the original.
**Proof:** Associate the sum and cancel the shift against its negative.
**Formalization:** Both points are members of the ordinal real cut carrier. -/
theorem ordinalRealTranslate_sub_cancel {x t : V} (hx : x ∈ˢ realOrdinalSet) (ht : t ∈ˢ realOrdinalSet) :
    realOrdinalSub (realOrdinalAdd x t) t = x := by
  change realOrdinalAdd (realOrdinalAdd x t) (realOrdinalNeg t) = x
  rw [realOrdinalAdd_assoc, realOrdinalAdd_neg_cancel ht, realOrdinalAdd_zero hx]

/-- **Source:** Jech, Chapter 10, translates in Exercise 10.1, p. 137.
**Statement:** Translation by a real cut sends each real subset into the real carrier.
**Proof:** Every image value is a sum of closed real operations.
**Formalization:** The same cut carrier bounds both the original set and its translate. -/
theorem ordinalRealTranslate_subset {t A : V} (ht : t ∈ˢ realOrdinalSet)
    (hA : A ⊆ˢ realOrdinalSet) : ordinalRealTranslate t A ⊆ˢ realOrdinalSet := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact realOrdinalAdd_mem (hA x hx) ht

/-- **Source:** Jech, Chapter 10, translates in Exercise 10.1, p. 137.
**Statement:** A real cut belongs to a translate exactly when subtracting the shift returns a point in the original set.
**Proof:** Add and subtract the shift to convert the two membership witnesses.
**Formalization:** Image membership is on the exact internal translate. -/
theorem mem_ordinalRealTranslate {t A y : V} (ht : t ∈ˢ realOrdinalSet)
    (hA : A ⊆ˢ realOrdinalSet) (hy : y ∈ˢ realOrdinalSet) :
    y ∈ˢ ordinalRealTranslate t A ↔ realOrdinalSub y t ∈ˢ A := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    rwa [ordinalRealTranslate_sub_cancel (hA x hx) ht]
  · intro h
    exact mem_image.mpr ⟨realOrdinalSub y t, h, (realOrdinalSub_add_cancel hy ht).symm⟩

/-- **Source:** Jech, Chapter 10, translations in (10.2), p. 125.
**Statement:** Translation by a real cut is a bijection of the real carrier.
**Proof:** Common summands cancel and inverse translation supplies every point in the range.
**Formalization:** The bounded translation graph itself is the bijection. -/
theorem ordinalRealTranslationGraph_bijective {t : V} (ht : t ∈ˢ realOrdinalSet) :
    IsBijectionFrom (ordinalRealTranslationGraph t) realOrdinalSet realOrdinalSet := by
  have hfun : IsFunctionFrom (ordinalRealTranslationGraph t) realOrdinalSet realOrdinalSet :=
    boundedGraph_isFunctionFrom (fun _ hx => realOrdinalAdd_mem hx ht)
  refine ⟨hfun, ?_, Subset.antisymm hfun.2.2 ?_⟩
  · intro x y z hx hy
    obtain ⟨hx', _, hzx⟩ := kpair_mem_boundedGraph.mp hx
    obtain ⟨hy', _, hzy⟩ := kpair_mem_boundedGraph.mp hy
    exact realOrdinalAdd_right_cancel hx' hy' ht (hzx.symm.trans hzy)
  · intro y hy
    have hx := realOrdinalAdd_mem hy (realOrdinalNeg_mem ht)
    exact mem_ran.mpr ⟨realOrdinalSub y t, kpair_mem_boundedGraph.mpr
      ⟨hx, hy, (realOrdinalSub_add_cancel hy ht).symm⟩⟩

/-- **Source:** Jech, Chapter 10, translation invariance of interval length, p. 125.
**Statement:** Adding the same shift to both endpoints preserves their difference.
**Proof:** Negate the translated lower endpoint and cancel the two opposite shifts.
**Formalization:** The endpoints, shift and differences use ordinal rational cuts. -/
theorem realOrdinalSub_add_both {a b t : V} (ha : a ∈ˢ realOrdinalSet)
    (ht : t ∈ˢ realOrdinalSet) :
    realOrdinalSub (realOrdinalAdd b t) (realOrdinalAdd a t) = realOrdinalSub b a := by
  change realOrdinalAdd (realOrdinalAdd b t) (realOrdinalNeg (realOrdinalAdd a t)) =
    realOrdinalAdd b (realOrdinalNeg a)
  rw [realOrdinalNeg_add ha ht, realOrdinalAdd_comm (realOrdinalNeg a) (realOrdinalNeg t),
    realOrdinalAdd_assoc, ← realOrdinalAdd_assoc t (realOrdinalNeg t) (realOrdinalNeg a),
    realOrdinalAdd_neg_cancel ht, realOrdinalZero_add (realOrdinalNeg_mem ha)]

end Jech.Chapter10
