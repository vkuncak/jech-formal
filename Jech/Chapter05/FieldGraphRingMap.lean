import Jech.Chapter05.FieldGraphEmbeddings

/-!
# Unital ring maps between field graphs

A total function between field carriers that respects the unit and ring
arithmetic is injective. If the difference of two inputs were nonzero
and mapped to zero, multiplying it by its inverse would send one to zero.
The equations for negation and inverse follow from uniqueness in the
target. Thus to construct a field graph embedding it suffices to verify
the additive and multiplicative equations and the two constants.
-/

namespace Jech.Chapter05.IsFieldGraphEmbedding

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
universe u
variable {V : Type u} [SetTheory V]
variable {F G g : V}

/-- **Source:** Jech, Chapter 5, p. 50, field embeddings used to adjoin roots.
**Statement:** An internal function between fields preserving zero, one, addition,
and multiplication is a field embedding.
**Proof:** A nonzero element of its kernel is impossible by the multiplicative inverse law.
Negatives and reciprocals are identified by their characteristic equations in the target.
**Formalization:** The conclusion uses the given graph on the exact source carrier. -/
theorem of_ring_preserves (hF : IsFieldGraph F) (hG : IsFieldGraph G)
    (hg : IsFunctionFrom g (FieldGraph.carrier F) (FieldGraph.carrier G))
    (hz : value g (FieldGraph.zero F) = FieldGraph.zero G)
    (he : value g (FieldGraph.one F) = FieldGraph.one G)
    (ha : ∀ {x y}, x ∈ˢ FieldGraph.carrier F → y ∈ˢ FieldGraph.carrier F →
      value g (FieldGraph.add F x y) = FieldGraph.add G (value g x) (value g y))
    (hm : ∀ {x y}, x ∈ˢ FieldGraph.carrier F → y ∈ˢ FieldGraph.carrier F →
      value g (FieldGraph.mul F x y) = FieldGraph.mul G (value g x) (value g y)) :
    IsFieldGraphEmbedding F G g := by
  have hn {a : V} (hA : a ∈ˢ FieldGraph.carrier F) :
      value g (FieldGraph.neg F a) = FieldGraph.neg G (value g a) := by
    have hv := function_value_mem hg hA
    have hnV := function_value_mem hg (hF.neg_closed hA)
    have hnG := hG.neg_closed hv
    have hsum : FieldGraph.add G (value g a) (value g (FieldGraph.neg F a)) = FieldGraph.zero G := by
      rw [← ha hA (hF.neg_closed hA), hF.add_neg hA, hz]
    have hh := congrArg (FieldGraph.add G (FieldGraph.neg G (value g a))) hsum
    rw [← hG.add_assoc hnG hv hnV, hG.add_comm hnG hv, hG.add_neg hv,
      hG.zero_add hnV, hG.add_zero hnG] at hh
    exact hh
  have hinj {a b : V} (hA : a ∈ˢ FieldGraph.carrier F) (hB : b ∈ˢ FieldGraph.carrier F)
      (hv : value g a = value g b) : a = b := by
    let d := FieldGraph.add F a (FieldGraph.neg F b)
    have hd : d ∈ˢ FieldGraph.carrier F := hF.add_closed hA (hF.neg_closed hB)
    have hdv : value g d = FieldGraph.zero G := by
      change value g (FieldGraph.add F a (FieldGraph.neg F b)) = _
      rw [ha hA (hF.neg_closed hB), hn hB, hv, hG.add_neg (function_value_mem hg hB)]
    have hdz : d = FieldGraph.zero F := by
      apply Classical.byContradiction
      intro hne
      have hh := hm hd (hF.inv_closed hd)
      rw [hF.mul_inv_cancel hd hne, he, hdv, hG.zero_mul (function_value_mem hg (hF.inv_closed hd))] at hh
      exact hG.zero_ne_one hh.symm
    calc
      a = FieldGraph.add F a (FieldGraph.zero F) := (hF.add_zero hA).symm
      _ = FieldGraph.add F a (FieldGraph.add F (FieldGraph.neg F b) b) := by
        rw [hF.add_comm (hF.neg_closed hB) hB, hF.add_neg hB]
      _ = FieldGraph.add F d b := (hF.add_assoc hA (hF.neg_closed hB) hB).symm
      _ = b := by rw [hdz, hF.zero_add hB]
  refine of_preserves hF ⟨hg, ?_⟩ hz he ha hm hn ?_
  · intro a b c hac hbc
    exact hinj (hg.2.1 ▸ mem_dom.mpr ⟨c, hac⟩) (hg.2.1 ▸ mem_dom.mpr ⟨c, hbc⟩)
      ((value_eq_of_pair hg.1 hac).trans (value_eq_of_pair hg.1 hbc).symm)
  · intro a hA
    by_cases hzero : a = FieldGraph.zero F
    · rw [hzero, hF.inv_zero, hz, hG.inv_zero]
    · have hv := function_value_mem hg hA
      have hinv := hF.inv_closed hA
      have hvg := function_value_mem hg hinv
      have hi : value g a ≠ FieldGraph.zero G := by
        intro hh
        exact hzero (hinj hA hF.zero_mem (hh.trans hz.symm))
      have hh := hm hA hinv
      rw [hF.mul_inv_cancel hA hzero, he] at hh
      calc
        value g (FieldGraph.inv F a) =
            FieldGraph.mul G (value g (FieldGraph.inv F a)) (FieldGraph.one G) := (hG.mul_one hvg).symm
        _ = FieldGraph.mul G (value g (FieldGraph.inv F a))
              (FieldGraph.mul G (value g a) (FieldGraph.inv G (value g a))) := by
            rw [hG.mul_inv_cancel hv hi]
        _ = FieldGraph.mul G (FieldGraph.mul G (value g (FieldGraph.inv F a)) (value g a))
               (FieldGraph.inv G (value g a)) := (hG.mul_assoc hvg hv (hG.inv_closed hv)).symm
        _ = FieldGraph.inv G (value g a) := by
            rw [hG.mul_comm hvg hv, ← hh, hG.one_mul (hG.inv_closed hv)]

end Jech.Chapter05.IsFieldGraphEmbedding
