import Jech.Chapter04.OrderedFieldGraphMorphisms
import Jech.Chapter04.OrderedFieldGraphRationals

/-!
# Arithmetic of an order isomorphism

Translations and positive scalings are strictly increasing on an ordered
field and onto its carrier. Agreement of their composites on a dense
subfield then forces agreement on the entire field.
-/

namespace Jech.Chapter04.OrderedFieldGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem monotone_agree_dense {F G D : V} {f g : V → V}
    (hF : IsOrderedFieldGraph F) (hG : IsOrderedFieldGraph G)
    (hD : IsDenseSubset (lt F) (carrier F) D)
    (hf : ∀ {x}, x ∈ˢ carrier F → f x ∈ˢ carrier G)
    (hg : ∀ {x}, x ∈ˢ carrier F → g x ∈ˢ carrier G)
    (hfmono : ∀ {x y}, x ∈ˢ carrier F → y ∈ˢ carrier F → lt F x y → lt G (f x) (f y))
    (hgmono : ∀ {x y}, x ∈ˢ carrier F → y ∈ˢ carrier F → lt F x y → lt G (g x) (g y))
    (hgonto : ∀ {z}, z ∈ˢ carrier G → ∃ y, y ∈ˢ carrier F ∧ g y = z)
    (hd : ∀ {d}, d ∈ˢ D → f d = g d)
    {x : V} (hx : x ∈ˢ carrier F) : f x = g x := by
  obtain ⟨y, hy, hyx⟩ := hgonto (hf hx)
  rcases hF.trichotomy hx hy with hxy | rfl | hyx'
  · obtain ⟨d, hDmem, hxd, hdy⟩ := hD.2 x hx y hy hxy
    have hdF := hD.1 d hDmem
    have hleft := hfmono hx hdF hxd
    have hright := hgmono hdF hy hdy
    rw [hd hDmem] at hleft
    rw [hyx] at hright
    exact (hG.asymm (hf hx) (hg hdF) hleft hright).elim
  · exact hyx.symm
  · obtain ⟨d, hDmem, hyd, hdx⟩ := hD.2 y hy x hx hyx'
    have hdF := hD.1 d hDmem
    have hleft := hgmono hy hdF hyd
    have hright := hfmono hdF hx hdx
    rw [hyx, ← hd hDmem] at hleft
    exact (hG.asymm (hf hx) (hf hdF) hleft hright).elim

private theorem map_left_of_dense {F G D g : V} {opF opG : V → V}
    (hF : IsOrderedFieldGraph F) (hG : IsOrderedFieldGraph G)
    (hg : IsOrderIsomorphism (lt F) (lt G) (carrier F) (carrier G) g)
    (hD : IsDenseSubset (lt F) (carrier F) D)
    (hFm : ∀ {x}, x ∈ˢ carrier F → opF x ∈ˢ carrier F)
    (hGm : ∀ {y}, y ∈ˢ carrier G → opG y ∈ˢ carrier G)
    (hFmono : ∀ {x y}, x ∈ˢ carrier F → y ∈ˢ carrier F → lt F x y → lt F (opF x) (opF y))
    (hGmono : ∀ {x y}, x ∈ˢ carrier G → y ∈ˢ carrier G → lt G x y → lt G (opG x) (opG y))
    (hGonto : ∀ {z}, z ∈ˢ carrier G → ∃ y, y ∈ˢ carrier G ∧ opG y = z)
    (hDmap : ∀ {d}, d ∈ˢ D → value g (opF d) = opG (value g d))
    {x : V} (hx : x ∈ˢ carrier F) :
    value g (opF x) = opG (value g x) := by
  have hm {y : V} (hy : y ∈ˢ carrier F) := function_value_mem hg.1.1 hy
  refine monotone_agree_dense hF hG hD (fun hy => hm (hFm hy)) (fun hy => hGm (hm hy))
    (fun hy hz hyz => (hg.2 _ (hFm hy) _ (hFm hz)).mp (hFmono hy hz hyz))
    (fun hy hz hyz => hGmono (hm hy) (hm hz) ((hg.2 _ hy _ hz).mp hyz)) ?_ hDmap hx
  intro z hz
  obtain ⟨w, hw, hzw⟩ := hGonto hz
  obtain ⟨y, hy, hgy⟩ := surjection_value_surjective ⟨hg.1.1, hg.1.2.2⟩ hw
  exact ⟨y, hy, (congrArg opG hgy).trans hzw⟩

private theorem add_zero_left {F x : V} (hF : IsOrderedFieldGraph F) (hx : x ∈ˢ carrier F) :
    add F (zero F) x = x :=
  (hF.add_comm hF.zero_mem hx).trans (hF.add_zero hx)

private theorem mul_one_left {F x : V} (hF : IsOrderedFieldGraph F) (hx : x ∈ˢ carrier F) :
    mul F (one F) x = x :=
  (hF.mul_comm hF.one_mem hx).trans (hF.mul_one hx)

private theorem neg_eq_of_add_eq_zero {F x y : V} (hF : IsOrderedFieldGraph F)
    (hx : x ∈ˢ carrier F) (hy : y ∈ˢ carrier F) (h : add F y x = zero F) :
    y = neg F x := by
  rw [← add_neg_cancel_right hF hy hx, h, add_zero_left hF (hF.neg_closed hx)]

private theorem neg_neg_field {F x : V} (hF : IsOrderedFieldGraph F) (hx : x ∈ˢ carrier F) :
    neg F (neg F x) = x :=
  (neg_eq_of_add_eq_zero hF (hF.neg_closed hx) hx
    ((hF.add_comm hx (hF.neg_closed hx)).trans (hF.neg_add_cancel hx))).symm

private theorem neg_positive {F x : V} (hF : IsOrderedFieldGraph F) (hx : x ∈ˢ carrier F)
    (h : lt F x (zero F)) : lt F (zero F) (neg F x) := by
  have ht := hF.add_lt_add_left hx hF.zero_mem (hF.neg_closed hx) h
  rw [hF.neg_add_cancel hx, hF.add_zero (hF.neg_closed hx)] at ht
  exact ht

private theorem mul_neg_left {F x y : V} (hF : IsOrderedFieldGraph F)
    (hx : x ∈ˢ carrier F) (hy : y ∈ˢ carrier F) :
    mul F (neg F x) y = neg F (mul F x y) := by
  rw [hF.mul_comm (hF.neg_closed hx) hy, mul_neg_right hF hy hx, hF.mul_comm hy hx]

private theorem translate_onto {F a z : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (hz : z ∈ˢ carrier F) :
    ∃ y, y ∈ˢ carrier F ∧ add F a y = z := by
  have hna := hF.neg_closed ha
  refine ⟨add F (neg F a) z, hF.add_closed hna hz, ?_⟩
  rw [← hF.add_assoc ha hna hz, hF.add_comm ha hna, hF.neg_add_cancel ha, add_zero_left hF hz]

private theorem scale_onto {F a z : V} (hF : IsOrderedFieldGraph F)
    (ha : a ∈ˢ carrier F) (ha₀ : a ≠ zero F) (hz : z ∈ˢ carrier F) :
    ∃ y, y ∈ˢ carrier F ∧ mul F a y = z := by
  have hna := hF.inv_closed ha
  refine ⟨mul F (inv F a) z, hF.mul_closed hna hz, ?_⟩
  rw [← hF.mul_assoc ha hna hz, hF.mul_inv_cancel ha ha₀, mul_one_left hF hz]

private theorem map_translate {F G D g a : V}
    (hF : IsOrderedFieldGraph F) (hG : IsOrderedFieldGraph G)
    (hg : IsOrderIsomorphism (lt F) (lt G) (carrier F) (carrier G) g)
    (hD : IsDenseSubset (lt F) (carrier F) D)
    (ha : a ∈ˢ carrier F)
    (hmap : ∀ {d}, d ∈ˢ D → value g (add F a d) = add G (value g a) (value g d))
    {x : V} (hx : x ∈ˢ carrier F) :
    value g (add F a x) = add G (value g a) (value g x) :=
  let haG := function_value_mem hg.1.1 ha
  map_left_of_dense hF hG hg hD (hF.add_closed ha) (hG.add_closed haG)
    (fun hb hc => hF.add_lt_add_left hb hc ha) (fun hb hc => hG.add_lt_add_left hb hc haG)
    (translate_onto hG haG) hmap hx

private theorem map_positive_scale {F G D g a : V}
    (hF : IsOrderedFieldGraph F) (hG : IsOrderedFieldGraph G)
    (hg : IsOrderIsomorphism (lt F) (lt G) (carrier F) (carrier G) g)
    (hD : IsDenseSubset (lt F) (carrier F) D)
    (hz : value g (zero F) = zero G)
    (ha : a ∈ˢ carrier F) (hpos : lt F (zero F) a)
    (hmap : ∀ {d}, d ∈ˢ D → value g (mul F a d) = mul G (value g a) (value g d))
    {x : V} (hx : x ∈ˢ carrier F) :
    value g (mul F a x) = mul G (value g a) (value g x) := by
  have haG := function_value_mem hg.1.1 ha
  have hposG := (hg.2 _ hF.zero_mem _ ha).mp hpos
  rw [hz] at hposG
  have ha₀ : value g a ≠ zero G := fun h => hG.irrefl hG.zero_mem (h ▸ hposG)
  exact map_left_of_dense hF hG hg hD (hF.mul_closed ha) (hG.mul_closed haG)
    (fun hb hc => mul_lt_mul_pos hF hb hc ha hpos)
    (fun hb hc => mul_lt_mul_pos hG hb hc haG hposG) (scale_onto hG haG ha₀) hmap hx

private theorem map_scale_of_positive {F G g a x : V}
    (hF : IsOrderedFieldGraph F) (hG : IsOrderedFieldGraph G)
    (hm : ∀ {y}, y ∈ˢ carrier F → value g y ∈ˢ carrier G)
    (hz : value g (zero F) = zero G)
    (hn : ∀ {y}, y ∈ˢ carrier F → value g (neg F y) = neg G (value g y))
    (hx : x ∈ˢ carrier F) (ha : a ∈ˢ carrier F)
    (hpos : lt F (zero F) a → value g (mul F a x) = mul G (value g a) (value g x))
    (hneg : lt F (zero F) (neg F a) →
      value g (mul F (neg F a) x) = mul G (value g (neg F a)) (value g x)) :
    value g (mul F a x) = mul G (value g a) (value g x) := by
  rcases hF.trichotomy hF.zero_mem ha with hap | rfl | han
  · exact hpos hap
  · rw [hF.mul_comm hF.zero_mem hx, mul_zero hF hx, hz, hG.mul_comm hG.zero_mem (hm hx), mul_zero hG (hm hx)]
  · have hna := hF.neg_closed ha
    have h := hneg (neg_positive hF ha han)
    calc
      value g (mul F a x) = value g (neg F (mul F (neg F a) x)) := by
        rw [← mul_neg_left hF hna hx, neg_neg_field hF ha]
      _ = neg G (mul G (value g (neg F a)) (value g x)) := by rw [hn (hF.mul_closed hna hx), h]
      _ = mul G (value g a) (value g x) := by
        rw [← mul_neg_left hG (hm hna) (hm hx), hn ha, neg_neg_field hG (hm ha)]

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Statement:** An order isomorphism of ordered fields preserves arithmetic if it
preserves the constants and preserves addition and multiplication on a dense subset
closed under negation.
**Proof:** Compare translations and positive scalings on the dense subset, first
with the fixed argument in that subset and then with an arbitrary fixed argument.
Cancellation recovers preservation of additive and multiplicative inverses.
**Formalization:** The same internal bijection is the witness for the embedding. -/
theorem orderIsomorphism_preserves_arithmetic_of_dense {F G D g : V}
    (hF : IsOrderedFieldGraph F) (hG : IsOrderedFieldGraph G)
    (hg : IsOrderIsomorphism (lt F) (lt G) (carrier F) (carrier G) g)
    (hD : IsDenseSubset (lt F) (carrier F) D)
    (hz : value g (zero F) = zero G) (ho : value g (one F) = one G)
    (hnegD : ∀ {x}, x ∈ˢ D → neg F x ∈ˢ D)
    (haddD : ∀ {x y}, x ∈ˢ D → y ∈ˢ D → value g (add F x y) = add G (value g x) (value g y))
    (hmulD : ∀ {x y}, x ∈ˢ D → y ∈ˢ D → value g (mul F x y) = mul G (value g x) (value g y)) :
    IsOrderedFieldGraphEmbedding F G g := by
  have hm {x : V} (hx : x ∈ˢ carrier F) := function_value_mem hg.1.1 hx
  have haD {a x : V} (ha : a ∈ˢ D) (hx : x ∈ˢ carrier F) :=
    map_translate hF hG hg hD (hD.1 a ha) (haddD ha) hx
  have ha {a x : V} (ha : a ∈ˢ carrier F) (hx : x ∈ˢ carrier F) : value g (add F a x) =
      add G (value g a) (value g x) := by
    apply map_translate hF hG hg hD ha _ hx
    intro d hd
    rw [hF.add_comm ha (hD.1 d hd), haD hd ha, hG.add_comm (hm (hD.1 d hd)) (hm ha)]
  have hn {x : V} (hx : x ∈ˢ carrier F) : value g (neg F x) = neg G (value g x) := by
    apply neg_eq_of_add_eq_zero hG (hm hx) (hm (hF.neg_closed hx))
    rw [← ha (hF.neg_closed hx) hx, hF.neg_add_cancel hx, hz]
  have hmDpos {a x : V} (ha : a ∈ˢ D) (hp : lt F (zero F) a) (hx : x ∈ˢ carrier F) :=
    map_positive_scale hF hG hg hD hz (hD.1 a ha) hp (hmulD ha) hx
  have hmD {a x : V} (ha : a ∈ˢ D) (hx : x ∈ˢ carrier F) :=
    map_scale_of_positive hF hG hm hz hn hx (hD.1 a ha)
      (fun hp => hmDpos ha hp hx) (fun hp => hmDpos (hnegD ha) hp hx)
  have hmpos {a x : V} (ha : a ∈ˢ carrier F) (hp : lt F (zero F) a) (hx : x ∈ˢ carrier F) :
      value g (mul F a x) = mul G (value g a) (value g x) := by
    apply map_positive_scale hF hG hg hD hz ha hp _ hx
    intro d hd
    rw [hF.mul_comm ha (hD.1 d hd), hmD hd ha, hG.mul_comm (hm (hD.1 d hd)) (hm ha)]
  have hmul {a x : V} (ha : a ∈ˢ carrier F) (hx : x ∈ˢ carrier F) :=
    map_scale_of_positive hF hG hm hz hn hx ha
      (fun hp => hmpos ha hp hx) (fun hp => hmpos (hF.neg_closed ha) hp hx)
  refine ⟨⟨⟨hg.1.1, hg.1.2.1⟩, hg.2⟩, hz, ho, ha, hmul, hn, ?_⟩
  intro x hx
  by_cases hx₀ : x = zero F
  · rw [hx₀, hF.inv_zero, hz, hG.inv_zero]
  · have hix := hF.inv_closed hx
    have hxG := hm hx
    have hixG := hm hix
    have hxG₀ : value g x ≠ zero G := fun he =>
      hx₀ (bijection_value_injective hg.1 hx hF.zero_mem (he.trans hz.symm))
    have hmulx : mul G (value g x) (value g (inv F x)) = one G := by
      rw [← hmul hx hix, hF.mul_inv_cancel hx hx₀, ho]
    calc
      value g (inv F x) = mul G (value g (inv F x)) (one G) := (hG.mul_one hixG).symm
      _ = inv G (value g x) := by
        rw [← hG.mul_inv_cancel hxG hxG₀, ← hG.mul_assoc hixG hxG (hG.inv_closed hxG),
          hG.mul_comm hixG hxG, hmulx, mul_one_left hG (hG.inv_closed hxG)]

end Jech.Chapter04.OrderedFieldGraph
