import Jech.Chapter04.DenseOrders
import Jech.Chapter04.OrderedFieldGraphs
import Jech.Chapter05.GraphLinearFunctionals

/-!
# One-vector domination over a complete ordered field

For a dominated functional $f$ on $W$, a proposed value $c$ at a new
vector $v$ must lie between every $f(w)-p(w-v)$ and every
$p(u+v)-f(u)$. The old domination and subadditivity put each lower
bound below each upper bound. Order completeness supplies the supremum
of the set of lower bounds.

The inequalities then control the value at $w+av$. For positive $a$,
use the upper bound at $a^{-1}w$. For negative $a$, use the lower bound
at $(-a)^{-1}w$. Each positive multiplier permits application of the
homogeneity of $p$. The coefficient zero uses the old domination
directly.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter04
open VectorSpaceGraph

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, sublinear bounds in Hahn–Banach, p. 50.
**Definition:** A scalar-valued graph is sublinear when it is subadditive and
homogeneous for nonnegative scalar multiplication.
**Rationale:** These are the bounds used when a functional is extended.
**Formalization:** The function and both operation arguments use the coded carriers. -/
structure IsGraphSublinear (S : V) (r : V → V → Prop) (p : V) : Prop where
  function : IsFunctionFrom p (carrier S) (FieldGraph.carrier (scalarField S))
  subadd : ∀ {x y}, x ∈ˢ carrier S → y ∈ˢ carrier S →
    OrderLE r (value p (add S x y)) (FieldGraph.add (scalarField S) (value p x) (value p y))
  homogeneous : ∀ {a x}, a ∈ˢ FieldGraph.carrier (scalarField S) →
    OrderLE r (FieldGraph.zero (scalarField S)) a → x ∈ˢ carrier S →
      value p (smul S a x) = FieldGraph.mul (scalarField S) a (value p x)

/-- **Source:** Jech, Chapter 5, domination in Hahn–Banach, p. 50.
**Definition:** A graph is dominated on a set when its value at each point is at most the bound's value.
**Rationale:** This condition is preserved by the extension.
**Formalization:** The order is the non-strict form of the scalar comparison. -/
def GraphFunctionalDominated (r : V → V → Prop) (f p W : V) : Prop :=
  ∀ x, x ∈ˢ W → OrderLE r (value f x) (value p x)

namespace VectorSpaceGraph

variable {S : V} {r : V → V → Prop}
local notation "F" => scalarField S
local notation "K" => FieldGraph.carrier F
local notation "k₀" => FieldGraph.zero F
local notation "k₁" => FieldGraph.one F
local notation:65 a:65 " +ₖ " b:66 => FieldGraph.add F a b
local notation:70 a:70 " *ₖ " b:71 => FieldGraph.mul F a b
local notation:75 "−ₖ" a:75 => FieldGraph.neg F a
local notation:65 a:65 " -ₖ " b:66 => a +ₖ (−ₖ b)
local notation:65 x:65 " +ᵥ " y:66 => add S x y
local notation:65 x:65 " -ᵥ " y:66 => x +ᵥ neg S y
local notation:70 a:71 " •ᵥ " x:70 => smul S a x
local notation "OrderedScalars" =>
  IsOrderedFieldOn r K k₀ k₁ (FieldGraph.add F) (FieldGraph.mul F) (FieldGraph.neg F) (FieldGraph.inv F)

private theorem scalar_add_left_cancel (hS : IsVectorSpaceGraph S) {a b c : V}
    (ha : a ∈ˢ K) (hb : b ∈ˢ K) (hc : c ∈ˢ K) (he : a +ₖ b = a +ₖ c) : b = c := by
  have hF := hS.scalars
  have hn := hF.neg_closed ha
  have hh := congrArg (FieldGraph.add F (−ₖ a)) he
  rwa [← hF.add_assoc hn ha hb, ← hF.add_assoc hn ha hc, hF.add_comm hn ha, hF.add_neg ha,
    hF.zero_add hb, hF.zero_add hc] at hh

/-- **Source:** Jech, Chapter 5, scalar identities in Hahn–Banach, p. 50.
**Statement:** If two scalars add to zero, each is the additive inverse of the other.
**Proof:** Cancel the common summand from the two equations giving zero.
**Formalization:** All scalar operations are read from the vector space's field code. -/
theorem scalar_eq_neg_of_add_eq_zero (hS : IsVectorSpaceGraph S) {a b : V} (ha : a ∈ˢ K) (hb : b ∈ˢ K)
    (he : a +ₖ b = k₀) : b = −ₖ a :=
  scalar_add_left_cancel hS ha hb (hS.scalars.neg_closed ha) (he.trans (hS.scalars.add_neg ha).symm)

/-- **Source:** Jech, Chapter 5, scalar identities in Hahn–Banach, p. 50.
**Statement:** Negating a scalar twice recovers the scalar.
**Proof:** The original scalar adds to its negative to give zero, which determines the inverse.
**Formalization:** This is equality in the actual scalar carrier. -/
theorem scalar_neg_neg (hS : IsVectorSpaceGraph S) {a : V} (ha : a ∈ˢ K) :
    −ₖ (−ₖ a) = a := by
  have hF := hS.scalars
  exact (scalar_eq_neg_of_add_eq_zero hS (hF.neg_closed ha) ha
    ((hF.add_comm (hF.neg_closed ha) ha).trans (hF.add_neg ha))).symm

/-- **Source:** Jech, Chapter 5, scalar multiplication in Hahn–Banach, p. 50.
**Statement:** Negating one scalar factor negates the product.
**Proof:** Distribute multiplication over the sum of a scalar and its negative, then use uniqueness of the additive inverse.
**Formalization:** Both factors and their product lie in the coded scalar field. -/
theorem scalar_neg_mul (hS : IsVectorSpaceGraph S) {a b : V} (ha : a ∈ˢ K) (hb : b ∈ˢ K) :
    (−ₖ a) *ₖ b = −ₖ (a *ₖ b) := by
  have hF := hS.scalars
  apply scalar_eq_neg_of_add_eq_zero hS (hF.mul_closed ha hb) (hF.mul_closed (hF.neg_closed ha) hb)
  rw [← hF.add_mul ha (hF.neg_closed ha) hb, hF.add_neg ha, hF.zero_mul hb]

private theorem scalar_mul_neg (hS : IsVectorSpaceGraph S) {a b : V} (ha : a ∈ˢ K) (hb : b ∈ˢ K) :
    a *ₖ (−ₖ b) = −ₖ (a *ₖ b) := by
  rw [hS.scalars.mul_comm ha (hS.scalars.neg_closed hb), scalar_neg_mul hS hb ha, hS.scalars.mul_comm hb ha]

private theorem scale_neg (hS : IsVectorSpaceGraph S) {a x : V} (ha : a ∈ˢ K) (hx : x ∈ˢ carrier S) :
    a •ᵥ neg S x = neg S (a •ᵥ x) := by
  have hE := hS.toIsVectorSpaceOn
  have hv := hE.smul_closed ha hx
  apply hE.add_left_cancel hv (hE.smul_closed ha (hE.neg_closed hx)) (hE.neg_closed hv)
  rw [hE.add_neg hv, ← hE.smul_add ha hx (hE.neg_closed hx), hE.add_neg hx, hE.smul_zero ha]

private theorem add_mono_right (hS : IsVectorSpaceGraph S) (hO : OrderedScalars) {a b c : V}
    (ha : a ∈ˢ K) (hb : b ∈ˢ K) (hc : c ∈ˢ K) (h : OrderLE r a b) : OrderLE r (a +ₖ c) (b +ₖ c) := by
  rcases h with h | rfl
  · rw [hS.scalars.add_comm ha hc, hS.scalars.add_comm hb hc]
    exact Or.inl (hO.add_lt_add_left ha hb hc h)
  · exact Or.inr rfl

private theorem le_sub_iff (hS : IsVectorSpaceGraph S) (hO : OrderedScalars) {a b c : V}
    (ha : a ∈ˢ K) (hb : b ∈ˢ K) (hc : c ∈ˢ K) :
    OrderLE r a (c -ₖ b) ↔ OrderLE r (a +ₖ b) c := by
  have hF := hS.scalars
  have hnb := hF.neg_closed hb
  constructor
  · intro h
    have hh := add_mono_right hS hO ha (hF.add_closed hc hnb) hb h
    rwa [hF.add_assoc hc hnb hb, hF.add_comm hnb hb, hF.add_neg hb, hF.add_zero hc] at hh
  · intro h
    have hh := add_mono_right hS hO (hF.add_closed ha hb) hc hnb h
    rwa [hF.add_assoc ha hb hnb, hF.add_neg hb, hF.add_zero ha] at hh

private theorem sub_le_iff (hS : IsVectorSpaceGraph S) (hO : OrderedScalars) {a b c : V}
    (ha : a ∈ˢ K) (hb : b ∈ˢ K) (hc : c ∈ˢ K) :
    OrderLE r (a -ₖ b) c ↔ OrderLE r a (c +ₖ b) := by
  have hF := hS.scalars
  have hnb := hF.neg_closed hb
  constructor
  · intro h
    have hh := add_mono_right hS hO (hF.add_closed ha hnb) hc hb h
    rwa [hF.add_assoc ha hnb hb, hF.add_comm hnb hb, hF.add_neg hb, hF.add_zero ha] at hh
  · intro h
    have hh := add_mono_right hS hO ha (hF.add_closed hc hb) hnb h
    rwa [hF.add_assoc hc hb hnb, hF.add_neg hb, hF.add_zero hc] at hh

/-- **Source:** Jech, Chapter 5, the negative coefficient case of Hahn–Banach, p. 50.
**Statement:** The negative of a negative scalar is positive.
**Proof:** Translate the strict comparison by the negative scalar.
**Formalization:** Positivity is expressed by the given order on the coded scalar carrier. -/
theorem scalar_zero_lt_neg (hS : IsVectorSpaceGraph S) (hO : OrderedScalars) {a : V}
    (ha : a ∈ˢ K) (h : r a k₀) : r k₀ (−ₖ a) := by
  have hF := hS.scalars
  have hh := hO.add_lt_add_left ha hF.zero_mem (hF.neg_closed ha) h
  rwa [hF.add_comm (hF.neg_closed ha) ha, hF.add_neg ha, hF.add_zero (hF.neg_closed ha)] at hh

/-- **Source:** Jech, Chapter 5, ordered scalar multiplication in Hahn–Banach, p. 50.
**Statement:** Multiplication by a positive scalar preserves non-strict comparison.
**Proof:** A strict inequality gives a positive difference, whose product with the multiplier is positive.
Equality is preserved by the operation.
**Formalization:** Multiplication and the order are evaluated on the declared scalar carrier. -/
theorem scalar_mul_mono_pos (hS : IsVectorSpaceGraph S) (hO : OrderedScalars) {a b c : V}
    (ha : a ∈ˢ K) (hb : b ∈ˢ K) (hc : c ∈ˢ K) (hpos : r k₀ c) (hab : OrderLE r a b) :
    OrderLE r (c *ₖ a) (c *ₖ b) := by
  rcases hab with hab | rfl
  · have hF := hS.scalars
    have hna := hF.neg_closed ha
    have hdiff : r k₀ (b -ₖ a) := by
      have hh := hO.add_lt_add_left ha hb hna hab
      rwa [hF.add_comm hna ha, hF.add_neg ha, hF.add_comm hna hb] at hh
    have hh := hO.mul_pos hc (hF.add_closed hb hna) hpos hdiff
    change r k₀ (c *ₖ (b -ₖ a)) at hh
    rw [hF.mul_add hc hb hna, scalar_mul_neg hS hc ha] at hh
    have hca := hF.mul_closed hc ha
    have hcb := hF.mul_closed hc hb
    have hnca := hF.neg_closed hca
    have hh' := hO.add_lt_add_left hF.zero_mem (hF.add_closed hcb hnca) hca hh
    rw [hF.add_zero hca, ← hF.add_assoc hca hcb hnca, hF.add_comm hca hcb,
      hF.add_assoc hcb hca hnca, hF.add_neg hca, hF.add_zero hcb] at hh'
    exact Or.inl hh'
  · exact Or.inr rfl

/-- **Source:** Jech, Chapter 5, compatible restrictions in the Hahn–Banach step, p. 50.
**Statement:** Every lower restriction on the new value lies below every upper restriction.
**Proof:** Old domination and subadditivity bound the sum of two old values by the sum of
the bound at their differences with the adjoined vector. Translate the resulting inequality.
**Formalization:** The inequalities and their translations use operations of the given ordered scalar field. -/
theorem hahnBanach_lower_le_upper {W f p v w u : V} (hS : IsVectorSpaceGraph S) (hO : OrderedScalars)
    (hf : IsGraphLinearFunctional S W f) (hp : IsGraphSublinear S r p)
    (hdom : GraphFunctionalDominated r f p W) (hv : v ∈ˢ carrier S) (hw : w ∈ˢ W) (hu : u ∈ˢ W) :
    OrderLE r (value f w -ₖ value p (w -ᵥ v)) (value p (u +ᵥ v) -ₖ value f u) := by
  have hE := hS.toIsVectorSpaceOn
  have hF := hS.scalars
  have hw' := hf.subspace.subset w hw
  have hu' := hf.subspace.subset u hu
  have hnv := hE.neg_closed hv
  have hwm := hE.add_closed hw' hnv
  have hup := hE.add_closed hu' hv
  have hfw := function_value_mem hf.function hw
  have hfu := function_value_mem hf.function hu
  have hpwm := function_value_mem hp.function hwm
  have hpup := function_value_mem hp.function hup
  have hd := hdom _ (hf.subspace.add_mem hw hu)
  rw [hf.map_add hw hu] at hd
  have hs := hp.subadd hwm hup
  have hvect : (w -ᵥ v) +ᵥ (u +ᵥ v) = w +ᵥ u := by
    rw [hE.add_interchange hw' hnv hu' hv, hE.neg_add hv, hE.add_zero (hE.add_closed hw' hu')]
  rw [hvect] at hs
  have hsum := hO.le_trans (hF.add_closed hfw hfu)
    (function_value_mem hp.function (hE.add_closed hw' hu')) (hF.add_closed hpwm hpup) hd hs
  have hneg := hF.neg_closed hpwm
  apply (le_sub_iff hS hO (hF.add_closed hfw hneg) hfu hpup).mpr
  rw [hF.add_assoc hfw hneg hfu, hF.add_comm hneg hfu, ← hF.add_assoc hfw hfu hneg]
  apply (sub_le_iff hS hO (hF.add_closed hfw hfu) hpwm hpup).mpr
  rw [hF.add_comm hpup hpwm]
  exact hsum

/-- **Source:** Jech, Chapter 5, existence of an admissible value in Hahn–Banach, p. 50.
**Statement:** In a complete ordered scalar field, there is a value satisfying every lower and upper restriction.
**Proof:** Take the supremum of the nonempty set of lower restrictions, bounded by every upper restriction.
**Formalization:** The bounded family is an actual image of the old vector domain. -/
theorem hahnBanach_admissible_value {W f p v : V} (hS : IsVectorSpaceGraph S) (hO : OrderedScalars)
    (hComplete : IsCompleteOrderOn r K) (hf : IsGraphLinearFunctional S W f) (hp : IsGraphSublinear S r p)
    (hdom : GraphFunctionalDominated r f p W) (hv : v ∈ˢ carrier S) :
    ∃ c, c ∈ˢ K ∧ ∀ w, w ∈ˢ W →
      OrderLE r (value f w -ₖ value p (w -ᵥ v)) c ∧
        OrderLE r c (value p (w +ᵥ v) -ₖ value f w) := by
  let L := image (fun w => value f w -ₖ value p (w -ᵥ v)) W
  have hE := hS.toIsVectorSpaceOn
  have hF := hS.scalars
  have hLK : L ⊆ˢ K := by
    intro a ha
    obtain ⟨w, hw, rfl⟩ := mem_image.mp ha
    exact hF.add_closed (function_value_mem hf.function hw)
      (hF.neg_closed (function_value_mem hp.function
        (hE.add_closed (hf.subspace.subset w hw) (hE.neg_closed hv))))
  have hne : ∃ a, a ∈ˢ L := ⟨_, mem_image.mpr ⟨zero S, hf.subspace.zero_mem, rfl⟩⟩
  have hub (u : V) (hu : u ∈ˢ W) : IsUpperBoundOf r K L (value p (u +ᵥ v) -ₖ value f u) := by
    refine ⟨hF.add_closed (function_value_mem hp.function (hE.add_closed (hf.subspace.subset u hu) hv))
      (hF.neg_closed (function_value_mem hf.function hu)), ?_⟩
    intro a ha
    obtain ⟨w, hw, rfl⟩ := mem_image.mp ha
    exact Or.comm.mp (hahnBanach_lower_le_upper hS hO hf hp hdom hv hw hu)
  obtain ⟨c, hc⟩ := hComplete.supremum L hLK hne ⟨_, hub _ hf.subspace.zero_mem⟩
  exact ⟨c, hc.1.1, fun w hw =>
    ⟨Or.comm.mp (hc.1.2 _ (mem_image.mpr ⟨w, hw, rfl⟩)), Or.comm.mp (hc.2 _ (hub w hw))⟩⟩

/-- **Source:** Jech, Chapter 5, the two sign cases in the Hahn–Banach extension, p. 50.
**Statement:** An admissible value gives a dominated value at every represented vector.
**Proof:** Scale the upper restriction for a positive coefficient and the lower restriction for a negative one.
The zero coefficient uses the old domination directly.
**Formalization:** Both sign cases use ordered-scalar multiplication and homogeneity only at positive scalars. -/
theorem hahnBanach_formula_dominated {W f p v c w a : V}
    (hS : IsVectorSpaceGraph S) (hO : OrderedScalars)
    (hf : IsGraphLinearFunctional S W f) (hp : IsGraphSublinear S r p)
    (hdom : GraphFunctionalDominated r f p W) (hv : v ∈ˢ carrier S) (hc : c ∈ˢ K)
    (hbounds : ∀ t, t ∈ˢ W →
      OrderLE r (value f t -ₖ value p (t -ᵥ v)) c ∧
        OrderLE r c (value p (t +ᵥ v) -ₖ value f t))
    (hw : w ∈ˢ W) (ha : a ∈ˢ K) : OrderLE r (value f w +ₖ a *ₖ c) (value p (w +ᵥ a •ᵥ v)) := by
  have hE := hS.toIsVectorSpaceOn
  have hF := hS.scalars
  have hw' := hf.subspace.subset w hw
  have hfw := function_value_mem hf.function hw
  rcases hO.trichotomy hF.zero_mem ha with hpos | rfl | hneg
  · let t := FieldGraph.inv F a •ᵥ w
    have hne := (hO.ne_of_lt hF.zero_mem hpos).symm
    have ht : t ∈ˢ W := hf.subspace.smul_mem (hF.inv_closed ha) hw
    have ht' := hf.subspace.subset t ht
    have htc := hE.add_closed ht' hv
    have hft := function_value_mem hf.function ht
    have hpt := function_value_mem hp.function htc
    have hback : a •ᵥ t = w := by
      dsimp only [t]
      rw [← hE.mul_smul ha (hF.inv_closed ha) hw', hF.mul_inv_cancel ha hne, hE.one_smul hw']
    have hlinear := hf.map_smul ha ht
    have hhom := hp.homogeneous ha (Or.inl hpos) htc
    have hb := (le_sub_iff hS hO hc hft hpt).mp (hbounds t ht).2
    have hs := scalar_mul_mono_pos hS hO (hF.add_closed hc hft) hpt ha hpos hb
    rw [hF.mul_add ha hc hft, ← hlinear, hback, ← hhom, hE.smul_add ha ht' hv, hback,
      hF.add_comm (hF.mul_closed ha hc) hfw] at hs
    exact hs
  · rw [hF.zero_mul hc, hF.add_zero hfw, hE.zero_smul hv, hE.add_zero hw']
    exact hdom w hw
  · let b := −ₖ a
    let t := FieldGraph.inv F b •ᵥ w
    have hb : b ∈ˢ K := hF.neg_closed ha
    have hbpos : r k₀ b := scalar_zero_lt_neg hS hO ha hneg
    have hbne := (hO.ne_of_lt hF.zero_mem hbpos).symm
    have ht : t ∈ˢ W := hf.subspace.smul_mem (hF.inv_closed hb) hw
    have ht' := hf.subspace.subset t ht
    have htc := hE.add_closed ht' (hE.neg_closed hv)
    have hft := function_value_mem hf.function ht
    have hpt := function_value_mem hp.function htc
    have hback : b •ᵥ t = w := by
      dsimp only [t]
      rw [← hE.mul_smul hb (hF.inv_closed hb) hw', hF.mul_inv_cancel hb hbne, hE.one_smul hw']
    have hba : (−ₖ b) = a := scalar_neg_neg hS ha
    have hvec : b •ᵥ (t -ᵥ v) = w +ᵥ a •ᵥ v := by
      rw [hE.smul_add hb ht' (hE.neg_closed hv), hback, scale_neg hS hb hv,
        ← hE.neg_smul hb hv, hba]
    have hlinear := hf.map_smul hb ht
    have hhom := hp.homogeneous hb (Or.inl hbpos) htc
    have hc' := (sub_le_iff hS hO hft hpt hc).mp (hbounds t ht).1
    have hs := scalar_mul_mono_pos hS hO hft (hF.add_closed hc hpt) hb hbpos hc'
    rw [hF.mul_add hb hc hpt, ← hlinear, hback, ← hhom, hvec,
      hF.add_comm (hF.mul_closed hb hc)
        (function_value_mem hp.function (hE.add_closed hw' (hE.smul_closed ha hv)))] at hs
    have hgoal := (sub_le_iff hS hO hfw (hF.mul_closed hb hc)
      (function_value_mem hp.function (hE.add_closed hw' (hE.smul_closed ha hv)))).mpr hs
    rwa [← scalar_neg_mul hS hb hc, hba] at hgoal

/-- **Source:** Jech, Chapter 5, dominated one-vector extension in Hahn–Banach, p. 50.
**Statement:** Over a complete ordered scalar field, a dominated linear functional
extends across one new vector and remains dominated by the same sublinear graph.
**Proof:** Take an admissible value, form the one-vector functional, and check domination at each representation.
**Formalization:** The witness extends the original graph by literal inclusion. -/
theorem hahnBanach_oneVector {W f p v : V} (hS : IsVectorSpaceGraph S) (hO : OrderedScalars)
    (hComplete : IsCompleteOrderOn r K) (hf : IsGraphLinearFunctional S W f)
    (hp : IsGraphSublinear S r p) (hdom : GraphFunctionalDominated r f p W)
    (hv : v ∈ˢ carrier S) (hn : ¬ v ∈ˢ W) :
    ∃ g, IsGraphLinearFunctional S (oneVectorSpan S W v) g ∧ f ⊆ˢ g ∧
      GraphFunctionalDominated r g p (oneVectorSpan S W v) := by
  obtain ⟨c, hc, hbounds⟩ := hahnBanach_admissible_value hS hO hComplete hf hp hdom hv
  let g := oneVectorFunctional S W v f c
  refine ⟨g, oneVectorFunctional_linear hS hf hv hn hc,
    oneVectorFunctional_extends hS hf.subspace hv hn hf.function hc, ?_⟩
  intro x hx
  obtain ⟨w, hw, a, ha, rfl⟩ := mem_oneVectorSpan.mp hx
  rw [show value g (add S w (smul S a v)) = _ from
    oneVectorFunctional_value hS hf.subspace hv hn hf.function hc hw ha]
  exact hahnBanach_formula_dominated hS hO hf hp hdom hv hc hbounds hw ha

end VectorSpaceGraph
end Jech.Chapter05
