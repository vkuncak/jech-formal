import Jech.Chapter05.VectorSpaceGraphBases
import Jech.Chapter05.FieldGraphChainFunctions

/-!
# Linear functionals and one-vector extensions

A functional on a coded vector space is a function graph into the
scalar carrier that preserves the two vector operations. If a vector
$v$ is outside the functional's domain $W$, every vector in the
enlarged subspace has a unique expression $w+a v$ with $w\in W$.
Prescribing the value at $v$ then fixes the extension on the enlarged
subspace. This algebraic construction works over any field code.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
open VectorSpaceGraph

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, linear functionals in Hahn–Banach, p. 50.
**Definition:** A graph on a coded subspace is linear if its values belong
to the scalar carrier and preserve vector addition and scalar action.
**Rationale:** An extension must preserve both laws on its new domain.
**Formalization:** The domain, codomain, and functional are actual internal sets. -/
structure IsGraphLinearFunctional (S W f : V) : Prop where
  subspace : IsVectorGraphSubspace S W
  function : IsFunctionFrom f W (FieldGraph.carrier (scalarField S))
  map_add : ∀ {x y}, x ∈ˢ W → y ∈ˢ W →
    value f (add S x y) = FieldGraph.add (scalarField S) (value f x) (value f y)
  map_smul : ∀ {a x}, a ∈ˢ FieldGraph.carrier (scalarField S) → x ∈ˢ W →
    value f (smul S a x) = FieldGraph.mul (scalarField S) a (value f x)

namespace VectorSpaceGraph

variable {S W f v : V}
local notation "F" => scalarField S
local notation "K" => FieldGraph.carrier F

/-- **Source:** Jech, Chapter 5, the algebraic step in Hahn–Banach, p. 50.
**Definition:** The span obtained by adding one vector to an existing subspace.
**Rationale:** Its elements have the form of an old vector plus a multiple of the new vector.
**Formalization:** Take an image of the actual product of the subspace and scalar carrier. -/
noncomputable def oneVectorSpan (S W v : V) : V :=
  image (fun p => add S (pairFirst p) (smul S (pairSecond p) v))
    (prod W (FieldGraph.carrier (scalarField S)))

/-- **Source:** Jech, Chapter 5, the one-vector decomposition in Hahn–Banach, p. 50.
**Statement:** Members of the one-vector span have exactly the displayed linear form.
**Proof:** Read the two coordinates of a preimage in the product.
**Formalization:** Each representation uses an actual scalar and an actual vector. -/
theorem mem_oneVectorSpan {x : V} :
    x ∈ˢ oneVectorSpan S W v ↔ ∃ w, w ∈ˢ W ∧ ∃ a, a ∈ˢ K ∧ x = add S w (smul S a v) := by
  constructor
  · intro hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨w, hw, a, ha, rfl⟩ := mem_prod.mp hp
    exact ⟨w, hw, a, ha, by rw [pairFirst_kpair, pairSecond_kpair]⟩
  · rintro ⟨w, hw, a, ha, rfl⟩
    exact mem_image.mpr ⟨kpair w a, kpair_mem_prod.mpr ⟨hw, ha⟩, by rw [pairFirst_kpair, pairSecond_kpair]⟩

/-- **Source:** Jech, Chapter 5, the algebraic step in Hahn–Banach, p. 50.
**Statement:** The one-vector span is a subspace when the old domain is a subspace and the new vector is in the carrier.
**Proof:** Apply the proved one-vector subspace theorem to the evaluated operations.
**Formalization:** The carrier in that theorem is definitionally the displayed product image. -/
theorem oneVectorSpan_isSubspace (hS : IsVectorSpaceGraph S) (hW : IsVectorGraphSubspace S W)
    (hv : v ∈ˢ carrier S) : IsVectorGraphSubspace S (oneVectorSpan S W v) :=
  (isSubspace_iff hS).mpr (onePointVectorSpan_isSubspace ((isSubspace_iff hS).mp hW) hv)

/-- **Source:** Jech, Chapter 5, the algebraic step in Hahn–Banach, p. 50.
**Statement:** The old subspace and the adjoined vector are contained in the one-vector span.
**Proof:** Use coefficient zero for an old vector and coefficient one for the new vector.
**Formalization:** Both inclusions concern the actual internal span set. -/
theorem oneVectorSpan_contains (hS : IsVectorSpaceGraph S) (hW : IsVectorGraphSubspace S W)
    (hv : v ∈ˢ carrier S) : W ⊆ˢ oneVectorSpan S W v ∧ v ∈ˢ oneVectorSpan S W v :=
  ⟨subset_onePointVectorSpan ((isSubspace_iff hS).mp hW) hv,
    vector_mem_onePointVectorSpan ((isSubspace_iff hS).mp hW) hv⟩

/-- **Source:** Jech, Chapter 5, uniqueness in the one-vector Hahn–Banach step, p. 50.
**Statement:** If the adjoined vector is outside the old subspace, both coordinates of a representation are unique.
**Proof:** Subtract the two scalar contributions. A nonzero difference would recover the adjoined vector
as a scalar multiple of a vector of the old subspace. After comparing the coefficients, cancel the common summand.
**Formalization:** Every subtraction, scalar multiplication, and cancellation uses operations of the codes. -/
theorem oneVector_coordinates_unique {w z a b : V} (hS : IsVectorSpaceGraph S)
    (hW : IsVectorGraphSubspace S W) (hv : v ∈ˢ carrier S) (hn : ¬ v ∈ˢ W)
    (hw : w ∈ˢ W) (hz : z ∈ˢ W) (ha : a ∈ˢ K) (hb : b ∈ˢ K)
    (he : add S w (smul S a v) = add S z (smul S b v)) : w = z ∧ a = b := by
  classical
  have hE := hS.toIsVectorSpaceOn
  have hF := hS.scalars
  have hw' := hW.subset w hw
  have hz' := hW.subset z hz
  let d := FieldGraph.add F a (FieldGraph.neg F b)
  have hnb := hF.neg_closed hb
  have hd := hF.add_closed ha hnb
  have hshift := congrArg (fun x => add S x (smul S (FieldGraph.neg F b) v)) he
  rw [hE.add_assoc hw' (hE.smul_closed ha hv) (hE.smul_closed hnb hv),
    hE.add_assoc hz' (hE.smul_closed hb hv) (hE.smul_closed hnb hv),
    ← hE.add_smul ha hnb hv, ← hE.add_smul hb hnb hv,
    hF.add_neg hb, hE.zero_smul hv, hE.add_zero hz'] at hshift
  have hdv : smul S d v = add S (neg S w) z := by
    have hh := congrArg (add S (neg S w)) hshift
    rw [← hE.add_assoc (hE.neg_closed hw') hw' (hE.smul_closed hd hv),
      hE.neg_add hw', hE.zero_add (hE.smul_closed hd hv)] at hh
    exact hh
  have hdz : d = FieldGraph.zero F := by
    apply Classical.byContradiction
    intro hne
    have hnegw := ((isSubspace_iff hS).mp hW).neg_mem hw
    have hmember := hW.smul_mem (hF.inv_closed hd) (hW.add_mem hnegw hz)
    rw [← hdv, hE.inv_smul_smul hd hne hv] at hmember
    exact hn hmember
  have hab : a = b := by
    have hh := congrArg (fun x => FieldGraph.add F x b) hdz
    change FieldGraph.add F (FieldGraph.add F a (FieldGraph.neg F b)) b =
      FieldGraph.add F (FieldGraph.zero F) b at hh
    rwa [hF.add_assoc ha hnb hb, hF.add_comm hnb hb, hF.add_neg hb, hF.add_zero ha, hF.zero_add hb] at hh
  rw [hab, hE.add_comm hw' (hE.smul_closed hb hv), hE.add_comm hz' (hE.smul_closed hb hv)] at he
  exact ⟨hE.add_left_cancel (hE.smul_closed hb hv) hw' hz' he, hab⟩

/-- **Source:** Jech, Chapter 5, the one-vector extension graph in Hahn–Banach, p. 50.
**Definition:** Assign the value $f(w)+ac$ to the represented vector $w+av$.
**Rationale:** The parameter $c$ is the proposed value at the adjoined vector.
**Formalization:** Form the image of the actual old-domain/scalar product. -/
noncomputable def oneVectorFunctional (S W v f c : V) : V :=
  image (fun p => kpair (add S (pairFirst p) (smul S (pairSecond p) v))
    (FieldGraph.add (scalarField S) (value f (pairFirst p))
      (FieldGraph.mul (scalarField S) (pairSecond p) c))) (prod W (FieldGraph.carrier (scalarField S)))

/-- **Source:** Jech, Chapter 5, the value formula in the Hahn–Banach step, p. 50.
**Statement:** A pair belongs to the extension graph precisely when it is supplied by a representation and its assigned value.
**Proof:** Apply membership in the image and injectivity of ordered pairs.
**Formalization:** Both equalities use the operations obtained from graph evaluation. -/
theorem mem_oneVectorFunctional {c x y : V} :
    kpair x y ∈ˢ oneVectorFunctional S W v f c ↔
      ∃ w, w ∈ˢ W ∧ ∃ a, a ∈ˢ K ∧ x = add S w (smul S a v) ∧
        y = FieldGraph.add F (value f w) (FieldGraph.mul F a c) := by
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := mem_image.mp h
    obtain ⟨w, hw, a, ha, rfl⟩ := mem_prod.mp hp
    rw [pairFirst_kpair, pairSecond_kpair] at he
    exact ⟨w, hw, a, ha, kpair_inj he⟩
  · rintro ⟨w, hw, a, ha, rfl, rfl⟩
    exact mem_image.mpr ⟨kpair w a, kpair_mem_prod.mpr ⟨hw, ha⟩, by rw [pairFirst_kpair, pairSecond_kpair]⟩

/-- **Source:** Jech, Chapter 5, the function in the one-vector Hahn–Banach step, p. 50.
**Statement:** The proposed extension is a scalar-valued function graph on the exact one-vector span.
**Proof:** Uniqueness gives single-valuedness, representations give the domain, and the scalar laws bound the range.
**Formalization:** All three function-graph conditions are proved. -/
theorem oneVectorFunctional_function {c : V} (hS : IsVectorSpaceGraph S)
    (hW : IsVectorGraphSubspace S W) (hv : v ∈ˢ carrier S) (hn : ¬ v ∈ˢ W)
    (hf : IsFunctionFrom f W K) (hc : c ∈ˢ K) :
    IsFunctionFrom (oneVectorFunctional S W v f c) (oneVectorSpan S W v) K := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, _, rfl⟩ := mem_image.mp hq
    exact ⟨_, _, rfl⟩
  · intro x y z hxy hxz
    obtain ⟨w, hw, a, ha, hx, hy⟩ := mem_oneVectorFunctional.mp hxy
    obtain ⟨u, hu, b, hb, hx', hz⟩ := mem_oneVectorFunctional.mp hxz
    obtain ⟨rfl, rfl⟩ := oneVector_coordinates_unique hS hW hv hn hw hu ha hb (hx.symm.trans hx')
    exact hy.trans hz.symm
  · apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := mem_dom.mp hx
      obtain ⟨w, hw, a, ha, he, _⟩ := mem_oneVectorFunctional.mp hy
      exact mem_oneVectorSpan.mpr ⟨w, hw, a, ha, he⟩
    · intro hx
      obtain ⟨w, hw, a, ha, rfl⟩ := mem_oneVectorSpan.mp hx
      exact mem_dom.mpr ⟨_, mem_oneVectorFunctional.mpr ⟨w, hw, a, ha, rfl, rfl⟩⟩
  · intro y hy
    obtain ⟨x, hxy⟩ := mem_ran.mp hy
    obtain ⟨w, hw, a, ha, _, rfl⟩ := mem_oneVectorFunctional.mp hxy
    exact hS.scalars.add_closed (function_value_mem hf hw) (hS.scalars.mul_closed ha hc)

/-- **Source:** Jech, Chapter 5, the value formula of the Hahn–Banach extension, p. 50.
**Statement:** Evaluating the extension at a represented vector gives its specified value.
**Proof:** The represented vector and assigned output give a pair in the functional graph.
**Formalization:** Evaluation uses the exact one-vector function graph. -/
theorem oneVectorFunctional_value {c w a : V} (hS : IsVectorSpaceGraph S)
    (hW : IsVectorGraphSubspace S W) (hv : v ∈ˢ carrier S) (hn : ¬ v ∈ˢ W)
    (hf : IsFunctionFrom f W K) (hc : c ∈ˢ K) (hw : w ∈ˢ W) (ha : a ∈ˢ K) :
    value (oneVectorFunctional S W v f c) (add S w (smul S a v)) =
      FieldGraph.add F (value f w) (FieldGraph.mul F a c) :=
  value_eq_of_pair (oneVectorFunctional_function hS hW hv hn hf hc).1
    (mem_oneVectorFunctional.mpr ⟨w, hw, a, ha, rfl, rfl⟩)

/-- **Source:** Jech, Chapter 5, graph extension in the Hahn–Banach step, p. 50.
**Statement:** The constructed function graph contains the original graph on the old subspace.
**Proof:** An old vector has a representation with coefficient zero.
**Formalization:** Extension is literal graph inclusion. -/
theorem oneVectorFunctional_extends {c : V} (hS : IsVectorSpaceGraph S)
    (hW : IsVectorGraphSubspace S W) (hv : v ∈ˢ carrier S) (hn : ¬ v ∈ˢ W)
    (hf : IsFunctionFrom f W K) (hc : c ∈ˢ K) : f ⊆ˢ oneVectorFunctional S W v f c := by
  have hg := oneVectorFunctional_function hS hW hv hn hf hc
  apply (function_subset_iff hf.1 hg.1).mpr
  refine ⟨?_, ?_⟩
  · rw [hf.2.1, hg.2.1]
    exact (oneVectorSpan_contains hS hW hv).1
  · intro w hw
    have hw' : w ∈ˢ W := hf.2.1 ▸ hw
    have he := oneVectorFunctional_value hS hW hv hn hf hc hw' hS.scalars.zero_mem
    rw [hS.toIsVectorSpaceOn.zero_smul hv, hS.toIsVectorSpaceOn.add_zero (hW.subset w hw'),
      hS.scalars.zero_mul hc, hS.scalars.add_zero (function_value_mem hf hw')] at he
    exact he.symm

private theorem scalar_add_interchange {a b c d : V} (hS : IsVectorSpaceGraph S)
    (ha : a ∈ˢ K) (hb : b ∈ˢ K) (hc : c ∈ˢ K) (hd : d ∈ˢ K) :
    FieldGraph.add F (FieldGraph.add F a b) (FieldGraph.add F c d) =
      FieldGraph.add F (FieldGraph.add F a c) (FieldGraph.add F b d) := by
  have hF := hS.scalars
  rw [hF.add_assoc ha hb (hF.add_closed hc hd), ← hF.add_assoc hb hc hd, hF.add_comm hb hc,
    hF.add_assoc hc hb hd, ← hF.add_assoc ha hc (hF.add_closed hb hd)]

/-- **Source:** Jech, Chapter 5, algebraic one-vector Hahn–Banach extension, p. 50.
**Statement:** Prescribing a scalar value on a vector outside the old domain gives a linear functional on the one-vector span.
**Proof:** Apply the explicit value formula to sums and scalar multiples, then use distributivity.
**Formalization:** All identities and graph evaluations use the given scalar and vector-space codes. -/
theorem oneVectorFunctional_linear {c : V} (hS : IsVectorSpaceGraph S)
    (hf : IsGraphLinearFunctional S W f) (hv : v ∈ˢ carrier S) (hn : ¬ v ∈ˢ W)
    (hc : c ∈ˢ K) : IsGraphLinearFunctional S (oneVectorSpan S W v) (oneVectorFunctional S W v f c) := by
  have hE := hS.toIsVectorSpaceOn
  have hF := hS.scalars
  refine ⟨oneVectorSpan_isSubspace hS hf.subspace hv,
    oneVectorFunctional_function hS hf.subspace hv hn hf.function hc, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨w, hw, a, ha, rfl⟩ := mem_oneVectorSpan.mp hx
    obtain ⟨z, hz, b, hb, rfl⟩ := mem_oneVectorSpan.mp hy
    rw [hE.add_interchange (hf.subspace.subset w hw) (hE.smul_closed ha hv)
      (hf.subspace.subset z hz) (hE.smul_closed hb hv), ← hE.add_smul ha hb hv,
      oneVectorFunctional_value hS hf.subspace hv hn hf.function hc
        (hf.subspace.add_mem hw hz) (hF.add_closed ha hb),
      oneVectorFunctional_value hS hf.subspace hv hn hf.function hc hw ha,
      oneVectorFunctional_value hS hf.subspace hv hn hf.function hc hz hb, hf.map_add hw hz,
      hF.add_mul ha hb hc]
    exact scalar_add_interchange hS (function_value_mem hf.function hw) (function_value_mem hf.function hz)
      (hF.mul_closed ha hc) (hF.mul_closed hb hc)
  · intro a x ha hx
    obtain ⟨w, hw, b, hb, rfl⟩ := mem_oneVectorSpan.mp hx
    rw [hE.smul_add ha (hf.subspace.subset w hw) (hE.smul_closed hb hv), ← hE.mul_smul ha hb hv,
      oneVectorFunctional_value hS hf.subspace hv hn hf.function hc
        (hf.subspace.smul_mem ha hw) (hF.mul_closed ha hb),
      oneVectorFunctional_value hS hf.subspace hv hn hf.function hc hw hb, hf.map_smul ha hw,
      hF.mul_add ha (function_value_mem hf.function hw) (hF.mul_closed hb hc), hF.mul_assoc ha hb hc]

end VectorSpaceGraph
end Jech.Chapter05
