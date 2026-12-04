import Jech.Chapter05.LinearOnePointExtension

/-!
# Choosing a dominated value at one new vector

## The lower and upper restrictions agree

Let $f$ be linear on $W$ and dominated there by a sublinear
function $p$ on $E$. To extend to a vector $v$, a proposed
value $c$ must satisfy

$$ f(w)-p(w-v)\leq c\leq p(z+v)-f(z)
   \qquad(w,z\in W).$$

Every lower restriction is at most every upper restriction.
Indeed, linearity and domination give
$f(w)+f(z)=f(w+z)\leq p(w+z)$, and subadditivity applied to
$(w-v)+(z+v)$ bounds this by $p(w-v)+p(z+v)$.
Rearranging gives precisely the required comparison.

The lower restrictions form an actual set of real cuts,
obtained by Replacement from $W$. It is nonempty because
$0\in W$, and the upper restriction at zero bounds it above.
Completeness of the constructed real line supplies its
supremum. This supremum satisfies every lower and every upper
restriction, and is the value used at the new vector.

<details class="proof" markdown="1">
<summary>Proof that an admissible real value exists</summary>

The displayed comparison makes every upper restriction an
upper bound of the set of lower restrictions. The supremum
is at least each member of the set by its upper-bound property,
and at most every upper restriction by its leastness.
All bounds are actual real values of the given graphs and
their arithmetic combinations. This step uses real
completeness, without an internal Choice premise.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {E v0 : V} {addE smul : V → V → V} {negE : V → V}
variable {hE : IsRealVectorSpaceOn E v0 addE negE smul}

/-- **Source:** Jech, Chapter 5, compatible bounds in the Hahn–Banach one-vector proof, p.50.
**Statement:** Every lower restriction on the new value is at most every upper restriction.
**Proof:** Additivity and old domination bound f(w)+f(z) by p(w+z), then apply subadditivity to (w-v)+(z+v).
**Formalization:** The exact typed views only simplify the original vector and real identities. -/
theorem hahnBanach_lower_le_upper {W f p : V}
    (hf : IsRealLinearFunctional hE W f) (hp : IsSublinearOn hE p)
    (hdom : FunctionalDominatedOn f p W)
    (v w z : RealVectorPoint hE) (hw : w.val ∈ˢ W) (hz : z.val ∈ˢ W) :
    hf.point w hw - hp.point (w - v) ≤ hp.point (z + v) - hf.point z hz := by
  have hd : hf.point (w + z) (hf.subspace.add_mem hw hz) ≤ hp.point (w + z) :=
    (realFieldPoint_le_iff _ _).mpr (hdom _ (hf.subspace.add_mem hw hz))
  rw [hf.point_add w z hw hz] at hd
  have hs := hp.point_subadd (w - v) (z + v)
  have he : (w - v) + (z + v) = w + z := by grind
  rw [he] at hs
  grind

/-- **Source:** Jech, Chapter 5, real value selected in the Hahn–Banach proof, p.50.
**Statement:** There is an actual real satisfying every lower and upper one-vector restriction.
**Proof:** Take the supremum of the nonempty bounded Replacement image of lower restrictions.
**Formalization:** Constructs that internal real set and uses the already proved completeness theorem for the same cuts.
**Axiom note:** No internal Choice principle is needed for this single supremum. -/
theorem hahnBanach_admissible_value {W f p v : V}
    (hf : IsRealLinearFunctional hE W f) (hp : IsSublinearOn hE p)
    (hdom : FunctionalDominatedOn f p W) (hv : v ∈ˢ E) :
    ∃ c, c ∈ˢ realSet ∧ ∀ w, w ∈ˢ W →
      realSub (value f w) (value p (addE w (negE v))) ⊆ˢ c ∧
        c ⊆ˢ realSub (value p (addE w v)) (value f w) := by
  let L := image (fun w => realSub (value f w) (value p (addE w (negE v)))) W
  have hLR : L ⊆ˢ realSet := by
    intro a ha
    obtain ⟨w, hw, rfl⟩ := mem_image.mp ha
    exact realAdd_mem_realSet (function_value_mem hf.function hw)
      (realNeg_mem_realSet (function_value_mem hp.function
        (hE.add_closed (hf.subspace.subset w hw) (hE.neg_closed hv))))
  have hLne : ∃ a, a ∈ˢ L :=
    ⟨_, mem_image.mpr ⟨v0, hf.subspace.zero_mem, rfl⟩⟩
  have hub : ∀ z, z ∈ˢ W →
      IsUpperBoundOf RealLT realSet L (realSub (value p (addE z v)) (value f z)) := by
    intro z hz
    refine ⟨realAdd_mem_realSet
      (function_value_mem hp.function (hE.add_closed (hf.subspace.subset z hz) hv))
      (realNeg_mem_realSet (function_value_mem hf.function hz)), ?_⟩
    intro a ha
    obtain ⟨w, hw, rfl⟩ := mem_image.mp ha
    exact (OrderedFieldPoint.le_iff_val real_orderedField _ _).mp
      (hahnBanach_lower_le_upper hf hp hdom ⟨v, hv⟩
        ⟨w, hf.subspace.subset w hw⟩ ⟨z, hf.subspace.subset z hz⟩ hw hz)
  obtain ⟨c, hc⟩ := real_complete.supremum L hLR hLne
    ⟨_, hub v0 hf.subspace.zero_mem⟩
  refine ⟨c, hc.1.1, fun w hw => ⟨?_, ?_⟩⟩
  · exact cut_le_iff.mp (hc.1.2 _ (mem_image.mpr ⟨w, hw, rfl⟩))
  · exact cut_le_iff.mp (hc.2 _ (hub w hw))

/-!
## Why these bounds control every coefficient

It remains to check domination on every vector $w+a v$, not
only on $v$ itself. For $a>0$, put $t=w/a$ and use the upper
restriction at $t$. Multiplying by $a$ gives

$$ f(w)+a c\leq p(w+a v).$$

For $a<0$, put $b=-a>0$ and $t=w/b$. The lower restriction
at $t$, multiplied by $b$, gives the same desired inequality.
Coefficient zero is simply the original domination on $W$.
This sign split is why the admissible interval has both lower
and upper restrictions.

<details class="proof" markdown="1">
<summary>Proof of domination on the extended subspace</summary>

Positive homogeneity of $p$ applies to the positive multiplier
in each nonzero case. Linearity of $f$ gives the corresponding
scalar identity without a sign restriction. The identities
$a(w/a)=w$ and $b(w/b)=w$ use field inversion and vector scalar
associativity. Distribute the scalar over $t+v$ or $t-v$,
then multiply the relevant admissible inequality by the
nonnegative scalar. Real field algebra rearranges the result
to the value formula for the actual extension graph.

</details>
-/

/-- **Source:** Jech, Chapter 5, the sign calculation in the Hahn–Banach extension, p.50.
**Statement:** An admissible new value gives the dominated linear formula at every old vector plus every scalar multiple of the new vector.
**Proof:** Use the upper restriction for a positive coefficient, the lower restriction for a negative coefficient, and old domination for zero.
**Formalization:** Positive homogeneity is invoked only with a proved nonnegative multiplier. -/
theorem hahnBanach_formula_dominated {W f p : V}
    (hf : IsRealLinearFunctional hE W f) (hp : IsSublinearOn hE p)
    (hdom : FunctionalDominatedOn f p W)
    (v : RealVectorPoint hE) (c : RealFieldPoint V)
    (hc : ∀ w : RealVectorPoint hE, ∀ hw : w.val ∈ˢ W,
      hf.point w hw - hp.point (w - v) ≤ c ∧
        c ≤ hp.point (w + v) - hf.point w hw)
    (w : RealVectorPoint hE) (hw : w.val ∈ˢ W) (a : RealFieldPoint V) :
    hf.point w hw + a * c ≤ hp.point (w + RealVectorPoint.scale hE a v) := by
  classical
  by_cases ha : a = 0
  · rw [ha, RealVectorPoint.zero_scale, Lean.Grind.AddCommMonoid.add_zero,
      Lean.Grind.Semiring.zero_mul, Lean.Grind.Semiring.add_zero]
    exact (realFieldPoint_le_iff _ _).mpr (hdom _ hw)
  by_cases hapos : 0 ≤ a
  · let t := RealVectorPoint.scale hE a⁻¹ w
    have ht : t.val ∈ˢ W := hf.subspace.smul_mem a⁻¹.mem hw
    have hback : RealVectorPoint.scale hE a t = w := by
      dsimp [t]
      rw [← RealVectorPoint.mul_scale, Lean.Grind.Field.mul_inv_cancel ha,
        RealVectorPoint.one_scale]
    have hF := hf.point_scale a t ht
    have hFback : hf.point (RealVectorPoint.scale hE a t)
        (hf.subspace.smul_mem a.mem ht) = hf.point w hw := by
      apply OrderedFieldPoint.ext real_orderedField
      change value f (RealVectorPoint.scale hE a t).val = value f w.val
      rw [hback]
    rw [hFback] at hF
    have hP := hp.point_scale a hapos (t + v)
    rw [RealVectorPoint.scale_add, hback] at hP
    have hineq := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (hc t ht).2 hapos
    grind
  · have hbpos : 0 ≤ -a := by grind
    have hbne : -a ≠ 0 := by grind
    let t := RealVectorPoint.scale hE (-a)⁻¹ w
    have ht : t.val ∈ˢ W := hf.subspace.smul_mem ((-a)⁻¹).mem hw
    have hback : RealVectorPoint.scale hE (-a) t = w := by
      dsimp [t]
      rw [← RealVectorPoint.mul_scale, Lean.Grind.Field.mul_inv_cancel hbne,
        RealVectorPoint.one_scale]
    have hF := hf.point_scale (-a) t ht
    have hFback : hf.point (RealVectorPoint.scale hE (-a) t)
        (hf.subspace.smul_mem (-a).mem ht) = hf.point w hw := by
      apply OrderedFieldPoint.ext real_orderedField
      change value f (RealVectorPoint.scale hE (-a) t).val = value f w.val
      rw [hback]
    rw [hFback] at hF
    have hP := hp.point_scale (-a) hbpos (t - v)
    have hvec : RealVectorPoint.scale hE (-a) (t - v) =
        w + RealVectorPoint.scale hE a v := by
      change RealVectorPoint.scale hE (-a) (t + (-v)) = _
      rw [RealVectorPoint.scale_add, hback, RealVectorPoint.scale_neg,
        RealVectorPoint.neg_scale, Lean.Grind.AddCommGroup.neg_neg]
    rw [hvec] at hP
    have hineq := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (hc t ht).1 hbpos
    grind

/-- **Source:** Jech, Chapter 5, actual dominated one-vector extension in Hahn–Banach, p.50.
**Statement:** A dominated functional extends to the subspace obtained by adjoining any vector outside its domain, while retaining the same sublinear bound.
**Proof:** Take an admissible supremum value, construct the actual one-vector graph, and apply the checked sign calculation.
**Formalization:** Supplies a concrete graph, linearity, graph inclusion, and domination on the exact extended carrier.
**Axiom note:** The whole one-vector extension is proved without internal Choice. -/
theorem dominated_onePoint_extension {W f p v : V}
    (hf : IsRealLinearFunctional hE W f) (hp : IsSublinearOn hE p)
    (hdom : FunctionalDominatedOn f p W) (hv : v ∈ˢ E) (hn : ¬ v ∈ˢ W) :
    ∃ g, IsRealLinearFunctional hE (onePointVectorSpan hE W v) g ∧
      f ⊆ˢ g ∧ FunctionalDominatedOn g p (onePointVectorSpan hE W v) := by
  obtain ⟨c, hc, hbounds⟩ := hahnBanach_admissible_value hf hp hdom hv
  let g := linearOnePointGraph hE W v f c
  refine ⟨g, linearOnePointGraph_linear hf hv hn hc,
    linearOnePointGraph_extends hf.subspace hv hn hf.function hc, ?_⟩
  intro x hx
  obtain ⟨w, hw, a, ha, rfl⟩ := mem_onePointVectorSpan.mp hx
  rw [linearOnePointGraph_value hf.subspace hv hn hf.function hc hw ha]
  have hb : ∀ w' : RealVectorPoint hE, ∀ hw' : w'.val ∈ˢ W,
      hf.point w' hw' - hp.point (w' - (⟨v, hv⟩ : RealVectorPoint hE)) ≤
        (⟨c, hc⟩ : RealFieldPoint V) ∧
      (⟨c, hc⟩ : RealFieldPoint V) ≤
        hp.point (w' + (⟨v, hv⟩ : RealVectorPoint hE)) - hf.point w' hw' := by
    intro w' hw'
    exact ⟨(realFieldPoint_le_iff _ _).mpr (hbounds w'.val hw').1,
      (realFieldPoint_le_iff _ _).mpr (hbounds w'.val hw').2⟩
  exact (realFieldPoint_le_iff _ _).mp
    (hahnBanach_formula_dominated hf hp hdom ⟨v, hv⟩ ⟨c, hc⟩ hb
      ⟨w, hf.subspace.subset w hw⟩ hw ⟨a, ha⟩)

end Jech.Chapter05
