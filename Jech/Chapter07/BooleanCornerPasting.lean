import Jech.Chapter07.BooleanCornerEmbeddings
import Jech.Chapter07.BooleanAdjoining

/-!
# Joining the two Cantor–Bernstein pieces

Suppose $f:B\to C$ and $g:C\to B$ are corner embeddings.
The key to pasting them is a source element $d$ satisfying

$$g(-f(d))=-d.$$

Then $f$ maps the part below $d$ onto the part below $f(d)$,
while the inverse of $g$ maps the part below $-d$ onto the
part below $-f(d)$. The two target parts are complementary,
so the desired map is

$$H(x)=f(d\cdot x)+g^{-1}((-d)\cdot x).$$

The inverse graph values appearing here are defined on the
required relative ranges. In particular, $(-d)\cdot x$ lies
below $-d=g(-f(d))$, so it lies in the range of $g$.
No arbitrary preimage is selected.

<details class="proof" markdown="1">
<summary>Proof that the pasted graph is a Boolean isomorphism</summary>

Write $e=f(d)$. The two summands of $H(x)$ lie below
$e$ and $-e$, respectively. Therefore meeting $H(x)$
with these two elements recovers its two summands.
Define the inverse assignment by

$$K(y)=f^{-1}(e\cdot y)+g((-e)\cdot y).$$

Its summands lie below $d$ and $-d$, so the analogous
two projections recover them. Applying $K$ after $H$
then gives $(d\cdot x)+((-d)\cdot x)=x$, by the two
inverse-graph evaluation equations. Applying $H$ after
$K$ gives the corresponding target identity.

Both assignments preserve order. Meets with a fixed part
preserve order; the corner maps preserve and reflect order;
and inverse values preserve comparison on their verified
relative domains. Joining the two comparisons preserves
order as well. Since the two assignments are inverse, the
forward graph is a bijection preserving and reflecting
order. The established Boolean isomorphism criterion then
proves all Boolean operation laws, including preservation
of the ambient units.

The argument allows $d=0$ or $d=1$. A part can be zero
without requiring it to be made into a nontrivial relative
Boolean algebra; all inverse evaluations still occur in
the original supplied graphs.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]
variable {B b0 b1 C c0 c1 : V}
variable {bj bm cj cm : V → V → V} {bn cn : V → V}
variable {hB : IsBooleanAlgebraOn B b0 b1 bj bm bn}
variable {hC : IsBooleanAlgebraOn C c0 c1 cj cm cn}

/-- **Source:** Jech, Chapter 7, complementary decomposition used in Exercise 7.28, p.88.
**Statement:** The two left-meet projections of an element onto complementary parts join back to the original element.
**Proof:** Commute the two meets and apply the previously verified Boolean splitting identity.
**Formalization:** Includes zero and unit as splitting elements. -/
theorem IsBooleanAlgebraOn.split_left (hB : IsBooleanAlgebraOn B b0 b1 bj bm bn)
    {d x : V} (hd : d ∈ˢ B) (hx : x ∈ˢ B) : bj (bm d x) (bm (bn d) x) = x := by
  rw [hB.meet_comm hd hx, hB.meet_comm (hB.neg_closed hd) hx]
  exact hB.split_by hx hd

/-- **Source:** Jech, Chapter 7, recovering the pasted pieces in Exercise 7.28, p.88.
**Statement:** If two elements lie below complementary parts, those parts recover the corresponding summands of their join.
**Proof:** Distribute each meet; its own summand is fixed and the opposite summand has zero meet.
**Formalization:** Proves both projection equalities without requiring either part nonzero. -/
theorem IsBooleanAlgebraOn.complementary_join_parts
    (hB : IsBooleanAlgebraOn B b0 b1 bj bm bn) {d x y : V}
    (hd : d ∈ˢ B) (hx : x ∈ˢ B) (hy : y ∈ˢ B)
    (hxd : BooleanLE b0 bm bn x d) (hynd : BooleanLE b0 bm bn y (bn d)) :
    bm d (bj x y) = x ∧ bm (bn d) (bj x y) = y := by
  have hdx : bm d x = x := by
    rw [hB.meet_comm hd hx]
    exact (hB.le_iff_meet_eq hx hd).mp hxd
  have hdy : bm d y = b0 := by
    rw [hB.meet_comm hd hy]
    exact (hB.disjoint_iff_le_neg hy hd).mpr hynd
  have hndx : bm (bn d) x = b0 := by
    rw [hB.meet_comm (hB.neg_closed hd) hx]
    apply (hB.disjoint_iff_le_neg hx (hB.neg_closed hd)).mpr
    simpa only [hB.neg_neg hd] using hxd
  have hndy : bm (bn d) y = y := by
    rw [hB.meet_comm (hB.neg_closed hd) hy]
    exact (hB.le_iff_meet_eq hy (hB.neg_closed hd)).mp hynd
  constructor
  · rw [hB.meet_join_distrib hd hx hy, hdx, hdy, hB.join_zero hx]
  · rw [hB.meet_join_distrib (hB.neg_closed hd) hx hy, hndx, hndy, hB.zero_join hy]

/-- **Source:** Jech, Chapter 7, the actual pasted map in Exercise 7.28, p.88.
**Definition:** Apply the first corner map on one Boolean part and the second map's inverse on its complement, then join the results.
**Rationale:** This is the Boolean version of the two-piece Cantor–Bernstein bijection.
**Formalization:** The main artifact is an actual graph on the full source carrier. -/
noncomputable def booleanCornerPaste
    (_hB : IsBooleanAlgebraOn B b0 b1 bj bm bn)
    (_hC : IsBooleanAlgebraOn C c0 c1 cj cm cn) (f g d : V) : V :=
  graph B (fun x => cj (value f (bm d x)) (value (Jech.Chapter01.inverse g) (bm (bn d) x)))

/-- **Source:** Jech, Chapter 7, algebraic pasting step in Exercise 7.28, p.88.
**Statement:** Compatible corner embeddings paste to an actual Boolean isomorphism of the whole algebras.
**Proof:** Construct the reverse pasted assignment, recover both complementary projections, prove both inverse equations, and transfer the preserved order through the actual bijection.
**Formalization:** Establishes all relative inverse-domain bounds and retains the zero/unit splitting cases; no internal Choice or completeness is needed for this step. -/
theorem booleanCornerPaste_isomorphism {f g d : V}
    (hf : IsBooleanCornerEmbedding hB hC f) (hg : IsBooleanCornerEmbedding hC hB g)
    (hd : d ∈ˢ B) (hcompat : value g (cn (value f d)) = bn d) :
    IsBooleanIsomorphism hB hC (booleanCornerPaste hB hC f g d) := by
  let e := value f d
  have he : e ∈ˢ C := function_value_mem hf.function hd
  let F := fun x => cj (value f (bm d x)) (value (Jech.Chapter01.inverse g) (bm (bn d) x))
  let G := fun y => bj (value (Jech.Chapter01.inverse f) (cm e y)) (value g (cm (cn e) y))
  have hFL : ∀ x, x ∈ˢ B → value f (bm d x) ∈ˢ C ∧
      BooleanLE c0 cm cn (value f (bm d x)) e := by
    intro x hx
    exact ⟨function_value_mem hf.function (hB.meet_closed hd hx),
      (hf.order_iff (hB.meet_closed hd hx) hd).mp (hB.meet_le_left hd hx)⟩
  have hFR : ∀ x, x ∈ˢ B →
      value (Jech.Chapter01.inverse g) (bm (bn d) x) ∈ˢ C ∧
      BooleanLE c0 cm cn (value (Jech.Chapter01.inverse g) (bm (bn d) x)) (cn e) ∧
      value g (value (Jech.Chapter01.inverse g) (bm (bn d) x)) = bm (bn d) x := by
    intro x hx
    apply hg.inverse_below (hC.neg_closed he) (hB.meet_closed (hB.neg_closed hd) hx)
    rw [hcompat]
    exact hB.meet_le_left (hB.neg_closed hd) hx
  have hGL : ∀ y, y ∈ˢ C →
      value (Jech.Chapter01.inverse f) (cm e y) ∈ˢ B ∧
      BooleanLE b0 bm bn (value (Jech.Chapter01.inverse f) (cm e y)) d ∧
      value f (value (Jech.Chapter01.inverse f) (cm e y)) = cm e y := by
    intro y hy
    exact hf.inverse_below hd (hC.meet_closed he hy) (hC.meet_le_left he hy)
  have hGR : ∀ y, y ∈ˢ C → value g (cm (cn e) y) ∈ˢ B ∧
      BooleanLE b0 bm bn (value g (cm (cn e) y)) (bn d) := by
    intro y hy
    refine ⟨function_value_mem hg.function (hC.meet_closed (hC.neg_closed he) hy), ?_⟩
    have hh := (hg.order_iff (hC.meet_closed (hC.neg_closed he) hy) (hC.neg_closed he)).mp
      (hC.meet_le_left (hC.neg_closed he) hy)
    rwa [hcompat] at hh
  have hFm : ∀ x, x ∈ˢ B → F x ∈ˢ C :=
    fun x hx => hC.join_closed (hFL x hx).1 (hFR x hx).1
  have hGm : ∀ y, y ∈ˢ C → G y ∈ˢ B :=
    fun y hy => hB.join_closed (hGL y hy).1 (hGR y hy).1
  have hFp : ∀ x, x ∈ˢ B → cm e (F x) = value f (bm d x) ∧
      cm (cn e) (F x) = value (Jech.Chapter01.inverse g) (bm (bn d) x) := by
    intro x hx
    exact hC.complementary_join_parts he (hFL x hx).1 (hFR x hx).1 (hFL x hx).2 (hFR x hx).2.1
  have hGp : ∀ y, y ∈ˢ C → bm d (G y) = value (Jech.Chapter01.inverse f) (cm e y) ∧
      bm (bn d) (G y) = value g (cm (cn e) y) := by
    intro y hy
    exact hB.complementary_join_parts hd (hGL y hy).1 (hGR y hy).1 (hGL y hy).2.1 (hGR y hy).2
  have hGF : ∀ x, x ∈ˢ B → G (F x) = x := by
    intro x hx
    change bj (value (Jech.Chapter01.inverse f) (cm e (F x))) (value g (cm (cn e) (F x))) = x
    rw [(hFp x hx).1, (hFp x hx).2,
      bijection_inverse_value hf.bijective (hB.meet_closed hd hx), (hFR x hx).2.2]
    exact hB.split_left hd hx
  have hFG : ∀ y, y ∈ˢ C → F (G y) = y := by
    intro y hy
    change cj (value f (bm d (G y))) (value (Jech.Chapter01.inverse g) (bm (bn d) (G y))) = y
    rw [(hGp y hy).1, (hGp y hy).2, (hGL y hy).2.2,
      bijection_inverse_value hg.bijective (hC.meet_closed (hC.neg_closed he) hy)]
    exact hC.split_left he hy
  have hFmono : ∀ x y, x ∈ˢ B → y ∈ˢ B → BooleanLE b0 bm bn x y →
      BooleanLE c0 cm cn (F x) (F y) := by
    intro x y hx hy hxy
    have hleft : BooleanLE c0 cm cn (value f (bm d x)) (value f (bm d y)) :=
      (hf.order_iff (hB.meet_closed hd hx) (hB.meet_closed hd hy)).mp
        (hB.meet_mono hd hx hd hy (hB.le_refl hd) hxy)
    have hright : BooleanLE c0 cm cn
        (value (Jech.Chapter01.inverse g) (bm (bn d) x))
        (value (Jech.Chapter01.inverse g) (bm (bn d) y)) := by
      apply (hg.order_iff (hFR x hx).1 (hFR y hy).1).mpr
      rw [(hFR x hx).2.2, (hFR y hy).2.2]
      exact hB.meet_mono (hB.neg_closed hd) hx (hB.neg_closed hd) hy
        (hB.le_refl (hB.neg_closed hd)) hxy
    exact hC.join_mono (hFL x hx).1 (hFR x hx).1 (hFL y hy).1 (hFR y hy).1 hleft hright
  have hGmono : ∀ y z, y ∈ˢ C → z ∈ˢ C → BooleanLE c0 cm cn y z →
      BooleanLE b0 bm bn (G y) (G z) := by
    intro y z hy hz hyz
    have hleft : BooleanLE b0 bm bn
        (value (Jech.Chapter01.inverse f) (cm e y))
        (value (Jech.Chapter01.inverse f) (cm e z)) := by
      apply (hf.order_iff (hGL y hy).1 (hGL z hz).1).mpr
      rw [(hGL y hy).2.2, (hGL z hz).2.2]
      exact hC.meet_mono he hy he hz (hC.le_refl he) hyz
    have hright : BooleanLE b0 bm bn (value g (cm (cn e) y)) (value g (cm (cn e) z)) :=
      (hg.order_iff (hC.meet_closed (hC.neg_closed he) hy) (hC.meet_closed (hC.neg_closed he) hz)).mp
        (hC.meet_mono (hC.neg_closed he) hy (hC.neg_closed he) hz (hC.le_refl (hC.neg_closed he)) hyz)
    exact hB.join_mono (hGL y hy).1 (hGR y hy).1 (hGL z hz).1 (hGR z hz).1 hleft hright
  have hbij : IsBijectionFrom (graph B F) B C := by
    apply graph_isBijectionFrom hFm
    · intro x y hx hy heq
      exact (hGF x hx).symm.trans ((congrArg G heq).trans (hGF y hy))
    · intro y hy
      exact ⟨G y, hGm y hy, hFG y hy⟩
  change IsBooleanIsomorphism hB hC (graph B F)
  apply boolean_order_bijection_isomorphism hbij
  intro x hx y hy
  rw [value_graph_on _ _ hx, value_graph_on _ _ hy]
  constructor
  · exact hFmono x y hx hy
  · intro hxy
    have hh := hGmono (F x) (F y) (hFm x hx) (hFm y hy) hxy
    rwa [hGF x hx, hGF y hy] at hh

end Jech.Chapter07

