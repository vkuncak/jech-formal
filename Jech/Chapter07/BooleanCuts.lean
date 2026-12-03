import Jech.Chapter07.BooleanIsomorphisms
import Jech.Chapter07.BooleanInfinitary

/-!
# Positive cuts and regularization

## A completion begins with downward sets

The completion in Theorem 7.13 is built from the positive carrier
$B^+=B\setminus\{0\}$. A **cut** is a downward-closed subset of
this carrier: if $q$ belongs to the cut and $0<p\le q$, then
$p$ belongs too, as in (7.24). The restriction $p>0$ is essential;
zero is not one of the points of a cut. The principal cut of an
element $a$ is $U_a=\{p\in B^+:p\le a\}$. We also allow
$a=0$, whose principal cut is empty.

For a cut $U$, form the set of positive elements disjoint from
every member of $U$. Write it as $U^\perp$. It is again a cut.
For a positive $p$, membership in $U^\perp$ means precisely
that $U_p\cap U$ is empty. Thus this operation is the complement
construction appearing in the source's completion proof.

Double application gives the **regularization** $U^{\perp\perp}$.
It contains $U$, is monotone in $U$, and applying it again changes
nothing. A cut is **regular** when it equals its regularization.
We prove below that this is exactly the source condition (7.25):
every positive point outside the cut has a positive smaller point
whose principal cut misses it.

<details class="proof" markdown="1">
<summary>Orthogonality and double complementation</summary>

Orthogonality reverses inclusion. Each member of $U$ is disjoint
from every member of $U^\perp$, so $U\subseteq U^{\perp\perp}$.
Applying the inclusion reversal and this extensivity once more
gives $U^{\perp\perp\perp}=U^\perp$. Double application is
therefore idempotent. Downward closure follows because a smaller
element has a smaller meet with every tested member.

The principal-cut test uses the meet of two elements. If a positive
$p$ is not disjoint from some $q\in U$, their nonzero meet lies
both below $p$ and in the downward cut $U$. Conversely a positive
point in $U_p\cap U$ would contradict disjointness. No selection
of an infinite family of witnesses is needed.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}

/-- **Source:** Jech, Chapter 7, positive Boolean carrier, pp.79,83.
**Definition:** The algebra carrier with its zero element removed.
**Rationale:** Cuts, atoms and antichains use only positive elements.
**Formalization:** This is the actual internal set difference. -/
noncomputable def booleanPositive (B zero : V) : V := diff B (sing zero)

/-- **Source:** Jech, Chapter 7, membership in the positive carrier, pp.79,83.
**Statement:** A positive element is exactly a carrier element unequal to zero.
**Proof:** Unpack difference and singleton membership.
**Formalization:** Fixes the strict positivity convention used by cuts. -/
theorem mem_booleanPositive {x : V} : x ∈ˢ booleanPositive B zero ↔ x ∈ˢ B ∧ x ≠ zero := by
  rw [booleanPositive, mem_diff, mem_sing]

/-- **Source:** Jech, Chapter 7, cut condition (7.24), p.83.
**Definition:** A cut is a subset of the positive carrier closed
downward among positive elements in Boolean order.
**Rationale:** Positive points below an admitted requirement are also admitted.
**Formalization:** All quantified points retain their carrier qualifications. -/
def IsBooleanCut (_hB : IsBooleanAlgebraOn B zero one join meet neg) (U : V) : Prop :=
  U ⊆ˢ booleanPositive B zero ∧ ∀ p, p ∈ˢ booleanPositive B zero →
    ∀ q, q ∈ˢ U → BooleanLE zero meet neg p q → p ∈ˢ U

/-- **Source:** Jech, Chapter 7, principal cuts after (7.24), p.83.
**Definition:** The positive elements below a specified algebra element.
**Rationale:** These cuts will embed the original algebra into its completion.
**Formalization:** The definition also includes the empty principal cut at zero. -/
noncomputable def booleanPrincipalCut
    (_hB : IsBooleanAlgebraOn B zero one join meet neg) (a : V) : V :=
  sep (booleanPositive B zero) (fun p => BooleanLE zero meet neg p a)

/-- **Source:** Jech, Chapter 7, principal-cut membership, p.83.
**Statement:** Membership is positivity together with comparison to the generator.
**Proof:** Expand Separation.
**Formalization:** Preserves the positive-carrier boundary explicitly. -/
theorem mem_booleanPrincipalCut {hB : IsBooleanAlgebraOn B zero one join meet neg} {a p : V} :
    p ∈ˢ booleanPrincipalCut hB a ↔
      p ∈ˢ booleanPositive B zero ∧ BooleanLE zero meet neg p a := mem_sep

/-- **Source:** Jech, Chapter 7, complement of a regular cut, p.83.
**Definition:** The positive elements disjoint from every member of a given family.
**Rationale:** For a cut U these are exactly the points whose principal cuts miss U.
**Formalization:** Bounded Separation defines the actual orthogonal family. -/
noncomputable def booleanOrthogonal
    (_hB : IsBooleanAlgebraOn B zero one join meet neg) (U : V) : V :=
  sep (booleanPositive B zero) (fun p => ∀ q, q ∈ˢ U → meet p q = zero)

/-- **Source:** Jech, Chapter 7, orthogonal-cut membership, p.83.
**Statement:** Membership is positivity and disjointness from every tested member.
**Proof:** Expand Separation.
**Formalization:** Supplies the exact algebraic complement criterion. -/
theorem mem_booleanOrthogonal {hB : IsBooleanAlgebraOn B zero one join meet neg} {U p : V} :
    p ∈ˢ booleanOrthogonal hB U ↔
      p ∈ˢ booleanPositive B zero ∧ ∀ q, q ∈ˢ U → meet p q = zero := mem_sep

/-- **Source:** Jech, Chapter 7, regularization in the proof of Theorem 7.13, p.83.
**Definition:** Apply the orthogonal construction twice.
**Rationale:** This produces the least regular cut containing a given cut.
**Formalization:** The equivalence with the source's density formula is proved below. -/
noncomputable def booleanRegularization
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (U : V) : V :=
  booleanOrthogonal hB (booleanOrthogonal hB U)

/-- **Source:** Jech, Chapter 7, regular cuts (7.25), p.83.
**Definition:** A cut equal to its double orthogonal.
**Rationale:** Fixed cuts are the elements of the forthcoming completion.
**Formalization:** The exact outside-point condition (7.25) is proved equivalent below. -/
def IsRegularBooleanCut (hB : IsBooleanAlgebraOn B zero one join meet neg) (U : V) : Prop :=
  IsBooleanCut hB U ∧ booleanRegularization hB U = U

variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, positive carrier of a nontrivial algebra, p.83.
**Statement:** The unit is positive, so the positive carrier is nonempty.
**Proof:** The Boolean constants are distinct.
**Formalization:** Retains the zero/unit nontriviality axiom exactly. -/
theorem IsBooleanAlgebraOn.one_positive (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    one ∈ˢ booleanPositive B zero :=
  mem_booleanPositive.mpr ⟨hB.one_mem, Ne.symm hB.zero_ne_one⟩

/-- **Source:** Jech, Chapter 7, principal cuts are downward, p.83.
**Statement:** The principal cut of every carrier element is a cut.
**Proof:** Transitivity keeps positive smaller points below the generator.
**Formalization:** Allows zero as generator and therefore includes the empty cut. -/
theorem booleanPrincipalCut_isCut {a : V} (ha : a ∈ˢ B) :
    IsBooleanCut hB (booleanPrincipalCut hB a) := by
  refine ⟨sep_subset, ?_⟩
  intro p hp q hq hpq
  have hq' := mem_booleanPrincipalCut.mp hq
  exact mem_booleanPrincipalCut.mpr ⟨hp,
    hB.le_trans (mem_booleanPositive.mp hp).1 (mem_booleanPositive.mp hq'.1).1 ha hpq hq'.2⟩

/-- **Source:** Jech, Chapter 7, principal positive cuts, p.83.
**Statement:** A positive element belongs to its own principal cut.
**Proof:** Boolean comparison is reflexive.
**Formalization:** The generator's positivity is explicit. -/
theorem mem_own_booleanPrincipalCut {a : V} (ha : a ∈ˢ booleanPositive B zero) :
    a ∈ˢ booleanPrincipalCut hB a :=
  mem_booleanPrincipalCut.mpr ⟨ha, hB.le_refl (mem_booleanPositive.mp ha).1⟩

/-- **Source:** Jech, Chapter 7, cut-complement inclusion reversal, p.83.
**Statement:** A larger tested family has a smaller orthogonal family.
**Proof:** Disjointness from every member of the larger family implies it for the smaller.
**Formalization:** This monotonicity reversal holds for arbitrary actual families. -/
theorem booleanOrthogonal_antitone {U W : V} (hUW : U ⊆ˢ W) :
    booleanOrthogonal hB W ⊆ˢ booleanOrthogonal hB U := by
  intro p hp
  have h := mem_booleanOrthogonal.mp hp
  exact mem_booleanOrthogonal.mpr ⟨h.1, fun q hq => h.2 q (hUW q hq)⟩

/-- **Source:** Jech, Chapter 7, complement is a cut, p.83.
**Statement:** The orthogonal of a positive-carrier family is a cut.
**Proof:** A smaller element has a smaller meet with each family member;
a meet below zero is zero.
**Formalization:** Proves the downward property of the actual constructed family. -/
theorem booleanOrthogonal_isCut {U : V} (hU : U ⊆ˢ booleanPositive B zero) :
    IsBooleanCut hB (booleanOrthogonal hB U) := by
  refine ⟨sep_subset, ?_⟩
  intro p hp q hq hpq
  have hpB := (mem_booleanPositive.mp hp).1
  have hq' := mem_booleanOrthogonal.mp hq
  have hqB := (mem_booleanPositive.mp hq'.1).1
  refine mem_booleanOrthogonal.mpr ⟨hp, ?_⟩
  intro x hx
  have hxB := (mem_booleanPositive.mp (hU x hx)).1
  have hle := hB.meet_mono hpB hxB hqB hxB hpq (hB.le_refl hxB)
  rw [hq'.2 x hx] at hle
  exact (hB.le_zero_iff (hB.meet_closed hpB hxB)).mp hle

/-- **Source:** Jech, Chapter 7, regularization contains the original cut, p.83.
**Statement:** A positive-carrier family is contained in its double orthogonal.
**Proof:** Commute the disjointness equations supplied by an orthogonal member.
**Formalization:** Gives the extensivity property without assuming downward closure. -/
theorem subset_booleanRegularization {U : V} (hU : U ⊆ˢ booleanPositive B zero) :
    U ⊆ˢ booleanRegularization hB U := by
  intro p hp
  have hpP := hU p hp
  refine mem_booleanOrthogonal.mpr ⟨hpP, ?_⟩
  intro q hq
  have hq' := mem_booleanOrthogonal.mp hq
  rw [hB.meet_comm (mem_booleanPositive.mp hpP).1 (mem_booleanPositive.mp hq'.1).1]
  exact hq'.2 p hp

/-- **Source:** Jech, Chapter 7, monotonicity of regularization, p.83.
**Statement:** Inclusion of families implies inclusion of their regularizations.
**Proof:** Apply orthogonal inclusion reversal twice.
**Formalization:** Both values are the explicitly constructed double orthogonals. -/
theorem booleanRegularization_mono {U W : V} (hUW : U ⊆ˢ W) :
    booleanRegularization hB U ⊆ˢ booleanRegularization hB W :=
  booleanOrthogonal_antitone (booleanOrthogonal_antitone hUW)

/-- **Source:** Jech, Chapter 7, complement stability in regularization, p.83.
**Statement:** Three orthogonal applications equal one on a positive-carrier family.
**Proof:** Combine extensivity with inclusion reversal in both directions.
**Formalization:** This is the idempotence mechanism for regularization. -/
theorem booleanOrthogonal_triple {U : V} (hU : U ⊆ˢ booleanPositive B zero) :
    booleanOrthogonal hB (booleanRegularization hB U) = booleanOrthogonal hB U := by
  apply Subset.antisymm
  · exact booleanOrthogonal_antitone (subset_booleanRegularization hU)
  · exact subset_booleanRegularization sep_subset

/-- **Source:** Jech, Chapter 7, idempotent regularization, p.83.
**Statement:** Regularizing twice equals regularizing once.
**Proof:** Apply the triple-orthogonal equality inside the outer orthogonal.
**Formalization:** The input is explicitly bounded by the positive carrier. -/
theorem booleanRegularization_idempotent {U : V} (hU : U ⊆ˢ booleanPositive B zero) :
    booleanRegularization hB (booleanRegularization hB U) = booleanRegularization hB U := by
  change booleanOrthogonal hB (booleanOrthogonal hB (booleanRegularization hB U)) = _
  rw [booleanOrthogonal_triple hU]
  rfl

/-- **Source:** Jech, Chapter 7, regularized cuts are regular, p.83.
**Statement:** The regularization of a positive-carrier family is a regular cut.
**Proof:** An orthogonal is downward, and double orthogonal is idempotent.
**Formalization:** Supplies actual regular cuts from arbitrary bounded families. -/
theorem booleanRegularization_isRegular {U : V} (hU : U ⊆ˢ booleanPositive B zero) :
    IsRegularBooleanCut hB (booleanRegularization hB U) :=
  ⟨booleanOrthogonal_isCut sep_subset, booleanRegularization_idempotent hU⟩

/-- **Source:** Jech, Chapter 7, least regular enlargement, p.83.
**Statement:** Any regular cut containing U contains its regularization.
**Proof:** Monotonicity maps the inclusion into the fixed target cut.
**Formalization:** This is the actual leastness property of the constructed closure. -/
theorem booleanRegularization_least {U W : V} (hW : IsRegularBooleanCut hB W)
    (hUW : U ⊆ˢ W) : booleanRegularization hB U ⊆ˢ W := by
  have h := booleanRegularization_mono (hB := hB) hUW
  rwa [hW.2] at h

/-- **Source:** Jech, Chapter 7, a cut and its complement are disjoint, p.83.
**Statement:** A positive-carrier family has empty intersection with its orthogonal.
**Proof:** A point in both would have zero self-meet and therefore be zero.
**Formalization:** Positivity excludes that endpoint from the cut carrier. -/
theorem booleanOrthogonal_intersection_empty {U : V} (hU : U ⊆ˢ booleanPositive B zero) :
    inter U (booleanOrthogonal hB U) = empty := by
  apply eq_empty
  intro p hp
  have h := mem_inter.mp hp
  have hpP := mem_booleanPositive.mp (hU p h.1)
  have he := (mem_booleanOrthogonal.mp h.2).2 p h.1
  rw [hB.meet_self hpP.1] at he
  exact hpP.2 he

/-- **Source:** Jech, Chapter 7, endpoint complements of cuts, p.83.
**Statement:** The orthogonal of the empty family is the entire positive carrier,
and the orthogonal of that carrier is empty.
**Proof:** The first disjointness condition is vacuous; the second tests each point against itself.
**Formalization:** Establishes the exact zero/unit cut boundary. -/
theorem booleanOrthogonal_endpoints (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    booleanOrthogonal hB empty = booleanPositive B zero ∧
      booleanOrthogonal hB (booleanPositive B zero) = empty := by
  constructor
  · apply ext
    intro p
    rw [mem_booleanOrthogonal]
    exact ⟨And.left, fun hp => ⟨hp, fun q hq => (not_mem_empty q hq).elim⟩⟩
  · apply eq_empty
    intro p hp
    have h := mem_booleanOrthogonal.mp hp
    have hpP := mem_booleanPositive.mp h.1
    have he := h.2 p h.1
    rw [hB.meet_self hpP.1] at he
    exact hpP.2 he

/-- **Source:** Jech, Chapter 7, endpoint regularization, p.83.
**Statement:** The empty cut and the whole positive carrier are fixed by regularization.
**Proof:** Apply the two endpoint orthogonal equations in succession.
**Formalization:** Both completion endpoints are retained as distinct candidate cuts. -/
theorem booleanRegularization_endpoints (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    booleanRegularization hB empty = empty ∧
      booleanRegularization hB (booleanPositive B zero) = booleanPositive B zero := by
  unfold booleanRegularization
  rw [(booleanOrthogonal_endpoints hB).1, (booleanOrthogonal_endpoints hB).2,
    (booleanOrthogonal_endpoints hB).1]
  exact ⟨rfl, rfl⟩

/-- **Source:** Jech, Chapter 7, complement of a principal cut, p.83.
**Statement:** The orthogonal of the principal cut of a is the principal cut of its complement.
**Proof:** Disjointness from a is comparison with its complement;
downwardness transfers this to every positive element below a.
**Formalization:** Handles a equal to zero explicitly. -/
theorem booleanOrthogonal_principal {a : V} (ha : a ∈ˢ B) :
    booleanOrthogonal hB (booleanPrincipalCut hB a) = booleanPrincipalCut hB (neg a) := by
  apply ext
  intro p
  constructor
  · intro hp
    have h := mem_booleanOrthogonal.mp hp
    refine mem_booleanPrincipalCut.mpr ⟨h.1, ?_⟩
    by_cases haz : a = zero
    · rw [haz, hB.neg_zero]
      exact hB.le_one (mem_booleanPositive.mp h.1).1
    · exact (hB.disjoint_iff_le_neg (mem_booleanPositive.mp h.1).1 ha).mp
        (h.2 a (mem_own_booleanPrincipalCut (mem_booleanPositive.mpr ⟨ha, haz⟩)))
  · intro hp
    have h := mem_booleanPrincipalCut.mp hp
    have hpB := (mem_booleanPositive.mp h.1).1
    have hpa := (hB.disjoint_iff_le_neg hpB ha).mpr h.2
    refine mem_booleanOrthogonal.mpr ⟨h.1, ?_⟩
    intro q hq
    have hq' := mem_booleanPrincipalCut.mp hq
    have hqB := (mem_booleanPositive.mp hq'.1).1
    have hle := hB.meet_mono hpB hqB hpB ha (hB.le_refl hpB) hq'.2
    rw [hpa] at hle
    exact (hB.le_zero_iff (hB.meet_closed hpB hqB)).mp hle

/-- **Source:** Jech, Chapter 7, principal cuts are regular, p.83.
**Statement:** The principal cut of every carrier element is a regular cut.
**Proof:** Orthogonal changes the generator to its complement; doing so twice returns it.
**Formalization:** The zero-generated principal cut remains included. -/
theorem booleanPrincipalCut_isRegular {a : V} (ha : a ∈ˢ B) :
    IsRegularBooleanCut hB (booleanPrincipalCut hB a) := by
  refine ⟨booleanPrincipalCut_isCut ha, ?_⟩
  unfold booleanRegularization
  rw [booleanOrthogonal_principal ha, booleanOrthogonal_principal (hB.neg_closed ha),
    hB.neg_neg ha]

/-- **Source:** Jech, Chapter 7, principal-cut test in (7.25), p.83.
**Statement:** A positive point is orthogonal to a cut exactly when
its principal cut has empty intersection with that cut.
**Proof:** A nonzero meet would witness a point of both downward cuts;
conversely such a point would contradict self-disjointness.
**Formalization:** Connects the algebraic complement with the source's set intersection condition. -/
theorem booleanOrthogonal_iff_principal_disjoint {U p : V}
    (hU : IsBooleanCut hB U) (hp : p ∈ˢ booleanPositive B zero) :
    p ∈ˢ booleanOrthogonal hB U ↔ inter (booleanPrincipalCut hB p) U = empty := by
  constructor
  · intro ho
    apply eq_empty
    intro q hq
    have h := mem_inter.mp hq
    have hq' := mem_booleanPrincipalCut.mp h.1
    have horth := (booleanOrthogonal_isCut hU.1).2 q hq'.1 p ho hq'.2
    have hi := mem_inter.mpr ⟨h.2, horth⟩
    rw [booleanOrthogonal_intersection_empty hU.1] at hi
    exact not_mem_empty q hi
  · intro he
    refine mem_booleanOrthogonal.mpr ⟨hp, ?_⟩
    intro q hq
    apply Classical.byContradiction
    intro hn
    have hpB := (mem_booleanPositive.mp hp).1
    have hqB := (mem_booleanPositive.mp (hU.1 q hq)).1
    have hr : meet p q ∈ˢ booleanPositive B zero :=
      mem_booleanPositive.mpr ⟨hB.meet_closed hpB hqB, hn⟩
    have hi : meet p q ∈ˢ inter (booleanPrincipalCut hB p) U :=
      mem_inter.mpr ⟨mem_booleanPrincipalCut.mpr ⟨hr, hB.meet_le_left hpB hqB⟩,
        hU.2 _ hr q hq (hB.meet_le_right hpB hqB)⟩
    rw [he] at hi
    exact not_mem_empty _ hi

/-!
## The source's density formula and regularity test

A positive point $p$ belongs to the regularization of a cut $U$
exactly when $U$ meets every positive principal cut below $p$.
Equivalently, for every $0<q\le p$ there is an $r\in U$ with
$r\le q$. This is the formula for the least regular cut written
on page 83.

It also identifies fixed cuts with the source's outside-point
condition. If $p$ is outside a fixed cut, the density condition
must fail at some positive $q\le p$; its principal cut misses
$U$. Conversely, if every outside point admits such a witness,
no outside point can belong to the regularization.

One further property will make the completion distributive:
regularization preserves the intersection of two cuts. Below a
point in both regularizations, first refine into the first cut,
then refine again into the second. Downward closure keeps the
second refinement inside the first cut too. This argument is
finite; it makes no countable or transfinite choices.

<details class="proof" markdown="1">
<summary>Proof of the density and intersection formulas</summary>

If $p$ is in the double orthogonal but a positive $q\le p$ has
no smaller point in $U$, the principal-cut test puts $q$ in
$U^\perp$. Then $p\cdot q=0$, whereas $q\le p$ gives
$p\cdot q=q\ne0$, a contradiction. Conversely, if $p$ is not
disjoint from some member of $U^\perp$, their positive meet
can be refined into $U$ by the density premise. It remains in
$U^\perp$ by downward closure, contradicting disjointness.

For the intersection identity, monotonicity gives one inclusion.
For the other, take any positive $q$ below a point in both
regularizations. Refine $q$ to $r\in U$, then refine $r$ to
$s\in W$. Since $s\le r$, downwardness puts $s$ in $U$ as
well. Thus $s\in U\cap W$ and the density criterion applies.
Arbitrary intersections of regular cuts are regular because
regularization of their intersection is contained in every one
of the fixed cuts.

</details>
-/

/-- **Source:** Jech, Chapter 7, formula for the least regular cut, p.83.
**Statement:** A positive point belongs to the regularization exactly
when every positive smaller point has a still smaller member of the cut.
**Proof:** Use the principal-cut disjointness criterion in one direction;
in the other refine a hypothetical nonzero meet into the cut.
**Formalization:** All refinements stay in the actual positive carrier. -/
theorem booleanRegularization_density {U p : V} (hU : IsBooleanCut hB U)
    (hp : p ∈ˢ booleanPositive B zero) :
    p ∈ˢ booleanRegularization hB U ↔
      ∀ q, q ∈ˢ booleanPositive B zero → BooleanLE zero meet neg q p →
        ∃ r, r ∈ˢ U ∧ BooleanLE zero meet neg r q := by
  constructor
  · intro hpR q hq hqp
    apply Classical.byContradiction
    intro hn
    have hempty : inter (booleanPrincipalCut hB q) U = empty := by
      apply eq_empty
      intro r hr
      have h := mem_inter.mp hr
      exact hn ⟨r, h.2, (mem_booleanPrincipalCut.mp h.1).2⟩
    have hqO := (booleanOrthogonal_iff_principal_disjoint hU hq).mpr hempty
    have hpB := (mem_booleanPositive.mp hp).1
    have hqB := (mem_booleanPositive.mp hq).1
    have he : q = zero := by
      calc
        q = meet q p := ((hB.le_iff_meet_eq hqB hpB).mp hqp).symm
        _ = meet p q := hB.meet_comm hqB hpB
        _ = zero := (mem_booleanOrthogonal.mp hpR).2 q hqO
    exact (mem_booleanPositive.mp hq).2 he
  · intro hd
    refine mem_booleanOrthogonal.mpr ⟨hp, ?_⟩
    intro q hq
    apply Classical.byContradiction
    intro hn
    have hpB := (mem_booleanPositive.mp hp).1
    have hqP := (mem_booleanOrthogonal.mp hq).1
    have hqB := (mem_booleanPositive.mp hqP).1
    have hrP : meet p q ∈ˢ booleanPositive B zero :=
      mem_booleanPositive.mpr ⟨hB.meet_closed hpB hqB, hn⟩
    obtain ⟨r, hrU, hrle⟩ := hd (meet p q) hrP (hB.meet_le_left hpB hqB)
    have hrP' := hU.1 r hrU
    have hrO := (booleanOrthogonal_isCut hU.1).2 r hrP' q hq
      (hB.le_trans (mem_booleanPositive.mp hrP').1 (hB.meet_closed hpB hqB) hqB
        hrle (hB.meet_le_right hpB hqB))
    have hi := mem_inter.mpr ⟨hrU, hrO⟩
    rw [booleanOrthogonal_intersection_empty hU.1] at hi
    exact not_mem_empty r hi

/-- **Source:** Jech, Chapter 7, exact regularity condition (7.25), p.83.
**Statement:** A regular cut is exactly a cut such that every positive
outside point has a positive smaller point whose principal cut misses it.
**Proof:** Failure of the density criterion produces that witness;
the same witness excludes an outside point from the regularization.
**Formalization:** Proves equivalence with the printed condition, with
all positive-carrier qualifications explicit. -/
theorem regularBooleanCut_iff_source {U : V} :
    IsRegularBooleanCut hB U ↔ IsBooleanCut hB U ∧
      ∀ p, p ∈ˢ booleanPositive B zero → ¬ p ∈ˢ U →
        ∃ q, q ∈ˢ booleanPositive B zero ∧ BooleanLE zero meet neg q p ∧
          inter (booleanPrincipalCut hB q) U = empty := by
  constructor
  · intro hU
    refine ⟨hU.1, ?_⟩
    intro p hp hpnot
    apply Classical.byContradiction
    intro hn
    apply hpnot
    have hpR : p ∈ˢ booleanRegularization hB U := by
      apply (booleanRegularization_density hU.1 hp).mpr
      intro q hq hqp
      have hne : inter (booleanPrincipalCut hB q) U ≠ empty :=
        fun he => hn ⟨q, hq, hqp, he⟩
      obtain ⟨r, hr⟩ := nonempty_iff_ne_empty.mpr hne
      have hh := mem_inter.mp hr
      exact ⟨r, hh.2, (mem_booleanPrincipalCut.mp hh.1).2⟩
    exact hU.2 ▸ hpR
  · rintro ⟨hU, hsource⟩
    refine ⟨hU, Subset.antisymm ?_ (subset_booleanRegularization hU.1)⟩
    intro p hpR
    apply Classical.byContradiction
    intro hpnot
    have hp := (mem_booleanOrthogonal.mp hpR).1
    obtain ⟨q, hq, hqp, he⟩ := hsource p hp hpnot
    obtain ⟨r, hrU, hrq⟩ := (booleanRegularization_density hU hp).mp hpR q hq hqp
    have hr : r ∈ˢ inter (booleanPrincipalCut hB q) U :=
      mem_inter.mpr ⟨mem_booleanPrincipalCut.mpr ⟨hU.1 r hrU, hrq⟩, hrU⟩
    rw [he] at hr
    exact not_mem_empty r hr

/-- **Source:** Jech, Chapter 7, unions of downward cuts, p.83.
**Statement:** The union of two cuts is a cut.
**Proof:** A member comes from one operand, whose downward closure applies.
**Formalization:** This closure is used before regularizing the join. -/
theorem booleanCut_union {U W : V} (hU : IsBooleanCut hB U) (hW : IsBooleanCut hB W) :
    IsBooleanCut hB (binUnion U W) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    exact (mem_binUnion.mp hp).elim (hU.1 p) (hW.1 p)
  · intro p hp q hq hpq
    rcases mem_binUnion.mp hq with hq | hq
    · exact mem_binUnion.mpr (Or.inl (hU.2 p hp q hq hpq))
    · exact mem_binUnion.mpr (Or.inr (hW.2 p hp q hq hpq))

/-- **Source:** Jech, Chapter 7, intersections of cuts, p.83.
**Statement:** The intersection of two cuts is a cut.
**Proof:** A positive smaller point stays in both downward families.
**Formalization:** Supplies the domain condition for the regularization intersection law. -/
theorem booleanCut_inter {U W : V} (hU : IsBooleanCut hB U) (hW : IsBooleanCut hB W) :
    IsBooleanCut hB (inter U W) := by
  refine ⟨fun p hp => hU.1 p (mem_inter.mp hp).1, ?_⟩
  intro p hp q hq hpq
  exact mem_inter.mpr ⟨hU.2 p hp q (mem_inter.mp hq).1 hpq,
    hW.2 p hp q (mem_inter.mp hq).2 hpq⟩

/-- **Source:** Jech, Chapter 7, intersections of regular cuts, p.83.
**Statement:** A relative intersection of any internal family of cuts is a cut.
**Proof:** Apply downward closure in each member family.
**Formalization:** The empty family gives the entire positive carrier. -/
theorem booleanCut_familyInter {C : V} (hC : ∀ U, U ∈ˢ C → IsBooleanCut hB U) :
    IsBooleanCut hB (familyInter (booleanPositive B zero) C) := by
  refine ⟨sep_subset, ?_⟩
  intro p hp q hq hpq
  refine mem_familyInter.mpr ⟨hp, ?_⟩
  intro U hU
  exact (hC U hU).2 p hp q ((mem_familyInter.mp hq).2 U hU) hpq

/-- **Source:** Jech, Chapter 7, arbitrary intersections of regular cuts, p.83.
**Statement:** The relative intersection of any internal family of regular cuts is regular.
**Proof:** Its regularization is contained in each fixed member by leastness,
while extensivity gives the reverse inclusion.
**Formalization:** Includes the empty intersection and its whole-carrier value. -/
theorem regularBooleanCut_familyInter {C : V}
    (hC : ∀ U, U ∈ˢ C → IsRegularBooleanCut hB U) :
    IsRegularBooleanCut hB (familyInter (booleanPositive B zero) C) := by
  have hc := booleanCut_familyInter (fun U hU => (hC U hU).1)
  refine ⟨hc, Subset.antisymm ?_ (subset_booleanRegularization hc.1)⟩
  intro p hp
  refine mem_familyInter.mpr ⟨(mem_booleanOrthogonal.mp hp).1, ?_⟩
  intro U hU
  exact booleanRegularization_least (hC U hU)
    (fun q hq => (mem_familyInter.mp hq).2 U hU) p hp

/-- **Source:** Jech, Chapter 7, finite-intersection property of regularization, p.83.
**Statement:** Regularization of the intersection of two cuts equals
the intersection of their regularizations.
**Proof:** One inclusion is monotonicity; for the other, refine into
the first cut and then into the second, preserving the first by downward closure.
**Formalization:** Proves the property that yields distributivity of the completed algebra. -/
theorem booleanRegularization_inter {U W : V}
    (hU : IsBooleanCut hB U) (hW : IsBooleanCut hB W) :
    booleanRegularization hB (inter U W) =
      inter (booleanRegularization hB U) (booleanRegularization hB W) := by
  apply Subset.antisymm
  · intro p hp
    exact mem_inter.mpr ⟨booleanRegularization_mono (inter_subset_left U W) p hp,
      booleanRegularization_mono (inter_subset_right U W) p hp⟩
  · intro p hp
    have h := mem_inter.mp hp
    have hpP := (mem_booleanOrthogonal.mp h.1).1
    apply (booleanRegularization_density (booleanCut_inter hU hW) hpP).mpr
    intro q hq hqp
    obtain ⟨r, hrU, hrq⟩ := (booleanRegularization_density hU hpP).mp h.1 q hq hqp
    have hrP := hU.1 r hrU
    have hrp := hB.le_trans (mem_booleanPositive.mp hrP).1
      (mem_booleanPositive.mp hq).1 (mem_booleanPositive.mp hpP).1 hrq hqp
    obtain ⟨s, hsW, hsr⟩ := (booleanRegularization_density hW hpP).mp h.2 r hrP hrp
    have hsP := hW.1 s hsW
    exact ⟨s, mem_inter.mpr ⟨hU.2 s hsP r hrU hsr, hsW⟩,
      hB.le_trans (mem_booleanPositive.mp hsP).1 (mem_booleanPositive.mp hrP).1
        (mem_booleanPositive.mp hq).1 hsr hrq⟩

/-- **Source:** Jech, Chapter 7, complement of a union of cuts, p.83.
**Statement:** Orthogonal of a union is the intersection of the two orthogonals.
**Proof:** Disjointness from every member of either family is exactly both disjointness conditions.
**Formalization:** An exact equality for arbitrary internal families. -/
theorem booleanOrthogonal_union (U W : V) :
    booleanOrthogonal hB (binUnion U W) =
      inter (booleanOrthogonal hB U) (booleanOrthogonal hB W) := by
  apply ext
  intro p
  rw [mem_booleanOrthogonal, mem_inter, mem_booleanOrthogonal, mem_booleanOrthogonal]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨⟨hp, fun q hq => h q (mem_binUnion.mpr (Or.inl hq))⟩,
      ⟨hp, fun q hq => h q (mem_binUnion.mpr (Or.inr hq))⟩⟩
  · rintro ⟨⟨hp, hU⟩, _, hW⟩
    exact ⟨hp, fun q hq => (mem_binUnion.mp hq).elim (hU q) (hW q)⟩

/-- **Source:** Jech, Chapter 7, complements are regular cuts, p.83.
**Statement:** The orthogonal of a positive-carrier family is itself a regular cut.
**Proof:** It is downward closed and the triple-orthogonal identity makes it fixed.
**Formalization:** Verifies the completion's proposed complement stays in its carrier. -/
theorem booleanOrthogonal_isRegular {U : V} (hU : U ⊆ˢ booleanPositive B zero) :
    IsRegularBooleanCut hB (booleanOrthogonal hB U) :=
  ⟨booleanOrthogonal_isCut hU, booleanOrthogonal_triple hU⟩

/-- **Source:** Jech, Chapter 7, zero and unit principal cuts, p.83.
**Statement:** The principal cut of zero is empty; the principal cut of one
is the whole positive carrier.
**Proof:** Only zero lies below zero, while every positive element lies below one.
**Formalization:** Makes both endpoint cases of the eventual embedding explicit. -/
theorem booleanPrincipalCut_endpoints (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    booleanPrincipalCut hB zero = empty ∧
      booleanPrincipalCut hB one = booleanPositive B zero := by
  constructor
  · apply eq_empty
    intro p hp
    have h := mem_booleanPrincipalCut.mp hp
    have hpP := mem_booleanPositive.mp h.1
    exact hpP.2 ((hB.le_zero_iff hpP.1).mp h.2)
  · apply ext
    intro p
    rw [mem_booleanPrincipalCut]
    exact ⟨And.left, fun hp => ⟨hp, hB.le_one (mem_booleanPositive.mp hp).1⟩⟩

end Jech.Chapter07
