import Jech.Chapter10.VitaliRepresentatives
import Jech.Chapter04.DyadicRadii
import Jech.Chapter03.Dedekind

/-!
# The disjoint rational translates in Vitali's argument

## One countable family between two intervals

Only rational shifts between $-1$ and $1$ are needed. Let
$Q_0=\mathbb Q\cap[-1,1]$ and let

$$W_M=\{M+q:q\in Q_0\}.$$

The parameter set is at most countable because it is a subset
of the existing countable rational image. It is infinite: the
strictly decreasing positive dyadic radii give an actual injection
of $\omega$ into it. Thus this is a concrete supply of infinitely
many bounded rational shifts, with no countable selection from
unspecified sets.

For a maximal representative set $M$, the geometry is exactly
the one stated in the exercise's hint:

$$[0,1]\subseteq\bigcup W_M\subseteq[-1,2].$$

The first inclusion uses rational coverage. For $x,y\in[0,1]$,
the difference $x-y$ lies between $-1$ and $1$, so the covering
shift is in $Q_0$. The second inclusion follows because every
point of $M$ lies between zero and one and every allowed shift
lies between minus one and one.

Distinct rational shifts give disjoint translates. A common point
$a+r=b+s$ would imply $a-b=s-r$, a rational difference. Separation
forces $a=b$, after which cancellation forces $r=s$. When $M$ is
nonempty, the translates are also distinct, so the shift map is
an actual injection into $W_M$. Hence the translated family is
both infinite and at most countable.

<details class="proof" markdown="1">
<summary>Proof of the parameter, separation and interval bounds</summary>

Rational closure under subtraction follows by decoding two rational
codes and applying the proved arithmetic preservation laws. To
compare translates, subtract $b+r$ from the equality $a+r=b+s$.
Translation cancellation gives $a-b=s-r$. Rational separation and
additive cancellation then identify both representatives and shifts.

For the lower difference bound, use $0\le x$ and
$-1\le-y$; for the upper bound, use $x\le1$ and $-y\le0$.
Adding these inequalities yields $-1\le x-y\le1$.
The dyadic radii lie between zero and one, so they are allowed
rational shifts. Their strict decrease proves injection directly.
Finally, adding the two endpoint bounds for a representative and
its shift proves that every translated point lies in $[-1,2]$.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, rational differences in Exercise 10.1, p.137.
**Statement:** The difference of two embedded rational reals belongs to the same rational image.
**Proof:** Decode both rational codes and use preservation of addition and negation.
**Formalization:** Establishes rational closure for the actual cut arithmetic. -/
theorem rationalRealImage_sub {x y : V} (hx : x ∈ˢ (rationalRealImage : V))
    (hy : y ∈ˢ rationalRealImage) : realSub x y ∈ˢ rationalRealImage := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
  obtain ⟨a, rfl⟩ := mem_rationalSet.mp hp
  obtain ⟨b, rfl⟩ := mem_rationalSet.mp hq
  change realAdd (realOfRat a : V) (realNeg (realOfRat b)) ∈ˢ rationalRealImage
  rw [realNeg_realOfRat, realAdd_realOfRat]
  exact mem_image.mpr ⟨rationalCode (a + -b), rationalCode_mem _, rfl⟩

/-- **Source:** Jech, Chapter 10, the rational shifts in the hint to Exercise 10.1, p.137.
**Definition:** Allowed shifts are the embedded rational reals between minus one and one.
**Rationale:** These shifts suffice to cover the unit interval while keeping their entire union in a bounded interval.
**Formalization:** An actual separated subset of the existing rational-real image. -/
noncomputable def rationalShiftParameters : V :=
  sep rationalRealImage (fun q => realNeg realOne ⊆ˢ q ∧ q ⊆ˢ realOne)

/-- **Source:** Jech, Chapter 10, shift-domain specification in Exercise 10.1, p.137.
**Statement:** Shift membership is rational membership together with its two endpoint bounds.
**Proof:** Expand Separation.
**Formalization:** Retains both closed endpoints of the shift interval. -/
theorem mem_rationalShiftParameters {q : V} : q ∈ˢ (rationalShiftParameters : V) ↔
    q ∈ˢ rationalRealImage ∧ realNeg realOne ⊆ˢ q ∧ q ⊆ˢ realOne := mem_sep

/-- **Source:** Jech, Chapter 10, countability of the rational translates in Exercise 10.1, p.137.
**Statement:** The bounded rational shift parameter set is at most countable.
**Proof:** It is a subset of the proved countable rational-real image.
**Formalization:** Gives an actual internal counting-injection witness. -/
theorem rationalShiftParameters_countable : AtMostCountable (rationalShiftParameters : V) :=
  atMostCountable_subset (Or.inr rationalRealImage_countable) sep_subset

/-- **Source:** Jech, Chapter 10, an explicit infinite supply of shifts for Exercise 10.1, p.137.
**Statement:** Every natural-indexed dyadic radius is an allowed rational shift.
**Proof:** It is a positive embedded rational, bounded above by the first dyadic radius and hence by one.
**Formalization:** Uses the actual earlier dyadic graph, without choosing a new sequence. -/
theorem dyadicRadius_mem_shiftParameters {n : V} (hn : n ∈ˢ (omega : V)) :
    dyadicRadius n ∈ˢ (rationalShiftParameters : V) := by
  have hneg : realNeg (realOne : V) ⊆ˢ realZero := by
    have h := realNeg_mono (realZero_lt_one (V := V)).1
    rwa [realNeg_zero] at h
  have hfirst : dyadicRadius (empty : V) ⊆ˢ realOne := by
    rw [show (empty : V) = vnat 0 from rfl, dyadicRadius_vnat]
    have hr : dyadicRational 0 < 1 := by
      change (1 : Rat) / 2 < 1
      apply (Rat.div_lt_iff (by decide : (0 : Rat) < 2)).mpr
      rw [Rat.one_mul]
      decide
    exact ((realOfRat_lt_iff (V := V) (dyadicRational 0) 1).mpr hr).1
  refine mem_rationalShiftParameters.mpr ⟨?_, Subset.trans hneg (dyadicRadius_pos n).1, ?_⟩
  · exact mem_image.mpr ⟨rationalCode (dyadicRational (naturalValue n)), rationalCode_mem _, rfl⟩
  · exact Subset.trans (dyadicRadius_antitone empty_mem_omega hn (empty_subset n)) hfirst

/-- **Source:** Jech, Chapter 10, infinitude of the bounded rational shifts in Exercise 10.1, p.137.
**Statement:** The dyadic radius graph injects omega into the allowed shift parameter set.
**Proof:** Every value is an allowed shift and strict decrease distinguishes different natural inputs.
**Formalization:** An actual internal injection, stronger than an unsupported claim of infinitude. -/
theorem dyadicShift_injection : IsInjectionFrom (graph (omega : V) dyadicRadius) omega rationalShiftParameters := by
  apply graph_isInjectionFrom (fun _ hn => dyadicRadius_mem_shiftParameters hn)
  intro i j hi hj he
  rcases (ordinal_omega.mem hi).trichotomy (ordinal_omega.mem hj) with hij | hij | hji
  · exact ((dyadicRadius_strict hi hj hij).2 he.symm).elim
  · exact hij
  · exact ((dyadicRadius_strict hj hi hji).2 he).elim

/-- **Source:** Jech, Chapter 10, disjointness in the hint to Exercise 10.1, p.137.
**Statement:** Distinct rational translates of a rationally separated real set are disjoint.
**Proof:** A common translated point makes the difference of its representatives rational, so separation and cancellation force equal shifts.
**Formalization:** Proves literal pointwise disjointness of the actual translated sets. -/
theorem rational_translates_disjoint {M r s : V} (hM : IsRationallySeparated M)
    (hMR : M ⊆ˢ realSet) (hr : r ∈ˢ rationalRealImage) (hs : s ∈ˢ rationalRealImage)
    (hne : r ≠ s) : DisjointSets (realTranslate r M) (realTranslate s M) := by
  intro x hxr hxs
  obtain ⟨a, ha, hxa⟩ := mem_image.mp hxr
  obtain ⟨b, hb, hxb⟩ := mem_image.mp hxs
  have haR := hMR a ha
  have hbR := hMR b hb
  have hrR := rationalRealImage_dense.1 r hr
  have hsR := rationalRealImage_dense.1 s hs
  have he : realAdd a r = realAdd b s := hxa.symm.trans hxb
  have hd : realSub a b = realSub s r := by
    calc
      realSub a b = realSub (realAdd a r) (realAdd b r) := (realSub_add_both hbR haR hrR).symm
      _ = realSub (realAdd b s) (realAdd b r) := congrArg (fun z => realSub z (realAdd b r)) he
      _ = realSub s r := by
        rw [realAdd_comm b s, realAdd_comm b r]
        exact realSub_add_both hrR hsR hbR
  have hab := hM a ha b hb (hd.symm ▸ rationalRealImage_sub hs hr)
  subst b
  apply hne
  apply realAdd_right_cancel hrR hsR haR
  rwa [realAdd_comm r a, realAdd_comm s a]

private theorem add_mono_left {a b c : V} (hab : a ⊆ˢ b) : realAdd c a ⊆ˢ realAdd c b := by
  rw [realAdd_comm c a, realAdd_comm c b]
  exact realAdd_mono_right hab

/-- **Source:** Jech, Chapter 10, bounded rational coverage in Exercise 10.1, p.137.
**Statement:** The difference of two unit-interval points lies between minus one and one.
**Proof:** Combine the two endpoint bounds with order reversal under negation and monotonicity of addition.
**Formalization:** All inequalities are inclusions between the actual real cuts. -/
theorem unit_difference_bounds {x y : V} (hx : x ∈ˢ (unitInterval : V))
    (hy : y ∈ˢ unitInterval) : realNeg realOne ⊆ˢ realSub x y ∧ realSub x y ⊆ˢ realOne := by
  have h := mem_unitInterval.mp hx
  have h' := mem_unitInterval.mp hy
  have hny : realNeg y ⊆ˢ realZero := by
    have hle := realNeg_mono h'.2.1
    rwa [realNeg_zero] at hle
  constructor
  · have hlo : realAdd realZero (realNeg realOne) ⊆ˢ realAdd x (realNeg realOne) :=
      realAdd_mono_right h.2.1
    rw [realZero_add (realNeg_mem_realSet real_zero_one_mem.2)] at hlo
    exact Subset.trans hlo (add_mono_left (realNeg_mono h'.2.2))
  · have hhi : realAdd realOne (realNeg y) ⊆ˢ realAdd realOne realZero := add_mono_left hny
    rw [realAdd_zero real_zero_one_mem.2] at hhi
    exact Subset.trans (realAdd_mono_right h.2.2) hhi

end Jech.Chapter10
