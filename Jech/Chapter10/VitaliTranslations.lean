import Jech.Chapter10.OrdinalVitaliTranslations
import Jech.Chapter10.VitaliRepresentatives
import Jech.Chapter04.DyadicOrdinalRadiiBridge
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
  have hQ := ordinalRationalReals_eq (V := V)
  have h : realOrdinalSub x y ∈ˢ ordinalRationalReals :=
    ordinalRationalReals_sub (hQ.symm ▸ hx) (hQ.symm ▸ hy)
  simpa only [realOrdinalSub_eq, hQ] using h

/-- **Source:** Jech, Chapter 10, the rational shifts in the hint to Exercise 10.1, p.137.
**Definition:** Allowed shifts are the embedded rational reals between minus one and one.
**Rationale:** These shifts suffice to cover the unit interval while keeping their entire union in a bounded interval.
**Formalization:** An actual separated subset of the existing rational-real image. -/
noncomputable def rationalShiftParameters : V :=
  sep rationalRealImage (fun q => realNeg realOne ⊆ˢ q ∧ q ⊆ˢ realOne)

/-- **Source:** Jech, Chapter 10, bounded rational shifts in Exercise 10.1, p. 137.
**Statement:** The ordinal and existing bounded rational shift carriers agree.
**Proof:** The rational images and interval endpoints agree exactly.
**Formalization:** The result is equality of their internal Separation sets. -/
theorem ordinalRationalShiftParameters_eq : (ordinalRationalShiftParameters : V) = rationalShiftParameters := by
  simp only [ordinalRationalShiftParameters, rationalShiftParameters, ordinalRationalReals_eq,
    realOrdinalNeg_eq, realOrdinalOne_eq]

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
  (ordinalRationalShiftParameters_eq (V := V)) ▸ ordinalRationalShiftParameters_countable

/-- **Source:** Jech, Chapter 10, an explicit infinite supply of shifts for Exercise 10.1, p.137.
**Statement:** Every ordinal dyadic radius is an allowed rational shift.
**Proof:** Its reduced rational weight gives its principal cut, which is positive and bounded by one.
**Formalization:** The bound and membership use the actual radius at an internal natural index. -/
theorem dyadicOrdinalRadius_mem_shiftParameters {n : V} (hn : n ∈ˢ (omega : V)) :
    dyadicOrdinalRadius n ∈ˢ (rationalShiftParameters : V) := by
  simpa only [ordinalRationalShiftParameters_eq] using ordinalDyadicRadius_mem_shiftParameters hn

/-- **Source:** Jech, Chapter 10, an explicit infinite supply of shifts for Exercise 10.1, p.137.
**Statement:** Every natural-indexed dyadic radius is an allowed rational shift.
**Proof:** Identify it with the ordinal dyadic radius at the same index.
**Formalization:** Membership concerns the same cut in both presentations. -/
theorem dyadicRadius_mem_shiftParameters {n : V} (hn : n ∈ˢ (omega : V)) :
    dyadicRadius n ∈ˢ (rationalShiftParameters : V) :=
  (dyadicOrdinalRadius_eq hn) ▸ dyadicOrdinalRadius_mem_shiftParameters hn

/-- **Source:** Jech, Chapter 10, infinitude of the bounded rational shifts in Exercise 10.1, p.137.
**Statement:** The ordinal dyadic radius graph injects omega into the allowed shift parameter set.
**Proof:** Every value is an allowed shift and strict decrease distinguishes different internal indices.
**Formalization:** The graph is separated from omega times the shift parameter set. -/
theorem dyadicOrdinalShift_injection :
    IsInjectionFrom (boundedGraph (omega : V) rationalShiftParameters dyadicOrdinalRadius) omega rationalShiftParameters := by
  simpa only [ordinalRationalShiftParameters_eq] using (ordinalDyadicShift_injection (V := V))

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
  have hR := realOrdinalSet_eq_realSet (V := V)
  have hQ := ordinalRationalReals_eq (V := V)
  simpa only [ordinalRealTranslate_eq_realTranslate] using
    ordinalRationalTranslates_disjoint (isOrdinalRationallySeparated_iff.mpr hM) (hR.symm ▸ hMR)
      (hQ.symm ▸ hr) (hQ.symm ▸ hs) hne

/-- **Source:** Jech, Chapter 10, bounded rational coverage in Exercise 10.1, p.137.
**Statement:** The difference of two unit-interval points lies between minus one and one.
**Proof:** Combine the two endpoint bounds with order reversal under negation and monotonicity of addition.
**Formalization:** All inequalities are inclusions between the actual real cuts. -/
theorem unit_difference_bounds {x y : V} (hx : x ∈ˢ (unitInterval : V))
    (hy : y ∈ˢ unitInterval) : realNeg realOne ⊆ˢ realSub x y ∧ realSub x y ⊆ˢ realOne := by
  have hI := ordinalUnitInterval_eq (V := V)
  simpa only [realOrdinalSub_eq, realOrdinalNeg_eq, realOrdinalOne_eq] using
    ordinalUnitDifference_bounds (hI.symm ▸ hx) (hI.symm ▸ hy)

end Jech.Chapter10
