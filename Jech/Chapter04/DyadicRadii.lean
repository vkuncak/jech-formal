import Jech.Chapter04.MetricSpaces

/-!
# A shared sequence of shrinking radii

## Positive dyadic radii

The Baire metric assigns distance $2^{-(n+1)}$ when two sequences
first differ at position $n$. The same scale is useful for shrinking
neighborhoods and metric branching arguments. We therefore construct
one common sequence of positive real radii

$$r_n=\frac{1}{2^{n+1}}.$$

These are principal rational cuts in the already constructed real
carrier. They strictly decrease, satisfy $r_{n+1}+r_{n+1}=r_n$, and
eventually lie below every positive real number. The exponent shift
is intentional: $r_0=1/2$, as in the source's Baire metric.

<details class="proof" markdown="1">
<summary>Proof of the radius estimates</summary>

Positive powers of two have positive reciprocals. A larger natural
exponent gives a larger denominator and a strictly smaller reciprocal.
The successor power law makes doubling the next radius recover the
current one.

For coinitiality among positive radii, first choose a positive rational
strictly inside the given positive real cut. The Archimedean property
of rational arithmetic gives a natural bound on its reciprocal, while
powers of two eventually exceed that bound. Inverting the positive
inequality gives a dyadic radius below the chosen rational and hence
below the original real. Monotonicity gives the same bound for every
later natural index. The numeral bridge transfers these arithmetic
proofs to the actual internal natural and real carriers.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, Baire metric scale, p.42.
**Definition:** The rational dyadic radius at n is one divided by two to n+1.
**Rationale:** This is the exact arithmetic value in the source metric.
**Formalization:** Auxiliary rational arithmetic is subsequently embedded as actual real cuts. -/
def dyadicRational (n : Nat) : Rat := 1 / (2 ^ (n + 1))

/-- **Source:** Jech, Chapter 4, positivity of the Baire metric scale, p.42.
**Statement:** Every dyadic rational radius is positive.
**Proof:** A positive power of two has a positive reciprocal.
**Formalization:** Uses the pinned, proved rational arithmetic implementation. -/
theorem dyadicRational_pos (n : Nat) : 0 < dyadicRational n := by
  unfold dyadicRational
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))

private theorem rational_inverse_strict {a b : Rat} (ha : 0 < a) (hb : 0 < b)
    (hab : a < b) : b⁻¹ < a⁻¹ := by
  have hm := Rat.mul_lt_mul_of_pos_right hab (Rat.inv_pos.mpr hb)
  rw [Rat.mul_inv_cancel b (Rat.ne_of_gt hb)] at hm
  have hh : b⁻¹ < 1 / a := (Rat.lt_div_iff ha).mpr (by simpa only [Rat.mul_comm] using hm)
  simpa only [Rat.div_def, Rat.one_mul] using hh

/-- **Source:** Jech, Chapter 4, shrinking Baire radii, p.42.
**Statement:** Increasing the natural index strictly decreases its dyadic rational radius.
**Proof:** Positive integer powers of two strictly increase, and positive inversion reverses order.
**Formalization:** Natural cast and power identities justify the rational comparison. -/
theorem dyadicRational_strict {m n : Nat} (h : m < n) :
    dyadicRational n < dyadicRational m := by
  have hpow : (2 : Rat) ^ (m + 1) < 2 ^ (n + 1) := by
    have hnat : 2 ^ (m + 1) < 2 ^ (n + 1) :=
      Nat.pow_lt_pow_of_lt (by decide) (Nat.add_lt_add_right h 1)
    have hrat := Rat.natCast_lt_natCast.mpr hnat
    simpa only [Rat.natCast_pow, Rat.natCast_ofNat] using hrat
  unfold dyadicRational
  simpa only [Rat.div_def, Rat.one_mul] using
    rational_inverse_strict (Rat.pow_pos (by decide)) (Rat.pow_pos (by decide)) hpow

/-- **Source:** Jech, Chapter 4, dyadic scale in metric estimates, pp.40–44.
**Statement:** Twice the next dyadic rational radius equals the current one.
**Proof:** Expand the successor power and its reciprocal, then simplify rational arithmetic.
**Formalization:** The equality retains the source's n+1 indexing convention. -/
theorem dyadicRational_double (n : Nat) :
    dyadicRational (n + 1) + dyadicRational (n + 1) = dyadicRational n := by
  unfold dyadicRational
  rw [Rat.pow_succ]
  simp only [Rat.div_def, Rat.inv_mul_rev, Rat.one_mul]
  grind

/-- **Source:** Jech, Chapter 4, arbitrarily small metric scales, pp.40–44.
**Statement:** Some dyadic rational radius is smaller than any prescribed positive rational.
**Proof:** Bound its reciprocal by a natural and then by a larger power of two.
**Formalization:** The rational Archimedean bound is obtained from the exact integer floor. -/
theorem dyadicRational_small {q : Rat} (hq : 0 < q) :
    ∃ n : Nat, dyadicRational n < q := by
  let m := q⁻¹.floor.natAbs + 1
  have hi : q⁻¹.floor + 1 ≤ (m : Int) := Int.add_le_add_right Int.le_natAbs 1
  have hr : ((q⁻¹.floor + 1 : Int) : Rat) ≤ (m : Rat) := Rat.intCast_le_intCast.mpr hi
  have hbound : q⁻¹ < (m : Rat) := by
    have hfloor := Rat.lt_floor_add_one q⁻¹
    grind
  have hnat : m < 2 ^ (m + 1) := Nat.lt_trans (Nat.lt_succ_self m) Nat.lt_two_pow_self
  have hpow : (m : Rat) < (2 : Rat) ^ (m + 1) := by
    have h := Rat.natCast_lt_natCast.mpr hnat
    simpa only [Rat.natCast_pow, Rat.natCast_ofNat] using h
  have hlt : q⁻¹ < (2 : Rat) ^ (m + 1) := by grind
  have hmul := Rat.mul_lt_mul_of_pos_left hlt hq
  rw [Rat.mul_inv_cancel q (Rat.ne_of_gt hq)] at hmul
  exact ⟨m, (Rat.div_lt_iff (Rat.pow_pos (by decide))).mpr hmul⟩

/-- **Source:** Jech, Chapter 4, actual Baire metric radii, p.42.
**Definition:** The internal dyadic radius is the principal real cut of
one divided by two to the decoded natural index plus one.
**Rationale:** Distances must belong to the constructed real carrier.
**Formalization:** Non-natural inputs use the irrelevant totalized numeral decoder. -/
noncomputable def dyadicRadius (n : V) : V := realOfRat (dyadicRational (naturalValue n))

/-- **Source:** Jech, Chapter 4, dyadic numeral bridge, p.42.
**Statement:** An internal numeral has precisely the advertised rational radius.
**Proof:** Decode its unique natural name.
**Formalization:** Gives the exact one-over-two-to-n-plus-one formula. -/
theorem dyadicRadius_vnat (n : Nat) :
    dyadicRadius (vnat n : V) = realOfRat (dyadicRational n) := by
  unfold dyadicRadius
  rw [naturalValue_vnat]

/-- **Source:** Jech, Chapter 4, real-valued Baire metric scale, p.42.
**Statement:** Every dyadic radius is an actual real cut.
**Proof:** It is a principal rational real.
**Formalization:** This carrier theorem also applies to the totalized off-natural inputs. -/
theorem dyadicRadius_mem (n : V) : dyadicRadius n ∈ˢ (realSet : V) := realOfRat_mem _

/-- **Source:** Jech, Chapter 4, positive Baire metric radii, p.42.
**Statement:** Every dyadic radius is strictly positive.
**Proof:** Transfer rational positivity through the principal-cut order bridge.
**Formalization:** The comparison is the actual strict real-cut inclusion. -/
theorem dyadicRadius_pos (n : V) : RealLT realZero (dyadicRadius n) :=
  (realOfRat_lt_iff 0 _).mpr (dyadicRational_pos _)

/-- **Source:** Jech, Chapter 4, strict shrinking of the Baire scale, p.42.
**Statement:** If one natural index precedes another, the later radius is strictly smaller.
**Proof:** Name both indices by numerals and transfer the proved rational inequality.
**Formalization:** Index order is actual internal membership. -/
theorem dyadicRadius_strict {m n : V} (hm : m ∈ˢ (omega : V))
    (hn : n ∈ˢ (omega : V)) (hmn : m ∈ˢ n) : RealLT (dyadicRadius n) (dyadicRadius m) := by
  obtain ⟨i, rfl⟩ := mem_omega_iff.mp hm
  obtain ⟨j, rfl⟩ := mem_omega_iff.mp hn
  rw [dyadicRadius_vnat, dyadicRadius_vnat, realOfRat_lt_iff]
  exact dyadicRational_strict (finiteOrdinal_mem_iff.mp hmn)

/-- **Source:** Jech, Chapter 4, comparison of Baire metric scales, p.42.
**Statement:** Increasing a natural index weakly decreases the radius.
**Proof:** Split ordinal inclusion into equality or membership.
**Formalization:** The non-strict real comparison is lower-cut inclusion. -/
theorem dyadicRadius_antitone {m n : V} (hm : m ∈ˢ (omega : V))
    (hn : n ∈ˢ (omega : V)) (hmn : m ⊆ˢ n) : dyadicRadius n ⊆ˢ dyadicRadius m := by
  rcases ((ordinal_natural hm).subset_iff (ordinal_natural hn)).mp hmn with rfl | hmem
  · exact Subset.refl _
  · exact (dyadicRadius_strict hm hn hmem).1

/-- **Source:** Jech, Chapter 4, identifying Baire metric balls, p.42.
**Statement:** Strict comparison of natural dyadic radii exactly reverses index order.
**Proof:** One direction is strict shrinking; ordinal trichotomy excludes equality and the reverse order.
**Formalization:** Gives the precise comparison needed for prefix-ball equivalences. -/
theorem dyadicRadius_lt_iff {m n : V} (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) :
    RealLT (dyadicRadius n) (dyadicRadius m) ↔ m ∈ˢ n := by
  constructor
  · intro h
    rcases (ordinal_natural hm).trichotomy (ordinal_natural hn) with hmn | he | hnm
    · exact hmn
    · exact (h.2 (congrArg dyadicRadius he.symm)).elim
    · exact ((h.trans (dyadicRadius_strict hn hm hnm)).2 rfl).elim
  · exact dyadicRadius_strict hm hn

/-- **Source:** Jech, Chapter 4, dyadic halving for metric constructions,
pp.40–44. **Statement:** The sum of two radii at the next natural index
is the current radius. **Proof:** Transfer the exact rational doubling identity.
**Formalization:** Uses the proved real-addition agreement with principal rational cuts. -/
theorem dyadicRadius_double {n : V} (hn : n ∈ˢ (omega : V)) :
    realAdd (dyadicRadius (vsucc n)) (dyadicRadius (vsucc n)) = dyadicRadius n := by
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
  change realAdd (dyadicRadius (vnat (k + 1))) (dyadicRadius (vnat (k + 1))) = dyadicRadius (vnat k)
  simp only [dyadicRadius_vnat, realAdd_realOfRat, dyadicRational_double]

/-- **Source:** Jech, Chapter 4, arbitrarily small Baire metric radii,
pp.42–44. **Statement:** Every positive real radius contains a smaller
dyadic radius at an internal natural index.
**Proof:** Round rational zero upward inside the positive cut, then use rational dyadic coinitiality.
**Formalization:** Returns a genuine member of the internal omega and an exact strict cut comparison. -/
theorem dyadicRadius_small {e : V} (he : e ∈ˢ (realSet : V)) (hpos : RealLT realZero e) :
    ∃ n, n ∈ˢ (omega : V) ∧ RealLT (dyadicRadius n) e := by
  obtain ⟨q, hq, hqpos⟩ := real_rat_rounded he ((real_pos_iff he).mp hpos)
  obtain ⟨n, hn⟩ := dyadicRational_small hqpos
  have hqe : RealLT (realOfRat q : V) e :=
    (rationalReal_lt_real_iff (rationalCode_mem q) he).mpr hq
  refine ⟨vnat n, vnat_mem_omega n, ?_⟩
  rw [dyadicRadius_vnat]
  exact ((realOfRat_lt_iff _ _).mpr hn).trans hqe

/-- **Source:** Jech, Chapter 4, vanishing metric scales, pp.40–44.
**Statement:** Eventually every natural dyadic radius is below a prescribed positive real.
**Proof:** Choose one smaller radius and use antitonicity at all later indices.
**Formalization:** The tail bound and all comparisons are internal natural/real statements. -/
theorem dyadicRadius_small_tail {e : V} (he : e ∈ˢ (realSet : V)) (hpos : RealLT realZero e) :
    ∃ N, N ∈ˢ (omega : V) ∧ ∀ n, n ∈ˢ (omega : V) → N ⊆ˢ n → RealLT (dyadicRadius n) e := by
  obtain ⟨N, hN, hsmall⟩ := dyadicRadius_small he hpos
  exact ⟨N, hN, fun n hn hNn => RealLT.of_subset_of_lt (dyadicRadius_antitone hN hn hNn) hsmall⟩

end Jech.Chapter04
