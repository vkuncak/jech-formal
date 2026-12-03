import Jech.Chapter07.DensityCounts

/-!
# The ideal of sets of density zero

## Smallness measured by proportions

A set $A\subseteq\omega$ has **density zero** when
$$\lim_{n\to\infty}\frac{|A\cap n|}{n}=0.$$
Here the limit is taken through positive natural indices. Equivalently,
for every positive rational $\varepsilon$ there is a positive $N$ such
that $|A\cap n|/n<\varepsilon$ whenever $n\ge N$. The terms are
nonnegative, so this is the usual absolute-error condition at zero.
The next module identifies this rational test with metric convergence of
the actual internal real-valued sequence.

**Density-zero ideal.** The family of all density-zero subsets of
$\omega$ is a proper ideal. This gives a numerical notion of smallness:
the occupied fraction eventually becomes smaller than every prescribed
positive tolerance.

<details class="proof" markdown="1">
<summary>Why density-zero sets form an ideal</summary>

The empty set has every numerator zero. A subset of a density-zero set
has no larger numerator, so the same tail bound works for it.

For a union $A\cup B$, apply the two limit conditions with tolerance
$\varepsilon/2$. Beyond both resulting thresholds, the union's count is
at most $|A\cap n|+|B\cap n|$, and dividing by the positive denominator
gives a proportion below $\varepsilon$. Only two thresholds are combined;
there is no countable choice hidden in the argument.

Finally, the proportion occupied by $\omega$ is one at every positive
index. Taking tolerance $1/2$ proves that the whole carrier does not have
density zero. Thus the family is proper as well as closed under subsets
and finite unions.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, density-zero example, p.74.
**Definition:** The density ratio is the exact finite count divided by the natural index in the rational field.
**Rationale:** The preceding counting-bijection theorem identifies the numerator with the source cardinality.
**Formalization:** Division at zero is totalized by rational arithmetic and is excluded from the limit tails. -/
noncomputable def densityRatio (A : V) (n : Nat) : Rat :=
  (initialCount A n : Rat) / (n : Rat)

/-- **Source:** Jech, Chapter 7, limit condition for density zero, p.74.
**Definition:** A natural subset has density zero when its rational proportions are eventually below every positive rational tolerance.
**Rationale:** Nonnegative proportions make this the ordinary error test for convergence to zero.
**Formalization:** Every threshold is positive; a later theorem gives the equivalent internal metric-convergence formulation. -/
def HasDensityZero (A : V) : Prop :=
  A ⊆ˢ omega ∧ ∀ e : Rat, 0 < e → ∃ N : Nat, 0 < N ∧
    ∀ n : Nat, N ≤ n → densityRatio A n < e

/-- **Source:** Jech, Chapter 7, empty member of the density-zero ideal, p.74.
**Statement:** The empty set has density zero.
**Proof:** Its finite counts and all its proportions are zero.
**Formalization:** The threshold one avoids the zero-index convention. -/
theorem empty_hasDensityZero : HasDensityZero (empty : V) := by
  refine ⟨empty_subset _,?_⟩
  intro e he
  refine ⟨1,by decide,?_⟩
  intro n hn
  have hp : 0 < (n : Rat) := Rat.natCast_pos.mpr (by omega)
  apply (Rat.div_lt_iff hp).mpr
  rw [initialCount_empty]
  have hm := Rat.mul_pos he hp
  simpa only [Rat.natCast_ofNat] using hm

/-- **Source:** Jech, Chapter 7, downward closure of the density-zero ideal, p.74.
**Statement:** Every subset of a density-zero set has density zero.
**Proof:** Transfer each positive-denominator count bound through numerator monotonicity.
**Formalization:** The original natural carrier bound is inherited by the subset. -/
theorem HasDensityZero.subset {A B : V} (hA : HasDensityZero A) (hBA : B ⊆ˢ A) :
    HasDensityZero B := by
  refine ⟨Subset.trans hBA hA.1,?_⟩
  intro e he
  obtain ⟨N,hN,hbound⟩ := hA.2 e he
  refine ⟨N,hN,?_⟩
  intro n hn
  have hp : 0 < (n : Rat) := Rat.natCast_pos.mpr (by omega)
  have h := (Rat.div_lt_iff hp).mp (hbound n hn)
  have hc := Rat.natCast_le_natCast.mpr (initialCount_mono hBA n)
  apply (Rat.div_lt_iff hp).mpr
  grind

/-- **Source:** Jech, Chapter 7, finite-union closure of density zero, p.74.
**Statement:** The union of two density-zero sets has density zero.
**Proof:** Use half the requested tolerance for each set and the sum bound on their finite counts.
**Formalization:** Rational division is removed only after proving the natural denominator positive. -/
theorem HasDensityZero.binUnion {A B : V} (hA : HasDensityZero A) (hB : HasDensityZero B) :
    HasDensityZero (binUnion A B) := by
  refine ⟨?_,?_⟩
  · intro x hx
    rcases mem_binUnion.mp hx with h | h
    · exact hA.1 x h
    · exact hB.1 x h
  · intro e he
    have hhalf : 0 < e / 2 := (Rat.lt_div_iff (by decide)).mpr (by simpa only [Rat.zero_mul] using he)
    obtain ⟨N,hN,hNA⟩ := hA.2 (e/2) hhalf
    obtain ⟨M,_hM,hMB⟩ := hB.2 (e/2) hhalf
    refine ⟨N+M,by omega,?_⟩
    intro n hn
    have hp : 0 < (n : Rat) := Rat.natCast_pos.mpr (by omega)
    have h1 := (Rat.div_lt_iff hp).mp (hNA n (by omega))
    have h2 := (Rat.div_lt_iff hp).mp (hMB n (by omega))
    have hc := Rat.natCast_le_natCast.mpr (initialCount_binUnion_le A B n)
    rw [Rat.natCast_add] at hc
    apply (Rat.div_lt_iff hp).mpr
    grind

/-- **Source:** Jech, Chapter 7, properness of the density-zero ideal, p.74.
**Statement:** The natural carrier does not have density zero.
**Proof:** Its exact count is the denominator, contradicting the eventual bound for tolerance one half.
**Formalization:** The positive-threshold clause supplies the required nonzero denominator. -/
theorem omega_not_hasDensityZero : ¬ HasDensityZero (omega : V) := by
  intro h
  have hhalf : (0 : Rat) < 1/2 :=
    (Rat.lt_div_iff (by decide)).mpr (by simpa only [Rat.zero_mul] using (show (0 : Rat) < 1 from by decide))
  obtain ⟨N,hN,hbound⟩ := h.2 (1/2) hhalf
  have hp : 0 < (N : Rat) := Rat.natCast_pos.mpr hN
  have hh := (Rat.div_lt_iff hp).mp (hbound N (Nat.le_refl _))
  rw [initialCount_omega] at hh
  grind

/-- **Source:** Jech, Chapter 7, family of all density-zero sets, p.74.
**Definition:** The density-zero ideal is the separated family of natural subsets satisfying the actual proportion-limit condition.
**Rationale:** It collects one coherent numerical notion of small sets.
**Formalization:** Separation bounds the family by the power set of omega. -/
noncomputable def densityZeroIdeal : V := sep (power omega) HasDensityZero

/-- **Source:** Jech, Chapter 7, membership in the density-zero ideal, p.74.
**Statement:** Membership is equivalent to the density-zero condition.
**Proof:** Unpack Separation; the condition already includes the natural carrier bound.
**Formalization:** No additional members arise from the totalized ratio at zero. -/
theorem mem_densityZeroIdeal {A : V} : A ∈ˢ (densityZeroIdeal : V) ↔ HasDensityZero A :=
  ⟨fun h => (mem_sep.mp h).2,fun h => mem_sep.mpr ⟨mem_power.mpr h.1,h⟩⟩

/-- **Source:** Jech, Chapter 7, density-zero ideal example, p.74.
**Statement:** The density-zero family is a proper ideal on omega.
**Proof:** Combine the empty-set, properness, union and downward-closure theorems.
**Formalization:** This is the existing internal ideal structure with all its carrier and closure fields; no Choice premise is needed. -/
theorem densityZeroIdeal_isIdeal : IsIdealOn (densityZeroIdeal : V) omega := by
  refine ⟨sep_subset,mem_densityZeroIdeal.mpr empty_hasDensityZero,
    fun h => omega_not_hasDensityZero (mem_densityZeroIdeal.mp h),?_,?_⟩
  · intro A B hA hB
    exact mem_densityZeroIdeal.mpr ((mem_densityZeroIdeal.mp hA).binUnion (mem_densityZeroIdeal.mp hB))
  · intro A B hA hBA
    exact mem_densityZeroIdeal.mpr ((mem_densityZeroIdeal.mp hA).subset hBA)

end Jech.Chapter07
