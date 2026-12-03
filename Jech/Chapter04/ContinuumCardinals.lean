import Jech.Chapter04.Continuum

/-!
# More sets of continuum size

## Pairs of reals and complex numbers

A pair of binary sequences can be combined into one binary sequence by
using disjoint copies of omega for the two sets of coordinates. Since
the disjoint union of two countable sets is countable, this shows
$$|\mathbb R\times\mathbb R|=|\mathbb R|.$$
We can therefore represent complex numbers by their actual pairs of
real and imaginary parts without changing the cardinality. No property
of complex multiplication is needed for this cardinal assertion.

The same reasoning shows $|\omega\times\mathbb R|=|\mathbb R|$:
the product lies between one copy of the real line and its square.
This identity will also simplify the size of the full space of functions
from the reals to themselves.

<details class="proof" markdown="1">
<summary>Proof of the product cardinalities</summary>

Replace each real factor by its binary-sequence carrier. The product
of two binary powers is the binary power whose exponent is the tagged
sum of the two copies of omega. That sum is equinumerous with omega,
so the resulting binary power is again equinumerous with the real line.
For the natural-real product, embed omega in the real carrier for one
comparison and use the fixed first coordinate zero for the other.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, cardinal arithmetic for the continuum, p.38.
**Statement:** The tagged sum of two copies of omega is equinumerous with omega.
**Proof:** The Chapter 3 infinite-cardinal bound gives one injection; a tagged
summand gives the other. **Formalization:** The disjoint sum is an actual set. -/
theorem omega_sum_equinumerous :
    EquinumerousSets (cardinalSumCarrier (omega : V) omega) omega := by
  apply cantor_bernstein
  · exact cardinalSum_le_infinite_cardinal omega_isCardinal (Subset.refl _)
      (CardinalLE.refl _) (CardinalLE.refl _)
  · refine ⟨graph omega sumLeft, graph_isInjectionFrom (fun _ hn => sumLeft_mem hn) ?_⟩
    intro x y _ _ he
    exact (kpair_inj he).2

/-- **Source:** Jech, Chapter 4, the square of the continuum, p.38.
**Statement:** The real square has continuum cardinality.
**Proof:** Replace reals by binary sequences, combine their two coordinate
sets, and count the tagged natural sum.
**Formalization:** Uses only proved internal product and power bijections. -/
theorem real_square_equinumerous : EquinumerousSets (prod (realSet : V) realSet) realSet :=
  (cardinalProduct_congr real_equinumerous_binary_sequences real_equinumerous_binary_sequences).trans
    ((cardinalPower_sum (vnat 2) omega omega).symm.trans
      ((cardinalPower_congr (EquinumerousSets.refl (vnat 2)) omega_sum_equinumerous).trans
        real_equinumerous_binary_sequences.symm))

/-- **Source:** Jech, Chapter 4, complex numbers in the continuum comparison, p.38.
**Definition:** The complex carrier is the product of two copies of the real carrier.
**Rationale:** The coordinates represent real and imaginary parts.
**Formalization:** This cardinal application requires the carrier, not new complex-field axioms. -/
noncomputable def complexSet : V := prod realSet realSet

/-- **Source:** Jech, Chapter 4, cardinality of complex numbers, p.38.
**Statement:** The complex carrier has continuum cardinality.
**Proof:** Apply the proved real-square bijection.
**Formalization:** The carrier is the actual internal product of real cuts. -/
theorem complex_equinumerous_reals : EquinumerousSets (complexSet : V) realSet :=
  real_square_equinumerous

/-- **Source:** Jech, Chapter 4, products used in continuum exponents, p.38.
**Statement:** The natural-real product has continuum cardinality.
**Proof:** Embed it in the real square using the natural-to-real injection;
embed the real line back using the first coordinate zero.
**Formalization:** Both comparisons are exhibited by internal graphs. -/
theorem omega_real_product_equinumerous :
    EquinumerousSets (prod (omega : V) realSet) realSet := by
  apply cantor_bernstein
  · obtain ⟨f, hf⟩ := (omega_cardinalLT_reals (V := V)).1
    have hprod : CardinalLE (prod (omega : V) realSet) (prod realSet realSet) := by
      refine ⟨graph (prod omega realSet) (fun p => kpair (value f (pairFirst p)) (pairSecond p)),
        graph_isInjectionFrom ?_ ?_⟩
      · intro p hp
        obtain ⟨n, hn, x, hx, rfl⟩ := mem_prod.mp hp
        simp only [pairFirst_kpair, pairSecond_kpair]
        exact kpair_mem_prod.mpr ⟨function_value_mem hf.1 hn, hx⟩
      · intro p q hp hq he
        obtain ⟨n, hn, x, _, rfl⟩ := mem_prod.mp hp
        obtain ⟨m, hm, y, _, rfl⟩ := mem_prod.mp hq
        simp only [pairFirst_kpair, pairSecond_kpair] at he
        obtain ⟨hnm, hxy⟩ := kpair_inj he
        rw [hf.value_injective hn hm hnm, hxy]
    exact hprod.trans real_square_equinumerous.cardinalLE
  · refine ⟨graph realSet (fun x => kpair empty x), graph_isInjectionFrom ?_ ?_⟩
    · intro x hx
      exact kpair_mem_prod.mpr ⟨empty_mem_omega, hx⟩
    · intro x y _ _ he
      exact (kpair_inj he).2

/-!
## All real-valued functions on the real line

Allowing one real value at every real argument gives a much larger
function space:
$$
|{}^{\mathbb R}\mathbb R|
=(2^{\aleph_0})^{|\mathbb R|}
=2^{\aleph_0\cdot|\mathbb R|}
=2^{|\mathbb R|}.
$$
Thus this space has the size of the power set of the real line and is
strictly larger than the continuum by Cantor's theorem. Exercise 4.1
will contrast it with the smaller family of continuous functions.

<details class="proof" markdown="1">
<summary>Proof of the full function-space cardinality</summary>

Replace the real codomain by binary sequences and uncurry the resulting
two-stage function. Its binary coordinates are indexed by
$\omega\times\mathbb R$, which has continuum size by the preceding
product theorem. The characteristic-function bijection identifies the
remaining binary power with the power set of the real carrier.

</details>
-/

/-- **Source:** Jech, Chapter 4, Exercise 4.1, p.44, full function-space comparison.
**Statement:** All real-to-real functions are equinumerous with the power set of the reals.
**Proof:** Apply the power-of-a-power law and the natural-real product identity.
**Formalization:** The continuity comparison is a separate obligation. -/
theorem real_functions_equinumerous_power_reals :
    EquinumerousSets (functionSet (realSet : V) realSet) (power realSet) :=
  (cardinalPower_congr real_equinumerous_binary_sequences (EquinumerousSets.refl realSet)).trans
    ((cardinalPower_power (vnat 2) omega realSet).trans
      ((cardinalPower_congr (EquinumerousSets.refl (vnat 2)) omega_real_product_equinumerous).trans
        (powerSet_equinumerous_binaryFunctions realSet).symm))

/-!
## Exercise 4.4 — deleting a countable subset

**Statement.** If $S$ is a countable subset of the real line, prove that
$\mathbb R\setminus S$ still has continuum cardinality. The same result
holds when $S$ is finite or empty.

The real-square argument explains why deletion cannot reduce the size.
View the real line through a bijection with its square. A countable
set in that square meets only at most countably many horizontal lines.
There is a line it does not meet, and that line already contains a full
copy of the real line.

<details class="proof" markdown="1">
<summary>Solution</summary>

Fix a bijection $e:\mathbb R^2\to\mathbb R$. For each member of $S$,
take the second coordinate of its inverse image under $e$. The set of
these coordinates is at most countable. Real uncountability supplies a
coordinate $y$ outside it. The map $x\mapsto e(x,y)$ is injective and
avoids $S$, so it embeds the real carrier into its complement of $S$.
The reverse inclusion is already an injection. Cantor–Bernstein gives
the required bijection. The proof uses the image of one supplied
counting map, with no selection of separate enumerations.

</details>
-/

/-- **Source:** Jech, Chapter 4, Exercise 4.4, p.44.
**Statement:** Removing an at most countable real subset leaves continuum cardinality.
**Proof:** Transport the subset to the real square, avoid its at most countable
second-coordinate image, and inject one untouched horizontal line back.
**Formalization:** Includes the finite and empty cases and uses actual inverse and graph witnesses. -/
theorem exercise_4_4 {S : V} (_hS : S ⊆ˢ realSet) (hc : AtMostCountable S) :
    EquinumerousSets (diff realSet S) realSet := by
  classical
  obtain ⟨e, he⟩ := real_square_equinumerous (V := V)
  let C := image (fun s => pairSecond (value (Jech.Chapter01.inverse e) s)) S
  have hC : AtMostCountable C := atMostCountable_image hc _
  have hex : ∃ y, y ∈ˢ (realSet : V) ∧ ¬ y ∈ˢ C := by
    apply Classical.byContradiction
    intro hn
    apply (uncountable_iff_not_atMostCountable.mp (real_uncountable (V := V)))
    apply atMostCountable_subset hC
    intro y hy
    apply Classical.byContradiction
    intro hyC
    exact hn ⟨y, hy, hyC⟩
  obtain ⟨y, hy, hyC⟩ := hex
  apply cantor_bernstein (cardinalLE_of_subset (fun _ hx => (mem_diff.mp hx).1))
  refine ⟨graph realSet (fun x => value e (kpair x y)), graph_isInjectionFrom ?_ ?_⟩
  · intro x hx
    have hp : kpair x y ∈ˢ prod (realSet : V) realSet := kpair_mem_prod.mpr ⟨hx, hy⟩
    refine mem_diff.mpr ⟨function_value_mem he.1 hp, ?_⟩
    intro hs
    apply hyC
    refine mem_image.mpr ⟨value e (kpair x y), hs, ?_⟩
    rw [value_inverse_of_pair he.2.1 (pair_value_mem he.1.1 (he.1.2.1.symm ▸ hp)), pairSecond_kpair]
  · intro x z hx hz hval
    have hinj : IsInjectionFrom e (prod (realSet : V) realSet) realSet := ⟨he.1, he.2.1⟩
    exact (kpair_inj (hinj.value_injective (kpair_mem_prod.mpr ⟨hx, hy⟩)
      (kpair_mem_prod.mpr ⟨hz, hy⟩) hval)).1

/-!
## Irrational points

The embedded rational carrier is countable, so deleting it is an
immediate application of Exercise 4.4. Consequently the irrational
real points already have the full size of the real line. Their later
description by continued fractions concerns a much stronger relation:
a homeomorphism, rather than merely a bijection.
-/

/-- **Source:** Jech, Chapter 4, irrational reals and Exercise 4.5(i), p.45.
**Definition:** The irrational carrier is the real carrier minus its rational image.
**Rationale:** Rationals are represented by their verified embedding into real cuts.
**Formalization:** The complement is relative to the actual real carrier. -/
noncomputable def irrationalSet : V := diff realSet rationalRealImage

/-- **Source:** Jech, Chapter 4, Exercise 4.5(i), p.45.
**Statement:** Irrational reals have continuum cardinality.
**Proof:** Apply Exercise 4.4 to the countable rational image.
**Formalization:** This result is independent of the pending continued-fraction homeomorphism. -/
theorem irrational_equinumerous_reals : EquinumerousSets (irrationalSet : V) realSet :=
  exercise_4_4 rationalRealImage_dense.1 (Or.inr rationalRealImage_countable)

end Jech.Chapter04
