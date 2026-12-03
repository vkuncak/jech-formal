import Jech.Chapter04.BaireCategory
import Jech.Chapter04.TernaryCoding

/-!
# The cardinality of the real line

## Theorem 4.1: no enumeration contains every real

**Theorem.** The real line is uncountable. More precisely, for every
function from omega into the real line, some real lies outside its range.

We have now constructed the real order and proved its completeness.
Those facts let us carry out Cantor's nested-interval argument on the
actual cut carrier. For a proposed enumeration $x_0,x_1,\ldots$, the
nth requirement is to avoid the point $x_n$. Each singleton complement
is dense and open. The least-rational-interval construction from the
Baire theorem supplies a real satisfying all these requirements.

<details class="proof" markdown="1">
<summary>Proof of uncountability</summary>

Set $D_n=\mathbb R\setminus\{x_n\}$. Singletons are closed and
have no interior points in the dense real order, so $D_n$ is open and
dense. In the Baire construction, the closed interval chosen at stage
$n+1$ is contained in $D_n$. A common point of all these intervals
therefore differs from every $x_n$.

This is the same nested-interval mechanism as Cantor's source proof,
organized here through the more general construction already proved
for Theorem 4.8. Its prerequisites used order completeness and rational
density, not real uncountability, so this proof order is noncircular.
If the real line were at most countable, its nonemptiness would turn
an injection into omega into a surjection from omega. The preceding
diagonal statement rules that out, including the finite case.

</details>

## Describing a real by its rational lower cut

Every real is literally a subset of the rational carrier in the
Dedekind construction. Different reals have different lower cuts.
This gives an injection of the real carrier into the power set of the
rationals. Transporting along the counting bijection of the rationals
with omega gives the upper cardinal bound by $\mathcal P(\omega)$.
The reverse comparison is supplied by the preceding ternary
nested-interval coding. It is a separate construction from the
uncountability proof.

<details class="proof" markdown="1">
<summary>Proof of the upper bound</summary>

The inclusion of the cut carrier in the rational power set is already
an injection. A bijection from the rationals to omega induces a
bijection between their power sets, by taking direct images and using
the inverse map for the inverse operation. Compose these two internal
injections. All the carrier sets, power sets, and map graphs used in
this comparison belong to the original universe.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, Theorem 4.1 (Cantor), p.37.
**Statement:** Every internal omega sequence of reals omits a real from its range.
**Proof:** Apply the proved least-rational-interval Baire construction to
successive singleton complements.
**Formalization:** This factors the source's nested-interval mechanism through
Theorem 4.8; that theorem does not use real uncountability. -/
theorem real_diagonal {f : V} (hf : IsFunctionFrom f omega realSet) :
    ∃ x, x ∈ˢ (realSet : V) ∧ ¬ x ∈ˢ ran f := by
  let C := fun n => diff realSet (sing (value f n))
  let G := graph omega C
  have hG : IsFunctionFrom G omega realTopology := graph_isFunctionFrom
    (fun _ hn => (real_singleton_closed (function_value_mem hf hn)).2)
  have hGD : ∀ n, n ∈ˢ (omega : V) → IsTopologicallyDense realTopology realSet (value G n) := by
    intro n hn
    rw [show value G n = C n from value_graph_on omega C hn]
    exact order_singleton_complement_dense real_dense real_noEndpoints (value f n)
  have hdense := real_baire_category hG hGD
  obtain ⟨x, hxR, hx⟩ := hdense.2 realSet real_topology.whole_mem
    (nonempty_iff_ne_empty.mp real_inhabited)
  refine ⟨x, hxR, ?_⟩
  intro hxr
  obtain ⟨n, hnx⟩ := mem_ran.mp hxr
  have hn : n ∈ˢ (omega : V) := hf.2.1 ▸ mem_dom.mpr ⟨x, hnx⟩
  have hxC := (mem_familyInter.mp hx).2 (C n)
    (mem_ran.mpr ⟨n, kpair_mem_graph.mpr ⟨hn, rfl⟩⟩)
  exact (mem_diff.mp hxC).2 (mem_sing.mpr (value_eq_of_pair hf.1 hnx).symm)

/-- **Source:** Jech, Chapter 4, Theorem 4.1, p.37.
**Statement:** The constructed real carrier is uncountable.
**Proof:** An at-most-countable nonempty carrier admits a surjection from
omega, contradicting the diagonal theorem.
**Formalization:** Uses the exact Chapter 3 uncountability definition,
including exclusion of the finite case. -/
theorem real_uncountable : UncountableSet (realSet : V) := by
  apply uncountable_iff_not_atMostCountable.mpr
  intro hc
  obtain ⟨f, hf⟩ := projectsOnto_of_cardinalLE hc.cardinalLE real_inhabited
  obtain ⟨x, hx, hnot⟩ := real_diagonal hf.1
  exact hnot (hf.2.symm ▸ hx)

/-- **Source:** Jech, Chapter 4, cardinal position of the continuum, p.37.
**Statement:** The real carrier has cardinality strictly larger than omega.
**Proof:** The countable rational image supplies an injection of omega;
uncountability excludes a bijection.
**Formalization:** The strict comparison is between actual set carriers. -/
theorem omega_cardinalLT_reals : CardinalLT (omega : V) realSet := by
  refine ⟨(EquinumerousSets.symm (rational_countable (V := V))).cardinalLE.trans
    ⟨rationalRealMap, rationalRealMap_embedding.1⟩, ?_⟩
  intro he
  exact (real_uncountable (V := V)).2 he.symm

/-- **Source:** Jech, Chapter 4, upper bound in equation (4.1), p.37.
**Statement:** The real carrier injects into the power set of omega.
**Proof:** Include each real cut in the rational power set, then transport
that power set along a counting bijection of the rationals.
**Formalization:** This proves the upper comparison independently of the
binary-coding lower comparison. -/
theorem real_cardinalLE_power_omega : CardinalLE (realSet : V) (power omega) := by
  have hsub : (realSet : V) ⊆ˢ power rationalSet := sep_subset
  exact (cardinalLE_of_subset hsub).trans
    ((EquinumerousSets.power (rational_countable (V := V))).cardinalLE)

/-!
## Equation (4.1): the continuum is the binary power of omega

**Cardinality identity.** The real line, the power set of omega, the
binary sequence space, and the ternary Cantor set have the same size:
$$
|\mathbb R|=|\mathcal P(\omega)|=|{}^\omega 2|=2^{\aleph_0}.
$$
The two directions of comparison have distinct mathematical content.
A real can be encoded by its rational lower cut; a subset of omega can
be encoded by a binary sequence and then by nested outer thirds.
Cantor–Bernstein turns these injections into a bijection. We call this
cardinality the **continuum**. The notation describes the size of an
actual carrier and does not presume a well-ordering of the reals.

<details class="proof" markdown="1">
<summary>Proof of equation (4.1)</summary>

The lower-cut map gives $\mathbb R\preccurlyeq\mathcal P(\omega)$.
Characteristic functions and ternary coding give the reverse
comparison. Apply the previously proved Cantor–Bernstein theorem.
Composing its bijection with the explicit binary-function and Cantor
coding bijections yields the other versions of the identity.

</details>
-/

/-- **Source:** Jech, Chapter 4, equation (4.1), p.37.
**Statement:** The real carrier is equinumerous with the power set of omega.
**Proof:** Apply Cantor–Bernstein to the lower-cut and ternary-code injections.
**Formalization:** Both comparison witnesses and the final bijection are internal graphs. -/
theorem real_equinumerous_power_omega : EquinumerousSets (realSet : V) (power omega) :=
  cantor_bernstein real_cardinalLE_power_omega power_omega_cardinalLE_reals

/-- **Source:** Jech, Chapter 4, equation (4.1), p.37.
**Statement:** The real carrier is equinumerous with the binary omega function space.
**Proof:** Compose equation (4.1) with the characteristic-function correspondence.
**Formalization:** The binary power is the Chapter 3 internal function carrier. -/
theorem real_equinumerous_binary_sequences :
    EquinumerousSets (realSet : V) (functionSet omega (vnat 2)) :=
  real_equinumerous_power_omega.trans (powerSet_equinumerous_binaryFunctions omega)

/-- **Source:** Jech, Chapter 4, size of the Cantor set, p.37.
**Statement:** The ternary Cantor carrier has continuum cardinality.
**Proof:** Both this carrier and the real line are equinumerous with the power set of omega.
**Formalization:** This cardinal theorem does not assume the later perfect-set theorem. -/
theorem ternaryCantorSet_equinumerous_reals :
    EquinumerousSets (ternaryCantorSet : V) realSet :=
  ternaryCantorSet_equinumerous_power_omega.trans real_equinumerous_power_omega.symm

/-!
## Sequences do not enlarge the continuum

A sequence of reals may look like much more information than one real.
Cardinal arithmetic shows otherwise. Encode each of its entries by a
binary sequence. The result is an array of bits indexed by two natural
numbers. A bijection of the natural square with omega flattens that
array to one binary sequence. Thus
$$
|{}^\omega\mathbb R|
=(2^{\aleph_0})^{\aleph_0}
=2^{\aleph_0\cdot\aleph_0}
=2^{\aleph_0}.
$$
The space of natural-number sequences lies between binary sequences
and real sequences by the coordinatewise injections. It therefore has
continuum size as well. These are statements about cardinality; they do
not by themselves claim that the indicated spaces are homeomorphic.

<details class="proof" markdown="1">
<summary>Proof of the sequence cardinalities</summary>

Use the checked laws for powers of equinumerous carriers and for an
iterated power. The exponent becomes the actual product of two copies
of omega, which has its proved counting bijection. For natural sequences,
embed each binary digit into omega for the lower bound, and embed each
natural ordinal into the real carrier for the upper bound. Applying
these injections pointwise gives the comparison of function spaces.

</details>
-/

/-- **Source:** Jech, Chapter 4, cardinality of real sequences, p.38.
**Statement:** The set of omega sequences of reals has continuum cardinality.
**Proof:** Replace reals by binary sequences, uncurry, and count the natural square.
**Formalization:** Every power and product is an internal carrier from Chapter 3. -/
theorem real_sequences_equinumerous_reals :
    EquinumerousSets (functionSet omega (realSet : V)) realSet :=
  (cardinalPower_congr real_equinumerous_binary_sequences (EquinumerousSets.refl omega)).trans
    ((cardinalPower_power (vnat 2) omega omega).trans
      ((cardinalPower_congr (EquinumerousSets.refl (vnat 2)) omega_square_equinumerous).trans
        real_equinumerous_binary_sequences.symm))

/-- **Source:** Jech, Chapter 4, cardinality of natural sequences, p.38.
**Statement:** The set of omega sequences of naturals has continuum cardinality.
**Proof:** It lies between binary sequences and real sequences under pointwise injections.
**Formalization:** The comparison does not rely on a topology or a Choice principle. -/
theorem natural_sequences_equinumerous_reals :
    EquinumerousSets (functionSet (omega : V) omega) realSet := by
  apply cantor_bernstein
  · exact (cardinalPower_mono_base omega_cardinalLT_reals.1).trans
      real_sequences_equinumerous_reals.cardinalLE
  · exact real_equinumerous_binary_sequences.cardinalLE.trans
      (cardinalPower_mono_base (cardinalLE_of_subset (ordinal_omega.subset_of_mem (vnat_mem_omega 2))))

end Jech.Chapter04
