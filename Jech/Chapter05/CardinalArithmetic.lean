import Jech.Chapter05.Cardinality

/-!
# Cardinal arithmetic under Choice

## Sum, product, and exponentiation

The underlying sets for cardinal addition, multiplication, and
exponentiation were constructed in Chapter 3: a tagged disjoint union,
a Cartesian product, and a function space. We now take their canonical
cardinal representatives. Thus the operations below are cardinal
operations, distinct from the ordinal operations of Chapter 2.

For infinite cardinals, addition and multiplication give the larger
cardinal. Exponentiation retains much more information. Nevertheless,
several basic reductions follow from explicit bijections: a power of
a power is a power with a product exponent, and exponentiation is
monotone in both arguments when the relevant boundary conditions hold.

<details class="proof" markdown="1">
<summary>Passing from set constructions to cardinal equalities</summary>

Take cardinalities of the Chapter 3 bijections. If a nested operation
has already been replaced by its cardinal representative, first use
the representative bijection to recover the underlying carrier.
This makes the normalization precise without changing any function
or product construction. The infinite sum and product identities
then follow from the checked cardinal-square theorem.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, cardinal arithmetic, p.51; Chapter 3, equation (3.4).
**Definition:** Cardinal addition is the cardinality of the tagged disjoint union.
**Rationale:** Tags make the definition valid even for overlapping inputs.
**Formalization:** The output is a canonical initial ordinal under the explicit AC premise. -/
noncomputable def cardinalAdd (hAC : AxiomOfChoice V) (A B : V) : V :=
  cardinality hAC (cardinalSumCarrier A B)

/-- **Source:** Jech, Chapter 5, cardinal arithmetic, p.51; Chapter 3, equation (3.4).
**Definition:** Cardinal multiplication is the cardinality of the internal Cartesian product.
**Rationale:** Counts all ordered pairs of inputs.
**Formalization:** This operation is distinct from ordinal multiplication. -/
noncomputable def cardinalMul (hAC : AxiomOfChoice V) (A B : V) : V :=
  cardinality hAC (prod A B)

/-- **Source:** Jech, Chapter 5, cardinal exponentiation, p.51; Chapter 3, equation (3.4).
**Definition:** A cardinal power is the cardinality of the actual function set from the exponent into the base.
**Rationale:** Exponentiation counts independently specified values at every input.
**Formalization:** Function-space well-orderability comes from the explicit AC premise. -/
noncomputable def cardinalPow (hAC : AxiomOfChoice V) (A B : V) : V :=
  cardinality hAC (cardinalPowerCarrier A B)

/-- **Source:** Jech, Chapter 5, cardinal arithmetic, p.51.
**Statement:** Cardinal sums, products, and powers are all cardinal ordinals.
**Proof:** Each is a canonical cardinality.
**Formalization:** Applies even to noncardinal input carriers and empty sets. -/
theorem cardinalArithmetic_isCardinal (hAC : AxiomOfChoice V) (A B : V) :
    IsCardinal (cardinalAdd hAC A B) ∧ IsCardinal (cardinalMul hAC A B) ∧
      IsCardinal (cardinalPow hAC A B) :=
  ⟨cardinality_isCardinal hAC _, cardinality_isCardinal hAC _, cardinality_isCardinal hAC _⟩

/-- **Source:** Jech, Chapter 5, representative independence of arithmetic, p.51.
**Statement:** Equinumerous bases and exponents give equal cardinal powers.
**Proof:** Take cardinalities of the Chapter 3 transported-function bijection.
**Formalization:** Both argument comparisons use actual internal bijections. -/
theorem cardinalPow_congr (hAC : AxiomOfChoice V) {A A' B B' : V}
    (hA : EquinumerousSets A A') (hB : EquinumerousSets B B') :
    cardinalPow hAC A B = cardinalPow hAC A' B' :=
  cardinality_congr hAC (cardinalPower_congr hA hB)

/-- **Source:** Jech, Chapter 5, arithmetic on cardinal representatives, p.51.
**Statement:** Replacing a base by its canonical cardinality leaves every power unchanged.
**Proof:** Transport through the base's representative bijection.
**Formalization:** Removes a common normalization layer in nested powers. -/
theorem cardinalPow_cardinality_base (hAC : AxiomOfChoice V) (A B : V) :
    cardinalPow hAC (cardinality hAC A) B = cardinalPow hAC A B :=
  cardinalPow_congr hAC (cardinality_equinumerous hAC A).symm (EquinumerousSets.refl B)

/-- **Source:** Jech, Chapter 5, arithmetic on cardinal representatives, p.51.
**Statement:** Replacing an exponent by its canonical cardinality leaves the power unchanged.
**Proof:** Reindex functions through the exponent's representative bijection.
**Formalization:** Source domains remain actual internal sets throughout the transport. -/
theorem cardinalPow_cardinality_exponent (hAC : AxiomOfChoice V) (A B : V) :
    cardinalPow hAC A (cardinality hAC B) = cardinalPow hAC A B :=
  cardinalPow_congr hAC (EquinumerousSets.refl A) (cardinality_equinumerous hAC B).symm

/-- **Source:** Jech, Chapter 5, exponent law used in equation (5.6), p.51.
**Statement:** Raising a power to another exponent multiplies the exponents.
**Proof:** Undo cardinal normalization and apply the explicit currying bijection.
**Formalization:** All three operations are cardinal operations on internal carriers. -/
theorem cardinalPow_power (hAC : AxiomOfChoice V) (A B C : V) :
    cardinalPow hAC (cardinalPow hAC A B) C = cardinalPow hAC A (cardinalMul hAC B C) := by
  change cardinalPow hAC (cardinality hAC (cardinalPowerCarrier A B)) C =
    cardinalPow hAC A (cardinality hAC (prod B C))
  rw [cardinalPow_cardinality_base, cardinalPow_cardinality_exponent]
  exact cardinality_congr hAC (cardinalPower_power A B C)

/-- **Source:** Jech, Chapter 5, monotonicity in equation (5.6), p.51.
**Statement:** An injection of bases induces a weak cardinal-power inequality.
**Proof:** Postcompose every function with the base injection.
**Formalization:** Cardinal comparison is inclusion of the resulting representatives. -/
theorem cardinalPow_mono_base (hAC : AxiomOfChoice V) {A B : V} (C : V)
    (hAB : CardinalLE A B) : cardinalPow hAC A C ⊆ˢ cardinalPow hAC B C :=
  (cardinality_le_iff hAC).mpr (cardinalPower_mono_base hAB)

/-- **Source:** Jech, Chapter 5, monotonicity of cardinal exponentiation, p.51.
**Statement:** Enlarging a nonempty exponent weakly enlarges a power.
**Proof:** Extend functions along the exponent injection, using an old value outside its image.
**Formalization:** The nonempty smaller exponent is explicit and also permits an empty base. -/
theorem cardinalPow_mono_exponent (hAC : AxiomOfChoice V) (A : V) {B C : V}
    (hB : B ≠ empty) (hBC : CardinalLE B C) :
    cardinalPow hAC A B ⊆ˢ cardinalPow hAC A C :=
  (cardinality_le_iff hAC).mpr (cardinalPower_mono_exponent hB hBC)

/-- **Source:** Jech, Chapter 5, lower bound in equation (5.7), p.51.
**Statement:** A base injects into its function space over any nonempty exponent.
**Proof:** Send each base element to the constant function with that value.
**Formalization:** The witness is a graph of actual constant-function graphs. -/
theorem base_cardinalLE_power {A B : V} (hB : B ≠ empty) : CardinalLE A (cardinalPowerCarrier A B) := by
  obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.mpr hB
  refine ⟨graph A (fun a => graph B (fun _ => a)), graph_isInjectionFrom ?_ ?_⟩
  · intro a ha
    exact mem_functionSet.mpr (graph_isFunctionFrom (fun _ _ => ha))
  · intro a c _ _ he
    have h := congrArg (fun f => value f b) he
    rwa [value_graph_on B (fun _ => a) hb, value_graph_on B (fun _ => c) hb] at h

/-- **Source:** Jech, Chapter 5, infinite addition and multiplication, p.51.
**Statement:** The sum and product of two infinite cardinals are their maximum.
**Proof:** Take cardinalities of the Chapter 3 infinite sum and product bijections.
**Formalization:** Infinitude is expressed by explicit inclusion of omega. -/
theorem infinite_cardinalAdd_cardinalMul (hAC : AxiomOfChoice V) {k l : V}
    (hk : IsCardinal k) (hl : IsCardinal l) (hωk : (omega : V) ⊆ˢ k) (hωl : (omega : V) ⊆ˢ l) :
    cardinalAdd hAC k l = ordinalMax k l ∧ cardinalMul hAC k l = ordinalMax k l := by
  have hm : IsCardinal (ordinalMax k l) := by
    rcases ordinalMax_eq_either hk.ordinal hl.ordinal with h | h
    · exact h.symm ▸ hk
    · exact h.symm ▸ hl
  have he := infinite_cardinal_sum_product hk hl hωk hωl
  exact ⟨cardinality_eq_of_cardinal hAC hm he.1, cardinality_eq_of_cardinal hAC hm he.2⟩

/-!
## Lemma 5.6: when the exponent dominates

**Statement.** If $2\leq\kappa\leq\lambda$ and $\lambda$ is an
infinite cardinal, then $\kappa^\lambda=2^\lambda$.

Increasing the base from two can only enlarge the function space.
But the base still embeds into the binary function space on $\lambda$.
A function from $\lambda$ into that larger base is simply a binary
function on $\lambda\times\lambda$, and the infinite square has
size $\lambda$. The two bounds therefore agree.

<details class="proof" markdown="1">
<summary>The sandwich in equation (5.6)</summary>

The source writes

$$2^\lambda\leq\kappa^\lambda\leq(2^\kappa)^\lambda
 =2^{\kappa\cdot\lambda}=2^\lambda.$$

Equivalently, embed the base directly into $2^\lambda$ and use
$\lambda\cdot\lambda=\lambda$. This also proves the useful
stronger statement: whenever $2\leq|A|\leq2^\lambda$ and
$\lambda$ is infinite, $|A|^\lambda=2^\lambda$. Every comparison
is witnessed by an internal injection, so Cantor–Bernstein supplies
the resulting bijection before cardinal representatives are taken.

</details>
-/

/-- **Source:** Jech, Chapter 5, Lemma 5.6 and its following paragraph, p.51.
**Statement:** For an infinite cardinal exponent, any base between two and its binary power has the same power as two.
**Proof:** Bound above by the iterated binary power, curry, collapse the infinite square, and apply Cantor–Bernstein.
**Formalization:** This carrier-level bijection needs no additional AC beyond its explicit cardinal exponent. -/
theorem power_equinumerous_binary_of_bounds {A l : V} (hl : IsCardinal l)
    (hω : (omega : V) ⊆ˢ l) (h2 : CardinalLE (vnat 2 : V) A)
    (hA : CardinalLE A (cardinalPowerCarrier (vnat 2) l)) :
    EquinumerousSets (cardinalPowerCarrier A l) (cardinalPowerCarrier (vnat 2) l) := by
  apply cantor_bernstein
  · exact (cardinalPower_mono_base hA).trans
      ((cardinalPower_power (vnat 2) l l).trans
        (cardinalPower_congr (EquinumerousSets.refl (vnat 2)) (infinite_cardinal_square hl hω))).cardinalLE
  · exact cardinalPower_mono_base h2

/-- **Source:** Jech, Chapter 5, Lemma 5.6, p.51.
**Statement:** If two is at most the base and the base is at most an infinite cardinal exponent, the power is the binary power.
**Proof:** The exponent injects into its binary power by Cantor's theorem; apply the stronger carrier sandwich.
**Formalization:** All displayed inequalities are actual inclusions or graph comparisons. -/
theorem cardinalPow_eq_binary (hAC : AxiomOfChoice V) {k l : V} (hl : IsCardinal l)
    (hω : (omega : V) ⊆ˢ l) (h2 : (vnat 2 : V) ⊆ˢ k) (hkl : k ⊆ˢ l) :
    cardinalPow hAC k l = cardinalPow hAC (vnat 2) l :=
  cardinality_congr hAC (power_equinumerous_binary_of_bounds hl hω
    (cardinalLE_of_subset h2) ((cardinalLE_of_subset hkl).trans (cardinal_lt_binary_power l).1))

/-- **Source:** Jech, Chapter 5, paragraph following Lemma 5.6, p.51.
**Statement:** The same equality holds when the base merely injects into the exponent's binary function space and contains two distinct elements.
**Proof:** Take cardinalities of the stronger carrier sandwich.
**Formalization:** Includes the source case where the base exceeds the exponent but is at most its binary power. -/
theorem cardinalPow_eq_binary_of_bounds (hAC : AxiomOfChoice V) {A l : V}
    (hl : IsCardinal l) (hω : (omega : V) ⊆ˢ l) (h2 : CardinalLE (vnat 2 : V) A)
    (hA : CardinalLE A (cardinalPowerCarrier (vnat 2) l)) :
    cardinalPow hAC A l = cardinalPow hAC (vnat 2) l :=
  cardinality_congr hAC (power_equinumerous_binary_of_bounds hl hω h2 hA)

/-- **Source:** Jech, Chapter 5, equation (5.7), p.51.
**Statement:** For an infinite cardinal base and a nonempty exponent no larger than it, the power lies between the base and its binary power.
**Proof:** Constant functions give the lower bound; exponent monotonicity and Lemma 5.6 give the upper bound.
**Formalization:** The statement explicitly retains the nonempty exponent needed by the lower bound. -/
theorem cardinalPow_bounds (hAC : AxiomOfChoice V) {k l : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hl : l ≠ empty) (hlk : CardinalLE l k) :
    k ⊆ˢ cardinalPow hAC k l ∧ cardinalPow hAC k l ⊆ˢ cardinalPow hAC (vnat 2) k := by
  refine ⟨?_, ?_⟩
  · have h := (cardinality_le_iff hAC).mpr (base_cardinalLE_power (A := k) hl)
    rwa [cardinality_of_cardinal hAC hk] at h
  · have h := cardinalPow_mono_exponent hAC k hl hlk
    have h2 : (vnat 2 : V) ⊆ˢ k := Subset.trans
      (ordinal_omega.subset_of_mem (vnat_mem_omega 2)) hω
    rwa [cardinalPow_eq_binary hAC hk hω h2 (Subset.refl k)] at h

/-- **Source:** Jech, Chapter 5, equation (5.8), p.51.
**Statement:** A power of an infinite cardinal is strictly larger when its exponent is at least the cardinal's cofinality.
**Proof:** Transfer the Chapter 3 cofinal diagonal theorem to canonical cardinal representatives.
**Formalization:** The exponent lower bound is an actual internal injection. -/
theorem cardinalPow_gt_of_cofinality_le (hAC : AxiomOfChoice V) {k B : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hB : CardinalLE (cofinality k) B) :
    k ∈ˢ cardinalPow hAC k B := by
  have h := (cardinality_lt_iff hAC).mpr (cardinal_lt_power_of_cofinality_le hk hω hB)
  rwa [cardinality_of_cardinal hAC hk] at h

end Jech.Chapter05
