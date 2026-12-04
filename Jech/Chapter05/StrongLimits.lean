import Jech.Chapter05.CardinalExponentiation
import Jech.Chapter05.Beths
import Jech.Chapter03.CofinalityExamples

/-!
# Strong limits and inaccessible cardinals

## Closure under smaller power sets

An infinite cardinal $\kappa$ is a **strong limit** when

$$2^\lambda<\kappa\qquad
  \text{for every cardinal }\lambda<\kappa.$$

The word “strong” distinguishes this requirement from merely being a
limit in the cardinal enumeration. A successor cardinal cannot be a
strong limit: the continuum at its predecessor is already at least
that successor. Conversely, GCH makes every infinite limit cardinal
a strong limit, because it turns each smaller continuum value into
the corresponding successor, which is still below the limit.

The definition includes $\omega$. A finite set has finitely many
subsets, so every finite binary power is still below $\omega$.
Keeping this example is important: the basic closure properties do
not require uncountability. An inaccessible cardinal will add both
uncountability and regularity later.

<details class="proof" markdown="1">
<summary>Finite boundaries and the limit-cardinal distinction</summary>

The power set of a finite set is finite by the finite-set theorem from
Chapter 3. The characteristic-function bijection therefore makes its
continuum cardinal finite. If a strong limit were $\mu^+$, its
definition would give $2^\mu<\mu^+$ while Cantor gives
$\mu^+\leq2^\mu$, a contradiction. Under GCH, infinite smaller
bases have continuum equal to their successors, and finite smaller
bases are handled by the finite boundary just proved.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem ordinal_le_lt_mem {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc hm

private theorem cardinal_max {a b : V} (ha : IsCardinal a) (hb : IsCardinal b) :
    IsCardinal (ordinalMax a b) := by
  rcases ordinalMax_eq_either ha.ordinal hb.ordinal with he | he
  · exact he.symm ▸ ha
  · exact he.symm ▸ hb

/-- **Source:** Jech, Chapter 5, strong-limit definition, p.58.
**Definition:** A strong limit is an infinite cardinal whose every smaller cardinal has continuum strictly below it.
**Rationale:** Infinity is part of the source's standing cardinal context and retains omega as the smallest example.
**Formalization:** All power comparisons use the canonical continuum operation under explicit AC. -/
def IsStrongLimitCardinal (hAC : AxiomOfChoice V) (k : V) : Prop :=
  IsCardinal k ∧ (omega : V) ⊆ˢ k ∧
    ∀ m, IsCardinal m → m ∈ˢ k → continuum hAC m ∈ˢ k

/-- **Source:** Jech, Chapter 5, omega as a strong limit, p.58.
**Statement:** A continuum value at a finite ordinal is finite.
**Proof:** Its power set is finite, and the characteristic-function bijection identifies its cardinality with continuum.
**Formalization:** Uses the canonical finite-set and cardinal-representative equivalence. -/
theorem continuum_finite (hAC : AxiomOfChoice V) {n : V} (hn : n ∈ˢ (omega : V)) :
    continuum hAC n ∈ˢ (omega : V) := by
  rw [continuum_eq_cardinality_power]
  exact (finiteSet_iff_cardinality_mem_omega hAC).mp (finiteSet_power (natural_finiteSet hn))

/-- **Source:** Jech, Chapter 5, omega example of a strong limit, p.58.
**Statement:** Omega is a strong-limit cardinal.
**Proof:** Its smaller cardinals are finite ordinals and have finite continuum values.
**Formalization:** This proves the source's countable example rather than excluding it by definition. -/
theorem omega_strongLimit (hAC : AxiomOfChoice V) : IsStrongLimitCardinal hAC (omega : V) :=
  ⟨omega_isCardinal, Subset.refl omega, fun _ _ hn => continuum_finite hAC hn⟩

/-- **Source:** Jech, Chapter 5, every strong limit is a limit cardinal, p.58.
**Statement:** A strong-limit cardinal is a limit cardinal in the aleph enumeration.
**Proof:** A successor would contradict the continuum lower bound at its infinite predecessor.
**Formalization:** Uses the proved successor/limit partition of infinite cardinals. -/
theorem IsStrongLimitCardinal.isLimitCardinal (hAC : AxiomOfChoice V) {k : V}
    (hk : IsStrongLimitCardinal hAC k) : IsLimitCardinal k := by
  rcases infinite_cardinal_successor_or_limit hk.1 hk.2.1 with hs | hl
  · obtain ⟨a, ha, he⟩ := hs
    have hpred : aleph a ∈ˢ k := by
      rw [he, aleph_succ ha]
      exact cardinalSuccessor_gt (aleph_ordinal ha)
    have hsmall := hk.2.2 (aleph a) (aleph_cardinal ha) hpred
    have hlarge := cardinalSuccessor_le_continuum hAC (aleph_cardinal ha)
    rw [← aleph_succ ha, ← he] at hlarge
    exact False.elim ((continuum_isCardinal hAC (aleph a)).ordinal.not_mem_self (hlarge _ hsmall))
  · exact hl

/-- **Source:** Jech, Chapter 5, GCH turns limit cardinals into strong limits, p.58.
**Statement:** Under GCH every infinite limit cardinal is strong limit.
**Proof:** Finite exponents have finite continuum; infinite exponents have successor continuum still below the limit cardinal.
**Formalization:** Handles omega and all finite smaller cardinals explicitly. -/
theorem gch_limitCardinal_strongLimit (hAC : AxiomOfChoice V)
    (hGCH : GeneralizedContinuumHypothesis hAC) {k : V} (hk : IsLimitCardinal k) :
    IsStrongLimitCardinal hAC k := by
  obtain ⟨a, ha, rfl⟩ := hk
  have hω := omega_subset_aleph ha.1
  refine ⟨aleph_cardinal ha.1, hω, ?_⟩
  intro m hm hmk
  rcases hm.ordinal.trichotomy ordinal_omega with hmω | he | hωm
  · exact hω _ (continuum_finite hAC hmω)
  · have hωm : (omega : V) ⊆ˢ m := he.symm ▸ Subset.refl omega
    rw [hGCH m hm hωm]
    exact limitCardinal_successor_below ⟨a, ha, rfl⟩ hmk
  · rw [hGCH m hm (hm.ordinal.subset_of_mem hωm)]
    exact limitCardinal_successor_below ⟨a, ha, rfl⟩ hmk

/-- **Source:** Jech, Chapter 5, finite boundaries in strong-limit exponent closure, p.58.
**Statement:** A cardinal power with finite base and finite exponent is finite.
**Proof:** Bound its function graphs by the power set of a finite Cartesian product; the product is bounded by a double power set of the finite union.
**Formalization:** Uses actual graph carriers and finite power-set closure, including zero base and zero exponent. -/
theorem cardinalPow_finite (hAC : AxiomOfChoice V) {A B : V} (hA : FiniteSet A) (hB : FiniteSet B) :
    cardinalPow hAC A B ∈ˢ (omega : V) := by
  apply (finiteSet_iff_cardinality_mem_omega hAC).mp
  have hprod : FiniteSet (prod B A) := finiteSet_subset
    (finiteSet_power (finiteSet_power (finiteSet_binUnion hB hA))) (prod_subset_doublePower B A)
  exact finiteSet_subset (finiteSet_power hprod) (functionSet_subset_power B A)

/-!
## Smaller powers stay below a strong limit

Strong-limit closure controls more than binary powers. If
$\lambda,\nu<\kappa$ are cardinals, then

$$\lambda^\nu<\kappa.$$

<details class="proof" markdown="1">
<summary>Proof of exponent closure</summary>

If both inputs are finite, their function set is finite, so its cardinal
is below $\omega\leq\kappa$. Otherwise their maximum $\rho$
is an infinite cardinal still below $\kappa$. Enlarge both base and
exponent to $\rho$ to obtain
$\lambda^\nu\leq\rho^\rho=2^\rho<\kappa$.
The extension of an empty-domain function uses the nonempty enlarged
base, so exponent zero is covered without an implicit positivity
assumption.

</details>
-/

/-- **Source:** Jech, Chapter 5, smaller powers below a strong limit, p.58.
**Statement:** Every cardinal power with both cardinal inputs below a strong limit is strictly below that strong limit.
**Proof:** Use finiteness when both inputs are finite, otherwise bound by the continuum of their infinite maximum.
**Formalization:** Covers all finite and zero input boundaries as well as the source's infinite-cardinal case. -/
theorem IsStrongLimitCardinal.power_closed (hAC : AxiomOfChoice V) {k m n : V}
    (hk : IsStrongLimitCardinal hAC k) (hm : IsCardinal m) (hn : IsCardinal n)
    (hmk : m ∈ˢ k) (hnk : n ∈ˢ k) : cardinalPow hAC m n ∈ˢ k := by
  let r := ordinalMax m n
  have hr : IsCardinal r := cardinal_max hm hn
  have hmr : m ⊆ˢ r := fun _ hx => mem_binUnion.mpr (Or.inl hx)
  have hnr : n ⊆ˢ r := fun _ hx => mem_binUnion.mpr (Or.inr hx)
  have hrk : r ∈ˢ k := (ordinalMax_mem_iff hm.ordinal hn.ordinal hk.1.ordinal).mpr ⟨hmk, hnk⟩
  have hfinite : r ∈ˢ (omega : V) → cardinalPow hAC m n ∈ˢ k := by
    intro hrω
    have hf := natural_finiteSet hrω
    exact hk.2.1 _ (cardinalPow_finite hAC (finiteSet_subset hf hmr) (finiteSet_subset hf hnr))
  have hinfinite : (omega : V) ⊆ˢ r → cardinalPow hAC m n ∈ˢ k := by
    intro hωr
    have hp := Subset.trans (cardinalPow_mono_base hAC n (cardinalLE_of_subset hmr))
      (cardinalPow_mono_exponent_nonempty_base hAC
        (ne_empty_of_mem (hωr _ empty_mem_omega)) (cardinalLE_of_subset hnr))
    have hself := cardinalPow_eq_binary hAC hr hωr
      (Subset.trans (ordinal_omega.subset_of_mem (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega))) hωr) (Subset.refl r)
    rw [hself] at hp
    exact ordinal_le_lt_mem (cardinality_isCardinal hAC _).ordinal
      (continuum_isCardinal hAC r).ordinal hk.1.ordinal hp (hk.2.2 r hr hrk)
  rcases hr.ordinal.trichotomy ordinal_omega with h | he | h
  · exact hfinite h
  · exact hinfinite (he.symm ▸ Subset.refl omega)
  · exact hinfinite (hr.ordinal.subset_of_mem h)

/-- **Source:** Jech, Chapter 5, strong-limit bounded continuum, p.58.
**Statement:** Bounded continuum at a strong limit equals that cardinal.
**Proof:** The strong-limit inequalities bound every term above by the cardinal, while the general lower bound gives the reverse inclusion.
**Formalization:** Takes the exact bounded supremum, including all finite cardinal arguments. -/
theorem IsStrongLimitCardinal.continuumBelow (hAC : AxiomOfChoice V) {k : V}
    (hk : IsStrongLimitCardinal hAC k) : continuumBelow hAC k = k :=
  Subset.antisymm (cardinalPowBelow_le hAC (fun m hm hmk => hk.1.ordinal.subset_of_mem (hk.2.2 m hm hmk)))
    (ordinal_subset_continuumBelow hAC hk.1.ordinal)

/-- **Source:** Jech, Chapter 5, equation (5.23), p.58.
**Statement:** At a strong-limit cardinal, continuum equals the power of the cardinal to its cofinality.
**Proof:** Substitute the strong-limit bounded-continuum equality into Theorem 5.16(iii).
**Formalization:** The right side is the already defined gimel function and includes the omega case. -/
theorem strongLimit_continuum_eq_gimel (hAC : AxiomOfChoice V) {k : V}
    (hk : IsStrongLimitCardinal hAC k) : continuum hAC k = gimel hAC k := by
  rw [continuum_cofinality_equation hAC hk.1 hk.2.1, hk.continuumBelow hAC]
  rfl

/-!
## A countable power tower produces a strong limit

Strong limits are unbounded in the cardinals. Starting from any
cardinal $\alpha$, form the actual sequence

$$\alpha_0=\alpha,\qquad \alpha_{n+1}=2^{\alpha_n}
  \quad(n<\omega),\qquad
  \kappa=\sup_{n<\omega}\alpha_n.$$

Cantor's theorem makes every step strict. Each earlier term is below
the supremum, the supremum is a cardinal, and its cofinality is exactly
$\omega$. If $\mu<\kappa$, some term already exceeds $\mu$.
The continuum at $\mu$ is therefore at most the next term, which
is still strictly below $\kappa$. This proves that $\kappa$ is
strong limit.

This is the source's displayed power-set tower, including a finite
starting cardinal. It establishes arbitrarily large strong limits;
it does not establish inaccessible cardinals, since the constructed
suprema have countable cofinality.

<details class="proof" markdown="1">
<summary>The internal sequence and its cofinality</summary>

Use the proved omega-iteration construction with continuum as its
successor rule. Natural induction proves that every term is a cardinal.
The next term contains the previous term as an element, and is itself
one of the terms in the supremum. Hence every term belongs strictly
to that supremum. The general sequence-supremum lemma makes the
supremum a nonzero limit ordinal.

The sequence is a cofinal map of domain $\omega$, so its target has
cofinality at most $\omega$. The cofinality of a nonzero limit is
at least $\omega$, giving equality. To prove the class is proper,
suppose all strong limits belonged to one set; their union would be
an ordinal bound, contradicted by the construction above that bound.

</details>
-/

/-- **Source:** Jech, Chapter 5, power-set tower giving strong limits, p.58.
**Definition:** The power tower is the actual omega iteration of continuum starting from a prescribed set.
**Rationale:** At a cardinal start its values are the displayed successive power-set cardinals.
**Formalization:** Reuses proved bounded recursion and forms an internal sequence graph. -/
noncomputable def powerTower (hAC : AxiomOfChoice V) (a : V) : V :=
  omegaIteration (continuum hAC) a

/-- **Source:** Jech, Chapter 5, supremum of the power-set tower, p.58.
**Definition:** The tower limit is the union of the range of the internal power-tower graph.
**Rationale:** This is the displayed countable supremum in the source.
**Formalization:** Uses the existing internal sequence supremum. -/
noncomputable def powerTowerLimit (hAC : AxiomOfChoice V) (a : V) : V :=
  sequenceSup (powerTower hAC a)

/-- **Source:** Jech, Chapter 5, countable power iteration, p.58.
**Statement:** The power tower is a sequence of length omega.
**Proof:** The omega-iteration construction has exactly that domain and is functional.
**Formalization:** This is an internal graph certificate. -/
theorem powerTower_sequence (hAC : AxiomOfChoice V) (a : V) : IsSequence (powerTower hAC a) omega :=
  omegaIteration_sequence (continuum hAC) a

/-- **Source:** Jech, Chapter 5, initial power-tower term, p.58.
**Statement:** The zeroth tower value is its starting set.
**Proof:** Apply the initial omega-iteration equation.
**Formalization:** Zero is the existing empty ordinal. -/
theorem powerTower_zero (hAC : AxiomOfChoice V) (a : V) : value (powerTower hAC a) empty = a :=
  omegaIteration_zero (continuum hAC) a

/-- **Source:** Jech, Chapter 5, successor power-tower term, p.58.
**Statement:** The next tower value is continuum at the current value.
**Proof:** Apply the successor omega-iteration equation.
**Formalization:** The predecessor index is an actual member of omega. -/
theorem powerTower_succ (hAC : AxiomOfChoice V) (a : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    value (powerTower hAC a) (vsucc n) = continuum hAC (value (powerTower hAC a) n) :=
  omegaIteration_succ (continuum hAC) a hn

/-- **Source:** Jech, Chapter 5, cardinal-valued power tower, p.58.
**Statement:** Every term of a power tower starting at a cardinal is a cardinal.
**Proof:** Natural induction uses the initial value and cardinality of each continuum value.
**Formalization:** Applies to finite as well as infinite starting cardinals. -/
theorem powerTower_value_cardinal (hAC : AxiomOfChoice V) {a n : V} (ha : IsCardinal a)
    (hn : n ∈ˢ (omega : V)) : IsCardinal (value (powerTower hAC a) n) := by
  apply natural_induction (fun n => IsCardinal (value (powerTower hAC a) n)) ?_ ?_ hn
  · rw [powerTower_zero]
    exact ha
  · intro m hm _
    rw [powerTower_succ hAC a hm]
    exact continuum_isCardinal hAC _

/-- **Source:** Jech, Chapter 5, strict growth of the power tower, p.58.
**Statement:** Each tower value belongs strictly to its next value.
**Proof:** Cantor's theorem applies to the current cardinal value.
**Formalization:** Proves strictness at every actual finite index. -/
theorem powerTower_strict_step (hAC : AxiomOfChoice V) {a n : V} (ha : IsCardinal a)
    (hn : n ∈ˢ (omega : V)) :
    value (powerTower hAC a) n ∈ˢ value (powerTower hAC a) (vsucc n) := by
  rw [powerTower_succ hAC a hn]
  exact cardinal_lt_continuum hAC (powerTower_value_cardinal hAC ha hn)

/-- **Source:** Jech, Chapter 5, unattained power-tower supremum, p.58.
**Statement:** Every tower term is strictly below the tower limit.
**Proof:** The next term occurs in the range and contains the current term.
**Formalization:** Uses internal supremum membership at the successor index. -/
theorem powerTower_value_lt_limit (hAC : AxiomOfChoice V) {a n : V} (ha : IsCardinal a)
    (hn : n ∈ˢ (omega : V)) : value (powerTower hAC a) n ∈ˢ powerTowerLimit hAC a := by
  have hs := powerTower_sequence hAC a
  apply (mem_sequenceSup hs.2.1).mpr
  refine ⟨vsucc n, ?_, powerTower_strict_step hAC ha hn⟩
  rw [hs.2.2]
  exact vsucc_mem_omega hn

/-- **Source:** Jech, Chapter 5, cardinality of the tower supremum, p.58.
**Statement:** A power-tower limit from a cardinal is a cardinal.
**Proof:** Its range consists of cardinal values, so the cardinal-supremum theorem applies.
**Formalization:** The range is the actual set range of the internal sequence. -/
theorem powerTowerLimit_isCardinal (hAC : AxiomOfChoice V) {a : V} (ha : IsCardinal a) :
    IsCardinal (powerTowerLimit hAC a) := by
  apply cardinal_sup
  intro p hp
  obtain ⟨n, hn, rfl⟩ := (sequence_enumerates_range (powerTower_sequence hAC a)).mp hp
  exact powerTower_value_cardinal hAC ha hn

/-- **Source:** Jech, Chapter 5, positive limit underlying the tower construction, p.58.
**Statement:** The tower supremum is a nonzero limit ordinal.
**Proof:** Every ordinal-valued term is strictly below the supremum; the initial term also witnesses nonemptiness.
**Formalization:** Supplies the exact positive-limit hypotheses required to compute cofinality. -/
theorem powerTowerLimit_isLimit (hAC : AxiomOfChoice V) {a : V} (ha : IsCardinal a) :
    IsLimitOrdinal (powerTowerLimit hAC a) ∧ powerTowerLimit hAC a ≠ empty := by
  have hs := powerTower_sequence hAC a
  refine ⟨sequenceSup_limit_of_terms_below hs.2.1 ?_ ?_, ?_⟩
  · intro n hn
    exact (powerTower_value_cardinal hAC ha (hs.2.2 ▸ hn)).ordinal
  · intro n hn
    exact powerTower_value_lt_limit hAC ha (hs.2.2 ▸ hn)
  · exact ne_empty_of_mem (powerTower_value_lt_limit hAC ha empty_mem_omega)

/-- **Source:** Jech, Chapter 5, the power-tower supremum is strong limit, p.58.
**Statement:** Starting from any cardinal, the countable power-tower supremum is a strong-limit cardinal.
**Proof:** A smaller cardinal lies below some tower term, so its continuum is at most the next term and still below the supremum.
**Formalization:** All terms, the tower graph, and its supremum remain internal sets. -/
theorem powerTowerLimit_strongLimit (hAC : AxiomOfChoice V) {a : V} (ha : IsCardinal a) :
    IsStrongLimitCardinal hAC (powerTowerLimit hAC a) := by
  have hK := powerTowerLimit_isCardinal hAC ha
  have hlim := powerTowerLimit_isLimit hAC ha
  have hs := powerTower_sequence hAC a
  refine ⟨hK, omega_subset_nonzero_limit hlim.1 hlim.2, ?_⟩
  intro m _ hm
  obtain ⟨n, hn, hmn⟩ := (mem_sequenceSup hs.2.1).mp hm
  rw [hs.2.2] at hn
  have hterm := powerTower_value_cardinal hAC ha hn
  have hp := continuum_mono hAC (hterm.ordinal.subset_of_mem hmn)
  rw [← powerTower_succ hAC a hn] at hp
  exact ordinal_le_lt_mem (continuum_isCardinal hAC m).ordinal
    (powerTower_value_cardinal hAC ha (vsucc_mem_omega hn)).ordinal hK.ordinal hp
    (powerTower_value_lt_limit hAC ha (vsucc_mem_omega hn))

/-- **Source:** Jech, Chapter 5, countable cofinality of the displayed strong limit, p.58.
**Statement:** Every power-tower limit from a cardinal has cofinality omega.
**Proof:** The tower is a cofinal map of length omega, and a nonzero limit has cofinality at least omega.
**Formalization:** Computes cofinality of the explicit set, not merely of an unspecified existential witness. -/
theorem powerTowerLimit_cofinality (hAC : AxiomOfChoice V) {a : V} (ha : IsCardinal a) :
    cofinality (powerTowerLimit hAC a) = omega := by
  have hs := powerTower_sequence hAC a
  have hlim := powerTowerLimit_isLimit hAC ha
  have hF : IsFunctionFrom (powerTower hAC a) omega (powerTowerLimit hAC a) := by
    refine ⟨hs.2.1, hs.2.2, ?_⟩
    intro p hp
    obtain ⟨n, hn, rfl⟩ := (sequence_enumerates_range hs).mp hp
    exact powerTower_value_lt_limit hAC ha hn
  have hle := cofinality_le_of_cofinalMap hlim.1 hlim.2 ordinal_omega ⟨hF, rfl⟩
  have hc := cofinality_isLimit hlim.1 hlim.2
  exact Subset.antisymm hle (omega_subset_nonzero_limit hc.1 hc.2)

/-- **Source:** Jech, Chapter 5, strict enlargement by the power tower, p.58.
**Statement:** The starting cardinal is strictly below its power-tower limit.
**Proof:** It is the zeroth term, and every term is below the supremum.
**Formalization:** Applies even when the starting cardinal is finite or zero. -/
theorem cardinal_lt_powerTowerLimit (hAC : AxiomOfChoice V) {a : V} (ha : IsCardinal a) :
    a ∈ˢ powerTowerLimit hAC a := by
  have h := powerTower_value_lt_limit hAC ha empty_mem_omega
  rwa [powerTower_zero] at h

/-- **Source:** Jech, Chapter 5, arbitrarily large strong limits, p.58.
**Statement:** Above every ordinal lies a strong-limit cardinal of cofinality omega.
**Proof:** Start the power tower at a cardinal above the ordinal.
**Formalization:** Produces the actual tower supremum as the witness and proves its cofinality. -/
theorem arbitrarily_large_strongLimits (hAC : AxiomOfChoice V) {a : V} (ha : IsOrdinal a) :
    ∃ k, IsStrongLimitCardinal hAC k ∧ a ∈ˢ k ∧ cofinality k = omega := by
  let b := cardinalSuccessor a
  have hb : IsCardinal b := cardinalSuccessor_isCardinal a
  have hK := powerTowerLimit_strongLimit hAC hb
  exact ⟨powerTowerLimit hAC b, hK,
    hK.1.ordinal.transitive _ _ (cardinal_lt_powerTowerLimit hAC hb) (cardinalSuccessor_gt ha),
    powerTowerLimit_cofinality hAC hb⟩

/-- **Source:** Jech, Chapter 5, strong-limit cardinals form a proper class, p.58.
**Statement:** No internal set represents the class of all strong-limit cardinals.
**Proof:** The union of a representing set would be an ordinal bound, contradicted by a strong limit above it.
**Formalization:** Uses the Chapter 1 predicate-class notion and the explicit unboundedness construction. -/
theorem strongLimits_properClass (hAC : AxiomOfChoice V) : ProperClass (IsStrongLimitCardinal hAC) := by
  rintro ⟨X, hX⟩
  have hU : IsOrdinal (sUnion X) := ordinal_union (fun k hk => ((hX k).mpr hk).1.ordinal)
  obtain ⟨k, hk, hUk, _⟩ := arbitrarily_large_strongLimits hAC hU
  have hkX : k ∈ˢ X := (hX k).mp hk
  exact hU.not_mem_self (subset_union_of_mem hkX _ hUk)

/-!
## Inaccessibility and closure of small sets

An infinite cardinal is **strongly inaccessible**, or simply
**inaccessible** here, when it is uncountable, regular, and strong
limit. Every such cardinal is weakly inaccessible, because a strong
limit is a limit cardinal. Under GCH the converse holds, by the
strong-limit characterization above.

The name expresses closure properties of the sets smaller than
$\kappa$. If $|X|<\kappa$, then $|\mathcal P(X)|<\kappa$.
If $|S|<\kappa$ and each member $X\in S$ has size below
$\kappa$, then $|\bigcup S|<\kappa$. The first property uses
strong-limit closure. The second uses regularity to obtain one
common smaller bound on all the member cardinalities, then applies
the union estimate.

The same two closure properties hold at $\omega$: a finite set
has a finite power set, and a finite union of finite sets is finite.
The definition of inaccessible excludes $\omega$ by its explicit
uncountability condition, not by discarding this analogy. No existence
of an inaccessible cardinal is asserted.

<details class="proof" markdown="1">
<summary>Why regularity gives a common small union bound</summary>

Collect the member cardinalities in the Replacement image
$C=\{|X|:X\in S\}$. It has size at most $|S|<\kappa$.
Regularity and the bounded-subset theorem give
$M=\sup C<\kappa$. In the uncountable case,
$K=\max(\omega,|S|,M)$ is an infinite cardinal still below
$\kappa$. Both the family and each of its members inject into $K$,
so their union injects into $K\times K$, hence into $K$.
At $\kappa=\omega$, use the already proved finite-family union
theorem directly; this avoids inserting an infinite intermediate
bound below $\omega$.

For a power set, replace its input by its cardinal representative.
The characteristic-function bijection identifies its cardinality with
continuum at that smaller cardinal. Strong-limit closure gives the
strict desired bound.

</details>
-/

/-- **Source:** Jech, Chapter 5, strong inaccessible cardinal definition, p.58.
**Definition:** An inaccessible cardinal is regular, uncountable, and strong limit.
**Rationale:** Separates the three source requirements and excludes omega by uncountability.
**Formalization:** A proposition over the existing cardinal notions; its definition asserts no existence. -/
def IsInaccessibleCardinal (hAC : AxiomOfChoice V) (k : V) : Prop :=
  IsRegularCardinal k ∧ (omega : V) ∈ˢ k ∧ IsStrongLimitCardinal hAC k

/-- **Source:** Jech, Chapter 5, strong implies weak inaccessibility, p.58.
**Statement:** Every inaccessible cardinal is weakly inaccessible.
**Proof:** A strong-limit cardinal is a limit cardinal, while regularity and uncountability are already present.
**Formalization:** Uses the Chapter 3 weak-inaccessibility definition. -/
theorem IsInaccessibleCardinal.weaklyInaccessible (hAC : AxiomOfChoice V) {k : V}
    (hk : IsInaccessibleCardinal hAC k) : IsWeaklyInaccessible k :=
  ⟨hk.1, hk.2.1, hk.2.2.isLimitCardinal hAC⟩

/-- **Source:** Jech, Chapter 5, equivalence of weak and strong inaccessibility under GCH, p.58.
**Statement:** Under GCH every weakly inaccessible cardinal is inaccessible.
**Proof:** GCH turns its limit-cardinal property into the strong-limit property.
**Formalization:** Retains regularity and uncountability from the original weak-inaccessibility witness. -/
theorem gch_weaklyInaccessible_inaccessible (hAC : AxiomOfChoice V)
    (hGCH : GeneralizedContinuumHypothesis hAC) {k : V} (hk : IsWeaklyInaccessible k) :
    IsInaccessibleCardinal hAC k :=
  ⟨hk.1, hk.2.1, gch_limitCardinal_strongLimit hAC hGCH hk.2.2⟩

/-- **Source:** Jech, Chapter 5, closure under small unions below an inaccessible, p.58.
**Statement:** Below any regular infinite cardinal, a smaller family of smaller sets has a smaller union.
**Proof:** Bound the image of member cardinalities by regularity, then use one infinite common bound; at omega use finite-family union closure.
**Formalization:** Gives the stronger regular-cardinal statement with explicit AC, actual Replacement image, and the full finite boundary. -/
theorem regular_smallUnion_closed (hAC : AxiomOfChoice V) {k S : V} (hk : IsRegularCardinal k)
    (hS : cardinality hAC S ∈ˢ k)
    (hm : ∀ X, X ∈ˢ S → cardinality hAC X ∈ˢ k) :
    cardinality hAC (sUnion S) ∈ˢ k := by
  classical
  by_cases hkw : k = omega
  · subst k
    apply (finiteSet_iff_cardinality_mem_omega hAC).mp
    exact finiteSet_sUnion ((finiteSet_iff_cardinality_mem_omega hAC).mpr hS)
      (fun X hX => (finiteSet_iff_cardinality_mem_omega hAC).mpr (hm X hX))
  have hωk : (omega : V) ∈ˢ k := by
    rcases (ordinal_omega.subset_iff hk.1.ordinal).mp hk.2.1 with he | h
    · exact False.elim (hkw he.symm)
    · exact h
  let C := image (cardinality hAC) S
  have hC : C ⊆ˢ k := by
    intro c hc
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hc
    exact hm X hX
  have hsizeC : cardinality hAC C ∈ˢ k :=
    ordinal_le_lt_mem (cardinality_isCardinal hAC C).ordinal (cardinality_isCardinal hAC S).ordinal
      hk.1.ordinal (cardinality_image_le hAC S (cardinality hAC)) hS
  have hsmall : CardinalLT C (cofinality k) := by
    rw [hk.2.2]
    apply (cardinality_lt_iff hAC).mp
    rwa [cardinality_of_cardinal hAC hk.1]
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  have hMsmall : memberCardinalSup hAC S ∈ˢ k :=
    (small_subset_bounded hlim (ne_empty_of_mem hωk) hC hsmall).2
  let M := memberCardinalSup hAC S
  let K := ordinalMax omega (ordinalMax (cardinality hAC S) M)
  have hM : IsCardinal M := memberCardinalSup_isCardinal hAC S
  have hK : IsCardinal K := cardinal_max omega_isCardinal (cardinal_max (cardinality_isCardinal hAC S) hM)
  have hKsmall : K ∈ˢ k := (ordinalMax_mem_iff ordinal_omega
    (ordinal_max (cardinality_isCardinal hAC S).ordinal hM.ordinal) hk.1.ordinal).mpr
      ⟨hωk, (ordinalMax_mem_iff (cardinality_isCardinal hAC S).ordinal hM.ordinal hk.1.ordinal).mpr
        ⟨hS, hMsmall⟩⟩
  have hωK : (omega : V) ⊆ˢ K := fun _ hx => mem_binUnion.mpr (Or.inl hx)
  have hSK : cardinality hAC S ⊆ˢ K :=
    fun _ hx => mem_binUnion.mpr (Or.inr (mem_binUnion.mpr (Or.inl hx)))
  have hMK : M ⊆ˢ K :=
    fun _ hx => mem_binUnion.mpr (Or.inr (mem_binUnion.mpr (Or.inr hx)))
  have hUnion := union_cardinalLE_infinite hAC hK hωK
    ((cardinality_equinumerous hAC S).cardinalLE.trans (cardinalLE_of_subset hSK))
    (fun X hX => (member_cardinalLE_sup hAC hX).trans (cardinalLE_of_subset hMK))
  have hnorm := (cardinality_le_iff hAC).mpr hUnion
  rw [cardinality_of_cardinal hAC hK] at hnorm
  exact ordinal_le_lt_mem (cardinality_isCardinal hAC (sUnion S)).ordinal hK.ordinal hk.1.ordinal
    hnorm hKsmall

/-- **Source:** Jech, Chapter 5, power-set closure below an inaccessible, p.58.
**Statement:** A set of cardinality below a strong limit has power-set cardinality below that strong limit.
**Proof:** Normalize the input cardinality and use the strong-limit continuum inequality.
**Formalization:** Applies to arbitrary actual sets X through their explicit representative bijections. -/
theorem IsStrongLimitCardinal.powerSet_closed (hAC : AxiomOfChoice V) {k X : V}
    (hk : IsStrongLimitCardinal hAC k) (hX : cardinality hAC X ∈ˢ k) :
    cardinality hAC (power X) ∈ˢ k := by
  have he : cardinality hAC (power X) = continuum hAC (cardinality hAC X) := by
    rw [← continuum_eq_cardinality_power]
    exact (cardinalPow_cardinality_exponent hAC (vsucc (vsucc empty)) X).symm
  rw [he]
  exact hk.2.2 _ (cardinality_isCardinal hAC X) hX

/-- **Source:** Jech, Chapter 5, the two closure properties of an inaccessible, p.58.
**Statement:** Below an inaccessible cardinal, power sets of smaller sets and unions of smaller families of smaller sets remain smaller.
**Proof:** Combine strong-limit power-set closure with regular-cardinal small-union closure.
**Formalization:** Both claims concern canonical cardinalities of the actual internal constructions. -/
theorem inaccessible_small_operations (hAC : AxiomOfChoice V) {k : V}
    (hk : IsInaccessibleCardinal hAC k) :
    (∀ X, cardinality hAC X ∈ˢ k → cardinality hAC (power X) ∈ˢ k) ∧
    (∀ S, cardinality hAC S ∈ˢ k →
      (∀ X, X ∈ˢ S → cardinality hAC X ∈ˢ k) → cardinality hAC (sUnion S) ∈ˢ k) :=
  ⟨fun _ hX => hk.2.2.powerSet_closed hAC hX,
    fun _ hS hm => regular_smallUnion_closed hAC hk.1 hS hm⟩

/-- **Source:** Jech, Chapter 5, omega has the same two closure properties, p.58.
**Statement:** Power sets of finite-cardinality sets and finite-cardinality unions of finite-cardinality sets have cardinality below omega.
**Proof:** Omega is regular and strong limit, so the same checked closure theorems apply.
**Formalization:** Records the source's analogy while leaving omega outside the inaccessible definition. -/
theorem omega_small_operations (hAC : AxiomOfChoice V) :
    (∀ X, cardinality hAC X ∈ˢ (omega : V) → cardinality hAC (power X) ∈ˢ (omega : V)) ∧
    (∀ S, cardinality hAC S ∈ˢ (omega : V) →
      (∀ X, X ∈ˢ S → cardinality hAC X ∈ˢ (omega : V)) → cardinality hAC (sUnion S) ∈ˢ (omega : V)) :=
  ⟨fun _ hX => (omega_strongLimit hAC).powerSet_closed hAC hX,
    fun _ hS hm => regular_smallUnion_closed hAC
      ⟨omega_isCardinal, Subset.refl omega, cofinality_omega⟩ hS hm⟩

end Jech.Chapter05
