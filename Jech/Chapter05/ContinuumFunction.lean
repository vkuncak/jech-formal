import Jech.Chapter05.Konig
import Jech.Chapter05.UnionBounds

/-!
# The continuum function

## What a value of the continuum function records

For an infinite cardinal $\kappa$, the **continuum function** assigns
$2^\kappa$, the cardinality of the set of all subsets of $\kappa$.
We can count the same objects as functions from $\kappa$ to the two
labels $0$ and $1$: the value at an element says whether it belongs
to the subset. Chapter 3 constructed this correspondence as an actual
bijection. Here we take its cardinal representative, using the explicit
Axiom of Choice premise already introduced in this chapter.

Cantor's theorem forces $\kappa<2^\kappa$. Monotonicity forces
$2^\kappa\leq 2^\lambda$ when $\kappa\leq\lambda$. These are
restrictions on the function, not a formula for its values. The
**Generalized Continuum Hypothesis**, abbreviated **GCH**, proposes
the smallest value permitted by Cantor's theorem at every infinite
cardinal:

$$2^\kappa=\kappa^+.$$

Equivalently, $2^{\aleph_\alpha}=\aleph_{\alpha+1}$ at every
ordinal index $\alpha$. We prove this equivalence below, so either
presentation can be used without changing the hypothesis.

<details class="proof" markdown="1">
<summary>Cantor's inequality and monotonicity</summary>

The checked characteristic-function bijection identifies the power-set
cardinality with the binary function-space cardinality. Cantor's
diagonal argument gives the strict lower bound. If $A\subseteq B$,
every subset of $A$ is also a subset of $B$; the inclusion of these
power sets is an injection. Taking cardinal representatives gives the
weak inequality. This argument includes the empty exponent without
needing to select a value of a function on an empty domain.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, the continuum function, pp.55–56.
**Definition:** The continuum value at a set is the cardinal of its binary function space.
**Rationale:** Characteristic functions count subsets exactly.
**Formalization:** The total operation is specified on infinite cardinals in the source; its set argument and AC premise are explicit here. -/
noncomputable def continuum (hAC : AxiomOfChoice V) (k : V) : V :=
  cardinalPow hAC (vsucc (vsucc empty)) k

/-- **Source:** Jech, Chapter 5, the continuum function, p.55.
**Statement:** Every continuum value is a cardinal.
**Proof:** It is the cardinality of an internal function set.
**Formalization:** No alternative universe of subsets is introduced. -/
theorem continuum_isCardinal (hAC : AxiomOfChoice V) (A : V) :
    IsCardinal (continuum hAC A) := cardinality_isCardinal hAC _

/-- **Source:** Jech, Chapter 5, continuum function; Chapter 3, binary characteristic functions, pp.29,55.
**Statement:** The continuum value is exactly the cardinality of the power set.
**Proof:** Take cardinalities of the proved characteristic-function bijection.
**Formalization:** Relates the two actual internal carriers. -/
theorem continuum_eq_cardinality_power (hAC : AxiomOfChoice V) (A : V) :
    continuum hAC A = cardinality hAC (power A) :=
  cardinality_congr hAC (powerSet_equinumerous_binaryFunctions A).symm

/-- **Source:** Jech, Chapter 5, Cantor's restriction on continuum, p.55.
**Statement:** The cardinality of every set is strictly below its continuum value.
**Proof:** Translate the already proved binary-power version of Cantor's theorem to cardinal representatives.
**Formalization:** The statement also handles finite and empty carriers. -/
theorem cardinality_lt_continuum (hAC : AxiomOfChoice V) (A : V) :
    cardinality hAC A ∈ˢ continuum hAC A :=
  (cardinality_lt_iff hAC).mpr (cardinal_lt_binary_power A)

/-- **Source:** Jech, Chapter 5, Cantor's restriction on continuum, p.55.
**Statement:** Every cardinal is strictly smaller than its continuum value.
**Proof:** A cardinal is its own cardinal representative.
**Formalization:** Strict comparison is membership of cardinal ordinals. -/
theorem cardinal_lt_continuum (hAC : AxiomOfChoice V) {k : V} (hk : IsCardinal k) :
    k ∈ˢ continuum hAC k := by
  have h := cardinality_lt_continuum hAC k
  rwa [cardinality_of_cardinal hAC hk] at h

/-- **Source:** Jech, Chapter 5, least possible continuum value, p.55.
**Statement:** The successor cardinal is at most the continuum value.
**Proof:** It is the least cardinal strictly above the original cardinal.
**Formalization:** Makes the lower bound used by GCH an actual inclusion. -/
theorem cardinalSuccessor_le_continuum (hAC : AxiomOfChoice V) {k : V} (hk : IsCardinal k) :
    cardinalSuccessor k ⊆ˢ continuum hAC k :=
  cardinalSuccessor_minimal (continuum_isCardinal hAC k) (cardinal_lt_continuum hAC hk)

/-- **Source:** Jech, Chapter 5, Theorem 5.16(i), p.56.
**Statement:** Inclusion of exponent carriers makes the continuum function nondecreasing.
**Proof:** Include their power sets and take cardinalities.
**Formalization:** This stronger form includes the empty carrier and implies the stated infinite-cardinal case. -/
theorem continuum_mono (hAC : AxiomOfChoice V) {A B : V} (hAB : A ⊆ˢ B) :
    continuum hAC A ⊆ˢ continuum hAC B := by
  rw [continuum_eq_cardinality_power, continuum_eq_cardinality_power]
  apply cardinality_mono hAC
  intro x hx
  exact mem_power.mpr (Subset.trans (mem_power.mp hx) hAB)

/-- **Source:** Jech, Chapter 5, infinite continuum values, pp.55–56.
**Statement:** The continuum value of an infinite cardinal contains omega.
**Proof:** Cantor's inequality includes the base, which already contains omega.
**Formalization:** The explicit infinity premise is retained. -/
theorem omega_subset_continuum (hAC : AxiomOfChoice V) {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) : (omega : V) ⊆ˢ continuum hAC k :=
  Subset.trans hω ((continuum_isCardinal hAC k).ordinal.subset_of_mem (cardinal_lt_continuum hAC hk))

/-!
There is another general restriction. The value $2^\kappa$ cannot be
approached by a sequence of length at most $\kappa$:

$$\kappa<\operatorname{cf}(2^\kappa).$$

This is Theorem 5.16(ii). It is stronger than Cantor's inequality: a
candidate value could exceed $\kappa$ while having small cofinality.
König's diagonal rules out that possibility. For example, a proposed
value for $2^{\aleph_0}$ must have uncountable cofinality.

<details class="proof" markdown="1">
<summary>The cofinality restriction</summary>

If the binary function-space cardinal had cofinality at most
$\kappa$, König's consequence would make its $\kappa$-th power
strictly larger than itself. But currying identifies that power with
binary functions on $\kappa\times\kappa$, which has the same
cardinality as the original binary function space. These conclusions
contradict one another.

</details>
-/

/-- **Source:** Jech, Chapter 5, Theorem 5.16(ii), p.56.
**Statement:** The cofinality of the continuum value at an infinite cardinal exceeds that cardinal.
**Proof:** Specialize the proved König cofinality bound to the two-element base.
**Formalization:** The diagonal theorem and the infinite-square bijection discharge the entire strict comparison. -/
theorem continuum_cofinality_gt (hAC : AxiomOfChoice V) {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) : k ∈ˢ cofinality (continuum hAC k) :=
  cofinality_cardinalPow_gt hAC hk hω (CardinalLE.refl (vsucc (vsucc empty)))

/-- **Source:** Jech, Chapter 5, Generalized Continuum Hypothesis, p.55.
**Definition:** GCH says that each infinite cardinal has the least continuum value allowed by Cantor's theorem.
**Rationale:** This is the cardinal form of the source's aleph-indexed statement.
**Formalization:** The following equivalence proves agreement with the exact source indexing; AC remains a separate parameter. -/
def GeneralizedContinuumHypothesis (hAC : AxiomOfChoice V) : Prop :=
  ∀ k, IsCardinal k → (omega : V) ⊆ˢ k → continuum hAC k = cardinalSuccessor k

/-- **Source:** Jech, Chapter 5, exact aleph-indexed GCH statement, p.55.
**Statement:** GCH is equivalent to assigning the next aleph at every ordinal index.
**Proof:** Every infinite cardinal is an aleph, and the successor recursion identifies the next aleph.
**Formalization:** Both directions use the proved exhaustive aleph enumeration. -/
theorem gch_iff_aleph (hAC : AxiomOfChoice V) :
    GeneralizedContinuumHypothesis hAC ↔
      ∀ a, IsOrdinal a → continuum hAC (aleph a) = aleph (vsucc a) := by
  constructor
  · intro h a ha
    rw [aleph_succ ha]
    exact h _ (aleph_cardinal ha) (omega_subset_aleph ha)
  · intro h k hk hω
    obtain ⟨a, ha, rfl⟩ := infinite_cardinal_is_aleph hk hω
    rw [h a ha, aleph_succ ha]

/-!
## Cofinality and the gimel function

The continuum function does not by itself display how many ways a
singular cardinal can be approached. A useful companion is the
**gimel function**:

$$\gimel(\kappa)=\kappa^{\operatorname{cf}\kappa}. \tag{5.19}$$

The cofinality is the least length of a sequence approaching $\kappa$.
Chapter 3 proved that an infinite cardinal has strictly more functions
from this length into itself than it has elements. Consequently
$\kappa<\gimel(\kappa)\leq2^\kappa$. At a regular cardinal,
cofinality is the cardinal itself, and the standard exponent sandwich
identifies gimel with continuum. At a singular cardinal the exponent
is smaller, and the two functions need not have the same value.

<details class="proof" markdown="1">
<summary>The two bounds and the regular case</summary>

The cofinal diagonal theorem gives the strict lower bound. Cofinality
is at most the original cardinal, so exponent monotonicity bounds
$\kappa^{\operatorname{cf}\kappa}$ by $\kappa^\kappa$.
For infinite $\kappa$, Lemma 5.6 gives
$\kappa^\kappa=2^\kappa$. If $\kappa$ is regular, the exponent
in the definition of gimel already equals $\kappa$, proving (5.21).
Under GCH the lower and upper cardinal bounds meet at $\kappa^+$.

</details>
-/

/-- **Source:** Jech, Chapter 5, equation (5.19), p.56.
**Definition:** Gimel at a cardinal is that cardinal raised to its cofinality.
**Rationale:** This isolates the exponent at which the cofinal diagonal forces a strict increase.
**Formalization:** Uses the Chapter 3 cofinality and the actual internal function-space cardinality. -/
noncomputable def gimel (hAC : AxiomOfChoice V) (k : V) : V :=
  cardinalPow hAC k (cofinality k)

/-- **Source:** Jech, Chapter 5, cofinality hypotheses in equations (5.19)–(5.21), p.56.
**Statement:** An infinite cardinal has an infinite cardinal cofinality no larger than itself.
**Proof:** Apply the Chapter 3 regular-cofinality and cofinality-length bounds.
**Formalization:** Bundles the exact premises repeatedly needed in exponent comparisons. -/
theorem infiniteCardinal_cofinality_data {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) :
    IsCardinal (cofinality k) ∧ (omega : V) ⊆ˢ cofinality k ∧ cofinality k ⊆ˢ k := by
  have hl := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hω)
  have hn : k ≠ empty := ne_empty_of_mem (hω _ empty_mem_omega)
  have hc := cofinality_regular hl hn
  exact ⟨hc.1, hc.2.1, cofinality_le hl hn⟩

/-- **Source:** Jech, Chapter 5, gimel function, p.56.
**Statement:** Every gimel value is a cardinal.
**Proof:** It is a cardinal power.
**Formalization:** Does not assert any cofinality specification for off-domain inputs. -/
theorem gimel_isCardinal (hAC : AxiomOfChoice V) (k : V) : IsCardinal (gimel hAC k) :=
  cardinality_isCardinal hAC _

/-- **Source:** Jech, Chapter 5, equation (5.19) and König's consequence, p.56.
**Statement:** Gimel is strictly above every infinite cardinal.
**Proof:** Apply the cofinal diagonal power theorem with the identity comparison of cofinality.
**Formalization:** The strict inequality is obtained from an internal diagonal proof, not assumed as an arithmetic axiom. -/
theorem cardinal_lt_gimel (hAC : AxiomOfChoice V) {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) : k ∈ˢ gimel hAC k :=
  cardinalPow_gt_of_cofinality_le hAC hk hω (CardinalLE.refl _)

/-- **Source:** Jech, Chapter 5, comparison of gimel and continuum, p.56.
**Statement:** Gimel is at most continuum at every infinite cardinal.
**Proof:** Cofinality is nonempty and at most the base; apply the basic power bounds.
**Formalization:** All finite-exponent boundary conditions are discharged by infinite cofinality. -/
theorem gimel_le_continuum (hAC : AxiomOfChoice V) {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) : gimel hAC k ⊆ˢ continuum hAC k := by
  have hc := infiniteCardinal_cofinality_data hk hω
  exact (cardinalPow_bounds hAC hk hω
    (ne_empty_of_mem (hc.2.1 _ empty_mem_omega)) (cardinalLE_of_subset hc.2.2)).2

/-- **Source:** Jech, Chapter 5, equation (5.21), p.56.
**Statement:** Continuum equals gimel at an infinite regular cardinal.
**Proof:** Substitute regularity and apply the infinite self-power equality from Lemma 5.6.
**Formalization:** The regular-cardinal predicate includes cardinalhood and infinitude. -/
theorem continuum_eq_gimel_of_regular (hAC : AxiomOfChoice V) {k : V}
    (hk : IsRegularCardinal k) : continuum hAC k = gimel hAC k := by
  unfold gimel
  rw [hk.2.2]
  exact (cardinalPow_eq_binary hAC hk.1 hk.2.1
    (Subset.trans (ordinal_omega.subset_of_mem (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega))) hk.2.1) (Subset.refl k)).symm

/-- **Source:** Jech, Chapter 5, Corollary 5.18(i), p.56.
**Statement:** Continuum equals gimel at every infinite successor cardinal.
**Proof:** Corollary 5.3 proves successor regularity under the same AC premise; apply equation (5.21).
**Formalization:** Uses the proved regularity theorem, with no temporary regular-successor assumption. -/
theorem continuum_eq_gimel_of_successor (hAC : AxiomOfChoice V) {k : V}
    (hk : IsSuccessorCardinal k) : continuum hAC k = gimel hAC k := by
  obtain ⟨a, ha, rfl⟩ := hk
  exact continuum_eq_gimel_of_regular hAC (aleph_succ_regular hAC ha)

/-- **Source:** Jech, Chapter 5, Theorem 5.15 and equation (5.19), pp.55–56.
**Statement:** Under GCH, gimel takes the successor-cardinal value at every infinite cardinal.
**Proof:** Its strict lower bound gives the successor as a lower bound; its continuum upper bound is that same successor.
**Formalization:** GCH is used only to identify the upper endpoint. -/
theorem GeneralizedContinuumHypothesis.gimel (hAC : AxiomOfChoice V)
    (hGCH : GeneralizedContinuumHypothesis hAC) {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) : gimel hAC k = cardinalSuccessor k := by
  apply Subset.antisymm
  · have h := gimel_le_continuum hAC hk hω
    rwa [hGCH k hk hω] at h
  · exact cardinalSuccessor_minimal (gimel_isCardinal hAC k) (cardinal_lt_gimel hAC hk hω)

/-!
## The first two GCH power cases

**Theorem 5.15, cases (i) and (ii).** Suppose $\kappa$ and
$\lambda$ are infinite cardinals and GCH holds. If $\kappa\leq
\lambda$, then $\kappa^\lambda=\lambda^+$. If
$\operatorname{cf}\kappa\leq\lambda<\kappa$, then
$\kappa^\lambda=\kappa^+$.

The third case, $\lambda<\operatorname{cf}\kappa$, needs a
different idea: every function has bounded range. Its proof is given
with the bounded-range decomposition, after that decomposition is
constructed. The first two cases already follow from the inequalities
established above.

<details class="proof" markdown="1">
<summary>Proof of the two cases</summary>

When the exponent dominates the base, Lemma 5.6 identifies the power
with $2^\lambda$, which GCH makes $\lambda^+$. In the second case,
the cofinal diagonal theorem gives $\kappa<\kappa^\lambda$, while
the basic upper bound gives $\kappa^\lambda\leq2^\kappa
=\kappa^+$. There is no cardinal strictly between $\kappa$ and
$\kappa^+$, so equality follows.

</details>
-/

/-- **Source:** Jech, Chapter 5, Theorem 5.15(i), p.55.
**Statement:** Under GCH, an infinite base no larger than an infinite exponent has power equal to the exponent's successor.
**Proof:** Apply Lemma 5.6 and the GCH equation at the exponent.
**Formalization:** Both source infinity conditions are explicit. -/
theorem gch_power_of_base_le (hAC : AxiomOfChoice V)
    (hGCH : GeneralizedContinuumHypothesis hAC) {k l : V} (hl : IsCardinal l)
    (hωk : (omega : V) ⊆ˢ k) (hωl : (omega : V) ⊆ˢ l) (hkl : k ⊆ˢ l) :
    cardinalPow hAC k l = cardinalSuccessor l := by
  rw [cardinalPow_eq_binary hAC hl hωl
    (Subset.trans (ordinal_omega.subset_of_mem (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega))) hωk) hkl]
  exact hGCH l hl hωl

/-- **Source:** Jech, Chapter 5, Theorem 5.15(ii), p.55.
**Statement:** Under GCH, an exponent between cofinality and an infinite cardinal base gives the base's successor.
**Proof:** The cofinal diagonal forces a strict increase; the power bound and GCH give the successor upper bound.
**Formalization:** This strengthened form permits any nonempty exponent injecting below the base and above its cofinality. -/
theorem gch_power_of_cofinality_le (hAC : AxiomOfChoice V)
    (hGCH : GeneralizedContinuumHypothesis hAC) {k l : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hcf : CardinalLE (cofinality k) l) (hlk : CardinalLE l k) :
    cardinalPow hAC k l = cardinalSuccessor k := by
  have hc := infiniteCardinal_cofinality_data hk hω
  have hln : l ≠ empty := by
    obtain ⟨f, hf⟩ := hcf
    exact ne_empty_of_mem (function_value_mem hf.1 (hc.2.1 _ empty_mem_omega))
  apply Subset.antisymm
  · have h := (cardinalPow_bounds hAC hk hω hln hlk).2
    change cardinalPow hAC k l ⊆ˢ continuum hAC k at h
    rwa [hGCH k hk hω] at h
  · exact cardinalSuccessor_minimal (cardinality_isCardinal hAC _)
      (cardinalPow_gt_of_cofinality_le hAC hk hω hcf)

end Jech.Chapter05
