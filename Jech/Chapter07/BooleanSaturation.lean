import Jech.Chapter07.RegularSubalgebras
import Jech.Chapter07.RelativeBooleanAlgebras
import Jech.Chapter05.Cardinality
import Jech.Chapter03.Alephs

/-!
# Saturation and the size of antichains

## The chain condition

For an infinite cardinal $\kappa$, the **$\kappa$-chain
condition** says that no antichain contains a subfamily of
cardinality $\kappa$. Equivalently, there is no antichain of
cardinality exactly $\kappa$: restrict an injection from
$\kappa$ to its actual range. Under the Axiom of Choice it
is also equivalent to saying that every antichain has size
strictly less than $\kappa$.

We use **$\kappa$-saturated** for this antichain condition.
The source phrases its definition using a partition of the
unit of size exactly $\kappa$. In a complete algebra the two
conditions agree: one can collect the unused remainder of an
antichain into a single complementary piece. For an arbitrary
incomplete algebra, that collection may fail to exist. We keep
the source's partition condition separately, and retain the
antichain condition in results about incomplete algebras, such
as Exercise 7.33. This avoids using completeness before it has
been proved.

The **countable chain condition**, abbreviated c.c.c., says
that every antichain is at most countable. Here countability
has its existing internal meaning: an injection into $\omega$.
Under Choice this is the chain condition at the first
uncountable cardinal. We keep the direct countability form
available for later measure arguments that need weaker
selection assumptions.

## The least infinite saturation cardinal exists

All antichains are subsets of the fixed carrier $B$. Hartogs'
theorem therefore supplies a cardinal too large to inject
into any of them. To ensure an infinite bound even for finite
$B$, apply Hartogs to $B\cup\omega$. The resulting cardinal
is strictly above $\omega$ and satisfies the chain condition.

Take the least infinite cardinal satisfying that condition;
this is $\operatorname{sat}(B)$. No set of all cardinals is
formed. The proved least-member theorem for ordinal classes
applies to the nonempty class predicate. The chosen value is
unique, and its specification records both the chain condition
and global leastness.

<details class="proof" markdown="1">
<summary>Existence, leastness, and inheritance</summary>

If $W$ is an antichain, its inclusion into $B$ is an injection.
An injection from the Hartogs bound into $W$ would compose
with this inclusion and then with $B\subseteq B\cup\omega$,
contradicting Hartogs' theorem. Inclusion of $\omega$ in that
union also puts $\omega$ strictly below its Hartogs cardinal.
Ordinal class leastness gives the least suitable infinite
cardinal and its global comparison property.

The chain condition is preserved when the cardinal bound is
increased, because a larger antichain would also contain the
old forbidden size. It passes to subalgebras and to positive
relative algebras: their antichains remain antichains in the
ambient algebra. Hence their saturation cardinals cannot exceed
the ambient saturation cardinal.

Finally, any infinite cardinal below $\operatorname{sat}(B)$
fails the chain condition by leastness. Restrict a witnessing
injection to its range to obtain an antichain of exactly that
cardinality. This exact witness will be used in the regularity
argument.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {A B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, the kappa-chain condition and saturation, p.84.
**Definition:** No actual Boolean antichain admits an injection from the given size.
**Rationale:** This is the antichain formulation used by chain conditions and saturation of ideals.
**Formalization:** Works without assuming cardinal comparability; exact-size equivalence is proved below. -/
def IsKappaChainCondition (hB : IsBooleanAlgebraOn B zero one join meet neg) (k : V) : Prop :=
  ∀ W, IsBooleanAntichain hB W → ¬ CardinalLE k W

/-- **Source:** Jech, Chapter 7, saturation terminology in (7.27) and Exercise 7.33, pp.84,88.
**Definition:** Kappa-saturation in the standard antichain sense is the kappa-chain condition.
**Rationale:** Retains the condition that remains meaningful in incomplete algebras.
**Formalization:** The source's exact maximal-partition wording is recorded separately and must be bridged where completeness is available. -/
def IsKappaSaturatedBooleanAlgebra (hB : IsBooleanAlgebraOn B zero one join meet neg) (k : V) : Prop :=
  IsKappaChainCondition hB k

/-- **Source:** Jech, Chapter 7, the literal partition wording before (7.27), p.84.
**Definition:** There is no partition of the unit whose carrier is equinumerous with k.
**Rationale:** Keeps the supplied source convention distinct from the general antichain condition until equivalence is established.
**Formalization:** Uses the actual partition predicate including supremum one, not merely pairwise disjointness. -/
def HasNoBooleanPartitionOfSize (hB : IsBooleanAlgebraOn B zero one join meet neg) (k : V) : Prop :=
  ¬ ∃ W, IsBooleanPartition hB W one ∧ EquinumerousSets W k

/-- **Source:** Jech, Chapter 7, the countable chain condition, p.84.
**Definition:** Every actual Boolean antichain is at most countable.
**Rationale:** Gives the direct countability property needed by later probability and ideal examples.
**Formalization:** Does not infer countability merely from a missing uncountable injection without Choice. -/
def HasCountableBooleanChainCondition (hB : IsBooleanAlgebraOn B zero one join meet neg) : Prop :=
  ∀ W, IsBooleanAntichain hB W → AtMostCountable W

/-- **Source:** Jech, Chapter 7, equivalent antichain sizes for saturation, p.84.
**Statement:** The chain condition is equivalent to the absence of an antichain equinumerous with the given size.
**Proof:** The range of a witnessing injection is an antichain of exactly that size; a bijection gives an injection in the converse direction.
**Formalization:** Uses actual range restriction and needs no internal Choice or cardinalhood premise. -/
theorem kappaChainCondition_iff_no_exact_antichain (k : V) :
    IsKappaChainCondition hB k ↔
      ∀ W, IsBooleanAntichain hB W → ¬ EquinumerousSets W k := by
  constructor
  · intro h W hW he
    exact h W hW he.symm.cardinalLE
  · intro h W hW hle
    obtain ⟨f, hf⟩ := hle
    exact h (ran f) (hW.mono hf.1.2.2) (EquinumerousSets.symm ⟨f, hf.toRange⟩)

/-- **Source:** Jech, Chapter 7, antichain cardinal bounds for saturation, p.84.
**Statement:** Under AC, the chain condition means every antichain has strictly smaller cardinality.
**Proof:** Compare each antichain with the bound and exclude the forbidden reverse injection.
**Formalization:** AC is explicit only for total comparability of arbitrary antichain carriers. -/
theorem kappaChainCondition_iff_small_antichains (hAC : AxiomOfChoice V) (k : V) :
    IsKappaChainCondition hB k ↔ ∀ W, IsBooleanAntichain hB W → CardinalLT W k := by
  constructor
  · intro h W hW
    apply cardinalLT_iff.mpr
    refine ⟨?_, h W hW⟩
    exact (cardinalLE_total hAC W k).elim id (fun hh => (h W hW hh).elim)
  · intro h W hW
    exact (cardinalLT_iff.mp (h W hW)).2

/-- **Source:** Jech, Chapter 7, the easy partition implication for saturation, p.84.
**Statement:** The antichain chain condition excludes a partition of the same size.
**Proof:** A partition is an antichain and its bijection yields the forbidden injection.
**Formalization:** This direction needs no completeness or internal Choice. -/
theorem IsKappaChainCondition.no_partition {k : V} (h : IsKappaChainCondition hB k) :
    HasNoBooleanPartitionOfSize hB k := by
  rintro ⟨W, hW, he⟩
  exact h W hW.1 he.symm.cardinalLE

/-- **Source:** Jech, Chapter 7, monotonicity of the chain-condition bound, p.84.
**Statement:** A chain condition remains true at every larger injection size.
**Proof:** Compose an injection of the old size into the new one with a proposed forbidden injection.
**Formalization:** An actual cardinal injection is the only comparison premise. -/
theorem IsKappaChainCondition.mono {k l : V} (h : IsKappaChainCondition hB k)
    (hkl : CardinalLE k l) : IsKappaChainCondition hB l :=
  fun W hW hlW => h W hW (hkl.trans hlW)

/-- **Source:** Jech, Chapter 7, saturation inherited by subalgebras, pp.84–85.
**Statement:** Every subalgebra inherits an ambient chain condition.
**Proof:** Its antichains remain ambient antichains.
**Formalization:** No preservation of maximality is assumed. -/
theorem IsKappaChainCondition.subalgebra {k : V} (h : IsKappaChainCondition hB k)
    (hA : IsBooleanSubalgebra A B zero one join meet neg) :
    IsKappaChainCondition (hA.booleanAlgebra hB) k :=
  fun W hW => h W (hA.antichain_ambient hW)

/-- **Source:** Jech, Chapter 7, relative saturation used in Theorem 7.15, p.84.
**Statement:** A positive relative algebra inherits the ambient chain condition.
**Proof:** Its carrier is contained in B and its zero and meet are unchanged.
**Formalization:** The relative complement operation may differ, but antichain membership uses the proved actual positive carrier and meets. -/
theorem IsKappaChainCondition.relative {k a : V} (h : IsKappaChainCondition hB k)
    (ha : a ∈ˢ B) (hne : a ≠ zero) :
    IsKappaChainCondition (relativeBooleanAlgebra_isBoolean (hB := hB) ha hne) k := by
  intro W hW
  apply h W
  refine ⟨?_, hW.2⟩
  intro x hx
  have hh := mem_booleanPositive.mp (hW.1 x hx)
  exact mem_booleanPositive.mpr ⟨(mem_relativeBooleanAlgebra.mp hh.1).1, hh.2⟩

/-- **Source:** Jech, Chapter 7, a set-sized bound for (7.27), p.84.
**Statement:** The Hartogs cardinal of B union omega is an infinite cardinal satisfying the chain condition.
**Proof:** Omega injects into the union, while a Hartogs-sized antichain would inject the Hartogs cardinal into that same union.
**Formalization:** Supplies a genuine witness to existence of a saturation bound without internal AC. -/
theorem booleanSaturation_bound (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    IsCardinal (hartogs (binUnion B omega)) ∧ omega ⊆ˢ hartogs (binUnion B omega) ∧
      IsKappaChainCondition hB (hartogs (binUnion B omega)) := by
  have hω : CardinalLE (omega : V) (binUnion B omega) :=
    cardinalLE_of_subset (fun x hx => mem_binUnion.mpr (Or.inr hx))
  have hωH := mem_hartogs_iff.mpr ⟨ordinal_omega, hω⟩
  refine ⟨hartogs_cardinal _, (hartogs_ordinal _).subset_of_mem hωH, ?_⟩
  intro W hW hHW
  exact hartogs_not_cardinalLE _ (hHW.trans ((cardinalLE_of_subset hW.subset).trans
    (cardinalLE_of_subset (fun x hx => mem_binUnion.mpr (Or.inl hx)))))

/-- **Source:** Jech, Chapter 7, existence of the least cardinal in (7.27), p.84.
**Statement:** There is a least infinite cardinal satisfying the Boolean chain condition.
**Proof:** Apply ordinal class leastness to the nonempty class supplied by the Hartogs bound.
**Formalization:** Proves global leastness without forming a set of all cardinals or using internal Choice. -/
theorem booleanSaturation_exists (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    ∃ k, IsCardinal k ∧ omega ⊆ˢ k ∧ IsKappaChainCondition hB k ∧
      ∀ l, IsCardinal l → omega ⊆ˢ l → IsKappaChainCondition hB l → k ⊆ˢ l := by
  let P := fun k => IsCardinal k ∧ (omega : V) ⊆ˢ k ∧ IsKappaChainCondition hB k
  obtain ⟨k, hk, hmin⟩ := ordinal_class_least P (fun _ h => h.1.ordinal)
    ⟨hartogs (binUnion B omega), booleanSaturation_bound hB⟩
  refine ⟨k, hk.1, hk.2.1, hk.2.2, ?_⟩
  intro l hl hω hlc
  rcases hmin l ⟨hl, hω, hlc⟩ with he | hkl
  · exact he ▸ Subset.refl _
  · exact hl.ordinal.subset_of_mem hkl

/-- **Source:** Jech, Chapter 7, equation (7.27), p.84.
**Definition:** The proved least infinite cardinal satisfying the antichain chain condition.
**Rationale:** Makes saturation an actual ordinal-valued assignment on the specified algebra.
**Formalization:** The defining witness has a global leastness theorem, so no cardinal existence assumption is hidden in the notation. -/
noncomputable def booleanSaturationCardinal (hB : IsBooleanAlgebraOn B zero one join meet neg) : V :=
  Classical.choose (booleanSaturation_exists hB)

/-- **Source:** Jech, Chapter 7, specification of (7.27), p.84.
**Statement:** The saturation value is an infinite cardinal, satisfies the chain condition, and is below every infinite cardinal satisfying it.
**Proof:** Extract all properties of the proved least witness.
**Formalization:** Retains global minimality as part of the public API. -/
theorem booleanSaturationCardinal_spec (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    IsCardinal (booleanSaturationCardinal hB) ∧ omega ⊆ˢ booleanSaturationCardinal hB ∧
      IsKappaChainCondition hB (booleanSaturationCardinal hB) ∧
      ∀ l, IsCardinal l → omega ⊆ˢ l → IsKappaChainCondition hB l → booleanSaturationCardinal hB ⊆ˢ l :=
  Classical.choose_spec (booleanSaturation_exists hB)

/-- **Source:** Jech, Chapter 7, uniqueness of the least cardinal in (7.27), p.84.
**Statement:** Any infinite cardinal with the chain condition and the same global leastness property equals the specified saturation cardinal.
**Proof:** Apply the two minimality properties and antisymmetry of set inclusion.
**Formalization:** Verifies uniqueness of the actual ordinal value. -/
theorem booleanSaturationCardinal_unique {k : V} (hk : IsCardinal k) (hω : omega ⊆ˢ k)
    (hcc : IsKappaChainCondition hB k)
    (hmin : ∀ l, IsCardinal l → omega ⊆ˢ l → IsKappaChainCondition hB l → k ⊆ˢ l) :
    k = booleanSaturationCardinal hB := by
  have hs := booleanSaturationCardinal_spec hB
  exact Subset.antisymm (hmin _ hs.1 hs.2.1 hs.2.2.1) (hs.2.2.2 k hk hω hcc)

/-- **Source:** Jech, Chapter 7, threshold characterization of saturation, p.84.
**Statement:** At an infinite cardinal, the chain condition holds exactly when the saturation cardinal is included in that cardinal.
**Proof:** Leastness gives one implication, and monotonicity of the forbidden injection size gives the other.
**Formalization:** No internal Choice is needed for this ordinal threshold statement. -/
theorem booleanSaturationCardinal_le_iff {k : V} (hk : IsCardinal k) (hω : omega ⊆ˢ k) :
    booleanSaturationCardinal hB ⊆ˢ k ↔ IsKappaChainCondition hB k := by
  have hs := booleanSaturationCardinal_spec hB
  exact ⟨fun h => hs.2.2.1.mono (cardinalLE_of_subset h), hs.2.2.2 k hk hω⟩

/-- **Source:** Jech, Chapter 7, lower-cardinal antichain witnesses used in Theorem 7.15, pp.84–85.
**Statement:** Every infinite cardinal strictly below saturation is the exact cardinality of some actual antichain.
**Proof:** Otherwise the exact-size equivalence would give the chain condition there, contradicting leastness.
**Formalization:** Returns an internal antichain and actual equinumerosity witness, without an internal AC premise. -/
theorem booleanSaturationCardinal_below_antichain {k : V}
    (hk : IsCardinal k) (hω : omega ⊆ˢ k) (hks : k ∈ˢ booleanSaturationCardinal hB) :
    ∃ W, IsBooleanAntichain hB W ∧ EquinumerousSets W k := by
  classical
  apply Classical.byContradiction
  intro hn
  have hcc : IsKappaChainCondition hB k := (kappaChainCondition_iff_no_exact_antichain k).mpr
    (fun W hW he => hn ⟨W, hW, he⟩)
  have hle := (booleanSaturationCardinal_spec hB).2.2.2 k hk hω hcc
  exact hk.ordinal.not_mem_self (hle k hks)

/-- **Source:** Jech, Chapter 7, relative saturation in Theorem 7.15, p.84.
**Statement:** The saturation cardinal of a positive relative algebra is no larger than the ambient saturation cardinal.
**Proof:** The ambient least bound is an infinite cardinal and its chain condition passes to the relative algebra.
**Formalization:** Uses the actual relative Boolean algebra and its proved inherited operations. -/
theorem booleanSaturationCardinal_relative_le {a : V} (ha : a ∈ˢ B) (hne : a ≠ zero) :
    booleanSaturationCardinal (relativeBooleanAlgebra_isBoolean (hB := hB) ha hne) ⊆ˢ
      booleanSaturationCardinal hB := by
  have hs := booleanSaturationCardinal_spec hB
  exact (booleanSaturationCardinal_spec (relativeBooleanAlgebra_isBoolean (hB := hB) ha hne)).2.2.2
    _ hs.1 hs.2.1 (hs.2.2.1.relative ha hne)

/-- **Source:** Jech, Chapter 7, saturation under subalgebra inclusion, p.84.
**Statement:** A subalgebra's saturation cardinal is no larger than that of its ambient algebra.
**Proof:** The ambient saturation bound satisfies the inherited chain condition.
**Formalization:** This uses antichain preservation only and does not require a regular or complete inclusion. -/
theorem booleanSaturationCardinal_subalgebra_le (hA : IsBooleanSubalgebra A B zero one join meet neg) :
    booleanSaturationCardinal (hA.booleanAlgebra hB) ⊆ˢ booleanSaturationCardinal hB := by
  have hs := booleanSaturationCardinal_spec hB
  exact (booleanSaturationCardinal_spec (hA.booleanAlgebra hB)).2.2.2
    _ hs.1 hs.2.1 (hs.2.2.1.subalgebra hA)

/-- **Source:** Jech, Chapter 7, c.c.c. as the first-uncountable chain condition, p.84.
**Statement:** Direct countability of every antichain implies the chain condition at the successor cardinal of omega.
**Proof:** A forbidden injection would compose with an antichain's injection into omega, contradicting Hartogs' theorem.
**Formalization:** This direction requires no internal Choice. -/
theorem HasCountableBooleanChainCondition.chainCondition
    (h : HasCountableBooleanChainCondition hB) :
    IsKappaChainCondition hB (cardinalSuccessor omega) := by
  intro W hW hkW
  exact hartogs_not_cardinalLE omega (hkW.trans (h W hW).cardinalLE)

/-- **Source:** Jech, Chapter 7, equivalence of the c.c.c. formulations, p.84.
**Statement:** Under AC, the first-uncountable chain condition is equivalent to every antichain being at most countable.
**Proof:** Cardinal comparability makes an antichain's cardinal strictly below the Hartogs cardinal of omega, hence injectible into omega.
**Formalization:** Makes the selection premise needed for the converse explicit. -/
theorem countableBooleanChainCondition_iff (hAC : AxiomOfChoice V) :
    HasCountableBooleanChainCondition hB ↔ IsKappaChainCondition hB (cardinalSuccessor omega) := by
  refine ⟨HasCountableBooleanChainCondition.chainCondition, ?_⟩
  intro h W hW
  have hsmall := (kappaChainCondition_iff_small_antichains hAC (cardinalSuccessor omega)).mp h W hW
  have ht := (cardinality_lt_iff hAC).mpr hsmall
  change cardinality hAC W ∈ˢ cardinality hAC (hartogs omega) at ht
  rw [cardinality_of_cardinal hAC (hartogs_cardinal omega)] at ht
  apply atMostCountable_iff_cardinalLE_omega.mpr
  exact (cardinality_equinumerous hAC W).cardinalLE.trans (mem_hartogs_iff.mp ht).2

/-- **Source:** Jech, Chapter 7, the aleph-one notation for c.c.c., p.84.
**Statement:** Under AC, c.c.c. is the chain condition at aleph one.
**Proof:** The aleph successor equation at zero identifies aleph one with the successor cardinal of omega.
**Formalization:** Retains the actual aleph and internal successor-ordinal notation. -/
theorem countableBooleanChainCondition_iff_aleph_one (hAC : AxiomOfChoice V) :
    HasCountableBooleanChainCondition hB ↔ IsKappaChainCondition hB (aleph (vsucc empty)) := by
  rw [aleph_succ ordinal_empty, aleph_zero]
  exact countableBooleanChainCondition_iff hAC

end Jech.Chapter07
