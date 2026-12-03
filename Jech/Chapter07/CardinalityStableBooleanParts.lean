import Jech.Chapter07.BooleanPartitionProducts
import Jech.Chapter07.RelativeBooleanAtoms
import Jech.Chapter07.CountableBooleanAntichains
import Jech.Chapter03.Dedekind

/-!
# Parts whose cardinality does not decrease

## Stability for Exercise 7.32

The hint calls a positive element $a$ **stable** when every
positive $x\le a$ has $|B\mathbin{\upharpoonright}x|
=|B\mathbin{\upharpoonright}a|$. This is stability of the
**carrier cardinality**. It differs from the stability of the
saturation cardinal used in Theorem 7.15; the two predicates
are kept separate.

Stable positive parts are dense. Among the cardinalities of
positive relative parts below a given positive element, take
the least cardinality. Any further positive restriction has
at most that size by inclusion and at least that size by
minimality. Its carrier is therefore equinumerous with the
selected carrier. Choice is explicit here because the proof
uses cardinal representatives of arbitrary sets and later
selects a maximal antichain inside the stable family.

## Why an infinite homogeneous part absorbs a countable power

Suppose every positive relative part has the same cardinality
as the whole infinite complete algebra. There is a countable
antichain, and completeness turns it into a countable partition
of one without changing its size. The coordinate product theorem
then identifies the algebra with a countable product of sets
each equinumerous with the whole algebra. This is exactly its
countable power.

A stable part therefore has just two possible behaviours. If
its carrier is infinite, the preceding argument applies inside
that relative algebra. If it is finite, finite atomicity finds
an atom below it. Stability makes the smaller atom carrier
equinumerous with the entire finite part; finite Dedekind
finiteness forces the two carriers to be equal. Thus the stable
element itself is an atom, and its relative carrier has size two.

<details class="proof" markdown="1">
<summary>Least cardinality, homogeneous products, and the finite case</summary>

Let $\kappa$ be the least cardinality of a positive relative
carrier below $a$, witnessed at $b$. If $0<x\le b$, inclusion
gives $|B\upharpoonright x|\le\kappa$, while leastness gives
the reverse inequality. Equality proves stability of $b$.
Stability is inherited by further positive parts, so the stable
family is open and dense. The proved maximal-antichain theorem
supplies a partition contained in it.

For the homogeneous infinite case, choose a countable antichain
and fill its unused remainder by enlarging one member. Its
resulting partition is still countable. The actual partition
coordinate bijection, pointwise product transport under AC,
and reindexing a constant product by a counting bijection give
$B\cong B^\omega$.

For a finite stable part, take a relative atom $x$. Relative
atoms are ambient atoms. The inclusion of $B\upharpoonright x$
in $B\upharpoonright a$, together with their equinumerosity,
cannot be proper because the larger carrier is finite.
Consequently $a\le x\le a$, so $a=x$ is an atom.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, stability in the hint to Exercise 7.32, p.88.
**Definition:** A positive element is cardinality-stable when all its positive relative subcarriers are equinumerous with its own relative carrier.
**Rationale:** This is the source's stability of size, distinct from stability of saturation.
**Formalization:** Equinumerosity is witnessed by internal bijections; the predicate itself assumes no Choice. -/
def IsCardinalityStableBooleanElement
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (a : V) : Prop :=
  a ∈ˢ B ∧ a ≠ zero ∧ ∀ x, x ∈ˢ B → x ≠ zero → BooleanLE zero meet neg x a →
    EquinumerousSets (relativeBooleanAlgebra hB x) (relativeBooleanAlgebra hB a)

/-- **Source:** Jech, Chapter 7, the stable family in Exercise 7.32, p.88.
**Definition:** The actual separated carrier of cardinality-stable positive elements.
**Rationale:** It bounds the later maximal antichain construction by a set.
**Formalization:** Uses Separation in the original Boolean carrier. -/
noncomputable def booleanCardinalityStableElements
    (hB : IsBooleanAlgebraOn B zero one join meet neg) : V :=
  sep B (IsCardinalityStableBooleanElement hB)

/-- **Source:** Jech, Chapter 7, membership in the stable family of Exercise 7.32, p.88.
**Statement:** Membership in the separated stable family is exactly cardinality stability.
**Proof:** The predicate already includes carrier membership.
**Formalization:** Exposes the actual internal family without repeating its redundant bound. -/
theorem mem_booleanCardinalityStableElements {a : V} :
    a ∈ˢ booleanCardinalityStableElements hB ↔ IsCardinalityStableBooleanElement hB a :=
  ⟨fun h => (mem_sep.mp h).2, fun h => mem_sep.mpr ⟨h.1, h⟩⟩

/-- **Source:** Jech, Chapter 7, inheritance of stability in Exercise 7.32, p.88.
**Statement:** A positive part below a cardinality-stable element is cardinality-stable.
**Proof:** Compare both smaller relative carriers with the original stable carrier.
**Formalization:** Uses transitivity of actual equinumerosity, with no new choices. -/
theorem IsCardinalityStableBooleanElement.below {a b : V}
    (ha : IsCardinalityStableBooleanElement hB a) (hb : b ∈ˢ B) (hne : b ≠ zero)
    (hba : BooleanLE zero meet neg b a) : IsCardinalityStableBooleanElement hB b := by
  refine ⟨hb, hne, ?_⟩
  intro x hx hxn hxb
  exact (ha.2.2 x hx hxn (hB.le_trans hx hb ha.1 hxb hba)).trans
    (ha.2.2 b hb hne hba).symm

/-- **Source:** Jech, Chapter 7, density of stable elements in Exercise 7.32, p.88.
**Statement:** Every positive Boolean element has a cardinality-stable positive part below it.
**Proof:** Take the least cardinality among its positive relative parts; inclusion and minimality force equality for all further positive parts.
**Formalization:** Leastness is proved in the ordinal class, not postulated as a stopping stage.
**Axiom note:** AC provides cardinal representatives for the arbitrary relative carriers. -/
theorem cardinalityStableBooleanElement_below (hAC : AxiomOfChoice V)
    {a : V} (ha : a ∈ˢ B) (hne : a ≠ zero) :
    ∃ b, IsCardinalityStableBooleanElement hB b ∧ BooleanLE zero meet neg b a := by
  let P := fun k => ∃ b, b ∈ˢ B ∧ b ≠ zero ∧ BooleanLE zero meet neg b a ∧
    k = cardinality hAC (relativeBooleanAlgebra hB b)
  obtain ⟨k, hk, hmin⟩ := ordinal_class_least P (by
    intro k hk
    obtain ⟨b, _, _, _, rfl⟩ := hk
    exact (cardinality_isCardinal hAC _).ordinal)
    ⟨cardinality hAC (relativeBooleanAlgebra hB a), a, ha, hne, hB.le_refl ha, rfl⟩
  obtain ⟨b, hb, hbn, hba, he⟩ := hk
  refine ⟨b, ⟨hb, hbn, ?_⟩, hba⟩
  intro x hx hxn hxb
  have hmon := cardinality_mono hAC (relativeBooleanAlgebra_mono (hB := hB) hx hb hxb)
  apply (cardinality_eq_iff hAC).mp
  rcases hmin (cardinality hAC (relativeBooleanAlgebra hB x))
    ⟨x, hx, hxn, hB.le_trans hx hb ha hxb hba, rfl⟩ with hxk | hkx
  · exact hxk.trans he
  · have hkk := hmon k hkx
    rw [he] at hkk
    exact ((cardinality_isCardinal hAC _).ordinal.not_mem_self hkk).elim

/-- **Source:** Jech, Chapter 7, the dense stable set in Exercise 7.32, p.88.
**Statement:** Cardinality-stable positive elements form a dense Boolean subset.
**Proof:** Use least cardinality below each positive element and the separated family's membership characterization.
**Formalization:** The resulting dense family is an actual internal set. -/
theorem booleanCardinalityStableElements_dense (hAC : AxiomOfChoice V) :
    IsDenseBooleanSubset hB (booleanCardinalityStableElements hB) := by
  refine ⟨sep_subset, ?_⟩
  intro a ha hne
  obtain ⟨b, hb, hba⟩ := cardinalityStableBooleanElement_below hAC ha hne
  exact ⟨b, mem_booleanCardinalityStableElements.mpr hb, hb.2.1, hba⟩

/-- **Source:** Jech, Chapter 7, the stable partition in Exercise 7.32, p.88.
**Statement:** There is a partition of the unit all of whose members are cardinality-stable.
**Proof:** Choose a maximal antichain inside the proved dense stable family.
**Formalization:** The actual partition is returned together with its inclusion in the actual stable carrier.
**Axiom note:** AC is explicit for cardinal comparison and maximal-antichain selection. -/
theorem booleanCardinalityStableElements_partition (hAC : AxiomOfChoice V) :
    ∃ W, IsBooleanPartition hB W one ∧ W ⊆ˢ booleanCardinalityStableElements hB :=
  denseBooleanSubset_contains_partition hAC (booleanCardinalityStableElements_dense (hB := hB) hAC)

/-- **Source:** Jech, Chapter 7, homogeneous case in the hint to Exercise 7.32, p.88.
**Statement:** An infinite complete Boolean algebra whose positive relative carriers all have its own cardinality is equinumerous with its countable power.
**Proof:** Obtain a countable partition, apply the actual coordinate product bijection, identify each fibre with the carrier, and reindex the constant product by omega.
**Formalization:** Every cardinal identification is supported by an internal graph construction.
**Axiom note:** AC supplies the countable antichain and simultaneous fibre bijections. -/
theorem homogeneousCompleteBooleanAlgebra_countable_power (hAC : AxiomOfChoice V)
    (hc : IsCompleteBooleanAlgebra hB) (hinf : InfiniteSet B)
    (hhom : ∀ a, a ∈ˢ B → a ≠ zero → EquinumerousSets (relativeBooleanAlgebra hB a) B) :
    EquinumerousSets (functionSet omega B) B := by
  obtain ⟨W, hW, hWc⟩ := infiniteCompleteBooleanAlgebra_countable_antichain hAC hc hinf
  have hWne : W ≠ empty := fun he => hWc.infinite (he.symm ▸ empty_finiteSet)
  obtain ⟨P, hP, hPW⟩ := hW.partition_equinumerous hWne hc
  have hPc : CountableSet P := hPW.trans hWc
  have hprod : EquinumerousSets (indexedProduct P (booleanRelativeFamily hB P))
      (indexedProduct P (graph P (fun _ => B))) := by
    apply indexedProduct_congr hAC
    intro p hp
    change EquinumerousSets (value (graph P (relativeBooleanAlgebra hB)) p) (value (graph P (fun _ => B)) p)
    rw [value_graph_on _ _ hp, value_graph_on _ _ hp]
    exact hhom p (hP.1.subset p hp) (hP.1.ne_zero hp)
  rw [indexedProduct_constant] at hprod
  exact ((booleanPartition_product_equinumerous hc hP).trans hprod |>.trans
    (cardinalPower_congr (EquinumerousSets.refl B) hPc)).symm

/-- **Source:** Jech, Chapter 7, finite stable parts in the hint to Exercise 7.32, p.88.
**Statement:** A cardinality-stable positive element with finite relative carrier is an atom.
**Proof:** A relative atom has an equinumerous subcarrier by stability; finite Dedekind finiteness makes that inclusion equality, forcing the two units equal.
**Formalization:** Uses the actual finite inclusion and actual equinumerosity, not an informal finite cardinal cancellation. -/
theorem IsCardinalityStableBooleanElement.atom_of_finite {a : V}
    (ha : IsCardinalityStableBooleanElement hB a) (hfin : FiniteSet (relativeBooleanAlgebra hB a)) :
    IsBooleanAtom hB a := by
  let hR := relativeBooleanAlgebra_isBoolean (hB := hB) ha.1 ha.2.1
  obtain ⟨x, hx, _⟩ := finiteBooleanAlgebra_atomic (hB := hR) hfin a hR.one_mem ha.2.1
  have hxA := mem_relativeBooleanAlgebra.mp hx.1
  have hxa := (relativeBooleanAlgebra_atom_iff ha.1 ha.2.1 hx.1).mp hx
  have hsub := relativeBooleanAlgebra_mono (hB := hB) hxA.1 ha.1 hxA.2
  have he := finiteSet_dedekindFinite hfin _ hsub (ha.2.2 x hxA.1 hx.2.1 hxA.2).symm
  have hax : a ∈ˢ relativeBooleanAlgebra hB x := he.symm ▸ hR.one_mem
  have hae := hB.le_antisymm ha.1 hxA.1 (mem_relativeBooleanAlgebra.mp hax).2 hxA.2
  exact hae.symm ▸ hxa

/-- **Source:** Jech, Chapter 7, stable-factor dichotomy in the hint to Exercise 7.32, p.88.
**Statement:** A stable relative carrier either has size two or is equinumerous with its own countable power.
**Proof:** Finite stable parts are atoms; in an infinite part, nested relative carriers and stability give the homogeneous complete case.
**Formalization:** Both alternatives compare actual internal function-space and relative carriers.
**Axiom note:** AC is explicit in the infinite homogeneous argument. -/
theorem IsCardinalityStableBooleanElement.countable_power_or_two
    (hAC : AxiomOfChoice V) (hc : IsCompleteBooleanAlgebra hB) {a : V}
    (ha : IsCardinalityStableBooleanElement hB a) :
    EquinumerousSets (relativeBooleanAlgebra hB a) (vnat 2) ∨
      EquinumerousSets (functionSet omega (relativeBooleanAlgebra hB a)) (relativeBooleanAlgebra hB a) := by
  classical
  by_cases hfin : FiniteSet (relativeBooleanAlgebra hB a)
  · exact Or.inl (ha.atom_of_finite hfin).relative_equinumerous_two
  · right
    apply homogeneousCompleteBooleanAlgebra_countable_power hAC
      (relativeBooleanAlgebra_complete hc ha.1 ha.2.1) hfin
    intro x hx hxn
    rw [relativeBooleanAlgebra_nested ha.1 ha.2.1 hx]
    exact ha.2.2 x (mem_relativeBooleanAlgebra.mp hx).1 hxn (mem_relativeBooleanAlgebra.mp hx).2

end Jech.Chapter07
