import Jech.Chapter04.CountableOrderCodes
import Jech.Chapter04.Continuum

/-!
# A set of countable order types

## Quotienting a bounded family of codes

A claim about how many isomorphism types exist needs a family in
which those types can be counted. Let $C$ be the fixed countable
ambient carrier of the preceding construction. A code is a pair
$(A,R)$, where $A\subseteq C$ is countably infinite and $R$ is a
strict linear-order relation on $A$. All such codes lie in
$$\mathcal P(C)\times\mathcal P(C\times C).$$
We can therefore form their set and the internal equivalence
relation given by order isomorphism. Its quotient is a set of
actual equivalence classes.

Every order constructed from a binary sequence is a member of this
code family. The preceding recovery argument says that two of these
codes have the same class only when their binary inputs agree.
Thus their classes already contain an injected copy of the entire
binary sequence space. No selection of one representative from
every class is needed.

## Exercise 4.2 — continuum many countable linear orders

**Statement.** Prove that there are at least continuum many distinct
isomorphism types of countable linear orders.

<details class="proof" markdown="1">
<summary>Solution</summary>

For each binary sequence $b$, use the countable ordered sum
$(1+b_0)+\mathbb Z+(1+b_1)+\mathbb Z+\cdots$. Its finite-block
starts are exactly the points without immediate predecessor. They
form an ordered copy of omega. Any isomorphism must preserve these
markers and their indices; an immediate successor at the $n$-th
marker records exactly that $b_n=1$. Hence isomorphic orders have
equal binary inputs.

Encode each order by its actual carrier and relation graph, then
send the input to its isomorphism class in the bounded code quotient.
The recovery theorem proves this map injective. Binary sequence
space has continuum cardinality, so the quotient has at least that
many members. The one/two-point restriction is sufficient for the
exercise's lower bound; it is a subfamily of the book's more general
natural-length ordered sums.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, relation codes in Exercise 4.2, p.44.
**Statement:** The internal relation graph of a strict linear order is a strict
linear order with the same comparisons. **Proof:** Apply exact graph membership
in each order axiom. **Formalization:** Connects predicate and set-relation descriptions. -/
theorem IsLinearOrderOn.relationGraph {r : V → V → Prop} {A : V}
    (h : IsLinearOrderOn r A) : IsLinearOrderOn (RelationHolds (relationGraph r A)) A where
  irrefl := fun hx hxx => h.irrefl hx (relationHolds_graph.mp hxx).2.2
  trans := fun hx hy hz hxy hyz => relationHolds_graph.mpr
    ⟨hx, hz, h.trans hx hy hz (relationHolds_graph.mp hxy).2.2 (relationHolds_graph.mp hyz).2.2⟩
  trichotomy := by
    intro x y hx hy
    rcases h.trichotomy hx hy with hxy | he | hyx
    · exact Or.inl (relationHolds_graph.mpr ⟨hx, hy, hxy⟩)
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (relationHolds_graph.mpr ⟨hy, hx, hyx⟩))

/-- **Source:** Jech, Chapter 4, bounded countable-order codes, Exercise 4.2,
p.44. **Definition:** A code consists of a countable ambient subset and an
actual strict linear-order relation on that subset.
**Rationale:** A fixed power-product bound makes the code family a set.
**Formalization:** Carrier and relation are the two coordinates of each code. -/
noncomputable def countableLinearOrderCodes : V :=
  sep (prod (power countableOrderAmbient) (power (prod countableOrderAmbient countableOrderAmbient)))
    (fun c => CountableSet (pairFirst c) ∧ IsRelationOn (pairSecond c) (pairFirst c) ∧
      IsLinearOrderOn (RelationHolds (pairSecond c)) (pairFirst c))

/-- **Source:** Jech, Chapter 4, the constructed order codes, Exercise 4.2, p.44.
**Definition:** Pair the finite-block/integer carrier with its exact order graph.
**Rationale:** Supplies a bounded internal representative for its isomorphism type.
**Formalization:** Both components are already constructed sets. -/
noncomputable def countableOrderStructure (b : V) : V :=
  kpair (countableOrderCarrier b) (relationGraph CountableOrderLT (countableOrderCarrier b))

/-- **Source:** Jech, Chapter 4, code-family membership, Exercise 4.2, p.44.
**Statement:** Every constructed ordered sum belongs to the countable linear-order
code family. **Proof:** Its carrier is countable and bounded by the ambient
product, and its relation graph inherits the verified linear order.
**Formalization:** Checks both power-set bounds as well as the mathematical predicate. -/
theorem countableOrderStructure_mem (b : V) :
    countableOrderStructure b ∈ˢ countableLinearOrderCodes := by
  apply mem_sep.mpr
  constructor
  · apply kpair_mem_prod.mpr
    refine ⟨mem_power.mpr sep_subset, mem_power.mpr ?_⟩
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp
      (relationGraph_isRelationOn CountableOrderLT (countableOrderCarrier b) p hp)
    exact kpair_mem_prod.mpr ⟨(mem_sep.mp hx).1, (mem_sep.mp hy).1⟩
  · simp only [countableOrderStructure, pairFirst_kpair, pairSecond_kpair]
    exact ⟨countableOrder_countable b, relationGraph_isRelationOn _ _,
      IsLinearOrderOn.relationGraph (countableOrder_linearOrder b)⟩

/-- **Source:** Jech, Chapter 4, comparison of order codes, Exercise 4.2, p.44.
**Definition:** Two codes are equivalent when their decoded orders have an
internal order isomorphism. **Rationale:** This is precisely the classification
relation requested by the exercise. **Formalization:** The isomorphism witness is a set graph. -/
def CountableOrderCodeIsomorphic (a b : V) : Prop :=
  OrderIsomorphic (RelationHolds (pairSecond a)) (RelationHolds (pairSecond b))
    (pairFirst a) (pairFirst b)

/-- **Source:** Jech, Chapter 4, internal isomorphism relation, Exercise 4.2,
p.44. **Definition:** The bounded relation graph of code isomorphism.
**Rationale:** Allows the existing set-coded quotient construction to apply.
**Formalization:** Its relation carrier is the square of the actual code family. -/
noncomputable def countableOrderIsoRelation : V :=
  relationGraph CountableOrderCodeIsomorphic countableLinearOrderCodes

/-- **Source:** Jech, Chapter 4, order-isomorphism classes in Exercise 4.2,
p.44. **Statement:** Code isomorphism is an equivalence relation on the code family.
**Proof:** Identity, inverse, and composition of internal order isomorphisms
give the three equivalence laws.
**Formalization:** Verifies the exact relation required by the quotient API. -/
theorem countableOrderIsoRelation_equivalence :
    IsEquivalenceOn (countableOrderIsoRelation : V) countableLinearOrderCodes := by
  refine ⟨relationGraph_isRelationOn _ _, ?_, ?_, ?_⟩
  · intro a ha
    exact relationHolds_graph.mpr ⟨ha, ha, OrderIsomorphic.refl _ _⟩
  · intro a b ha hb hab
    exact relationHolds_graph.mpr ⟨hb, ha, (relationHolds_graph.mp hab).2.2.symm⟩
  · intro a b c ha _ hc hab hbc
    exact relationHolds_graph.mpr ⟨ha, hc,
      (relationHolds_graph.mp hab).2.2.trans (relationHolds_graph.mp hbc).2.2⟩

/-- **Source:** Jech, Chapter 4, a set of countable order types, Exercise 4.2,
p.44. **Definition:** The quotient of bounded countable linear-order codes by
isomorphism. **Rationale:** Counts types rather than different presentations of
the same order. **Formalization:** An actual set of equivalence classes, without a representative selector. -/
noncomputable def countableLinearOrderTypes : V :=
  quotient countableOrderIsoRelation countableLinearOrderCodes

/-- **Source:** Jech, Chapter 4, binary family of order types, Exercise 4.2,
p.44. **Definition:** The class of the ordered sum determined by a binary input.
**Rationale:** This assignment will realize the continuum lower bound.
**Formalization:** Each output is an internal subset of the code family. -/
noncomputable def countableOrderType (b : V) : V :=
  equivClass countableOrderIsoRelation countableLinearOrderCodes (countableOrderStructure b)

/-- **Source:** Jech, Chapter 4, type-carrier membership, Exercise 4.2, p.44.
**Statement:** Each constructed class belongs to the bounded type quotient.
**Proof:** Its constructed structure is a code-family member.
**Formalization:** Supplies the codomain proof for the eventual injection graph. -/
theorem countableOrderType_mem (b : V) : countableOrderType b ∈ˢ countableLinearOrderTypes :=
  mem_quotient.mpr ⟨countableOrderStructure b, countableOrderStructure_mem b, rfl⟩

/-- **Source:** Jech, Chapter 4, recovery from coded order isomorphisms, p.44.
**Statement:** An isomorphism between the set-relation codes of two constructed
orders is also an isomorphism between their original comparison predicates.
**Proof:** Exact relation-graph membership removes the redundant carrier clauses.
**Formalization:** Prevents changing the mathematical order when passing to bounded codes. -/
theorem countableOrderStructure_isomorphic {b c : V}
    (h : CountableOrderCodeIsomorphic (countableOrderStructure b) (countableOrderStructure c)) :
    OrderIsomorphic CountableOrderLT CountableOrderLT
      (countableOrderCarrier b) (countableOrderCarrier c) := by
  obtain ⟨f, hf⟩ := h
  simp only [countableOrderStructure, pairFirst_kpair, pairSecond_kpair] at hf
  refine ⟨f, hf.1, ?_⟩
  intro x hx y hy
  constructor
  · intro hxy
    exact (relationHolds_graph.mp ((hf.2 x hx y hy).mp
      (relationHolds_graph.mpr ⟨hx, hy, hxy⟩))).2.2
  · intro hxy
    exact (relationHolds_graph.mp ((hf.2 x hx y hy).mpr
      (relationHolds_graph.mpr ⟨function_value_mem hf.1.1 hx,
        function_value_mem hf.1.1 hy, hxy⟩))).2.2

/-- **Source:** Jech, Chapter 4, distinct type classes in Exercise 4.2, p.44.
**Statement:** The type assignment is injective on binary sequence space.
**Proof:** Equal classes give isomorphic coded orders; decode their relation
and apply the marker/digit recovery theorem.
**Formalization:** Equality is equality of actual internal equivalence classes. -/
theorem countableOrderType_injective {b c : V}
    (hb : b ∈ˢ cantorSpace) (hc : c ∈ˢ cantorSpace)
    (he : countableOrderType b = countableOrderType c) : b = c := by
  have hrel := (equivClass_eq_iff countableOrderIsoRelation_equivalence
    (countableOrderStructure_mem b) (countableOrderStructure_mem c)).mp he
  exact countableOrder_isomorphic_injective hb hc
    (countableOrderStructure_isomorphic (relationHolds_graph.mp hrel).2.2)

/-- **Source:** Jech, Chapter 4, Exercise 4.2, p.44.
**Statement:** There are at least continuum many isomorphism types of countable
linear orders, represented in the actual bounded type quotient.
**Proof:** The graph sending each binary sequence to its order type is injective;
compose with the real/binary-sequence cardinal equivalence.
**Formalization:** Produces an internal injection and assumes neither CH nor Choice. -/
theorem exercise_4_2 : CardinalLE (realSet : V) countableLinearOrderTypes := by
  have hbin : CardinalLE (cantorSpace : V) countableLinearOrderTypes :=
    ⟨graph cantorSpace countableOrderType,
      graph_isInjectionFrom (fun b _ => countableOrderType_mem b)
        (fun _ _ hb hc he => countableOrderType_injective hb hc he)⟩
  exact (show EquinumerousSets (realSet : V) cantorSpace from
    real_equinumerous_binary_sequences).cardinalLE.trans hbin

end Jech.Chapter04
