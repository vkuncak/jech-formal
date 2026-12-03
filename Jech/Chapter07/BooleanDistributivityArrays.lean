import Jech.Chapter07.BooleanDistributivityConverse

/-!
# The exact array form of the distributive law

## Keeping the source's row labels

Equation (7.28) uses a set $I_i$ of labels for the entries
in row $i$, and a Boolean value $u_{i,j}$ for every
$j\in I_i$. Repeated Boolean values may carry different
labels. To retain this information, the family of label sets
is an actual graph $J$ with domain $I$, and the array $U$
is an actual function on the tagged sum
$\{(i,j):i\in I,\ j\in J(i)\}$ into the Boolean carrier.

An index branch is an actual function $f$ with
$f(i)\in J(i)$. Its value branch is the graph
$i\mapsto U(i,f(i))$. Thus the exact right side of (7.28)
is the sum of the products of these value-branch ranges.
The left side takes the sum of the image values in each row
and then their product.

## Why value rows and labelled rows give the same law

Every index branch yields a branch through the value rows.
Conversely, with the explicit Axiom of Choice, a value branch
can be lifted to an index branch by selecting, for each row,
a label having the prescribed value. The selection is bounded
by the union of the label sets and yields a genuine internal
graph. Therefore the two constructions have exactly the same
family of branch products.

The labelled-array law and the value-row law are equivalent.
For one direction use the lifting argument. For the other,
regard each value row as its own label set and let the array
value at $(i,x)$ be $x$. Its row-value family is exactly the
original family. This proves that the formulation used in
Lemma 7.16 fully covers the source's equation, rather than
merely a condition on rows whose values happen to be distinct.

<details class="proof" markdown="1">
<summary>Proof of the exact array bridge</summary>

Evaluate the array on a tagged pair to form each value row.
Given an index branch, its evaluated graph has one value in
each such row. Given a value branch $g$, the fibre of suitable
labels at index $i$ consists of those $j\in J(i)$ with
$U(i,j)=g(i)$. Value-row membership proves that each fibre
is nonempty. Bounded internal selection supplies an index
branch, and function extensionality identifies its value graph
with $g$. Hence both families of branch products are equal.

For the converse specialization, take the second-coordinate
function on the actual tagged sum of the original rows.
Evaluation at $(i,x)$ returns $x$, so each row image is the
original row. Internal function extensionality identifies the
two row-family graphs. Substituting the equal row and branch
families proves the equivalence of distributivity predicates.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, the doubly indexed array in (7.28), p.85.
**Definition:** An actual family of label sets with exact index domain,
and an actual Boolean-valued function on its tagged sum.
**Rationale:** Retains arbitrary row index sets and repeated entry values.
**Formalization:** Both graphs and the tagged domain are internal sets. -/
def IsBooleanArray (_hB : IsBooleanAlgebraOn B zero one join meet neg) (I J U : V) : Prop :=
  IsFunction J ∧ dom J = I ∧ IsFunctionFrom U (indexedSum I J) B

/-- **Source:** Jech, Chapter 7, the row values in (7.28), p.85.
**Definition:** The actual graph assigning to each row its array-value image.
**Rationale:** Passes from labelled entries to the Boolean sets used for row sums.
**Formalization:** The row image may identify equal values without losing its actual carrier. -/
noncomputable def booleanArrayRows
    (_hB : IsBooleanAlgebraOn B zero one join meet neg) (I J U : V) : V :=
  graph I (fun i => image (fun j => value U (kpair i j)) (value J i))

/-- **Source:** Jech, Chapter 7, evaluation of an array-value row, p.85.
**Statement:** The row-family graph evaluates to the exact array-value image at each index.
**Proof:** Evaluate its defining graph.
**Formalization:** The row index membership is explicit. -/
theorem booleanArrayRows_value {I J U i : V} (hi : i ∈ˢ I) :
    value (booleanArrayRows hB I J U) i = image (fun j => value U (kpair i j)) (value J i) :=
  value_graph_on _ _ hi

/-- **Source:** Jech, Chapter 7, carrier bounds of the array-value rows, p.85.
**Statement:** A typed Boolean array gives a genuine row-family graph into the power set of B.
**Proof:** Every tagged row-label pair lies in the array function's domain.
**Formalization:** Verifies all actual row carrier bounds. -/
theorem IsBooleanArray.rows_typed {I J U : V} (hU : IsBooleanArray hB I J U) :
    IsFunctionFrom (booleanArrayRows hB I J U) I (power B) := by
  apply graph_isFunctionFrom
  intro i hi
  apply mem_power.mpr
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
  exact function_value_mem hU.2.2 (kpair_mem_indexedSum.mpr ⟨hi, hj⟩)

/-- **Source:** Jech, Chapter 7, the selected values along a branch in (7.28), p.85.
**Definition:** The actual graph of array values selected by the supplied index branch.
**Rationale:** Its range is the family whose product contributes one right-side summand.
**Formalization:** Keeps the entire index domain, including an empty one. -/
noncomputable def booleanArrayValueGraph (I U f : V) : V :=
  graph I (fun i => value U (kpair i (value f i)))

/-- **Source:** Jech, Chapter 7, index branches yield value branches, p.85.
**Statement:** Every actual branch through the label sets gives a branch through the value rows.
**Proof:** Its selected label witnesses membership in the corresponding row-value image.
**Formalization:** Requires no Choice because the label branch is supplied. -/
theorem booleanArrayValueGraph_choice {I J U f : V} (hf : f ∈ˢ indexedProduct I J) :
    booleanArrayValueGraph I U f ∈ˢ indexedProduct I (booleanArrayRows hB I J U) := by
  apply graph_mem_indexedProduct
  intro i hi
  rw [booleanArrayRows_value hi]
  exact mem_image.mpr ⟨value f i, (mem_indexedProduct.mp hf).2.2 i hi, rfl⟩

/-- **Source:** Jech, Chapter 7, lifting value choices to row labels in (7.28), p.85.
**Statement:** Under AC every actual value branch is the value graph of some actual index branch.
**Proof:** Select a label from each nonempty fibre realizing the prescribed value and compare the two graphs pointwise.
**Formalization:** The selection is bounded by the actual indexed union of label sets.
**Axiom note:** AC is explicit for these simultaneous preimage choices. -/
theorem booleanArrayValueGraph_lift (hAC : AxiomOfChoice V) {I J U g : V}
    (hg : g ∈ˢ indexedProduct I (booleanArrayRows hB I J U)) :
    ∃ f, f ∈ˢ indexedProduct I J ∧ booleanArrayValueGraph I U f = g := by
  have hgg := mem_indexedProduct.mp hg
  obtain ⟨f, hf, hvals⟩ := hAC.select I (indexedUnion I J)
    (fun i j => j ∈ˢ value J i ∧ value U (kpair i j) = value g i) (by
      intro i hi
      have hv := hgg.2.2 i hi
      rw [booleanArrayRows_value hi] at hv
      obtain ⟨j, hj, he⟩ := mem_image.mp hv
      exact ⟨j, mem_indexedUnion.mpr ⟨i, hi, hj⟩, hj, he.symm⟩)
  refine ⟨f, mem_indexedProduct.mpr ⟨hf.1, hf.2.1, fun i hi => (hvals i hi).1⟩, ?_⟩
  apply function_ext (graph_isFunction I _) hgg.1
  · exact (dom_graph I _).trans hgg.2.1.symm
  · intro i hi
    have hiI : i ∈ˢ I := (dom_graph I _ ) ▸ hi
    change value (graph I (fun i => value U (kpair i (value f i)))) i = value g i
    rw [value_graph_on _ _ hiI]
    exact (hvals i hiI).2

/-- **Source:** Jech, Chapter 7, right-side summand family in the exact array law (7.28), p.85.
**Definition:** Products of the actual value-branch ranges, indexed by all actual label choice graphs.
**Rationale:** Retains the source's product of row index sets exactly.
**Formalization:** An internal image family; empty products and absent branches use the established conventions. -/
noncomputable def booleanArrayBranchProducts
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (I J U : V) : V :=
  image (fun f => booleanProduct hB (ran (booleanArrayValueGraph I U f))) (indexedProduct I J)

/-- **Source:** Jech, Chapter 7, equivalence of labelled and value-row summands in (7.28), p.85.
**Statement:** Under AC the two actual branch-product families are equal.
**Proof:** A label branch gives a value branch; conversely lift each value branch through its nonempty label fibres.
**Formalization:** Equality concerns actual internal sets of products, not merely an abstract reindexing.
**Axiom note:** Only the lifting direction uses the explicit AC premise. -/
theorem booleanArrayBranchProducts_eq (hAC : AxiomOfChoice V) (I J U : V) :
    booleanBranchProducts hB I (booleanArrayRows hB I J U) = booleanArrayBranchProducts hB I J U := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hx
    obtain ⟨f, hf, he⟩ := booleanArrayValueGraph_lift hAC hg
    exact mem_image.mpr ⟨f, hf, by rw [he]⟩
  · intro hx
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨booleanArrayValueGraph I U f, booleanArrayValueGraph_choice hf, rfl⟩

/-- **Source:** Jech, Chapter 7, equation (7.28) with arbitrary row index sets, p.85.
**Definition:** The full labelled-array distributive identity for every typed actual array.
**Rationale:** States exactly the source form before passing to row-value sets.
**Formalization:** The right side ranges over indexedProduct of the original label family. -/
def IsArrayDistributiveBooleanAlgebra
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (I : V) : Prop :=
  ∀ J U, IsBooleanArray hB I J U →
    booleanProductOfSums hB I (booleanArrayRows hB I J U) =
      booleanSum hB (booleanArrayBranchProducts hB I J U)

/-- **Source:** Jech, Chapter 7, the exact array law (7.28), p.85.
**Statement:** Value-row distributivity implies the full source array law under AC.
**Proof:** Apply the row law to the typed value-row graph and replace its branch family by the equal labelled branch family.
**Formalization:** Preserves the original arbitrary label sets and their actual choice graphs. -/
theorem IsKappaDistributiveBooleanAlgebra.array_distributive (hAC : AxiomOfChoice V)
    {I : V} (hd : IsKappaDistributiveBooleanAlgebra hB I) :
    IsArrayDistributiveBooleanAlgebra hB I := by
  intro J U hU
  have hh := hd (booleanArrayRows hB I J U) hU.rows_typed
  simpa only [booleanSumOfProducts, booleanArrayBranchProducts_eq hAC] using hh

/-- **Source:** Jech, Chapter 7, recovering row families from indexed arrays, p.85.
**Statement:** For the second-coordinate array on the tagged row sum, the graph of value rows is exactly the original family.
**Proof:** Evaluation at a tagged pair returns the row entry; extensionality identifies each row and then the two family graphs.
**Formalization:** Provides the concrete inverse specialization of the labelled-array bridge. -/
theorem booleanArrayRows_secondProjection {I F : V} (hF : IsFunctionFrom F I (power B)) :
    booleanArrayRows hB I F (graph (indexedSum I F) pairSecond) = F := by
  have hU : IsBooleanArray hB I F (graph (indexedSum I F) pairSecond) := by
    refine ⟨hF.1, hF.2.1, graph_isFunctionFrom ?_⟩
    intro p hp
    obtain ⟨i, hi, x, hx, rfl⟩ := mem_indexedSum.mp hp
    rw [pairSecond_kpair]
    exact booleanRow_subset hF hi x hx
  apply function_ext hU.rows_typed.1 hF.1
  · exact hU.rows_typed.2.1.trans hF.2.1.symm
  · intro i hi
    have hiI := hU.rows_typed.2.1 ▸ hi
    rw [booleanArrayRows_value hiI]
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨j, hj, he⟩ := mem_image.mp hx
      rw [value_graph_on _ _ (kpair_mem_indexedSum.mpr ⟨hiI, hj⟩), pairSecond_kpair] at he
      exact he.symm ▸ hj
    · intro hx
      refine mem_image.mpr ⟨x, hx, ?_⟩
      rw [value_graph_on _ _ (kpair_mem_indexedSum.mpr ⟨hiI, hx⟩), pairSecond_kpair]

/-- **Source:** Jech, Chapter 7, exact coverage of equation (7.28), p.85.
**Statement:** Under AC the internal value-row and arbitrary labelled-array distributivity predicates are equivalent.
**Proof:** Lift branches for one direction; for the other specialize to the second-coordinate array on each original row.
**Formalization:** Establishes an explicit equivalence rather than assuming a row reindexing principle. -/
theorem boolean_distributivity_array_iff (hAC : AxiomOfChoice V) (I : V) :
    IsKappaDistributiveBooleanAlgebra hB I ↔ IsArrayDistributiveBooleanAlgebra hB I := by
  constructor
  · exact IsKappaDistributiveBooleanAlgebra.array_distributive hAC
  · intro harray F hF
    let U := graph (indexedSum I F) pairSecond
    have hU : IsBooleanArray hB I F U := by
      refine ⟨hF.1, hF.2.1, graph_isFunctionFrom ?_⟩
      intro p hp
      obtain ⟨i, hi, x, hx, rfl⟩ := mem_indexedSum.mp hp
      rw [pairSecond_kpair]
      exact booleanRow_subset hF hi x hx
    have hh := harray F U hU
    rw [← booleanArrayBranchProducts_eq hAC I F U] at hh
    change booleanProductOfSums hB I (booleanArrayRows hB I F U) =
      booleanSumOfProducts hB I (booleanArrayRows hB I F U) at hh
    have he : booleanArrayRows hB I F U = F := booleanArrayRows_secondProjection hF
    simpa only [he] using hh

/-- **Source:** Jech, Chapter 7, Lemma 7.16 with the exact equation (7.28), pp.85–86.
**Statement:** Under AC and completeness, the full labelled-array law is equivalent
to open dense intersections and to common refining partitions.
**Proof:** Combine the explicit array/value-row equivalence with the proved three-way row theorem.
**Formalization:** Retains every original row label set and actual index-choice graph. -/
theorem lemma_7_16_array (hAC : AxiomOfChoice V) (hc : IsCompleteBooleanAlgebra hB) (I : V) :
    (IsArrayDistributiveBooleanAlgebra hB I ↔ HasBooleanDenseIntersections hB I) ∧
      (IsArrayDistributiveBooleanAlgebra hB I ↔ HasBooleanCommonRefinements hB I) := by
  have he := (boolean_distributivity_array_iff (hB := hB) hAC I).symm
  have hh := lemma_7_16 hAC hc I
  exact ⟨he.trans hh.1, (he.trans hh.1).trans hh.2⟩

end Jech.Chapter07
