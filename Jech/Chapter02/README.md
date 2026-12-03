# Chapter 2 — Ordinal Numbers

## Source and completion convention

The source is Thomas Jech, *Set Theory: The Third Millennium Edition, revised
and expanded*, Chapter 2, printed **pp.17–26**, corresponding to **one-based PDF
pages 26–35** in the supplied file. Chapter 3 starts on PDF page 36, printed p.27.
All ten Chapter 2 pages were rendered and visually inspected, in addition to
text extraction. This matters because extraction drops negation strokes and
confuses union, intersection, restriction, and exponent notation.

This is the complete source inventory for the chapter. Every mathematical
entry below now has a checked local result, including all fifteen exercises
and their subparts. The cumulative checkpoint receipt records the actual
compiler/audit run; the inventory records which source obligation each
result discharges.

Textbook sets, relations, functions, sequences, and ordinal witnesses must be
elements of the existing ConLeche `SetTheory V` universe. Predicate relations
and external assignments may organize proofs, but their correspondence with
set-coded objects must be explicit. Reuse Chapter 1 `TransitiveSet`, `omega`,
`vsucc`, `FiniteSet`, set-coded graphs, restriction, and Replacement bridges.

The generated reader follows the accepted convention: statements and
motivation remain visible; complete English proofs and exercise solutions
appear in closed `details.proof` panels; declaration metadata and Lean code
remain separately expandable. Every exercise needs a full visible statement.

## Exact source hierarchy

The book does not assign numbers to these section headings.

| Source heading | Printed pages | PDF pages |
| --- | --- | --- |
| Linear and Partial Ordering | 17–18 | 26–27 |
| Well-Ordering | 18–19 | 27–28 |
| Ordinal Numbers | 19–20 | 28–29 |
| Induction and Recursion | 21–22 | 30–31 |
| Ordinal Arithmetic | 23–24 | 32–33 |
| Well-Founded Relations | 25 | 34 |
| Exercises | 25–26 | 34–35 |
| Historical Notes | 26 | 35 |

There are **27 numbered main-text items**: twelve definitions, six lemmas,
three corollaries, and six theorems. Equations **(2.1)–(2.7)** have a separate
numbering sequence. Exercises **2.1–2.15** have another separate sequence;
Exercise 2.15 is *Well-Founded Recursion*, whereas Theorem 2.15 is *Transfinite
Recursion*.

## Main-text definitions and numbered results

In the mathematical descriptions below, `≤` means `<` or equality and
`⊆` permits equality, matching the book's use of `⊂`. All variables designated
ordinals carry explicit ordinal hypotheses in formal statements.

| Source item | Page / PDF | Required content and hypotheses | Status |
| --- | --- | --- | --- |
| Definition 2.1 | 17 / 26 | A strict partial order on a set `P` is irreflexive and transitive on `P`. A linear order additionally compares each pair by `<`, `=`, or `>`. Define the associated reflexive order. | Checked in `Orders.lean`: `IsStrictOrderOn`, `IsLinearOrderOn`, `OrderLE` |
| Definition 2.2 | 17 / 26 | For nonempty `X⊆P` and `a∈P`, define maximal, minimal, greatest, least, upper/lower bound, supremum, and infimum. Bounds need not belong to `X`; extrema do. | Checked in `Orders.lean`: extrema/bounds predicates and their elementary laws |
| Definition 2.3 | 18 / 27 | A well-order is a linear order on a set with a least element in every nonempty subset. | Checked in `Orders.lean`: `IsWellOrderOn` and the set-coded equivalence |
| Lemma 2.4 | 18 / 27 | If `W` is well-ordered and `f:W→W` is increasing, then `x≤f(x)` for every `x∈W`. Use the least counterexample, not an unstated global well-foundedness axiom. | Checked in `OrderIsomorphisms.lean`: `increasing_not_lt_self`, `increasing_ge_self` |
| Corollary 2.5 | 18 / 27 | Every order automorphism of a well-ordered set is the identity on that set. State equality of its set-coded graph with the identity graph, or prove graph equality from pointwise identity. | Checked in `OrderIsomorphisms.lean`: `order_automorphism_value`, `order_automorphism_eq_identity` |
| Corollary 2.6 | 18 / 27 | Between two fixed well-ordered sets there is at most one order isomorphism. Existence is a separate hypothesis. | Checked in `OrderIsomorphisms.lean`: `order_isomorphism_unique` |
| Lemma 2.7 | 18 / 27 | A well-ordered set cannot be order-isomorphic to the segment below one of its members. The segment is proper because the cutting point belongs to the carrier. | Checked in `OrderIsomorphisms.lean`: `not_isomorphic_initialSegment` |
| Theorem 2.8 | 18–19 / 27–28 | For two well-orders, exactly one holds: they are isomorphic; the first is isomorphic to a point-initial segment of the second; or conversely. Prove both exhaustive comparison and mutual exclusivity. | Checked in `WellOrderComparison.lean`: exhaustive `wellOrder_comparison` with all pairwise exclusions and set-coded wrapper |
| Definition 2.9 | 19 / 28 | Transitivity of `T`: every member is a subset of `T`. Prove equivalence with `⋃T⊆T` and with `T⊆P(T)`, reusing Chapter 1's predicate. | Checked in `Ordinals.lean`: `transitive_iff_union_subset`, `transitive_iff_subset_power`; reuses Chapter 1 `TransitiveSet` |
| Definition 2.10 | 19 / 28 | An ordinal is a transitive set well-ordered by membership. Define the class `Ord` and ordinal comparison `α<β ↔ α∈β`. Do not replace set-coded ordinals by a separate primitive ordinal universe. | Checked in `Ordinals.lean`: `IsOrdinal` and ordinal membership laws |
| Lemma 2.11(i) | 19 / 28 | The empty set is an ordinal. | Checked: `ordinal_empty` |
| Lemma 2.11(ii) | 19 / 28 | Every member of an ordinal is an ordinal. | Checked: `IsOrdinal.mem` |
| Lemma 2.11(iii) | 19 / 28 | If ordinals `α≠β` satisfy `α⊆β`, then `α∈β`. The inequality is essential; extraction loses its negation stroke. | Checked: `IsOrdinal.mem_of_subset_of_ne` |
| Lemma 2.11(iv) | 19 / 28 | Any two ordinals are comparable by inclusion. The proof uses their intersection and (iii), without assuming the conclusion. | Checked: `IsOrdinal.subset_total` |
| Theorem 2.12 | 20 / 29 | Every well-ordered set is isomorphic to exactly one ordinal. Include uniqueness of the ordinal and the set-coded isomorphism witness; class Replacement supplies the set image of initial-segment order types. | Checked in `OrderTypes.lean`: `wellOrder_unique_ordinal`, chosen type/map laws, and set-coded wrappers |
| Definition 2.13 | 20 / 29 | `ω` is the least nonzero limit ordinal; its elements are finite ordinals/natural numbers. A set is finite exactly when bijective with one of these naturals. Identify this `ω` and finiteness with the existing Chapter 1 objects. | Checked in `Limits.lean` and `Sequences.lean`: omega identification, `IsFiniteOrdinal`, `finiteSet_iff_bijection_to_natural`, `IsOrdinal.finiteSet_iff` |
| Theorem 2.14, Transfinite Induction | 21 / 30 | A class of ordinals containing0, closed under successors, and containing each nonzero limit whose predecessors all lie in the class, contains every ordinal. The premise that the class contains only ordinals distinguishes equality with `Ord` from mere containment. | Checked in `Limits.lean`: `ordinal_induction`, `transfinite_induction`, `transfinite_induction_class` |
| Theorem 2.15, Transfinite Recursion | 22 / 31 | For a total class operation `G` on sets, there exists a unique class function `F` on the ordinals satisfying `F(α)=G(F restricted to α)`. Each restricted graph must be a set. Establish the defining relation(2.6), totality, functionality, and uniqueness. | Checked in `Recursion.lean`: `transfinite_recursion_exists_unique`, compatible bounded graphs, and `ordinalRecursion_eq_iff` |
| Corollary 2.16 | 22 / 31 | Given a set `X`, ordinal `θ`, and an operation on all `X`-valued sequences of length less than `θ`, with outputs in `X`, there is a unique `X`-valued sequence of length `θ` satisfying the recursion equation. Include empty carriers/length0 and the exact domain of the operation. | Checked in `Recursion.lean`: `sequenceSpace` and `set_recursion_exists_unique` with the exact set-coded rule domain |
| Definition 2.17 | 22 / 31 | For nonzero limit `α` and a nondecreasing ordinal sequence of length `α`, its limit is the supremum of its range. A normal ordinal class function is strictly increasing and continuous at nonzero limits. | Checked in `Sequences.lean` and `NormalFunctions.lean`: sequence supremum, ordinal sequence limit, and `IsNormalOrdinalFunction` |
| Definition 2.18, Addition | 23 / 32 | Define set-coded ordinal addition by `α+0=α`, `α+(β+1)=(α+β)+1`, and the supremum rule at nonzero limits in the right argument. Prove existence, ordinal-valuedness, and uniqueness. | Checked in `Arithmetic.lean`: construction, ordinal-valuedness, all recursion clauses, and `ordinalAdd_unique` |
| Definition 2.19, Multiplication | 23 / 32 | Define `α·0=0`, `α·(β+1)=α·β+α`, and the nonzero-limit supremum rule. Strict increase in the right argument requires `α>0`. | Checked in `Arithmetic.lean`: construction, ordinal-valuedness, all recursion clauses, and `ordinalMul_unique` |
| Definition 2.20, Exponentiation | 23 / 32 | Define `α^0=1`, `α^(β+1)=α^β·α`, and the appropriate nonzero-limit rule. Handle base0 explicitly as explained below; normality requires `α>1`. | Checked in `Arithmetic.lean`: construction, ordinal-valuedness, exact zero-base convention, positive-base limit rule, and `ordinalPower_unique` |
| Lemma 2.21(i) | 23 / 32 | Associativity of ordinal addition for all three ordinal arguments. | Checked: `ordinalAdd_assoc` |
| Lemma 2.21(ii) | 23 / 32 | Associativity of ordinal multiplication for all three ordinal arguments. | Checked: `ordinalMul_assoc` |
| Definition 2.22 | 23 / 32 | The sum of two *disjoint* linear orders places every element of the first before every element of the second, preserving their internal orders. For arbitrary carriers, first provide disjoint tagged copies and their isomorphisms. | Checked in `GeometricOrders.lean`: exact disjoint sum, tagged copies, and the forget-tags isomorphism |
| Definition 2.23 | 24 / 33 | The product order on `A×B` compares the `B` coordinate first, then the `A` coordinate. This orientation is crucial for agreement with ordinal multiplication. | Checked in `GeometricOrders.lean`: `ReverseLex`, internal pair carrier, and linear/well-order proofs |
| Lemma 2.24 | 24 / 33 | Ordinal `α+β` and `α·β` realize the order types of the sum and product constructions, respectively. Addition uses disjoint copies when the original ordinals overlap. | Checked in `GeometricOrders.lean`: `ordinal_arithmetic_geometric`, explicit sum/product isomorphisms and order-type equalities |
| Lemma 2.25(i) | 24 / 33 | `β<γ` implies `α+β<α+γ`. | Checked: `ordinalAdd_strictMono` |
| Lemma 2.25(ii) | 24 / 33 | If `α<β`, exactly one ordinal `δ` satisfies `α+δ=β`; the order type of `[α,β)` is a witness. | Checked: `ordinalAdd_remainder` including uniqueness, also equality case |
| Lemma 2.25(iii) | 24 / 33 | If `α>0` and `β<γ`, then `α·β<α·γ`. | Checked: `ordinalMul_strictMono` with positive left factor |
| Lemma 2.25(iv) | 24 / 33 | For `α>0` and any `γ`, there are unique ordinals `β` and `ρ<α` with `γ=α·β+ρ`. Both quotient and remainder are unique; this is left division by `α`. | Checked: `ordinal_division` and `ordinal_division_unique` with exact remainder bound |
| Lemma 2.25(v) | 24 / 33 | If `α>1` and `β<γ`, then `α^β<α^γ`. | Checked: `ordinalPower_strictMono` for bases greater than one |
| Theorem 2.26, Cantor Normal Form | 24 / 33 | Every `α>0` has a unique finite expansion `ω^β₁·k₁+…+ω^βₙ·kₙ`, where `n≥1`, `α≥β₁>…>βₙ`, and each `kᵢ` is a nonzero finite ordinal. Specify the finite sequence/list representation and its set-code bridge. | Checked in `CantorNormalForm.lean` and `CantorNormalFormBridge.lean`: existence, uniqueness, leading-exponent bound, and `cantor_normal_form_set` with internal exponent/coefficient/partial-sum graphs and full encode/decode correspondence |
| Theorem 2.27 | 25 / 34 | Every well-founded relation `E` on a set `P` has a unique ordinal-valued rank function satisfying(2.7). The range is an ordinal, called the height. The relation need not be linear or transitive. | Checked in `WellFounded.lean` and `StageRanks.lean`: exact rank equation, unique internal rank graph, ordinal range, and full source-stage correspondence |

## Numbered equations and surrounding unnumbered obligations

| Locator | Page / PDF | Required assertion | Status |
| --- | --- | --- | --- |
| Definition 2.2 consequences | 17 / 26 | In a linearly ordered subset, maximal means greatest and minimal means least; least/greatest and suprema/infima are unique when they exist. | Checked in `Orders.lean`: uniqueness and linear-order extremum equivalences |
| Order-preserving maps | 17–18 / 26–27 | Define strict order preservation, increasing maps on linear orders, order isomorphisms as bijections preserving order in both directions, and automorphisms. Prove the preservation/reflection characterization used by the implementation. | Checked in `OrderIsomorphisms.lean`: mapping predicates and `isOrderIsomorphism_iff_preserves_both` |
| Initial segments | 18 / 27 | The segment of `W` cut at `u∈W` is `{x∈W:x<u}`. It inherits the well-order; it is proper; segments within segments agree with the corresponding original segment. | Checked in `Orders.lean`, `OrderIsomorphisms.lean`, `WellOrderComparison.lean`: inherited order, properness, nested segments, and restricted isomorphisms |
| Order type | 19 / 28 | Having the same order type means being order-isomorphic. The ordinal representative is supplied later by Theorem 2.12. | Checked in `OrderIsomorphisms.lean` and `OrderTypes.lean`: isomorphism and equality of unique ordinal representatives |
| Ordinal intersections | 19 / 28 | The intersection of two ordinals is an ordinal, as used in Lemma 2.11(iv). This must be proved before using ordinal comparability. | Checked: `IsOrdinal.inter` |
| Equation(2.1) | 20 / 29 | Membership strictly linearly orders the class of all ordinals. | Checked: `IsOrdinal.trichotomy`, `.not_mem_self`, `.mem_asymm` and transitivity |
| Equation(2.2) | 20 / 29 | An ordinal is exactly the class/set of smaller ordinals. | Checked: `IsOrdinal.mem_iff_predecessor`, `.initialSegment_eq` |
| Equation(2.3) | 20 / 29 | Every nonempty class `C` of ordinals has an intersection which is an ordinal, belongs to `C`, and is its infimum. Use one member as a set bound; do not presume `C` itself is a set. | Checked: `ordinal_class_least`, `ordinal_class_intersection` |
| Equation(2.4) | 20 / 29 | The union of a nonempty set of ordinals is an ordinal and its supremum. Also establish the separately adopted convention `sup ∅=0`. | Checked: `ordinal_union`, `subset_union_of_mem`, `union_subset_iff`; empty case included |
| Equation(2.5) | 20 / 29 | `α∪{α}` is an ordinal and the least ordinal strictly above `α`, equivalently the infimum of the class of larger ordinals. | Checked: `IsOrdinal.succ`, `.succ_subset_iff` |
| Properness of `Ord` | 20 / 29 | No set contains exactly all ordinals; a purported such set yields its supremum and a larger successor. | Checked: `ordinals_properClass` |
| Successors and limits | 20 / 29 | Define a successor ordinal and a limit ordinal. In this book0 is a limit. A non-successor ordinal equals the supremum/union of its predecessors. | Checked in `Limits.lean`: `IsLimitOrdinal`, union and successor-closure characterizations |
| Natural-number bridge | 20 / 29 | The least nonzero limit agrees with Chapter 1's least inductive set. Identify0,1,2,3 and the existing finite-set convention. | Checked in `Limits.lean` and `Sequences.lean`; reuses Chapter 1 numeral identities and proves the finite-set terminology bridge |
| Sequences | 21 / 30 | Infinite sequences have domain`ω`; finite sequences have a finite ordinal domain; transfinite sequences have an ordinal domain. Define range enumeration and concatenation `s⌢x=s∪{(α,x)}` for domain`α`; prove its domain is`α+1`, its values agree below`α`, and its new value is`x`. | Checked in `Sequences.lean`: finite/infinite/transfinite graph definitions, enumeration, append length and value equations |
| Class sequences | 21 / 30 | A sequence indexed by all ordinals is a class function. Its restrictions are set-coded functions; it is not asserted to be a set. | Checked in `Recursion.lean`: compatible bounded set graphs, class assignment, and the graph restriction equations |
| Equation(2.6) | 22 / 31 | Define the recursion graph: `F(α)=x` iff there is a recursively coherent sequence of length`α` and applying`G` to that sequence yields`x`. Uniqueness of coherent approximations precedes forming the global class function. | Checked in `Recursion.lean`: `ordinalRecursion_eq_iff` and uniqueness of bounded solutions |
| Normality of operations | 23 / 32 | Addition is normal in its right argument; multiplication is normal there for positive left factor; exponentiation is normal there for base greater than1. Handle the excluded constants separately. | Checked in `Arithmetic.lean`: all three normality wrappers with necessary base restrictions |
| Noncommutativity examples | 23 / 32 | `1+ω=ω≠ω+1` and `2·ω=ω≠ω·2=ω+ω`. Extraction loses both inequality strokes. | Checked in `ArithmeticExercises.lean`: `one_add_omega_lt_omega_add_one`, `two_mul_omega_lt_omega_mul_two` |
| Epsilon0 terminology | 24 / 33 | Ordinals can satisfy`ω^α=α`; the least such ordinal is called`ε₀`. The construction and minimality are Exercise 2.12. | Checked in `ArithmeticExercises.lean`: `epsilonSequence`, `epsilonZero`, `epsilonZero_fixed`, `epsilonZero_least` |
| Well-foundedness | 25 / 34 | Every nonempty subset of the carrier has an`E`-minimal element. Every well-order is well-founded. Do not assume a general well-founded relation is transitive. | Checked in `WellFounded.lean`: exact subset-minimality definition and well-order specialization |
| Equation(2.7) | 25 / 34 | `ρ(x)=sup{ρ(y)+1:y E x}`. Empty predecessor sets have supremum0. This formula determines rank uniquely. | Checked in `WellFounded.lean`: exact rank recurrence, ordinal-valuedness, and uniqueness |
| Rank construction in proof | 25 / 34 | Form increasing stages`P₀=∅`, `P_(α+1)={x∈P: every E-predecessor of x is in P_α}`, and unions at limits. Show eventual stabilization by Replacement, that the stable stage is all`P`, and that least entry stages give rank. A different proof needs an explicit correspondence to these claims. | Checked in `StageRanks.lean`: exact stage recurrence and uniqueness, eventual and least stabilization, minimal-complement argument, and least-entry characterization |
| Height properties | 25 / 34 | Rank is strictly increasing along`E`; its range is downward closed among ordinals and hence an ordinal. Identify the height with the first stabilization stage. | Checked in `WellFounded.lean` and `StageRanks.lean`: rank increase, transitive ordinal range, and equality with least stationary stage |

## Complete exercise register

Every exercise below has a visible statement and a folded solution, together
with checked Lean results. Hints are proof suggestions, not additional axioms.

| Exercise | Page / PDF | Full mathematical task | Dependencies / proof guidance | Status |
| --- | --- | --- | --- | --- |
| 2.1 | 25 / 34 | Order-isomorphism is an equivalence relation on the class of all partially ordered sets. | Identity, inverse, and composition of set-coded isomorphisms; class-level reflexivity/symmetry/transitivity without forming a set of all posets. | Checked in `OrderIsomorphisms.lean`: `OrderIsomorphic.refl`, `.symm`, `.trans` |
| 2.2 | 25 / 34 | An ordinal`α` is a limit iff every`β<α` satisfies`β+1<α`. | Include`α=0`; use the least-ordinal-above characterization of successor. | Checked in `Limits.lean`: `IsOrdinal.limit_iff_succ_closed` |
| 2.3 | 25 / 34 | If`X` is inductive, then the ordinal members`X∩Ord` form an inductive set. The intersection of all inductive sets is the least nonzero limit ordinal. | Bounded Separation for`X∩Ord`, ordinal successor, existing least-inductive-set API. | Checked in `Limits.lean`: `ordinal_members_inductive`, `limit_omega`, `omega_subset_nonzero_limit` |
| 2.4 | 26 / 35 | Working without Infinity, let`ω` be the least nonzero limit if one exists, and otherwise the class`Ord`. Prove equivalent: an inductive set exists; an infinite set exists; this class`ω` is a set. | The book suggests Replacement on all finite subsets of an infinite set for the difficult implication. See the weak-foundation caveat below. | Checked in `InfinityEquivalences.lean` over `FiniteFragment.lean`: `infinity_equivalences_without_infinity`, exact omega-class and finite-size bridges, and canonical corollary; full type/body dependency closure has no ConLeche constants |
| 2.5 | 26 / 35 | A well-ordered set admits no infinite sequence`a₀>a₁>a₂>…` indexed by the natural numbers. | Take the least element of the sequence's set range and its next term. | Checked in `WellFounded.lean`: `IsWellOrderOn.no_descending_sequence` |
| 2.6 | 26 / 35 | For every ordinal`α`, there is a limit ordinal`β>α`. | Iterate successor from`α` through`ω` and take the supremum; show strictness and absence of a largest term. | Checked in `NormalFunctions.lean`: `arbitrarily_large_limit_ordinals` |
| 2.7 | 26 / 35 | Every normal ordinal class function has arbitrarily large fixed points. | Start above a prescribed bound, iterate the normal function`ω` times, and use continuity; handle the case that the iteration stabilizes. | Checked in `NormalFunctions.lean`: `IsNormalOrdinalFunction.arbitrarily_large_fixed_points`; stationary case and leastness also proved |
| 2.8(i) | 26 / 35 | `α·(β+γ)=α·β+α·γ`. | Transfinite induction on`γ`; left distributivity, with the factor orientation preserved. | Checked in `Arithmetic.lean`: `ordinalMul_add` |
| 2.8(ii) | 26 / 35 | `α^(β+γ)=α^β·α^γ`. | Recursion, limit cases, and explicit zero-base conventions. | Checked: `ordinalPower_add` in `ArithmeticExercises.lean` |
| 2.8(iii) | 26 / 35 | `(α^β)^γ=α^(β·γ)`. | Recursion and the preceding law; include zero arguments. | Checked: `ordinalPower_power` in `ArithmeticExercises.lean` |
| 2.9(i) | 26 / 35 | Show`(ω+1)·2≠ω·2+1·2`. | The two normal forms are`ω·2+1` and`ω·2+2`. | Checked: `exercise_2_9_i` in `ArithmeticExercises.lean` |
| 2.9(ii) | 26 / 35 | Show`(ω·2)^2≠ω^2·2^2`. | The two normal forms are`ω^2·2` and`ω^2·4`. | Checked: `exercise_2_9_ii` in `ArithmeticExercises.lean` |
| 2.10 | 26 / 35 | If`α<β`, then`α+γ≤β+γ`, `α·γ≤β·γ`, and`α^γ≤β^γ`. | These are non-strict monotonicity statements in the left/base variable, unlike Lemma 2.25. | Checked: `ordinalPower_mono_base` and `exercise_2_10` in `ArithmeticExercises.lean` |
| 2.11 | 26 / 35 | Give examples with`α<β` but respectively equal right-addition values, equal right-multiplication values, and equal powers with common exponent. | Nontrivial witnesses: `(1,2,ω)` for addition and multiplication; `(2,3,ω)` for exponentiation. Verify each equality. | Checked: `exercise_2_11` with all three unequal-base examples |
| 2.12 | 26 / 35 | Set`α₀=ω`, `α_(n+1)=ω^(α_n)`, and`ε₀=sup_n α_n`. Prove`ε₀` is the least ordinal`ε` satisfying`ω^ε=ε`. | Normality gives the fixed point; induction bounds each finite approximation by any fixed point. | Checked: `epsilonZero_fixed` and `epsilonZero_least`, with the exact internal omega-indexed sequence |
| 2.13 | 26 / 35 | For a nonzero limit`γ`, the following are equivalent: no two ordinals below`γ` add to`γ`; `α+γ=γ` for every`α<γ`; `γ=ω^α` for some ordinal`α`. | The preceding sentence defines indecomposable only for nonzero limits. Preserve that hypothesis; under it the power exponent is automatically positive. Use Cantor normal form. | Checked in `CantorNormalForm.lean`: `indecomposable_iff_absorbs`, `absorbs_iff_omegaPower`, `indecomposable_iff_omegaPower`, and positive-exponent result |
| 2.14 | 26 / 35 | A well-founded relation`E` on`P` admits no natural-number-indexed sequence with`a_(n+1) E a_n` for all`n`. | Apply minimality to the range, or rank to produce a descending ordinal sequence. No transitivity assumption on`E`. | Checked in `WellFounded.lean`: `IsWellFoundedOn.no_descending_sequence` |
| 2.15, Well-Founded Recursion | 26 / 35 | Given a well-founded relation`E` on a set`P` and an operation`G`, construct a function`F` with`F(x)=G(x,F restricted to {y∈P:y E x})` for every`x∈P`. | Rank/height reduce to transfinite recursion. Specify that`G` is defined on every argument pair that occurs; uniqueness is a useful additional theorem, although the printed exercise requests existence. | Checked in `WellFounded.lean`: `wellFounded_recursion_exists_unique` with an internal graph and exact predecessor restrictions |

## Necessary corrections and formalization decisions

1. **Normality has base hypotheses.** The prose following Definition 2.20 says
   all three operations are normal in their second argument. As written, this
   includes the constant multiplication function with left factor0 and constant
   exponentiation with base1, so strict increase is false. The faithful corrected
   claims are normality of addition for all left arguments, multiplication for
   positive left factors, and exponentiation for bases greater than1. These are
   also the hypotheses stated later in Lemma 2.25.
2. **Exponentiation at base0 requires a separate convention.** With the standard
   conventions`0^0=1` and`0^β=0` for`β>0`, the unrestricted displayed supremum
   clause at a nonzero limit is false: the set of earlier powers contains1.
   Further, this sequence is not nondecreasing, so Definition 2.17's sequence-limit
   terminology does not apply. State the zero-base case explicitly and require a
   positive base in the ordinary supremum recursion clause. Do not silently
   formalize an inconsistent collection of claimed laws.
3. **Zero is a limit, but normal continuity is at nonzero limits.** The book
   includes0 among limit ordinals. Definition 2.17 defines sequence limits only at
   positive limit lengths, and normality must use that same restriction. Otherwise
   every normal function would be forced to take0 to0, contrary to ordinal
   addition by a nonzero left argument.
4. **Exercise 2.4 has a genuine weak-theory requirement.** The mandatory ConLeche
   interface already supplies the stronger empty/Infinity bootstrap. A proof that
   all three propositions hold in that interface does not prove their equivalence
   *without* Infinity. Either prove the implications over a carefully documented
   restricted view of the same set universe, or label the result semantic-only
   and leave the weak-fragment assertion pending. Do not introduce a replacement
   primitive set universe or claim conservativity.
5. **Class statements need bounded set witnesses.** The intersection of a
   nonempty ordinal class can be bounded by any one member. Global ordinal
   recursion is a class relation whose ordinal-length restrictions are sets.
   Neither the ordinal class nor a global recursion graph is asserted to be a set.
6. **Do not silently use Regularity to define ordinals.** The book requires the
   membership order to be a well-order as part of the definition. Proving every
   membership relation well-founded from the ambient Regularity field would
   obscure the elementary proofs and their intended dependency order. Additional
   reliance on Regularity must be explicit and audited.
7. **Proofs of existence must remain noncircular.** Construct comparison of
   well-orders before ordinal order types; construct ordinal order types before
   recursion-based arithmetic; establish positive-base monotonicity before using
   greatest exponents or quotients. A Lean library transport must prove the
   representation correspondence instead of assuming these conclusions.

## Implementation and reading order

The modules organize the checked development; their titles are explanatory
reading aids, not invented source section numbers.

1. `Orders.lean`: strict/linear/well-order predicates on a set carrier, extrema,
   restriction, initial segments, and set-coded relation correspondence.
2. `OrderIsomorphisms.lean`: set-coded increasing maps and order isomorphisms,
   Exercise 2.1, rigidity Lemma 2.4–Corollary 2.6, initial-segment obstruction2.7,
   and exact comparison Theorem 2.8.
3. `Ordinals.lean`: the existing transitivity predicate, ordinal definition,
   Lemma 2.11, equations(2.1)–(2.5), properness, successors, and limits.
4. `OrderTypes.lean`: initial-segment ordinal representatives, Replacement,
   Theorem 2.12, and isomorphism uniqueness.
5. `Induction.lean`: the natural-number identification, Theorem 2.14,
   Exercises2.2–2.6, and a separately scoped treatment of Exercise 2.4.
6. `Recursion.lean`: sequence graphs and concatenation, coherent partial
   recursions, Theorem 2.15, equation(2.6), and Corollary 2.16.
7. `Arithmetic.lean`: Definitions2.17–2.23, Lemmas2.21/2.24/2.25, geometric
   correspondence, monotonicity, and Exercises2.8–2.11.
8. `NormalFunctions.lean` and `CantorNormalForm.lean`: fixed points,
   epsilon0, Theorem 2.26, and Exercises2.7/2.12/2.13.
9. `WellFounded.lean`: rank/height Theorem 2.27, equation(2.7), and
   Exercises2.14–2.15.
10. `Chapter02.lean` and a chapter manifest: integrate the source, coverage
    register, human-readable narrative, independent declaration/axiom audit,
    and generated HTML. Publish a checkpoint only after the whole accumulated
    project compiles and the source scope is described accurately.

## Expository material

The introductory paragraph describes ordinal numbers and transfinite recursion
as the chapter's aims. The discussion of order types motivates why isomorphic
well-orders should have a canonical length. The historical note on p.26 credits
Cantor with the theory of well-orders and transfinite induction, and Zermelo
and von Neumann with identifying an ordinal with its predecessors. These are
expository entries rather than unproved Lean declarations.
