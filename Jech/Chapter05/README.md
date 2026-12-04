# Chapter 5 source inventory and completion boundary

**Source:** the supplied Third Millennium Edition, revised and expanded,
printed pp. 47–61, PDF pages 54–68. All fifteen pages were visually checked
against the extracted text. The chapter has **22 numbered results**,
**23 numbered equations**, and **29 exercises**. Subparts are separate
obligations; a partial proof does not complete its parent item.

**Current status: complete.** All numbered results **5.1–5.22**,
equations **(5.1)–(5.23)**, and all **29 exercises** now compile,
including every subpart. The Bernstein, Milner–Rado and finite-offset
constructions, the actual short-sum singularity bridge, and historical
narrative are included. The named vector-space basis application and
Tychonoff theorem now have actual constructions and proofs, including
arbitrary internal fields, independent-set extension, the least product
topology, non-Hausdorff factors, and empty boundaries. The algebraic-closure
application constructs internal quotient fields for adjoining a root, proves
existence by bounded maximal extension, and gives an internal isomorphism
over the base field. The real Hahn–Banach dominated
extension and norm-preserving corollary are now checked, including the actual
operator norm, the zero domain and spaces without completeness. The reader
and progress ledger retain this boundary.

## Polynomial graphs

The set-coded polynomial carrier consists of finite coefficient graphs on
ordinals in omega, with a nonzero last coefficient for each nonempty graph.
Padded coefficient equality gives graph equality. Multiplication by the
variable uses the ordinal successor to shift the graph and preserves its
normalized form. [Polynomial graph definitions](PolynomialGraphs.lean) ·
[Coefficient shift](PolynomialGraphShift.lean)

Fields are tuples of their carrier, constants, and operation graphs. The
polynomial arithmetic uses these graphs, and both convolution and Horner
evaluation use finite graph recursions. Division decreases the coefficient
domain in omega. It gives Bézout identities and an injection of a nonzero
polynomial's roots into its degree. [Field codes](FieldGraphs.lean) ·
[Polynomial division](PolynomialGraphDivision.lean) · [Root bound](PolynomialGraphRootBounds.lean)

Root adjunction forms an actual set of polynomial residue classes, gives
the base embedding and root, and proves the universal property and
algebraicity. The comparison with `InternalAdjoinRoot` is an isomorphism
graph preserving both the base field and the root. [Root quotient](FieldGraphAdjoinRoot.lean) ·
[Universal property](FieldGraphAdjoinEvaluation.lean) · [Comparison](FieldGraphAdjoinBridge.lean)

The existence and uniqueness arguments use the bounded set of extensions
and the set of partial embedding graphs, respectively. Their parameters
and witnesses are sets. The comparison theorems connect the polynomial
operations, evaluation, algebraicity, and closedness to the typed API.
[Existence](FieldGraphAlgebraicClosureExistence.lean) ·
[Uniqueness](FieldGraphAlgebraicClosureUniqueness.lean) · [Algebraicity comparison](FieldGraphAlgebraicityBridge.lean)

## Source hierarchy

| Heading | Printed pages | PDF pages |
| --- | --- | --- |
| The Axiom of Choice | 47–49 | 54–56 |
| Using the Axiom of Choice in Mathematics | 49–50 | 56–57 |
| The Countable Axiom of Choice | 50–51 | 57–58 |
| Cardinal Arithmetic | 51–52 | 58–59 |
| Infinite Sums and Products | 52–55 | 59–62 |
| The Continuum Function | 55–56 | 62–63 |
| Cardinal Exponentiation | 57–58 | 64–65 |
| The Singular Cardinal Hypothesis | 58–59 | 65–66 |
| Exercises | 59–61 | 66–68 |
| Historical Notes | 61 | 68 |

## Numbered results

The cardinal-arithmetic sections work with infinite cardinals unless
an assertion is explicitly extended to finite ones. The formal statements
must state the necessary infinitude hypotheses instead of relying on context.

| Item | Page | Obligation | Status |
| --- | --- | --- | --- |
| Theorem 5.1 | 48 | AC implies every set is well-orderable. Construct the source's fresh-element ordinal enumeration, prove stopping using Hartogs, and transport its ordinal order. Also prove the converse by well-ordering the union of a family. | Checked in `WellOrdering.lean`, including actual graphs and both implications |
| Lemma 5.2 | 49 | The cardinal of a family union is bounded by the cardinal of the family times the supremum of its member cardinals. Include empty/zero cases and explicit simultaneous enumeration choices. | Checked in `UnionBounds.lean`: bounded selected injections and exact cardinal product bound |
| Corollary 5.3 | 49 | Every infinite successor cardinal, in particular every aleph successor, is regular under AC. | Checked in `UnionBounds.lean`: `cardinalSuccessor_regular`, `aleph_succ_regular` |
| Theorem 5.4 | 49 | A nonempty partial order with an upper bound for every nonempty chain has a maximal element under AC. | Checked in `Zorn.lean`, including the strict/non-strict bound distinction and actual relation variant |
| Lemma 5.5(i) | 50–51 | Under DC, a linear order is a well-order iff no internal omega-indexed strictly descending sequence exists in its carrier. | Checked in `DependentChoice.lean` |
| Lemma 5.5(ii) | 51 | Under DC, an arbitrary relation is well-founded iff no internal omega-indexed descending sequence exists. The forward implication needs no DC. | Checked in `DependentChoice.lean` |
| Lemma 5.6 | 51 | For infinite lambda and 2 ≤ kappa ≤ lambda, kappa^lambda = 2^lambda, with the complete inequality chain (5.6). | Checked in `CardinalArithmetic.lean`, including the full squeeze |
| Lemma 5.7 | 51–52 | For infinite kappa = cardinal(A) and lambda ≤ kappa, the family of lambda-sized subsets of A has cardinal kappa^lambda; distinguish the lambda=0 case if this broader version is used. At minimum cover the source's infinite-cardinal context. | Checked in `CardinalArithmeticSubsets.lean`, infinite base and positive finite/infinite exponents; zero case stated separately |
| Lemma 5.8 | 52 | A sum of nonzero cardinals indexed by an infinite cardinal lambda equals lambda times the supremum of the factors. | Checked in `IndexedCardinalBounds.lean`: exact nonzero sum formula |
| Lemma 5.9 | 54 | A nondecreasing, nonzero sequence of cardinals indexed by infinite lambda has product equal to the supremum of its factors raised to lambda. Include the canonical pairing partition proof. | Checked in `IndexedCardinalBounds.lean`: actual canonical partition and full nondecreasing product formula |
| Theorem 5.10, König | 54 | If kappa_i < lambda_i for every index, the indexed sum of kappa_i is strictly below the indexed product of lambda_i. Prove the diagonal obstruction with actual maps; include the empty index case. | Checked in `Konig.lean`, including actual diagonal and empty index |
| Corollary 5.11 | 54 | kappa < 2^kappa for every cardinal, as a consequence of König. | Checked in `Konig.lean` |
| Corollary 5.12 | 54–55 | cf(2^(aleph_alpha)) > aleph_alpha. | Checked in `Konig.lean` |
| Corollary 5.13 | 55 | cf((aleph_alpha)^(aleph_beta)) > aleph_beta. | Checked in `Konig.lean` |
| Corollary 5.14 | 55 | kappa^(cf kappa) > kappa for every infinite cardinal, now deduced from König and indexed sums. | Checked in `Konig.lean` |
| Theorem 5.15(i)–(iii) | 55 | Under GCH, kappa^lambda is lambda^+ if kappa ≤ lambda; kappa^+ if cf kappa ≤ lambda < kappa; and kappa if lambda < cf kappa. Both cardinals are infinite. | Checked in `ContinuumFunction.lean` and `BoundedPowers.lean`: all three cases |
| Theorem 5.16(i)–(iii) | 56 | Continuum monotonicity; cf(2^kappa) > kappa; and for infinite limit kappa, 2^kappa = (2^(<kappa))^(cf kappa). | Checked in `ContinuumFunction.lean` and `ContinuumLimits.lean`: all three parts |
| Corollary 5.17 | 56 | At a singular cardinal, an eventually constant continuum function below it retains that constant value at the cardinal. | Checked in `ContinuumLimits.lean`: explicit eventual threshold and singular cofinality argument |
| Corollary 5.18(i)–(iii) | 56 | Express continuum by gimel: successor case; limit/eventually constant case 2^(<kappa) times gimel(kappa); and limit/not eventually constant case gimel(2^(<kappa)). | Checked in `ContinuumFunction.lean` and `ContinuumLimits.lean`: all three cases |
| Lemma 5.19 | 57 | For infinite limit kappa and lambda ≥ cf kappa, kappa^lambda equals the cf(kappa)-th power of the supremum of mu^lambda over smaller cardinals mu. | Checked in `CardinalExponentiation.lean`: actual cofinal-factor product comparison |
| Theorem 5.20(i),(ii),(iii)(a),(iii)(b) | 57 | Full inductive computation of kappa^lambda for infinite cardinals: small base; an earlier power already ≥ kappa; otherwise kappa or gimel(kappa) according to the cofinality comparison. | Checked in `CardinalExponentiation.lean`: all cases and boundary hypotheses |
| Corollary 5.21 | 58 | For infinite kappa,lambda, kappa^lambda is either 2^lambda, kappa, or gimel(mu) with cf(mu) ≤ lambda < mu. | Checked in `CardinalExponentiation.lean`: all three possible values and witness bounds |
| Theorem 5.22(i)(a–b),(ii)(a–c) | 59 | Under SCH, the two singular-continuum cases and all three exponentiation cases stated in the source. Preserve every inequality boundary. | Checked in `SingularCardinalHypothesis.lean`: both continuum cases and all three power cases |

## Numbered equations

| Equation | Page | Required mathematical content | Status |
| --- | --- | --- | --- |
| (5.1) | 47 | Exact choice-function domain and f(X) in X for every input set. | Checked in `ChoicePrinciple.lean` |
| (5.2) | 48 | A surjection A onto B gives an injection B into A under AC. | Checked in `Cardinality.lean`, reusing the explicit fibre-choice theorem |
| (5.3) | 48–49 | An omega-indexed family of countable sets has countable union; the at-most-countable form includes finite/empty members. | Checked in `CountableChoiceConsequences.lean` under CC alone, including finite/empty boundaries |
| (5.4) | 50 | Exact DC sequence equation a_(n+1) E a_n. | Checked in `DependentChoice.lean` |
| (5.5) | 51 | Exact descending-sequence criterion for well-foundedness under DC. | Checked in `DependentChoice.lean` |
| (5.6) | 51 | The squeeze 2^lambda ≤ kappa^lambda ≤ (2^kappa)^lambda = 2^(kappa·lambda) = 2^lambda. | Checked in `CardinalArithmetic.lean` |
| (5.7) | 51 | kappa ≤ kappa^lambda ≤ 2^kappa in the stated infinite-cardinal case lambda < kappa. | Checked in `CardinalArithmetic.lean` |
| (5.8) | 51 | kappa < kappa^lambda if lambda ≥ cf kappa, with infinite cardinals. | Checked in `CardinalArithmetic.lean` |
| (5.9) | 51 | Internal family [A]^lambda of subsets exactly equinumerous with lambda. | Checked in `CardinalArithmeticSubsets.lean` |
| (5.10) | 52 | kappa^(<lambda) as the supremum of smaller cardinal exponents for limit lambda, with the successor convention kappa^(<lambda^+) = kappa^lambda. | Checked in `CardinalArithmeticSubsets.lean` |
| (5.11) | 52 | Internal family P_kappa(A) of subsets of size below kappa, and its cardinal |A|^(<kappa) for infinite kappa ≤ |A|. | Checked in `CardinalArithmeticSmallSubsets.lean`: actual small-subset family and exact cardinal |
| (5.12) | 52 | Indexed cardinal sum as the cardinal of an actual disjoint union; prove independence of representatives. | Checked in `IndexedCardinals.lean` and `IndexedCardinalBounds.lean` |
| (5.13) | 52 | Exact nonzero infinite-sum formula of Lemma 5.8. | Checked in `IndexedCardinals.lean` and `IndexedCardinalBounds.lean` |
| (5.14) | 53 | Actual dependent product set of functions with the prescribed index domain and coordinate memberships; empty-index and empty-factor laws. | Checked in `IndexedCardinals.lean` and `IndexedCardinalBounds.lean` |
| (5.15) | 53 | Cardinal of the product, independent of equinumerous factor representatives under AC. | Checked in `IndexedCardinals.lean` and `IndexedCardinalBounds.lean` |
| (5.16) | 53 | Regrouping products over a disjoint partition of the index set, with actual encoding/decoding maps. | Checked in `IndexedCardinalLaws.lean`: exact partition regrouping |
| (5.17) | 53 | Indexed sum ≤ indexed product when all factors are at least two. | Checked in `IndexedCardinalComparison.lean`, including finite index boundaries |
| (5.18) | 54 | Partition an infinite cardinal lambda into lambda disjoint sets each of cardinal lambda using canonical pairing. | Checked in `IndexedCardinalBounds.lean`: actual disjoint cardinal-size columns |
| (5.19) | 56 | gimel(kappa) = kappa^(cf kappa), defined on infinite cardinals. | Checked in `ContinuumFunction.lean` |
| (5.20) | 56 | When the continuum is not eventually constant below limit kappa, cf(2^(<kappa)) = cf(kappa), and continuum equals gimel of this supremum. | Checked in `ContinuumLimits.lean`: exact cofinality and gimel equations |
| (5.21) | 56 | For regular infinite kappa, 2^kappa = kappa^(cf kappa). | Checked in `ContinuumFunction.lean` |
| (5.22) | 57 | Hausdorff formula (aleph_(alpha+1))^(aleph_beta) = (aleph_alpha)^(aleph_beta) · aleph_(alpha+1), for all ordinal alpha,beta. | Checked in `BoundedPowers.lean`: cardinal-successor and aleph forms |
| (5.23) | 58 | At an infinite strong limit kappa, 2^kappa = kappa^(cf kappa). | Checked in `StrongLimits.lean`: `strongLimit_continuum_eq_gimel` |

## Surrounding definitions and claims

| Obligation | Status |
| --- | --- |
| Singleton-valued families admit the specified union choice; finite nonempty-valued families admit finite-induction choice. | Checked in `ChoicePrinciple.lean` |
| Nonempty finite subsets of a linear order have least members; apply to finite real sets to obtain a canonical choice function. | Checked in `FiniteLeast.lean`, without a set-theoretic Choice premise |
| AC as an explicit principle and a separately named derivation through the existing foundational bridge. | Checked in `ChoicePrinciple.lean` |
| Every set has a unique cardinal representative; arbitrary cardinals compare under AC. | Checked in `Cardinality.lean` |
| The cardinal class is well-ordered in the bounded/class sense, not an internal set of all cardinals. | Checked in `EarlyChoiceConsequences.lean`: `cardinal_class_least` |
| Reals are well-orderable under AC, continuum is an aleph and at least aleph_1. | Checked in `EarlyChoiceConsequences.lean`, with explicit AC for well-orderability |
| Every infinite set has a countable subset under AC; finite and Dedekind finite coincide under AC. | Checked with the weaker CC hypothesis in `CountableSubsets.lean` |
| Union of aleph_alpha many sets of cardinal aleph_alpha has that cardinal. | Checked in `UnionBounds.lean` |
| Named Zorn applications: vector-space bases, algebraic closure up to base-field isomorphism, Hahn–Banach, compact products. Exact hypotheses and proof/bridge coverage must be explicit. | Vector-space bases: checked in the six finite-character/span/Hamel modules. Compact products: checked in the four subbasis/product/ultrafilter/Tychonoff modules. Hahn–Banach: the real dominated extension, actual operator norm and norm-preserving corollary are checked in the seven real-vector-space/functional modules. Algebraic closure: the internal one-root quotient and its universal property are in `InternalAdjoinRoot.lean`. Existence and base-preserving uniqueness are checked in `AlgebraicClosureExistence.lean` and `AlgebraicClosureUniqueness.lean`. |
| Countable Choice in omega-indexed and countable-family forms, including finite/empty boundary cases. | Checked in `CountableChoiceConsequences.lean` |
| Countable Choice implies countable-union theorem, real-line nondecomposition into countable sets, regularity of aleph_1, and closure of F_sigma under countable union. | Checked in `CountableChoiceConsequences.lean`, `CountableChoiceReals.lean`, and `CountableChoiceBorel.lean`, under CC alone |
| Internal DC definition and AC implies DC. | Checked in `DependentChoice.lean` |
| Constant indexed sums/products, exponent/product distribution, partition regrouping, and singularity characterized by a short sum of smaller cardinals. | Checked, including the actual short cardinal-valued indexed-sum characterization in `SingularCardinalSums.lean` |
| GCH and its beth/aleph equivalence; actual beth recursion and limit laws. | Checked in `ContinuumFunction.lean` and `Beths.lean` |
| Eventually constant continuum and power sequences, with quantified thresholds and cardinal domains. | Checked in `ContinuumLimits.lean` and `CardinalExponentiation.lean` |
| Strong limit and strong inaccessibility; weak/strong relation under GCH; arbitrarily large strong limits and their omega cofinality; power and small-union closure below an inaccessible. | Checked in `StrongLimits.lean`; inaccessible existence is not asserted |
| SCH definition, GCH implies SCH, lower-bound alternatives, and the exact conditional arithmetic theorem. | Checked in `SingularCardinalHypothesis.lean` |
| Independence and later consistency results mentioned by the source. | Explanatory scope boundaries, not local model constructions or new axioms |
| Historical attributions and transition to Regularity. | Included as original source-based exposition in `HistoricalNotes.lean` |

## Exercises

All exercise statements must appear visibly in the reader with separately
folded solutions. No exercise in this table is completed merely by exposing
a weaker helper statement.

| Exercise | Page | Complete obligation | Status |
| --- | --- | --- | --- |
| 5.1 | 59 | Construct a real set of continuum cardinality containing no nonempty perfect subset, with disjoint protected points throughout the perfect-set enumeration. | Checked in `SmallAvoidance.lean` and `Bernstein.lean`; both families of protected points are avoided, without assuming continuum regularity |
| 5.2 | 59 | The finite-subset family of every infinite set is equinumerous with that set under AC. | Checked in `EarlyChoiceConsequences.lean` |
| 5.3 | 59 | If all proper point-initial segments of a linear order have cardinal below kappa, the carrier has cardinal at most kappa. | Checked in `InitialSegmentBounds.lean`, including finite and zero cardinal boundaries |
| 5.4 | 59 | A well-order of A induces a linear order of P(A) by the least point of symmetric difference. | Checked in `PowerSetOrder.lean`, using the first symmetric-difference point |
| 5.5 | 59 | Derive AC from Zorn using the internal partial-choice-function poset and unions of chains. | Checked in `ZornConverse.lean` |
| 5.6 | 60 | Countable Choice implies every infinite set has a countable subset, using finite injective sequences and an actual countable selected family. | Checked in `CountableSubsets.lean` |
| 5.7 | 60 | Derive Countable Choice from DC via successive finite partial choices. | Checked in `DependentChoiceCountable.lean` |
| 5.8, Milner–Rado | 60 | For infinite cardinal kappa and ordinal alpha < kappa^+, give an actual omega-family covering alpha whose n-th subset has inherited order type at most the ordinal power kappa^n. Distinguish ordinal exponentiation from cardinal exponentiation. | Checked in `MilnerRado.lean`: actual omega-cover, ordinal-power bounds, and finite/zero extension |
| 5.9 | 60 | Disjoint indexed families with pairwise equinumerous factors have equinumerous unions under AC. | Checked in `IndexedCardinals.lean` |
| 5.10 | 60 | Indexed families with pairwise equinumerous factors have equinumerous dependent products under AC, including empty factors. | Checked in `IndexedCardinals.lean` |
| 5.11 | 60 | Product over 0<n<omega of the finite cardinal n equals continuum. | Checked in `CardinalArithmeticExercises.lean` |
| 5.12 | 60 | Product over n<omega of aleph_n equals (aleph_omega)^(aleph_0). | Checked in `CardinalArithmeticExercises.lean` |
| 5.13 | 60 | Product over alpha<omega+omega of aleph_alpha equals (aleph_(omega+omega))^(aleph_0). | Checked in `AlephProductExercises.lean` |
| 5.14(i)–(ii) | 60 | Under GCH, 2^(<kappa)=kappa for infinite kappa; kappa^(<kappa)=kappa for infinite regular kappa. | Checked in `AdvancedCardinalExercises.lean`: both assertions |
| 5.15 | 60 | If 2^(aleph_alpha)=aleph_(alpha+beta) for every ordinal alpha, then beta is finite; preserve ordinal addition in the argument. | Checked in `ContinuumShiftExercise.lean`: the least moving ordinal and singular plateau argument |
| 5.16 | 60 | Product over alpha<omega_1+omega of aleph_alpha equals (aleph_(omega_1+omega))^(aleph_1). | Checked in `AlephProductExercises.lean` |
| 5.17 | 60 | For infinite limit kappa and infinite lambda<cf(kappa), kappa^lambda equals the indexed sum of |alpha|^lambda over alpha<kappa. State the context needed to avoid exponent-zero failures. | Checked in `BoundedPowers.lean` |
| 5.18 | 60 | (aleph_omega)^(aleph_1)=(aleph_omega)^(aleph_0) · 2^(aleph_1). | Checked in `AlephPowerExercises.lean` |
| 5.19 | 60 | For alpha<omega_1, (aleph_alpha)^(aleph_1)=(aleph_alpha)^(aleph_0) · 2^(aleph_1). | Checked in `AlephPowerExercises.lean` |
| 5.20 | 60 | For alpha<omega_2, (aleph_alpha)^(aleph_2)=(aleph_alpha)^(aleph_1) · 2^(aleph_2). | Checked in `AlephPowerExercises.lean` |
| 5.21 | 60 | Regular limit kappa has kappa^(<kappa)=2^(<kappa); regular strong limit kappa has kappa^(<kappa)=kappa. | Checked in `AdvancedCardinalExercises.lean`: both assertions |
| 5.22 | 60 | Singular kappa that is not strong limit has kappa^(<kappa)=2^(<kappa)>kappa. | Checked in `AdvancedCardinalExercises.lean` |
| 5.23 | 61 | Singular strong limit kappa has 2^(<kappa)=kappa and kappa^(<kappa)=kappa^(cf kappa). | Checked in `AdvancedCardinalExercises.lean` |
| 5.24 | 61 | If continuum exceeds aleph_omega, then (aleph_omega)^(aleph_0)=continuum. | Checked in `AlephPowerExercises.lean` |
| 5.25 | 61 | If 2^(aleph_1)=aleph_2 and (aleph_omega)^(aleph_0)>aleph_(omega_1), then (aleph_(omega_1))^(aleph_1)=(aleph_omega)^(aleph_0). | Checked in `AlephPowerExercises.lean` |
| 5.26 | 61 | If continuum ≥ aleph_(omega_1), then gimel(aleph_omega)=continuum and gimel(aleph_(omega_1))=2^(aleph_1). | Checked in `AlephPowerExercises.lean`: both equalities |
| 5.27 | 61 | If 2^(aleph_1)=aleph_2, then (aleph_omega)^(aleph_0) differs from aleph_(omega_1). | Checked in `AlephPowerExercises.lean` |
| 5.28 | 61 | If singular kappa < gimel(lambda), lambda<kappa, and cf kappa ≤ cf lambda, then gimel(kappa) ≤ gimel(lambda). | Checked in `GimelExercises.lean` |
| 5.29 | 61 | If singular kappa satisfies 2^(cf kappa)<kappa≤lambda^(cf kappa) for some lambda<kappa, then gimel(kappa)=gimel(lambda_0) for the least such lambda_0. | Checked in `GimelExercises.lean`: actual least-base construction |

## Source clarifications retained in the development

1. Pairs of real **numbers** have a least member and admit canonical choice.
   The opening two-element-set discussion cannot be read as denying this;
   its parenthetical example concerns elements that may themselves be sets
   of reals. Independence is not proved by the formalization here.
2. Zermelo's first exhaustion stage requires a termination argument. The
   checked construction supplies the earlier Hartogs theorem as its bound.
3. The converse of Zermelo well-orders the **union** of the family.
4. The union/cardinality projection proof must address varying domains and
   empty sets; a map written on kappa times a supremum needs specified values
   at unused coordinates or a partial-domain construction.
5. Zorn's upper-bound hypothesis is non-strict. The checked proof stops
   when no strict extension exists and proves a non-strict upper bound maximal.
6. Lemma 5.5(i)'s final printed A refers to its carrier P.
7. Lemma 5.7 is not true for arbitrary finite kappa=lambda: for instance,
   a two-element set has one two-element subset but four self-maps.
8. Algebraic closure is unique **up to isomorphism over the base field**;
   the source's short list is not a literal equality assertion.
9. The sections after 5.6 continue the infinite-cardinal convention. In
   particular, the zero exponent breaks several abbreviated sum formulas.
10. In Exercise 5.1, each new protected point must avoid both earlier
    families to keep their final unions disjoint; the written hint is
    expanded accordingly. Every perfect set has continuum size by Chapter 4.
11. Milner–Rado's kappa^n is an **ordinal** power because it bounds order
    type; interpreting it as cardinal exponentiation loses the content.
12. Strong-limit terminology is restricted to infinite cardinals, retaining
    omega as the first example. No universe-chain shortcut supplies inaccessible
    cardinals or their existence.
13. The proof of 5.22(i) says “eventually constant” where the nonconstant
    branch is intended. The theorem statement is unchanged; the formal proof
    must use the correct branch and its strict cofinality consequence.
