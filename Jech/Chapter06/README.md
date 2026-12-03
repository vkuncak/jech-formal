# Chapter 6 source inventory and completion boundary

**Source:** the supplied Third Millennium Edition, revised and expanded,
printed pp. 63–71. All nine pages were visually inspected against the text
extraction. These are one-based PDF pages **69–77** in the supplied file;
the local inspection images are `tmp/chapter06_inventory/page-069.png`
through `page-077.png`. The chapter contains **15 numbered results or
definitions**, **14 numbered equations**, and **six exercises**. Every
numbered subpart is a separate obligation.

**Current status: complete within the semantic class interface described below.**
The eighteen modules compile with warnings treated as errors. They prove
all **15 numbered items**, all **14 numbered equations**, the surrounding
mathematical claims listed here, and all **six exercises**, with both
subparts of Exercise 6.6 separately accounted for. The final exercise batch
adds `RankOperations.lean`, `HierarchyNumbers.lean`,
`HierarchyCardinals.lean`, and `InaccessibleHierarchy.lean` to the fourteen
previously frozen modules. `FoundationalDiscussion.lean` supplies the BG
and history reader material with the metatheoretic boundary explicitly
stated; no formal conservativity or relative-consistency proof is claimed.

The final scoped dependency build succeeded, and the combined compiled
audit passed with zero universe paths outside the named bootstrap boundary.
The strict Chapter 6 reader check covers **199 public declarations**, all
seven exercise headings (counting 6.6(i) and 6.6(ii) separately), and all
**403 mathematical expressions** without loss or duplication. A release
checkpoint that contains only the earlier fourteen modules must retain its
earlier scope description; these completion counts apply to all eighteen.

Lean files remain the primary artifact. Class predicates and class assignments are
external semantic parameters on the stipulated ConLeche universe, while
every bounded class trace, predecessor collection, recursive history,
hierarchy stage, rank, and function graph is an actual set in that universe.

## Source hierarchy

| Heading | Printed pages | One-based PDF pages |
| --- | --- | --- |
| The Axiom of Regularity; transitive closure | 63–64 | 69–70 |
| The Cumulative Hierarchy of Sets | 64–65 | 70–71 |
| Membership Induction | 66–67 | 72–73 |
| Well-Founded Relations | 67–69 | 73–75 |
| The Bernays–Gödel Axiomatic Set Theory | 70 | 76 |
| Exercises | 70 | 76 |
| Historical Notes | 71 | 77 |

## Numbered results and definitions

| Item | Page | Exact obligation | Status |
| --- | --- | --- | --- |
| Lemma 6.1 | 63–64 | Construct a transitive superset of every set by the union of its finite iterated unions; prove this is the least transitive superset and the bounded interpretation of the intersection characterization. | Checked in `TransitiveClosure.lean` and `Regularity.lean` |
| Lemma 6.2 | 64 | Every nonempty class has a membership-minimal member. Reduce to Regularity on a separated subset of a transitive closure; do not assume a set containing the whole class. | Checked in `TransitiveClosure.lean` and `Regularity.lean` |
| Lemma 6.3 | 64 | Every set belongs to some cumulative-hierarchy stage. Include the Replacement bound on the least stages of its members and the actual stage construction. | Checked in the hierarchy, rank, and Scott/Collection modules |
| Theorem 6.4(i),(ii) | 66 | Membership induction on any transitive class, with the source's empty-set base and predecessor step. A stronger step-only form may be proved first, explaining that the displayed base is redundant. | Checked in `TransitiveClosure.lean` and `Regularity.lean` |
| Theorem 6.5 | 66 | Unique class assignment on a transitive class satisfying membership recursion, with every restricted history an internal function graph. Include compatibility of local set-domain solutions. | Checked in the membership-recursion, hereditary-class, class-isomorphism, and collapse modules |
| Corollary 6.6 | 66 | Unique hereditary subclass B of A satisfying x in B iff x in A and every member of x is in B. | Checked in the membership-recursion, hereditary-class, class-isomorphism, and collapse modules |
| Theorem 6.7 | 67 | A membership isomorphism between transitive classes is pointwise the identity and identifies the classes. | Checked in the membership-recursion, hereditary-class, class-isomorphism, and collapse modules |
| Definition 6.8(i),(ii) | 67 | Class well-foundedness comprises minimal members for nonempty internal subsets and actual set-sized predecessor extensions at every carrier point. Prove membership satisfies it on any class. | Checked in `ClassWellFounded.lean` and `ClassRecursion.lean` |
| Lemma 6.9 | 67 | Every nonempty subclass of a well-founded class relation has a minimal member. Construct its predecessor closure as a countable union of actual sets. | Checked in `ClassWellFounded.lean` and `ClassRecursion.lean` |
| Theorem 6.10(i),(ii) | 68 | Induction on a well-founded class relation, including the source's minimal-element base and predecessor step. | Checked in `ClassWellFounded.lean` and `ClassRecursion.lean` |
| Theorem 6.11 | 68 | Unique class recursion with rule depending on the current point and its set-coded predecessor history; no set-like hypothesis may be omitted. | Checked in `ClassWellFounded.lean` and `ClassRecursion.lean` |
| Example 6.12 | 68 | Ordinal-valued rank on a well-founded class relation, successor-supremum equation, strict increase along the relation, and range either an ordinal or all ordinals. | Checked in the hierarchy, rank, and Scott/Collection modules |
| Example 6.13 | 68 | Recursive collapse, transitive image class, and forward preservation of the relation. Injectivity is not claimed without extensionality. | Checked in the membership-recursion, hereditary-class, class-isomorphism, and collapse modules |
| Definition 6.14 | 68 | Extensionality of a relation means distinct carrier points have distinct predecessor sets; specialize to intersection with a class for membership. | Checked in the membership-recursion, hereditary-class, class-isomorphism, and collapse modules |
| Theorem 6.15(i) | 69 | A well-founded extensional class relation has a unique isomorphism to a unique transitive class. Prove collapse injectivity and both directions of relation preservation. | Checked in the membership-recursion, hereditary-class, class-isomorphism, and collapse modules |
| Theorem 6.15(ii) | 69 | Every extensional class under membership has a unique transitive collapse. | Checked in the membership-recursion, hereditary-class, class-isomorphism, and collapse modules |
| Theorem 6.15(iii) | 69 | In the membership specialization the collapse fixes every transitive subclass of the original carrier pointwise. | Checked in the membership-recursion, hereditary-class, class-isomorphism, and collapse modules |

## Numbered equations

| Equation | Page | Mathematical content | Status |
| --- | --- | --- | --- |
| (6.1) | 63 | TC(S) is the union of S_n for n in omega, with S_0=S and S_(n+1)=union S_n. | Checked in `TransitiveClosure.lean` and `Regularity.lean` |
| (6.2) | 64 | Every set occurs in the hierarchy; the displayed union over all ordinals is a class identity, never an internal universal set. | Checked in the hierarchy, rank, and Scott/Collection modules |
| (6.3) | 64 | rank(x) is the least ordinal alpha such that x is in V_(alpha+1). | Checked in the hierarchy, rank, and Scott/Collection modules |
| (6.4) | 65 | Scott's minimum-rank representative of a class is an actual set, nonempty precisely when the class is nonempty. | Checked in the hierarchy, rank, and Scott/Collection modules |
| (6.5) | 65 | Collection for an arbitrary semantic relation and a set domain, collecting at least one witness whenever a fibre is inhabited; also recover functional Replacement by bounded Separation. | Checked in the hierarchy, rank, and Scott/Collection modules |
| (6.6) | 66 | F(x)=G(F restricted to x), with the restriction a graph in V. | Checked in the membership-recursion, hereditary-class, class-isomorphism, and collapse modules |
| (6.7) | 66 | The hereditary fixed-class equation B={x in A : x is a subclass of B}. | Checked in the membership-recursion, hereditary-class, class-isomorphism, and collapse modules |
| (6.8) | 67 | The bidirectional membership-preservation condition on a class bijection. | Checked in the membership-recursion, hereditary-class, class-isomorphism, and collapse modules |
| (6.9)(i),(ii) | 67 | Both internal-set minimality and the set-like predecessor requirement. | Checked in `ClassWellFounded.lean` and `ClassRecursion.lean` |
| (6.10) | 68 | F(x)=G(x,F restricted to ext_E(x)), including exact graph domain. | Checked in `ClassWellFounded.lean` and `ClassRecursion.lean` |
| (6.11) | 68 | Different carrier elements have different extensions; the source uses inequality, which text extraction can lose. | Checked in the membership-recursion, hereditary-class, class-isomorphism, and collapse modules |
| (6.12) | 69 | pi(x) is the Replacement image of its predecessor set under pi. | Checked in the membership-recursion, hereditary-class, class-isomorphism, and collapse modules |
| (6.13) | 69 | For membership, pi(x) is the image of the separated set x intersected with P. | Checked in the membership-recursion, hereditary-class, class-isomorphism, and collapse modules |
| (6.14) | 69 | x E y iff pi(x) is a member of pi(y), after injectivity is proved. | Checked in the membership-recursion, hereditary-class, class-isomorphism, and collapse modules |

## Surrounding statements

| Obligation | Status |
| --- | --- |
| Exact Regularity statement; no internal descending omega membership sequence, self-membership, or finite membership cycle. | Checked in `TransitiveClosure.lean` and `Regularity.lean` |
| Hierarchy zero, successor/power, and limit/union equations; transitivity, monotonicity, and alpha subset V_alpha. | Checked in the hierarchy, rank, and Scott/Collection modules |
| V_alpha consists exactly of sets whose rank is below alpha; membership strictly raises rank; rank(alpha)=alpha. | Checked in the hierarchy, rank, and Scott/Collection modules |
| Scott representatives identify exactly equivalent elements; quotients of proper classes remain class predicates of actual representative sets. | Checked in the hierarchy, rank, and Scott/Collection modules |
| Class recursion with a history-only rule has the same value at equal predecessor extensions, hence at all minimal elements. | Checked in `ClassWellFounded.lean` and `ClassRecursion.lean` |
| Relative-consistency and ordinary-mathematics remarks about Regularity. | Expository context only; no metatheoretic consistency proof is claimed |

## Exercises

Every exercise must have a visible statement and a separately folded proof.

| Exercise | Exact obligation | Status |
| --- | --- | --- |
| 6.1 | rank(x)=sup{rank(z)+1 : z in x}. | Checked in the hierarchy, rank, and Scott/Collection modules |
| 6.2 | The cardinality of V_omega is aleph_0; the cardinality of V_(omega+alpha) is beth_alpha. Use ordinal addition in the subscript and explicit Choice wherever the chosen cardinality interface needs it. | Checked in `HierarchyCardinals.lean` |
| 6.3 | If kappa is inaccessible, the cardinality of V_kappa is kappa. Preserve the source's regular strong-limit hypotheses and the infinite boundary. | Checked in `InaccessibleHierarchy.lean` |
| 6.4 | If x and y have rank at most alpha, then their unordered pair, Kuratowski ordered pair, union x union y, union x, power x, and the function set from x into y all have rank below alpha+omega. | Checked, with sharper finite-successor bounds, in `RankOperations.lean` |
| 6.5 | The particular constructed sets Z, Q, and R lie in V_(omega+omega). Bound the actual internal encodings used in Chapters 1 and 4, rather than replacing them by equinumerous representatives. | Checked in `HierarchyNumbers.lean` for the existing tagged integers, reduced rational pairs, and Dedekind cuts |
| 6.6(i) | Corrected hereditary characterization: x in B iff x in A and TC(x) subset A; equivalently TC({x}) subset A. The printed statement needs the correction explained below. | Checked in the membership-recursion, hereditary-class, class-isomorphism, and collapse modules |
| 6.6(ii) | B is the largest transitive subclass of A. | Checked in the membership-recursion, hereditary-class, class-isomorphism, and collapse modules |

## Corrections and foundational boundaries

1. **Exercise 6.6(i) has a convention mismatch in the supplied text.**
   Printed p. 64 defines TC(x) as the least transitive *superset* of x;
   it need not contain x itself. Printed p. 70 nevertheless asserts
   x in B iff TC(x) subset A. Take A empty and x empty: TC(empty) is
   empty, while empty is not hereditarily in A. The correct assertion is
   x in A and TC(x) subset A, or TC({x}) subset A. We retain Jech's
   transitive-closure definition and correct the exercise explicitly.
2. **A class is not automatically a set.** A class predicate P has a
   bounded trace on each set, but ext_E(x) requires its own set-existence
   hypothesis. Definition 6.8(ii) is essential for the general recursion
   rule to receive an internal graph. No ambient collection of all sets
   or all ordinals is introduced.
3. **Substantive Regularity is now intentional.** Earlier development
   isolated inherited bootstrap dependencies. This chapter explicitly
   uses the existing `SetTheory.regularity` field; the compiled audit
   records those paths. The universe-chain firewall remains unchanged.
4. **Semantic schemas are not formal syntax.** External Lean predicates
   and assignments express the semantic versions of class constructions,
   Separation, Collection, and Replacement. This does not itself prove
   definability, schema conservativity, or a first-order metatheorem.
5. **Induction bases.** The source's predecessor steps already cover
   points with no predecessors. We may prove the stronger step-only
   induction form and expose the source's displayed hypotheses as a
   corollary, without changing the mathematical conclusion.
6. **Cardinal calculations and large-cardinal premises.** Exercises 6.2
   and 6.3 consume an explicit `AxiomOfChoice V` argument through the
   chosen cardinality and cardinal-union interfaces. Exercise 6.3 assumes
   an inaccessible cardinal and does not infer one from the foundational
   universe chain. The remaining rank and encoding estimates do not add
   a Choice hypothesis.

## Bernays–Gödel discussion and history

The reader must explain the two sorts, class extensionality, inclusion of
sets among classes, the requirement that members are sets, Pairing,
predicative class comprehension with only set-variable quantifiers,
Infinity, Union, Power Set, class-functional Replacement, and Regularity.
BG consists of these groups A–D. The additional group E is **Global
Choice**, a single class assignment choosing from every nonempty set;
BGC is BG plus that stronger class-language statement. It must not be
silently identified with the ordinary set-family AC parameter used in
Chapter 5.

The source's comparisons of ZF with BG and ZFC with BGC, including
Shoenfield's conservativity theorem and the forcing argument for the
Choice extension, are metatheoretic claims. They are recorded as
expository context, not as checked Lean results in the present semantic
class interface. A formal proof would require syntax, derivations, and
the appropriate metatheory, which are outside the current construction.

Historical notes follow the supplied text: von Neumann [1925] and earlier
Skolem work for Regularity, Mirimanov [1917] for rank, Mostowski [1949] for
collapse, Montague [1955] for well-founded induction/recursion, Bernays
[1937] for BG, and Shoenfield [1954] for the cited conservativity result.
These are source attributions, not independently checked priority claims.

## Implementation batches

1. `TransitiveClosure.lean` and `Regularity.lean`: actual omega iteration,
   least transitive closure, class minimality, and membership induction.
2. `ClassWellFounded.lean` and `ClassRecursion.lean`: predecessor sets,
   closure, class minimality, exact internal histories, uniqueness, and
   local set-domain compatibility.
3. `MembershipRecursion.lean`, `HereditaryClasses.lean`,
   `ClassIsomorphisms.lean`, and `Collapse.lean`: membership recursion,
   hereditary closure, rigidity, and every part of Mostowski's theorem.
4. `OrdinalDescriptions.lean`, `ClassRanks.lean`,
   `CumulativeHierarchy.lean`, `Rank.lean`, `ScottCollection.lean`, and
   `FoundationalDiscussion.lean`: least ordinal descriptions, class and
   set ranks, stages and exhaustion, Scott representatives, Collection,
   and the explicitly expository BG/history discussion.
5. `RankOperations.lean`, `HierarchyNumbers.lean`,
   `HierarchyCardinals.lean`, and `InaccessibleHierarchy.lean`: all
   remaining exercises, including the actual number-system encodings,
   the beth calculation, and the inaccessible-stage estimate. Each batch
   is compiled and audited before being frozen for cumulative integration.
