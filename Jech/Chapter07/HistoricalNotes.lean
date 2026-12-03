import Jech.Chapter07.LindenbaumAlgebra

/-!
# Historical notes and the next kind of largeness

The notes on printed page 89 connect the chapter's three themes:
families of large subsets, the variety of ultrafilters, and abstract
Boolean operations. The attributions below follow the supplied edition
and its bibliography.

## Filters, independent families, and ultrafilters

Jech attributes the notion of a filter to Henri Cartan, citing
Kuratowski's 1966 account. A filter provides a language for saying
that several requirements hold together: finite intersections retain
all the requirements imposed so far, while upward closure allows a
weaker requirement to replace a stronger one.

The ultrafilter extension theorem, Theorem 7.5, is attributed to
Tarski's 1930 work. Its maximality argument turns finite consistency
into a family deciding every subset. In the formal development the
step from consistency to an ultrafilter keeps its Axiom of Choice
hypothesis explicit through the proved Zorn theorem.

The exact number of uniform ultrafilters in Theorem 7.6 is attributed
to Pospíšil, 1937. The proof developed here obtains that number from
independent families: arbitrary finite positive and negative decisions
leave a full-sized intersection, so each complete pattern of decisions
can be extended to an ultrafilter. For this independent-set method,
Jech cites Fichtenholz and Kantorovich's 1935 work for the countable
case and Hausdorff's 1936 work for the general construction. The
finite-pattern carrier and its cardinality are part of the checked
construction, including singular cardinalities.

## Special ultrafilters and their order

W. Rudin proved in 1956 that the Continuum Hypothesis implies the
existence of p-points. Jech attributes the corresponding existence of
Ramsey ultrafilters under CH to Galvin. The chapter's checked CH
construction retains both CH and the selections used in the
transfinite construction as hypotheses. Its Ramsey conclusion gives
the p-point consequence as well.

The supplied edition also reports Shelah's result that existence of
p-points cannot be proved in ZFC. This is a historical reference to a
metatheoretic result, not a conclusion extracted from our internal
CH construction. No independence or consistency theorem is being
added to the formal development by mentioning that reference.

For the order-theoretic selection in Exercise 7.8, the source cites
Booth, 1970/71. For the fixed-point assertion in Exercise 7.10 it
cites Frolík, 1968, and M. E. Rudin, 1971. W. Rudin's 1956 work
began the study of what is now called Rudin–Keisler equivalence;
the source credits M. E. Rudin's 1966 work with initiating the
study of the associated ordering. The distinction between the
reduction preorder and the partial order on equivalence classes
remains explicit in the checked quotient construction.

## Boolean representation, completion, and cardinal invariants

For a broader treatment, Jech refers to the *Handbook of Boolean
Algebras* of 1989 and its bibliography. Stone's 1936 work established
the representation theorem and the existence of completions,
Theorems 7.11 and 7.13. These are two different ways to understand
an abstract algebra: represent its elements by sets of ultrafilters,
or add the missing suprema while retaining the original algebra as
a dense subalgebra. The formal constructions supply the actual
representing and completed carriers and the corresponding internal maps.

Jech attributes the regularity and uncountability of the saturation
cardinal, Theorem 7.15, to Erdős and Tarski, 1943. The stable-relative-part
argument explains why a hypothetical singular saturation bound would
combine smaller partitions into one that contradicts the definition.
The precise distinction between antichains and the source's partition
wording matters when completeness is not already available.

Exercise 7.25, comparing an infinite algebra with its set of
ultrafilters, is attributed to Makinson, 1969. Exercises 7.29 and
7.30 are credited to Sikorski's 1964 treatment: the one-generator
extension is the local step, and maximality extends the homomorphism
to the whole algebra.

For Exercise 7.32 the source cites Pierce, 1958. It also cites
Comfort and Hager, 1972, for the stronger assertion obtained by
replacing completeness with sigma-completeness. The theorem proved
in this development is the exercise's complete-algebra statement,
including the finite-factor cases in its cardinal arithmetic.
The sigma-complete strengthening is retained here as the source's
bibliographic reference; it is not claimed as an additional checked
theorem. The distinction also separates this reference from Exercise
7.28, whose sigma-complete hypothesis is proved in the formalization.

## From an abstract filter to closed unbounded sets

The next chapter studies a particular notion of largeness on regular
uncountable ordinals. Closed unbounded sets form a filter, and a
stationary set is one that meets every such large set. The abstract
language developed here then acquires additional ordinal structure:
diagonal intersections strengthen ordinary intersections, normality
controls regressive functions, and quotient algebras record equality
modulo the nonstationary ideal. The carrier, completeness and
quotient conventions established in this chapter make those next
constructions precise.
-/
