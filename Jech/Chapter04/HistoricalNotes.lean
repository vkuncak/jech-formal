/-!
# Historical perspective and the next foundational question

**Source:** Jech, Chapter 4, Historical Notes, printed p.45
(one-based PDF p.53 in the supplied edition).

Jech credits Cantor with the uncountability theorem, the classification
of countable dense orders and the real order, the continuum size of
perfect real sets, and the cardinality assertions for irrational and
transcendental numbers. He attributes completion of the rationals to
Dedekind's 1872 work. His notes associate the closed-set decomposition
with Cantor and Bendixson in 1883, the category theorem with Baire in
1899, and Suslin's problem with Suslin's 1920 formulation. These are
attributions reported from the supplied source, rather than additional
historical claims verified by the Lean kernel.

The mathematics explains why these themes belong together. A
countable dense set can determine a much larger complete order.
Finite sequences can organize uncountably many infinite branches.
Closed real sets are rigid enough that uncountability forces a
perfect kernel and hence continuum cardinality. Continuous functions
are constrained by countable dense data, whereas arbitrary functions
have a larger cardinality. Neither the continuum hypothesis nor a
solution of Suslin's problem follows from these constructions.

Many proofs here use a fixed enumeration and choose the least index
meeting the current requirement. Others define a limit uniquely from
a completed construction. These procedures make the simultaneous
choices explicit. They should not be confused with selecting one
member from every set in an arbitrary family. The next chapter makes
that general selection principle, the Axiom of Choice, its central
topic and studies its effects on well-ordering and cardinal arithmetic.

Measure-theoretic constructions and later descriptive set theory have
additional selection dependencies. Their statements must retain the
relevant hypotheses and their dependency notes. The source's historical
and independence remarks do not supply formal proofs of consistency
or independence; those require separate model-theoretic constructions.
-/
