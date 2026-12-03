import Jech.Chapter06.ScottCollection

/-!
# What Regularity changes, and what classes mean

## Regularity as a structural principle

**Source:** Jech, Chapter 6, opening discussion and the Bernays–Gödel
section, pp. 63, 70. This section explains the surrounding foundational
claims. The checked mathematical constructions occur in the preceding
modules; no additional axiom or formal metatheoretic theorem is introduced
by this discussion.

Regularity forbids self-membership, finite membership cycles, and
descending membership sequences. Its positive contribution is the
organization of every set into the cumulative hierarchy. Rank turns
membership descent into strict ordinal descent, membership induction
supports recursive definitions, and Mostowski collapse recognizes when
an abstract well-founded relation already describes a transitive
membership structure.

The source remarks that adjoining Regularity does not spoil the
relative consistency of the other ordinary set axioms, and that
ordinary constructions of numbers and standard mathematical objects
can be carried out in the well-founded part. These are metamathematical
remarks about axiom systems and interpretations. The present development
proves its results conditionally on the given `SetTheory V` interface;
it does not construct a model of that interface or prove its consistency.
In particular, the existence of the interface's universe chain is not
used as a shortcut in the chapter's ordinary arguments.

## Bernays–Gödel set theory

The preceding class language can be made part of an alternative
axiomatization rather than left as convenient notation for formulas.
The source distinguishes **sets**, written with lower-case variables,
and **classes**, written with upper-case variables. Every set is a
class, but a proper class is not a set. Only sets may be members of
classes. A class can therefore collect sets without itself becoming
an eligible member of another class.

The axiom groups on p. 70 have the following roles.

| Group | Content | Purpose |
| --- | --- | --- |
| A.1 | Classes with the same set members are equal. | Class extensionality. |
| A.2 | Every set is a class. | Sets are among the objects admitted as classes. |
| A.3 | Anything belonging to a class is a set. | Proper classes cannot be members. |
| A.4 | Any two sets have their unordered pair as a set. | Pairing. |
| B | A formula with only set-variable quantifiers defines a class, allowing class parameters. | Predicative class comprehension. |
| C.1 | An infinite set exists. | Infinity. |
| C.2 | The union of a set is a set. | Union. |
| C.3 | The subsets of a set form a set. | Power Set. |
| C.4 | The image of a set under a class function is a set. | Class-functional Replacement. |
| D | Every nonempty set has a membership-minimal member. | Regularity. |
| E | One class function chooses a member of every nonempty set. | Global Choice. |

The restriction in group B is significant. Class parameters may occur
in the defining formula, but its quantified variables range over sets.
One cannot silently replace this with unrestricted quantification over
all classes and still claim the same comprehension principle.

The book calls groups A–D **BG**, and BG together with group E **BGC**.
Group E is **Global Choice**: it supplies one class assignment defined
on all nonempty sets at once. Ordinary set-family Choice, as explicitly
parameterized in Chapter 5, asks for a choice function on each given
set of nonempty sets. The two statements have different domains and
must be distinguished when classes are objects of the formal language.

The source states that every ZF theorem can be proved in BG and every
ZFC theorem in BGC. It also cites the converse conservativity result
for sentences involving only set variables: adding the class language
in this way gives no new such theorems, first for BG over ZF by a
proof-theoretic argument, and then for BGC over ZFC using forcing.
These statements concern formal derivations in specified languages.
A proof requires syntax, proof systems, and the appropriate
metatheory. Our external-predicate representation of classes is a
semantic working interface; it is not itself a proof of those
conservativity theorems.

## The representation used in this formalization

An internal set is always an object of the same ConLeche universe V.
A class is represented by a predicate on V, and a class assignment by
an external assignment whose bounded graphs are actual V-sets.
Separation forms the trace of a class on any given set. Replacement
collects values only on a set domain. These distinctions explain why
Definition 6.8 explicitly needs predecessor collections to be sets,
and why the hierarchy's union over all ordinal stages remains a
class identity.

This semantic interface can express the source's class statements and
prove their set-theoretic constructions. It also makes the boundaries
visible: external predicates need not all have first-order definitions,
Lean's classical logic is not a derivation of Global Choice in BG,
and the dependency audit is a check of compiled terms rather than a
formal conservativity proof. The chapter's Collection proof deliberately
collects all least-rank witnesses instead of selecting one witness in
each fibre, preserving its choice-free mathematical argument.

## Historical notes

**Source:** Jech, Chapter 6, Historical Notes, p. 71. The attributions
below follow that supplied discussion and its bibliography; they are
not independent historical priority investigations.

The source attributes the Axiom of Regularity to von Neumann [1925],
while noting earlier related work by Skolem, referenced through
Skolem [1970], pp. 137–152. It places the first appearance of rank in
Mirimanov [1917], the transitive collapse in Mostowski [1949], and the
formulation of induction and recursion on well-founded relations in
Montague [1955].

For the alternative class axiomatization, it cites Bernays [1937] as
the introduction of BG and Shoenfield [1954] for the conservativity
result mentioned above. It directs the reader to Fraenkel and
coauthors [1973] for a broader history of the set-theoretic axioms.
-/
