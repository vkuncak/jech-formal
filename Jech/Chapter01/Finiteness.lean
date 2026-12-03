import Jech.Chapter01.Functions
import Jech.Chapter01.Naturals

/-!
# Ordinary finiteness and Tarski finiteness

A natural number is a set of its predecessors, so it can serve as a set of
labels for counting another set. We say that $S$ **has $n$ elements** when
there is a bijection from the natural number $n$ onto $S$. A set is **finite**
when it has $n$ elements for some $n\in\omega$, and **infinite** when it is
not finite.

The bijection must be both one-to-one and onto. Injectivity prevents two
labels from naming the same element; surjectivity ensures that no element
of $S$ is left uncounted. For example, if $a\ne b$, sending $0$ to $a$
and $1$ to $b$ counts $\{a,b\}$ using the natural number $2=\{0,1\}$.
If the two values coincide, that assignment is no longer a bijection from
$2$, even though its range is still a finite set.

These definitions differ from Tarski finiteness, which requires maximal
members in nonempty families of subsets. Exercises 1.12 and 1.13 show that
they describe the same sets. Both implications need proof. We first transport
Tarski finiteness along a bijection, then show that the finite subsets of an
infinite set form a family with no maximal member.

The functions used for counting are ordinary set-coded graphs. In
particular, the witness to “$S$ has $n$ elements” is itself a set, and the
natural number giving its domain is one of the sets already constructed
inside $\omega$. No external notion of finite cardinality is used as the
definition.
-/

namespace Jech.Chapter01

open ConLeche ConLeche.SetTheory
universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 1, definition before Exercise 1.10, p. 14.
**Definition:** `S` has `n` elements when there is an internal bijection graph
from `n` onto `S`. **Rationale:** The natural number `n` is a set of its
predecessors, exactly as in Jech's definition. **Formalization notes:**
`HasSize` itself permits any set `n`; its use in `FiniteSet` requires `n∈ω`.
The cardinality witness has type `V`, not a Lean function type. -/
def HasSize (S n : V) : Prop := ∃ f : V, IsBijectionFrom f n S

/-- **Source:** Jech, Chapter 1, definition before Exercise 1.10, p. 14.
**Definition:** A set is finite when it has `n` elements for some natural
number `n`. **Rationale:** This retains both Jech's set-coded naturals and
his bijective characterization of size. **Formalization notes:** No external
`Finite`, `Fintype`, or cardinal is substituted for the textbook definition. -/
def FiniteSet (S : V) : Prop :=
  ∃ n : V, n ∈ˢ (omega : V) ∧ HasSize S n

/-- **Source:** Jech, Chapter 1, definition before Exercise 1.10, p. 14.
**Definition:** An infinite set is one that is not finite.
**Rationale:** This follows the book's order, defining infinity after finite
cardinality. **Formalization notes:** It is distinct in definition from
Tarski infinitude; their equivalence is proved below. -/
def InfiniteSet (S : V) : Prop := ¬ FiniteSet S

/-!
## Moving between a function graph and its assignment

It is often easier to describe a bijection by saying where it sends each
input than by listing its ordered pairs. The two descriptions agree here.

**Proposition.** For sets $n$ and $S$, an internal bijection from $n$
onto $S$ exists if and only if there is an assignment $F$ that sends every
member of $n$ into $S$, is injective on $n$, and hits every member of $S$.
When $n\in\omega$, this is a way to verify that $S$ has $n$ elements.

<details class="proof" markdown="1">
<summary>Proof</summary>

From a function graph $f$ with domain $n$, evaluation gives an assignment
$x\mapsto f(x)$ for $x\in n$. Its mapping property, injectivity, and
surjectivity are exactly the corresponding graph properties.

Conversely, suppose an assignment $F$ sends members of $n$ into $S$, is
injective on those members, and hits every member of $S$. Replacement forms
its graph

$$\{(x,F(x)):x\in n\}.$$

Ordered-pair injectivity verifies that this graph has the assigned values,
its domain is exactly $n$, and its range is exactly $S$. It is therefore
the required internal bijection.

</details>

An assignment in the formal implementation is total on the ambient type
of sets. Values outside $n$ are irrelevant: they contribute no graph pairs
and carry no counting claim. This bridge permits convenient descriptions
of mappings while keeping the textbook's graph-based definition of
finiteness intact.
-/

/-- **Source:** Jech, Chapter 1, bijections on p. 11 and finiteness on p. 14.
**Statement:** A set-coded bijection from `n` to `S` exists exactly when an
external assignment restricts to a bijection between their members.
**Proof idea:** Evaluate a graph to obtain an assignment, or take the
Replacement graph of an assignment. **Formalization notes:** The external
side reuses ConLeche's `Equinumerous`; the internal side remains the public
cardinality representation. Evaluation uses unique fibres, not a selector.
**Axiom note:** The backward direction uses ConLeche's Lean-function
Replacement through the graph bridge. -/
theorem hasSize_iff_equinumerous {S n : V} :
    HasSize S n ↔ Equinumerous (Mem (V := V)) n S := by
  constructor
  · rintro ⟨f, hf, hi, hr⟩
    have hdom : ∀ x, x ∈ˢ n → x ∈ˢ dom f :=
      fun x hx => hf.2.1.symm ▸ hx
    refine ⟨value f, ?_, ?_, ?_⟩
    · intro x hx
      exact hf.2.2 _ (value_mem_ran hf.1 (hdom x hx))
    · intro x y hx hy hxy
      apply hi x y (value f x) (pair_value_mem hf.1 (hdom x hx))
      rw [hxy]
      exact pair_value_mem hf.1 (hdom y hy)
    · intro y hy
      obtain ⟨x, hp⟩ := mem_ran.mp (hr.symm ▸ hy)
      exact ⟨x, hf.2.1 ▸ mem_dom.mpr ⟨y, hp⟩,
        value_eq_of_pair hf.1 hp⟩
  · rintro ⟨F, hm, hi, hs⟩
    exact ⟨graph n F, graph_isBijectionFrom hm hi hs⟩

/-!
## Exercise 1.12: transport through preimages

**Statement.** Every finite set $S$ is Tarski finite. Equivalently,
if some $n\in\omega$ admits a bijection onto $S$, then every nonempty
family of subsets of $S$ has an inclusion-maximal member.

**Auxiliary proposition.** We prove a slightly more general fact than preservation under bijections.
Suppose $A$ is Tarski finite and an assignment $F$ **covers** $B$: every
$y\in B$ equals $F(x)$ for some $x\in A$. Then $B$ is Tarski finite.
Injectivity is unnecessary for this argument.

<details class="proof" markdown="1">
<summary>Proof</summary>

Take a nonempty family $\mathcal F\subseteq\mathcal P(B)$. For each member
$t$ define its preimage in $A$ by

$$P(t)=\{x\in A:F(x)\in t\}.$$

Separation constructs each preimage, and Replacement collects them into
a nonempty family $\mathcal Y$ of subsets of $A$. Tarski finiteness of $A$
provides a maximal member $q$ of $\mathcal Y$. Since it belongs to that
family, there is some $t\in\mathcal F$ with $q=P(t)$.

We claim that this $t$ is maximal in the original family. Suppose
$t\subseteq u$ with $u\in\mathcal F$. Preimages preserve inclusion, so
$P(t)\subseteq P(u)$. Both are members of $\mathcal Y$, and maximality of
$P(t)$ gives $P(t)=P(u)$.

To recover equality of the original subsets, take $y\in u$. Because
$u\subseteq B$, coverage gives $x\in A$ with $F(x)=y$. This $x$ belongs to
$P(u)$, hence to $P(t)$. Thus $y=F(x)\in t$, proving $u\subseteq t$.
Together with the assumed inclusion, this yields $u=t$.

Coverage is the crucial hypothesis in this last step. Without it, an
unhit element of $B$ could be added to a subset without changing its
preimage. On the other hand, values of $F$ outside $B$ cause no difficulty,
because they belong to none of the subsets in $\mathcal F$.

</details>

<details class="proof" markdown="1">
<summary>Solution</summary>

Now suppose $S$ is finite. A counting bijection maps some $n\in\omega$
onto $S$. Exercise 1.10 says that $n$ is Tarski finite, and the argument
just given transfers that property to $S$. This proves Exercise 1.12.

</details>
-/

/-- **Source:** Jech, Chapter 1, proof infrastructure for Exercise 1.12, p. 14.
**Statement:** If the values of an assignment on a Tarski finite set cover
another set, the covered set is Tarski finite.
**Proof idea:** Pull each member of a nonempty subset family back to the
source. A maximal preimage yields a maximal original member, since coverage
makes inverse image reflect inclusion on subsets of the target.
**Formalization notes:** Only coverage is necessary; extra values outside
the target cause no problem. The family of preimages is itself a set.
**Axiom note:** Separation defines preimages; Replacement collects them.
This is an explicit external-function transport bridge. -/
theorem tFinite_of_cover {A B : V} (hA : TFinite A) (F : V → V)
    (hcover : ∀ y, y ∈ˢ B → ∃ x, x ∈ˢ A ∧ F x = y) : TFinite B := by
  intro X hXB hX
  let pre : V → V := fun t => sep A (fun x => F x ∈ˢ t)
  let Y := image pre X
  have hYA : Y ⊆ˢ power A := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
    exact mem_power.mpr sep_subset
  have hY : ∃ y, y ∈ˢ Y := by
    obtain ⟨t, ht⟩ := hX
    exact ⟨pre t, mem_image.mpr ⟨t, ht, rfl⟩⟩
  obtain ⟨q, hq, hqmax⟩ := hA Y hYA hY
  obtain ⟨t, ht, hqt⟩ := mem_image.mp hq
  refine ⟨t, ht, ?_⟩
  intro z hz htz
  have hp : pre t ⊆ˢ pre z := by
    intro x hx
    obtain ⟨hxA, hxT⟩ := mem_sep.mp hx
    exact mem_sep.mpr ⟨hxA, htz (F x) hxT⟩
  have hqz : q ⊆ˢ pre z := by
    rw [hqt]
    exact hp
  have hqeq := hqmax (pre z) (mem_image.mpr ⟨z, hz, rfl⟩) hqz
  have heq : pre t = pre z := hqt.symm.trans hqeq
  apply SetTheory.Subset.antisymm htz
  intro y hy
  have hyB := mem_power.mp (hXB z hz) y hy
  obtain ⟨x, hxA, hx⟩ := hcover y hyB
  have hxpz : x ∈ˢ pre z := mem_sep.mpr ⟨hxA, hx ▸ hy⟩
  have hxpt : x ∈ˢ pre t := heq.symm ▸ hxpz
  exact hx ▸ (mem_sep.mp hxpt).2

/-- **Source:** Jech, Chapter 1, Exercise 1.12, p. 14.
**Statement:** Every finite set is Tarski finite.
**Proof idea:** A witnessing natural number is Tarski finite by Exercise 1.10;
transport this property across its bijection onto the given set.
**Formalization notes:** The proof starts from an internal bijection and
passes through the explicit representation bridge above.
**Axiom note:** Uses natural-number induction, Separation, and Replacement;
no new selection of elements from a family is required. -/
theorem finiteSet_tFinite {S : V} (hS : FiniteSet S) : TFinite S := by
  obtain ⟨n, hn, hsize⟩ := hS
  obtain ⟨F, _, _, hsurj⟩ := hasSize_iff_equinumerous.mp hsize
  exact tFinite_of_cover (tFinite_of_mem_omega hn) F hsurj

/-!
## Extending a finite counting

**Proposition.** The empty set has zero elements and is finite.

<details class="proof" markdown="1">
<summary>Proof</summary>

The empty set has zero elements: the function with empty domain and empty
range is vacuously a bijection. Since zero belongs to $\omega$, the empty
set is finite. This supplies a first member of the family of finite subsets
that we shall use below.

</details>

**Proposition.** Suppose $n\in\omega$, the set $S$ has $n$ elements,
and $a\notin S$. Then $S\cup\{a\}$ has $n^+$ elements.

<details class="proof" markdown="1">
<summary>Proof</summary>

Next suppose $S$ has $n$ elements and $a\notin S$. Let $F$ describe a
bijection from $n$ onto $S$. Extend it to $n^+=n\cup\{n\}$ by assigning
the new input $n$ to $a$:

$$G(x)=
\begin{cases}
a,&x=n,\\
F(x),&x\ne n.
\end{cases}$$

For an old input $x\in n$, we have $x\ne n$, since a natural number does
not belong to itself. Thus the extension agrees with $F$ everywhere on
the old domain. Its values there lie in $S$, while its value at the new
input is $a$, so all values lie in $S\cup\{a\}$.

Injectivity has three cases. Two old inputs have distinct outputs unless
they are equal, because $F$ was injective. An old input and the new input
cannot have equal outputs, because the former's value lies in $S$ and the
latter's value $a$ does not. If both inputs are the new input, they are
already equal. Surjectivity is equally direct: old members of $S$ retain
their old preimages, and $a$ is hit by $n$. Hence $S\cup\{a\}$ has $n^+$
elements.

</details>

**Corollary.** If $S$ is finite and $a$ is any set, then
$S\cup\{a\}$ is finite. There is no requirement that $a$ lie outside $S$.

<details class="proof" markdown="1">
<summary>Proof</summary>

For an arbitrary $a$, adjoining it to a finite set still preserves
finiteness. If $a\in S$, the union is just $S$. Otherwise the construction
above supplies a successor-sized bijection. This proof uses the original
counting definition, so it is available before we have established the
converse implication from Tarski finiteness.

</details>
-/

/-- **Source:** Jech, Chapter 1, finiteness definition, p. 14.
**Statement:** The empty set has zero elements.
**Proof idea:** The empty-domain identity assignment is vacuously bijective.
**Formalization notes:** The representation bridge constructs an internal
bijection graph; zero is the upstream empty set. -/
theorem empty_hasSize_zero : HasSize (empty : V) empty := by
  apply hasSize_iff_equinumerous.mpr
  refine ⟨fun x => x, ?_, ?_, ?_⟩
  · intro x hx
    exact hx
  · intro x y _ _ h
    exact h
  · intro y hy
    exact ⟨y, hy, rfl⟩

/-- **Source:** Jech, Chapter 1, finiteness definition, p. 14.
**Statement:** The empty set is finite.
**Proof idea:** Its internal zero-element bijection supplies the witness.
**Formalization notes:** Zero belongs to the least inductive set by Infinity. -/
theorem empty_finiteSet : FiniteSet (empty : V) :=
  ⟨empty, empty_mem_omega, empty_hasSize_zero⟩

/-- **Source:** Jech, Chapter 1, proof infrastructure for Exercise 1.13, p. 14.
**Statement:** If `S` has `n` elements and `a` is outside `S`, adjoining `a`
gives a set with successor-many elements, for any natural `n`.
**Proof idea:** Extend a bijection by sending the new input `n` to the new
output `a`. Both are outside the old domain and range, so injectivity and
surjectivity are preserved. **Formalization notes:** The proof constructs
an ordinary internal graph after checking its external assignment.
**Axiom note:** Natural irreflexivity comes from Exercise 1.5, not global
Regularity. Replacement is confined to the representation bridge. -/
theorem hasSize_adjoin {S n a : V} (hsize : HasSize S n)
    (hn : n ∈ˢ (omega : V)) (ha : ¬ a ∈ˢ S) :
    HasSize (binUnion S (sing a)) (vsucc n) := by
  classical
  apply hasSize_iff_equinumerous.mpr
  obtain ⟨F, hmap, hinj, hsurj⟩ := hasSize_iff_equinumerous.mp hsize
  let G : V → V := fun x => if x = n then a else F x
  have hneq : ∀ x, x ∈ˢ n → x ≠ n := by
    intro x hx hxn
    exact natural_not_mem_self hn (hxn ▸ hx)
  refine ⟨G, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_vsucc.mp hx with hx | hxn
    · have hG : G x = F x := ite_eq_right (hneq x hx)
      rw [hG]
      exact mem_binUnion.mpr (Or.inl (hmap x hx))
    · have hG : G x = a := ite_eq_left hxn
      rw [hG]
      exact mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
  · intro x y hx hy heq
    rcases mem_vsucc.mp hx with hx | hxn <;>
      rcases mem_vsucc.mp hy with hy | hyn
    · have hxG : G x = F x := ite_eq_right (hneq x hx)
      have hyG : G y = F y := ite_eq_right (hneq y hy)
      rw [hxG, hyG] at heq
      exact hinj x y hx hy heq
    · have hxG : G x = F x := ite_eq_right (hneq x hx)
      have hyG : G y = a := ite_eq_left hyn
      rw [hxG, hyG] at heq
      exact False.elim (ha (heq ▸ hmap x hx))
    · have hyG : G y = F y := ite_eq_right (hneq y hy)
      have hxG : G x = a := ite_eq_left hxn
      rw [hxG, hyG] at heq
      exact False.elim (ha (heq.symm ▸ hmap y hy))
    · exact hxn.trans hyn.symm
  · intro y hy
    rcases mem_binUnion.mp hy with hy | hy
    · obtain ⟨x, hx, hxy⟩ := hsurj y hy
      refine ⟨x, mem_vsucc.mpr (Or.inl hx), ?_⟩
      exact (ite_eq_right (hneq x hx)).trans hxy
    · have hya : y = a := mem_sing.mp hy
      subst y
      exact ⟨n, self_mem_vsucc n, ite_eq_left rfl⟩

/-- **Source:** Jech, Chapter 1, proof infrastructure for Exercise 1.13, p. 14.
**Statement:** Adjoining one element to a finite set preserves finiteness.
**Proof idea:** An element already present changes nothing; a new element
extends the cardinality witness by one successor.
**Formalization notes:** No disjointness assumption is required in this form.
**Axiom note:** Uses the explicit internal-bijection construction above. -/
theorem finiteSet_adjoin {S : V} (hS : FiniteSet S) (a : V) :
    FiniteSet (binUnion S (sing a)) := by
  classical
  by_cases ha : a ∈ˢ S
  · have heq : binUnion S (sing a) = S := by
      apply ext
      intro x
      constructor
      · intro hx
        rcases mem_binUnion.mp hx with hx | hx
        · exact hx
        · exact (mem_sing.mp hx).symm ▸ ha
      · intro hx
        exact mem_binUnion.mpr (Or.inl hx)
    exact heq.symm ▸ hS
  · obtain ⟨n, hn, hsize⟩ := hS
    exact ⟨vsucc n, vsucc_mem_omega hn, hasSize_adjoin hsize hn ha⟩

/-!
## Exercise 1.13: the family of all finite subsets

**Statement.** Every infinite set $S$ is Tarski infinite. To exhibit
the failure of Tarski finiteness, show that the family of all finite
subsets of $S$ is a nonempty subset of $\mathcal P(S)$ with no
inclusion-maximal member.

Let $S$ be infinite. Consider

$$\mathcal F=\{t\subseteq S:t\text{ is finite}\}.$$

<details class="proof" markdown="1">
<summary>Solution</summary>

This is a set: it is obtained by Separation from $\mathcal P(S)$. It is
nonempty because the empty set is a finite subset of $S$. The use of the
power set matters; we are forming a bounded family of subsets, not assuming
that the collection of all finite sets is a set.

Take any $t\in\mathcal F$. It cannot equal $S$, since $t$ is finite and
$S$ is infinite. Because $t\subseteq S$, there must therefore be an element
$a\in S$ with $a\notin t$. If there were no such element, every member of
$S$ would lie in $t$, and Extensionality would give $S=t$.

Adjoin this missing member. The set $u=t\cup\{a\}$ is finite by the
extension argument and is still a subset of $S$, so $u\in\mathcal F$.
It contains $t$ and differs from it, because $a\in u$ but $a\notin t$.
Thus every member of $\mathcal F$ is properly included in another member.
The family has no inclusion-maximal element.

If $S$ were Tarski finite, its nonempty family $\mathcal F$ would have a
maximal member, contradicting this enlargement argument. Hence every
infinite set is Tarski infinite. Notice that the proof does not enumerate
$S$ or repeatedly choose an infinite sequence of new elements. For each
proposed maximal finite subset, one missing element suffices to refute
its maximality.

</details>
-/

/-- **Source:** Jech, Chapter 1, Exercise 1.13 hint, p. 14.
**Definition:** The family of all finite subsets of `S` is separated from
its power set. **Rationale:** This family witnesses failure of Tarski
finiteness when `S` is infinite. **Formalization notes:** Its members are
internal sets satisfying the graph-based predicate `FiniteSet`.
**Axiom note:** Uses Power Set and Separation. -/
noncomputable def finiteSubsets (S : V) : V := sep (power S) FiniteSet

/-- **Source:** Jech, Chapter 1, Exercise 1.13 hint, p. 14.
**Statement:** Membership in the finite-subset family means being a finite
subset of `S`. **Proof idea:** Unpack the defining Separation and Power Set
membership laws. **Formalization notes:** This is the public elimination
and introduction rule for the family. -/
theorem mem_finiteSubsets {S t : V} :
    t ∈ˢ finiteSubsets S ↔ t ⊆ˢ S ∧ FiniteSet t := by
  rw [finiteSubsets, mem_sep, mem_power_iff_subset]

/-- **Source:** Jech, Chapter 1, Exercise 1.13 hint, p. 14.
**Statement:** For an infinite set, every finite subset is properly contained
in another finite subset of the same set.
**Proof idea:** The finite subset cannot exhaust the infinite set. Choose
one missing member and adjoin it, preserving finiteness and making inclusion
strict. **Formalization notes:** The existential choice occurs for one
proof witness; no choice function on a family is constructed. -/
theorem finiteSubsets_has_larger {S t : V} (hS : InfiniteSet S)
    (ht : t ∈ˢ finiteSubsets S) :
    ∃ z, z ∈ˢ finiteSubsets S ∧ t ⊆ˢ z ∧ t ≠ z := by
  classical
  obtain ⟨htS, htfin⟩ := mem_finiteSubsets.mp ht
  have hne : t ≠ S := by
    intro heq
    exact hS (heq ▸ htfin)
  have hmissing : ∃ a, a ∈ˢ S ∧ ¬ a ∈ˢ t := by
    apply Classical.byContradiction
    intro hnone
    apply hne
    apply Subset.antisymm htS
    intro x hx
    apply Classical.byContradiction
    intro hxt
    exact hnone ⟨x, hx, hxt⟩
  obtain ⟨a, haS, hat⟩ := hmissing
  refine ⟨binUnion t (sing a), mem_finiteSubsets.mpr ⟨?_,
    finiteSet_adjoin htfin a⟩, ?_, ?_⟩
  · intro x hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact htS x hx
    · exact (mem_sing.mp hx).symm ▸ haS
  · intro x hx
    exact mem_binUnion.mpr (Or.inl hx)
  · intro heq
    have ha : a ∈ˢ binUnion t (sing a) :=
      mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
    exact hat (heq.symm ▸ ha)

/-- **Source:** Jech, Chapter 1, Exercise 1.13, p. 14.
**Statement:** Every infinite set is Tarski infinite.
**Proof idea:** Its family of finite subsets is nonempty, containing the
empty set, and has no maximal member by the preceding enlargement argument.
**Formalization notes:** The witness family is exactly the one in Jech's
hint. **Axiom note:** Uses Power Set, Separation, and the finite-extension
construction; it does not invoke the Axiom of Choice. -/
theorem infiniteSet_not_tFinite {S : V} (hS : InfiniteSet S) : ¬ TFinite S := by
  intro hT
  have hfamily : finiteSubsets S ⊆ˢ power S := sep_subset
  have hnonempty : ∃ t, t ∈ˢ finiteSubsets S :=
    ⟨empty, mem_finiteSubsets.mpr ⟨empty_subset S, empty_finiteSet⟩⟩
  obtain ⟨t, ht, hmax⟩ := hT (finiteSubsets S) hfamily hnonempty
  obtain ⟨z, hz, htz, hne⟩ := finiteSubsets_has_larger hS ht
  exact hne (hmax z hz htz)

/-!
## The two definitions agree

**Theorem.** For every set $S$,

$$S\text{ is finite}\quad\Longleftrightarrow\quad
S\text{ is Tarski finite}.$$

<details class="proof" markdown="1">
<summary>Proof</summary>

We have proved two statements: every finite set is Tarski finite, and every
infinite set fails to be Tarski finite. Since “infinite” was defined as
“not finite,” classical contraposition of the second statement supplies
the converse of the first.

</details>

The equivalence is a theorem about two independently given definitions.
It has not been built into either definition. Its reverse direction uses
classical reasoning on propositions, rather than constructing a choice
function on a family of nonempty sets.

**Corollary.** The set $\omega$ is infinite in the ordinary counting sense.

<details class="proof" markdown="1">
<summary>Proof</summary>

Finally, Exercise 1.11 showed that $\omega$ is Tarski infinite. Were it
finite in the counting sense, Exercise 1.12 would make it Tarski finite,
a contradiction. Thus the least inductive set is infinite in the ordinary
bijection-based sense. This connects the precise inductive-set formulation
of Infinity with the chapter's initial statement that an infinite set
exists.

</details>
-/

/-- **Source:** Jech, Chapter 1, Exercises 1.12–1.13, p. 14.
**Statement:** A set is finite exactly when it is Tarski finite.
**Proof idea:** Exercise 1.12 gives the forward implication; the reverse is
the classical contrapositive of Exercise 1.13.
**Formalization notes:** Both sides retain their distinct original
definitions. **Axiom note:** Classical propositional reasoning is used
here, without introducing a set-level choice principle. -/
theorem finiteSet_iff_tFinite {S : V} : FiniteSet S ↔ TFinite S := by
  constructor
  · exact finiteSet_tFinite
  · intro hT
    apply Classical.byContradiction
    intro hS
    exact infiniteSet_not_tFinite hS hT

/-- **Source:** Jech, Chapter 1, Exercises 1.11–1.13 and the Infinity discussion,
pp. 12–14. **Statement:** The set of natural numbers is infinite in the
book's bijection-based sense. **Proof idea:** If it were finite, Exercise
1.12 would make it Tarski finite, contradicting Exercise 1.11.
**Formalization notes:** This supplies the promised link from the inductive
set construction to the ordinary definition of infinitude.
**Axiom note:** Inherits the explicit Infinity bootstrap of `omega`. -/
theorem omega_infiniteSet : InfiniteSet (omega : V) := by
  intro h
  exact omega_not_tFinite (finiteSet_tFinite h)

end Jech.Chapter01
