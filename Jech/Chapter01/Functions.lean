import Jech.Chapter01.Relations
import Jech.Chapter01.Elementary

/-!
# Functions as sets of ordered pairs

## A function gives one output wherever it is defined

A **function** is a relation $f$ satisfying the uniqueness condition

$$ (x,y)\in f\ \text{and}\ (x,z)\in f\quad\Longrightarrow\quad y=z. $$

Existence is handled by the domain: $x\in\operatorname{dom}(f)$ means
that at least one pair $(x,y)$ occurs. For such an $x$, existence and
uniqueness together give exactly one output, written $f(x)$.

This definition does not require an output for every set in the universe.
A function is defined precisely on its domain. When we call a function
“partial” on a larger collection, we mean that some members of that
collection are outside its domain. On its own domain, the function has
one output at every input.

For distinct sets $a$ and $b$, the graph $\{(a,c),(b,c)\}$ is a
function. Sharing an output causes no conflict with uniqueness at an
input. In contrast, $\{(a,b),(a,c)\}$ is not a function when $b\ne c$.
The empty graph is a function too: it has no inputs, so its uniqueness
condition is vacuous. Its domain and range are both empty.

The graph contains the complete assignment. We will define all the
familiar operations on functions by constructing appropriate sets of
pairs and proving that they still satisfy the uniqueness condition.

The words *mapping* and *correspondence* are often used for a function.
Likewise, a set may be called a *family* or a *collection*. These terms
do not introduce additional primitive objects; context tells us whether
a collection under discussion is a set or a possibly proper class.
-/

namespace Jech.Chapter01

open ConLeche ConLeche.SetTheory
universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 1, p. 11, function.
**Definition:** A function is a binary relation assigning at most one output to
any input. **Rationale:** Domain membership will express existence separately.
**Formalization notes:** This is a set-coded graph, not a Lean function type. -/
def IsFunction (f : V) : Prop := IsRelation f ∧
  ∀ x y z, kpair x y ∈ˢ f → kpair x z ∈ˢ f → y = z

/-!
## Domain, codomain, and range

Saying that $f$ is a function **on** $A$ fixes its domain exactly:
$\operatorname{dom}(f)=A$. Saying that $f$ is a function **from $A$ to
$B$**, written $f:A\to B$, adds the requirement that all its outputs lie
in $B$:

$$\operatorname{dom}(f)=A,\qquad \operatorname{ran}(f)\subseteq B.$$

The domain is part of the graph: it can be recovered by inspecting the
first coordinates. So is the range, recovered from the second
coordinates. The codomain $B$ is a specified bound on the outputs and
need not be the smallest such bound. The same graph can be regarded as
a function into several different codomains.

For example, if $f=\{(a,c),(b,c)\}$ with $a\ne b$, its domain is
$\{a,b\}$ and its range is $\{c\}$. It is a function into $\{c\}$,
and also into $\{c,d\}$. If $d\ne c$, it is onto the first codomain
but not the second. **Onto**, or surjective, means that the declared
codomain equals the range, so every member of that codomain occurs as
an output.
-/

/-- **Source:** Jech, Chapter 1, p. 11, function on a set.
**Definition:** A function on `A` has domain exactly `A`.
**Rationale:** The phrase fixes the domain without specifying a codomain.
**Formalization notes:** This is a predicate on an internal graph. -/
def IsFunctionOn (f A : V) : Prop := IsFunction f ∧ dom f = A

/-- **Source:** Jech, Chapter 1, p. 11, function from one set to another.
**Definition:** A function from `A` to `B` has domain exactly `A` and range
contained in `B`. **Rationale:** Codomains need not equal ranges.
**Formalization notes:** The conjunction order is part of the public graph API. -/
def IsFunctionFrom (f A B : V) : Prop :=
  IsFunction f ∧ dom f = A ∧ ran f ⊆ˢ B

/-- **Source:** Jech, Chapter 1, p. 11, onto function.
**Definition:** A function from `A` onto `B` has range equal to `B`.
**Rationale:** Surjectivity strengthens the codomain inclusion to equality.
**Formalization notes:** No injectivity is required. -/
def IsFunctionOnto (f A B : V) : Prop :=
  IsFunctionFrom f A B ∧ ran f = B

/-!
## Injectivity and bijections

A function is **one-to-one**, or injective, when different inputs cannot
share an output. In graph language this says

$$ (x,z)\in f\ \text{and}\ (y,z)\in f\quad\Longrightarrow\quad x=y. $$

Compare the two uniqueness requirements: being a function fixes the
input and makes the output unique; being injective fixes the output and
makes the input unique. A **bijection from $A$ to $B$** is a function
with domain $A$ that is both injective and onto $B$.

These properties do not assume anything about how the sets are named.
For instance, a graph pairing two distinct inputs with two distinct
outputs is a bijection between those two pairs of sets. We will later
use internal bijection graphs to define what it means for a set to have
a specified finite number of elements.
-/

/-- **Source:** Jech, Chapter 1, p. 11, one-to-one function.
**Definition:** A relation is injective when a shared output forces equality of
inputs. **Rationale:** This is the graph form of injectivity.
**Formalization notes:** Combine it with `IsFunction` when speaking of functions. -/
def IsInjective (f : V) : Prop :=
  ∀ x y z, kpair x z ∈ˢ f → kpair y z ∈ˢ f → x = y

/-- **Source:** Jech, Chapter 1, p. 11 and exercises p. 14, bijections.
**Definition:** A bijection from `A` to `B` is an injective function with domain
`A` and range `B`. **Rationale:** This packages the book's one-to-one and onto
conditions. **Formalization notes:** The witness remains an internal graph. -/
def IsBijectionFrom (f A B : V) : Prop :=
  IsFunctionFrom f A B ∧ IsInjective f ∧ ran f = B

/-!
## Recovering the value from the graph

There is a direct set construction for $f(x)$. Form the **output fibre**

$$F_x=\{y\in\operatorname{ran}(f):(x,y)\in f\}.$$

Define the value operation by $f(x)=\bigcup F_x$. For a function and
an input in its domain, this operation recovers its unique output.

<details class="proof" markdown="1">
<summary>Proof</summary>

If $(x,y)\in f$ and $f$ is a function, then $F_x=\{y\}$: every
member of the fibre must equal $y$, and $y$ itself is present. Since
$\bigcup\{y\}=y$, the union of the fibre recovers the value. This
construction uses Separation and Union, without choosing among several
possible outputs.

</details>

For a function, $(x,y)\in f$ implies $f(x)=y$. Conversely, if $x$ is
in the domain, the graph contains $(x,f(x))$, and $f(x)$ belongs to the
range. These are the basic rules for calculating with function values.

Outside the domain the fibre is empty. Although the formal operation
still returns a set there, that value is not an output of the function.
A calculation with $f(x)$ must therefore keep track of the domain
hypothesis. A default value cannot turn an undefined input into a graph
member.
-/

/-- **Source:** Jech, Chapter 1, p. 11, function value.
**Definition:** Evaluation is the union of the fibre of related outputs.
**Rationale:** For an input in a function's domain, the fibre is a singleton
whose union is its unique output. **Formalization notes:** Values outside the
domain are a harmless totalization and carry no textbook evaluation claim. -/
noncomputable def value (f x : V) : V :=
  sUnion (sep (ran f) (fun y => kpair x y ∈ˢ f))

/-- **Source:** Jech, Chapter 1, p. 11, uniqueness of a function value.
**Statement:** If a function contains `(x,y)`, its value at `x` is `y`.
**Proof idea:** Single-valuedness identifies the output fibre with the singleton
of `y`. **Formalization notes:** Evaluation does not invoke metalevel choice. -/
theorem value_eq_of_pair {f x y : V} (hf : IsFunction f)
    (h : kpair x y ∈ˢ f) : value f x = y := by
  have he : sep (ran f) (fun z => kpair x z ∈ˢ f) = sing y := by
    apply ext
    intro z
    constructor
    · intro hz
      exact mem_sing.mpr (hf.2 x z y (mem_sep.mp hz).2 h)
    · intro hz
      obtain rfl := mem_sing.mp hz
      exact mem_sep.mpr ⟨mem_ran.mpr ⟨x, h⟩, h⟩
  unfold value
  rw [he, sUnion_sing]

/-- **Source:** Jech, Chapter 1, p. 11, function value on its domain.
**Statement:** A function contains the pair of any domain member and its value.
**Proof idea:** Choose a related output and apply its uniqueness characterization.
**Formalization notes:** Existential proof elimination does not construct a selector. -/
theorem pair_value_mem {f x : V} (hf : IsFunction f) (hx : x ∈ˢ dom f) :
    kpair x (value f x) ∈ˢ f := by
  obtain ⟨y, hy⟩ := mem_dom.mp hx
  rw [value_eq_of_pair hf hy]
  exact hy

/-- **Source:** Jech, Chapter 1, p. 11, range of a function.
**Statement:** The value at a domain member belongs to the range.
**Proof idea:** Its graph pair witnesses range membership.
**Formalization notes:** The domain hypothesis is indispensable. -/
theorem value_mem_ran {f x : V} (hf : IsFunction f) (hx : x ∈ˢ dom f) :
    value f x ∈ˢ ran f := mem_ran.mpr ⟨x, pair_value_mem hf hx⟩

/-!
An empty output is different from an undefined input. The graph
$\{(a,\varnothing)\}$ is defined at $a$ and has the empty set as its
output there. The empty graph is undefined at $a$. Looking only at a
totalized value that defaults to the empty set would not distinguish
these situations. Domain information is therefore an essential part
of any statement that two functions agree, and of any claim that a
graph has a particular input-output pair.

## Building a graph from an assignment

Sometimes an assignment $F$ is described first, and we need its graph
on a particular set $A$:

$$G=\{(x,F(x)):x\in A\}.$$

**Proposition.** This graph is a set function with domain exactly $A$,
and $(x,y)\in G$ exactly when $x\in A$ and $y=F(x)$. If every value
assigned on $A$ lies in $B$, it is a function from $A$ to $B$.

<details class="proof" markdown="1">
<summary>Proof</summary>

Replacement collects the pairs $(x,F(x))$ for $x\in A$. Pair
injectivity shows that $(x,y)$ belongs to this image precisely when
$x\in A$ and $y=F(x)$. Thus every input in $A$ has one output,
there are no other inputs, and the output is unique. The bound on
assigned values gives the range inclusion required for $G:A\to B$.

</details>

For a first-order-definable assignment this is the usual schema instance.
The formal graph bridge also permits arbitrary external assignments
through ConLeche’s stronger image principle.

Only the values assigned on $A$ affect the resulting graph. Assignments
which differ elsewhere but agree at every member of $A$ produce the
same pairs. This is another reason to regard a function as its graph
on its stated domain, rather than retain irrelevant choices outside
that domain.

The same test transfers additional properties. If the assignment takes
distinct members of $A$ to distinct values, its graph is injective. If
all values assigned on $A$ lie in $B$ and every member of $B$ occurs,
its graph is onto $B$. This gives a systematic way to construct bijections
while retaining actual sets of pairs as the
resulting mathematical objects.
-/

/-- **Source:** Jech, Chapter 1, pp. 11, 13, graph of a functional assignment.
**Definition:** `graph A F` contains `(x,F x)` for inputs in `A`.
**Rationale:** Replacement realizes an external assignment as an internal graph.
**Formalization notes:** This is an explicit representation bridge; the arbitrary
Lean function is stronger data than a first-order definable class function.
This narrow wrapper intentionally repeats the ordinary image-graph construction
without importing upstream `Derive.Graphs`, whose broader model interface also
uses proof-point tagging and universe machinery. -/
noncomputable def graph (A : V) (F : V → V) : V :=
  image (fun x => kpair x (F x)) A

/-- **Source:** Jech, Chapter 1, pp. 11, 13, graph construction.
**Statement:** A member of `graph A F` is exactly a pair `(x,F x)` with `x∈A`.
**Proof idea:** This is the membership law of Replacement image.
**Formalization notes:** The equality orientation agrees with upstream `mem_image`. -/
theorem mem_graph {A p : V} {F : V → V} :
    p ∈ˢ graph A F ↔ ∃ x, x ∈ˢ A ∧ p = kpair x (F x) := mem_image

/-- **Source:** Jech, Chapter 1, pp. 11, 13, graph construction.
**Statement:** `(x,y)` belongs to the graph exactly when `x∈A` and `y=F x`.
**Proof idea:** Recover both coordinates of a witnessing pair.
**Formalization notes:** This is the main membership rule for constructed functions. -/
theorem kpair_mem_graph {A x y : V} {F : V → V} :
    kpair x y ∈ˢ graph A F ↔ x ∈ˢ A ∧ y = F x := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := mem_graph.mp h
    obtain ⟨rfl, hy⟩ := kpair_inj he
    exact ⟨ha, hy⟩
  · rintro ⟨hx, rfl⟩
    exact mem_graph.mpr ⟨x, hx, rfl⟩

/-- **Source:** Jech, Chapter 1, pp. 11, 13, graph construction.
**Statement:** A replacement graph is a function.
**Proof idea:** Every element is a pair and both outputs at an input equal `F x`.
**Formalization notes:** No injectivity or codomain assumption on `F` is needed. -/
theorem graph_isFunction (A : V) (F : V → V) : IsFunction (graph A F) := by
  constructor
  · intro p hp
    obtain ⟨x, _, he⟩ := mem_graph.mp hp
    exact ⟨x, F x, he⟩
  · intro x y z hy hz
    exact (kpair_mem_graph.mp hy).2.trans (kpair_mem_graph.mp hz).2.symm

/-- **Source:** Jech, Chapter 1, pp. 11, 13, graph construction.
**Statement:** The domain of `graph A F` is exactly `A`.
**Proof idea:** Each input has its assigned value, and only inputs from `A` occur.
**Formalization notes:** This is an equality of internal sets. -/
theorem dom_graph (A : V) (F : V → V) : dom (graph A F) = A := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := mem_dom.mp hx
    exact (kpair_mem_graph.mp hy).1
  · intro hx
    exact mem_dom.mpr ⟨F x, kpair_mem_graph.mpr ⟨hx, rfl⟩⟩

/-- **Source:** Jech, Chapter 1, pp. 11, 13, graph construction.
**Statement:** An assignment taking members of `A` into `B` determines a function
from `A` to `B`. **Proof idea:** The graph has exactly that domain and each output
satisfies the given bound. **Formalization notes:** This is the public graph bridge. -/
theorem graph_isFunctionFrom {A B : V} {F : V → V}
    (h : ∀ x, x ∈ˢ A → F x ∈ˢ B) : IsFunctionFrom (graph A F) A B := by
  refine ⟨graph_isFunction A F, dom_graph A F, ?_⟩
  intro y hy
  obtain ⟨x, hx⟩ := mem_ran.mp hy
  obtain ⟨hxa, rfl⟩ := kpair_mem_graph.mp hx
  exact h x hxa

/-- **Source:** Jech, Chapter 1, p. 11, one-to-one graphs.
**Statement:** A restricted injective assignment gives an injective graph.
**Proof idea:** Equal outputs are values of the assignment at both inputs.
**Formalization notes:** Injectivity is required only on the graph's domain. -/
theorem graph_isInjective {A : V} {F : V → V}
    (h : ∀ x y, x ∈ˢ A → y ∈ˢ A → F x = F y → x = y) :
    IsInjective (graph A F) := by
  intro x y z hx hy
  obtain ⟨hxa, hz₁⟩ := kpair_mem_graph.mp hx
  obtain ⟨hya, hz₂⟩ := kpair_mem_graph.mp hy
  exact h x y hxa hya (hz₁.symm.trans hz₂)

/-- **Source:** Jech, Chapter 1, p. 11, onto and one-to-one graphs.
**Statement:** An assignment that is a bijection between the members of two sets
has a set-coded bijection graph. **Proof idea:** Graph membership transfers its
mapping, injectivity, and surjectivity properties. **Formalization notes:** This
is the external-to-internal bridge used for finite sets. -/
theorem graph_isBijectionFrom {A B : V} {F : V → V}
    (hm : ∀ x, x ∈ˢ A → F x ∈ˢ B)
    (hi : ∀ x y, x ∈ˢ A → y ∈ˢ A → F x = F y → x = y)
    (hs : ∀ y, y ∈ˢ B → ∃ x, x ∈ˢ A ∧ F x = y) :
    IsBijectionFrom (graph A F) A B := by
  refine ⟨graph_isFunctionFrom hm, graph_isInjective hi, ?_⟩
  apply Subset.antisymm (graph_isFunctionFrom hm).2.2
  intro y hy
  obtain ⟨x, hx, he⟩ := hs y hy
  exact mem_ran.mpr ⟨x, kpair_mem_graph.mpr ⟨hx, he.symm⟩⟩

/-!
## Agreement and extension

A function $g$ **extends** a function $f$ when $f\subseteq g$ as graphs.
Every original pair remains present, while new inputs may be added.
For functions, graph inclusion is equivalent to the following two conditions:

$$
\operatorname{dom}(f)\subseteq\operatorname{dom}(g),\qquad
f(x)=g(x)\quad\text{for every }x\in\operatorname{dom}(f).
$$

<details class="proof" markdown="1">
<summary>Proof of the extension criterion</summary>

If $f\subseteq g$, every input of $f$ still has its pair in $g$, so
it lies in the domain of $g$. Functionality of $g$ prevents it from
assigning a different output to that old input, giving agreement.

These conditions also imply graph inclusion. If $(x,y)\in f$, then
$x$ belongs to the larger domain and $y=f(x)=g(x)$, so $(x,y)\in g$.
Thus domain inclusion and agreement are an exact criterion for extension.

</details>

In particular, two functions are equal if they have the same domain and
agree at every input there. Their codomains need not have been described
in the same way: equality concerns the graph and its actual outputs.
-/

/-- **Source:** Jech, Chapter 1, p. 11, extension of a function.
**Statement:** A function graph extends another exactly when its domain contains
the smaller domain and their values agree there. **Proof idea:** Inclusion keeps
all graph pairs; conversely each smaller pair is recovered from its value.
**Formalization notes:** Both arguments are required to be functions. -/
theorem function_subset_iff {f g : V} (hf : IsFunction f) (hg : IsFunction g) :
    f ⊆ˢ g ↔ dom f ⊆ˢ dom g ∧
      ∀ x, x ∈ˢ dom f → value f x = value g x := by
  constructor
  · intro h
    refine ⟨dom_mono h, ?_⟩
    intro x hx
    exact (value_eq_of_pair hg (h _ (pair_value_mem hf hx))).symm
  · rintro ⟨hd, hv⟩ p hp
    obtain ⟨x, y, rfl⟩ := hf.1 p hp
    have hx : x ∈ˢ dom f := mem_dom.mpr ⟨y, hp⟩
    have he : value g x = y := (hv x hx).symm.trans (value_eq_of_pair hf hp)
    rw [← he]
    exact pair_value_mem hg (hd x hx)

/-- **Source:** Jech, Chapter 1, p. 11, extensional function equality.
**Statement:** Functions with equal domains and equal values there are equal.
**Proof idea:** The extension criterion yields inclusion in both directions.
**Formalization notes:** Graph extensionality remains the ultimate equality principle. -/
theorem function_ext {f g : V} (hf : IsFunction f) (hg : IsFunction g)
    (hd : dom f = dom g)
    (hv : ∀ x, x ∈ˢ dom f → value f x = value g x) : f = g := by
  apply Subset.antisymm
  · exact (function_subset_iff hf hg).mpr
      ⟨fun _ hx => hd ▸ hx, hv⟩
  · exact (function_subset_iff hg hf).mpr
      ⟨fun _ hx => hd.symm ▸ hx, fun x hx => (hv x (hd.symm ▸ hx)).symm⟩

/-!
## The set of all functions between two sets

Fix $A$ and $B$. The **function space** is the set of all functions
from $A$ to $B$, described by

$$B^A=\{f\subseteq A\times B:f\text{ is a function with domain }A\}.$$

<details class="proof" markdown="1">
<summary>Proof that the function space is a set</summary>

Every graph of a function $A\to B$ is a subset of $A\times B$:
its first coordinates lie in $A$ and its second coordinates lie in
$B$. It therefore belongs to $\mathcal P(A\times B)$. Separation
inside that power set retains exactly the graphs satisfying the
displayed function and domain conditions.

</details>

This notation means a set whose members are themselves function graphs.
The power-set bound alone is not enough: an arbitrary subset of the
product might omit an input or give it conflicting outputs. The
function-space condition enforces existence and uniqueness at each
member of $A$.

There is exactly one function from the empty set to any $B$: the empty
graph. A function from a nonempty $A$ to the empty set cannot exist,
since any input would have to have an output belonging to the empty
set. Both conclusions follow directly from the domain and range rules.
-/

/-- **Source:** Jech, Chapter 1, p. 11, function-space bound.
**Statement:** A function from `A` to `B` is a subset of their Cartesian product.
**Proof idea:** Every graph pair has input in the domain and output in the range.
**Formalization notes:** This justifies bounding the function space by a power set. -/
theorem function_subset_prod {f A B : V} (hf : IsFunctionFrom f A B) :
    f ⊆ˢ prod A B := by
  intro p hp
  obtain ⟨x, y, rfl⟩ := hf.1.1 p hp
  refine kpair_mem_prod.mpr ⟨?_, hf.2.2 y (mem_ran.mpr ⟨x, hp⟩)⟩
  exact hf.2.1 ▸ mem_dom.mpr ⟨y, hp⟩

/-- **Source:** Jech, Chapter 1, p. 11, the set `B^A`.
**Definition:** The function space consists of all graphs of functions from `A`
to `B`. **Rationale:** Separate the appropriate graphs from the power set of
`A × B`. **Formalization notes:** This is an internal set of internal functions. -/
noncomputable def functionSet (A B : V) : V :=
  sep (power (prod A B)) (fun f => IsFunctionFrom f A B)

/-- **Source:** Jech, Chapter 1, p. 11, the set of functions.
**Statement:** Membership in the function space is precisely being a function
with the stated domain and codomain. **Proof idea:** Such a graph automatically
satisfies the power-set bound. **Formalization notes:** No choice is used. -/
theorem mem_functionSet {f A B : V} :
    f ∈ˢ functionSet A B ↔ IsFunctionFrom f A B := by
  constructor
  · exact fun h => (mem_sep.mp h).2
  · intro h
    exact mem_sep.mpr ⟨mem_power.mpr (function_subset_prod h), h⟩

/-- **Source:** Jech, Chapter 1, p. 11, function-space bound.
**Statement:** The set of functions from `A` to `B` is a subset of `P(A × B)`.
**Proof idea:** This is the set used to bound its Separation construction.
**Formalization notes:** The book's displayed inclusion is retained verbatim in mathematics. -/
theorem functionSet_subset_power (A B : V) :
    functionSet A B ⊆ˢ power (prod A B) := sep_subset

/-!
## Restricting a function

The **restriction** of $f$ to a set $X$, written $f\mathbin{\upharpoonright}X$,
keeps just the pairs whose first coordinate belongs to $X$:

$$f\mathbin{\upharpoonright}X=\{(x,y)\in f:x\in X\}.$$

**Proposition.** The restriction is a function with domain exactly
$\operatorname{dom}(f)\cap X$. At every retained input, its value is
the original value.

<details class="proof" markdown="1">
<summary>Proof</summary>

Two retained outputs at one input were already outputs of $f$, and
therefore are equal. An input occurs in the restricted graph exactly
when it occurs in $f$ and belongs to $X$, giving the domain formula.
Its original pair is retained, so functionality determines the same
value there.

</details>

There is no need to assume $X\subseteq\operatorname{dom}(f)$. If $X$
contains extra elements, they simply supply no pairs. When $X$ is a
subset of the original domain, the restricted domain is $X$ itself.
The original function extends every one of its restrictions.
-/

/-- **Source:** Jech, Chapter 1, p. 11, restriction.
**Definition:** Restrict a graph to pairs whose input belongs to `A`.
**Rationale:** Separation removes all other pairs.
**Formalization notes:** `A` need not be a subset of the original domain. -/
noncomputable def restrict (f A : V) : V :=
  sep f (fun p => ∃ x y, p = kpair x y ∧ x ∈ˢ A)

/-- **Source:** Jech, Chapter 1, p. 11, restriction membership.
**Statement:** A pair belongs to the restriction iff it belongs to the original
graph and its input belongs to the restricting set.
**Proof idea:** Pair injectivity identifies the input in the separated predicate.
**Formalization notes:** Functionality is not required. -/
theorem kpair_mem_restrict {f A x y : V} :
    kpair x y ∈ˢ restrict f A ↔ kpair x y ∈ˢ f ∧ x ∈ˢ A := by
  constructor
  · intro h
    obtain ⟨hf, a, b, he, ha⟩ := mem_sep.mp h
    obtain ⟨rfl, rfl⟩ := kpair_inj he
    exact ⟨hf, ha⟩
  · rintro ⟨hf, hx⟩
    exact mem_sep.mpr ⟨hf, x, y, rfl, hx⟩

/-- **Source:** Jech, Chapter 1, p. 11, restriction.
**Statement:** A restriction is included in the original graph.
**Proof idea:** It is formed by Separation from that graph.
**Formalization notes:** Useful independently of the function hypothesis. -/
theorem restrict_subset (f A : V) : restrict f A ⊆ˢ f := sep_subset

/-- **Source:** Jech, Chapter 1, p. 11, restriction is a function.
**Statement:** Restricting a function preserves functionality.
**Proof idea:** Pair representation and uniqueness are inherited from the graph.
**Formalization notes:** No constraint on the restricting set is necessary. -/
theorem restrict_isFunction {f : V} (hf : IsFunction f) (A : V) :
    IsFunction (restrict f A) := by
  refine ⟨hf.1.mono (restrict_subset f A), ?_⟩
  intro x y z hy hz
  exact hf.2 x y z (restrict_subset f A _ hy) (restrict_subset f A _ hz)

/-- **Source:** Jech, Chapter 1, p. 11, restriction domain.
**Statement:** An input belongs to the restricted domain precisely when it is
in both the original domain and the restricting set.
**Proof idea:** Transfer the existential output witness.
**Formalization notes:** This handles restrictions outside the original domain correctly. -/
theorem mem_dom_restrict {f A x : V} :
    x ∈ˢ dom (restrict f A) ↔ x ∈ˢ dom f ∧ x ∈ˢ A := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := mem_dom.mp h
    obtain ⟨hf, hx⟩ := kpair_mem_restrict.mp hy
    exact ⟨mem_dom.mpr ⟨y, hf⟩, hx⟩
  · rintro ⟨hx, ha⟩
    obtain ⟨y, hy⟩ := mem_dom.mp hx
    exact mem_dom.mpr ⟨y, kpair_mem_restrict.mpr ⟨hy, ha⟩⟩

/-- **Source:** Jech, Chapter 1, p. 11, restriction domain.
**Statement:** The restricted domain is the intersection of the original domain
with the restricting set. **Proof idea:** Their membership characterizations agree.
**Formalization notes:** This is an equality of internal sets. -/
theorem dom_restrict (f A : V) : dom (restrict f A) = inter (dom f) A :=
  ext fun _ => mem_dom_restrict.trans mem_inter.symm

/-- **Source:** Jech, Chapter 1, p. 11, restriction values.
**Statement:** Restriction preserves the value at each retained domain member.
**Proof idea:** Its original graph pair survives Separation.
**Formalization notes:** Both domain and restriction membership are explicit. -/
theorem value_restrict {f A x : V} (hf : IsFunction f)
    (hx : x ∈ˢ dom f) (ha : x ∈ˢ A) :
    value (restrict f A) x = value f x :=
  value_eq_of_pair (restrict_isFunction hf A)
    (kpair_mem_restrict.mpr ⟨pair_value_mem hf hx, ha⟩)

/-!
## Composition and its domain

To apply $g$ first and then $f$, define the **composite** by

$$
(x,z)\in f\circ g
\quad\Longleftrightarrow\quad
\exists y\bigl((x,y)\in g\ \text{and}\ (y,z)\in f\bigr).
$$

**Proposition.** If $f$ and $g$ are functions, this condition defines
a set function $f\circ g$.

<details class="proof" markdown="1">
<summary>Proof</summary>

The possible pairs lie in $\operatorname{dom}(g)\times\operatorname{ran}(f)$,
so Separation constructs the composite as a set. Two composite outputs
at $x$ have the same intermediate value by uniqueness for $g$, and
then the same final value by uniqueness for $f$.

</details>

For an input of $g$ to remain in the composite domain, its output must
be an input of $f$. The familiar sufficient condition is

$$\operatorname{ran}(g)\subseteq\operatorname{dom}(f).$$

Under this condition, the composite has exactly the domain of $g$, and
$(f\circ g)(x)=f(g(x))$ there. In particular, $g:A\to B$ and
$f:B\to C$ compose to a function $A\to C$.

<details class="proof" markdown="1">
<summary>Proof of the domain and value laws</summary>

Every $x\in\operatorname{dom}(g)$ has an output $g(x)$ in the domain
of $f$, so both steps exist and supply a composite pair with first
coordinate $x$. Conversely, a composite pair already contains a pair
of $g$, so no new input can enter the domain. The two component pairs
give the composite output $f(g(x))$; uniqueness identifies it with
the value of the composite.

</details>

The condition cannot simply be discarded from the exact-domain claim.
Take $g=\{(a,b)\}$ and let $f$ be the empty function. Then
$\operatorname{dom}(g)=\{a\}$, but $b$ has no output under $f$.
The composite is empty and loses the input $a$. Composition still
exists as a relation and is still a function; it has a smaller domain.
This example also explains why writing $f(g(a))$ without checking the
second domain is mathematically misleading.
-/

/-- **Source:** Jech, Chapter 1, p. 11, composition.
**Definition:** The composite relates `x` to `z` when an intermediate `y` is
related by the inner graph and then the outer graph.
**Rationale:** Separate these pairs from `dom(g) × ran(f)`.
**Formalization notes:** The construction also applies to arbitrary relations. -/
noncomputable def compose (f g : V) : V :=
  sep (prod (dom g) (ran f))
    (fun p => ∃ x z, p = kpair x z ∧
      ∃ y, kpair x y ∈ˢ g ∧ kpair y z ∈ˢ f)

/-- **Source:** Jech, Chapter 1, p. 11, composition law.
**Statement:** Composite pair membership is equivalent to an intermediate value.
**Proof idea:** The intermediate pairs imply both product bounds; injectivity
recovers the displayed input and output. **Formalization notes:** No range-domain
compatibility is needed until the exact domain theorem. -/
theorem kpair_mem_compose {f g x z : V} :
    kpair x z ∈ˢ compose f g ↔ ∃ y, kpair x y ∈ˢ g ∧ kpair y z ∈ˢ f := by
  constructor
  · intro h
    obtain ⟨_, a, b, he, y, hg, hf⟩ := mem_sep.mp h
    obtain ⟨rfl, rfl⟩ := kpair_inj he
    exact ⟨y, hg, hf⟩
  · rintro ⟨y, hg, hf⟩
    exact mem_sep.mpr
      ⟨kpair_mem_prod.mpr ⟨mem_dom.mpr ⟨y, hg⟩, mem_ran.mpr ⟨y, hf⟩⟩,
        x, z, rfl, y, hg, hf⟩

/-- **Source:** Jech, Chapter 1, p. 11, composition is a function.
**Statement:** Composing functions produces a function.
**Proof idea:** Uniqueness first identifies the intermediate values and then the
outputs. **Formalization notes:** The domain may shrink without compatibility. -/
theorem compose_isFunction {f g : V} (hf : IsFunction f) (hg : IsFunction g) :
    IsFunction (compose f g) := by
  refine ⟨(prod_isRelation _ _).mono sep_subset, ?_⟩
  intro x z w hz hw
  obtain ⟨y, hy, hz⟩ := kpair_mem_compose.mp hz
  obtain ⟨v, hv, hw⟩ := kpair_mem_compose.mp hw
  obtain rfl := hg.2 x y v hy hv
  exact hf.2 y z w hz hw

/-- **Source:** Jech, Chapter 1, p. 11, domain of a composite.
**Statement:** If the inner range lies in the outer domain, the composite has
exactly the inner domain. **Proof idea:** Every inner output then has a related
outer output. **Formalization notes:** The theorem itself applies to relations. -/
theorem dom_compose {f g : V} (h : ran g ⊆ˢ dom f) :
    dom (compose f g) = dom g := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := mem_dom.mp hx
    obtain ⟨y, hy, _⟩ := kpair_mem_compose.mp hz
    exact mem_dom.mpr ⟨y, hy⟩
  · intro hx
    obtain ⟨y, hy⟩ := mem_dom.mp hx
    obtain ⟨z, hz⟩ := mem_dom.mp (h y (mem_ran.mpr ⟨x, hy⟩))
    exact mem_dom.mpr ⟨z, kpair_mem_compose.mpr ⟨y, hy, hz⟩⟩

/-- **Source:** Jech, Chapter 1, p. 11, composite evaluation.
**Statement:** At a member of the inner domain, the value of a compatible
composite is the outer value of the inner value.
**Proof idea:** The two evaluation pairs compose to the desired pair.
**Formalization notes:** Compatibility ensures the outer evaluation is defined. -/
theorem value_compose {f g x : V} (hf : IsFunction f) (hg : IsFunction g)
    (h : ran g ⊆ˢ dom f) (hx : x ∈ˢ dom g) :
    value (compose f g) x = value f (value g x) := by
  apply value_eq_of_pair (compose_isFunction hf hg)
  exact kpair_mem_compose.mpr
    ⟨value g x, pair_value_mem hg hx,
      pair_value_mem hf (h _ (value_mem_ran hg hx))⟩

/-- **Source:** Jech, Chapter 1, p. 11, composition of mappings.
**Statement:** A function from `A` to `B`, followed by one from `B` to `C`,
is a function from `A` to `C`. **Proof idea:** The exact-domain theorem and the
outer range bound give the result. **Formalization notes:** Composition order is
`compose f g`, meaning apply `g` first. -/
theorem compose_isFunctionFrom {f g A B C : V}
    (hf : IsFunctionFrom f B C) (hg : IsFunctionFrom g A B) :
    IsFunctionFrom (compose f g) A C := by
  have h : ran g ⊆ˢ dom f := fun y hy => hf.2.1.symm ▸ hg.2.2 y hy
  refine ⟨compose_isFunction hf.1 hg.1, (dom_compose h).trans hg.2.1, ?_⟩
  intro z hz
  obtain ⟨x, hx⟩ := mem_ran.mp hz
  obtain ⟨y, _, hy⟩ := kpair_mem_compose.mp hx
  exact hf.2.2 z (mem_ran.mpr ⟨y, hy⟩)

/-!
## Images and inverse images

The **direct image** of a set $X$ collects outputs reached from inputs
in $X$:

$$f[X]=\{y:\exists x\in X\ (x,y)\in f\}.$$

Here $f[X]$ is the image notation also commonly written $f\,\text{“}X$ or
$f(X)$; it should not be confused with evaluation at a single input.

Only members of $X\cap\operatorname{dom}(f)$ contribute. Equivalently,
it is the set of their function values. This collection is a subset of
the range, which supplies a bound for Separation.

The **inverse image** of a set $Y$ asks the opposite membership question:

$$f^{-1}(Y)=\{x\in\operatorname{dom}(f):f(x)\in Y\}.$$

It is a subset of the domain. A graph description says that $x$ has an
output $y\in Y$; uniqueness identifies that output with $f(x)$.
Members of $Y$ outside the range have no effect on the inverse image.

<details class="proof" markdown="1">
<summary>Proof of set existence for the image operations</summary>

Because the original graph is a set, its domain and range have already
been constructed as sets. Those two bounds are enough for these image
operations: neither construction needs a new choice of output, and
Separation can filter the bound by the displayed existential condition.

</details>

For a general class function there might be no set representing its
whole range. Establishing a set image in that situation is the role
of Replacement, a distinction that becomes visible in the class version.

An inverse image makes sense for every function, without injectivity.
For $f=\{(a,c),(b,c)\}$ with $a\ne b$, the image of $\{a\}$ is
$\{c\}$, while the inverse image of $\{c\}$ is $\{a,b\}$. Taking
an image and then its inverse image can therefore add other inputs
with the same output. The notation $f^{-1}(Y)$ here denotes a set
operation, not an assertion that $f$ has an inverse function.
-/

/-- **Source:** Jech, Chapter 1, p. 11, direct image.
**Definition:** The image contains outputs related to inputs from `A`.
**Rationale:** Separate from the original graph's range.
**Formalization notes:** The definition permits `A` extending outside the domain. -/
noncomputable def directImage (f A : V) : V :=
  sep (ran f) (fun y => ∃ x, x ∈ˢ A ∧ kpair x y ∈ˢ f)

/-- **Source:** Jech, Chapter 1, p. 11, direct-image membership.
**Statement:** Membership in the image is witnessed by a graph pair with input
in the given set. **Proof idea:** Such a pair already gives range membership.
**Formalization notes:** This relation-image formulation avoids undefined values. -/
theorem mem_directImage {f A y : V} :
    y ∈ˢ directImage f A ↔ ∃ x, x ∈ˢ A ∧ kpair x y ∈ˢ f := by
  constructor
  · exact fun h => (mem_sep.mp h).2
  · rintro ⟨x, hx, hy⟩
    exact mem_sep.mpr ⟨mem_ran.mpr ⟨x, hy⟩, x, hx, hy⟩

/-- **Source:** Jech, Chapter 1, p. 11, inverse image.
**Definition:** The inverse image contains inputs whose related output lies in
`B`. **Rationale:** Separate from the original domain.
**Formalization notes:** This definition is valid even for noninjective functions. -/
noncomputable def inverseImage (f B : V) : V :=
  sep (dom f) (fun x => ∃ y, y ∈ˢ B ∧ kpair x y ∈ˢ f)

/-- **Source:** Jech, Chapter 1, p. 11, inverse-image membership.
**Statement:** An inverse-image member has a graph-related output in the target
set. **Proof idea:** The pair supplies the domain bound automatically.
**Formalization notes:** This statement applies to relations as well. -/
theorem mem_inverseImage {f B x : V} :
    x ∈ˢ inverseImage f B ↔ ∃ y, y ∈ˢ B ∧ kpair x y ∈ˢ f := by
  constructor
  · exact fun h => (mem_sep.mp h).2
  · rintro ⟨y, hy, hx⟩
    exact mem_sep.mpr ⟨mem_dom.mpr ⟨y, hx⟩, y, hy, hx⟩

/-- **Source:** Jech, Chapter 1, p. 11, inverse-image evaluation description.
**Statement:** For a function, inverse-image membership means domain membership
and that its value lies in the target set.
**Proof idea:** A graph witness equals the unique function value.
**Formalization notes:** The domain condition makes Jech's partial evaluation precise. -/
theorem mem_inverseImage_iff_value {f B x : V} (hf : IsFunction f) :
    x ∈ˢ inverseImage f B ↔ x ∈ˢ dom f ∧ value f x ∈ˢ B := by
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := mem_inverseImage.mp hx
    exact ⟨mem_dom.mpr ⟨y, hxy⟩, (value_eq_of_pair hf hxy).symm ▸ hy⟩
  · rintro ⟨hx, hv⟩
    exact mem_inverseImage.mpr ⟨value f x, hv, pair_value_mem hf hx⟩

/-!
## Inverse functions

Every relation has a **reversed relation**, formed by replacing each
pair $(x,y)$ with $(y,x)$. Its domain is the original range and its
range is the original domain. These statements follow by reversing
the pair witnessing either membership.

For the reversal to be a function, each original output must have at
most one original input. That is precisely injectivity. Thus an
injective function has an inverse function on its range, satisfying

$$f^{-1}(f(x))=x\qquad(x\in\operatorname{dom}(f)).$$

<details class="proof" markdown="1">
<summary>Proof of the inverse law</summary>

The graph proof is immediate: $(x,f(x))\in f$ becomes
$(f(x),x)\in f^{-1}$, and uniqueness determines the inverse value.

</details>

If $f$ is a bijection from $A$ to $B$, its inverse is a bijection from
$B$ to $A$.

Without injectivity, the reversal remains a useful relation but need
not be a function. Reversing $\{(a,c),(b,c)\}$ with $a\ne b$ gives
both $(c,a)$ and $(c,b)$, two outputs at one input. This is why inverse
functions require a hypothesis that inverse images do not.
-/

/-- **Source:** Jech, Chapter 1, p. 11, inverse function.
**Definition:** Reverse every pair in a relation.
**Rationale:** A reversed graph is a function when the original function is
injective. **Formalization notes:** The graph is separated from the reversed
range-domain product, with no selector. -/
noncomputable def inverse (f : V) : V :=
  sep (prod (ran f) (dom f))
    (fun p => ∃ x y, kpair x y ∈ˢ f ∧ p = kpair y x)

/-- **Source:** Jech, Chapter 1, p. 11, inverse graph law.
**Statement:** A pair belongs to the inverse precisely when its reversal belongs
to the original relation. **Proof idea:** Pair injectivity recovers the witnesses;
the original pair gives both bounding coordinates.
**Formalization notes:** The law itself does not require injectivity. -/
theorem kpair_mem_inverse {f x y : V} :
    kpair x y ∈ˢ inverse f ↔ kpair y x ∈ˢ f := by
  constructor
  · intro h
    obtain ⟨_, a, b, hf, he⟩ := mem_sep.mp h
    obtain ⟨rfl, rfl⟩ := kpair_inj he
    exact hf
  · intro h
    exact mem_sep.mpr
      ⟨kpair_mem_prod.mpr ⟨mem_ran.mpr ⟨y, h⟩, mem_dom.mpr ⟨x, h⟩⟩,
        y, x, h, rfl⟩

/-- **Source:** Jech, Chapter 1, p. 11, inverse graph.
**Statement:** A reversed graph is a relation.
**Proof idea:** It is a subset of a Cartesian product.
**Formalization notes:** Even a nonfunction has a well-defined inverse relation. -/
theorem inverse_isRelation (f : V) : IsRelation (inverse f) :=
  (prod_isRelation _ _).mono sep_subset

/-- **Source:** Jech, Chapter 1, p. 11, inverse domain.
**Statement:** The domain of the inverse is the original range.
**Proof idea:** Reverse the pair witnessing either membership.
**Formalization notes:** This holds for arbitrary graphs. -/
theorem dom_inverse (f : V) : dom (inverse f) = ran f := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := mem_dom.mp hx
    exact mem_ran.mpr ⟨y, kpair_mem_inverse.mp hy⟩
  · intro hx
    obtain ⟨y, hy⟩ := mem_ran.mp hx
    exact mem_dom.mpr ⟨y, kpair_mem_inverse.mpr hy⟩

/-- **Source:** Jech, Chapter 1, p. 11, inverse range.
**Statement:** The range of the inverse is the original domain.
**Proof idea:** Reverse the pair witnessing either membership.
**Formalization notes:** Together with `dom_inverse` this tracks inverse mappings. -/
theorem ran_inverse (f : V) : ran (inverse f) = dom f := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := mem_ran.mp hx
    exact mem_dom.mpr ⟨y, kpair_mem_inverse.mp hy⟩
  · intro hx
    obtain ⟨y, hy⟩ := mem_dom.mp hx
    exact mem_ran.mpr ⟨y, kpair_mem_inverse.mpr hy⟩

/-- **Source:** Jech, Chapter 1, p. 11, inverse of a one-to-one function.
**Statement:** The inverse of an injective graph is a function.
**Proof idea:** Injectivity of the original graph is single-valuedness after
reversal. **Formalization notes:** The original graph need not be total. -/
theorem inverse_isFunction {f : V} (hi : IsInjective f) :
    IsFunction (inverse f) := by
  refine ⟨inverse_isRelation f, ?_⟩
  intro x y z hy hz
  exact hi y z x (kpair_mem_inverse.mp hy) (kpair_mem_inverse.mp hz)

/-- **Source:** Jech, Chapter 1, p. 11, inverse of a function.
**Statement:** The inverse relation of any function is injective.
**Proof idea:** Shared inverse outputs are shared original inputs, so original
single-valuedness applies. **Formalization notes:** Inverse functionality is separate. -/
theorem inverse_isInjective {f : V} (hf : IsFunction f) :
    IsInjective (inverse f) := by
  intro x y z hx hy
  exact hf.2 z x y (kpair_mem_inverse.mp hx) (kpair_mem_inverse.mp hy)

/-- **Source:** Jech, Chapter 1, p. 11, inverse mapping.
**Statement:** Reversing a bijection from `A` to `B` yields a bijection from `B`
to `A`. **Proof idea:** Domain and range exchange, and functionality and injectivity
exchange. **Formalization notes:** The returned witness is an internal graph. -/
theorem inverse_isBijectionFrom {f A B : V} (hf : IsBijectionFrom f A B) :
    IsBijectionFrom (inverse f) B A := by
  have hr : ran (inverse f) = A := (ran_inverse f).trans hf.1.2.1
  refine ⟨⟨inverse_isFunction hf.2.1, (dom_inverse f).trans hf.2.2,
    fun _ h => hr ▸ h⟩, inverse_isInjective hf.1.1, hr⟩

/-- **Source:** Jech, Chapter 1, p. 11, inverse evaluation.
**Statement:** The inverse of an injective function takes a graph output back
to its input. **Proof idea:** Reverse the graph pair and use uniqueness of inverse
values. **Formalization notes:** Stating a graph pair avoids out-of-domain values. -/
theorem value_inverse_of_pair {f x y : V} (hi : IsInjective f)
    (h : kpair x y ∈ˢ f) : value (inverse f) y = x :=
  value_eq_of_pair (inverse_isFunction hi) (kpair_mem_inverse.mpr h)

/-- **Source:** Jech, Chapter 1, p. 11, direct-image evaluation description.
**Statement:** The image of `A` under a function consists of values at inputs
belonging to both `A` and the domain. **Proof idea:** A graph witness determines
its unique value, and the evaluation pair supplies the converse witness.
**Formalization notes:** The domain condition makes evaluation precise when the
input set is not contained in the function's domain. -/
theorem mem_directImage_iff_value {f A y : V} (hf : IsFunction f) :
    y ∈ˢ directImage f A ↔
      ∃ x, x ∈ˢ A ∧ x ∈ˢ dom f ∧ y = value f x := by
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := mem_directImage.mp hy
    exact ⟨x, hx, mem_dom.mpr ⟨y, hxy⟩, (value_eq_of_pair hf hxy).symm⟩
  · rintro ⟨x, hx, hxd, rfl⟩
    exact mem_directImage.mpr ⟨x, hx, pair_value_mem hf hxd⟩

end Jech.Chapter01
