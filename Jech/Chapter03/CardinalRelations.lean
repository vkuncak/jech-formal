import Jech.Chapter02.NormalFunctions
import Jech.Chapter02.OrderIsomorphisms

/-!
# Comparing sizes by mappings

## Forgetting the order

Two sets have the same **cardinality** when there is a bijection between
them. A bijection matches each element of either set with exactly one
element of the other. Any ordering the sets may carry is irrelevant to
this comparison. In particular, two different ordinal order types can
have the same cardinality.

For now the notation $|A|=|B|$ abbreviates the existence of such a
bijection; it does not require constructing a set of all sets of that
size. Later, for well-orderable sets, we shall choose the least
equinumerous ordinal as a cardinal representative.

**Equation (3.1).** Equinumerosity is an equivalence relation. The
identity matches a set with itself, an inverse reverses a matching,
and composition combines two matchings.

**Equation (3.2).** We write $|A|\leq|B|$ when there is an injection
from $A$ into $B$. This map need not use every element of $B$.
We write $|A|<|B|$ when such an injection exists but no bijection does.
Composition makes the weak comparison transitive. The difficult
antisymmetry assertion is the Cantor–Bernstein theorem below.

The formal witnesses are the internal function graphs of Chapter 1.
External assignments appear only when describing a map whose graph is
then constructed by the established Replacement bridge.
-/

namespace Jech.Chapter03

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 3, equation (3.2), p. 27.
**Definition:** An injection from `A` to `B` is a single-valued internal
graph with domain `A`, range contained in `B`, and injective values.
**Rationale:** This packages exactly the mapping used to compare sizes.
**Formalization:** Reuses the Chapter 1 function and injectivity predicates. -/
def IsInjectionFrom (f A B : V) : Prop :=
  IsFunctionFrom f A B ∧ IsInjective f

/-- **Source:** Jech, Chapter 3, equation (3.1), p. 27.
**Definition:** Two sets are equinumerous when an internal bijection joins
them. **Rationale:** This expresses equality of sizes before choosing
cardinal representatives. **Formalization:** No equivalence class of all
equinumerous sets is asserted to be a set. -/
def EquinumerousSets (A B : V) : Prop :=
  ∃ f, IsBijectionFrom f A B

/-- **Source:** Jech, Chapter 3, equation (3.2), p. 27.
**Definition:** The cardinality of `A` is at most that of `B` when an
internal injection from `A` to `B` exists.
**Rationale:** Unused codomain elements are permitted.
**Formalization:** This is a relation between arbitrary internal sets. -/
def CardinalLE (A B : V) : Prop := ∃ f, IsInjectionFrom f A B

/-- **Source:** Jech, Chapter 3, strict comparison after equation (3.2),
p. 27. **Definition:** Strict comparison is an injection together with the
absence of a bijection. **Rationale:** The negative condition distinguishes
strictly different sizes. **Formalization:** The negation stroke in the
source is essential and is retained. -/
def CardinalLT (A B : V) : Prop := CardinalLE A B ∧ ¬ EquinumerousSets A B

/-- **Source:** Jech, Chapter 3, injections in equation (3.2), p. 27.
**Statement:** An injective assignment on a carrier has an internal injection
graph into its stated bound. **Proof:** Combine the function graph and graph
injectivity theorems. **Formalization:** This is an explicit assignment-to-set
bridge, using the semantic Replacement operation already documented. -/
theorem graph_isInjectionFrom {A B : V} {F : V → V}
    (hm : ∀ x, x ∈ˢ A → F x ∈ˢ B)
    (hi : ∀ x y, x ∈ˢ A → y ∈ˢ A → F x = F y → x = y) :
    IsInjectionFrom (graph A F) A B :=
  ⟨graph_isFunctionFrom hm, graph_isInjective hi⟩

/-- **Source:** Jech, Chapter 3, injective mappings, p. 27.
**Statement:** Equal values of an injection on its domain have equal inputs.
**Proof:** Its two evaluation pairs have the same second coordinate.
**Formalization:** Domain membership is explicit; totalized values outside
the graph domain do not enter the assertion. -/
theorem IsInjectionFrom.value_injective {f A B x y : V}
    (hf : IsInjectionFrom f A B) (hx : x ∈ˢ A) (hy : y ∈ˢ A)
    (he : value f x = value f y) : x = y := by
  have hpx := pair_value_mem hf.1.1 (hf.1.2.1.symm ▸ hx)
  have hpy := pair_value_mem hf.1.1 (hf.1.2.1.symm ▸ hy)
  rw [← he] at hpy
  exact hf.2 x y _ hpx hpy

/-- **Source:** Jech, Chapter 3, transitivity of (3.2), p. 27.
**Statement:** A composite of injections is an injection between the
corresponding carriers. **Proof:** Equal outputs identify the intermediate
values and then the original inputs.
**Formalization:** Composition is the internal graph operation. -/
theorem IsInjectionFrom.comp {f g A B C : V}
    (hg : IsInjectionFrom g B C) (hf : IsInjectionFrom f A B) :
    IsInjectionFrom (compose g f) A C := by
  refine ⟨compose_isFunctionFrom hg.1 hf.1, ?_⟩
  intro x y z hx hy
  obtain ⟨p, hxp, hpz⟩ := kpair_mem_compose.mp hx
  obtain ⟨q, hyq, hqz⟩ := kpair_mem_compose.mp hy
  obtain rfl := hg.2 p q z hpz hqz
  exact hf.2 x y p hxp hyq

/-- **Source:** Jech, Chapter 3, equivalence relation (3.1), p. 27.
**Statement:** Every set is equinumerous with itself.
**Proof:** Its identity graph is a bijection.
**Formalization:** Reuses the internal identity graph from Chapter 2. -/
theorem EquinumerousSets.refl (A : V) : EquinumerousSets A A :=
  ⟨identityOrderMap A, identityOrderMap_bijective A⟩

/-- **Source:** Jech, Chapter 3, equivalence relation (3.1), p. 27.
**Statement:** Equinumerosity is symmetric.
**Proof:** Reverse the pairs of a witnessing bijection.
**Formalization:** The inverse graph has the swapped domain and range. -/
theorem EquinumerousSets.symm {A B : V} (h : EquinumerousSets A B) :
    EquinumerousSets B A := by
  obtain ⟨f, hf⟩ := h
  exact ⟨Jech.Chapter01.inverse f, inverse_isBijectionFrom hf⟩

/-- **Source:** Jech, Chapter 3, equivalence relation (3.1), p. 27.
**Statement:** Equinumerosity is transitive.
**Proof:** Compose the two witnessing bijections.
**Formalization:** The witness remains a set-coded graph. -/
theorem EquinumerousSets.trans {A B C : V} (hAB : EquinumerousSets A B)
    (hBC : EquinumerousSets B C) : EquinumerousSets A C := by
  obtain ⟨f, hf⟩ := hAB
  obtain ⟨g, hg⟩ := hBC
  exact ⟨compose g f, compose_isBijectionFrom hg hf⟩

/-- **Source:** Jech, Chapter 3, equations (3.1)–(3.2), p. 27.
**Statement:** Equinumerosity implies weak cardinal comparison.
**Proof:** Forget the surjectivity part of a bijection.
**Formalization:** No choice of a new map is made. -/
theorem EquinumerousSets.cardinalLE {A B : V} (h : EquinumerousSets A B) :
    CardinalLE A B := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf.1, hf.2.1⟩

/-- **Source:** Jech, Chapter 3, equation (3.2), p. 27.
**Statement:** Weak cardinal comparison is reflexive.
**Proof:** Use the identity bijection as an injection.
**Formalization:** Applies to every internal set. -/
theorem CardinalLE.refl (A : V) : CardinalLE A A :=
  (EquinumerousSets.refl A).cardinalLE

/-- **Source:** Jech, Chapter 3, transitivity of equation (3.2), p. 27.
**Statement:** Weak cardinal comparison is transitive.
**Proof:** Compose witnessing injections.
**Formalization:** No well-orderability or cardinal representative is needed. -/
theorem CardinalLE.trans {A B C : V} (hAB : CardinalLE A B)
    (hBC : CardinalLE B C) : CardinalLE A C := by
  obtain ⟨f, hf⟩ := hAB
  obtain ⟨g, hg⟩ := hBC
  exact ⟨compose g f, hg.comp hf⟩

/-- **Source:** Jech, Chapter 3, elementary cardinal comparisons, pp. 27–29.
**Statement:** A subset has cardinality at most that of its containing set.
**Proof:** The identity assignment on the subset is an injection into the
larger carrier. **Formalization:** Builds the actual restricted identity graph. -/
theorem cardinalLE_of_subset {A B : V} (hAB : A ⊆ˢ B) : CardinalLE A B :=
  ⟨graph A (fun x => x), graph_isInjectionFrom hAB (fun _ _ _ _ he => he)⟩

/-- **Source:** Jech, Chapter 3, dependence only on cardinalities, pp. 27–28.
**Statement:** Replacing either set by an equinumerous set preserves the
weak comparison. **Proof:** Compose with the witnessing bijections and their
inverses. **Formalization:** This justifies the representative-free notation. -/
theorem cardinalLE_congr {A A' B B' : V} (hA : EquinumerousSets A A')
    (hB : EquinumerousSets B B') : CardinalLE A B ↔ CardinalLE A' B' := by
  constructor
  · intro h
    exact hA.symm.cardinalLE.trans (h.trans hB.cardinalLE)
  · intro h
    exact hA.cardinalLE.trans (h.trans hB.symm.cardinalLE)

/-- **Source:** Jech, Chapter 3, equation (3.1), p. 27, representation bridge.
**Statement:** Internal equinumerosity agrees with the foundation's external
assignment formulation. **Proof:** The Chapter 1 bridge converts a bijection
graph to its evaluation assignment and conversely.
**Formalization:** This does not assert that all class assignments are first-order
definable; it records the semantic scope of the chosen foundation. -/
theorem equinumerousSets_iff_assignment {A B : V} :
    EquinumerousSets A B ↔ Equinumerous (Mem (V := V)) A B :=
  hasSize_iff_equinumerous

/-!
## Theorem 3.1: every power set is strictly larger

**Statement.** For every set $X$,

$$|X|<|\mathcal P(X)|.$$

The weak inequality is easy: send each $x$ to the singleton $\{x\}$.
Different elements have different singletons. The substantial assertion
is that no enumeration of subsets by the elements of $X$ can include
every subset. This remains true whether $X$ is finite, infinite, or empty.

<details class="proof" markdown="1">
<summary>Cantor's diagonal argument</summary>

Given $f:X\to\mathcal P(X)$, form

$$D=\{x\in X:x\notin f(x)\}.$$

Separation makes $D$ a subset of $X$, so $D\in\mathcal P(X)$.
Suppose $f(z)=D$ for some $z\in X$. The defining property of $D$
then says $z\in D$ exactly when $z\notin D$. Either possible truth
value contradicts itself. Therefore $D$ is absent from the range of
$f$, and $f$ cannot be onto.

In particular, there is no bijection from $X$ to its power set. Together
with the singleton injection, this proves the strict cardinal inequality.
The proof uses a proposed map to construct the subset it misses; it never
tries to enumerate all subsets in advance.

</details>
-/

/-- **Source:** Jech, Chapter 3, proof of Theorem 3.1, pp. 27–28.
**Statement:** The singleton graph injects any set into its power set.
**Proof:** A singleton of a carrier member is a subset of the carrier,
and equal singletons have equal members.
**Formalization:** Both the graph and power set are internal sets. -/
theorem singleton_isInjection (X : V) :
    IsInjectionFrom (graph X sing) X (power X) := by
  apply graph_isInjectionFrom
  · intro x hx
    apply mem_power.mpr
    intro z hz
    exact (mem_sing.mp hz).symm ▸ hx
  · intro x y _ _ he
    exact sing_inj he

/-- **Source:** Jech, Chapter 3, Cantor's diagonal argument in Theorem 3.1,
p. 27. **Statement:** Every function from a set to its power set misses a
subset. **Proof:** Its diagonal Separation subset cannot be its value at
any input. **Formalization:** The conclusion states actual nonmembership
in the internal graph range, and includes empty domains. -/
theorem cantor_diagonal {X f : V} (hf : IsFunctionFrom f X (power X)) :
    ∃ D, D ∈ˢ power X ∧ ¬ D ∈ˢ ran f := by
  classical
  let D := sep X (fun x => ¬ x ∈ˢ value f x)
  refine ⟨D, mem_power.mpr sep_subset, ?_⟩
  intro hD
  obtain ⟨z, hz⟩ := mem_ran.mp hD
  have hzX : z ∈ˢ X := hf.2.1 ▸ mem_dom.mpr ⟨D, hz⟩
  have he : value f z = D := value_eq_of_pair hf.1 hz
  by_cases h : z ∈ˢ D
  · have hn := (mem_sep.mp h).2
    exact hn (he.symm ▸ h)
  · apply h
    apply mem_sep.mpr
    exact ⟨hzX, fun hv => h (he ▸ hv)⟩

/-- **Source:** Jech, Chapter 3, Theorem 3.1 (Cantor), pp. 27–28.
**Statement:** Every set has strictly smaller cardinality than its power
set. **Proof:** The singleton injection gives the weak comparison, while
the diagonal theorem rules out every possible bijection.
**Formalization:** States the exact source inequality for arbitrary sets. -/
theorem cantor (X : V) : CardinalLT X (power X) := by
  refine ⟨⟨graph X sing, singleton_isInjection X⟩, ?_⟩
  rintro ⟨f, hf⟩
  obtain ⟨D, hD, hn⟩ := cantor_diagonal hf.1
  exact hn (hf.2.2.symm ▸ hD)

/-!
## Theorem 3.2: injections both ways give a bijection

**Statement (Cantor–Bernstein).** If $|A|\leq|B|$ and
$|B|\leq|A|$, then $|A|=|B|$.

An injection in each direction may leave many elements unused. Simply
composing the maps gives an injective map back into the original set,
not necessarily a bijection between the two sets. The proof reorganizes
which map to use on which part of the domain.

### The nested-set problem

First suppose $B\subseteq A$ and an injection $f:A\to B$ is given.
Begin with the elements $A\setminus B$ that cannot be left in place.
If we move these by $f$, their destinations must also move; otherwise
the same output would be assigned twice. Continue this requirement
through the natural-number stages. The resulting moving part is

$$T=\bigcup_{n<\omega} f^n[A\setminus B].$$

Here $f^0[C]=C$ and $f^{n+1}[C]=f[f^n[C]]$ denote iterated images,
not powers in cardinal arithmetic. The set $T$ contains the original
excess and is closed under $f$. Every member of $T$ is either in the
original excess or is the image of an earlier member of $T$.

<details class="proof" markdown="1">
<summary>Proof of the moving-part properties</summary>

Use the omega-iteration construction from Chapter 2, with the rule
$C\mapsto f[C]$, and take the union of its range. This is a set.
Its zero term contains the initial excess. A member occurring at stage
$n$ has its image at stage $n+1$, which proves closure. Conversely,
every occurrence is either at stage zero or at a positive natural
stage, which has a predecessor. These are the two alternatives above.

Every stage is a subset of $A$: this holds initially and is preserved
by the image rule because $f[A]\subseteq B\subseteq A$.

</details>
-/

/-- **Source:** Jech, Chapter 3, iterative construction in Theorem 3.2,
p. 28. **Definition:** The orbit closure is the union of the finite iterated
images of a starting set under an assignment.
**Rationale:** This collects exactly the elements that must move in the
Cantor–Bernstein construction. **Formalization:** A set-coded omega sequence
collects the stages; the assignment-image step is an explicit semantic
Replacement bridge, with no image of a proper class. -/
noncomputable def orbitClosure (C : V) (F : V → V) : V :=
  sequenceSup (omegaIteration (fun S => image F S) C)

/-- **Source:** Jech, Chapter 3, iterative construction in Theorem 3.2,
p. 28. **Statement:** Orbit-closure membership means occurrence in a finite
iteration stage. **Proof:** Expand the sequence supremum membership formula.
**Formalization:** The stage is an internal natural-number position. -/
theorem mem_orbitClosure {C x : V} {F : V → V} :
    x ∈ˢ orbitClosure C F ↔ ∃ n, n ∈ˢ (omega : V) ∧
      x ∈ˢ value (omegaIteration (fun S => image F S) C) n := by
  have hs := omegaIteration_sequence (fun S => image F S) C
  rw [orbitClosure, mem_sequenceSup hs.2.1, hs.2.2]

/-- **Source:** Jech, Chapter 3, iterative construction in Theorem 3.2,
p. 28. **Statement:** Every starting member belongs to the orbit closure.
**Proof:** It occurs at stage zero.
**Formalization:** Uses the initial equation of the internal omega iteration. -/
theorem subset_orbitClosure (C : V) (F : V → V) : C ⊆ˢ orbitClosure C F := by
  intro x hx
  apply mem_orbitClosure.mpr
  refine ⟨empty, empty_mem_omega, ?_⟩
  rw [omegaIteration_zero]
  exact hx

/-- **Source:** Jech, Chapter 3, iterative construction in Theorem 3.2,
p. 28. **Statement:** The orbit closure is closed under its assignment.
**Proof:** Move an occurrence at stage `n` to stage `n+1`.
**Formalization:** Both stages are members of internal omega. -/
theorem orbitClosure_step {C x : V} {F : V → V}
    (hx : x ∈ˢ orbitClosure C F) : F x ∈ˢ orbitClosure C F := by
  obtain ⟨n, hn, hx⟩ := mem_orbitClosure.mp hx
  apply mem_orbitClosure.mpr
  refine ⟨vsucc n, vsucc_mem_omega hn, ?_⟩
  rw [omegaIteration_succ _ _ hn]
  exact mem_image.mpr ⟨x, hx, rfl⟩

/-- **Source:** Jech, Chapter 3, iterative construction in Theorem 3.2,
p. 28. **Statement:** Every closure member is a starting member or an image
of another closure member, and both alternatives give closure membership.
**Proof:** Split the witnessing natural stage into zero or successor.
**Formalization:** This is the exact decomposition used to prove surjectivity. -/
theorem orbitClosure_unfold {C x : V} {F : V → V} :
    x ∈ˢ orbitClosure C F ↔ x ∈ˢ C ∨
      ∃ y, y ∈ˢ orbitClosure C F ∧ x = F y := by
  classical
  constructor
  · intro hx
    obtain ⟨n, hn, hx⟩ := mem_orbitClosure.mp hx
    by_cases he : n = empty
    · rw [he, omegaIteration_zero] at hx
      exact Or.inl hx
    · obtain ⟨m, hm, he⟩ := natural_is_successor hn he
      rw [he, omegaIteration_succ _ _ hm] at hx
      obtain ⟨y, hy, heq⟩ := mem_image.mp hx
      exact Or.inr ⟨y, mem_orbitClosure.mpr ⟨m, hm, hy⟩, heq⟩
  · intro hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact subset_orbitClosure C F x hx
    · exact orbitClosure_step hy

/-- **Source:** Jech, Chapter 3, bounds on the stages in Theorem 3.2, p. 28.
**Statement:** All finite iterated images stay in any set that contains
the start and is preserved by the assignment.
**Proof:** Natural induction uses the image membership law.
**Formalization:** The domain of the iteration is internal omega. -/
theorem omegaIteration_image_subset {C A : V} {F : V → V}
    (hCA : C ⊆ˢ A) (hF : ∀ x, x ∈ˢ A → F x ∈ˢ A)
    {n : V} (hn : n ∈ˢ (omega : V)) :
    value (omegaIteration (fun S => image F S) C) n ⊆ˢ A := by
  apply natural_induction (fun n => value (omegaIteration (fun S => image F S) C) n ⊆ˢ A) _ _ hn
  · rw [omegaIteration_zero]
    exact hCA
  · intro n hn ih
    rw [omegaIteration_succ _ _ hn]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact hF x (ih x hx)

/-- **Source:** Jech, Chapter 3, bounds on the moving part in Theorem 3.2,
p. 28. **Statement:** The orbit closure lies in any invariant bound containing
the start. **Proof:** Every member occurs in a stage with that bound.
**Formalization:** No ambient universe is used as a collection bound. -/
theorem orbitClosure_subset {C A : V} {F : V → V} (hCA : C ⊆ˢ A)
    (hF : ∀ x, x ∈ˢ A → F x ∈ˢ A) : orbitClosure C F ⊆ˢ A := by
  intro x hx
  obtain ⟨n, hn, hx⟩ := mem_orbitClosure.mp hx
  exact omegaIteration_image_subset hCA hF hn x hx

/-!
### Moving exactly the necessary elements

Define a map on $A$ by

$$h(x)=\begin{cases}f(x),&x\in T,\\x,&x\notin T.\end{cases}$$

**Claim.** This is a bijection from $A$ onto $B$.

<details class="proof" markdown="1">
<summary>Proof of the nested-set bijection</summary>

The values lie in $B$. On $T$ this follows from the mapping property of
$f$. Outside $T$, a point of $A$ must belong to $B$, because all of
$A\setminus B$ lies in $T$.

For injectivity, two points in $T$ are distinguished by $f$, and two
points outside $T$ are unchanged. A moved point cannot collide with an
unmoved point: its image belongs to $T$ by closure, whereas an unmoved
point lies outside $T$.

For surjectivity, fix $b\in B$. If $b\notin T$, it is its own
preimage. If $b\in T$, it cannot be in the starting excess
$A\setminus B$. The closure decomposition therefore gives
$b=f(x)$ for some $x\in T$. This $x$ is a preimage under $h$.

</details>
-/

/-- **Source:** Jech, Chapter 3, piecewise bijection in Theorem 3.2, p. 28.
**Definition:** Move points in the iterated excess by `f` and leave all
other points fixed. **Rationale:** This is the source's nested-set bijection.
**Formalization:** The assignment is collected as a graph on the full domain. -/
noncomputable def bernsteinSandwichMap (A B f : V) : V := by
  classical
  exact graph A (fun x => if x ∈ˢ orbitClosure (diff A B) (value f)
    then value f x else x)

/-- **Source:** Jech, Chapter 3, nested-set case of Theorem 3.2, p. 28.
**Statement:** If `B⊆A` and `A` injects into `B`, the piecewise moving-part
graph is a bijection from `A` onto `B`.
**Proof:** Closure of the moving part separates the two injectivity cases;
its start-or-image decomposition supplies every codomain preimage.
**Formalization:** No arbitrary choice of preimages is made. -/
theorem bernstein_sandwich {A B f : V} (hBA : B ⊆ˢ A)
    (hf : IsInjectionFrom f A B) :
    IsBijectionFrom (bernsteinSandwichMap A B f) A B := by
  classical
  let T := orbitClosure (diff A B) (value f)
  let H := fun x : V => if x ∈ˢ T then value f x else x
  have hTA : T ⊆ˢ A := orbitClosure_subset
    (fun _ hx => (mem_diff.mp hx).1)
    (fun x hx => hBA _ (function_value_mem hf.1 hx))
  have hout : ∀ x, x ∈ˢ A → ¬ x ∈ˢ T → x ∈ˢ B := by
    intro x hx hxt
    apply Classical.byContradiction
    intro hxb
    exact hxt (subset_orbitClosure (diff A B) (value f) x (mem_diff.mpr ⟨hx, hxb⟩))
  change IsBijectionFrom (graph A H) A B
  apply graph_isBijectionFrom
  · intro x hx
    by_cases ht : x ∈ˢ T
    · rw [show H x = value f x from ite_eq_left ht]
      exact function_value_mem hf.1 hx
    · rw [show H x = x from ite_eq_right ht]
      exact hout x hx ht
  · intro x y hx hy he
    by_cases hxt : x ∈ˢ T <;> by_cases hyt : y ∈ˢ T
    · rw [show H x = value f x from ite_eq_left hxt,
        show H y = value f y from ite_eq_left hyt] at he
      exact hf.value_injective hx hy he
    · rw [show H x = value f x from ite_eq_left hxt,
        show H y = y from ite_eq_right hyt] at he
      exact (hyt (he ▸ orbitClosure_step hxt)).elim
    · rw [show H x = x from ite_eq_right hxt,
        show H y = value f y from ite_eq_left hyt] at he
      exact (hxt (he.symm ▸ orbitClosure_step hyt)).elim
    · exact (show H x = x from ite_eq_right hxt).symm.trans
        (he.trans (show H y = y from ite_eq_right hyt))
  · intro y hy
    by_cases hyt : y ∈ˢ T
    · rcases orbitClosure_unfold.mp hyt with hstart | ⟨x, hxt, hyx⟩
      · exact ((mem_diff.mp hstart).2 hy).elim
      · exact ⟨x, hTA x hxt, (show H x = value f x from ite_eq_left hxt).trans hyx.symm⟩
    · exact ⟨y, hBA y hy, ite_eq_right hyt⟩

/-!
### Why this is the book's construction

Jech writes $A_0=A$, $B_0=B$ and iterates the same injection on each
set. An injective map preserves set difference on its domain, so

$$f^n[A\setminus B]=A_n\setminus B_n.$$

Thus the moving part just constructed is exactly the union of the
differences used in the printed proof. The equality below verifies this
correspondence at every natural stage.

<details class="proof" markdown="1">
<summary>Proof of the stage correspondence</summary>

For subsets $C,D$ of the injection's domain,
$f[C\setminus D]=f[C]\setminus f[D]$. If $f(x)$ with $x\in C$
also belonged to $f[D]$, injectivity would force $x\in D$; this proves
one direction. In the other direction, a preimage in $C$ cannot lie in
$D$ if its image is absent from $f[D]$. Natural induction now applies
this identity at every stage. The invariant bound ensures that each
stage stays in the domain where injectivity holds.

</details>
-/

/-- **Source:** Jech, Chapter 3, difference stages in Theorem 3.2, p. 28.
**Statement:** An injective assignment preserves the difference of two
subsets of its carrier. **Proof:** Equality of two outputs identifies their
preimages, so membership in the image of the removed set is equivalent to
membership of the original input in that set.
**Formalization:** Carrier-restricted injectivity is sufficient. -/
theorem image_diff_of_injective {A C D : V} {F : V → V}
    (hC : C ⊆ˢ A) (hD : D ⊆ˢ A)
    (hinj : ∀ x y, x ∈ˢ A → y ∈ˢ A → F x = F y → x = y) :
    image F (diff C D) = diff (image F C) (image F D) := by
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨hxC, hxnD⟩ := mem_diff.mp hx
    refine mem_diff.mpr ⟨mem_image.mpr ⟨x, hxC, rfl⟩, ?_⟩
    intro hDmem
    obtain ⟨y, hy, he⟩ := mem_image.mp hDmem
    have heq := hinj x y (hC x hxC) (hD y hy) he
    exact hxnD (heq.symm ▸ hy)
  · intro hz
    obtain ⟨hzC, hznD⟩ := mem_diff.mp hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hzC
    apply mem_image.mpr
    refine ⟨x, mem_diff.mpr ⟨hx, ?_⟩, rfl⟩
    intro hxD
    exact hznD (mem_image.mpr ⟨x, hxD, rfl⟩)

/-- **Source:** Jech, Chapter 3, the displayed sequences in Theorem 3.2,
p. 28. **Statement:** Iterating an injective assignment on a difference
gives the difference of the two iterated sets, at every natural stage.
**Proof:** Natural induction applies the image-difference identity inside
the invariant carrier. **Formalization:** This proves exact correspondence
with the source's two-sequence presentation of the moving part. -/
theorem iteration_difference {A B : V} {F : V → V} (hBA : B ⊆ˢ A)
    (hF : ∀ x, x ∈ˢ A → F x ∈ˢ A)
    (hinj : ∀ x y, x ∈ˢ A → y ∈ˢ A → F x = F y → x = y)
    {n : V} (hn : n ∈ˢ (omega : V)) :
    value (omegaIteration (fun S => image F S) (diff A B)) n =
      diff (value (omegaIteration (fun S => image F S) A) n)
        (value (omegaIteration (fun S => image F S) B) n) := by
  apply natural_induction (fun n =>
    value (omegaIteration (fun S => image F S) (diff A B)) n =
      diff (value (omegaIteration (fun S => image F S) A) n)
        (value (omegaIteration (fun S => image F S) B) n)) _ _ hn
  · rw [omegaIteration_zero, omegaIteration_zero, omegaIteration_zero]
  · intro n hn ih
    rw [omegaIteration_succ _ _ hn, omegaIteration_succ _ _ hn,
      omegaIteration_succ _ _ hn, ih]
    exact image_diff_of_injective
      (omegaIteration_image_subset (Subset.refl A) hF hn)
      (omegaIteration_image_subset hBA hF hn) hinj

/-!
### Returning to arbitrary sets

<details class="proof" markdown="1">
<summary>Completion of the Cantor–Bernstein proof</summary>

Let $f:A\to B$ and $g:B\to A$ be injections. Put
$B'=g[B]\subseteq A$. The graph $g$ is a bijection from $B$ onto
$B'$, and $g\circ f$ injects $A$ into $B'$. Apply the nested-set
construction to obtain a bijection $A\to B'$. Composing it with the
inverse of $g$ gives the required bijection $A\to B$.

All inverses used here come from injective maps, so every preimage is
uniquely determined. The proof uses no set-theoretic Choice principle.
The formal implementation uses classical logic and the established
semantic graph/Replacement bridges, whose scope remains recorded in the
dependency audit.

</details>
-/

/-- **Source:** Jech, Chapter 3, reduction in Theorem 3.2, p. 28.
**Statement:** An injection is a bijection onto its own range.
**Proof:** Replace the codomain bound by the exact graph range.
**Formalization:** The graph and its domain are unchanged. -/
theorem IsInjectionFrom.toRange {f A B : V} (hf : IsInjectionFrom f A B) :
    IsBijectionFrom f A (ran f) :=
  ⟨⟨hf.1.1, hf.1.2.1, Subset.refl _⟩, hf.2, rfl⟩

/-- **Source:** Jech, Chapter 3, Theorem 3.2 (Cantor–Bernstein), p. 28.
**Statement:** Internal injections in both directions yield an internal
bijection. **Proof:** Identify the second carrier with its image in the
first, apply the proved nested-set construction, then invert that
identification. **Formalization:** This is the full theorem for arbitrary
sets, with no well-orderability or Choice premise. -/
theorem cantor_bernstein {A B : V} (hAB : CardinalLE A B)
    (hBA : CardinalLE B A) : EquinumerousSets A B := by
  obtain ⟨f, hf⟩ := hAB
  obtain ⟨g, hg⟩ := hBA
  have hgr := hg.toRange
  have hcomp : IsInjectionFrom (compose g f) A (ran g) :=
    (show IsInjectionFrom g B (ran g) from ⟨hgr.1, hgr.2.1⟩).comp hf
  have hs := bernstein_sandwich hg.1.2.2 hcomp
  exact ⟨compose (Jech.Chapter01.inverse g)
    (bernsteinSandwichMap A (ran g) (compose g f)),
    compose_isBijectionFrom (inverse_isBijectionFrom hgr) hs⟩

/-- **Source:** Jech, Chapter 3, partial-order consequence of Theorem 3.2,
pp. 27–28. **Statement:** Two sets have the same cardinality exactly when
each injects into the other. **Proof:** One direction forgets surjectivity
of a bijection and its inverse; the other is Cantor–Bernstein.
**Formalization:** Antisymmetry concerns cardinalities, not equality of the
underlying sets. -/
theorem equinumerousSets_iff_cardinalLE {A B : V} :
    EquinumerousSets A B ↔ CardinalLE A B ∧ CardinalLE B A :=
  ⟨fun h => ⟨h.cardinalLE, h.symm.cardinalLE⟩,
    fun h => cantor_bernstein h.1 h.2⟩

/-- **Source:** Jech, Chapter 3, strict comparison and Theorem 3.2,
pp. 27–28. **Statement:** Strict comparison is equivalent to an injection
forward and no injection backward. **Proof:** A backward injection would
combine with the forward one to give a bijection; a bijection supplies a
backward injection. **Formalization:** No cardinal comparability is assumed. -/
theorem cardinalLT_iff {A B : V} :
    CardinalLT A B ↔ CardinalLE A B ∧ ¬ CardinalLE B A := by
  constructor
  · rintro ⟨h, hn⟩
    exact ⟨h, fun hr => hn (cantor_bernstein h hr)⟩
  · rintro ⟨h, hn⟩
    exact ⟨h, fun he => hn he.symm.cardinalLE⟩

/-- **Source:** Jech, Chapter 3, strict partial ordering of sizes, p. 28.
**Statement:** No set is strictly smaller in cardinality than itself.
**Proof:** Its identity is a bijection.
**Formalization:** This is irreflexivity of the cardinal-size relation. -/
theorem CardinalLT.irrefl (A : V) : ¬ CardinalLT A A :=
  fun h => h.2 (EquinumerousSets.refl A)

/-- **Source:** Jech, Chapter 3, strict partial ordering of sizes, p. 28.
**Statement:** Strict cardinal comparison is transitive.
**Proof:** Compose forward injections. A reverse injection would, after
composition, contradict one of the given strict comparisons.
**Formalization:** The proof works even when unrelated sets are incomparable. -/
theorem CardinalLT.trans {A B C : V} (hAB : CardinalLT A B)
    (hBC : CardinalLT B C) : CardinalLT A C := by
  apply cardinalLT_iff.mpr
  refine ⟨hAB.1.trans hBC.1, ?_⟩
  intro hCA
  exact (cardinalLT_iff.mp hAB).2 (hBC.1.trans hCA)

end Jech.Chapter03
