import Jech.Chapter02.NormalFunctions

/-!
# The Axiom of Regularity

## Following membership downward

A set is **transitive** when every member of a member is again a member:
if $y\in x\in T$, then $y\in T$. Equivalently, every $x\in T$ is a
subset of $T$. A transitive set therefore contains all the objects reached
by following membership downward from any of its members.

**Lemma 6.1.** Every set $S$ is contained in a transitive set. More
precisely, there is a least transitive set containing $S$ as a subset.
It is called the **transitive closure** of $S$, written $\operatorname{TC}(S)$.

Start with $S_0=S$, and repeatedly take unions:

$$S_{n+1}=\bigcup S_n,\qquad
\operatorname{TC}(S)=\bigcup_{n\in\omega}S_n.\tag{6.1}$$

The first layer contains the members of $S$, the next contains their
members, and so on. The sequence itself is an internal function with
domain $\omega$; its range and union are actual sets. This construction
uses the previously proved recursion theorem and does not need a new
application of Regularity.

The convention deserves attention: $S\subseteq\operatorname{TC}(S)$,
but $S\in\operatorname{TC}(S)$ is not asserted. To include the object
$S$ as well as everything below it, take $\operatorname{TC}(\{S\})$.

<details class="proof" markdown="1">
<summary>Proof of the construction and its leastness</summary>

The zero layer shows that the union contains $S$. If $x$ belongs to
layer $S_n$ and $y\in x$, then $y\in\bigcup S_n=S_{n+1}$, so the
union of all layers is transitive. Conversely, if $T$ is transitive and
$S\subseteq T$, induction gives $S_n\subseteq T$ for every $n$:
transitivity keeps every next union inside $T$. Their union is therefore
contained in $T$. This proves leastness, and hence uniqueness.

</details>
-/

namespace Jech.Chapter06

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 6, Lemma 6.1 and equation (6.1), pp. 63–64.
**Definition:** The transitive closure is the union of the range of the
omega sequence of successive unions, beginning with the original set.
**Rationale:** Every finite membership descent appears in some layer.
**Formalization:** Both the sequence graph and its union are internal sets.
**Axiom note:** No substantive Regularity is used in this construction. -/
noncomputable def transitiveClosure (S : V) : V :=
  sequenceSup (omegaIteration sUnion S)

/-- **Source:** Jech, Chapter 6, equation (6.1), p. 63.
**Statement:** Membership in the closure means membership in one of the
finite iterated-union layers. **Proof:** Use the range-union membership
formula and the exact omega domain of the iteration.
**Formalization:** The index belongs to internal omega. -/
theorem mem_transitiveClosure {S x : V} :
    x ∈ˢ transitiveClosure S ↔
      ∃ n, n ∈ˢ (omega : V) ∧ x ∈ˢ value (omegaIteration sUnion S) n := by
  have hs := omegaIteration_sequence sUnion S
  change x ∈ˢ sequenceSup (omegaIteration sUnion S) ↔ _
  rw [mem_sequenceSup hs.2.1, hs.2.2]

/-- **Source:** Jech, Chapter 6, Lemma 6.1, p. 63.
**Statement:** Every set is a subset of its transitive closure.
**Proof:** Its members appear in the zero layer.
**Formalization:** This is inclusion, not membership of the whole set. -/
theorem subset_transitiveClosure (S : V) : S ⊆ˢ transitiveClosure S := by
  intro x hx
  exact mem_transitiveClosure.mpr
    ⟨empty, empty_mem_omega, (omegaIteration_zero sUnion S).symm ▸ hx⟩

/-- **Source:** Jech, Chapter 6, Lemma 6.1, p. 63.
**Statement:** The constructed closure is transitive.
**Proof:** A member of an object in layer n lies in layer n+1.
**Formalization:** The next index is still in internal omega. -/
theorem transitive_transitiveClosure (S : V) : TransitiveSet (transitiveClosure S) := by
  intro x y hx hy
  obtain ⟨n, hn, hxn⟩ := mem_transitiveClosure.mp hx
  apply mem_transitiveClosure.mpr
  refine ⟨vsucc n, vsucc_mem_omega hn, ?_⟩
  rw [omegaIteration_succ sUnion S hn]
  exact mem_sUnion.mpr ⟨x, hxn, hy⟩

/-- **Source:** Jech, Chapter 6, leastness following Lemma 6.1, p. 64.
**Statement:** A transitive superset of S contains its transitive closure.
**Proof:** Natural induction places every iterated union inside that
superset; the union of the layers remains inside it.
**Formalization:** This is the precise least-transitive-superset property. -/
theorem transitiveClosure_minimal {S T : V} (hT : TransitiveSet T)
    (hST : S ⊆ˢ T) : transitiveClosure S ⊆ˢ T := by
  have layers : ∀ n, n ∈ˢ (omega : V) →
      value (omegaIteration sUnion S) n ⊆ˢ T := by
    intro n hn
    apply natural_induction
      (fun n => value (omegaIteration sUnion S) n ⊆ˢ T) _ _ hn
    · rw [omegaIteration_zero]
      exact hST
    · intro m hm ih x hx
      rw [omegaIteration_succ sUnion S hm] at hx
      obtain ⟨y, hy, hxy⟩ := mem_sUnion.mp hx
      exact hT y x (ih y hy) hxy
  intro x hx
  obtain ⟨n, hn, hxn⟩ := mem_transitiveClosure.mp hx
  exact layers n hn x hxn

/-- **Source:** Jech, Chapter 6, Lemma 6.1, p. 63.
**Statement:** Every set has a transitive superset.
**Proof:** The explicit closure supplies both required properties.
**Formalization:** This packages the source's existential statement. -/
theorem transitive_superset_exists (S : V) :
    ∃ T, S ⊆ˢ T ∧ TransitiveSet T :=
  ⟨transitiveClosure S, subset_transitiveClosure S, transitive_transitiveClosure S⟩

/-- **Source:** Jech, Chapter 6, intersection characterization, p. 64.
**Statement:** An object lies in TC(S) exactly when it lies in every
transitive superset of S. **Proof:** Use leastness in one direction and
take TC(S) itself in the other. **Formalization:** The apparent intersection
of a proper class is expressed by a predicate, with the actual bounded
set TC(S) already constructed. -/
theorem mem_transitiveClosure_iff_all {S x : V} :
    x ∈ˢ transitiveClosure S ↔
      ∀ T, TransitiveSet T → S ⊆ˢ T → x ∈ˢ T := by
  constructor
  · intro hx T hT hST
    exact transitiveClosure_minimal hT hST x hx
  · intro h
    exact h _ (transitive_transitiveClosure S) (subset_transitiveClosure S)

/-- **Source:** Jech, Chapter 6, transitive-closure construction, pp. 63–64.
**Statement:** Transitive closure preserves inclusion.
**Proof:** The closure of the larger set is a transitive superset of the
smaller set. **Formalization:** Apply the proved minimality property. -/
theorem transitiveClosure_mono {S T : V} (hST : S ⊆ˢ T) :
    transitiveClosure S ⊆ˢ transitiveClosure T :=
  transitiveClosure_minimal (transitive_transitiveClosure T)
    (fun x hx => subset_transitiveClosure T x (hST x hx))

/-- **Source:** Jech, Chapter 6, leastness of transitive closure, p. 64.
**Statement:** A transitive set equals its transitive closure.
**Proof:** Leastness and the original inclusion give opposite inclusions.
**Formalization:** No nonempty hypothesis is required. -/
theorem transitiveClosure_eq_of_transitive {S : V} (hS : TransitiveSet S) :
    transitiveClosure S = S :=
  Subset.antisymm (transitiveClosure_minimal hS (Subset.refl S))
    (subset_transitiveClosure S)

/-- **Source:** Jech, Chapter 6, transitive-closure convention, p. 64.
**Statement:** The transitive closure of the empty set is empty.
**Proof:** The empty set is already transitive.
**Formalization:** This boundary case distinguishes TC(x) from TC({x}). -/
theorem transitiveClosure_empty : transitiveClosure (empty : V) = empty :=
  transitiveClosure_eq_of_transitive empty_transitive

/-- **Source:** Jech, Chapter 6, leastness of transitive closure, p. 64.
**Statement:** Taking transitive closure a second time changes nothing.
**Proof:** The first closure is transitive.
**Formalization:** This is idempotence of the internal construction. -/
theorem transitiveClosure_idempotent (S : V) :
    transitiveClosure (transitiveClosure S) = transitiveClosure S :=
  transitiveClosure_eq_of_transitive (transitive_transitiveClosure S)

/-!
### Including the starting object

The closure of a singleton has a useful explicit form:

$$\operatorname{TC}(\{S\})=\{S\}\cup\operatorname{TC}(S).$$

Thus it contains the starting object together with every finite descent
below it. This version will provide bounded transitive domains for local
recursion and the precise characterization of hereditary classes.
-/

/-- **Source:** Jech, Chapter 6, transitive closure and Exercise 6.6,
pp. 64, 70. **Statement:** The closure of a singleton is the singleton
union the closure of its member. **Proof:** The displayed union is a
transitive superset of the singleton; conversely the singleton closure
contains S and, by transitivity and leastness, TC(S).
**Formalization:** This retains the source's subset convention for TC. -/
theorem transitiveClosure_singleton (S : V) :
    transitiveClosure (sing S) = binUnion (sing S) (transitiveClosure S) := by
  apply Subset.antisymm
  · apply transitiveClosure_minimal
    · intro x y hx hy
      rcases mem_binUnion.mp hx with hx | hx
      · have he := mem_sing.mp hx
        subst x
        exact mem_binUnion.mpr (Or.inr (subset_transitiveClosure S y hy))
      · exact mem_binUnion.mpr
          (Or.inr (transitive_transitiveClosure S x y hx hy))
    · intro x hx
      exact mem_binUnion.mpr (Or.inl hx)
  · have hS : S ∈ˢ transitiveClosure (sing S) :=
      subset_transitiveClosure (sing S) S (mem_sing.mpr rfl)
    have hsub : S ⊆ˢ transitiveClosure (sing S) :=
      fun x hx => transitive_transitiveClosure (sing S) S x hS hx
    intro x hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact subset_transitiveClosure (sing S) x hx
    · exact transitiveClosure_minimal (transitive_transitiveClosure (sing S)) hsub x hx

end Jech.Chapter06
