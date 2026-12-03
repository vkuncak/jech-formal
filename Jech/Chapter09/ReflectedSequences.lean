import Jech.Chapter09.ReflectionClosure

/-!
# A long sequence with one external comparison point

Having obtained a reflection set $A$ of size $2^\lambda$, the source
chooses a point $u$ outside $A$. It then constructs distinct points
$x_\alpha\in A$ for $\alpha<\lambda^+$. At each stage the new point
has the same profile as $u$ on all finite configurations drawn from
the previously chosen points.

The earlier range has size at most $\lambda$, since its index ordinal
is below $\lambda^+$. The reflection property therefore applies.
Choose the least suitable point of the original ordinal source.
The rule requires it to be outside the earlier range, proving that the
whole actual sequence graph is injective.

The points need not appear in their inherited ordinal order inside
$A$. Their **construction indices** supply the order needed in the
next argument. Keeping these two orders distinct is essential: the
profile requirement concerns earlier constructed points, not necessarily
smaller ordinals in the original source.

<details class="proof" markdown="1">
<summary>The recursive invariant and its color equation</summary>

At stage $\alpha$, the earlier history is the internal graph on
$\alpha$, and its range is the corresponding Replacement image.
Induction puts that range inside $A$. Its cardinality is at most
$|\alpha|\le\lambda$. The external point $u$ is absent from it
because it is absent from $A$.

Reflection gives a fresh point of $A$ with the same whole profile as
$u$. Leastness inside the original ordinal source chooses one such
point. The resulting stage value satisfies membership, freshness, and
profile equality. Freshness distinguishes all values of the full
$\lambda^+$-length graph.

Evaluating the profile equality at any earlier $n$-configuration $X$
gives exactly

$$f(X\cup\{x_\alpha\})=f(X\cup\{u\}).$$

This equation is the mechanism for lowering the arity in the next
step of the Erdős–Rado induction. The sequence is an internal graph;
its recursion does not select a new external sequence of arbitrary
witnesses.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def reflectedEndpointRule (k A n f u s : V) : V :=
  ordinalLeast k (fun v => v ∈ˢ A ∧ ¬ v ∈ˢ ran s ∧
    configurationProfile f n (ran s) v = configurationProfile f n (ran s) u)

/-- **Source:** Jech, Chapter 9, the recursive sequence in the proof of Theorem 9.6, p.111.
**Definition:** A reflected endpoint is obtained recursively as the least fresh point in A matching the fixed external point on all earlier configurations.
**Rationale:** The full earlier history determines one canonical stage value.
**Formalization:** Internal ordinal recursion supplies the assignment, and its bounded graph will be the actual sequence. -/
noncomputable def reflectedEndpointValue (k A n f u a : V) : V :=
  ordinalRecursion (reflectedEndpointRule k A n f u) a

/-- **Source:** Jech, Chapter 9, the exact sequence rule in the proof of Theorem 9.6.
**Statement:** At an ordinal stage, the reflected endpoint is the least fresh point whose profile on the actual earlier range matches the external point's profile.
**Proof:** Apply the ordinal-recursion equation and identify the range of its earlier graph with the Replacement image of the earlier values.
**Formalization:** The equation specifies all earlier values, including limit histories, and does not assume that the resulting points increase in the source order. -/
theorem reflectedEndpointValue_equation (k A n f u : V) {a : V} (ha : IsOrdinal a) :
    reflectedEndpointValue k A n f u a = ordinalLeast k (fun v =>
      v ∈ˢ A ∧ ¬ v ∈ˢ image (reflectedEndpointValue k A n f u) a ∧
      configurationProfile f n (image (reflectedEndpointValue k A n f u) a) v =
        configurationProfile f n (image (reflectedEndpointValue k A n f u) a) u) := by
  unfold reflectedEndpointValue
  rw [ordinalRecursion_equation _ ha]
  unfold reflectedEndpointRule
  rw [ran_graph_eq_image]

/-- **Source:** Jech, Chapter 9, the reflected-sequence induction invariant in Theorem 9.6 and Exercise 9.2.
**Statement:** Below l-successor, every recursively constructed endpoint belongs to A, is absent from the earlier range, and has the same earlier-configuration profile as the fixed external point.
**Proof:** The earlier range lies in A by induction and injects into l by its shorter index length; reflection supplies a suitable endpoint and leastness preserves all its defining properties.
**Formalization:** AC is explicit in the Replacement-image cardinal estimate; the endpoint itself is chosen canonically by ordinal leastness. -/
theorem reflectedEndpointValue_spec (hAC : AxiomOfChoice V) {k A l n f u a : V}
    (hk : IsOrdinal k) (hR : IsReflectionSet k l n f A)
    (hu : u ∈ˢ k) (huA : ¬ u ∈ˢ A) (ha : a ∈ˢ cardinalSuccessor l) :
    reflectedEndpointValue k A n f u a ∈ˢ A ∧
      ¬ reflectedEndpointValue k A n f u a ∈ˢ image (reflectedEndpointValue k A n f u) a ∧
      configurationProfile f n (image (reflectedEndpointValue k A n f u) a)
        (reflectedEndpointValue k A n f u a) =
        configurationProfile f n (image (reflectedEndpointValue k A n f u) a) u := by
  let F := reflectedEndpointValue k A n f u
  have ht := (cardinalSuccessor_isCardinal l).ordinal
  have hall : ∀ b, IsOrdinal b → b ∈ˢ cardinalSuccessor l →
      F b ∈ˢ A ∧ ¬ F b ∈ˢ image F b ∧
        configurationProfile f n (image F b) (F b) = configurationProfile f n (image F b) u := by
    apply ordinal_induction
    intro b hb ih hbt
    have hC : image F b ⊆ˢ A := by
      intro x hx
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
      exact (ih c hc (ht.transitive _ _ hbt hc)).1
    have hCl : CardinalLE (image F b) l :=
      ((cardinality_le_iff hAC).mp (cardinality_image_le hAC b F)).trans
        (mem_hartogs_iff.mp hbt).2
    obtain ⟨v, hv, hnot, hprof⟩ := hR.2 _ hC hCl u hu (fun h => huA (hC u h))
    have hs := ordinalLeast_spec hk (fun v => v ∈ˢ A ∧ ¬ v ∈ˢ image F b ∧
        configurationProfile f n (image F b) v = configurationProfile f n (image F b) u)
      ⟨v, hR.1 v hv, hv, hnot, hprof⟩
    have he : F b = ordinalLeast k (fun v => v ∈ˢ A ∧ ¬ v ∈ˢ image F b ∧
        configurationProfile f n (image F b) v = configurationProfile f n (image F b) u) :=
      reflectedEndpointValue_equation k A n f u hb
    rw [he]
    exact hs.2.1
  exact hall a (ht.mem ha) ha

/-- **Source:** Jech, Chapter 9, distinctness of the long reflected sequence in Theorem 9.6.
**Statement:** Two reflected endpoints at indices below l-successor are equal only when their indices are equal.
**Proof:** In either strict index ordering, the earlier value belongs to the later history and is excluded by freshness.
**Formalization:** This proves injectivity of the actual assignment without imposing any order-preservation condition on its values. -/
theorem reflectedEndpointValue_injective (hAC : AxiomOfChoice V) {k A l n f u a b : V}
    (hk : IsOrdinal k) (hR : IsReflectionSet k l n f A) (hu : u ∈ˢ k) (huA : ¬ u ∈ˢ A)
    (ha : a ∈ˢ cardinalSuccessor l) (hb : b ∈ˢ cardinalSuccessor l)
    (he : reflectedEndpointValue k A n f u a = reflectedEndpointValue k A n f u b) : a = b := by
  have ht := (cardinalSuccessor_isCardinal l).ordinal
  rcases (ht.mem ha).trichotomy (ht.mem hb) with h | h | h
  · exact ((reflectedEndpointValue_spec hAC hk hR hu huA hb).2.1
      (mem_image.mpr ⟨a, h, he.symm⟩)).elim
  · exact h
  · exact ((reflectedEndpointValue_spec hAC hk hR hu huA ha).2.1
      (mem_image.mpr ⟨b, h, he⟩)).elim

/-- **Source:** Jech, Chapter 9, the long sequence in the proof of Theorem 9.6 and Exercise 9.2.
**Definition:** The reflected endpoint sequence is the actual graph on l-successor of the recursively chosen values.
**Rationale:** This graph witnesses the full successor cardinality of its range inside A.
**Formalization:** Replacement forms one internal set with exactly the indicated ordinal domain. -/
noncomputable def reflectedEndpointSequence (k A l n f u : V) : V :=
  graph (cardinalSuccessor l) (reflectedEndpointValue k A n f u)

/-- **Source:** Jech, Chapter 9, exact size of the reflected sequence in Theorem 9.6.
**Statement:** The reflected endpoint sequence is an injection from l-successor into A.
**Proof:** The recursive invariant supplies all codomain values, and freshness proves injectivity on the exact ordinal domain.
**Formalization:** The witness is the actual internal sequence graph, so its range has the stated cardinality by the established range-bijection theorem. -/
theorem reflectedEndpointSequence_isInjection (hAC : AxiomOfChoice V) {k A l n f u : V}
    (hk : IsOrdinal k) (hR : IsReflectionSet k l n f A) (hu : u ∈ˢ k) (huA : ¬ u ∈ˢ A) :
    IsInjectionFrom (reflectedEndpointSequence k A l n f u) (cardinalSuccessor l) A :=
  graph_isInjectionFrom
    (fun _ ha => (reflectedEndpointValue_spec hAC hk hR hu huA ha).1)
    (fun _ _ ha hb he => reflectedEndpointValue_injective hAC hk hR hu huA ha hb he)

/-- **Source:** Jech, Chapter 9, the endpoint color identity in the proof of Theorem 9.6, p.111.
**Statement:** Extending any earlier n-configuration by the current reflected endpoint gives the same original color as extending it by the fixed external point.
**Proof:** Evaluate the proved equality of the two whole profile graphs at that actual earlier configuration.
**Formalization:** The earlier carrier is the exact Replacement range of the constructed history, not an assumed increasing initial segment of the original source. -/
theorem reflectedEndpoint_extension (hAC : AxiomOfChoice V) {k A l n f u a X : V}
    (hk : IsOrdinal k) (hR : IsReflectionSet k l n f A) (hu : u ∈ˢ k) (huA : ¬ u ∈ˢ A)
    (ha : a ∈ˢ cardinalSuccessor l)
    (hX : X ∈ˢ subsetsOfSize (image (reflectedEndpointValue k A n f u) a) n) :
    value f (binUnion X (sing (reflectedEndpointValue k A n f u a))) =
      value f (binUnion X (sing u)) := by
  have he := (reflectedEndpointValue_spec hAC hk hR hu huA ha).2.2
  have hv := congrArg (fun p => value p X) he
  rwa [configurationProfile_value hX, configurationProfile_value hX] at hv

end Jech.Chapter09
