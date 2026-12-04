import Jech.Chapter03.CardinalRelations
import Jech.Chapter02.GeometricOrders

/-!
# Arithmetic of sizes

## Carriers before cardinal representatives

**Equation (3.3).** If sets $A$ and $B$ represent sizes $\kappa$ and
$\lambda$, cardinal addition counts a disjoint union, multiplication
counts ordered pairs, and exponentiation counts functions:

$$\kappa+\lambda=|A\mathbin{\sqcup}B|,\qquad
\kappa\cdot\lambda=|A\times B|,\qquad
\kappa^\lambda=|{}^B A|.$$

The exponent specifies the domain: a member of ${}^B A$ is a function
from $B$ into $A$. The empty function is included when $B$ is empty.

To keep the sum disjoint even when $A$ and $B$ overlap, we attach tag zero
to the first summand and tag one to the second. The elements are $(0,a)$
for $a\in A$ and $(1,b)$ for $b\in B$. These are the same tagged
copies used for ordered sums in Chapter 2, but their order is now ignored.

All these carriers are actual sets. Equalities of their cardinalities
are proved by constructing internal bijections. No initial-ordinal
representative is chosen for an arbitrary function space or power set,
and their well-orderability is not assumed.

<details class="proof" markdown="1">
<summary>How the explicit maps give internal bijections</summary>

Each construction specifies forward and inverse assignments, checks that
they land in the stated carriers, and verifies both inverse equations.
These imply injectivity and surjectivity. Replacement forms the forward
assignment's graph on its source set, and Chapter 1's graph theorem makes
it an internal bijection witnessing equality of cardinalities.

</details>
-/

namespace Jech.Chapter03

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 3, equation (3.3), p.28.
**Definition:** The addition carrier is the tagged disjoint union.
**Rationale:** Tags distinguish overlapping summands. **Formalization:**
Reuses the internal Chapter 2 carrier without its order relation. -/
noncomputable def cardinalSumCarrier (A B : V) : V := taggedSumCarrier A B

/-- **Source:** Jech, Chapter 3, equation (3.3), p.28.
**Definition:** The multiplication carrier is the Cartesian product.
**Rationale:** Each pair of choices is counted once. **Formalization:**
Uses the Chapter 1 set of Kuratowski pairs. -/
noncomputable def cardinalProductCarrier (A B : V) : V := prod A B

/-- **Source:** Jech, Chapter 3, equation (3.3), p.28.
**Definition:** The power carrier consists of functions from the second
argument into the first. **Rationale:** The exponent is the domain.
**Formalization:** Uses the internal Chapter 1 function space. -/
noncomputable def cardinalPowerCarrier (A B : V) : V := functionSet B A

/-- **Source:** Jech, Chapter 3, disjoint-union realization of (3.3), p.28.
**Definition:** The left inclusion attaches tag zero. **Rationale:** It
identifies the first summand. **Formalization:** An internal ordered pair. -/
noncomputable def sumLeft (x : V) : V := kpair empty x

/-- **Source:** Jech, Chapter 3, disjoint-union realization of (3.3), p.28.
**Definition:** The right inclusion attaches tag one. **Rationale:** Its
unequal tag separates the second summand. **Formalization:** One is
represented by the set successor of empty. -/
noncomputable def sumRight (x : V) : V := kpair (vsucc empty) x

/-- **Source:** Jech, Chapter 3, disjoint unions in (3.3), p.28.
**Statement:** A sum member has one of the two tagged forms.
**Proof:** Unpack union and tagged-copy membership. **Formalization:**
The witnesses remain members of their original carriers. -/
theorem mem_cardinalSumCarrier {A B p : V} :
    p ∈ˢ cardinalSumCarrier A B ↔
      (∃ x, x ∈ˢ A ∧ p = sumLeft x) ∨ (∃ y, y ∈ˢ B ∧ p = sumRight y) := by
  change p ∈ˢ binUnion (taggedCopy empty A) (taggedCopy (vsucc empty) B) ↔ _
  rw [mem_binUnion, mem_taggedCopy, mem_taggedCopy]
  rfl

/-- **Source:** Jech, Chapter 3, maps on disjoint sums, pp.28–29.
**Definition:** A sum-case map uses its first rule on tag zero and its
second on tag one. **Rationale:** Disjoint tags make the specifications
compatible. **Formalization:** Values off the sum carrier are irrelevant. -/
noncomputable def sumCase (F G : V → V) (p : V) : V := by
  classical
  exact if pairFirst p = empty then F (pairSecond p) else G (pairSecond p)

/-- **Source:** Jech, Chapter 3, maps on disjoint sums, pp.28–29.
**Statement:** Sum-case evaluation at a left inclusion uses the first rule.
**Proof:** Decode the zero tag. **Formalization:** An exact encoding law. -/
theorem sumCase_left (F G : V → V) (x : V) : sumCase F G (sumLeft x) = F x := by
  unfold sumCase sumLeft
  rw [pairFirst_kpair, pairSecond_kpair, ite_eq_left rfl]

/-- **Source:** Jech, Chapter 3, maps on disjoint sums, pp.28–29.
**Statement:** Sum-case evaluation at a right inclusion uses the second rule.
**Proof:** One is not zero. **Formalization:** Uses successor nonemptiness. -/
theorem sumCase_right (F G : V → V) (x : V) : sumCase F G (sumRight x) = G x := by
  unfold sumCase sumRight
  rw [pairFirst_kpair, pairSecond_kpair, ite_eq_right (vsucc_ne_empty empty)]

/-- **Source:** Jech, Chapter 3, explicit correspondences proving
(3.3)–(3.10), pp.28–29. **Statement:** Assignments inverse on their stated
carriers give equinumerous sets. **Proof:** Inverse equations prove
injectivity and surjectivity, then the forward graph is a bijection.
**Formalization:** The conclusion supplies an actual internal graph. -/
theorem equinumerous_of_inverse {A B : V} (F G : V → V)
    (hF : ∀ x, x ∈ˢ A → F x ∈ˢ B) (hG : ∀ y, y ∈ˢ B → G y ∈ˢ A)
    (hGF : ∀ x, x ∈ˢ A → G (F x) = x)
    (hFG : ∀ y, y ∈ˢ B → F (G y) = y) : EquinumerousSets A B := by
  refine ⟨graph A F, graph_isBijectionFrom hF ?_ ?_⟩
  · intro x y hx hy he
    rw [← hGF x hx, ← hGF y hy, he]
  · intro y hy
    exact ⟨G y, hG y hy, hFG y hy⟩

/-!
## Changing representatives and forgetting tags

If $A$ is replaced by an equinumerous $A'$ and $B$ by an equinumerous
$B'$, the sum and product carriers remain equinumerous. For a sum, apply
the given bijection within each tagged summand. For a product, apply the
two bijections to its two coordinates. The inverse bijections reverse
these operations.

When $A$ and $B$ were already disjoint, forgetting the tag gives a
bijection from the tagged sum to the ordinary union $A\cup B$.
Disjointness lets us recover the tag from the component containing the
element. Thus the chosen carrier agrees with the source's definition
using any pair of disjoint representatives.

<details class="proof" markdown="1">
<summary>Proof of representative independence for sums and products</summary>

For bijections $f:A\to A'$ and $g:B\to B'$, send $(0,a)$ to
$(0,f(a))$, $(1,b)$ to $(1,g(b))$, and a product pair $(a,b)$ to
$(f(a),g(b))$. In each case the coordinatewise inverse uses $f^{-1}$
and $g^{-1}$. Their inverse equations verify both correspondences.
For the untagged union, send a tagged pair to its second coordinate;
recover tag zero for elements of $A$ and tag one for elements of $B$.

</details>
-/

/-- **Source:** Jech, Chapter 3, representative independence in (3.3),
p.28. **Statement:** Equinumerous summands give equinumerous sum carriers.
**Proof:** Apply each given bijection within its tagged summand and use
the two inverse bijections. **Formalization:** No order is imposed on
any carrier. -/
theorem cardinalSum_congr {A A' B B' : V} (hA : EquinumerousSets A A')
    (hB : EquinumerousSets B B') :
    EquinumerousSets (cardinalSumCarrier A B) (cardinalSumCarrier A' B') := by
  obtain ⟨f, hf⟩ := hA
  obtain ⟨g, hg⟩ := hB
  apply equinumerous_of_inverse
    (sumCase (fun x => sumLeft (value f x)) (fun y => sumRight (value g y)))
    (sumCase (fun x => sumLeft (value (Jech.Chapter01.inverse f) x))
      (fun y => sumRight (value (Jech.Chapter01.inverse g) y)))
  · intro p hp
    rcases mem_cardinalSumCarrier.mp hp with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [sumCase_left]
      exact mem_cardinalSumCarrier.mpr (Or.inl ⟨_, function_value_mem hf.1 hx, rfl⟩)
    · rw [sumCase_right]
      exact mem_cardinalSumCarrier.mpr (Or.inr ⟨_, function_value_mem hg.1 hy, rfl⟩)
  · intro p hp
    rcases mem_cardinalSumCarrier.mp hp with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [sumCase_left]
      exact mem_cardinalSumCarrier.mpr (Or.inl
        ⟨_, function_value_mem (inverse_isBijectionFrom hf).1 hx, rfl⟩)
    · rw [sumCase_right]
      exact mem_cardinalSumCarrier.mpr (Or.inr
        ⟨_, function_value_mem (inverse_isBijectionFrom hg).1 hy, rfl⟩)
  · intro p hp
    rcases mem_cardinalSumCarrier.mp hp with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [sumCase_left, sumCase_left, bijection_inverse_value hf hx]
    · rw [sumCase_right, sumCase_right, bijection_inverse_value hg hy]
  · intro p hp
    rcases mem_cardinalSumCarrier.mp hp with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [sumCase_left, sumCase_left, bijection_value_inverse hf hx]
    · rw [sumCase_right, sumCase_right, bijection_value_inverse hg hy]

/-- **Source:** Jech, Chapter 3, representative independence in (3.3),
p.28. **Statement:** Equinumerous factors give equinumerous product carriers.
**Proof:** Apply the two bijections coordinatewise, and similarly their
inverses. **Formalization:** Both products use internal ordered pairs. -/
theorem cardinalProduct_congr {A A' B B' : V} (hA : EquinumerousSets A A')
    (hB : EquinumerousSets B B') :
    EquinumerousSets (cardinalProductCarrier A B) (cardinalProductCarrier A' B') := by
  obtain ⟨f, hf⟩ := hA
  obtain ⟨g, hg⟩ := hB
  apply equinumerous_of_inverse
    (fun p => kpair (value f (pairFirst p)) (value g (pairSecond p)))
    (fun p => kpair (value (Jech.Chapter01.inverse f) (pairFirst p))
      (value (Jech.Chapter01.inverse g) (pairSecond p)))
  · intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    rw [pairFirst_kpair, pairSecond_kpair]
    exact kpair_mem_prod.mpr ⟨function_value_mem hf.1 hx, function_value_mem hg.1 hy⟩
  · intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    rw [pairFirst_kpair, pairSecond_kpair]
    exact kpair_mem_prod.mpr ⟨function_value_mem (inverse_isBijectionFrom hf).1 hx,
      function_value_mem (inverse_isBijectionFrom hg).1 hy⟩
  · intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    simp only [pairFirst_kpair, pairSecond_kpair,
      bijection_inverse_value hf hx, bijection_inverse_value hg hy]
  · intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    simp only [pairFirst_kpair, pairSecond_kpair,
      bijection_value_inverse hf hx, bijection_value_inverse hg hy]

/-- **Source:** Jech, Chapter 3, the disjoint-union definition in (3.3),
p.28. **Statement:** When the original summands are disjoint, their tagged
sum is equinumerous with their ordinary union.
**Proof:** Forget tags and recover them from component membership.
**Formalization:** Establishes the precise link with disjoint representatives
used in the source. -/
theorem cardinalSum_disjoint_union {A B : V} (hAB : DisjointSets A B) :
    EquinumerousSets (cardinalSumCarrier A B) (binUnion A B) := by
  classical
  apply equinumerous_of_inverse pairSecond
    (fun x => if x ∈ˢ A then sumLeft x else sumRight x)
  · intro p hp
    rcases mem_cardinalSumCarrier.mp hp with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact mem_binUnion.mpr (Or.inl (by simpa only [sumLeft, pairSecond_kpair] using hx))
    · exact mem_binUnion.mpr (Or.inr (by simpa only [sumRight, pairSecond_kpair] using hy))
  · intro x hx
    by_cases hxA : x ∈ˢ A
    · rw [ite_eq_left hxA]
      exact mem_cardinalSumCarrier.mpr (Or.inl ⟨x, hxA, rfl⟩)
    · rw [ite_eq_right hxA]
      exact mem_cardinalSumCarrier.mpr (Or.inr ⟨x, (mem_binUnion.mp hx).resolve_left hxA, rfl⟩)
  · intro p hp
    rcases mem_cardinalSumCarrier.mp hp with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · simp only [sumLeft, pairSecond_kpair, ite_eq_left hx]
    · have hyA : ¬ y ∈ˢ A := fun h => hAB y h hy
      simp only [sumRight, pairSecond_kpair, ite_eq_right hyA]
  · intro x _
    by_cases hx : x ∈ˢ A
    · simp only [ite_eq_left hx, sumLeft, pairSecond_kpair]
    · simp only [ite_eq_right hx, sumRight, pairSecond_kpair]

private theorem graph_eq_of_values {A B f : V} (hf : IsFunctionFrom f A B)
    (F : V → V) (he : ∀ x, x ∈ˢ A → F x = value f x) : graph A F = f := by
  apply function_ext (graph_isFunction A F) hf.1 ((dom_graph A F).trans hf.2.1.symm)
  intro x hx
  have hxA : x ∈ˢ A := dom_graph A F ▸ hx
  rw [value_graph_on A F hxA]
  exact he x hxA

/-!
## Transporting function spaces

The power carrier also depends only on the sizes of its base and exponent.
Given bijections $f:A\to A'$ and $g:B\to B'$, transform $h:B\to A$
into the function

$$y\longmapsto f(h(g^{-1}(y)))\qquad(y\in B').$$

The inverse uses $f^{-1}$ on outputs and $g$ on inputs. This completes
the representative-independence requirement for all three operations
in equation (3.3).

<details class="proof" markdown="1">
<summary>Proof of function-space transport</summary>

Substitute the forward and inverse assignments into each other and use
the two inverse equations for $f$ and $g$. Each output is in the stated
codomain because each component map is correctly typed. Equality of
values on the common domain then gives equality of the function graphs.
Thus the two transport assignments are inverse on the function spaces.

</details>
-/

/-- **Source:** Jech, Chapter 3, representative independence in (3.3),
p.28. **Statement:** Equinumerous bases and exponents give equinumerous
function-space carriers. **Proof:** Postcompose with the base bijection
and precompose with the inverse exponent bijection, then reverse both.
**Formalization:** All the resulting functions are explicit internal graphs. -/
theorem cardinalPower_congr {A A' B B' : V} (hA : EquinumerousSets A A')
    (hB : EquinumerousSets B B') :
    EquinumerousSets (cardinalPowerCarrier A B) (cardinalPowerCarrier A' B') := by
  obtain ⟨f, hf⟩ := hA
  obtain ⟨g, hg⟩ := hB
  apply equinumerous_of_inverse
    (fun h => graph B' (fun y => value f (value h (value (Jech.Chapter01.inverse g) y))))
    (fun k => graph B (fun x => value (Jech.Chapter01.inverse f) (value k (value g x))))
  · intro h hh
    have hH := mem_functionSet.mp hh
    apply mem_functionSet.mpr
    apply graph_isFunctionFrom
    intro y hy
    exact function_value_mem hf.1 (function_value_mem hH
      (function_value_mem (inverse_isBijectionFrom hg).1 hy))
  · intro k hk
    have hK := mem_functionSet.mp hk
    apply mem_functionSet.mpr
    apply graph_isFunctionFrom
    intro x hx
    exact function_value_mem (inverse_isBijectionFrom hf).1
      (function_value_mem hK (function_value_mem hg.1 hx))
  · intro h hh
    have hH := mem_functionSet.mp hh
    apply graph_eq_of_values hH
    intro x hx
    rw [value_graph_on B' _ (function_value_mem hg.1 hx),
      bijection_inverse_value hg hx,
      bijection_inverse_value hf (function_value_mem hH hx)]
  · intro k hk
    have hK := mem_functionSet.mp hk
    apply graph_eq_of_values hK
    intro y hy
    rw [value_graph_on B _ (function_value_mem (inverse_isBijectionFrom hg).1 hy),
      bijection_value_inverse hg hy,
      bijection_value_inverse hf (function_value_mem hK hy)]

/-!
## Lemma 3.3: subsets are binary-valued functions

**Statement.** The power set of $A$ and the functions from $A$ into
$2=\{0,1\}$ have the same cardinality. Consequently
$|\mathcal P(A)|=2^{|A|}$.

A subset $X\subseteq A$ determines its **characteristic function**:
one at members of $X$ and zero elsewhere in $A$. Conversely, a binary
function determines the subset of inputs where its value is one.
The subset and its characteristic function carry exactly the same
information.

<details class="proof" markdown="1">
<summary>Proof</summary>

The characteristic graph on $A$ is a function into two because each
assigned value is zero or one. Its set of inputs with value one is $X$,
using $X\subseteq A$. Conversely, for $f:A\to2$, compare its two
possible values at each input. The characteristic function of the subset
where $f$ equals one agrees with $f$ everywhere on $A$. Function
extensionality identifies their graphs. These constructions are inverse
and give the desired bijection, including the empty-domain case.

</details>
-/

/-- **Source:** Jech, Chapter 3, Lemma 3.3, p.28.
**Statement:** Internal two has exactly zero and one as members.
**Proof:** Unpack its two successors. **Formalization:** Fixes the concrete
binary codomain used by characteristic functions. -/
theorem mem_two_iff {x : V} : x ∈ˢ vsucc (vsucc empty) ↔ x = empty ∨ x = vsucc empty := by
  rw [mem_vsucc, mem_vsucc]
  constructor
  · rintro ((hx | hx) | hx)
    · exact (not_mem_empty x hx).elim
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (hx | hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx

/-- **Source:** Jech, Chapter 3, proof of Lemma 3.3, p.28.
**Definition:** The characteristic assignment is one on the set and zero
off it. **Rationale:** It encodes membership. **Formalization:** Its graph
will restrict the assignment to the designated carrier. -/
noncomputable def characteristicValue (X x : V) : V := by
  classical
  exact if x ∈ˢ X then vsucc empty else empty

/-- **Source:** Jech, Chapter 3, proof of Lemma 3.3, p.28.
**Definition:** The characteristic function is the assignment's graph on
`A`. **Rationale:** Cardinal arithmetic counts actual functions.
**Formalization:** Replacement forms the internal graph. -/
noncomputable def characteristicFunction (A X : V) : V :=
  graph A (characteristicValue X)

/-- **Source:** Jech, Chapter 3, inverse correspondence in Lemma 3.3, p.28.
**Definition:** Binary support is the subset of inputs where a function
has value one. **Rationale:** It recovers the encoded subset.
**Formalization:** Separation forms an internal subset of the carrier. -/
noncomputable def binarySupport (A f : V) : V := sep A (fun x => value f x = vsucc empty)

/-- **Source:** Jech, Chapter 3, Lemma 3.3, p.28.
**Statement:** Every characteristic graph on `A` maps into two.
**Proof:** Its values are zero or one. **Formalization:** This typing fact
does not require its parameter `X` to be a subset of the carrier. -/
theorem characteristicFunction_typed (A X : V) :
    IsFunctionFrom (characteristicFunction A X) A (vsucc (vsucc empty)) := by
  classical
  apply graph_isFunctionFrom
  intro x _
  unfold characteristicValue
  by_cases hx : x ∈ˢ X
  · rw [ite_eq_left hx]
    exact mem_two_iff.mpr (Or.inr rfl)
  · rw [ite_eq_right hx]
    exact mem_two_iff.mpr (Or.inl rfl)

/-- **Source:** Jech, Chapter 3, inverse correspondence in Lemma 3.3, p.28.
**Statement:** The support of a subset's characteristic function is the
subset. **Proof:** Its value equals one exactly on that subset.
**Formalization:** The subset premise prevents loss outside the carrier. -/
theorem binarySupport_characteristic {A X : V} (hX : X ⊆ˢ A) :
    binarySupport A (characteristicFunction A X) = X := by
  classical
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxA, he⟩ := mem_sep.mp hx
    change value (graph A (characteristicValue X)) x = vsucc empty at he
    rw [value_graph_on A _ hxA] at he
    apply Classical.byContradiction
    intro hxX
    unfold characteristicValue at he
    rw [ite_eq_right hxX] at he
    exact vsucc_ne_empty empty he.symm
  · intro hx
    apply mem_sep.mpr
    refine ⟨hX x hx, ?_⟩
    change value (graph A (characteristicValue X)) x = vsucc empty
    rw [value_graph_on A _ (hX x hx)]
    unfold characteristicValue
    rw [ite_eq_left hx]

/-- **Source:** Jech, Chapter 3, inverse correspondence in Lemma 3.3, p.28.
**Statement:** A binary function is the characteristic function of its
support. **Proof:** Compare the zero and one cases at every input.
**Formalization:** Function extensionality identifies the actual graphs. -/
theorem characteristic_binarySupport {A f : V}
    (hf : IsFunctionFrom f A (vsucc (vsucc empty))) :
    characteristicFunction A (binarySupport A f) = f := by
  classical
  apply function_ext (graph_isFunction A _) hf.1 ((dom_graph A _).trans hf.2.1.symm)
  intro x hx
  have hxA : x ∈ˢ A := dom_graph A _ ▸ hx
  rw [value_graph_on A _ hxA]
  rcases mem_two_iff.mp (function_value_mem hf hxA) with he | he
  · have hn : ¬ x ∈ˢ binarySupport A f := by
      intro h
      have hval := (mem_sep.mp h).2
      rw [he] at hval
      exact vsucc_ne_empty empty hval.symm
    unfold characteristicValue
    rw [ite_eq_right hn, he]
  · have hxS : x ∈ˢ binarySupport A f := mem_sep.mpr ⟨hxA, he⟩
    unfold characteristicValue
    rw [ite_eq_left hxS, he]

/-- **Source:** Jech, Chapter 3, Lemma 3.3, p.28.
**Statement:** The power set of `A` is equinumerous with its binary-valued
function space. **Proof:** Characteristic functions and binary supports
are inverse. **Formalization:** The bijection witness is an internal
Replacement graph; no well-orderability assumption is made. -/
theorem powerSet_equinumerous_binaryFunctions (A : V) :
    EquinumerousSets (power A) (cardinalPowerCarrier (vsucc (vsucc empty)) A) := by
  apply equinumerous_of_inverse (characteristicFunction A) (binarySupport A)
  · intro X _
    exact mem_functionSet.mpr (characteristicFunction_typed A X)
  · intro f _
    exact mem_power.mpr sep_subset
  · intro X hX
    exact binarySupport_characteristic (mem_power.mp hX)
  · intro f hf
    exact characteristic_binarySupport (mem_functionSet.mp hf)

/-!
## Commutativity, associativity, and distributivity

**Equation (3.4).** Cardinal addition and multiplication are commutative
and associative, and multiplication distributes over addition.

Here an equality means a bijection between the carriers. Unlike ordinal
arithmetic, these statements disregard the order in which points are
arranged. Swapping two blocks or exchanging pair coordinates therefore
does not change their cardinalities.

<details class="proof" markdown="1">
<summary>The rearranging bijections</summary>

For addition commutativity, exchange the two tags. For associativity,
keep each of three components but change its nested tag from the grouping
$(A\sqcup B)\sqcup C$ to $A\sqcup(B\sqcup C)$.
For multiplication commutativity, send $(a,b)$ to $(b,a)$; for
associativity, send $((a,b),c)$ to $(a,(b,c))$.

Finally, pair an element of $A$ with an element of $B\sqcup C$.
Its second coordinate's tag identifies which of $A\times B$ and
$A\times C$ contains the corresponding pair. Move that tag to the
outside to obtain a member of $(A\times B)\sqcup(A\times C)$.
Each construction has the obvious reverse rearrangement, whose two
inverse equations are checked below.

</details>
-/

/-- **Source:** Jech, Chapter 3, equation (3.4), p.29, addition commutativity.
**Statement:** Exchanging the summands preserves cardinal size.
**Proof:** Swap the left and right tags; the same map swaps them back.
**Formalization:** No disjointness premise on the original sets is needed. -/
theorem cardinalSum_comm (A B : V) :
    EquinumerousSets (cardinalSumCarrier A B) (cardinalSumCarrier B A) := by
  apply equinumerous_of_inverse (sumCase sumRight sumLeft) (sumCase sumRight sumLeft)
  · intro p hp
    rcases mem_cardinalSumCarrier.mp hp with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [sumCase_left]
      exact mem_cardinalSumCarrier.mpr (Or.inr ⟨x, hx, rfl⟩)
    · rw [sumCase_right]
      exact mem_cardinalSumCarrier.mpr (Or.inl ⟨y, hy, rfl⟩)
  · intro p hp
    rcases mem_cardinalSumCarrier.mp hp with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [sumCase_left]
      exact mem_cardinalSumCarrier.mpr (Or.inr ⟨x, hx, rfl⟩)
    · rw [sumCase_right]
      exact mem_cardinalSumCarrier.mpr (Or.inl ⟨y, hy, rfl⟩)
  · intro p hp
    rcases mem_cardinalSumCarrier.mp hp with ⟨x, _, rfl⟩ | ⟨y, _, rfl⟩
    · rw [sumCase_left, sumCase_right]
    · rw [sumCase_right, sumCase_left]
  · intro p hp
    rcases mem_cardinalSumCarrier.mp hp with ⟨x, _, rfl⟩ | ⟨y, _, rfl⟩
    · rw [sumCase_left, sumCase_right]
    · rw [sumCase_right, sumCase_left]

/-- **Source:** Jech, Chapter 3, equation (3.4), p.29, multiplication commutativity.
**Statement:** Exchanging the two product factors preserves cardinal size.
**Proof:** Swap pair coordinates, an involution.
**Formalization:** Uses the total pair decoders only on actual product members. -/
theorem cardinalProduct_comm (A B : V) :
    EquinumerousSets (cardinalProductCarrier A B) (cardinalProductCarrier B A) := by
  apply equinumerous_of_inverse (fun p => kpair (pairSecond p) (pairFirst p))
    (fun p => kpair (pairSecond p) (pairFirst p))
  · intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    simp only [pairFirst_kpair, pairSecond_kpair]
    exact kpair_mem_prod.mpr ⟨hy, hx⟩
  · intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    simp only [pairFirst_kpair, pairSecond_kpair]
    exact kpair_mem_prod.mpr ⟨hy, hx⟩
  · intro p hp
    obtain ⟨x, _, y, _, rfl⟩ := mem_prod.mp hp
    simp only [pairFirst_kpair, pairSecond_kpair]
  · intro p hp
    obtain ⟨x, _, y, _, rfl⟩ := mem_prod.mp hp
    simp only [pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 3, disjoint-union carrier in (3.3), p.28.
**Statement:** A member of the left summand has a tagged sum inclusion.
**Proof:** Use the left case of the carrier membership law.
**Formalization:** The other summand is arbitrary. -/
theorem sumLeft_mem {A B x : V} (hx : x ∈ˢ A) : sumLeft x ∈ˢ cardinalSumCarrier A B :=
  mem_cardinalSumCarrier.mpr (Or.inl ⟨x, hx, rfl⟩)

/-- **Source:** Jech, Chapter 3, disjoint-union carrier in (3.3), p.28.
**Statement:** A member of the right summand has a tagged sum inclusion.
**Proof:** Use the right case of the carrier membership law.
**Formalization:** The other summand is arbitrary. -/
theorem sumRight_mem {A B x : V} (hx : x ∈ˢ B) : sumRight x ∈ˢ cardinalSumCarrier A B :=
  mem_cardinalSumCarrier.mpr (Or.inr ⟨x, hx, rfl⟩)

/-- **Source:** Jech, Chapter 3, equation (3.4), p.29, addition associativity.
**Statement:** Regrouping three sum carriers preserves cardinality.
**Proof:** Reassociate the nested tags while keeping each component member.
**Formalization:** The three component cases give explicit inverse maps. -/
theorem cardinalSum_assoc (A B C : V) :
    EquinumerousSets (cardinalSumCarrier (cardinalSumCarrier A B) C)
      (cardinalSumCarrier A (cardinalSumCarrier B C)) := by
  apply equinumerous_of_inverse
    (sumCase (sumCase sumLeft (fun b => sumRight (sumLeft b)))
      (fun c => sumRight (sumRight c)))
    (sumCase (fun a => sumLeft (sumLeft a))
      (sumCase (fun b => sumLeft (sumRight b)) sumRight))
  · intro p hp
    rcases mem_cardinalSumCarrier.mp hp with ⟨q, hq, rfl⟩ | ⟨c, hc, rfl⟩
    · rw [sumCase_left]
      rcases mem_cardinalSumCarrier.mp hq with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · rw [sumCase_left]
        exact sumLeft_mem ha
      · rw [sumCase_right]
        exact sumRight_mem (sumLeft_mem hb)
    · rw [sumCase_right]
      exact sumRight_mem (sumRight_mem hc)
  · intro p hp
    rcases mem_cardinalSumCarrier.mp hp with ⟨a, ha, rfl⟩ | ⟨q, hq, rfl⟩
    · rw [sumCase_left]
      exact sumLeft_mem (sumLeft_mem ha)
    · rw [sumCase_right]
      rcases mem_cardinalSumCarrier.mp hq with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
      · rw [sumCase_left]
        exact sumLeft_mem (sumRight_mem hb)
      · rw [sumCase_right]
        exact sumRight_mem hc
  · intro p hp
    rcases mem_cardinalSumCarrier.mp hp with ⟨q, hq, rfl⟩ | ⟨c, _, rfl⟩
    · rcases mem_cardinalSumCarrier.mp hq with ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩
      · simp only [sumCase_left]
      · simp only [sumCase_left, sumCase_right]
    · simp only [sumCase_right]
  · intro p hp
    rcases mem_cardinalSumCarrier.mp hp with ⟨a, _, rfl⟩ | ⟨q, hq, rfl⟩
    · simp only [sumCase_left]
    · rcases mem_cardinalSumCarrier.mp hq with ⟨b, _, rfl⟩ | ⟨c, _, rfl⟩
      · simp only [sumCase_left, sumCase_right]
      · simp only [sumCase_right]

/-- **Source:** Jech, Chapter 3, equation (3.4), p.29, multiplication associativity.
**Statement:** Regrouping three Cartesian factors preserves cardinality.
**Proof:** Send `((a,b),c)` to `(a,(b,c))` and reverse that pairing.
**Formalization:** Checks equality using the internal pair coordinate laws. -/
theorem cardinalProduct_assoc (A B C : V) :
    EquinumerousSets (cardinalProductCarrier (cardinalProductCarrier A B) C)
      (cardinalProductCarrier A (cardinalProductCarrier B C)) := by
  apply equinumerous_of_inverse
    (fun p => kpair (pairFirst (pairFirst p))
      (kpair (pairSecond (pairFirst p)) (pairSecond p)))
    (fun p => kpair (kpair (pairFirst p) (pairFirst (pairSecond p)))
      (pairSecond (pairSecond p)))
  · intro p hp
    obtain ⟨q, hq, c, hc, rfl⟩ := mem_prod.mp hp
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hq
    simp only [pairFirst_kpair, pairSecond_kpair]
    exact kpair_mem_prod.mpr ⟨ha, kpair_mem_prod.mpr ⟨hb, hc⟩⟩
  · intro p hp
    obtain ⟨a, ha, q, hq, rfl⟩ := mem_prod.mp hp
    obtain ⟨b, hb, c, hc, rfl⟩ := mem_prod.mp hq
    simp only [pairFirst_kpair, pairSecond_kpair]
    exact kpair_mem_prod.mpr ⟨kpair_mem_prod.mpr ⟨ha, hb⟩, hc⟩
  · intro p hp
    obtain ⟨q, hq, c, _, rfl⟩ := mem_prod.mp hp
    obtain ⟨a, _, b, _, rfl⟩ := mem_prod.mp hq
    simp only [pairFirst_kpair, pairSecond_kpair]
  · intro p hp
    obtain ⟨a, _, q, hq, rfl⟩ := mem_prod.mp hp
    obtain ⟨b, _, c, _, rfl⟩ := mem_prod.mp hq
    simp only [pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 3, equation (3.4), p.29, distributivity.
**Statement:** A product with a disjoint sum is equinumerous with the
disjoint sum of the two products. **Proof:** Move the summand tag from
the second pair coordinate to the outside, and reverse that move.
**Formalization:** An explicit bijection establishes left distributivity. -/
theorem cardinalProduct_sum (A B C : V) :
    EquinumerousSets (cardinalProductCarrier A (cardinalSumCarrier B C))
      (cardinalSumCarrier (cardinalProductCarrier A B) (cardinalProductCarrier A C)) := by
  apply equinumerous_of_inverse
    (fun p => sumCase (fun b => sumLeft (kpair (pairFirst p) b))
      (fun c => sumRight (kpair (pairFirst p) c)) (pairSecond p))
    (sumCase (fun p => kpair (pairFirst p) (sumLeft (pairSecond p)))
      (fun p => kpair (pairFirst p) (sumRight (pairSecond p))))
  · intro p hp
    obtain ⟨a, ha, q, hq, rfl⟩ := mem_prod.mp hp
    simp only [pairFirst_kpair, pairSecond_kpair]
    rcases mem_cardinalSumCarrier.mp hq with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
    · rw [sumCase_left]
      exact sumLeft_mem (kpair_mem_prod.mpr ⟨ha, hb⟩)
    · rw [sumCase_right]
      exact sumRight_mem (kpair_mem_prod.mpr ⟨ha, hc⟩)
  · intro p hp
    rcases mem_cardinalSumCarrier.mp hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hq
      simp only [sumCase_left, pairFirst_kpair, pairSecond_kpair]
      exact kpair_mem_prod.mpr ⟨ha, sumLeft_mem hb⟩
    · obtain ⟨a, ha, c, hc, rfl⟩ := mem_prod.mp hq
      simp only [sumCase_right, pairFirst_kpair, pairSecond_kpair]
      exact kpair_mem_prod.mpr ⟨ha, sumRight_mem hc⟩
  · intro p hp
    obtain ⟨a, _, q, hq, rfl⟩ := mem_prod.mp hp
    rcases mem_cardinalSumCarrier.mp hq with ⟨b, _, rfl⟩ | ⟨c, _, rfl⟩
    · simp only [pairFirst_kpair, pairSecond_kpair, sumCase_left]
    · simp only [pairFirst_kpair, pairSecond_kpair, sumCase_right]
  · intro p hp
    rcases mem_cardinalSumCarrier.mp hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨a, _, b, _, rfl⟩ := mem_prod.mp hq
      simp only [sumCase_left, pairFirst_kpair, pairSecond_kpair]
    · obtain ⟨a, _, c, _, rfl⟩ := mem_prod.mp hq
      simp only [sumCase_right, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 3, equation (3.4), p.29, other distributive direction.
**Statement:** A sum in the first factor distributes over a product too.
**Proof:** Commute the product, use the proved distributive bijection,
and commute each product summand back.
**Formalization:** Distinct from the failure of this law for ordinal arithmetic. -/
theorem cardinalSum_product (A B C : V) :
    EquinumerousSets (cardinalProductCarrier (cardinalSumCarrier A B) C)
      (cardinalSumCarrier (cardinalProductCarrier A C) (cardinalProductCarrier B C)) :=
  (cardinalProduct_comm _ _).trans ((cardinalProduct_sum C A B).trans
    (cardinalSum_congr (cardinalProduct_comm C A) (cardinalProduct_comm C B)))

private theorem pairFirst_mem_product {A B p : V} (hp : p ∈ˢ prod A B) :
    pairFirst p ∈ˢ A := by
  obtain ⟨x, hx, y, _, rfl⟩ := mem_prod.mp hp
  rw [pairFirst_kpair]
  exact hx

private theorem pairSecond_mem_product {A B p : V} (hp : p ∈ˢ prod A B) :
    pairSecond p ∈ˢ B := by
  obtain ⟨x, _, y, hy, rfl⟩ := mem_prod.mp hp
  rw [pairSecond_kpair]
  exact hy

private theorem pair_reconstruct {A B p : V} (hp : p ∈ˢ prod A B) :
    kpair (pairFirst p) (pairSecond p) = p := by
  obtain ⟨x, _, y, _, rfl⟩ := mem_prod.mp hp
  rw [pairFirst_kpair, pairSecond_kpair]

/-!
## Functions into a product

**Equation (3.5).** For arbitrary cardinals,

$$(\kappa\cdot\lambda)^\mu=\kappa^\mu\cdot\lambda^\mu.$$

A function from $C$ to $A\times B$ contains two pieces of data at
each input: an $A$ coordinate and a $B$ coordinate. Reading these
coordinates separately gives a pair of functions $C\to A$ and
$C\to B$. Conversely, pair their values at each input.

<details class="proof" markdown="1">
<summary>Proof</summary>

Given $h:C\to A\times B$, form the graphs of its first and second
coordinate assignments on $C$. Both are correctly typed by product
membership. Given functions $f:C\to A$ and $g:C\to B$, form the
graph of $x\mapsto(f(x),g(x))$. The ordered-pair coordinate laws recover
$f$ and $g$ in one direction and reconstruct each value of $h$ in the
other. Function extensionality verifies the inverse equations.

</details>
-/

/-- **Source:** Jech, Chapter 3, equation (3.5), p.29.
**Statement:** The power of a cardinal product is the product of the
corresponding powers. **Proof:** Split a product-valued function into its
coordinate functions and reverse this by pairing values.
**Formalization:** Both the functions and the bijection between function
spaces are internal set-coded graphs. -/
theorem cardinalPower_product (A B C : V) :
    EquinumerousSets (cardinalPowerCarrier (cardinalProductCarrier A B) C)
      (cardinalProductCarrier (cardinalPowerCarrier A C) (cardinalPowerCarrier B C)) := by
  apply equinumerous_of_inverse
    (fun h => kpair (graph C (fun x => pairFirst (value h x)))
      (graph C (fun x => pairSecond (value h x))))
    (fun p => graph C (fun x => kpair (value (pairFirst p) x) (value (pairSecond p) x)))
  · intro h hh
    have hH := mem_functionSet.mp hh
    apply kpair_mem_prod.mpr
    constructor
    · exact mem_functionSet.mpr (graph_isFunctionFrom (fun x hx =>
        pairFirst_mem_product (function_value_mem hH hx)))
    · exact mem_functionSet.mpr (graph_isFunctionFrom (fun x hx =>
        pairSecond_mem_product (function_value_mem hH hx)))
  · intro p hp
    obtain ⟨f, hf, g, hg, rfl⟩ := mem_prod.mp hp
    simp only [pairFirst_kpair, pairSecond_kpair]
    exact mem_functionSet.mpr (graph_isFunctionFrom (fun x hx => kpair_mem_prod.mpr
      ⟨function_value_mem (mem_functionSet.mp hf) hx,
       function_value_mem (mem_functionSet.mp hg) hx⟩))
  · intro h hh
    have hH := mem_functionSet.mp hh
    apply graph_eq_of_values hH
    intro x hx
    simp only [pairFirst_kpair, pairSecond_kpair]
    rw [value_graph_on C _ hx, value_graph_on C _ hx]
    exact pair_reconstruct (function_value_mem hH hx)
  · intro p hp
    obtain ⟨f, hf, g, hg, rfl⟩ := mem_prod.mp hp
    simp only [pairFirst_kpair, pairSecond_kpair]
    congr 1
    · apply graph_eq_of_values (mem_functionSet.mp hf)
      intro x hx
      rw [value_graph_on C _ hx, pairFirst_kpair]
    · apply graph_eq_of_values (mem_functionSet.mp hg)
      intro x hx
      rw [value_graph_on C _ hx, pairSecond_kpair]

/-!
## Functions on a disjoint sum

**Equation (3.6).** For arbitrary cardinals,

$$\kappa^{\lambda+\mu}=\kappa^\lambda\cdot\kappa^\mu.$$

Specifying a function on $B\sqcup C$ is equivalent to specifying its
values independently on $B$ and on $C$. There is no compatibility
condition because the two tagged domains are disjoint.

<details class="proof" markdown="1">
<summary>Proof</summary>

Restrict a function on the tagged sum by evaluating it on $(0,b)$ for
$b\in B$ and on $(1,c)$ for $c\in C$. Conversely, given functions
$f:B\to A$ and $g:C\to A$, use $f$ on tag zero and $g$ on tag one.
The two evaluation equations for sum cases recover the original
functions and their combined function. This gives a bijection even if
one or both summands are empty.

</details>
-/

/-- **Source:** Jech, Chapter 3, equation (3.6), p.29.
**Statement:** A cardinal raised to a sum is the product of its two powers.
**Proof:** Restrict a function to the two tagged summands, and glue a pair
of functions by their tags. **Formalization:** All empty-summand cases
are included in the explicit inverse construction. -/
theorem cardinalPower_sum (A B C : V) :
    EquinumerousSets (cardinalPowerCarrier A (cardinalSumCarrier B C))
      (cardinalProductCarrier (cardinalPowerCarrier A B) (cardinalPowerCarrier A C)) := by
  apply equinumerous_of_inverse
    (fun h => kpair (graph B (fun x => value h (sumLeft x)))
      (graph C (fun y => value h (sumRight y))))
    (fun p => graph (cardinalSumCarrier B C) (sumCase (value (pairFirst p)) (value (pairSecond p))))
  · intro h hh
    have hH := mem_functionSet.mp hh
    apply kpair_mem_prod.mpr
    constructor
    · exact mem_functionSet.mpr (graph_isFunctionFrom (fun x hx =>
        function_value_mem hH (sumLeft_mem hx)))
    · exact mem_functionSet.mpr (graph_isFunctionFrom (fun y hy =>
        function_value_mem hH (sumRight_mem hy)))
  · intro p hp
    obtain ⟨f, hf, g, hg, rfl⟩ := mem_prod.mp hp
    simp only [pairFirst_kpair, pairSecond_kpair]
    apply mem_functionSet.mpr
    apply graph_isFunctionFrom
    intro x hx
    rcases mem_cardinalSumCarrier.mp hx with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
    · rw [sumCase_left]
      exact function_value_mem (mem_functionSet.mp hf) hb
    · rw [sumCase_right]
      exact function_value_mem (mem_functionSet.mp hg) hc
  · intro h hh
    have hH := mem_functionSet.mp hh
    apply graph_eq_of_values hH
    intro x hx
    simp only [pairFirst_kpair, pairSecond_kpair]
    rcases mem_cardinalSumCarrier.mp hx with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
    · rw [sumCase_left, value_graph_on B _ hb]
    · rw [sumCase_right, value_graph_on C _ hc]
  · intro p hp
    obtain ⟨f, hf, g, hg, rfl⟩ := mem_prod.mp hp
    simp only [pairFirst_kpair, pairSecond_kpair]
    congr 1
    · apply graph_eq_of_values (mem_functionSet.mp hf)
      intro x hx
      rw [value_graph_on _ _ (sumLeft_mem hx), sumCase_left]
    · apply graph_eq_of_values (mem_functionSet.mp hg)
      intro x hx
      rw [value_graph_on _ _ (sumRight_mem hx), sumCase_right]

/-!
## Currying and two exponents

**Equation (3.7).** For arbitrary cardinals,

$$(\kappa^\lambda)^\mu=\kappa^{\lambda\cdot\mu}.$$

A function from $C$ into the function space ${}^B A$ assigns an
$A$-valued function on $B$ to each $c\in C$. It therefore specifies
one value of $A$ for every pair $(b,c)\in B\times C$. This is
the correspondence usually called **currying** and **uncurrying**.

<details class="proof" markdown="1">
<summary>Proof</summary>

Given $h:C\to{}^B A$, define the function on $B\times C$ by
$(b,c)\mapsto h(c)(b)$. Conversely, given $k:B\times C\to A$,
assign to $c$ the graph on $B$ of $b\mapsto k(b,c)$. These graphs
are members of the internal function space, so they can themselves be
values of the outer graph. Evaluating twice proves the two inverse
equations; extensionality is used once for each function level.

</details>
-/

/-- **Source:** Jech, Chapter 3, equation (3.7), p.29.
**Statement:** An iterated cardinal power equals the power with the product
exponent. **Proof:** Uncurry nested function graphs and curry a function
on the product, checking the inverse equations by evaluation.
**Formalization:** Inner functions are themselves internal sets, so both
levels of the construction remain in the original universe. -/
theorem cardinalPower_power (A B C : V) :
    EquinumerousSets (cardinalPowerCarrier (cardinalPowerCarrier A B) C)
      (cardinalPowerCarrier A (cardinalProductCarrier B C)) := by
  apply equinumerous_of_inverse
    (fun h => graph (prod B C) (fun p => value (value h (pairSecond p)) (pairFirst p)))
    (fun k => graph C (fun c => graph B (fun b => value k (kpair b c))))
  · intro h hh
    have hH := mem_functionSet.mp hh
    apply mem_functionSet.mpr
    apply graph_isFunctionFrom
    intro p hp
    obtain ⟨b, hb, c, hc, rfl⟩ := mem_prod.mp hp
    rw [pairFirst_kpair, pairSecond_kpair]
    exact function_value_mem (mem_functionSet.mp (function_value_mem hH hc)) hb
  · intro k hk
    have hK := mem_functionSet.mp hk
    apply mem_functionSet.mpr
    apply graph_isFunctionFrom
    intro c hc
    exact mem_functionSet.mpr (graph_isFunctionFrom (fun b hb =>
      function_value_mem hK (kpair_mem_prod.mpr ⟨hb, hc⟩)))
  · intro h hh
    have hH := mem_functionSet.mp hh
    apply graph_eq_of_values hH
    intro c hc
    apply graph_eq_of_values (mem_functionSet.mp (function_value_mem hH hc))
    intro b hb
    rw [value_graph_on _ _ (kpair_mem_prod.mpr ⟨hb, hc⟩),
      pairFirst_kpair, pairSecond_kpair]
  · intro k hk
    have hK := mem_functionSet.mp hk
    apply graph_eq_of_values hK
    intro p hp
    obtain ⟨b, hb, c, hc, rfl⟩ := mem_prod.mp hp
    rw [pairFirst_kpair, pairSecond_kpair,
      value_graph_on C _ hc, value_graph_on B _ hb]

/-!
## Comparing function-space sizes

**Equation (3.8).** If $|A|\le|A'|$, then
$|{}^B A|\le|{}^B A'|$: postcompose each function with a fixed
injection from $A$ into $A'$.

**Equation (3.9).** If $0<|B|\le|C|$, then
$|{}^B A|\le|{}^C A|$. Fix an injection $i:B\to C$ and one
member $b_0\in B$. Extend each $h:B\to A$ along the image of
$i$, using $h(b_0)$ at all other inputs of $C$.

<details class="proof" markdown="1">
<summary>Proof of the two inequalities</summary>

Postcomposition with an injection is injective on functions: equal
postcomposites have equal values after the injection, hence equal
original values at every input.

For extension along an injection, recover $h(x)$ by evaluating the
extension at $i(x)$. Two equal extensions therefore came from equal
functions. The default value comes from the function being extended,
rather than being chosen independently in $A$. This includes an empty
base: then no function from the nonempty $B$ exists to be extended.
Only one given member of $B$ is used, not choices from a family of sets.

</details>
-/

/-- **Source:** Jech, Chapter 3, equation (3.8), p.29.
**Statement:** An injection of bases induces an injection of function spaces
with the same domain. **Proof:** Postcompose every function; pointwise
injectivity recovers the original graph.
**Formalization:** The function-space injection itself is a set-coded graph. -/
theorem cardinalPower_mono_base {A A' B : V} (hA : CardinalLE A A') :
    CardinalLE (cardinalPowerCarrier A B) (cardinalPowerCarrier A' B) := by
  obtain ⟨f, hf⟩ := hA
  let F := fun h => graph B (fun x => value f (value h x))
  refine ⟨graph (cardinalPowerCarrier A B) F, graph_isInjectionFrom ?_ ?_⟩
  · intro h hh
    apply mem_functionSet.mpr
    apply graph_isFunctionFrom
    intro x hx
    exact function_value_mem hf.1 (function_value_mem (mem_functionSet.mp hh) hx)
  · intro h k hh hk he
    have hH := mem_functionSet.mp hh
    have hK := mem_functionSet.mp hk
    apply function_ext hH.1 hK.1 (hH.2.1.trans hK.2.1.symm)
    intro x hx
    have hxB : x ∈ˢ B := hH.2.1 ▸ hx
    have hev := congrArg (fun q => value q x) he
    change value (graph B _) x = value (graph B _) x at hev
    rw [value_graph_on B _ hxB, value_graph_on B _ hxB] at hev
    exact hf.value_injective (function_value_mem hH hxB) (function_value_mem hK hxB) hev

/-- **Source:** Jech, Chapter 3, equation (3.9), p.29.
**Statement:** An injection from a nonempty exponent set into another
induces an injection between the corresponding power carriers.
**Proof:** Extend along the given injection, using the old function's
value at a fixed domain member outside the image; evaluation on the image
recovers the old function. **Formalization:** Includes an empty base and
uses no selection from a family of nonempty sets. -/
theorem cardinalPower_mono_exponent {A B C : V} (hB : B ≠ empty)
    (hBC : CardinalLE B C) :
    CardinalLE (cardinalPowerCarrier A B) (cardinalPowerCarrier A C) := by
  classical
  obtain ⟨b₀, hb₀⟩ := nonempty_iff_ne_empty.mpr hB
  obtain ⟨i, hi⟩ := hBC
  have hiR := hi.toRange
  let F := fun f => graph C (fun y =>
    if y ∈ˢ ran i then value f (value (Jech.Chapter01.inverse i) y) else value f b₀)
  have heval : ∀ f x, x ∈ˢ B → value (F f) (value i x) = value f x := by
    intro f x hx
    change value (graph C _) (value i x) = value f x
    rw [value_graph_on C _ (function_value_mem hi.1 hx)]
    have hxR : value i x ∈ˢ ran i := value_mem_ran hi.1.1 (hi.1.2.1.symm ▸ hx)
    rw [ite_eq_left hxR, bijection_inverse_value hiR hx]
  refine ⟨graph (cardinalPowerCarrier A B) F, graph_isInjectionFrom ?_ ?_⟩
  · intro f hf
    have hF := mem_functionSet.mp hf
    apply mem_functionSet.mpr
    apply graph_isFunctionFrom
    intro y _
    by_cases hy : y ∈ˢ ran i
    · rw [ite_eq_left hy]
      exact function_value_mem hF (function_value_mem (inverse_isBijectionFrom hiR).1 hy)
    · rw [ite_eq_right hy]
      exact function_value_mem hF hb₀
  · intro f g hf hg he
    have hF := mem_functionSet.mp hf
    have hG := mem_functionSet.mp hg
    apply function_ext hF.1 hG.1 (hF.2.1.trans hG.2.1.symm)
    intro x hx
    have hxB : x ∈ˢ B := hF.2.1 ▸ hx
    have hev := congrArg (fun q => value q (value i x)) he
    rw [heval f x hxB, heval g x hxB] at hev
    exact hev

/-!
## Empty domains, singleton codomains, and empty codomains

**Equation (3.10).** The boundary values of cardinal exponentiation are

$$\kappa^0=1,\qquad 1^\kappa=1,\qquad 0^\kappa=0
\quad\hbox{when }\kappa>0.$$

There is exactly one function with empty domain: the empty graph. A
function into a singleton must take the sole permitted value everywhere,
so it too is uniquely specified, even when the domain is empty. A
function from a nonempty domain to the empty codomain cannot assign a
value at a domain member, so no such function exists.

<details class="proof" markdown="1">
<summary>Proof</summary>

For an empty domain, function extensionality identifies every function
with the empty graph. For a singleton codomain, it identifies every
function with the constant graph. These function spaces are therefore
singletons and have size one. For a nonempty domain and empty codomain,
evaluation at one domain member would belong to empty, a contradiction.
The resulting function space is empty.

</details>
-/

/-- **Source:** Jech, Chapter 3, equation (3.10), p.29.
**Statement:** The function space with empty domain is the singleton empty
graph. **Proof:** Compare every function with an empty-domain graph.
**Formalization:** Exact set equality strengthens equinumerosity. -/
theorem functionSet_empty_domain (A : V) : functionSet empty A = sing empty := by
  have hge : graph (empty : V) (fun _ => (empty : V)) = empty := by
    apply eq_empty
    intro p hp
    obtain ⟨x, hx, _⟩ := mem_graph.mp hp
    exact not_mem_empty x hx
  apply ext
  intro f
  constructor
  · intro hf
    have hF := mem_functionSet.mp hf
    apply mem_sing.mpr
    calc
      f = graph empty (fun _ => (empty : V)) := by
        apply function_ext hF.1 (graph_isFunction _ _)
          (hF.2.1.trans (dom_graph _ _).symm)
        intro x hx
        exact (not_mem_empty x (hF.2.1 ▸ hx)).elim
      _ = empty := hge
  · intro hf
    obtain rfl := mem_sing.mp hf
    have hm : graph (empty : V) (fun _ => (empty : V)) ∈ˢ functionSet empty A :=
      mem_functionSet.mpr (graph_isFunctionFrom (fun x hx => (not_mem_empty x hx).elim))
    rw [hge] at hm
    exact hm

/-- **Source:** Jech, Chapter 3, equation (3.10), p.29.
**Statement:** The function space into a singleton contains exactly its
constant graph. **Proof:** Every value must equal the sole codomain member.
**Formalization:** Covers empty and nonempty domains. -/
theorem functionSet_singleton (A y : V) :
    functionSet A (sing y) = sing (graph A (fun _ => y)) := by
  apply ext
  intro f
  constructor
  · intro hf
    have hF := mem_functionSet.mp hf
    apply mem_sing.mpr
    apply function_ext hF.1 (graph_isFunction A _) (hF.2.1.trans (dom_graph A _).symm)
    intro x hx
    have hxA : x ∈ˢ A := hF.2.1 ▸ hx
    rw [value_graph_on A _ hxA]
    exact mem_sing.mp (function_value_mem hF hxA)
  · intro hf
    obtain rfl := mem_sing.mp hf
    exact mem_functionSet.mpr (graph_isFunctionFrom (fun _ _ => mem_sing.mpr rfl))

/-- **Source:** Jech, Chapter 3, equation (3.10), p.29.
**Statement:** There are no functions from a nonempty set to empty.
**Proof:** Evaluation at a domain member would belong to empty.
**Formalization:** Retains the nonempty-domain condition. -/
theorem functionSet_empty_codomain {A : V} (hA : A ≠ empty) :
    functionSet A (empty : V) = empty := by
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hA
  apply eq_empty
  intro f hf
  exact not_mem_empty (value f x) (function_value_mem (mem_functionSet.mp hf) hx)

/-- **Source:** Jech, Chapter 3, the unit cardinal in (3.10), p.29.
**Statement:** Any two singletons are equinumerous.
**Proof:** Their constant maps are inverse on the carriers.
**Formalization:** Their members need not be equal or ordinals. -/
theorem singletons_equinumerous (x y : V) : EquinumerousSets (sing x) (sing y) := by
  apply equinumerous_of_inverse (fun _ => y) (fun _ => x)
  · exact fun _ _ => mem_sing.mpr rfl
  · exact fun _ _ => mem_sing.mpr rfl
  · exact fun _ hx => (mem_sing.mp hx).symm
  · exact fun _ hy => (mem_sing.mp hy).symm

private theorem one_eq_singleton : (vsucc (empty : V)) = sing empty := by
  apply ext
  intro x
  rw [mem_vsucc, mem_sing]
  constructor
  · rintro (hx | hx)
    · exact (not_mem_empty x hx).elim
    · exact hx
  · exact Or.inr

/-- **Source:** Jech, Chapter 3, equation (3.10), p.29, first boundary.
**Statement:** Every cardinal to exponent zero is one.
**Proof:** The function space is the singleton empty graph.
**Formalization:** Uses the internal ordinal one as the target carrier. -/
theorem cardinalPower_zero (A : V) :
    EquinumerousSets (cardinalPowerCarrier A empty) (vsucc empty) := by
  unfold cardinalPowerCarrier
  rw [functionSet_empty_domain, one_eq_singleton]
  exact EquinumerousSets.refl _

/-- **Source:** Jech, Chapter 3, equation (3.10), p.29, second boundary.
**Statement:** Cardinal one to any exponent is one.
**Proof:** The function space has one constant function.
**Formalization:** Includes exponent zero. -/
theorem cardinalPower_one_base (A : V) :
    EquinumerousSets (cardinalPowerCarrier (vsucc empty) A) (vsucc empty) := by
  unfold cardinalPowerCarrier
  rw [one_eq_singleton, functionSet_singleton]
  exact singletons_equinumerous _ _

/-- **Source:** Jech, Chapter 3, equation (3.10), p.29, third boundary.
**Statement:** Cardinal zero to a positive exponent is zero.
**Proof:** The function space is empty.
**Formalization:** Retains the nonempty-domain hypothesis. -/
theorem cardinalPower_zero_base {A : V} (hA : A ≠ empty) :
    EquinumerousSets (cardinalPowerCarrier empty A) empty := by
  unfold cardinalPowerCarrier
  rw [functionSet_empty_codomain hA]
  exact EquinumerousSets.refl _

/-!
## Cantor's inequality for a larger base

**Corollary.** For every cardinal $\kappa$ and every cardinal
$\lambda>1$, we have $\kappa<\lambda^\kappa$. In particular,
$\kappa<\kappa^\kappa$ when $\kappa\ne1$.

<details class="proof" markdown="1">
<summary>Proof</summary>

Cantor's theorem and characteristic functions give
$\kappa<2^\kappa$. An injection of the two-element set into the base
$\lambda$ induces an injection $2^\kappa\to\lambda^\kappa$ by
postcomposition. Equality between $\kappa$ and the larger power would
therefore inject $2^\kappa$ back into $\kappa$, contradicting the
strict binary-power inequality.

For the self-power conclusion, a nonzero ordinal other than one contains
two elements. The remaining case is zero: $0^0=1$, so $0<0^0$ as well.
At one the strict assertion fails, because $1^1=1$.

</details>

These are cardinal function-space comparisons. They do not assert
the corresponding strict inequalities for ordinal exponentiation.
-/

/-- **Source:** Jech, Chapter 3, Cantor corollary after Lemma 3.3 and before
Theorem 3.11, pp. 29, 33. **Statement:** Every set is strictly smaller than
its binary function-space power. **Proof:** Transport Cantor's strict
power-set comparison through the characteristic-function bijection.
**Formalization:** Applies to arbitrary sets, including the empty set. -/
theorem cardinal_lt_binary_power (A : V) :
    CardinalLT A (cardinalPowerCarrier (vsucc (vsucc empty)) A) := by
  have hc := cantor A
  have he := powerSet_equinumerous_binaryFunctions A
  exact ⟨hc.1.trans he.cardinalLE, fun hb => hc.2 (hb.trans he.symm)⟩

/-- **Source:** Jech, Chapter 3, larger-base Cantor corollary, p. 33.
**Statement:** If a base admits two distinct labels, its power over `A`
is strictly larger than `A`. **Proof:** Postcompose binary functions with
the two-label injection and use Cantor–Bernstein to preserve strictness.
**Formalization:** The hypothesis is the internal injection of cardinal two. -/
theorem cardinal_lt_power_of_two_le {A B : V} (hB : CardinalLE (vnat 2 : V) B) :
    CardinalLT A (cardinalPowerCarrier B A) := by
  have hc := cardinal_lt_binary_power A
  have hi : CardinalLE (cardinalPowerCarrier (vnat 2) A) (cardinalPowerCarrier B A) :=
    cardinalPower_mono_base hB
  refine ⟨hc.1.trans hi, ?_⟩
  intro he
  exact hc.2 (cantor_bernstein hc.1 (hi.trans he.symm.cardinalLE))

/-- **Source:** Jech, Chapter 3, larger-base Cantor corollary, p. 33.
**Statement:** An ordinal base greater than one gives a cardinal power
strictly larger than its exponent set. **Proof:** The ordinal base contains
the two-element natural ordinal, giving the required two-label injection.
**Formalization:** The exponent set need not itself be well-orderable. -/
theorem cardinal_lt_power_of_ordinal_base {A B : V} (hB : IsOrdinal B)
    (hOne : vsucc (empty : V) ∈ˢ B) : CardinalLT A (cardinalPowerCarrier B A) := by
  apply cardinal_lt_power_of_two_le
  apply cardinalLE_of_subset
  intro x hx
  change x ∈ˢ vsucc (vsucc (empty : V)) at hx
  rcases mem_vsucc.mp hx with hx | rfl
  · exact hB.transitive (vsucc empty) x hOne hx
  · exact hOne

/-- **Source:** Jech, Chapter 3, self-power corollary before Theorem 3.11,
p. 33. **Statement:** An ordinal other than one is strictly smaller in
cardinality than its own cardinal power. **Proof:** Nonzero ordinals other
than one contain two; at zero both zero-th power carriers are singletons.
**Formalization:** Includes the source's exceptional zero boundary explicitly. -/
theorem cardinal_lt_self_power {k : V} (hk : IsOrdinal k)
    (hne : k ≠ vsucc empty) : CardinalLT k (cardinalPowerCarrier k k) := by
  classical
  by_cases hz : k = empty
  · subst k
    have he : (cardinalPowerCarrier empty empty : V) = cardinalPowerCarrier (vnat 2) empty := by
      unfold cardinalPowerCarrier
      rw [functionSet_empty_domain, functionSet_empty_domain]
    rw [he]
    exact cardinal_lt_binary_power empty
  · apply cardinal_lt_power_of_ordinal_base hk
    rcases (ordinal_empty.succ.trichotomy hk) with h | h | h
    · exact h
    · exact False.elim (hne h.symm)
    · rcases mem_vsucc.mp h with h | h
      · exact (not_mem_empty k h).elim
      · exact False.elim (hz h)

end Jech.Chapter03
