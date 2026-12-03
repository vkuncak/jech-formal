import Jech.Chapter05.IndexedCardinals

/-!
# Sized subsets and bounded exponents

## The families of large and small subsets

For a cardinal $\lambda$, the notation $[A]^\lambda$ denotes
the subsets of $A$ with cardinality exactly $\lambda$. The related
notation $[A]^{<\kappa}$, also written $P_\kappa(A)$, denotes
the subsets with cardinality strictly below $\kappa$.
These are actual bounded families inside the power set of $A$.

The exponent notation $\kappa^{<\lambda}$ records the supremum
of all $\kappa^\mu$ for cardinals $\mu<\lambda$. A single
definition as an internal union works at both limit and successor
cardinal bounds. At a successor bound $\lambda^+$, the exponent
$\lambda$ itself occurs, and every earlier cardinal exponent is at
most $\lambda$. For a nonempty base the supremum is therefore
exactly $\kappa^\lambda$, as stipulated after equation (5.10).

<details class="proof" markdown="1">
<summary>Bounding the exponent supremum</summary>

Separate the cardinal members from the exponent bound, use Replacement
to take their cardinal powers, and take the union. A union of cardinal
ordinals is again a cardinal. Each displayed power is contained in
the union, and any common upper bound contains the union.

For a successor cardinal bound, Hartogs membership gives an injection
from every smaller cardinal into the predecessor. Extend functions
along this injection. If the smaller exponent is empty, the function
set has only its empty graph; the nonempty base supplies a constant
function into which it can be injected. Thus the monotonicity includes
the zero-exponent case needed in the supremum.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, equation (5.9), p.51.
**Definition:** The sized-subset family contains the subsets of A whose canonical cardinality equals the specified cardinal.
**Rationale:** This is the actual set denoted by the bracket notation in the source.
**Formalization:** Separation bounds every member by the power set of A. -/
noncomputable def cardinalSubsets (hAC : AxiomOfChoice V) (A l : V) : V :=
  sep (power A) (fun X => cardinality hAC X = l)

/-- **Source:** Jech, Chapter 5, membership in equation (5.9), p.51.
**Statement:** Sized-subset membership is subset inclusion and equality of canonical cardinality.
**Proof:** Expand Separation and power-set membership.
**Formalization:** The definition is total, while later size theorems assume a cardinal parameter. -/
theorem mem_cardinalSubsets (hAC : AxiomOfChoice V) {A l X : V} :
    X ∈ˢ cardinalSubsets hAC A l ↔ X ⊆ˢ A ∧ cardinality hAC X = l := by
  rw [cardinalSubsets, mem_sep, mem_power]
  rfl

/-- **Source:** Jech, Chapter 5, equation (5.11), p.52.
**Definition:** The small-subset family contains the subsets of A whose canonical cardinality is strictly below the bound.
**Rationale:** This is the source's P_kappa(A) notation.
**Formalization:** Strict cardinal comparison is membership of the cardinal representatives. -/
noncomputable def smallCardinalSubsets (hAC : AxiomOfChoice V) (A k : V) : V :=
  sep (power A) (fun X => cardinality hAC X ∈ˢ k)

/-- **Source:** Jech, Chapter 5, membership in equation (5.11), p.52.
**Statement:** Small-subset membership is subset inclusion and a strict cardinality bound.
**Proof:** Expand the bounded Separation definition.
**Formalization:** The source's strict inequality is retained explicitly. -/
theorem mem_smallCardinalSubsets (hAC : AxiomOfChoice V) {A k X : V} :
    X ∈ˢ smallCardinalSubsets hAC A k ↔ X ⊆ˢ A ∧ cardinality hAC X ∈ˢ k := by
  rw [smallCardinalSubsets, mem_sep, mem_power]
  rfl

/-- **Source:** Jech, Chapter 5, equation (5.10), p.52.
**Definition:** The bounded cardinal power is the supremum of all powers with a cardinal exponent below the bound.
**Rationale:** One uniform definition realizes the source's limit clause and its proved successor convention.
**Formalization:** The exponent family is bounded by the actual set l; Replacement and Union form its supremum. -/
noncomputable def cardinalPowBelow (hAC : AxiomOfChoice V) (k l : V) : V :=
  sUnion (image (cardinalPow hAC k) (sep l IsCardinal))

/-- **Source:** Jech, Chapter 5, supremum in equation (5.10), p.52.
**Statement:** Every bounded cardinal power is a cardinal ordinal.
**Proof:** A union of a set of cardinal ordinals is a cardinal.
**Formalization:** Includes an empty exponent family. -/
theorem cardinalPowBelow_isCardinal (hAC : AxiomOfChoice V) (k l : V) :
    IsCardinal (cardinalPowBelow hAC k l) := by
  apply cardinal_sup
  intro p hp
  obtain ⟨m, _, rfl⟩ := mem_image.mp hp
  exact (cardinalArithmetic_isCardinal hAC k m).2.2

/-- **Source:** Jech, Chapter 5, upper bounds in equation (5.10), p.52.
**Statement:** Each power at a smaller cardinal exponent is contained in the bounded power.
**Proof:** Its value occurs in the family whose union defines the supremum.
**Formalization:** Both the cardinalhood and strict exponent bound are explicit. -/
theorem cardinalPow_le_below (hAC : AxiomOfChoice V) {k l m : V}
    (hm : IsCardinal m) (hml : m ∈ˢ l) :
    cardinalPow hAC k m ⊆ˢ cardinalPowBelow hAC k l :=
  subset_union_of_mem (mem_image.mpr ⟨m, mem_sep.mpr ⟨hml, hm⟩, rfl⟩)

/-- **Source:** Jech, Chapter 5, least upper bound in equation (5.10), p.52.
**Statement:** A common upper bound for all smaller-cardinal powers contains the bounded power.
**Proof:** Every member of the defining union belongs to one of those powers.
**Formalization:** The upper bound may be any internal set. -/
theorem cardinalPowBelow_le (hAC : AxiomOfChoice V) {k l B : V}
    (h : ∀ m, IsCardinal m → m ∈ˢ l → cardinalPow hAC k m ⊆ˢ B) :
    cardinalPowBelow hAC k l ⊆ˢ B := by
  intro x hx
  obtain ⟨p, hp, hx⟩ := mem_sUnion.mp hx
  obtain ⟨m, hm, rfl⟩ := mem_image.mp hp
  exact h m (mem_sep.mp hm).2 (mem_sep.mp hm).1 x hx

/-- **Source:** Jech, Chapter 5, monotonicity of bounded exponentiation, p.52.
**Statement:** Enlarging the exponent bound enlarges the bounded power.
**Proof:** Every earlier cardinal exponent is still available in the larger bound.
**Formalization:** Uses actual inclusion of the exponent bounds. -/
theorem cardinalPowBelow_mono (hAC : AxiomOfChoice V) {k l m : V} (hlm : l ⊆ˢ m) :
    cardinalPowBelow hAC k l ⊆ˢ cardinalPowBelow hAC k m :=
  cardinalPowBelow_le hAC (fun _ hp hpl => cardinalPow_le_below hAC hp (hlm _ hpl))

/-- **Source:** Jech, Chapter 5, zero-exponent boundary in bounded powers, p.52.
**Statement:** For a nonempty base, exponentiation is monotone even when the smaller exponent is empty.
**Proof:** Use the old extension theorem for nonempty exponents; otherwise inject the unique empty function into a constant function.
**Formalization:** The nonempty-base premise exactly supplies the missing constant value. -/
theorem cardinalPower_mono_exponent_nonempty_base {A B C : V} (hA : A ≠ empty)
    (hBC : CardinalLE B C) : CardinalLE (cardinalPowerCarrier A B) (cardinalPowerCarrier A C) := by
  classical
  by_cases hB : B = empty
  · subst B
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hA
    refine ⟨graph (functionSet empty A) (fun _ => graph C (fun _ => a)), graph_isInjectionFrom ?_ ?_⟩
    · intro _ _
      exact mem_functionSet.mpr (graph_isFunctionFrom (fun _ _ => ha))
    · intro f g hf hg _
      rw [functionSet_empty_domain] at hf hg
      exact (mem_sing.mp hf).trans (mem_sing.mp hg).symm
  · exact cardinalPower_mono_exponent hB hBC

/-- **Source:** Jech, Chapter 5, monotonicity at all exponent sizes, p.52.
**Statement:** With a nonempty base, an exponent injection gives inclusion of canonical cardinal powers, including exponent zero.
**Proof:** Normalize the preceding carrier injection.
**Formalization:** This boundary-complete form supports the successor supremum calculation. -/
theorem cardinalPow_mono_exponent_nonempty_base (hAC : AxiomOfChoice V) {A B C : V}
    (hA : A ≠ empty) (hBC : CardinalLE B C) : cardinalPow hAC A B ⊆ˢ cardinalPow hAC A C :=
  (cardinality_le_iff hAC).mpr (cardinalPower_mono_exponent_nonempty_base hA hBC)

/-- **Source:** Jech, Chapter 5, successor convention after equation (5.10), p.52.
**Statement:** The bounded power below a cardinal successor equals the power at its predecessor cardinal, for every nonempty base.
**Proof:** The predecessor occurs in the supremum; Hartogs membership and exponent monotonicity bound every other term by it.
**Formalization:** Proves the source convention from the uniform supremum definition, including its zero-exponent boundary. -/
theorem cardinalPowBelow_successor (hAC : AxiomOfChoice V) {k l : V}
    (hk : k ≠ empty) (hl : IsCardinal l) :
    cardinalPowBelow hAC k (cardinalSuccessor l) = cardinalPow hAC k l := by
  apply Subset.antisymm
  · apply cardinalPowBelow_le hAC
    intro m _ hm
    exact cardinalPow_mono_exponent_nonempty_base hAC hk (mem_hartogs_iff.mp hm).2
  · exact cardinalPow_le_below hAC hl (cardinalSuccessor_gt hl.ordinal)

/-!
## Lemma 5.7: counting subsets of a prescribed size

**Statement.** Suppose $A$ is infinite, $\lambda$ is a cardinal,
and $\lambda\leq|A|$. Then

$$|[A]^\lambda|=|A|^\lambda.$$

The infinitude of the base is part of the surrounding cardinal-arithmetic
context and is made explicit here. Without it the assertion is false:
a two-element set has one two-element subset, whereas $2^2=4$.
The theorem below includes positive finite $\lambda$ as well as
infinite $\lambda$. At $\lambda=0$, both families are singletons.

There are two useful ways to encode the objects. Every function on
$\lambda$ has a graph of size $\lambda$, sitting inside
$\lambda\times A$. Since $A$ is infinite and $0<\lambda\leq|A|$,
this product has the same size as $A$. A product bijection therefore
encodes each function graph as a distinct $\lambda$-sized subset of
$A$. In the reverse direction, choose one bijective enumeration of
each $\lambda$-sized subset. Different subsets have different ranges,
so these chosen enumerations are different functions.

<details class="proof" markdown="1">
<summary>The two injections, including the Choice step</summary>

For the first injection, a function graph is equinumerous with its
domain via $i\mapsto(i,f(i))$. Transport that graph through one
fixed bijection $\lambda\times A\to A$. Injectivity of the
bijection makes direct image injective on subsets, so no two function
graphs acquire the same encoding.

For the second injection, every member $X$ of $[A]^\lambda$ has a
bijection $\lambda\to X$. All these possible enumeration graphs
belong to the single internal set $A^\lambda$. Apply bounded AC
once to select one graph for each $X$. Its range is exactly $X$,
which proves injectivity of the selection. Cantor–Bernstein completes
the comparison. The empty-exponent case is handled separately and
requires no nonempty product factor.

</details>
-/

/-- **Source:** Jech, Chapter 5, zero-sized subsets in equation (5.9), p.51.
**Statement:** A set has cardinality zero exactly when it is empty.
**Proof:** An internal bijection into the empty representative forces every putative domain value into the empty set.
**Formalization:** Makes the zero-exponent boundary explicit. -/
theorem cardinality_eq_empty_iff (hAC : AxiomOfChoice V) {A : V} :
    cardinality hAC A = empty ↔ A = empty := by
  constructor
  · intro he
    obtain ⟨f, hf⟩ := cardinality_equinumerous hAC A
    apply eq_empty
    intro x hx
    have hv := function_value_mem hf.1 hx
    rw [he] at hv
    exact not_mem_empty _ hv
  · intro he
    rw [he, cardinality_empty]

/-- **Source:** Jech, Chapter 5, empty-exponent instance of Lemma 5.7, p.51.
**Statement:** The family of zero-sized subsets consists of the one empty subset.
**Proof:** Cardinality zero characterizes the empty set, which is a subset of every carrier.
**Formalization:** This establishes the boundary case independently of infinitude. -/
theorem cardinalSubsets_zero (hAC : AxiomOfChoice V) (A : V) :
    cardinalSubsets hAC A empty = sing empty := by
  apply ext
  intro X
  rw [mem_cardinalSubsets, mem_sing]
  constructor
  · intro h
    exact (cardinality_eq_empty_iff hAC).mp h.2
  · intro he
    subst X
    exact ⟨empty_subset A, cardinality_empty hAC⟩

/-- **Source:** Jech, Chapter 5, size of a function graph in the proof of Lemma 5.7, p.52.
**Statement:** An actual function graph is equinumerous with its exact domain.
**Proof:** Send each input to its unique evaluation pair; every graph pair is obtained this way.
**Formalization:** The comparison itself is witnessed by an internal graph. -/
theorem functionGraph_equinumerous_domain {f A B : V} (hf : IsFunctionFrom f A B) :
    EquinumerousSets f A := by
  apply EquinumerousSets.symm
  refine ⟨graph A (fun i => kpair i (value f i)), graph_isBijectionFrom ?_ ?_ ?_⟩
  · intro i hi
    exact pair_value_mem hf.1 (hf.2.1.symm ▸ hi)
  · intro i j _ _ he
    exact (kpair_inj he).1
  · intro p hp
    obtain ⟨i, x, rfl⟩ := hf.1.1 p hp
    refine ⟨i, hf.2.1 ▸ mem_dom.mpr ⟨x, hp⟩, ?_⟩
    rw [value_eq_of_pair hf.1 hp]

/-- **Source:** Jech, Chapter 5, transporting a sized graph in Lemma 5.7, p.52.
**Statement:** An injection preserves the cardinality of every subset of its source under direct image.
**Proof:** Restrict its value assignment to the subset; it remains injective and is onto that image.
**Formalization:** The result supplies the actual restricted image bijection graph. -/
theorem image_equinumerous_of_injection {f A B X : V} (hf : IsInjectionFrom f A B)
    (hX : X ⊆ˢ A) : EquinumerousSets X (image (value f) X) := by
  refine ⟨graph X (value f), graph_isBijectionFrom
    (fun x hx => mem_image.mpr ⟨x, hx, rfl⟩) ?_ ?_⟩
  · intro x y hx hy he
    exact hf.value_injective (hX x hx) (hX y hy) he
  · intro y hy
    obtain ⟨x, hx, he⟩ := mem_image.mp hy
    exact ⟨x, hx, he.symm⟩

/-- **Source:** Jech, Chapter 5, distinct encodings in Lemma 5.7, p.52.
**Statement:** Direct image under an injection is injective on subsets of its source.
**Proof:** A matching image member has the same original preimage by injectivity.
**Formalization:** Equality is recovered as actual set extensionality. -/
theorem image_injective_on_subsets {f A B X Y : V} (hf : IsInjectionFrom f A B)
    (hX : X ⊆ˢ A) (hY : Y ⊆ˢ A) (he : image (value f) X = image (value f) Y) : X = Y := by
  have hsub : ∀ X Y, X ⊆ˢ A → Y ⊆ˢ A → image (value f) X = image (value f) Y → X ⊆ˢ Y := by
    intro X Y hX hY he x hx
    have hm : value f x ∈ˢ image (value f) Y := he ▸ mem_image.mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := mem_image.mp hm
    exact (hf.value_injective (hX x hx) (hY y hy) hxy).symm ▸ hy
  exact Subset.antisymm (hsub X Y hX hY he) (hsub Y X hY hX he.symm)

/-- **Source:** Jech, Chapter 5, product absorption used in Lemma 5.7, p.52.
**Statement:** An infinite set absorbs a Cartesian factor that is nonempty and no larger in cardinality.
**Proof:** Bound both factors by the infinite cardinality of the large set, and inject the large set back using one fixed left coordinate.
**Formalization:** Includes positive finite left factors, with their nonemptiness explicit. -/
theorem product_small_nonempty_left_equinumerous (hAC : AxiomOfChoice V) {A B : V}
    (hA : InfiniteSet A) (hB : B ≠ empty) (hBA : CardinalLE B A) :
    EquinumerousSets (prod B A) A := by
  have he := cardinality_equinumerous hAC A
  apply cantor_bernstein
  · exact (cardinalProduct_le_infinite_cardinal (cardinality_isCardinal hAC A)
      (omega_subset_cardinality hAC hA) (hBA.trans he.cardinalLE) he.cardinalLE).trans he.symm.cardinalLE
  · obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.mpr hB
    exact ⟨graph A (kpair b), graph_isInjectionFrom
      (fun _ ha => kpair_mem_prod.mpr ⟨hb, ha⟩) (fun _ _ _ _ he => (kpair_inj he).2)⟩

/-- **Source:** Jech, Chapter 5, selected enumerations in the proof of Lemma 5.7, p.52.
**Statement:** Sized subsets inject into the function set on their size under AC.
**Proof:** Simultaneously select a bijective enumeration of each subset from the bounded function space; exact ranges distinguish them.
**Formalization:** The selecting function and every selected enumeration are actual internal graphs.
**Axiom note:** This is the precise simultaneous enumeration step requiring AC. -/
theorem cardinalSubsets_le_power (hAC : AxiomOfChoice V) {A l : V} (_hl : IsCardinal l) :
    CardinalLE (cardinalSubsets hAC A l) (cardinalPowerCarrier A l) := by
  obtain ⟨B, hB, henum⟩ := hAC.select (cardinalSubsets hAC A l) (functionSet l A)
    (fun X f => IsBijectionFrom f l X) (by
      intro X hX
      have h := (mem_cardinalSubsets hAC).mp hX
      have he := cardinality_equinumerous hAC X
      rw [h.2] at he
      obtain ⟨f, hf⟩ := he.symm
      exact ⟨f, mem_functionSet.mpr ⟨hf.1.1, hf.1.2.1,
        fun x hx => h.1 x (hf.1.2.2 x hx)⟩, hf⟩)
  refine ⟨B, hB, ?_⟩
  intro X Y z hXz hYz
  have hX := hB.2.1 ▸ mem_dom.mpr ⟨z, hXz⟩
  have hY := hB.2.1 ▸ mem_dom.mpr ⟨z, hYz⟩
  have hx := (henum X hX).2.2
  have hy := (henum Y hY).2.2
  rw [value_eq_of_pair hB.1 hXz] at hx
  rw [value_eq_of_pair hB.1 hYz] at hy
  exact hx.symm.trans hy

/-- **Source:** Jech, Chapter 5, function-graph encoding in the proof of Lemma 5.7, p.52.
**Statement:** For an infinite base and a nonzero smaller cardinal exponent, its function set injects into the family of subsets of that exponent's size.
**Proof:** Transport each function graph of that size through a fixed bijection from the exponent-base product onto the base.
**Formalization:** Injectivity is established for direct images of actual graph subsets. -/
theorem power_le_cardinalSubsets (hAC : AxiomOfChoice V) {A l : V}
    (hA : InfiniteSet A) (hl : IsCardinal l) (hln : l ≠ empty) (hle : CardinalLE l A) :
    CardinalLE (cardinalPowerCarrier A l) (cardinalSubsets hAC A l) := by
  obtain ⟨b, hb⟩ := product_small_nonempty_left_equinumerous hAC hA hln hle
  have hbinj : IsInjectionFrom b (prod l A) A := ⟨hb.1, hb.2.1⟩
  refine ⟨graph (cardinalPowerCarrier A l) (fun f => image (value b) f), graph_isInjectionFrom ?_ ?_⟩
  · intro f hf
    have hF := mem_functionSet.mp hf
    have hsub := function_subset_prod hF
    apply (mem_cardinalSubsets hAC).mpr
    refine ⟨?_, cardinality_eq_of_cardinal hAC hl
      ((image_equinumerous_of_injection hbinj hsub).symm.trans (functionGraph_equinumerous_domain hF))⟩
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact function_value_mem hb.1 (hsub p hp)
  · intro f g hf hg he
    exact image_injective_on_subsets hbinj (function_subset_prod (mem_functionSet.mp hf))
      (function_subset_prod (mem_functionSet.mp hg)) he

/-- **Source:** Jech, Chapter 5, Lemma 5.7 with its infinite-cardinal context, pp.51–52.
**Statement:** For an infinite set and any cardinal no larger than it, the family of subsets of that size is equinumerous with the corresponding function set.
**Proof:** Combine the selected-enumeration injection with the graph-encoding injection; treat exponent zero by the two singleton identities.
**Formalization:** The infinite-base hypothesis is explicit; positive finite and zero exponents are also covered correctly. -/
theorem cardinalSubsets_equinumerous_power (hAC : AxiomOfChoice V) {A l : V}
    (hA : InfiniteSet A) (hl : IsCardinal l) (hle : CardinalLE l A) :
    EquinumerousSets (cardinalSubsets hAC A l) (cardinalPowerCarrier A l) := by
  classical
  by_cases hln : l = empty
  · subst l
    rw [cardinalSubsets_zero]
    change EquinumerousSets (sing empty) (functionSet empty A)
    rw [functionSet_empty_domain]
    exact EquinumerousSets.refl _
  · exact cantor_bernstein (cardinalSubsets_le_power hAC hl)
      (power_le_cardinalSubsets hAC hA hl hln hle)

/-- **Source:** Jech, Chapter 5, cardinal equation in Lemma 5.7, pp.51–52.
**Statement:** The cardinality of the family of lambda-sized subsets of an infinite set equals its lambda-th cardinal power.
**Proof:** Take cardinal representatives of the proved carrier bijection.
**Formalization:** The exponent is a cardinal and its comparison with the base is an actual injection. -/
theorem cardinality_cardinalSubsets (hAC : AxiomOfChoice V) {A l : V}
    (hA : InfiniteSet A) (hl : IsCardinal l) (hle : CardinalLE l A) :
    cardinality hAC (cardinalSubsets hAC A l) = cardinalPow hAC A l :=
  cardinality_congr hAC (cardinalSubsets_equinumerous_power hAC hA hl hle)

end Jech.Chapter05
