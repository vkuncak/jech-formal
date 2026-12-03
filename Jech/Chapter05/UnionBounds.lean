import Jech.Chapter05.Cardinality

/-!
# Bounding unions and the regularity of successors

## Two coordinates for a member of a union

A member of a union can occur in many sets of the family. To bound the
size of the union, record one set containing it and then its position
in a chosen enumeration of that set. The two coordinates distinguish
the element even when the original family overlaps.

More generally, suppose each member $X$ of a family $S$ injects into
a fixed set $K$. AC lets us choose these injections simultaneously.
It also lets us assign to each $x\in\bigcup S$ one input set
$X_x\in S$ containing it. The map

$$x\longmapsto\bigl(X_x,f_{X_x}(x)\bigr)$$

injects $\bigcup S$ into $S\times K$: equality of the first
coordinates identifies the injection, and equality of the second
coordinates then identifies its input.

**Lemma 5.2.** Assuming AC,

$$\left|\bigcup S\right|
  \le |S|\cdot\sup\{|X|:X\in S\}.$$

Take $K$ to be the supremum of the member cardinals. Each chosen
cardinal is included in this supremum, so each $X$ injects into it.
Replace the family $S$ by its cardinal representative in the product.
This also handles the empty family and families of empty sets. The
argument uses only injections on their actual domains; it never needs
to invent values for missing positions in a shorter enumeration.

<details class="proof" markdown="1">
<summary>Proof of the uniform injection and Lemma 5.2</summary>

Put $U=\bigcup S$. Every injection from an input $X$ to $K$ is
a subset of $U\times K$, so all possible such graphs lie in the
one set $\mathcal P(U\times K)$. Bounded relational Choice can
therefore choose one injection graph for each $X\in S$.

For every $x\in U$, its possible containing inputs form a nonempty
subset of $S$. A second bounded selection gives $X_x$. The displayed
pair assignment has its values in $S\times K$ and is injective by
the coordinate argument above. Its graph is an actual internal set.

For the lemma, the supremum is the union of the internal image of
$S$ under the cardinality map. Chapter 3 proves that such a union
of cardinals is a cardinal, including when the family is empty.
Each member cardinal is included in that union. Compose the
representative bijection for $X$ with this inclusion, then apply
the uniform injection just proved.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, injection underlying Lemma 5.2, p. 49.
**Statement:** If every member of S injects into K, its union injects
into S times K under AC.
**Proof:** Choose the member injections and one containing input for each
union element; pair that input with its injection value.
**Formalization:** Bounds all possible member maps in one internal power set.
**Axiom note:** Both simultaneous selections consume the explicit AC premise. -/
theorem union_cardinalLE_product (hAC : AxiomOfChoice V) {S K : V}
    (hbound : ∀ X, X ∈ˢ S → CardinalLE X K) :
    CardinalLE (sUnion S) (prod S K) := by
  let U := sUnion S
  have hsub : ∀ X, X ∈ˢ S → X ⊆ˢ U :=
    fun X hX x hx => mem_sUnion.mpr ⟨X, hX, hx⟩
  obtain ⟨F, _, hF⟩ := hAC.select S (power (prod U K))
    (fun X f => IsInjectionFrom f X K) (by
      intro X hX
      obtain ⟨f, hf⟩ := hbound X hX
      refine ⟨f, mem_power.mpr ?_, hf⟩
      intro p hp
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp (function_subset_prod hf.1 p hp)
      exact kpair_mem_prod.mpr ⟨hsub X hX x hx, hy⟩)
  obtain ⟨M, hM, hm⟩ := hAC.select U S (fun x X => x ∈ˢ X) (by
    intro x hx
    exact mem_sUnion.mp hx)
  let J := fun x => kpair (value M x) (value (value F (value M x)) x)
  refine ⟨graph U J, graph_isInjectionFrom ?_ ?_⟩
  · intro x hx
    have hMX := function_value_mem hM hx
    exact kpair_mem_prod.mpr ⟨hMX, function_value_mem (hF _ hMX).1 (hm x hx)⟩
  · intro x y hx hy he
    have hp := kpair_inj he
    have hxX := hm x hx
    have hyX := hm y hy
    have heval := hp.2
    rw [hp.1] at hxX heval
    exact (hF _ (function_value_mem hM hy)).value_injective hxX hyX heval

/-- **Source:** Jech, Chapter 5, supremum in Lemma 5.2, p. 49.
**Definition:** The supremum of the cardinalities of a family's members.
**Rationale:** Supplies one common ordinal bound for all its member sizes.
**Formalization:** Actual Replacement image followed by Union. -/
noncomputable def memberCardinalSup (hAC : AxiomOfChoice V) (S : V) : V :=
  sUnion (image (cardinality hAC) S)

/-- **Source:** Jech, Chapter 5, supremum in Lemma 5.2, p. 49.
**Statement:** The supremum of member cardinals is a cardinal, including
the empty-family case.
**Proof:** Apply the previously proved cardinal-supremum theorem.
**Formalization:** Uses no nonempty-supremum convention. -/
theorem memberCardinalSup_isCardinal (hAC : AxiomOfChoice V) (S : V) :
    IsCardinal (memberCardinalSup hAC S) := by
  apply cardinal_sup
  intro k hk
  obtain ⟨X, _, rfl⟩ := mem_image.mp hk
  exact cardinality_isCardinal hAC X

/-- **Source:** Jech, Chapter 5, common bound in Lemma 5.2, p. 49.
**Statement:** Every family member injects into the member-cardinal supremum.
**Proof:** Transport to its cardinal and include that cardinal in the union.
**Formalization:** Gives actual injection existence for use by bounded Choice. -/
theorem member_cardinalLE_sup (hAC : AxiomOfChoice V) {S X : V} (hX : X ∈ˢ S) :
    CardinalLE X (memberCardinalSup hAC S) :=
  (cardinality_equinumerous hAC X).cardinalLE.trans
    (cardinalLE_of_subset (subset_union_of_mem (mem_image.mpr ⟨X, hX, rfl⟩)))

/-- **Source:** Jech, Chapter 5, Lemma 5.2, p. 49.
**Statement:** The cardinal of a union is at most the cardinal product of
the family size with the supremum of its member sizes.
**Proof:** Apply the uniform union injection and transport the family factor
to its cardinal representative.
**Formalization:** The right side is the cardinality of the actual product,
the precise set-level meaning of cardinal multiplication. -/
theorem union_cardinality_bound (hAC : AxiomOfChoice V) (S : V) :
    cardinality hAC (sUnion S) ⊆ˢ
      cardinality hAC (prod (cardinality hAC S) (memberCardinalSup hAC S)) := by
  apply (cardinality_le_iff hAC).mpr
  exact (union_cardinalLE_product hAC (fun _ hX => member_cardinalLE_sup hAC hX)).trans
    (cardinalProduct_congr (cardinality_equinumerous hAC S)
      (EquinumerousSets.refl (memberCardinalSup hAC S))).cardinalLE

/-!
## A union bounded by one infinite cardinal

If the family itself and each of its members have cardinality at most
an infinite cardinal $\kappa$, the union has cardinality at most
$\kappa$. The product bound just proved reduces this assertion to
$\kappa\cdot\kappa=\kappa$.

If the family has cardinality exactly $\kappa$ and every member
also has cardinality exactly $\kappa$, its union has cardinality
exactly $\kappa$. The upper bound is the preceding result. For the
lower bound, choose one member of the nonempty family and include it
in the union. This distinction between an upper bound and equality
matters when some members are smaller or the whole family is empty.
-/

/-- **Source:** Jech, Chapter 5, consequence of Lemma 5.2, p. 49.
**Statement:** A family and all its members bounded in size by an infinite
cardinal have union bounded by that cardinal.
**Proof:** Use the union/product injection and the infinite cardinal square.
**Formalization:** The family may be empty and its members may be finite. -/
theorem union_cardinalLE_infinite (hAC : AxiomOfChoice V) {S k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) (hS : CardinalLE S k)
    (hbound : ∀ X, X ∈ˢ S → CardinalLE X k) : CardinalLE (sUnion S) k :=
  (union_cardinalLE_product hAC hbound).trans
    (cardinalProduct_le_infinite_cardinal hk hω hS (CardinalLE.refl k))

/-- **Source:** Jech, Chapter 5, equality consequence after Lemma 5.2, p. 49.
**Statement:** The union of k many sets each equinumerous with an infinite
cardinal k is equinumerous with k.
**Proof:** The uniform union bound gives one injection; any one member of
the nonempty family supplies the reverse injection.
**Formalization:** Nonemptiness follows from the family-size hypothesis. -/
theorem union_equinumerous_infinite (hAC : AxiomOfChoice V) {S k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) (hS : EquinumerousSets S k)
    (hbound : ∀ X, X ∈ˢ S → EquinumerousSets X k) :
    EquinumerousSets (sUnion S) k := by
  apply cantor_bernstein (union_cardinalLE_infinite hAC hk hω hS.cardinalLE
    (fun X hX => (hbound X hX).cardinalLE))
  obtain ⟨f, hf⟩ := hS.symm
  have hX := function_value_mem hf.1 (hω empty empty_mem_omega)
  exact (hbound _ hX).symm.cardinalLE.trans
    (cardinalLE_of_subset (fun x hx => mem_sUnion.mpr ⟨value f empty, hX, hx⟩))

/-!
## Successor cardinals are regular

**Corollary 5.3.** Under AC every infinite successor cardinal is
regular. In particular, $\aleph_{\alpha+1}$ is regular for every
ordinal $\alpha$.

There are no cardinal numbers strictly between $\kappa$ and its
cardinal successor $\kappa^+$. Thus a set smaller than $\kappa^+$
has size at most $\kappa$. If $\kappa^+$ were singular, the
small-cover characterization of cofinality would cover it by at most
$\kappa$ sets, each of size at most $\kappa$. The union bound
would then give $|\kappa^+|\le\kappa$, a contradiction.

<details class="proof" markdown="1">
<summary>Proof of Corollary 5.3</summary>

Let $\lambda=\kappa^+$ with $\kappa$ infinite. If $\lambda$
is singular, Chapter 3 supplies a cover indexed by a cardinal
$\mu<\lambda$, with each covering set smaller than $\lambda$.
Hartogs's characterization of $\kappa^+$ implies that $\mu$
and every member cardinal inject into $\kappa$.

The range of the cover sequence has size at most $\mu$, because
the sequence maps $\mu$ onto that range and AC supplies the reverse
injection. Apply the preceding union bound to this range family.
Its union is $\lambda$, so $\lambda$ would inject into $\kappa$.
This contradicts Hartogs's theorem. The regular/singular dichotomy
for infinite cardinals therefore forces regularity.

</details>
-/

/-- **Source:** Jech, Chapter 5, cardinal-successor bound in Corollary 5.3, p. 49.
**Statement:** Under AC a set smaller than the cardinal successor of k
injects into k.
**Proof:** Its cardinal representative belongs to the Hartogs ordinal,
whose membership characterization supplies the required injection.
**Formalization:** Handles arbitrary source sets using explicit cardinality. -/
theorem cardinalLE_of_lt_successor (hAC : AxiomOfChoice V) {X k : V}
    (hX : CardinalLT X (cardinalSuccessor k)) : CardinalLE X k := by
  have hm := (cardinality_lt_iff hAC).mpr hX
  rw [cardinality_of_cardinal hAC (cardinalSuccessor_isCardinal k)] at hm
  exact (cardinality_equinumerous hAC X).cardinalLE.trans (mem_hartogs_iff.mp hm).2

/-- **Source:** Jech, Chapter 5, Corollary 5.3, p. 49.
**Statement:** The cardinal successor of every infinite cardinal is regular
under AC.
**Proof:** A short cover by smaller sets would, by the union bound, inject
the successor into its predecessor, contradicting Hartogs.
**Formalization:** Uses the actual internal small-cover family from Chapter 3.
**Axiom note:** The simultaneous member injections consume the stated AC. -/
theorem cardinalSuccessor_regular (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) :
    IsRegularCardinal (cardinalSuccessor k) := by
  have hsC := cardinalSuccessor_isCardinal k
  have hωs : (omega : V) ⊆ˢ cardinalSuccessor k :=
    Subset.trans hω (hsC.1.subset_of_mem (cardinalSuccessor_gt hk.1))
  rcases infinite_cardinal_regular_or_singular hsC hωs with hr | hs
  · exact hr
  · obtain ⟨l, hl, hls, F, hF⟩ := (singular_iff_small_cover hsC hωs).mp hs
    have hlk : CardinalLE l k := (mem_hartogs_iff.mp hls).2
    have hR : CardinalLE (ran F) k :=
      (cardinalLE_of_projectsOnto hAC
        ⟨F, ⟨hF.1.1, hF.1.2.1, Subset.refl _⟩, rfl⟩).trans hlk
    have hb : ∀ X, X ∈ˢ ran F → CardinalLE X k := by
      intro X hX
      obtain ⟨i, hi⟩ := mem_ran.mp hX
      have hiL := hF.1.2.1 ▸ mem_dom.mpr ⟨X, hi⟩
      have he := value_eq_of_pair hF.1.1 hi
      have hlt := hF.2.2 i hiL
      rw [he] at hlt
      exact cardinalLE_of_lt_successor hAC hlt
    have hbad := union_cardinalLE_infinite hAC hk hω hR hb
    rw [hF.2.1] at hbad
    exact (hartogs_not_cardinalLE k hbad).elim

/-- **Source:** Jech, Chapter 5, exact aleph form of Corollary 5.3, p. 49.
**Statement:** Every aleph at a successor ordinal index is regular under AC.
**Proof:** Its aleph recursion value is the cardinal successor of the
preceding infinite aleph.
**Formalization:** Distinguishes cardinal successor from ordinal successor. -/
theorem aleph_succ_regular (hAC : AxiomOfChoice V) {a : V} (ha : IsOrdinal a) :
    IsRegularCardinal (aleph (vsucc a)) := by
  rw [aleph_succ ha]
  exact cardinalSuccessor_regular hAC (aleph_cardinal ha) (omega_subset_aleph ha)

end Jech.Chapter05
