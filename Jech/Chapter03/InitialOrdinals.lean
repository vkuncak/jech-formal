import Jech.Chapter03.CardinalRelations
import Jech.Chapter02.OrderTypes

/-!
# Cardinal numbers as initial ordinals

## Choosing a representative for a well-orderable size

Cardinal comparison can be expressed directly by injections and
bijections. To make a **cardinal number** itself a set, we now restrict
attention to well-orderable sets and choose an ordinal representative.

A set is **well-orderable** if some relation well-orders it. The
well-order need not be supplied as part of the set's original data.
Chapter 2 proves that each supplied well-order has an ordinal order
type. Consequently a well-orderable set is equinumerous with an ordinal.
Conversely, a bijection with an ordinal transports its membership order
back to the set. These two descriptions of well-orderability agree.

An ordinal $\kappa$ is a **cardinal**, or **initial ordinal**, when
it is not equinumerous with any smaller ordinal:

$$\forall\beta<\kappa,\quad |\beta|\ne|\kappa|.$$

For a well-orderable set $A$, consider the nonempty class of ordinals
equinumerous with $A$. This class has a least member. We define $|A|$
to be that member. It is a cardinal: a bijection to a smaller ordinal
would contradict its leastness.

The construction does not require the class of all such ordinals to be
a set. The least-member theorem for ordinal classes uses one ordinal
witness as a bound. It also does not assume that arbitrary power sets
are well-orderable. The later Choice theorem will allow this definition
to be applied to every set; until then each use carries an explicit
well-orderability justification.
-/

namespace Jech.Chapter03

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 3, well-orderable cardinalities, pp. 27, 29.
**Definition:** A set is well-orderable when an internal relation graph
well-orders it. **Rationale:** Existence of an order is distinguished from
a chosen order. **Formalization:** The relation witness lies in `V`. -/
def IsWellOrderable (A : V) : Prop := ∃ R, IsSetWellOrderOn R A

/-- **Source:** Jech, Chapter 3, ordinal representatives of sizes, p. 29.
**Definition:** A set has ordinal cardinality when it is equinumerous with
some ordinal. **Rationale:** The least such ordinal will represent its size.
**Formalization:** The witnessing bijection is an internal graph. -/
def HasOrdinalCardinality (A : V) : Prop :=
  ∃ a, IsOrdinal a ∧ EquinumerousSets A a

/-- **Source:** Jech, Chapter 3, definition of a cardinal ordinal, p. 29.
**Definition:** A cardinal is an ordinal not equinumerous with any of its
predecessors. **Rationale:** It begins its equinumerosity class among ordinals.
**Formalization:** Smaller means internal membership, and equinumerosity
means existence of an internal bijection. -/
def IsCardinal (k : V) : Prop :=
  IsOrdinal k ∧ ∀ b, b ∈ˢ k → ¬ EquinumerousSets k b

/-!
### Transporting a well-order

If $f:A\to B$ is a bijection and $B$ has a well-order $<$, put
$x\prec y$ exactly when $f(x)<f(y)$. This well-orders $A$.
The construction is often called **pulling back** the order.

<details class="proof" markdown="1">
<summary>Proof of order transport and the two well-orderability descriptions</summary>

Irreflexivity and transitivity follow from those of the order on $B$.
Comparison of $f(x)$ and $f(y)$ gives comparison of $x$ and $y$;
if the two images are equal, injectivity gives $x=y$.

For a nonempty subset $S\subseteq A$, its image is a nonempty subset
of $B$. Let $b$ be the least image value and choose its uniquely
determined preimage $a\in S$. Every other image value is equal to or
above $b$, so $a$ is least in $S$. Bounded Separation then gives the
internal graph of the pulled-back order.

An internal well-order on $A$ has an ordinal order type by Theorem 2.12;
forgetting order preservation leaves a bijection with that ordinal.
In the other direction, pull back ordinal membership along a bijection.

</details>
-/

/-- **Source:** Jech, Chapter 3, ordinal representatives of well-orderable
sets, p. 29; uses Chapter 2, Theorem 2.12.
**Statement:** A bijection pulls a well-order back to its source carrier.
**Proof:** The order laws transfer through the map; each nonempty subset's
image has a least value whose preimage is least.
**Formalization:** Image and inverse witnesses are bounded internal sets. -/
theorem wellOrder_pullback {r : V → V → Prop} {f A B : V}
    (hB : IsWellOrderOn r B) (hf : IsBijectionFrom f A B) :
    IsWellOrderOn (fun x y => r (value f x) (value f y)) A := by
  refine { irrefl := ?_, trans := ?_, trichotomy := ?_, least := ?_ }
  · intro x hx
    exact hB.irrefl (function_value_mem hf.1 hx)
  · intro x y z hx hy hz hxy hyz
    exact hB.trans (function_value_mem hf.1 hx) (function_value_mem hf.1 hy)
      (function_value_mem hf.1 hz) hxy hyz
  · intro x y hx hy
    rcases hB.trichotomy (function_value_mem hf.1 hx) (function_value_mem hf.1 hy)
      with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (bijection_value_injective hf hx hy h))
    · exact Or.inr (Or.inr h)
  · intro S hSA hne
    have hIB : image (value f) S ⊆ˢ B := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      exact function_value_mem hf.1 (hSA a ha)
    have hIne : ∃ b, b ∈ˢ image (value f) S := by
      obtain ⟨a, ha⟩ := hne
      exact ⟨value f a, mem_image.mpr ⟨a, ha, rfl⟩⟩
    obtain ⟨b, hb, hleast⟩ := hB.least _ hIB hIne
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    refine ⟨a, ha, ?_⟩
    intro x hx
    rcases hleast (value f x) (mem_image.mpr ⟨x, hx, rfl⟩) with h | h
    · exact Or.inl (bijection_value_injective hf (hSA x hx) (hSA a ha) h)
    · exact Or.inr h

/-- **Source:** Jech, Chapter 3, well-orderable cardinalities, p. 29.
**Statement:** A well-orderable set is equinumerous with an ordinal.
**Proof:** Take the ordinal type of its witnessing well-order and forget
the map's order-preservation property.
**Formalization:** Uses the Chapter 2 set-coded isomorphism theorem. -/
theorem IsWellOrderable.hasOrdinalCardinality {A : V} (hA : IsWellOrderable A) :
    HasOrdinalCardinality A := by
  obtain ⟨R, hR⟩ := hA
  have ht := setWellOrder_orderTypeMap hR
  exact ⟨orderType (RelationHolds R) A, ht.1,
    orderTypeMap (RelationHolds R) A, ht.2.1⟩

/-- **Source:** Jech, Chapter 3, well-orderable cardinalities, p. 29.
**Statement:** A set equinumerous with an ordinal is well-orderable.
**Proof:** Pull ordinal membership back along the bijection and form its
bounded relation graph. **Formalization:** The conclusion supplies an
actual internal well-order relation. -/
theorem HasOrdinalCardinality.wellOrderable {A : V} (hA : HasOrdinalCardinality A) :
    IsWellOrderable A := by
  obtain ⟨a, ha, f, hf⟩ := hA
  let r := fun x y => value f x ∈ˢ value f y
  have hr : IsWellOrderOn r A := wellOrder_pullback ha.wellOrder hf
  exact ⟨relationGraph r A, hr.relationGraph⟩

/-- **Source:** Jech, Chapter 3, well-orderable cardinalities, p. 29.
**Statement:** Well-orderability is equivalent to having an ordinal size
representative. **Proof:** Combine order types with pullback of ordinal
membership. **Formalization:** Both directions retain internal relation
and bijection witnesses. -/
theorem wellOrderable_iff_hasOrdinalCardinality {A : V} :
    IsWellOrderable A ↔ HasOrdinalCardinality A :=
  ⟨IsWellOrderable.hasOrdinalCardinality, HasOrdinalCardinality.wellOrderable⟩

/-- **Source:** Jech, Chapter 3, ordinal cardinalities, p. 29.
**Statement:** Every ordinal has an ordinal cardinality witness.
**Proof:** Use the ordinal itself and its identity bijection.
**Formalization:** No well-ordering theorem for arbitrary sets is needed. -/
theorem HasOrdinalCardinality.of_ordinal {a : V} (ha : IsOrdinal a) :
    HasOrdinalCardinality a := ⟨a, ha, EquinumerousSets.refl a⟩

/-- **Source:** Jech, Chapter 3, comparisons of well-orderable sizes,
pp. 29–30. **Statement:** A set injecting into a well-orderable set is
well-orderable. **Proof:** Restrict the target order to the injection's
range and pull it back along the resulting bijection.
**Formalization:** The subset and the order graph are constructed internally. -/
theorem IsWellOrderable.of_injection {A B f : V}
    (hB : IsWellOrderable B) (hf : IsInjectionFrom f A B) : IsWellOrderable A := by
  obtain ⟨R, hR⟩ := hB
  let r := fun x y => RelationHolds R (value f x) (value f y)
  have h : IsWellOrderOn r A := wellOrder_pullback (hR.2.mono hf.1.2.2) hf.toRange
  exact ⟨relationGraph r A, h.relationGraph⟩

/-- **Source:** Jech, Chapter 3, comparisons of well-orderable sizes,
pp. 29–30. **Statement:** Having an ordinal representative is inherited
through an injection into a represented set.
**Proof:** Transport well-orderability and use its proved equivalence.
**Formalization:** Does not assume Choice for arbitrary sets. -/
theorem HasOrdinalCardinality.of_injection {A B f : V}
    (hB : HasOrdinalCardinality B) (hf : IsInjectionFrom f A B) :
    HasOrdinalCardinality A :=
  (hB.wellOrderable.of_injection hf).hasOrdinalCardinality

/-!
## Initial ordinals compare by their ordinal positions

Two cardinal ordinals cannot represent the same size unless they are
equal. If they were distinct, ordinal comparison would make one smaller,
contrary to the defining property of the larger one.

More generally, for cardinal ordinals $\kappa$ and $\lambda$,

$$|\kappa|\leq|\lambda|\quad\Longleftrightarrow\quad
\kappa\leq\lambda.$$

<details class="proof" markdown="1">
<summary>Proof of the comparison rules</summary>

If $\kappa\leq\lambda$, inclusion gives an injection. Suppose an
injection exists in the other situation, $\lambda<\kappa$.
Inclusion also injects $\lambda$ into $\kappa$. Cantor–Bernstein
would make them equinumerous, contradicting that $\kappa$ is initial.
This proves the reverse implication. The same comparison argument
shows that two equinumerous initial ordinals are equal.

</details>
-/

/-- **Source:** Jech, Chapter 3, definition of a cardinal ordinal, p. 29.
**Statement:** Every cardinal is an ordinal.
**Proof:** This is the first defining condition.
**Formalization:** Exposes the ordinary ordinal API for cardinal witnesses. -/
theorem IsCardinal.ordinal {k : V} (hk : IsCardinal k) : IsOrdinal k := hk.1

/-- **Source:** Jech, Chapter 3, cardinal comparison among initial ordinals,
pp. 29–30. **Statement:** A cardinal cannot inject into a smaller ordinal.
**Proof:** Inclusion supplies an injection back, so Cantor–Bernstein would
contradict initiality. **Formalization:** The smaller target need not itself
be a cardinal. -/
theorem IsCardinal.not_cardinalLE_smaller {k b : V} (hk : IsCardinal k)
    (hb : b ∈ˢ k) : ¬ CardinalLE k b := by
  intro h
  exact hk.2 b hb (cantor_bernstein h (cardinalLE_of_subset (hk.1.subset_of_mem hb)))

/-- **Source:** Jech, Chapter 3, uniqueness of cardinal representatives, p. 29.
**Statement:** Equinumerous cardinal ordinals are equal.
**Proof:** Either strict ordinal comparison would violate initiality of
the larger ordinal. **Formalization:** Uses the symmetry of internal
equinumerosity in the reversed case. -/
theorem IsCardinal.eq_of_equinumerous {k l : V} (hk : IsCardinal k)
    (hl : IsCardinal l) (he : EquinumerousSets k l) : k = l := by
  rcases hk.1.trichotomy hl.1 with h | h | h
  · exact (hl.2 k h he.symm).elim
  · exact h
  · exact (hk.2 l h he).elim

/-- **Source:** Jech, Chapter 3, ordering of cardinal numbers, pp. 27, 29.
**Statement:** For cardinal ordinals, injection comparison is exactly
ordinal inclusion. **Proof:** Inclusion injects; a reverse strict ordinal
comparison would contradict initiality by Cantor–Bernstein.
**Formalization:** This connects the relational and representative presentations. -/
theorem cardinalLE_iff_subset_of_cardinals {k l : V} (hk : IsCardinal k)
    (hl : IsCardinal l) : CardinalLE k l ↔ k ⊆ˢ l := by
  constructor
  · intro h
    rcases hk.1.trichotomy hl.1 with hkl | hkl | hlk
    · exact hl.1.subset_of_mem hkl
    · rw [hkl]
      exact Subset.refl _
    · exact (hk.not_cardinalLE_smaller hlk h).elim
  · exact cardinalLE_of_subset

/-- **Source:** Jech, Chapter 3, ordering of cardinal numbers, pp. 27, 29.
**Statement:** Strict comparison of cardinal ordinals is exactly membership.
**Proof:** Weak comparison is inclusion, and equinumerosity is equality;
apply the ordinal proper-subset characterization.
**Formalization:** All initiality hypotheses are explicit. -/
theorem cardinalLT_iff_mem_of_cardinals {k l : V} (hk : IsCardinal k)
    (hl : IsCardinal l) : CardinalLT k l ↔ k ∈ˢ l := by
  constructor
  · rintro ⟨h, hn⟩
    apply hk.1.mem_of_subset_of_ne hl.1 ((cardinalLE_iff_subset_of_cardinals hk hl).mp h)
    intro he
    apply hn
    rw [he]
    exact EquinumerousSets.refl l
  · intro h
    refine ⟨cardinalLE_of_subset (hl.1.subset_of_mem h), ?_⟩
    intro he
    exact hl.2 k h he.symm

/-!
## The least equinumerous ordinal exists and is unique

<details class="proof" markdown="1">
<summary>Proof of existence, initiality, and uniqueness</summary>

Choose one ordinal equinumerous with the well-orderable set $A$.
The ordinal-class least-member theorem gives a least such ordinal
$\kappa$. If $\kappa$ were equinumerous with $\beta<\kappa$,
composition would make $A$ equinumerous with $\beta$, contradicting
leastness. Thus $\kappa$ is a cardinal.

If another cardinal $\lambda$ is equinumerous with $A$, composition
gives a bijection between $\kappa$ and $\lambda$. Two equinumerous
cardinals are equal, as proved above. This also shows that changing
the well-order or the initial ordinal witness never changes the resulting
cardinal number.

</details>
-/

/-- **Source:** Jech, Chapter 3, least ordinal definition of cardinality,
p. 29. **Statement:** A set with an ordinal representative has a least
equinumerous ordinal. **Proof:** Apply the least-member theorem to the
nonempty class of its ordinal representatives.
**Formalization:** A class predicate is used; its whole collection need
not be a set. -/
theorem least_ordinal_cardinality {A : V} (hA : HasOrdinalCardinality A) :
    ∃ k, IsOrdinal k ∧ EquinumerousSets A k ∧
      ∀ b, IsOrdinal b → EquinumerousSets A b → k ⊆ˢ b := by
  obtain ⟨k, hk, hmin⟩ := ordinal_class_least
    (fun b => IsOrdinal b ∧ EquinumerousSets A b) (fun _ h => h.1) hA
  refine ⟨k, hk.1, hk.2, ?_⟩
  intro b hb hAb
  rcases hmin b ⟨hb, hAb⟩ with he | hkb
  · rw [he]
    exact Subset.refl _
  · exact hb.subset_of_mem hkb

/-- **Source:** Jech, Chapter 3, cardinal number of a well-orderable set,
p. 29. **Definition:** The cardinal representative is the least ordinal
equinumerous with the set. **Rationale:** Its existence was just proved.
**Formalization:** An explicit ordinal-cardinality witness is required;
this definition is not silently extended to arbitrary non-well-orderable sets. -/
noncomputable def cardinalOf (A : V) (hA : HasOrdinalCardinality A) : V :=
  Classical.choose (least_ordinal_cardinality hA)

/-- **Source:** Jech, Chapter 3, least cardinal representative, p. 29.
**Statement:** The chosen representative is an ordinal, is equinumerous
with its set, and is no larger than any equinumerous ordinal.
**Proof:** These are the properties of its proved least-member witness.
**Formalization:** The existence hypothesis is proof data, not an added axiom. -/
theorem cardinalOf_spec {A : V} (hA : HasOrdinalCardinality A) :
    IsOrdinal (cardinalOf A hA) ∧ EquinumerousSets A (cardinalOf A hA) ∧
      ∀ b, IsOrdinal b → EquinumerousSets A b → cardinalOf A hA ⊆ˢ b :=
  Classical.choose_spec (least_ordinal_cardinality hA)

/-- **Source:** Jech, Chapter 3, cardinal number of a well-orderable set,
p. 29. **Statement:** The chosen cardinal representative is an ordinal.
**Proof:** Read its least-representative specification.
**Formalization:** This permits the standard ordinal laws to be used. -/
theorem cardinalOf_ordinal {A : V} (hA : HasOrdinalCardinality A) :
    IsOrdinal (cardinalOf A hA) := (cardinalOf_spec hA).1

/-- **Source:** Jech, Chapter 3, cardinal number of a well-orderable set,
p. 29. **Statement:** A set is equinumerous with its chosen representative.
**Proof:** Read the internal bijection witness from its specification.
**Formalization:** Equinumerosity includes a set-coded graph. -/
theorem cardinalOf_equinumerous {A : V} (hA : HasOrdinalCardinality A) :
    EquinumerousSets A (cardinalOf A hA) := (cardinalOf_spec hA).2.1

/-- **Source:** Jech, Chapter 3, cardinal number of a well-orderable set,
p. 29. **Statement:** The chosen representative is at most every
equinumerous ordinal. **Proof:** Use its leastness specification.
**Formalization:** The comparison is ordinal inclusion. -/
theorem cardinalOf_minimal {A b : V} (hA : HasOrdinalCardinality A)
    (hb : IsOrdinal b) (he : EquinumerousSets A b) : cardinalOf A hA ⊆ˢ b :=
  (cardinalOf_spec hA).2.2 b hb he

/-- **Source:** Jech, Chapter 3, initiality of the least representative,
p. 29. **Statement:** The chosen representative is a cardinal ordinal.
**Proof:** A smaller equinumerous ordinal would itself represent the set;
leastness would then put that smaller ordinal in itself.
**Formalization:** Uses ordinal irreflexivity, not global Regularity. -/
theorem cardinalOf_cardinal {A : V} (hA : HasOrdinalCardinality A) :
    IsCardinal (cardinalOf A hA) := by
  have hk := cardinalOf_ordinal hA
  refine ⟨hk, ?_⟩
  intro b hb he
  have hbO := hk.mem hb
  have hkb := cardinalOf_minimal hA hbO ((cardinalOf_equinumerous hA).trans he)
  exact hbO.not_mem_self (hkb b hb)

/-- **Source:** Jech, Chapter 3, uniqueness of a cardinal representative,
p. 29. **Statement:** Any equinumerous cardinal equals the chosen one.
**Proof:** Compose the two bijections with the original set, then use
uniqueness of equinumerous initial ordinals.
**Formalization:** Requires cardinalhood of the proposed representative. -/
theorem cardinalOf_eq_of_cardinal {A k : V} (hA : HasOrdinalCardinality A)
    (hk : IsCardinal k) (he : EquinumerousSets A k) : cardinalOf A hA = k :=
  (cardinalOf_cardinal hA).eq_of_equinumerous hk
    ((cardinalOf_equinumerous hA).symm.trans he)

/-- **Source:** Jech, Chapter 3, well-orderable cardinal numbers, p. 29.
**Statement:** Each well-orderable size has exactly one cardinal ordinal
representative. **Proof:** The least representative exists and is initial;
any other initial representative is equinumerous with it and hence equal.
**Formalization:** Uniqueness is stated explicitly with internal witnesses. -/
theorem cardinal_exists_unique {A : V} (hA : HasOrdinalCardinality A) :
    ∃ k, IsCardinal k ∧ EquinumerousSets A k ∧
      ∀ l, IsCardinal l → EquinumerousSets A l → l = k := by
  exact ⟨cardinalOf A hA, cardinalOf_cardinal hA, cardinalOf_equinumerous hA,
    fun _ hl he => (cardinalOf_eq_of_cardinal hA hl he).symm⟩

/-- **Source:** Jech, Chapter 3, cardinal representative independence,
pp. 27, 29. **Statement:** Well-orderable sets are equinumerous exactly
when their chosen cardinal ordinals are equal.
**Proof:** Transport the representative bijections in either direction
and apply uniqueness of cardinal ordinals.
**Formalization:** This validates equality of the representative sets as
the meaning of equality of cardinalities. -/
theorem cardinalOf_eq_iff {A B : V} (hA : HasOrdinalCardinality A)
    (hB : HasOrdinalCardinality B) :
    cardinalOf A hA = cardinalOf B hB ↔ EquinumerousSets A B := by
  constructor
  · intro he
    have h := cardinalOf_equinumerous hA
    rw [he] at h
    exact h.trans (cardinalOf_equinumerous hB).symm
  · intro he
    exact cardinalOf_eq_of_cardinal hA (cardinalOf_cardinal hB)
      (he.trans (cardinalOf_equinumerous hB))

end Jech.Chapter03
