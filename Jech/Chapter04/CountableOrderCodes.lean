import Jech.Chapter04.Integers
import Jech.Chapter04.CantorSpace

/-!
# Coding binary information in countable linear orders

## Finite blocks separated by integer copies

An order can carry information even when its underlying set is
countable. For a binary sequence $b$, form the ordered sum
$$L_b=(1+b_0)+\mathbb Z+(1+b_1)+\mathbb Z+\cdots.$$
Each finite block has one or two points. Each copy of the integers
has its usual order and has no first or last point. This is the
family suggested in Exercise 4.2, restricted to block lengths one
and two. That restriction already supplies continuum many codes and
makes their recovery particularly transparent.

The first point of each finite block has no immediate predecessor.
These are exactly the points of the whole order with that property:
all integer points have their preceding integer, and a second point
of a two-point block has the first point as predecessor. The marked
points therefore form a copy of omega, visible from the order alone.
An order isomorphism must preserve their order and hence fix their
indices. At the marked point of index $n$, the presence or absence
of an immediate successor then recovers the digit $b_n$.

The formal carrier uses tagged integer coordinates and natural block
indices inside one fixed countable ambient set. Thus the orders and
later their isomorphism classes can be bounded by actual internal
sets; no collection of all countable structures is treated as a set
without a bound.

<details class="proof" markdown="1">
<summary>Why the markers and digits can be recovered</summary>

Before a marked point in any later block, an integer tail from an
earlier block has no largest point. Consequently no earlier point
can be its immediate predecessor. Every unmarked point has an
explicit predecessor in its own finite or integer block.

If a finite block has two points, its first point has its second
point as immediate successor. If the block has only one point, the
following integer copy has no first point. There is then no
immediate successor: below any proposed one, an integer point or
an earlier integer point can be inserted. These are properties of
the order, independent of the tags used in the construction.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, recognizable block boundaries in Exercise 4.2,
p.44. **Definition:** A point has no immediate predecessor when every point
strictly below it has an intermediate point.
**Rationale:** This also includes a least point, as required for the first marker.
**Formalization:** All quantified points are bounded by the carrier. -/
def NoImmediatePredecessor (r : V → V → Prop) (A x : V) : Prop :=
  ∀ y, y ∈ˢ A → r y x → ∃ z, z ∈ˢ A ∧ r y z ∧ r z x

/-- **Source:** Jech, Chapter 4, block-length recognition in Exercise 4.2, p.44.
**Definition:** Two carrier points are successive when they are strictly ordered
and have no intervening carrier point. **Rationale:** A two-point block has a
successive pair. **Formalization:** The predicate includes both endpoint typings. -/
def IsImmediateSuccessor (r : V → V → Prop) (A x y : V) : Prop :=
  x ∈ˢ A ∧ y ∈ˢ A ∧ r x y ∧ ∀ z, z ∈ˢ A → r x z → r z y → False

/-- **Source:** Jech, Chapter 4, order-invariance in Exercise 4.2, p.44.
**Statement:** An isomorphism preserves having no immediate predecessor.
**Proof:** Pull back a proposed lower point, insert an intermediate point, and
map it forward. **Formalization:** Uses the actual inverse graph and cancellation. -/
theorem IsOrderIsomorphism.noImmediatePredecessor_image
    {r s : V → V → Prop} {A B f x : V}
    (hf : IsOrderIsomorphism r s A B f) (hx : x ∈ˢ A)
    (h : NoImmediatePredecessor r A x) : NoImmediatePredecessor s B (value f x) := by
  intro y hy hyx
  have hyi := function_value_mem hf.inverse.1.1 hy
  have hfx := function_value_mem hf.1.1 hx
  have hlt := (hf.inverse.2 y hy (value f x) hfx).mp hyx
  rw [bijection_inverse_value hf.1 hx] at hlt
  obtain ⟨z, hz, hyz, hzx⟩ := h _ hyi hlt
  refine ⟨value f z, function_value_mem hf.1.1 hz, ?_, (hf.2 z hz x hx).mp hzx⟩
  have ht := (hf.2 _ hyi z hz).mp hyz
  rw [bijection_value_inverse hf.1 hy] at ht
  exact ht

/-- **Source:** Jech, Chapter 4, order-invariant adjacent pairs, Exercise 4.2,
p.44. **Statement:** An isomorphism maps an immediate-successor pair to one.
**Proof:** Any intermediate image point pulls back to a forbidden intermediate
source point. **Formalization:** Both orders may be arbitrary relations here. -/
theorem IsOrderIsomorphism.immediateSuccessor_image
    {r s : V → V → Prop} {A B f x y : V}
    (hf : IsOrderIsomorphism r s A B f) (h : IsImmediateSuccessor r A x y) :
    IsImmediateSuccessor s B (value f x) (value f y) := by
  refine ⟨function_value_mem hf.1.1 h.1, function_value_mem hf.1.1 h.2.1,
    (hf.2 x h.1 y h.2.1).mp h.2.2.1, ?_⟩
  intro z hz hxz hzy
  have hzi := function_value_mem hf.inverse.1.1 hz
  have h₁ := (hf.inverse.2 (value f x) (function_value_mem hf.1.1 h.1) z hz).mp hxz
  have h₂ := (hf.inverse.2 z hz (value f y) (function_value_mem hf.1.1 h.2.1)).mp hzy
  rw [bijection_inverse_value hf.1 h.1] at h₁
  rw [bijection_inverse_value hf.1 h.2.1] at h₂
  exact h.2.2.2 _ hzi h₁ h₂

/-- **Source:** Jech, Chapter 4, tagged sum in Exercise 4.2, p.44.
**Definition:** A point records its integer coordinate, finite/integer side,
and natural block index. **Rationale:** Side zero is the finite block and side
one the following integer copy. **Formalization:** Nested Kuratowski pairs are
actual members of the canonical set universe. -/
noncomputable def countableOrderPoint (n s : Nat) (z : Int) : V :=
  kpair (kpair (integerCode z) (vnat s)) (vnat n)

/-- **Source:** Jech, Chapter 4, ambient bound for Exercise 4.2, p.44.
**Definition:** All tagged integer coordinates with binary sides and natural
block indices form the common countable ambient carrier.
**Rationale:** Bounds every constructed order uniformly.
**Formalization:** This is an actual iterated product. -/
noncomputable def countableOrderAmbient : V := prod (prod integerSet (vnat 2)) omega

/-- **Source:** Jech, Chapter 4, block lengths in Exercise 4.2, p.44.
**Definition:** Integer-side points are unrestricted; the finite side contains
zero and contains one exactly when the input digit is nonzero.
**Rationale:** For binary inputs the finite block has length one plus the digit.
**Formalization:** This auxiliary coordinate predicate is connected to the internal carrier. -/
def CountableOrderValid (b : V) (n s : Nat) (z : Int) : Prop :=
  s = 1 ∨ s = 0 ∧ (z = 0 ∨ z = 1 ∧ value b (vnat n) ≠ empty)

/-- **Source:** Jech, Chapter 4, actual countable-order family in Exercise 4.2,
p.44. **Definition:** Keep from the common ambient carrier exactly the points
allowed by the finite-block digit rule.
**Rationale:** Constructs the displayed finite-block/integer ordered sum.
**Formalization:** Separation is bounded by one fixed internal set. -/
noncomputable def countableOrderCarrier (b : V) : V :=
  sep countableOrderAmbient (fun p => CountableOrderValid b
    (naturalValue (pairSecond p)) (naturalValue (pairSecond (pairFirst p)))
    (integerValue (pairFirst (pairFirst p))))

/-- **Source:** Jech, Chapter 4, sum order in Exercise 4.2, p.44.
**Definition:** Compare block index first, side second, and integer coordinate
last. **Rationale:** This is the displayed ordered sum.
**Formalization:** Reuses the verified reverse-lexicographic product relation. -/
def CountableOrderLT : V → V → Prop :=
  ReverseLexOrder (ReverseLexOrder IntegerLT Mem) Mem

/-- **Source:** Jech, Chapter 4, coordinate uniqueness in Exercise 4.2, p.44.
**Statement:** Two encoded points agree exactly when all three coordinates agree.
**Proof:** Apply ordered-pair injectivity and the exact numeral/integer bridges.
**Formalization:** The external coordinates do not identify distinct internal points. -/
theorem countableOrderPoint_eq_iff {n m s t : Nat} {z w : Int} :
    (countableOrderPoint n s z : V) = countableOrderPoint m t w ↔
      n = m ∧ s = t ∧ z = w := by
  constructor
  · intro h
    have h₁ := kpair_inj h
    have h₂ := kpair_inj h₁.1
    exact ⟨finiteOrdinal_eq_iff.mp h₁.2, finiteOrdinal_eq_iff.mp h₂.2,
      integerCode_injective h₂.1⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- **Source:** Jech, Chapter 4, exact block comparison in Exercise 4.2, p.44.
**Statement:** Encoded points compare by their natural block, side, then integer
coordinate. **Proof:** Decode both nested pairs and use faithful order bridges.
**Formalization:** Confirms the orientation of the source ordered sum. -/
theorem countableOrderPoint_lt_iff (n m s t : Nat) (z w : Int) :
    CountableOrderLT (countableOrderPoint n s z : V) (countableOrderPoint m t w) ↔
      n < m ∨ n = m ∧ (s < t ∨ s = t ∧ z < w) := by
  simp only [CountableOrderLT, countableOrderPoint, reverseLex_kpair,
    finiteOrdinal_mem_iff, finiteOrdinal_eq_iff, integerCode_lt_iff]

/-- **Source:** Jech, Chapter 4, actual carrier membership in Exercise 4.2, p.44.
**Statement:** An encoded point belongs exactly when its coordinates satisfy
the digit rule. **Proof:** The rule forces its side to be zero or one, and
all encoded integer/natural coordinates lie in their carriers.
**Formalization:** Proves exact agreement between the coordinate model and the bounded set. -/
theorem countableOrderPoint_mem_iff {b : V} {n s : Nat} {z : Int} :
    countableOrderPoint n s z ∈ˢ countableOrderCarrier b ↔ CountableOrderValid b n s z := by
  have hv : CountableOrderValid b
      (naturalValue (pairSecond (countableOrderPoint (V := V) n s z)))
      (naturalValue (pairSecond (pairFirst (countableOrderPoint (V := V) n s z))))
      (integerValue (pairFirst (pairFirst (countableOrderPoint (V := V) n s z)))) ↔
      CountableOrderValid b n s z := by
    simp only [countableOrderPoint, pairFirst_kpair, pairSecond_kpair,
      naturalValue_vnat, integerValue_code]
  constructor
  · intro h
    exact hv.mp (mem_sep.mp h).2
  · intro h
    apply mem_sep.mpr
    refine ⟨?_, hv.mpr h⟩
    have hs : s < 2 := by
      rcases h with h | ⟨h, _⟩ <;> omega
    exact kpair_mem_prod.mpr ⟨kpair_mem_prod.mpr
      ⟨integerCode_mem z, finiteOrdinal_mem_iff.mpr hs⟩, vnat_mem_omega n⟩

/-- **Source:** Jech, Chapter 4, completeness of the coordinate model, p.44.
**Statement:** Every carrier point has valid integer, side, and block coordinates.
**Proof:** Decode the nested products and the integer/natural carrier bridges.
**Formalization:** Every subsequent coordinate argument applies to all internal points. -/
theorem mem_countableOrderCarrier {b p : V} :
    p ∈ˢ countableOrderCarrier b ↔
      ∃ n s z, p = countableOrderPoint n s z ∧ CountableOrderValid b n s z := by
  constructor
  · intro hp
    obtain ⟨q, hq, k, hk, rfl⟩ := mem_prod.mp (mem_sep.mp hp).1
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_prod.mp hq
    obtain ⟨n, rfl⟩ := mem_omega_iff.mp hk
    obtain ⟨s, rfl⟩ := mem_omega_iff.mp ((ordinal_omega.subset_of_mem (vnat_mem_omega 2)) j hj)
    obtain ⟨z, rfl⟩ := mem_integerSet.mp hi
    exact ⟨n, s, z, rfl, countableOrderPoint_mem_iff.mp hp⟩
  · rintro ⟨n, s, z, rfl, hv⟩
    exact countableOrderPoint_mem_iff.mpr hv

/-- **Source:** Jech, Chapter 4, countable linear orders in Exercise 4.2, p.44.
**Statement:** The constructed relation is a strict linear order on each carrier.
**Proof:** Restrict the two-level lexicographic product of the integer and natural
linear orders. **Formalization:** Restriction uses the actual Separation bound. -/
theorem countableOrder_linearOrder (b : V) :
    IsLinearOrderOn CountableOrderLT (countableOrderCarrier b) := by
  apply IsLinearOrderOn.mono
    (reverseLex_linearOrder (reverseLex_linearOrder integer_linearOrder
      (ordinal_natural (vnat_mem_omega 2)).wellOrder.toLinearOrderOn) ordinal_omega.wellOrder.toLinearOrderOn)
  exact sep_subset

/-- **Source:** Jech, Chapter 4, marker carrier points in Exercise 4.2, p.44.
**Statement:** The first finite point exists at every natural block index.
**Proof:** Its side and coordinate are both zero.
**Formalization:** This point is independent of the binary input. -/
theorem countableOrder_marker_mem (b : V) (n : Nat) :
    countableOrderPoint n 0 0 ∈ˢ countableOrderCarrier b :=
  countableOrderPoint_mem_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩)

/-- **Source:** Jech, Chapter 4, integer blocks in Exercise 4.2, p.44.
**Statement:** Every integer point occurs on side one at every block index.
**Proof:** The integer-side clause has no coordinate restriction.
**Formalization:** Supplies explicit tails between different finite blocks. -/
theorem countableOrder_integer_mem (b : V) (n : Nat) (z : Int) :
    countableOrderPoint n 1 z ∈ˢ countableOrderCarrier b :=
  countableOrderPoint_mem_iff.mpr (Or.inl rfl)

/-- **Source:** Jech, Chapter 4, adjacent points within a block, Exercise 4.2,
p.44. **Statement:** Valid points with consecutive integer coordinates in the
same block and side are immediate successors.
**Proof:** Lexicographic comparison forces any intermediate point to share its
block and side, leaving an impossible integer between consecutive integers.
**Formalization:** Includes both the finite two-point block and integer copies. -/
theorem countableOrder_adjacent {b : V} {n s : Nat} {z : Int}
    (h₀ : CountableOrderValid b n s z) (h₁ : CountableOrderValid b n s (z+1)) :
    IsImmediateSuccessor CountableOrderLT (countableOrderCarrier b)
      (countableOrderPoint (V := V) n s z) (countableOrderPoint n s (z+1)) := by
  refine ⟨countableOrderPoint_mem_iff.mpr h₀, countableOrderPoint_mem_iff.mpr h₁,
    (countableOrderPoint_lt_iff _ _ _ _ _ _).mpr (by omega), ?_⟩
  intro p hp hleft hright
  obtain ⟨m, t, w, rfl, _⟩ := mem_countableOrderCarrier.mp hp
  rw [countableOrderPoint_lt_iff] at hleft hright
  omega

/-- **Source:** Jech, Chapter 4, recognizable markers in Exercise 4.2, p.44.
**Statement:** A marker has no immediate predecessor.
**Proof:** A point below it lies in an earlier block; a later integer in that
block can be inserted. **Formalization:** Supplies an explicit intermediate point. -/
theorem countableOrder_marker_noPredecessor (b : V) (n : Nat) :
    NoImmediatePredecessor CountableOrderLT (countableOrderCarrier b)
      (countableOrderPoint n 0 0) := by
  intro p hp hlt
  obtain ⟨m, s, z, rfl, hv⟩ := mem_countableOrderCarrier.mp hp
  have hl := (countableOrderPoint_lt_iff _ _ _ _ _ _).mp hlt
  have hmn : m < n := by
    rcases hv with hs | ⟨hs, hz | ⟨hz, _⟩⟩ <;> omega
  refine ⟨countableOrderPoint m 1 (z+1), countableOrder_integer_mem b m (z+1),
    (countableOrderPoint_lt_iff _ _ _ _ _ _).mpr ?_,
    (countableOrderPoint_lt_iff _ _ _ _ _ _).mpr (Or.inl hmn)⟩
  rcases hv with hs | ⟨hs, _⟩ <;> omega

/-- **Source:** Jech, Chapter 4, exact marker recognition in Exercise 4.2, p.44.
**Statement:** The points without immediate predecessor are exactly the markers.
**Proof:** Every integer point has its preceding integer; a second finite point
has the marker as predecessor. **Formalization:** Covers every decoded carrier point. -/
theorem countableOrder_noPredecessor_iff {b p : V} (hp : p ∈ˢ countableOrderCarrier b) :
    NoImmediatePredecessor CountableOrderLT (countableOrderCarrier b) p ↔
      ∃ n, p = countableOrderPoint n 0 0 := by
  constructor
  · intro h
    obtain ⟨n, s, z, rfl, hv⟩ := mem_countableOrderCarrier.mp hp
    rcases hv with hs | ⟨hs, hz | ⟨hz, hb⟩⟩
    · subst s
      have hsucc := countableOrder_adjacent (b := b) (n := n) (s := 1)
        (z := z-1) (Or.inl rfl) (Or.inl rfl)
      have he : z-1+1 = z := by omega
      rw [he] at hsucc
      obtain ⟨q, hq, h₁, h₂⟩ := h _ hsucc.1 hsucc.2.2.1
      exact (hsucc.2.2.2 q hq h₁ h₂).elim
    · subst s
      subst z
      exact ⟨n, rfl⟩
    · subst s
      subst z
      have hsucc := countableOrder_adjacent (b := b) (n := n) (s := 0)
        (z := 0) (Or.inr ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨rfl, Or.inr ⟨by omega, hb⟩⟩)
      obtain ⟨q, hq, h₁, h₂⟩ := h _ hsucc.1 hsucc.2.2.1
      exact (hsucc.2.2.2 q hq h₁ h₂).elim
  · rintro ⟨n, rfl⟩
    exact countableOrder_marker_noPredecessor b n

/-- **Source:** Jech, Chapter 4, binary digit recognition in Exercise 4.2, p.44.
**Statement:** A marker has an immediate successor exactly when its digit is nonzero.
**Proof:** The second finite point supplies a successor in that case. Otherwise
an integer point can be inserted below every proposed successor.
**Formalization:** Recovers the bit using only the order structure. -/
theorem countableOrder_marker_successor_iff (b : V) (n : Nat) :
    (∃ p, IsImmediateSuccessor CountableOrderLT (countableOrderCarrier b)
      (countableOrderPoint n 0 0) p) ↔ value b (vnat n) ≠ empty := by
  classical
  constructor
  · rintro ⟨p, hp⟩ hb
    obtain ⟨m, s, z, rfl, hv⟩ := mem_countableOrderCarrier.mp hp.2.1
    have hl := (countableOrderPoint_lt_iff _ _ _ _ _ _).mp hp.2.2.1
    by_cases hnm : n < m
    · have h₁ : CountableOrderLT (countableOrderPoint n 0 0 : V)
          (countableOrderPoint n 1 0) := (countableOrderPoint_lt_iff _ _ _ _ _ _).mpr (by omega)
      have h₂ : CountableOrderLT (countableOrderPoint n 1 0 : V)
          (countableOrderPoint m s z) := (countableOrderPoint_lt_iff _ _ _ _ _ _).mpr (Or.inl hnm)
      exact hp.2.2.2 _ (countableOrder_integer_mem b n 0) h₁ h₂
    · have he : n = m := by omega
      subst m
      have hs : s = 1 := by
        rcases hv with hs | ⟨hs, hz | ⟨hz, hn⟩⟩
        · exact hs
        · omega
        · exact (hn hb).elim
      subst s
      exact hp.2.2.2 _ (countableOrder_integer_mem b n (z-1))
        ((countableOrderPoint_lt_iff _ _ _ _ _ _).mpr (by omega))
        ((countableOrderPoint_lt_iff _ _ _ _ _ _).mpr (by omega))
  · intro hb
    exact ⟨countableOrderPoint n 0 1,
      countableOrder_adjacent (b := b) (n := n) (s := 0) (z := 0)
        (Or.inr ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨rfl, Or.inr ⟨by omega, hb⟩⟩)⟩

/-!
## Isomorphisms must fix every marker index

The markers, in their inherited order, form a copy of omega. An
isomorphism between two of our coded orders induces an increasing
bijection of the natural marker indices. Such a bijection fixes every
index: the least one must map to the least one, and each next one
must map to the next one. Preserving immediate successors at these
fixed markers therefore preserves every input digit.

<details class="proof" markdown="1">
<summary>Proof that distinct binary inputs give nonisomorphic orders</summary>

Map a source marker forward. Its defining no-predecessor property is
preserved, so the image is a target marker. This gives an increasing
map on indices. Apply the same argument to the inverse isomorphism
to prove that every target marker occurs. The increasing bijection
of indices is the identity. Finally, the digit at index $n$ is
nonzero exactly when the marker there has an immediate successor.
That property is preserved in both directions, so the two binary
sequences agree at every coordinate and hence are equal as graphs.

Countability of each carrier is also exact. It is a subset of a
finite product of countable carriers, and the markers give an
injection from omega. Cantor–Bernstein supplies a countable bijection.

</details>
-/

/-- **Source:** Jech, Chapter 4, countability in Exercise 4.2, p.44.
**Statement:** Every coded order carrier is countably infinite.
**Proof:** The common ambient product is at most countable and markers inject
omega into the carrier. **Formalization:** Both cardinal bounds are internal graphs. -/
theorem countableOrder_countable (b : V) : CountableSet (countableOrderCarrier b) := by
  have htwo : AtMostCountable (vnat 2 : V) :=
    Or.inl (natural_finiteSet (vnat_mem_omega 2))
  have hbound : AtMostCountable (countableOrderAmbient : V) :=
    atMostCountable_prod (atMostCountable_prod (Or.inr integer_countable) htwo) (Or.inr omega_countable)
  have hc := atMostCountable_subset hbound (show countableOrderCarrier b ⊆ˢ countableOrderAmbient from sep_subset)
  apply cantor_bernstein hc.cardinalLE
  refine ⟨graph omega (fun k => countableOrderPoint (naturalValue k) 0 0),
    graph_isInjectionFrom (fun _ _ => countableOrder_marker_mem b _) ?_⟩
  intro x y hx hy he
  exact naturalValue_injective hx hy (countableOrderPoint_eq_iff.mp he).1

/-- **Source:** Jech, Chapter 4, induced marker indexing in Exercise 4.2, p.44.
**Definition:** Read the block index of the image of the n-th marker.
**Rationale:** Isomorphisms will be proved to map markers to markers.
**Formalization:** This auxiliary natural value is extracted from an actual internal graph. -/
noncomputable def countableOrderMarkerIndex (f : V) (n : Nat) : Nat :=
  naturalValue (pairSecond (value f (countableOrderPoint n 0 0)))

/-- **Source:** Jech, Chapter 4, marker preservation in Exercise 4.2, p.44.
**Statement:** An isomorphism sends a marker to the marker with its extracted index.
**Proof:** Preserve the no-predecessor property and apply its exact characterization.
**Formalization:** Identifies the whole image point, not just one coordinate. -/
theorem countableOrder_isomorphism_marker_image {b c f : V}
    (hf : IsOrderIsomorphism CountableOrderLT CountableOrderLT
      (countableOrderCarrier b) (countableOrderCarrier c) f) (n : Nat) :
    value f (countableOrderPoint n 0 0) = countableOrderPoint (countableOrderMarkerIndex f n) 0 0 := by
  have hx := countableOrder_marker_mem b n
  have himage := IsOrderIsomorphism.noImmediatePredecessor_image hf hx (countableOrder_marker_noPredecessor b n)
  obtain ⟨k, hk⟩ := (countableOrder_noPredecessor_iff (function_value_mem hf.1.1 hx)).mp himage
  have hi : countableOrderMarkerIndex f n = k := by
    unfold countableOrderMarkerIndex
    rw [hk]
    simp only [countableOrderPoint, pairSecond_kpair, naturalValue_vnat]
  rw [hi]
  exact hk

/-- **Source:** Jech, Chapter 4, ordered marker indices in Exercise 4.2, p.44.
**Statement:** The induced marker-index function is strictly increasing.
**Proof:** Markers compare exactly by their natural index and an isomorphism
preserves that comparison. **Formalization:** Derived from the actual internal relation. -/
theorem countableOrder_markerIndex_increasing {b c f : V}
    (hf : IsOrderIsomorphism CountableOrderLT CountableOrderLT
      (countableOrderCarrier b) (countableOrderCarrier c) f) {n m : Nat} (hnm : n < m) :
    countableOrderMarkerIndex f n < countableOrderMarkerIndex f m := by
  have ht := (hf.2 _ (countableOrder_marker_mem b n) _ (countableOrder_marker_mem b m)).mp
    ((countableOrderPoint_lt_iff n m 0 0 0 0).mpr (Or.inl hnm))
  rw [countableOrder_isomorphism_marker_image hf n,
    countableOrder_isomorphism_marker_image hf m, countableOrderPoint_lt_iff] at ht
  omega

/-- **Source:** Jech, Chapter 4, all target markers occur, Exercise 4.2, p.44.
**Statement:** The induced marker-index function is surjective.
**Proof:** Apply marker preservation to the inverse isomorphism and cancel.
**Formalization:** Produces a specific source index from the inverse graph. -/
theorem countableOrder_markerIndex_surjective {b c f : V}
    (hf : IsOrderIsomorphism CountableOrderLT CountableOrderLT
      (countableOrderCarrier b) (countableOrderCarrier c) f) (m : Nat) :
    ∃ n, countableOrderMarkerIndex f n = m := by
  refine ⟨countableOrderMarkerIndex (Jech.Chapter01.inverse f) m, ?_⟩
  have he := bijection_value_inverse hf.1 (countableOrder_marker_mem c m)
  rw [countableOrder_isomorphism_marker_image hf.inverse m,
    countableOrder_isomorphism_marker_image hf] at he
  exact (countableOrderPoint_eq_iff.mp he).1

private theorem increasing_surjection_nat_identity (F : Nat → Nat)
    (hinc : ∀ n m, n < m → F n < F m) (hsurj : ∀ m, ∃ n, F n = m) :
    ∀ n, F n = n := by
  have hge : ∀ n, n ≤ F n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      have h := hinc n (n+1) (by omega)
      omega
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨k, hk⟩ := hsurj n
    have hkn : k ≤ n := by have h := hge k; omega
    by_cases hlt : k < n
    · have hi := ih k hlt
      omega
    · have he : k = n := by omega
      exact he ▸ hk

/-- **Source:** Jech, Chapter 4, rigidity of marker indices in Exercise 4.2,
p.44. **Statement:** Every order isomorphism between coded carriers fixes each
marker point. **Proof:** Its index map is an increasing bijection of omega,
hence the identity. **Formalization:** The auxiliary natural induction feeds
back into equality of actual graph values. -/
theorem countableOrder_isomorphism_fixes_markers {b c f : V}
    (hf : IsOrderIsomorphism CountableOrderLT CountableOrderLT
      (countableOrderCarrier b) (countableOrderCarrier c) f) (n : Nat) :
    value f (countableOrderPoint n 0 0) = countableOrderPoint n 0 0 := by
  have he := increasing_surjection_nat_identity (countableOrderMarkerIndex f)
    (fun _ _ h => countableOrder_markerIndex_increasing hf h)
    (countableOrder_markerIndex_surjective hf) n
  rw [countableOrder_isomorphism_marker_image hf n, he]

/-- **Source:** Jech, Chapter 4, digit preservation in Exercise 4.2, p.44.
**Statement:** An order isomorphism preserves whether each input digit is nonzero.
**Proof:** Such a digit is detected by an immediate successor at its fixed marker.
**Formalization:** The implication works for arbitrary input graphs; binary typing
will turn it into exact digit equality. -/
theorem countableOrder_isomorphism_nonzero {b c f : V}
    (hf : IsOrderIsomorphism CountableOrderLT CountableOrderLT
      (countableOrderCarrier b) (countableOrderCarrier c) f) (n : Nat)
    (hb : value b (vnat n) ≠ empty) : value c (vnat n) ≠ empty := by
  obtain ⟨p, hp⟩ := (countableOrder_marker_successor_iff b n).mpr hb
  have hi := IsOrderIsomorphism.immediateSuccessor_image hf hp
  rw [countableOrder_isomorphism_fixes_markers hf n] at hi
  exact (countableOrder_marker_successor_iff c n).mp ⟨value f p, hi⟩

/-- **Source:** Jech, Chapter 4, distinct orders in Exercise 4.2, p.44.
**Statement:** Isomorphic coded orders have identical binary inputs.
**Proof:** Isomorphism and inverse preserve zero versus nonzero at every fixed
marker, and the two-element value carrier then forces equal values everywhere.
**Formalization:** Concludes equality of the complete internal function graphs. -/
theorem countableOrder_isomorphic_injective {b c : V}
    (hb : b ∈ˢ cantorSpace) (hc : c ∈ˢ cantorSpace)
    (hiso : OrderIsomorphic CountableOrderLT CountableOrderLT
      (countableOrderCarrier b) (countableOrderCarrier c)) : b = c := by
  classical
  obtain ⟨f, hf⟩ := hiso
  have hbf := mem_cantorSpace.mp hb
  have hcf := mem_cantorSpace.mp hc
  apply function_ext hbf.1 hcf.1 (hbf.2.1.trans hcf.2.1.symm)
  intro i hi
  obtain ⟨n, rfl⟩ := mem_omega_iff.mp (hbf.2.1 ▸ hi)
  by_cases hzero : value b (vnat n) = empty
  · have hczero : value c (vnat n) = empty := by
      apply Classical.byContradiction
      intro hcn
      exact (countableOrder_isomorphism_nonzero hf.inverse n hcn) hzero
    exact hzero.trans hczero.symm
  · have hcn := countableOrder_isomorphism_nonzero hf n hzero
    rcases mem_two_iff.mp (function_value_mem hbf (vnat_mem_omega n)) with h | h
    · exact (hzero h).elim
    · rcases mem_two_iff.mp (function_value_mem hcf (vnat_mem_omega n)) with h' | h'
      · exact (hcn h').elim
      · exact h.trans h'.symm

end Jech.Chapter04
