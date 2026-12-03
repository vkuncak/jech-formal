import Jech.Chapter03.Alephs
import Jech.Chapter03.CardinalOperations
import Jech.Chapter02.ArithmeticExercises

/-!
# The canonical ordering of ordinal pairs

## Compare the largest coordinate first

The usual lexicographic ordering of pairs does not make every square
$\alpha\times\alpha$ an initial segment. The canonical ordering fixes
this by first comparing the largest coordinate, and only then using the
two coordinates to break ties.

**Equation (3.12).** For ordinal coordinates, $(a,b)$ precedes $(c,d)$
when one of the following holds: $\max(a,b)<\max(c,d)$; their maxima
are equal and $a<c$; or their maxima and first coordinates are equal
and $b<d$.

The union $a\cup b$ is the larger of two ordinals, so it represents
the maximum internally. To verify the order laws, regard the comparison
as a lexicographic comparison of the triple $(\max(a,b),a,b)$. The
existing reverse-lexicographic product order realizes this triple by the
pair encoding $((b,a),\max(a,b))$.

<details class="proof" markdown="1">
<summary>Proof that each ordinal square is well-ordered</summary>

If $a,b\in\alpha$, their maximum is one of them and hence also belongs
to $\alpha$. The triple encoding therefore embeds the square into a
threefold Cartesian product of $\alpha$. Its reverse-lexicographic
order is a well-order by the product-order theorem. The encoding is
injective because its first pair recovers both original coordinates.
Restrict the product order to its image and pull it back along that
bijection. Unfolding the comparison gives exactly equation (3.12).

</details>
-/

namespace Jech.Chapter03

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 3, maximum in equation (3.12), p.30.
**Definition:** The ordinal maximum is the union of its two arguments.
**Rationale:** Comparable ordinals have union equal to the larger one.
**Formalization:** The operation is an internal binary union. -/
noncomputable def ordinalMax (a b : V) : V := binUnion a b

/-- **Source:** Jech, Chapter 3, maximum in equation (3.12), p.30.
**Statement:** If the second set is included in the first, their maximum
union is the first. **Proof:** Compare the union membership alternatives.
**Formalization:** The set identity needs no ordinal premise. -/
theorem ordinalMax_eq_left {a b : V} (hba : b ⊆ˢ a) : ordinalMax a b = a := by
  apply ext
  intro x
  exact ⟨fun hx => (mem_binUnion.mp hx).elim id (hba x),
    fun hx => mem_binUnion.mpr (Or.inl hx)⟩

/-- **Source:** Jech, Chapter 3, maximum in equation (3.12), p.30.
**Statement:** If the first set is included in the second, their maximum
union is the second. **Proof:** Compare union membership alternatives.
**Formalization:** Valid for arbitrary internal sets. -/
theorem ordinalMax_eq_right {a b : V} (hab : a ⊆ˢ b) : ordinalMax a b = b := by
  apply ext
  intro x
  exact ⟨fun hx => (mem_binUnion.mp hx).elim (hab x) id,
    fun hx => mem_binUnion.mpr (Or.inr hx)⟩

/-- **Source:** Jech, Chapter 3, ordinal maximum in equation (3.12), p.30.
**Statement:** The maximum of two ordinals equals one of them.
**Proof:** Ordinal inclusion is total; apply the corresponding union law.
**Formalization:** This also proves that the union represents the maximum. -/
theorem ordinalMax_eq_either {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    ordinalMax a b = a ∨ ordinalMax a b = b := by
  rcases ha.subset_total hb with hab | hba
  · exact Or.inr (ordinalMax_eq_right hab)
  · exact Or.inl (ordinalMax_eq_left hba)

/-- **Source:** Jech, Chapter 3, ordinal maximum in equation (3.12), p.30.
**Statement:** The maximum of two ordinals is an ordinal.
**Proof:** It equals one of the two input ordinals.
**Formalization:** Ordinal-valuedness is explicit. -/
theorem ordinal_max {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    IsOrdinal (ordinalMax a b) := by
  rcases ordinalMax_eq_either ha hb with he | he
  · exact he.symm ▸ ha
  · exact he.symm ▸ hb

private theorem ordinal_mem_of_subset_of_mem {a b c : V}
    (ha : IsOrdinal a) (hb : IsOrdinal b) (hc : IsOrdinal c)
    (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with rfl | hab
  · exact hbc
  · exact hc.transitive _ _ hbc hab

/-- **Source:** Jech, Chapter 3, square bounds in equation (3.12), p.30.
**Statement:** The maximum of two ordinals lies below an ordinal exactly
when both coordinates do. **Proof:** Each coordinate is at most the
maximum; conversely the maximum is one of the coordinates.
**Formalization:** Strict ordinal comparison is internal membership. -/
theorem ordinalMax_mem_iff {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) : ordinalMax a b ∈ˢ c ↔ a ∈ˢ c ∧ b ∈ˢ c := by
  constructor
  · intro h
    exact ⟨ordinal_mem_of_subset_of_mem ha (ordinal_max ha hb) hc
      (fun _ hx => mem_binUnion.mpr (Or.inl hx)) h,
      ordinal_mem_of_subset_of_mem hb (ordinal_max ha hb) hc
        (fun _ hx => mem_binUnion.mpr (Or.inr hx)) h⟩
  · rintro ⟨haC, hbC⟩
    rcases ordinalMax_eq_either ha hb with he | he
    · exact he.symm ▸ haC
    · exact he.symm ▸ hbC

private theorem ordinal_mem_succ_of_subset {a b : V} (ha : IsOrdinal a)
    (hb : IsOrdinal b) (hab : a ⊆ˢ b) : a ∈ˢ vsucc b := by
  rcases (ha.subset_iff hb).mp hab with he | h
  · exact mem_vsucc.mpr (Or.inr he)
  · exact mem_vsucc.mpr (Or.inl h)

/-- **Source:** Jech, Chapter 3, ordinal-pair class preceding (3.12), p.30.
**Definition:** An ordinal pair is a genuine ordered pair with ordinal
coordinates. **Rationale:** Total coordinate decoders alone should not
admit malformed objects. **Formalization:** Reconstructability is required
alongside the two ordinalhood assertions. -/
def IsOrdinalPair (p : V) : Prop :=
  IsOrdinal (pairFirst p) ∧ IsOrdinal (pairSecond p) ∧
    p = kpair (pairFirst p) (pairSecond p)

/-- **Source:** Jech, Chapter 3, ordinal-pair class, p.30.
**Statement:** An ordered pair of ordinals is an ordinal pair.
**Proof:** Decode both coordinates and reconstruct the pair.
**Formalization:** Connects the class predicate with the pair constructor. -/
theorem isOrdinalPair_kpair {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    IsOrdinalPair (kpair a b) := by
  simpa only [IsOrdinalPair, pairFirst_kpair, pairSecond_kpair] using
    (show IsOrdinal a ∧ IsOrdinal b ∧ kpair a b = kpair a b from ⟨ha, hb, rfl⟩)

/-- **Source:** Jech, Chapter 3, ordinal squares, pp.30–31.
**Statement:** Every member of an ordinal square is an ordinal pair.
**Proof:** Its coordinates belong to the ordinal and are therefore ordinals.
**Formalization:** The Cartesian carrier supplies reconstructability. -/
theorem ordinalPair_of_mem_square {A p : V} (hA : IsOrdinal A)
    (hp : p ∈ˢ prod A A) : IsOrdinalPair p := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hp
  exact isOrdinalPair_kpair (hA.mem ha) (hA.mem hb)

/-- **Source:** Jech, Chapter 3, equation (3.12), p.30.
**Definition:** Compare ordinal pairs first by maximum coordinate, then by
first coordinate, and finally by second coordinate.
**Rationale:** Earlier coordinate bounds give earlier complete squares.
**Formalization:** The relation is totalized on sets, with its laws stated
on the class of genuine ordinal pairs or on bounded ordinal squares. -/
def CanonicalPairOrder (p q : V) : Prop :=
  ordinalMax (pairFirst p) (pairSecond p) ∈ˢ ordinalMax (pairFirst q) (pairSecond q) ∨
  (ordinalMax (pairFirst p) (pairSecond p) = ordinalMax (pairFirst q) (pairSecond q) ∧
    (pairFirst p ∈ˢ pairFirst q ∨ (pairFirst p = pairFirst q ∧ pairSecond p ∈ˢ pairSecond q)))

/-- **Source:** Jech, Chapter 3, equation (3.12), p.30.
**Statement:** On constructed pairs the canonical relation has exactly
the three coordinate comparison cases printed in the source.
**Proof:** Evaluate the pair decoders. **Formalization:** The last two
cases share the equality of maxima as an outer conjunction. -/
theorem canonicalPairOrder_kpair (a b c d : V) :
    CanonicalPairOrder (kpair a b) (kpair c d) ↔
      ordinalMax a b ∈ˢ ordinalMax c d ∨
        (ordinalMax a b = ordinalMax c d ∧ (a ∈ˢ c ∨ (a = c ∧ b ∈ˢ d))) := by
  simp only [CanonicalPairOrder, pairFirst_kpair, pairSecond_kpair]

private noncomputable def canonicalKey (p : V) : V :=
  kpair (kpair (pairSecond p) (pairFirst p)) (ordinalMax (pairFirst p) (pairSecond p))

private def canonicalLex : V → V → Prop :=
  ReverseLexOrder (ReverseLexOrder (fun x y : V => x ∈ˢ y) (fun x y : V => x ∈ˢ y))
    (fun x y : V => x ∈ˢ y)

private theorem canonical_key_relation (p q : V) :
    CanonicalPairOrder p q ↔ canonicalLex (canonicalKey p) (canonicalKey q) := by
  simp only [canonicalLex, ReverseLexOrder, canonicalKey, pairFirst_kpair, pairSecond_kpair]
  rfl

private theorem wellOrder_congr_on {r s : V → V → Prop} {A : V}
    (h : IsWellOrderOn r A)
    (he : ∀ x, x ∈ˢ A → ∀ y, y ∈ˢ A → (r x y ↔ s x y)) : IsWellOrderOn s A := by
  refine { irrefl := ?_, trans := ?_, trichotomy := ?_, least := ?_ }
  · intro x hx hs
    exact h.irrefl hx ((he x hx x hx).mpr hs)
  · intro x y z hx hy hz hxy hyz
    exact (he x hx z hz).mp (h.trans hx hy hz
      ((he x hx y hy).mpr hxy) ((he y hy z hz).mpr hyz))
  · intro x y hx hy
    rcases h.trichotomy hx hy with hxy | hxy | hyx
    · exact Or.inl ((he x hx y hy).mp hxy)
    · exact Or.inr (Or.inl hxy)
    · exact Or.inr (Or.inr ((he y hy x hx).mp hyx))
  · intro B hBA hne
    obtain ⟨m, hm, hmin⟩ := h.least B hBA hne
    refine ⟨m, hm, ?_⟩
    intro x hx
    rcases hmin x hx with heq | hmx
    · exact Or.inl heq
    · exact Or.inr ((he m (hBA m hm) x (hBA x hx)).mp hmx)

/-- **Source:** Jech, Chapter 3, canonical well-order after (3.12), p.30.
**Statement:** The canonical relation well-orders every ordinal square.
**Proof:** Embed it in the reverse-lexicographic triple product by its
maximum and coordinates, restrict to the image, and pull back the order.
**Formalization:** The embedding and pulled-back relation have internal
graphs and use no well-ordering choice principle. -/
theorem canonicalPairOrder_square {A : V} (hA : IsOrdinal A) :
    IsWellOrderOn CanonicalPairOrder (prod A A) := by
  have hL : IsWellOrderOn canonicalLex (prod (prod A A) A) :=
    reverseLex_wellOrder (reverseLex_wellOrder hA.wellOrder hA.wellOrder) hA.wellOrder
  have hi : IsInjectionFrom (graph (prod A A) canonicalKey) (prod A A) (prod (prod A A) A) := by
    apply graph_isInjectionFrom
    · intro p hp
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hp
      simp only [canonicalKey, pairFirst_kpair, pairSecond_kpair]
      exact kpair_mem_prod.mpr ⟨kpair_mem_prod.mpr ⟨hb, ha⟩,
        (ordinalMax_mem_iff (hA.mem ha) (hA.mem hb) hA).mpr ⟨ha, hb⟩⟩
    · intro p q hp hq he
      obtain ⟨a, _, b, _, rfl⟩ := mem_prod.mp hp
      obtain ⟨c, _, d, _, rfl⟩ := mem_prod.mp hq
      simp only [canonicalKey, pairFirst_kpair, pairSecond_kpair] at he
      have he' := kpair_inj (kpair_inj he).1
      rw [he'.1, he'.2]
  have hP := wellOrder_pullback (hL.mono hi.1.2.2) hi.toRange
  apply wellOrder_congr_on hP
  intro p hp q hq
  rw [value_graph_on _ _ hp, value_graph_on _ _ hq]
  exact (canonical_key_relation p q).symm

/-!
## Earlier pairs form a set

Fix an ordinal pair $p=(a,b)$ and put $m=\max(a,b)$. Every pair
preceding $p$ has both coordinates at most $m$, so it belongs to the
set $(m+1)\times(m+1)$. Separation therefore produces the complete
predecessor set of $p$ inside this square.

If a larger ordinal square contains $p$, its initial segment below $p$
is the same predecessor set. Indeed, a preceding pair has maximum at
most that of $p$, so it remains in every square containing $p$.
The predecessor set is independent of the auxiliary bounding square.

**Definition of the pairing function.** Let $\Gamma(p)$ be the order
type of the predecessor set of $p$, with the canonical order.

<details class="proof" markdown="1">
<summary>Proof of compatibility and the order correspondence</summary>

Each predecessor set is a well-ordered subset of its bounding square,
so Chapter 2 supplies its ordinal order type. On a fixed square, the
map $p\mapsto\Gamma(p)$ is exactly the order-type map already
constructed in Chapter 2: both assign to a point the type of its earlier
segment. Thus this map is an internal order isomorphism from the square
onto its ordinal order type.

Any two ordinal pairs lie in one common ordinal square. Applying the
same isomorphism there proves injectivity and the source equivalence

$$p<q\quad\Longleftrightarrow\quad\Gamma(p)<\Gamma(q).$$

The full assignment is a class function; only its bounded restrictions
are asserted to be sets.

</details>
-/

/-- **Source:** Jech, Chapter 3, set-sized predecessor classes, p.30.
**Definition:** A convenient bounding ordinal for a pair is the successor
of its maximum coordinate. **Rationale:** It contains both coordinates
and those of every earlier pair. **Formalization:** This is an internal
set bound, not a larger universe. -/
noncomputable def canonicalPairBound (p : V) : V :=
  vsucc (ordinalMax (pairFirst p) (pairSecond p))

/-- **Source:** Jech, Chapter 3, bounding ordinal pairs, p.30.
**Statement:** An ordinal pair belongs to the square of its bounding
ordinal, which is itself an ordinal. **Proof:** Both coordinates are
subsets of their maximum, hence members of its successor.
**Formalization:** Supplies the actual finite bound used for Separation. -/
theorem ordinalPair_bound {p : V} (hp : IsOrdinalPair p) :
    IsOrdinal (canonicalPairBound p) ∧
      p ∈ˢ prod (canonicalPairBound p) (canonicalPairBound p) := by
  have hm := ordinal_max hp.1 hp.2.1
  refine ⟨hm.succ, mem_prod.mpr ⟨pairFirst p, ?_, pairSecond p, ?_, hp.2.2⟩⟩
  · exact ordinal_mem_succ_of_subset hp.1 hm (fun _ hx => mem_binUnion.mpr (Or.inl hx))
  · exact ordinal_mem_succ_of_subset hp.2.1 hm (fun _ hx => mem_binUnion.mpr (Or.inr hx))

/-- **Source:** Jech, Chapter 3, square initial segments after (3.12), p.30.
**Statement:** Every ordinal pair preceding a member of an ordinal square
also belongs to that square. **Proof:** Its maximum is smaller than or
equal to the later maximum, which lies in the square's ordinal bound.
**Formalization:** The earlier pair's ordinalhood is explicit. -/
theorem canonicalPairOrder_downward_closed {A p q : V} (hA : IsOrdinal A)
    (hp : p ∈ˢ prod A A) (hq : IsOrdinalPair q) (hqp : CanonicalPairOrder q p) :
    q ∈ˢ prod A A := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hp
  have hm : ordinalMax a b ∈ˢ A :=
    (ordinalMax_mem_iff (hA.mem ha) (hA.mem hb) hA).mpr ⟨ha, hb⟩
  have hqm : ordinalMax (pairFirst q) (pairSecond q) ∈ˢ A := by
    simp only [CanonicalPairOrder, pairFirst_kpair, pairSecond_kpair] at hqp
    rcases hqp with hlt | ⟨he, _⟩
    · exact hA.transitive _ _ hm hlt
    · exact he.symm ▸ hm
  have hcoords := (ordinalMax_mem_iff hq.1 hq.2.1 hA).mp hqm
  exact mem_prod.mpr ⟨pairFirst q, hcoords.1, pairSecond q, hcoords.2, hq.2.2⟩

/-- **Source:** Jech, Chapter 3, definition preceding (3.13), pp.30–31.
**Definition:** The canonical predecessor set is separated from the
square of the pair's bounding ordinal. **Rationale:** The complete earlier
class lies in this set. **Formalization:** Reuses the internal initial
segment construction. -/
noncomputable def canonicalPredecessors (p : V) : V :=
  initialSegment CanonicalPairOrder (prod (canonicalPairBound p) (canonicalPairBound p)) p

/-- **Source:** Jech, Chapter 3, canonical predecessor classes, p.30.
**Statement:** The predecessor set consists exactly of ordinal pairs
canonically preceding its endpoint. **Proof:** Bounded membership supplies
ordinal coordinates; the converse uses downward closure of the bound.
**Formalization:** Removes the auxiliary square from the membership criterion. -/
theorem mem_canonicalPredecessors {p q : V} (hp : IsOrdinalPair p) :
    q ∈ˢ canonicalPredecessors p ↔ IsOrdinalPair q ∧ CanonicalPairOrder q p := by
  constructor
  · intro hq
    obtain ⟨hqB, hqp⟩ := mem_initialSegment.mp hq
    exact ⟨ordinalPair_of_mem_square (ordinalPair_bound hp).1 hqB, hqp⟩
  · rintro ⟨hq, hqp⟩
    exact mem_initialSegment.mpr ⟨canonicalPairOrder_downward_closed
      (ordinalPair_bound hp).1 (ordinalPair_bound hp).2 hq hqp, hqp⟩

/-- **Source:** Jech, Chapter 3, compatibility of canonical initial segments,
pp.30–31. **Statement:** Inside any ordinal square containing the endpoint,
the earlier segment is exactly its canonical predecessor set.
**Proof:** Use the unbounded membership criterion and downward closure.
**Formalization:** Gives equality of the actual set carriers. -/
theorem canonicalPredecessors_eq_initialSegment {A p : V} (hA : IsOrdinal A)
    (hp : p ∈ˢ prod A A) :
    canonicalPredecessors p = initialSegment CanonicalPairOrder (prod A A) p := by
  apply ext
  intro q
  rw [mem_canonicalPredecessors (ordinalPair_of_mem_square hA hp), mem_initialSegment]
  constructor
  · rintro ⟨hq, hqp⟩
    exact ⟨canonicalPairOrder_downward_closed hA hp hq hqp, hqp⟩
  · rintro ⟨hq, hqp⟩
    exact ⟨ordinalPair_of_mem_square hA hq, hqp⟩

/-- **Source:** Jech, Chapter 3, definition of Gamma, pp.30–31.
**Statement:** Every ordinal pair's predecessor set is well-ordered.
**Proof:** Restrict the proved canonical square well-order to the segment.
**Formalization:** Its ordinal type therefore exists by Chapter 2. -/
theorem canonicalPredecessors_wellOrder {p : V} (hp : IsOrdinalPair p) :
    IsWellOrderOn CanonicalPairOrder (canonicalPredecessors p) :=
  (canonicalPairOrder_square (ordinalPair_bound hp).1).initialSegment p

/-- **Source:** Jech, Chapter 3, definition of Gamma before (3.13), pp.30–31.
**Definition:** Gamma of a pair is the order type of its canonical
predecessor set. **Rationale:** An ordinal position is determined by the
ordered set of earlier points. **Formalization:** A total external
assignment represents the class map; its laws concern ordinal pairs. -/
noncomputable def canonicalGamma (p : V) : V :=
  orderType CanonicalPairOrder (canonicalPredecessors p)

/-- **Source:** Jech, Chapter 3, ordinal pairing function, pp.30–31.
**Statement:** Gamma assigns an ordinal to every ordinal pair.
**Proof:** Its predecessor set is well-ordered.
**Formalization:** Ordinal-valuedness is proved for the stated class domain. -/
theorem canonicalGamma_ordinal {p : V} (hp : IsOrdinalPair p) :
    IsOrdinal (canonicalGamma p) := orderType_isOrdinal (canonicalPredecessors_wellOrder hp)

/-- **Source:** Jech, Chapter 3, the square-type function gamma, p.31.
**Definition:** The canonical square type is the ordinal type of the
canonical order on the square. **Rationale:** It measures the initial
segment contributed by the whole square. **Formalization:** Its equality
with Gamma at the cut `(0,a)` is proved below. -/
noncomputable def canonicalSquareType (A : V) : V :=
  orderType CanonicalPairOrder (prod A A)

/-- **Source:** Jech, Chapter 3, square order types, p.31.
**Statement:** The canonical type of an ordinal square is an ordinal.
**Proof:** The canonical square relation is a well-order.
**Formalization:** No identification with its cardinality is assumed. -/
theorem canonicalSquareType_ordinal {A : V} (hA : IsOrdinal A) :
    IsOrdinal (canonicalSquareType A) := orderType_isOrdinal (canonicalPairOrder_square hA)

/-- **Source:** Jech, Chapter 3, compatibility of Gamma with square
order types, pp.30–31. **Statement:** Gamma at a square member is the
value of that square's order-type isomorphism.
**Proof:** Both values are the type of the same initial segment.
**Formalization:** Links the class assignment to a bounded internal map. -/
theorem canonicalGamma_eq_orderTypeMap {A p : V} (hA : IsOrdinal A)
    (hp : p ∈ˢ prod A A) :
    canonicalGamma p = value (orderTypeMap CanonicalPairOrder (prod A A)) p := by
  unfold canonicalGamma
  rw [canonicalPredecessors_eq_initialSegment hA hp]
  exact (value_orderTypeMap hp).symm

/-- **Source:** Jech, Chapter 3, bounded restrictions of Gamma, pp.30–31.
**Definition:** The bounded Gamma map is its graph on one square.
**Rationale:** The global pairing class must not be mistaken for a set.
**Formalization:** Replacement forms this graph on each actual set carrier. -/
noncomputable def canonicalGammaMap (A : V) : V := graph (prod A A) canonicalGamma

/-- **Source:** Jech, Chapter 3, bounded canonical pairing, pp.30–31.
**Statement:** The Gamma graph on a square is exactly its order-type map.
**Proof:** Their domains agree and every domain value agrees by segment
compatibility. **Formalization:** Uses function extensionality on internal graphs. -/
theorem canonicalGammaMap_eq_orderTypeMap {A : V} (hA : IsOrdinal A) :
    canonicalGammaMap A = orderTypeMap CanonicalPairOrder (prod A A) := by
  have hm := orderTypeMap_isomorphism (canonicalPairOrder_square hA)
  apply function_ext (graph_isFunction _ _) hm.1.1.1
    ((dom_graph _ _).trans hm.1.1.2.1.symm)
  intro p hp
  have hpA : p ∈ˢ prod A A := dom_graph (prod A A) canonicalGamma ▸ hp
  rw [value_graph_on _ _ hpA]
  exact canonicalGamma_eq_orderTypeMap hA hpA

/-- **Source:** Jech, Chapter 3, canonical square isomorphisms, pp.30–31.
**Statement:** The bounded Gamma map is an internal order isomorphism
from an ordinal square onto its canonical square type.
**Proof:** It is the proved order-type isomorphism.
**Formalization:** The target range is exactly the square-type ordinal. -/
theorem canonicalGammaMap_isomorphism {A : V} (hA : IsOrdinal A) :
    IsOrderIsomorphism CanonicalPairOrder (fun x y : V => x ∈ˢ y)
      (prod A A) (canonicalSquareType A) (canonicalGammaMap A) := by
  rw [canonicalGammaMap_eq_orderTypeMap hA]
  exact orderTypeMap_isomorphism (canonicalPairOrder_square hA)

/-- **Source:** Jech, Chapter 3, Gamma on bounded squares, p.31.
**Statement:** The Gamma value of a square member belongs to the square's
canonical type. **Proof:** Evaluate its internal isomorphism into the
target ordinal. **Formalization:** Records the strict position bound. -/
theorem canonicalGamma_mem_squareType {A p : V} (hA : IsOrdinal A)
    (hp : p ∈ˢ prod A A) : canonicalGamma p ∈ˢ canonicalSquareType A := by
  have h := function_value_mem (canonicalGammaMap_isomorphism hA).1.1 hp
  change value (graph (prod A A) canonicalGamma) p ∈ˢ canonicalSquareType A at h
  rw [value_graph_on _ _ hp] at h
  exact h

private theorem ordinalPair_mem_square_of_max_mem {A p : V} (hA : IsOrdinal A)
    (hp : IsOrdinalPair p) (hm : ordinalMax (pairFirst p) (pairSecond p) ∈ˢ A) :
    p ∈ˢ prod A A := by
  have h := (ordinalMax_mem_iff hp.1 hp.2.1 hA).mp hm
  exact mem_prod.mpr ⟨pairFirst p, h.1, pairSecond p, h.2, hp.2.2⟩

private theorem ordinalPair_common_square {p q : V} (hp : IsOrdinalPair p)
    (hq : IsOrdinalPair q) : ∃ A, IsOrdinal A ∧ p ∈ˢ prod A A ∧ q ∈ˢ prod A A := by
  let a := ordinalMax (pairFirst p) (pairSecond p)
  let b := ordinalMax (pairFirst q) (pairSecond q)
  have ha : IsOrdinal a := ordinal_max hp.1 hp.2.1
  have hb : IsOrdinal b := ordinal_max hq.1 hq.2.1
  have hM := ordinal_max ha hb
  refine ⟨vsucc (ordinalMax a b), hM.succ, ?_, ?_⟩
  · exact ordinalPair_mem_square_of_max_mem hM.succ hp
      (ordinal_mem_succ_of_subset ha hM (fun _ hx => mem_binUnion.mpr (Or.inl hx)))
  · exact ordinalPair_mem_square_of_max_mem hM.succ hq
      (ordinal_mem_succ_of_subset hb hM (fun _ hx => mem_binUnion.mpr (Or.inr hx)))

/-- **Source:** Jech, Chapter 3, equation (3.13), p.31.
**Statement:** Canonical comparison of ordinal pairs is equivalent to
membership comparison of their Gamma values.
**Proof:** Put both pairs in one ordinal square and use its order-type
isomorphism. **Formalization:** Establishes the class order correspondence
through bounded internal graphs. -/
theorem canonicalGamma_order_iff {p q : V} (hp : IsOrdinalPair p)
    (hq : IsOrdinalPair q) : CanonicalPairOrder p q ↔ canonicalGamma p ∈ˢ canonicalGamma q := by
  obtain ⟨A, hA, hpA, hqA⟩ := ordinalPair_common_square hp hq
  have h := initialSegment_orderType_mem_iff (canonicalPairOrder_square hA) hpA hqA
  rw [← canonicalPredecessors_eq_initialSegment hA hpA,
    ← canonicalPredecessors_eq_initialSegment hA hqA] at h
  exact h

/-- **Source:** Jech, Chapter 3, injectivity of Gamma, p.31.
**Statement:** Equal Gamma values of ordinal pairs imply equal pairs.
**Proof:** A common square's order-type map is injective and agrees with
Gamma at both points. **Formalization:** Injectivity is restricted to
the intended ordinal-pair class. -/
theorem canonicalGamma_injective {p q : V} (hp : IsOrdinalPair p)
    (hq : IsOrdinalPair q) (he : canonicalGamma p = canonicalGamma q) : p = q := by
  obtain ⟨A, hA, hpA, hqA⟩ := ordinalPair_common_square hp hq
  apply bijection_value_injective (canonicalGammaMap_isomorphism hA).1 hpA hqA
  change value (graph (prod A A) canonicalGamma) p = value (graph (prod A A) canonicalGamma) q
  rw [value_graph_on _ _ hpA, value_graph_on _ _ hqA, he]

/-- **Source:** Jech, Chapter 3, class linearity after (3.12), p.30.
**Statement:** Any two ordinal pairs compare canonically or are equal.
**Proof:** They belong to one canonically well-ordered ordinal square.
**Formalization:** No set of all ordinal pairs is formed. -/
theorem canonicalPairOrder_trichotomy {p q : V} (hp : IsOrdinalPair p)
    (hq : IsOrdinalPair q) : CanonicalPairOrder p q ∨ p = q ∨ CanonicalPairOrder q p := by
  obtain ⟨A, hA, hpA, hqA⟩ := ordinalPair_common_square hp hq
  exact (canonicalPairOrder_square hA).trichotomy hpA hqA

/-- **Source:** Jech, Chapter 3, least elements of classes of ordinal pairs,
p.30. **Statement:** Every inhabited class of ordinal pairs has a least
member in the canonical order. **Proof:** Its Gamma values form a nonempty
class of ordinals, which has a least member; injectivity and order
correspondence transfer leastness back.
**Formalization:** The class is a predicate; no set of all its members is needed. -/
theorem canonicalPairOrder_class_least (C : V → Prop)
    (hC : ∀ p, C p → IsOrdinalPair p) (hne : ∃ p, C p) :
    ∃ p, C p ∧ ∀ q, C q → q = p ∨ CanonicalPairOrder p q := by
  have hne' : ∃ a, ∃ p, C p ∧ a = canonicalGamma p := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨canonicalGamma p, p, hp, rfl⟩
  obtain ⟨a, ⟨p, hp, rfl⟩, hmin⟩ := ordinal_class_least
    (fun a => ∃ p, C p ∧ a = canonicalGamma p)
    (fun _ h => by obtain ⟨p, hp, rfl⟩ := h; exact canonicalGamma_ordinal (hC p hp)) hne'
  refine ⟨p, hp, ?_⟩
  intro q hq
  rcases hmin (canonicalGamma q) ⟨q, hq, rfl⟩ with he | hlt
  · exact Or.inl (canonicalGamma_injective (hC q hq) (hC p hp) he)
  · exact Or.inr ((canonicalGamma_order_iff (hC p hp) (hC q hq)).mpr hlt)

/-!
## Entire squares are initial segments

The first pair whose largest coordinate is $\alpha$ is $(0,\alpha)$.
Consequently all pairs earlier than this pair form exactly
$\alpha\times\alpha$. This fact explains why the canonical order is so
useful: its square order types fit together as genuine initial segments,
not merely as unrelated ordinals of the same size.

Write $\gamma(\alpha)$ for the canonical order type of the square.
The identity $\gamma(\alpha)=\Gamma(0,\alpha)$ makes strict increase
immediate. At a limit $\lambda$, every pair in the square already belongs
to a smaller square, so $\gamma(\lambda)$ is the supremum of the earlier
square types. Thus $\gamma$ is a normal ordinal function.

<details class="proof" markdown="1">
<summary>Proof of the cut identity and continuity</summary>

A pair whose two coordinates are below $\alpha$ has maximum below
$\alpha$, so it precedes $(0,\alpha)$. Conversely, a pair preceding
$(0,\alpha)$ either has smaller maximum or has maximum $\alpha$ and
comes earlier in the tie-breaker. Its first coordinate cannot be below
zero. If its first coordinate is zero, the final comparison forces its
second coordinate below $\alpha$, and hence its maximum below $\alpha$
after all. This proves the identity of sets.

If $\lambda$ is a nonzero limit and $p=(a,b)$ belongs to its square,
then $\delta=\max(a,b)+1$ is still below $\lambda$. The pair belongs to
the $\delta$ square, so its position lies below $\gamma(\delta)$.
Every position below $\gamma(\lambda)$ arises from such a pair by the
bounded order-type isomorphism. The reverse inclusion follows from
strict increase and transitivity of ordinals.

</details>
-/

/-- **Source:** Jech, Chapter 3, square cut before (3.13), p.31.
**Statement:** The predecessors of the pair `(0,A)` are exactly the square
of the ordinal `A`. **Proof:** Compare maxima and then use that no ordinal
is below zero. **Formalization:** Identifies the actual internal carriers. -/
theorem canonicalPredecessors_zero_pair {A : V} (hA : IsOrdinal A) :
    canonicalPredecessors (kpair empty A) = prod A A := by
  apply ext
  intro p
  rw [mem_canonicalPredecessors (isOrdinalPair_kpair ordinal_empty hA)]
  constructor
  · rintro ⟨hp, hlt⟩
    have hc : ordinalMax (pairFirst p) (pairSecond p) ∈ˢ A ∨
        (ordinalMax (pairFirst p) (pairSecond p) = A ∧
          (pairFirst p ∈ˢ empty ∨ (pairFirst p = empty ∧ pairSecond p ∈ˢ A))) := by
      simpa only [CanonicalPairOrder, pairFirst_kpair, pairSecond_kpair,
        ordinalMax_eq_right (empty_subset A)] using hlt
    apply ordinalPair_mem_square_of_max_mem hA hp
    rcases hc with h | ⟨_, h | ⟨he, h⟩⟩
    · exact h
    · exact False.elim (not_mem_empty _ h)
    · rw [he, ordinalMax_eq_right (empty_subset _)]
      exact h
  · intro hpA
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hpA
    refine ⟨isOrdinalPair_kpair (hA.mem ha) (hA.mem hb), ?_⟩
    apply (canonicalPairOrder_kpair a b empty A).mpr
    rw [ordinalMax_eq_right (empty_subset A)]
    exact Or.inl ((ordinalMax_mem_iff (hA.mem ha) (hA.mem hb) hA).mpr ⟨ha, hb⟩)

/-- **Source:** Jech, Chapter 3, square order types after (3.13), p.31.
**Statement:** The square type is Gamma at its first excluded pair.
**Proof:** The complete predecessor set of `(0,A)` is `A × A`.
**Formalization:** Relates the two independently defined order types. -/
theorem canonicalSquareType_eq_gamma_cut {A : V} (hA : IsOrdinal A) :
    canonicalSquareType A = canonicalGamma (kpair empty A) := by
  unfold canonicalGamma
  rw [canonicalPredecessors_zero_pair hA]
  rfl

/-- **Source:** Jech, Chapter 3, increasing square types, p.31.
**Statement:** Canonical square type is strictly increasing on ordinals.
**Proof:** The cut pairs `(0,a)` and `(0,b)` compare by their maxima.
**Formalization:** Strict increase uses ordinal membership. -/
theorem canonicalSquareType_strict {a b : V} (ha : IsOrdinal a)
    (hb : IsOrdinal b) (hab : a ∈ˢ b) :
    canonicalSquareType a ∈ˢ canonicalSquareType b := by
  rw [canonicalSquareType_eq_gamma_cut ha, canonicalSquareType_eq_gamma_cut hb]
  apply (canonicalGamma_order_iff (isOrdinalPair_kpair ordinal_empty ha)
    (isOrdinalPair_kpair ordinal_empty hb)).mp
  apply (canonicalPairOrder_kpair empty a empty b).mpr
  rw [ordinalMax_eq_right (empty_subset a), ordinalMax_eq_right (empty_subset b)]
  exact Or.inl hab

/-- **Source:** Jech, Chapter 3, bounded surjectivity of Gamma, p.31.
**Statement:** Every ordinal position below a square type is the Gamma
value of a member of that square. **Proof:** The bounded Gamma graph has
exactly the square type as its range.
**Formalization:** The witness is an internal ordered-pair set. -/
theorem canonicalGamma_surjective_on_square {A z : V} (hA : IsOrdinal A)
    (hz : z ∈ˢ canonicalSquareType A) :
    ∃ p, p ∈ˢ prod A A ∧ canonicalGamma p = z := by
  have hm := canonicalGammaMap_isomorphism hA
  obtain ⟨p, hp⟩ := mem_ran.mp (hm.1.2.2.symm ▸ hz)
  have hp' : kpair p z ∈ˢ graph (prod A A) canonicalGamma := hp
  obtain ⟨hpA, he⟩ := kpair_mem_graph.mp hp'
  exact ⟨p, hpA, he.symm⟩

/-- **Source:** Jech, Chapter 3, continuity of square types, p.31.
**Statement:** At every nonzero limit ordinal, the canonical square type
is the union of all earlier square types.
**Proof:** Each pair in a limit square already belongs to the square at
one plus its maximum coordinate; the converse uses strict increase.
**Formalization:** The supremum is the union of an internal replacement image. -/
theorem canonicalSquareType_limit {A : V} (hA : IsLimitOrdinal A)
    (_hne : A ≠ empty) :
    canonicalSquareType A = sUnion (image canonicalSquareType A) := by
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨p, hp, rfl⟩ := canonicalGamma_surjective_on_square hA.1 hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hp
    have hm := ordinal_max (hA.1.mem ha) (hA.1.mem hb)
    have hmb := (ordinalMax_mem_iff (hA.1.mem ha) (hA.1.mem hb) hA.1).mpr ⟨ha, hb⟩
    have hd := hA.succ_mem hmb
    have hpδ : kpair a b ∈ˢ prod (vsucc (ordinalMax a b)) (vsucc (ordinalMax a b)) :=
      kpair_mem_prod.mpr
        ⟨ordinal_mem_succ_of_subset (hA.1.mem ha) hm
            (fun _ hx => mem_binUnion.mpr (Or.inl hx)),
          ordinal_mem_succ_of_subset (hA.1.mem hb) hm
            (fun _ hx => mem_binUnion.mpr (Or.inr hx))⟩
    exact mem_sUnion.mpr ⟨canonicalSquareType (vsucc (ordinalMax a b)),
      mem_image.mpr ⟨_, hd, rfl⟩, canonicalGamma_mem_squareType hm.succ hpδ⟩
  · intro hz
    obtain ⟨t, ht, hzt⟩ := mem_sUnion.mp hz
    obtain ⟨d, hd, rfl⟩ := mem_image.mp ht
    exact (canonicalSquareType_ordinal hA.1).transitive _ _
      (canonicalSquareType_strict (hA.1.mem hd) hA.1 hd) hzt

/-- **Source:** Jech, Chapter 3, normality of the canonical square-type
function, p.31. **Statement:** Canonical square type is normal.
**Proof:** Combine ordinal-valuedness, strict increase, and limit continuity.
**Formalization:** Reuses the general normal-function structure from Chapter 2. -/
theorem canonicalSquareType_normal :
    IsNormalOrdinalFunction (canonicalSquareType : V → V) :=
  ⟨fun _ h => canonicalSquareType_ordinal h,
    fun ha hb hab => canonicalSquareType_strict ha hb hab,
    fun _ h hn => canonicalSquareType_limit h hn⟩

/-- **Source:** Jech, Chapter 3, size bound before Theorem 3.5, p.31.
**Statement:** Every ordinal is at most its canonical square type.
**Proof:** Every normal ordinal function is extensive.
**Formalization:** The comparison is internal set inclusion. -/
theorem canonicalSquareType_extensive {A : V} (hA : IsOrdinal A) :
    A ⊆ˢ canonicalSquareType A := canonicalSquareType_normal.extensive hA

/-- **Source:** Jech, Chapter 3, class bijection in equation (3.13), p.31.
**Statement:** Every ordinal is the Gamma value of some ordinal pair.
**Proof:** It lies below the square type of its own successor, and the
bounded Gamma map onto that square type is surjective.
**Formalization:** Combined with injectivity, this proves class bijectivity
without postulating a set of all ordinal pairs or all ordinals. -/
theorem canonicalGamma_surjective {a : V} (ha : IsOrdinal a) :
    ∃ p, IsOrdinalPair p ∧ canonicalGamma p = a := by
  have hm : a ∈ˢ canonicalSquareType (vsucc a) :=
    canonicalSquareType_extensive ha.succ a (mem_vsucc.mpr (Or.inr rfl))
  obtain ⟨p, hp, he⟩ := canonicalGamma_surjective_on_square ha.succ hm
  exact ⟨p, ordinalPair_of_mem_square ha.succ hp, he⟩

/-- **Source:** Jech, Chapter 3, fixed points of canonical square type,
p.31. **Statement:** There are arbitrarily large ordinals whose canonical
square type equals themselves. **Proof:** Apply the normal-function
fixed-point theorem. **Formalization:** This statement concerns order type;
it does not yet assert that all infinite cardinals are fixed points. -/
theorem canonicalSquareType_arbitrarily_large_fixed {a : V} (ha : IsOrdinal a) :
    ∃ b, IsOrdinal b ∧ a ∈ˢ b ∧ canonicalSquareType b = b :=
  canonicalSquareType_normal.arbitrarily_large_fixed_points ha

/-!
## Theorem 3.5: an infinite cardinal equals its square

For an infinite initial ordinal $\kappa$, the canonical square has
order type exactly $\kappa$. Its bounded $\Gamma$ map is therefore an
explicit set-coded bijection $\kappa\times\kappa\longrightarrow\kappa$.
In particular, $\omega\times\omega$ is countable, and the same statement
holds at every larger infinite cardinal.

The extra assertion about the *order type* matters. A well-order of a
set of cardinality $\kappa$ can have type much larger than $\kappa$.
The canonical order succeeds because every pair lies in a smaller
square, allowing the initiality of $\kappa$ to control every position.

<details class="proof" markdown="1">
<summary>Proof by induction through the smaller cardinals</summary>

Suppose the assertion is known for all smaller infinite cardinals.
Normality gives $\kappa\leq\gamma(\kappa)$. If this inclusion were strict,
the position $\kappa$ would correspond to a pair $p=(a,b)$ in the
$\kappa$ square. Since an infinite cardinal is a limit ordinal,
$\delta=\max(a,b)+1$ is still below $\kappa$, and $p$ already belongs
to the $\delta$ square. Thus
$\kappa=\Gamma(p)<\gamma(\delta)$, giving an injection of $\kappa$
into $\delta\times\delta$.

Replace $\delta$ by its least equinumerous ordinal $\mu$. This is a
cardinal with $\mu\leq\delta<\kappa$, and the two squares are
equinumerous. If $\mu$ is finite, its square is equinumerous with the
finite ordinal product $\mu\cdot\mu<\omega\leq\kappa$. If $\mu$ is
infinite, the induction hypothesis identifies its canonical square type
with $\mu$. In either case, $\kappa$ would inject into a strictly smaller
ordinal, contradicting that $\kappa$ is an initial ordinal.

</details>
-/

/-- **Source:** Jech, Chapter 3, canonical square maps used in Theorem 3.5,
p.31. **Statement:** An ordinal square is equinumerous with its canonical
order type. **Proof:** Forget the order-preservation part of the internal
Gamma isomorphism. **Formalization:** Retains the actual graph as witness. -/
theorem ordinalSquare_equinumerous_type {A : V} (hA : IsOrdinal A) :
    EquinumerousSets (prod A A) (canonicalSquareType A) :=
  ⟨canonicalGammaMap A, (canonicalGammaMap_isomorphism hA).1⟩

/-- **Source:** Jech, Chapter 3, Theorem 3.5, p.31, canonical-order form.
**Statement:** The canonical order type of an infinite cardinal square
is that cardinal itself. **Proof:** A first position beyond the cardinal
would already lie in a smaller square; replace its side by the smaller
cardinal representative and apply finite arithmetic or the induction
hypothesis, contradicting initiality.
**Formalization:** Uses ordinal induction and internal cardinal witnesses,
with no selection of well-orders for arbitrary sets. -/
theorem canonicalSquareType_infinite_cardinal {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) : canonicalSquareType k = k := by
  classical
  have main : ∀ k : V, IsOrdinal k → IsCardinal k →
      (omega : V) ⊆ˢ k → canonicalSquareType k = k := by
    apply ordinal_induction (fun k => IsCardinal k →
      (omega : V) ⊆ˢ k → canonicalSquareType k = k)
    intro k hkO ih hk hω
    apply Classical.byContradiction
    intro hne
    have hkγ : k ∈ˢ canonicalSquareType k := hkO.mem_of_subset_of_ne
      (canonicalSquareType_ordinal hkO) (canonicalSquareType_extensive hkO)
      (fun he => hne he.symm)
    obtain ⟨p, hp, hGp⟩ := canonicalGamma_surjective_on_square hkO hkγ
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hp
    have hm := ordinal_max (hkO.mem ha) (hkO.mem hb)
    have hmk := (ordinalMax_mem_iff (hkO.mem ha) (hkO.mem hb) hkO).mpr ⟨ha, hb⟩
    have hlim := infinite_cardinal_isLimit hk
      ((ordinal_infinite_iff_omega_subset hkO).mpr hω)
    let d := vsucc (ordinalMax a b)
    have hdO : IsOrdinal d := hm.succ
    have hdk : d ∈ˢ k := hlim.succ_mem hmk
    have hpδ : kpair a b ∈ˢ prod d d := kpair_mem_prod.mpr
      ⟨ordinal_mem_succ_of_subset (hkO.mem ha) hm
          (fun _ hx => mem_binUnion.mpr (Or.inl hx)),
        ordinal_mem_succ_of_subset (hkO.mem hb) hm
          (fun _ hx => mem_binUnion.mpr (Or.inr hx))⟩
    have hkγd : k ∈ˢ canonicalSquareType d :=
      hGp ▸ canonicalGamma_mem_squareType hdO hpδ
    have hkd : CardinalLE k (prod d d) :=
      (cardinalLE_of_subset ((canonicalSquareType_ordinal hdO).subset_of_mem hkγd)).trans
        (ordinalSquare_equinumerous_type hdO).symm.cardinalLE
    have hdC := HasOrdinalCardinality.of_ordinal hdO
    let m := cardinalOf d hdC
    have hmC : IsCardinal m := cardinalOf_cardinal hdC
    have hmd : m ⊆ˢ d := cardinalOf_minimal hdC hdO (EquinumerousSets.refl d)
    have hmk' : m ∈ˢ k := ordinal_mem_of_subset_of_mem hmC.ordinal hdO hkO hmd hdk
    have hkm : CardinalLE k (prod m m) := hkd.trans
      (cardinalProduct_congr (cardinalOf_equinumerous hdC)
        (cardinalOf_equinumerous hdC)).cardinalLE
    by_cases hmω : m ∈ˢ (omega : V)
    · have he : EquinumerousSets (prod m m) (ordinalMul m m) :=
        ⟨ordinalProductMap m m, (ordinalProductMap_isomorphism hmC.ordinal hmC.ordinal).1⟩
      exact hk.not_cardinalLE_smaller (hω _ (ordinalMul_mem_omega hmω hmω))
        (hkm.trans he.cardinalLE)
    · have hωm : (omega : V) ⊆ˢ m := by
        rcases hmC.ordinal.trichotomy ordinal_omega with h | h | h
        · exact False.elim (hmω h)
        · exact h.symm ▸ Subset.refl (omega : V)
        · exact hmC.ordinal.subset_of_mem h
      have hfix := ih m hmk' hmC hωm
      have he : EquinumerousSets (prod m m) m := by
        have h := ordinalSquare_equinumerous_type hmC.ordinal
        rw [hfix] at h
        exact h
      exact hk.not_cardinalLE_smaller hmk' (hkm.trans he.cardinalLE)
  exact main k hk.ordinal hk hω

/-- **Source:** Jech, Chapter 3, Theorem 3.5, p.31.
**Statement:** The Cartesian square of every infinite cardinal is
equinumerous with that cardinal. **Proof:** Its canonical Gamma map has
that cardinal as its exact range by the square-type theorem.
**Formalization:** Exhibits a genuine internal bijection. -/
theorem infinite_cardinal_square {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) : EquinumerousSets (prod k k) k := by
  have h := ordinalSquare_equinumerous_type hk.ordinal
  rw [canonicalSquareType_infinite_cardinal hk hω] at h
  exact h

/-- **Source:** Jech, Chapter 3, countability of the canonical omega square,
p.31. **Statement:** The canonical order type of the omega square is omega.
**Proof:** Omega is an infinite cardinal and hence a fixed point of square
type. **Formalization:** Covers the first infinite instance separately. -/
theorem canonicalSquareType_omega : canonicalSquareType (omega : V) = omega :=
  canonicalSquareType_infinite_cardinal omega_isCardinal (Subset.refl _)

/-- **Source:** Jech, Chapter 3, Theorem 3.5 at the first infinite cardinal,
p.31. **Statement:** Omega squared is equinumerous with omega.
**Proof:** Specialize the internal infinite-square bijection.
**Formalization:** Supplies the countable-pairing result without using
external natural-number encodings as a cardinal shortcut. -/
theorem omega_square_equinumerous : EquinumerousSets (prod (omega : V) omega) omega :=
  infinite_cardinal_square omega_isCardinal (Subset.refl _)

/-!
## Equation (3.14): adding or multiplying infinite cardinals

If $\kappa$ and $\lambda$ are infinite cardinals, both their cardinal
sum and their cardinal product equal the larger cardinal:

$$\kappa+\lambda=\kappa\cdot\lambda=\max(\kappa,\lambda).$$

These are cardinal operations, counting tagged unions and Cartesian
products. They are distinct from the ordinal addition and multiplication
of Chapter 2. The statement is about explicit bijections of the carriers.

<details class="proof" markdown="1">
<summary>Proof</summary>

Assume $\kappa\leq\lambda$. The product embeds into
$\lambda\times\lambda$, which is equinumerous with $\lambda$ by
Theorem 3.5. Conversely, $x\mapsto(0,x)$ embeds $\lambda$ into the
product. Cantor–Bernstein gives equality of sizes.

For the sum, its tags zero and one both belong to $\lambda$. Regard
the tagged union as a subset of $\lambda\times\lambda$ and use the
same upper bound. The second tagged summand embeds $\lambda$ back.
The other ordering of the two cardinals follows by commutativity.

</details>
-/

/-- **Source:** Jech, Chapter 3, product bound underlying equation (3.14),
p.31. **Statement:** If two sets inject into an infinite cardinal, their
product also injects into it. **Proof:** Replace each source by the range
of its injection, include the product of ranges in the cardinal square,
and apply Theorem 3.5. **Formalization:** No well-ordering of either source
is chosen; all transported maps are internal graphs. -/
theorem cardinalProduct_le_infinite_cardinal {A B k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hA : CardinalLE A k) (hB : CardinalLE B k) :
    CardinalLE (prod A B) k := by
  obtain ⟨f, hf⟩ := hA
  obtain ⟨g, hg⟩ := hB
  have he := cardinalProduct_congr
    (show EquinumerousSets A (ran f) from ⟨f, hf.toRange⟩)
    (show EquinumerousSets B (ran g) from ⟨g, hg.toRange⟩)
  have hsub : prod (ran f) (ran g) ⊆ˢ prod k k := by
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    exact kpair_mem_prod.mpr ⟨hf.1.2.2 x hx, hg.1.2.2 y hy⟩
  exact he.cardinalLE.trans ((cardinalLE_of_subset hsub).trans
    (infinite_cardinal_square hk hω).cardinalLE)

/-- **Source:** Jech, Chapter 3, sum bound underlying equation (3.14),
p.31. **Statement:** If two sets inject into an infinite cardinal, their
disjoint sum also injects into it. **Proof:** Transport to injection ranges,
embed their tagged union in the cardinal square, and use its bijection
with the cardinal. **Formalization:** The distinct tags are internal zero
and one, both below every infinite cardinal. -/
theorem cardinalSum_le_infinite_cardinal {A B k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hA : CardinalLE A k) (hB : CardinalLE B k) :
    CardinalLE (cardinalSumCarrier A B) k := by
  obtain ⟨f, hf⟩ := hA
  obtain ⟨g, hg⟩ := hB
  have he := cardinalSum_congr
    (show EquinumerousSets A (ran f) from ⟨f, hf.toRange⟩)
    (show EquinumerousSets B (ran g) from ⟨g, hg.toRange⟩)
  have hsub : cardinalSumCarrier (ran f) (ran g) ⊆ˢ prod k k := by
    intro p hp
    rcases mem_cardinalSumCarrier.mp hp with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact kpair_mem_prod.mpr ⟨hω _ empty_mem_omega, hf.1.2.2 x hx⟩
    · exact kpair_mem_prod.mpr ⟨hω _ (vsucc_mem_omega empty_mem_omega), hg.1.2.2 y hy⟩
  exact he.cardinalLE.trans ((cardinalLE_of_subset hsub).trans
    (infinite_cardinal_square hk hω).cardinalLE)

private theorem infinite_sum_product_of_subset {k l : V}
    (hl : IsCardinal l) (hωk : (omega : V) ⊆ˢ k) (hωl : (omega : V) ⊆ˢ l)
    (hkl : k ⊆ˢ l) :
    EquinumerousSets (cardinalSumCarrier k l) l ∧ EquinumerousSets (prod k l) l := by
  have hle := cardinalLE_of_subset hkl
  constructor
  · apply cantor_bernstein (cardinalSum_le_infinite_cardinal hl hωl hle (CardinalLE.refl l))
    refine ⟨graph l sumRight, graph_isInjectionFrom ?_ ?_⟩
    · intro x hx
      exact sumRight_mem hx
    · intro x _ y _ he
      exact (kpair_inj he).2
  · apply cantor_bernstein (cardinalProduct_le_infinite_cardinal hl hωl hle (CardinalLE.refl l))
    refine ⟨graph l (fun x => kpair empty x), graph_isInjectionFrom ?_ ?_⟩
    · intro x hx
      exact kpair_mem_prod.mpr ⟨hωk _ empty_mem_omega, hx⟩
    · intro x _ y _ he
      exact (kpair_inj he).2

/-- **Source:** Jech, Chapter 3, equation (3.14), p.31.
**Statement:** The sum and product of two infinite cardinal ordinals are
both equinumerous with their maximum. **Proof:** The smaller-factor case
follows by injections into and from the larger cardinal; interchange the
factors in the other case. **Formalization:** Concludes two internal
bijections, preserving the distinction from ordinal arithmetic. -/
theorem infinite_cardinal_sum_product {k l : V} (hk : IsCardinal k) (hl : IsCardinal l)
    (hωk : (omega : V) ⊆ˢ k) (hωl : (omega : V) ⊆ˢ l) :
    EquinumerousSets (cardinalSumCarrier k l) (ordinalMax k l) ∧
      EquinumerousSets (prod k l) (ordinalMax k l) := by
  rcases hk.ordinal.subset_total hl.ordinal with hkl | hlk
  · rw [ordinalMax_eq_right hkl]
    exact infinite_sum_product_of_subset hl hωk hωl hkl
  · rw [ordinalMax_eq_left hlk]
    have h := infinite_sum_product_of_subset hk hωl hωk hlk
    exact ⟨(cardinalSum_comm k l).trans h.1, (cardinalProduct_comm k l).trans h.2⟩

/-- **Source:** Jech, Chapter 3, Theorem 3.5 in aleph notation, pp.30–31.
**Statement:** The square of each aleph is equinumerous with that aleph.
**Proof:** Aleph values are infinite cardinal ordinals; apply the canonical
square theorem. **Formalization:** This is the exact indexed source form. -/
theorem aleph_square {a : V} (ha : IsOrdinal a) :
    EquinumerousSets (prod (aleph a) (aleph a)) (aleph a) :=
  infinite_cardinal_square (aleph_cardinal ha) (omega_subset_aleph ha)

/-!
## Exercise 3.5: an ordinal exponential bound

**Statement.** Show that the canonical order type of
$\alpha\times\alpha$ is at most the **ordinal** power $\omega^\alpha$.
This power measures a well-ordered length; it is not the cardinal
function-space power introduced earlier in the chapter.

The canonical comparison groups pairs into shells according to their
maximum coordinate. The shell with maximum $m$ first lists $(a,m)$
for $a<m$, then lists $(m,b)$ for $b\leq m$. Its internal position can
therefore be represented by $a$ in the first part and $m+b$ in the
second. Putting the entire shell after $\omega^m$ gives an increasing
ordinal code:

$$C(a,b)=\omega^m+
\begin{cases}m+b,&a=m,\\ a,&a<m,\end{cases}
\qquad m=\max(a,b).$$

<details class="proof" markdown="1">
<summary>Solution</summary>

Each coordinate is at most $m\leq\omega^m<\omega^{m+1}$.
An omega power is closed under sums of smaller ordinals, so
$C(a,b)<\omega^{m+1}$. If $m<n$, then
$\omega^{m+1}\leq\omega^n\leq C(c,d)$ for a pair of maximum $n$.
Thus earlier shells have smaller codes. Within one shell, the displayed
position formula preserves the first-coordinate and second-coordinate
tie-breakers. Consequently the code strictly preserves the canonical
order.

For $a,b<\alpha$, we have $m+1\leq\alpha$, hence
$C(a,b)<\omega^\alpha$. The internal graph of this code is therefore
an increasing map of the canonical square into $\omega^\alpha$.
An increasing map of a well-order into an ordinal bounds its order type:
by induction, each ordinal position is at most the image of that position.
This gives $\gamma(\alpha)\leq\omega^\alpha$, including the empty
square at $\alpha=0$.

</details>
-/

private noncomputable def canonicalShellPosition (p : V) : V := by
  classical
  exact if pairFirst p = ordinalMax (pairFirst p) (pairSecond p) then
    ordinalAdd (ordinalMax (pairFirst p) (pairSecond p)) (pairSecond p)
    else pairFirst p

private theorem canonicalShellPosition_ordinal {p : V} (hp : IsOrdinalPair p) :
    IsOrdinal (canonicalShellPosition p) := by
  classical
  unfold canonicalShellPosition
  split
  · exact ordinal_add (ordinal_max hp.1 hp.2.1) hp.2.1
  · exact hp.1

/-- **Source:** Jech, Chapter 3, Exercise 3.5, p.34.
**Definition:** The exponential code of a pair places its shell after the
omega power of its maximum, then uses the within-shell ordinal position.
**Rationale:** The next omega power bounds the complete shell.
**Formalization:** All additions and powers here are ordinal operations. -/
noncomputable def canonicalExponentialCode (p : V) : V :=
  ordinalAdd (ordinalPower omega (ordinalMax (pairFirst p) (pairSecond p)))
    (canonicalShellPosition p)

private theorem canonicalExponentialCode_ordinal {p : V} (hp : IsOrdinalPair p) :
    IsOrdinal (canonicalExponentialCode p) :=
  ordinal_add (ordinal_power ordinal_omega (ordinal_max hp.1 hp.2.1))
    (canonicalShellPosition_ordinal hp)

private theorem canonicalExponentialCode_lower {p : V} (hp : IsOrdinalPair p) :
    ordinalPower omega (ordinalMax (pairFirst p) (pairSecond p)) ⊆ˢ
      canonicalExponentialCode p :=
  ordinalAdd_left_subset (ordinal_power ordinal_omega (ordinal_max hp.1 hp.2.1))
    (canonicalShellPosition_ordinal hp)

private theorem canonicalExponentialCode_bound {p : V} (hp : IsOrdinalPair p) :
    canonicalExponentialCode p ∈ˢ
      ordinalPower omega (vsucc (ordinalMax (pairFirst p) (pairSecond p))) := by
  classical
  let m := ordinalMax (pairFirst p) (pairSecond p)
  have hm : IsOrdinal m := ordinal_max hp.1 hp.2.1
  have hstep := omegaPower_normal.strict hm hm.succ (self_mem_vsucc m)
  have hmP : m ∈ˢ ordinalPower omega (vsucc m) :=
    ordinal_mem_of_subset_of_mem hm (ordinal_power ordinal_omega hm)
      (ordinal_power ordinal_omega hm.succ) (omegaPower_extensive hm) hstep
  have hcoords := (ordinalMax_mem_iff hp.1 hp.2.1
    (ordinal_power ordinal_omega hm.succ)).mp hmP
  have hs : canonicalShellPosition p ∈ˢ ordinalPower omega (vsucc m) := by
    unfold canonicalShellPosition
    split
    · exact omegaPower_add_closed hm.succ hmP hcoords.2
    · exact hcoords.1
  exact omegaPower_add_closed hm.succ hstep hs

private theorem canonicalShellPosition_strict {p q : V} (hp : IsOrdinalPair p)
    (hq : IsOrdinalPair q)
    (hm : ordinalMax (pairFirst p) (pairSecond p) =
      ordinalMax (pairFirst q) (pairSecond q))
    (hlex : pairFirst p ∈ˢ pairFirst q ∨
      (pairFirst p = pairFirst q ∧ pairSecond p ∈ˢ pairSecond q)) :
    canonicalShellPosition p ∈ˢ canonicalShellPosition q := by
  classical
  let m := ordinalMax (pairFirst q) (pairSecond q)
  have hmO : IsOrdinal m := ordinal_max hq.1 hq.2.1
  have hc : pairFirst q ⊆ˢ m := fun _ hx => mem_binUnion.mpr (Or.inl hx)
  rcases hlex with hac | ⟨hac, hbd⟩
  · have hpne : pairFirst p ≠ ordinalMax (pairFirst p) (pairSecond p) := by
      intro he
      have h : m ∈ˢ pairFirst q := by
        change ordinalMax (pairFirst q) (pairSecond q) ∈ˢ pairFirst q
        rw [← hm, ← he]
        exact hac
      exact hmO.not_mem_self (hc m h)
    unfold canonicalShellPosition
    rw [ite_eq_right hpne]
    split
    · rename_i hqeq
      apply ordinalAdd_left_subset hmO hq.2.1
      change pairFirst p ∈ˢ ordinalMax (pairFirst q) (pairSecond q)
      rw [← hqeq]
      exact hac
    · exact hac
  · by_cases hqeq : pairFirst q = m
    · have hpeq : pairFirst p = ordinalMax (pairFirst p) (pairSecond p) :=
        hac.trans (hqeq.trans hm.symm)
      unfold canonicalShellPosition
      rw [ite_eq_left hpeq, ite_eq_left hqeq, hm]
      exact ordinalAdd_strictMono hmO hq.2.1 hbd
    · have hpne : pairFirst p ≠ ordinalMax (pairFirst p) (pairSecond p) :=
        fun h => hqeq (hac.symm.trans (h.trans hm))
      have hpsecond : ordinalMax (pairFirst p) (pairSecond p) = pairSecond p :=
        (ordinalMax_eq_either hp.1 hp.2.1).resolve_left (fun he => hpne he.symm)
      have hqsecond : ordinalMax (pairFirst q) (pairSecond q) = pairSecond q :=
        (ordinalMax_eq_either hq.1 hq.2.1).resolve_left (fun he => hqeq he.symm)
      have he : pairSecond p = pairSecond q := hpsecond.symm.trans (hm.trans hqsecond)
      rw [he] at hbd
      exact False.elim (hq.2.1.not_mem_self hbd)

private theorem canonicalExponentialCode_strict {p q : V} (hp : IsOrdinalPair p)
    (hq : IsOrdinalPair q) (hpq : CanonicalPairOrder p q) :
    canonicalExponentialCode p ∈ˢ canonicalExponentialCode q := by
  have hmP := ordinal_max hp.1 hp.2.1
  have hmQ := ordinal_max hq.1 hq.2.1
  rcases hpq with hmax | ⟨he, hlex⟩
  · have hsub := omegaPower_normal.monotone hmP.succ hmQ
      (hmQ.succ_subset_iff.mpr hmax)
    exact canonicalExponentialCode_lower hq _
      (hsub _ (canonicalExponentialCode_bound hp))
  · unfold canonicalExponentialCode
    rw [he]
    exact ordinalAdd_strictMono (ordinal_power ordinal_omega hmQ)
      (canonicalShellPosition_ordinal hq) (canonicalShellPosition_strict hp hq he hlex)

/-- **Source:** Jech, Chapter 3, Exercise 3.5, p.34, order-type comparison
used in its solution. **Statement:** An increasing assignment from a
well-ordered set into an ordinal bounds its order type by that ordinal.
**Proof:** Transfer the assignment to the source's ordinal type and induct
to show every position is at most its assigned value.
**Formalization:** The proved internal order-type graph supplies the transfer;
the assignment has an internal Replacement graph on its source carrier. -/
theorem orderType_le_of_increasing_assignment {r : V → V → Prop} {A B : V}
    (hA : IsWellOrderOn r A) (hB : IsOrdinal B) (F : V → V)
    (hm : ∀ x, x ∈ˢ A → F x ∈ˢ B)
    (hs : ∀ x, x ∈ˢ A → ∀ y, y ∈ˢ A → r x y → F x ∈ˢ F y) :
    orderType r A ⊆ˢ B := by
  let S := orderType r A
  have hS : IsOrdinal S := orderType_isOrdinal hA
  have hi := (orderTypeMap_isomorphism hA).inverse
  let G := fun t => F (value (Jech.Chapter01.inverse (orderTypeMap r A)) t)
  have hG : ∀ t, t ∈ˢ S → G t ∈ˢ B :=
    fun t ht => hm _ (function_value_mem hi.1.1 ht)
  have hGs : ∀ t, t ∈ˢ S → ∀ u, u ∈ˢ S → t ∈ˢ u → G t ∈ˢ G u := by
    intro t ht u hu htu
    exact hs _ (function_value_mem hi.1.1 ht) _ (function_value_mem hi.1.1 hu)
      ((hi.2 t ht u hu).mp htu)
  have hpos : ∀ t : V, IsOrdinal t → t ∈ˢ S → t ⊆ˢ G t := by
    apply ordinal_induction
    intro t ht ih htS x hxt
    have hxS := hS.transitive t x htS hxt
    exact ordinal_mem_of_subset_of_mem (ht.mem hxt) (hB.mem (hG x hxS))
      (hB.mem (hG t htS)) (ih x hxt hxS) (hGs x hxS t htS hxt)
  intro t ht
  exact ordinal_mem_of_subset_of_mem (hS.mem ht) (hB.mem (hG t ht)) hB
    (hpos t (hS.mem ht) ht) (hG t ht)

/-- **Source:** Jech, Chapter 3, Exercise 3.5, p.34.
**Statement:** The graph of the exponential code on an ordinal square
is an increasing map into the ordinal omega power of its side.
**Proof:** Codes preserve the shell order, and each code lies below the
omega power at one plus its maximum coordinate.
**Formalization:** Exhibits the internal graph behind the order-type bound. -/
theorem canonicalExponentialMap_orderPreserving {A : V} (hA : IsOrdinal A) :
    OrderPreserving CanonicalPairOrder (fun x y : V => x ∈ˢ y)
      (prod A A) (ordinalPower omega A) (graph (prod A A) canonicalExponentialCode) := by
  refine ⟨graph_isFunctionFrom ?_, ?_⟩
  · intro p hpA
    have hp := ordinalPair_of_mem_square hA hpA
    obtain ⟨a, ha, b, hb, he⟩ := mem_prod.mp hpA
    have hm : ordinalMax (pairFirst p) (pairSecond p) ∈ˢ A := by
      rw [he, pairFirst_kpair, pairSecond_kpair]
      exact (ordinalMax_mem_iff (hA.mem ha) (hA.mem hb) hA).mpr ⟨ha, hb⟩
    exact omegaPower_normal.monotone (ordinal_max hp.1 hp.2.1).succ hA
      (hA.succ_subset_iff.mpr hm) _ (canonicalExponentialCode_bound hp)
  · intro p hp q hq hpq
    rw [value_graph_on _ _ hp, value_graph_on _ _ hq]
    exact canonicalExponentialCode_strict (ordinalPair_of_mem_square hA hp)
      (ordinalPair_of_mem_square hA hq) hpq

/-- **Source:** Jech, Chapter 3, Exercise 3.5, p.34.
**Statement:** The canonical order type of an ordinal square is at most
the ordinal power omega to that ordinal.
**Proof:** The increasing exponential-code graph places the square inside
that ordinal; transfinite induction bounds each source position by its image.
**Formalization:** This is ordinal inclusion, with ordinal exponentiation,
not a comparison of cardinal function-space powers. -/
theorem canonicalSquareType_le_omegaPower {A : V} (hA : IsOrdinal A) :
    canonicalSquareType A ⊆ˢ ordinalPower omega A := by
  have h := canonicalExponentialMap_orderPreserving hA
  apply orderType_le_of_increasing_assignment (canonicalPairOrder_square hA)
    (ordinal_power ordinal_omega hA) (value (graph (prod A A) canonicalExponentialCode))
  · exact fun x hx => function_value_mem h.1 hx
  · exact h.2

end Jech.Chapter03
