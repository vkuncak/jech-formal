import Jech.Chapter02.OrderTypes
import Jech.Chapter02.Arithmetic

/-!
# Adding ordered blocks and repeating them

The recursive definitions of ordinal addition and multiplication describe
how their values grow. There is also a geometric description: put one
ordered block after another, or arrange a family of equal blocks in an
ordered sequence. These descriptions apply to arbitrary linear orders,
although their ordinal order types are available when the orders are
well-orders.

**Definition 2.22.** For disjoint linearly ordered sets $A$ and $B$, their
sum has carrier $A\cup B$. It retains each original order and puts every
member of $A$ before every member of $B$.

Disjointness prevents one object from being asked to occupy two different
positions. When the carriers overlap, first replace them by disjoint
copies, using the pairs $(0,a)$ and $(1,b)$. The tags distinguish which
block a position belongs to; they have no effect on its order inside that
block. We prove that forgetting the tags recovers Definition 2.22 whenever
the original carriers already are disjoint.

**Definition 2.23.** The ordered product has carrier $A\times B$. Compare
the second coordinates first, and compare first coordinates only when the
second coordinates agree:

$$ (a_1,b_1)<(a_2,b_2)
   \quad\Longleftrightarrow\quad
   b_1<_B b_2\ \text{or}\ (b_1=b_2\ \text{and}\ a_1<_A a_2). $$

Thus each fixed $b\in B$ determines a copy of $A$, and these copies occur
in the order of $B$. This convention explains the order of the factors in
ordinal multiplication: $\alpha\cdot\beta$ consists of $\beta$ successive
copies of $\alpha$.
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def pairCommonMembers (p : V) : V :=
  sep (sUnion p) (fun x => ∀ s, s ∈ˢ p → x ∈ˢ s)

private theorem sUnion_kpair_coordinates (a b : V) : sUnion (kpair a b) = upair a b := by
  apply ext
  intro x
  constructor
  · intro h
    obtain ⟨s, hs, hx⟩ := mem_sUnion.mp h
    rcases mem_upair.mp hs with he | he
    · rw [he] at hx
      exact mem_upair.mpr (Or.inl (mem_sing.mp hx))
    · exact he ▸ hx
  · intro h
    exact mem_sUnion.mpr ⟨upair a b, mem_upair.mpr (Or.inr rfl), h⟩

private theorem pairCommonMembers_kpair (a b : V) : pairCommonMembers (kpair a b) = sing a := by
  apply ext
  intro x
  constructor
  · intro h
    exact (mem_sep.mp h).2 (sing a) (mem_upair.mpr (Or.inl rfl))
  · intro h
    obtain rfl := mem_sing.mp h
    apply mem_sep.mpr
    refine ⟨?_, ?_⟩
    · rw [sUnion_kpair_coordinates]
      exact mem_upair.mpr (Or.inl rfl)
    · intro s hs
      rcases mem_upair.mp hs with rfl | rfl
      · exact mem_sing.mpr rfl
      · exact mem_upair.mpr (Or.inl rfl)

private theorem pairNoncommon_of_eq (a : V) : diff (upair a a) (sing a) = empty := by
  apply eq_empty
  intro x hx
  exact (mem_diff.mp hx).2 (mem_sing.mpr ((mem_upair.mp (mem_diff.mp hx).1).elim id id))

private theorem pairNoncommon_of_ne {a b : V} (h : a ≠ b) : diff (upair a b) (sing a) = sing b := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hx, hxa⟩ := mem_diff.mp hx
    exact mem_sing.mpr ((mem_upair.mp hx).resolve_left (fun he => hxa (mem_sing.mpr he)))
  · intro hx
    obtain rfl := mem_sing.mp hx
    exact mem_diff.mpr ⟨mem_upair.mpr (Or.inr rfl), fun hx => h (mem_sing.mp hx).symm⟩

/-- **Source:** Jech, Chapter 1, ordered-pair encoding, and Chapter 2,
Definitions 2.22–2.23, pp. 23–24.
**Definition:** The first coordinate is the union of the common members of a pair's two sets.
The second is the same coordinate when there are no other members, or the union of
those other members otherwise. An input that is not a pair has two empty coordinates.
**Rationale:** In a Kuratowski pair the common member is the first coordinate,
and the only other possible member is the second coordinate.
**Formalization:** Both coordinates are computed by bounded Separation and Union. -/
noncomputable def pairCoordinates (p : V) : V × V := by
  classical
  let u := sUnion p
  let c := pairCommonMembers p
  let d := diff u c
  exact if ∃ a, a ∈ˢ u ∧ ∃ b, b ∈ˢ u ∧ p = kpair a b then
    (sUnion c, if d = empty then sUnion c else sUnion d)
  else (empty, empty)

/-- **Source:** Jech, Chapter 1, ordered-pair encoding; Chapter 2,
Definitions 2.22–2.23.
**Statement:** Decoding an ordered pair recovers its two coordinates.
**Proof:** The common members form the singleton of the first coordinate.
The difference is empty when both coordinates agree and the singleton of the second otherwise.
**Formalization:** The equal-coordinate case uses the same set operations. -/
theorem pairCoordinates_kpair (a b : V) : pairCoordinates (kpair a b) = (a, b) := by
  classical
  have ha : a ∈ˢ sUnion (kpair a b) := by rw [sUnion_kpair_coordinates]; exact mem_upair.mpr (Or.inl rfl)
  have hb : b ∈ˢ sUnion (kpair a b) := by rw [sUnion_kpair_coordinates]; exact mem_upair.mpr (Or.inr rfl)
  unfold pairCoordinates
  rw [ite_eq_left ⟨a, ha, b, hb, rfl⟩, pairCommonMembers_kpair, sUnion_kpair_coordinates, sUnion_sing]
  by_cases h : a = b
  · subst b
    rw [pairNoncommon_of_eq, ite_eq_left rfl]
  · rw [pairNoncommon_of_ne h, ite_eq_right (ne_empty_of_mem (mem_sing.mpr rfl)), sUnion_sing]

/-- **Source:** Jech, Chapter 1, ordered-pair encoding; Chapter 2,
Definitions 2.22–2.23.
**Statement:** A set with no pair representation has two empty coordinates.
**Proof:** The bounded pair test fails in the coordinate definition.
**Formalization:** This retains the total coordinate convention for malformed inputs. -/
theorem pairCoordinates_of_not_pair {p : V} (hp : ¬ ∃ a b, p = kpair a b) :
    pairCoordinates p = (empty, empty) := by
  classical
  unfold pairCoordinates
  rw [ite_eq_right (fun ⟨a, _, b, _, h⟩ => hp ⟨a, b, h⟩)]

/-- **Source:** Jech, Chapter 2, Definitions 2.22–2.23, coordinate notation.
**Definition:** The first coordinate of a set-coded pair.
**Rationale:** Provides a total assignment for internal graph construction.
**Formalization:** Its meaningful laws are stated on ordered pairs. -/
noncomputable def pairFirst (p : V) : V := (pairCoordinates p).1

/-- **Source:** Jech, Chapter 2, Definitions 2.22–2.23, coordinate notation.
**Definition:** The second coordinate of a set-coded pair.
**Rationale:** Product order compares this coordinate first.
**Formalization:** Its meaningful laws are stated on ordered pairs. -/
noncomputable def pairSecond (p : V) : V := (pairCoordinates p).2

/-- **Source:** Jech, Chapter 2, Definitions 2.22–2.23.
**Statement:** The first coordinate of `(a,b)` is `a`.
**Proof:** Project the pair-decoding equality.
**Formalization:** A set-coded coordinate law. -/
theorem pairFirst_kpair (a b : V) : pairFirst (kpair a b) = a :=
  congrArg Prod.fst (pairCoordinates_kpair a b)

/-- **Source:** Jech, Chapter 2, Definitions 2.22–2.23.
**Statement:** The second coordinate of `(a,b)` is `b`.
**Proof:** Project the pair-decoding equality.
**Formalization:** A set-coded coordinate law. -/
theorem pairSecond_kpair (a b : V) : pairSecond (kpair a b) = b :=
  congrArg Prod.snd (pairCoordinates_kpair a b)

/-!
## Changing the names of positions

Before constructing the geometric orders, we record two general facts
about isomorphisms. Renaming positions preserves both linear ordering and
well-ordering. Also, an increasing surjection from a linear order to a
strictly ordered set is automatically an isomorphism: two distinct source
positions are comparable, so they cannot have equal images.

<details class="proof" markdown="1">
<summary>Proof of the transport facts</summary>

Transfer comparisons through the inverse bijection. Irreflexivity,
transitivity, and trichotomy then follow from the corresponding source
laws. For a nonempty subset of the target, take its inverse image in the
source and choose its least member. Its image is least in the original
subset.

For the increasing-surjection statement, trichotomy shows injectivity:
equal images of distinct comparable elements would contradict strictness.
The same argument shows reflection of order, because the reverse source
comparison would force the reverse target comparison. Replacement turns
the described assignment into the internal graph used as the isomorphism.

</details>
-/

/-- **Source:** Jech, Chapter 2, order isomorphisms and Definitions 2.22–2.23,
pp. 18, 23–24, transport of order structure.
**Statement:** The target of an isomorphism from a linear order is a linear order.
**Proof:** Transfer the three order laws through the inverse graph.
**Formalization:** Only comparisons within the two carriers are used. -/
theorem IsOrderIsomorphism.linearOrder_target {r s : V → V → Prop} {A B f : V}
    (hf : IsOrderIsomorphism r s A B f) (hA : IsLinearOrderOn r A) :
    IsLinearOrderOn s B := by
  have hi := hf.inverse
  refine { irrefl := ?_, trans := ?_, trichotomy := ?_ }
  · intro x hx hxx
    exact hA.irrefl (function_value_mem hi.1.1 hx) ((hi.2 x hx x hx).mp hxx)
  · intro x y z hx hy hz hxy hyz
    apply (hi.2 x hx z hz).mpr
    exact hA.trans (function_value_mem hi.1.1 hx) (function_value_mem hi.1.1 hy)
      (function_value_mem hi.1.1 hz) ((hi.2 x hx y hy).mp hxy) ((hi.2 y hy z hz).mp hyz)
  · intro x y hx hy
    rcases hA.trichotomy (function_value_mem hi.1.1 hx)
      (function_value_mem hi.1.1 hy) with hxy | he | hyx
    · exact Or.inl ((hi.2 x hx y hy).mpr hxy)
    · exact Or.inr (Or.inl (bijection_value_injective hi.1 hx hy he))
    · exact Or.inr (Or.inr ((hi.2 y hy x hx).mpr hyx))

/-- **Source:** Jech, Chapter 2, order isomorphisms and geometric orders,
pp. 18, 23–24.
**Statement:** The target of an isomorphism from a well-order is well-ordered.
**Proof:** Pull a nonempty subset back to the source, choose its least
member, and map it forward.
**Formalization:** The inverse image is a Separation subset of the source. -/
theorem IsOrderIsomorphism.wellOrder_target {r s : V → V → Prop} {A B f : V}
    (hf : IsOrderIsomorphism r s A B f) (hA : IsWellOrderOn r A) :
    IsWellOrderOn s B := by
  refine { toLinearOrderOn := hf.linearOrder_target hA.toLinearOrderOn, least := ?_ }
  intro X hX hne
  obtain ⟨x, hx⟩ := hne
  have hinv := hf.inverse
  have hxi := function_value_mem hinv.1.1 (hX x hx)
  have hxe := bijection_value_inverse hf.1 (hX x hx)
  obtain ⟨m, hmA, hmX, hmin⟩ := hA.least_of_predicate
    (fun a => value f a ∈ˢ X)
    ⟨value (Jech.Chapter01.inverse f) x, hxi, hxe.symm ▸ hx⟩
  refine ⟨value f m, hmX, ?_⟩
  intro y hy
  have hyi := function_value_mem hinv.1.1 (hX y hy)
  have hye := bijection_value_inverse hf.1 (hX y hy)
  rcases hmin (value (Jech.Chapter01.inverse f) y) hyi (hye.symm ▸ hy) with he | hmy
  · exact Or.inl (hye.symm.trans (congrArg (value f) he))
  · apply Or.inr
    have h := (hf.2 m hmA (value (Jech.Chapter01.inverse f) y) hyi).mp hmy
    rwa [hye] at h

/-- **Source:** Jech, Chapter 2, isomorphisms of linear orders, used in the
geometric interpretation of Lemma 2.24, p. 24.
**Statement:** An increasing surjection from a linear order to a strict order
has an internal order-isomorphism graph.
**Proof:** Trichotomy proves injectivity and order reflection; the graph
bridge packages the mapping and surjectivity facts.
**Formalization:** The assignment is replaced by its graph in `V`. -/
theorem graph_isomorphism_of_increasing_surjective {r s : V → V → Prop} {A B : V}
    (hA : IsLinearOrderOn r A) (hB : IsStrictOrderOn s B) (F : V → V)
    (hm : ∀ x, x ∈ˢ A → F x ∈ˢ B)
    (hp : ∀ x, x ∈ˢ A → ∀ y, y ∈ˢ A → r x y → s (F x) (F y))
    (hs : ∀ y, y ∈ˢ B → ∃ x, x ∈ˢ A ∧ F x = y) :
    IsOrderIsomorphism r s A B (graph A F) := by
  have hi : ∀ x y, x ∈ˢ A → y ∈ˢ A → F x = F y → x = y := by
    intro x y hx hy he
    rcases hA.trichotomy hx hy with hxy | hxy | hyx
    · have h := hp x hx y hy hxy
      rw [he] at h
      exact (hB.irrefl (hm y hy) h).elim
    · exact hxy
    · have h := hp y hy x hx hyx
      rw [he] at h
      exact (hB.irrefl (hm y hy) h).elim
  refine ⟨graph_isBijectionFrom hm hi hs, ?_⟩
  intro x hx y hy
  have hvx := value_eq_of_pair (graph_isFunction A F) (kpair_mem_graph.mpr ⟨hx, rfl⟩)
  have hvy := value_eq_of_pair (graph_isFunction A F) (kpair_mem_graph.mpr ⟨hy, rfl⟩)
  rw [hvx, hvy]
  constructor
  · exact hp x hx y hy
  · intro hxy
    rcases hA.trichotomy hx hy with h | he | h
    · exact h
    · subst y
      exact (hB.irrefl (hm x hx) hxy).elim
    · exact (hB.asymm (hm x hx) (hm y hy) hxy (hp y hy x hx h)).elim

/-!
## The sum of disjoint orders

The sum relation has three kinds of comparison: both positions in the
first block, both in the second, or a position in the first followed by a
position in the second. There is no comparison that sends a second-block
position backwards into the first block.

**Proposition.** The sum of disjoint linear orders is a linear order. If
both summands are well-ordered, their sum is well-ordered.

<details class="proof" markdown="1">
<summary>Proof</summary>

Within a block the strict-order laws are inherited. Across blocks every
comparison points in the same direction, so transitivity is preserved and
two distinct positions remain comparable. Disjointness excludes a position
from belonging to both blocks.

Given a nonempty subset of the sum, first ask whether it meets $A$. If so,
its least member in $A$ is least in the whole subset, because all members
of $B$ occur later. If it does not meet $A$, it is a nonempty subset of
$B$, whose well-order supplies its least member.

</details>
-/

/-- **Source:** Jech, Chapter 2, Definition 2.22, p. 23.
**Definition:** The sum relation retains both internal orders and puts the
first carrier entirely before the second.
**Rationale:** The three disjuncts are exactly the three cases in the book.
**Formalization:** The carrier is `binUnion A B`; disjointness is a separate
hypothesis on the order theorems. -/
def DisjointSumOrder (r s : V → V → Prop) (A B x y : V) : Prop :=
  (x ∈ˢ A ∧ y ∈ˢ A ∧ r x y) ∨
  (x ∈ˢ B ∧ y ∈ˢ B ∧ s x y) ∨
  (x ∈ˢ A ∧ y ∈ˢ B)

/-- **Source:** Jech, Chapter 2, Definition 2.22, p. 23, order verification.
**Statement:** The sum of disjoint linear orders is a linear order.
**Proof:** Check the block cases; disjointness excludes all changes from
the second block back to the first.
**Formalization:** Proves the order laws on precisely the union carrier. -/
theorem disjointSum_linearOrder {r s : V → V → Prop} {A B : V}
    (hd : DisjointSets A B) (hA : IsLinearOrderOn r A) (hB : IsLinearOrderOn s B) :
    IsLinearOrderOn (DisjointSumOrder r s A B) (binUnion A B) := by
  refine { irrefl := ?_, trans := ?_, trichotomy := ?_ }
  · intro x _ hxx
    rcases hxx with ⟨hx, _, hxx⟩ | ⟨hx, _, hxx⟩ | ⟨hxA, hxB⟩
    · exact hA.irrefl hx hxx
    · exact hB.irrefl hx hxx
    · exact hd x hxA hxB
  · intro x y z _ _ _ hxy hyz
    rcases hxy with ⟨hxA, hyA, hxy⟩ | ⟨hxB, hyB, hxy⟩ | ⟨hxA, hyB⟩
    · rcases hyz with ⟨_, hzA, hyz⟩ | ⟨hyB, _, _⟩ | ⟨_, hzB⟩
      · exact Or.inl ⟨hxA, hzA, hA.trans hxA hyA hzA hxy hyz⟩
      · exact (hd y hyA hyB).elim
      · exact Or.inr (Or.inr ⟨hxA, hzB⟩)
    · rcases hyz with ⟨hyA, _, _⟩ | ⟨_, hzB, hyz⟩ | ⟨hyA, _⟩
      · exact (hd y hyA hyB).elim
      · exact Or.inr (Or.inl ⟨hxB, hzB, hB.trans hxB hyB hzB hxy hyz⟩)
      · exact (hd y hyA hyB).elim
    · rcases hyz with ⟨hyA, _, _⟩ | ⟨_, hzB, _⟩ | ⟨hyA, _⟩
      · exact (hd y hyA hyB).elim
      · exact Or.inr (Or.inr ⟨hxA, hzB⟩)
      · exact (hd y hyA hyB).elim
  · intro x y hx hy
    rcases mem_binUnion.mp hx with hxA | hxB
    · rcases mem_binUnion.mp hy with hyA | hyB
      · rcases hA.trichotomy hxA hyA with h | he | h
        · exact Or.inl (Or.inl ⟨hxA, hyA, h⟩)
        · exact Or.inr (Or.inl he)
        · exact Or.inr (Or.inr (Or.inl ⟨hyA, hxA, h⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨hxA, hyB⟩))
    · rcases mem_binUnion.mp hy with hyA | hyB
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hyA, hxB⟩)))
      · rcases hB.trichotomy hxB hyB with h | he | h
        · exact Or.inl (Or.inr (Or.inl ⟨hxB, hyB, h⟩))
        · exact Or.inr (Or.inl he)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hyB, hxB, h⟩)))

/-- **Source:** Jech, Chapter 2, Definitions 2.22 and Lemma 2.24, pp. 23–24.
**Statement:** The sum of disjoint well-orders is a well-order.
**Proof:** A nonempty subset has its least member in the first block it meets.
**Formalization:** Least members are selected from Separation predicates
within the original carriers. -/
theorem disjointSum_wellOrder {r s : V → V → Prop} {A B : V}
    (hd : DisjointSets A B) (hA : IsWellOrderOn r A) (hB : IsWellOrderOn s B) :
    IsWellOrderOn (DisjointSumOrder r s A B) (binUnion A B) := by
  classical
  refine {
    toLinearOrderOn := disjointSum_linearOrder hd hA.toLinearOrderOn hB.toLinearOrderOn
    least := ?_ }
  intro X hX hne
  by_cases hleft : ∃ x, x ∈ˢ A ∧ x ∈ˢ X
  · obtain ⟨m, hmA, hmX, hmin⟩ := hA.least_of_predicate (fun x => x ∈ˢ X) hleft
    refine ⟨m, hmX, ?_⟩
    intro x hx
    rcases mem_binUnion.mp (hX x hx) with hxA | hxB
    · rcases hmin x hxA hx with he | hmx
      · exact Or.inl he
      · exact Or.inr (Or.inl ⟨hmA, hxA, hmx⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hmA, hxB⟩))
  · have hall : ∀ x, x ∈ˢ X → x ∈ˢ B := by
      intro x hx
      rcases mem_binUnion.mp (hX x hx) with hxA | hxB
      · exact (hleft ⟨x, hxA, hx⟩).elim
      · exact hxB
    obtain ⟨x, hx⟩ := hne
    obtain ⟨m, hmB, hmX, hmin⟩ := hB.least_of_predicate
      (fun y => y ∈ˢ X) ⟨x, hall x hx, hx⟩
    refine ⟨m, hmX, ?_⟩
    intro y hy
    rcases hmin y (hall y hy) hy with he | hmy
    · exact Or.inl he
    · exact Or.inr (Or.inr (Or.inl ⟨hmB, hall y hy, hmy⟩))

/-!
## The reverse lexicographic product

In the product, the second coordinate chooses a block and the first
coordinate chooses a position within it. To find the least member of a
nonempty subset, first find the least second coordinate occurring in that
subset. Then, within that block, find the least first coordinate occurring
there. This two-stage minimization is the well-order argument.

<details class="proof" markdown="1">
<summary>Proof of the product order laws</summary>

Irreflexivity follows from irreflexivity in each coordinate. In a chain
of two comparisons, a strict increase of the second coordinate persists;
when all second coordinates agree, use transitivity of the first-coordinate
order. Trichotomy similarly compares second coordinates first and then
first coordinates if necessary.

For a nonempty subset $X\subseteq A\times B$, minimize among those
$b\in B$ for which some $(a,b)$ lies in $X$. At the resulting $b_0$,
minimize among those $a\in A$ for which $(a,b_0)\in X$. The pair
$(a_0,b_0)$ precedes every other member: either its second coordinate is
smaller, or the second coordinates agree and its first coordinate is
smaller. Equal coordinates give the same pair.

</details>
-/

/-- **Source:** Jech, Chapter 2, Definition 2.23, p. 24.
**Definition:** Compare second coordinates first, then first coordinates
within a common second-coordinate block.
**Rationale:** The product consists of copies of the first factor indexed
by the second. **Formalization:** The order is used on `prod A B`. -/
def ReverseLexOrder (r s : V → V → Prop) (p q : V) : Prop :=
  s (pairSecond p) (pairSecond q) ∨
    (pairSecond p = pairSecond q ∧ r (pairFirst p) (pairFirst q))

/-- **Source:** Jech, Chapter 2, Definition 2.23, p. 24.
**Statement:** On explicit ordered pairs, the product comparison is exactly
the printed reverse lexicographic rule.
**Proof:** Decode the two pairs.
**Formalization:** Confirms the orientation of the two coordinates. -/
theorem reverseLex_kpair (r s : V → V → Prop) (a b c d : V) :
    ReverseLexOrder r s (kpair a b) (kpair c d) ↔ s b d ∨ (b = d ∧ r a c) := by
  simp only [ReverseLexOrder, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 2, Definition 2.23, p. 24, order verification.
**Statement:** The reverse lexicographic product of two linear orders is linear.
**Proof:** Compare second coordinates first; when equal, use the first order.
**Formalization:** Product membership supplies both coordinate hypotheses. -/
theorem reverseLex_linearOrder {r s : V → V → Prop} {A B : V}
    (hA : IsLinearOrderOn r A) (hB : IsLinearOrderOn s B) :
    IsLinearOrderOn (ReverseLexOrder r s) (prod A B) := by
  refine { irrefl := ?_, trans := ?_, trichotomy := ?_ }
  · intro p hp hpp
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hp
    rcases (reverseLex_kpair r s a b a b).mp hpp with h | ⟨_, h⟩
    · exact hB.irrefl hb h
    · exact hA.irrefl ha h
  · intro p q t hp hq ht hpq hqt
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hp
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_prod.mp hq
    obtain ⟨e, he, f, hf, rfl⟩ := mem_prod.mp ht
    rw [reverseLex_kpair] at hpq hqt ⊢
    rcases hpq with hbd | ⟨hbd, hac⟩
    · rcases hqt with hdf | ⟨hdf, _⟩
      · exact Or.inl (hB.trans hb hd hf hbd hdf)
      · exact Or.inl (hdf ▸ hbd)
    · rcases hqt with hdf | ⟨hdf, hce⟩
      · exact Or.inl (hbd.symm ▸ hdf)
      · exact Or.inr ⟨hbd.trans hdf, hA.trans ha hc he hac hce⟩
  · intro p q hp hq
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hp
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_prod.mp hq
    rcases hB.trichotomy hb hd with hbd | hbd | hdb
    · exact Or.inl ((reverseLex_kpair r s a b c d).mpr (Or.inl hbd))
    · rcases hA.trichotomy ha hc with hac | hac | hca
      · exact Or.inl ((reverseLex_kpair r s a b c d).mpr (Or.inr ⟨hbd, hac⟩))
      · subst c
        subst d
        exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr
          ((reverseLex_kpair r s c d a b).mpr (Or.inr ⟨hbd.symm, hca⟩)))
    · exact Or.inr (Or.inr ((reverseLex_kpair r s c d a b).mpr (Or.inl hdb)))

/-- **Source:** Jech, Chapter 2, Definition 2.23 and Lemma 2.24, p. 24.
**Statement:** The reverse lexicographic product of well-orders is well-ordered.
**Proof:** Minimize the second coordinate present in a subset and then the
first coordinate present in that block.
**Formalization:** Both minimizations use predicates bounded by the original
factor sets, and the least point is an internal ordered pair. -/
theorem reverseLex_wellOrder {r s : V → V → Prop} {A B : V}
    (hA : IsWellOrderOn r A) (hB : IsWellOrderOn s B) :
    IsWellOrderOn (ReverseLexOrder r s) (prod A B) := by
  refine {
    toLinearOrderOn := reverseLex_linearOrder hA.toLinearOrderOn hB.toLinearOrderOn
    least := ?_ }
  intro X hX hne
  obtain ⟨p, hp⟩ := hne
  obtain ⟨a, ha, b, hb, he⟩ := mem_prod.mp (hX p hp)
  have hab : kpair a b ∈ˢ X := he ▸ hp
  obtain ⟨b₀, hb₀, hblock, hbmin⟩ := hB.least_of_predicate
    (fun y => ∃ x, x ∈ˢ A ∧ kpair x y ∈ˢ X) ⟨b, hb, a, ha, hab⟩
  obtain ⟨a₀, ha₀, hp₀, hamin⟩ := hA.least_of_predicate
    (fun x => kpair x b₀ ∈ˢ X) hblock
  refine ⟨kpair a₀ b₀, hp₀, ?_⟩
  intro q hq
  obtain ⟨c, hc, d, hd, hqe⟩ := mem_prod.mp (hX q hq)
  have hcd : kpair c d ∈ˢ X := hqe ▸ hq
  subst q
  rcases hbmin d hd ⟨c, hc, hcd⟩ with hd₀ | hbd
  · subst d
    rcases hamin c hc hcd with hca | hac
    · exact Or.inl (congrArg (fun x => kpair x b₀) hca)
    · exact Or.inr ((reverseLex_kpair r s a₀ b₀ c b₀).mpr (Or.inr ⟨rfl, hac⟩))
  · exact Or.inr ((reverseLex_kpair r s a₀ b₀ c d).mpr (Or.inl hbd))

/-!
## Disjoint copies and the exact disjoint-set definition

We now make the tagging convention precise. For any tag $t$, the set
$\{t\}\times A$ is a copy of $A$, ordered by its second coordinate. The
map $a\mapsto(t,a)$ is an isomorphism. Distinct tags give disjoint copies,
even if the original carriers overlap or are equal.

Use $0$ for the first block and $1$ for the second. The tagged sum is
therefore an ordinary disjoint sum of these two copies. It inherits linear
ordering, and it inherits well-ordering when both original factors are
well-ordered. If $A$ and $B$ were already disjoint, the map that forgets
the tag is an isomorphism to the order in Definition 2.22 on $A\cup B$.
Thus the tagged construction extends the printed definition without
changing it on its stated domain.

<details class="proof" markdown="1">
<summary>Proof of the tagging claims</summary>

Injectivity of ordered pairs proves that fixing the first coordinate and
varying the second gives a bijection onto the copy. Its order rule is the
original order, so it is an isomorphism. If a pair belonged to copies with
two different tags, pair injectivity would equate those tags.

For disjoint original carriers, forgetting tags is onto the union and
preserves all three kinds of sum comparison. It cannot identify a first
block point with a second block point, because that would put the common
untagged value in both disjoint carriers. The resulting bijection is
therefore the desired isomorphism.

</details>
-/

/-- **Source:** Jech, Chapter 2, Definition 2.22, p. 23, disjoint-copy realization.
**Definition:** A tagged copy of `A` consists of pairs with fixed first coordinate.
**Rationale:** Tags distinguish repeated occurrences of the same carrier.
**Formalization:** It is the internal Cartesian product `prod (sing t) A`. -/
noncomputable def taggedCopy (t A : V) : V := prod (sing t) A

/-- **Source:** Jech, Chapter 2, Definition 2.22, disjoint-copy realization.
**Statement:** A member of a tagged copy is exactly a tagged carrier member.
**Proof:** Decode product membership and the singleton first factor.
**Formalization:** Provides the membership rule for the chosen representation. -/
theorem mem_taggedCopy {t A p : V} :
    p ∈ˢ taggedCopy t A ↔ ∃ x, x ∈ˢ A ∧ p = kpair t x := by
  constructor
  · intro hp
    obtain ⟨a, ha, x, hx, he⟩ := mem_prod.mp hp
    obtain rfl := mem_sing.mp ha
    exact ⟨x, hx, he⟩
  · rintro ⟨x, hx, rfl⟩
    exact kpair_mem_prod.mpr ⟨mem_sing.mpr rfl, hx⟩

/-- **Source:** Jech, Chapter 2, Definition 2.22, disjoint-copy realization.
**Statement:** The second coordinate of a copy member lies in the original carrier.
**Proof:** Decode that member as a tagged pair.
**Formalization:** Supplies the carrier hypotheses for transported comparisons. -/
theorem taggedCopy_second_mem {t A p : V} (hp : p ∈ˢ taggedCopy t A) :
    pairSecond p ∈ˢ A := by
  obtain ⟨x, hx, rfl⟩ := mem_taggedCopy.mp hp
  rwa [pairSecond_kpair]

/-- **Source:** Jech, Chapter 2, Definition 2.22, disjoint-copy realization.
**Definition:** A tagged copy compares the underlying second coordinates.
**Rationale:** The tag records the block, not a new position within it.
**Formalization:** The carrier is supplied separately by `taggedCopy`. -/
def CopyOrder (r : V → V → Prop) (p q : V) : Prop :=
  r (pairSecond p) (pairSecond q)

/-- **Source:** Jech, Chapter 2, Definition 2.22, disjoint-copy realization.
**Statement:** The graph assigning a fixed tag is an isomorphism onto its copy.
**Proof:** Pair injectivity gives injectivity, product membership gives
surjectivity, and the copied relation is the original comparison.
**Formalization:** The isomorphism witness is an internal Replacement graph. -/
theorem taggedCopy_isomorphism (r : V → V → Prop) (t A : V) :
    IsOrderIsomorphism r (CopyOrder r) A (taggedCopy t A)
      (graph A (fun x => kpair t x)) := by
  refine ⟨graph_isBijectionFrom ?_ ?_ ?_, ?_⟩
  · intro x hx
    exact mem_taggedCopy.mpr ⟨x, hx, rfl⟩
  · intro x y _ _ he
    exact (kpair_inj he).2
  · intro p hp
    obtain ⟨x, hx, he⟩ := mem_taggedCopy.mp hp
    exact ⟨x, hx, he.symm⟩
  · intro x hx y hy
    have hvx := value_eq_of_pair (graph_isFunction A (fun z => kpair t z))
      (kpair_mem_graph.mpr ⟨hx, rfl⟩)
    have hvy := value_eq_of_pair (graph_isFunction A (fun z => kpair t z))
      (kpair_mem_graph.mpr ⟨hy, rfl⟩)
    simp only [hvx, hvy, CopyOrder, pairSecond_kpair]

/-- **Source:** Jech, Chapter 2, Definition 2.22, disjoint-copy realization.
**Statement:** Copies with unequal tags are disjoint.
**Proof:** A common pair would have both tags as its first coordinate.
**Formalization:** No disjointness assumption on the original carriers is needed. -/
theorem taggedCopy_disjoint {t u A B : V} (htu : t ≠ u) :
    DisjointSets (taggedCopy t A) (taggedCopy u B) := by
  intro p hp hq
  obtain ⟨x, _, hpx⟩ := mem_taggedCopy.mp hp
  obtain ⟨y, _, hpy⟩ := mem_taggedCopy.mp hq
  exact htu (kpair_inj (hpx.symm.trans hpy)).1

/-- **Source:** Jech, Chapter 2, Definition 2.22, p. 23, tagged sum carrier.
**Definition:** The tagged sum consists of a zero-tagged first block and a
one-tagged second block.
**Rationale:** It defines a sum even when the original carriers overlap.
**Formalization:** Zero is empty and one is its set-theoretic successor. -/
noncomputable def taggedSumCarrier (A B : V) : V :=
  binUnion (taggedCopy empty A) (taggedCopy (vsucc empty) B)

/-- **Source:** Jech, Chapter 2, Definition 2.22, p. 23, tagged sum order.
**Definition:** Order the tagged copies by the exact disjoint-sum relation.
**Rationale:** All first-block positions precede all second-block positions.
**Formalization:** The within-block relations are transported by second coordinates. -/
def TaggedSumOrder (r s : V → V → Prop) (A B : V) : V → V → Prop :=
  DisjointSumOrder (CopyOrder r) (CopyOrder s)
    (taggedCopy empty A) (taggedCopy (vsucc empty) B)

/-- **Source:** Jech, Chapter 2, Definition 2.22, tagged sum realization.
**Statement:** The two tagged summands are disjoint.
**Proof:** Zero and its successor are unequal, so the tags are distinct.
**Formalization:** The nonemptiness of the successor supplies the inequality. -/
theorem taggedSum_disjoint (A B : V) :
    DisjointSets (taggedCopy empty A) (taggedCopy (vsucc empty) B) :=
  taggedCopy_disjoint (Ne.symm (ne_empty_of_mem (self_mem_vsucc (empty : V))))

/-- **Source:** Jech, Chapter 2, Definition 2.22, tagged sum realization.
**Statement:** The tagged sum of linear orders is a linear order.
**Proof:** Transport the factor orders to disjoint tagged copies and sum them.
**Formalization:** The original carriers may coincide. -/
theorem taggedSum_linearOrder {r s : V → V → Prop} {A B : V}
    (hA : IsLinearOrderOn r A) (hB : IsLinearOrderOn s B) :
    IsLinearOrderOn (TaggedSumOrder r s A B) (taggedSumCarrier A B) :=
  disjointSum_linearOrder (taggedSum_disjoint A B)
    ((taggedCopy_isomorphism r empty A).linearOrder_target hA)
    ((taggedCopy_isomorphism s (vsucc empty) B).linearOrder_target hB)

/-- **Source:** Jech, Chapter 2, Definition 2.22 and Lemma 2.24, pp. 23–24.
**Statement:** The tagged sum of well-orders is a well-order.
**Proof:** Transport well-ordering to the copies and apply the disjoint-sum theorem.
**Formalization:** Both tagged carriers and their union are internal sets. -/
theorem taggedSum_wellOrder {r s : V → V → Prop} {A B : V}
    (hA : IsWellOrderOn r A) (hB : IsWellOrderOn s B) :
    IsWellOrderOn (TaggedSumOrder r s A B) (taggedSumCarrier A B) :=
  disjointSum_wellOrder (taggedSum_disjoint A B)
    ((taggedCopy_isomorphism r empty A).wellOrder_target hA)
    ((taggedCopy_isomorphism s (vsucc empty) B).wellOrder_target hB)

/-- **Source:** Jech, Chapter 2, Definition 2.22, p. 23, agreement with the
printed disjoint-set definition.
**Statement:** For disjoint original carriers, forgetting tags is an
isomorphism from the tagged sum to the sum on their ordinary union.
**Proof:** It preserves each of the three comparison cases and is onto;
the increasing-surjection criterion gives the isomorphism.
**Formalization:** Proves agreement of the chosen representation with the
source definition, including an explicit graph witness. -/
theorem taggedSum_forget_isomorphism {r s : V → V → Prop} {A B : V}
    (hd : DisjointSets A B) (hA : IsLinearOrderOn r A) (hB : IsLinearOrderOn s B) :
    IsOrderIsomorphism (TaggedSumOrder r s A B) (DisjointSumOrder r s A B)
      (taggedSumCarrier A B) (binUnion A B)
      (graph (taggedSumCarrier A B) pairSecond) := by
  apply graph_isomorphism_of_increasing_surjective (taggedSum_linearOrder hA hB)
    (disjointSum_linearOrder hd hA hB).toIsStrictOrderOn pairSecond
  · intro p hp
    rcases mem_binUnion.mp hp with hp | hp
    · exact mem_binUnion.mpr (Or.inl (taggedCopy_second_mem hp))
    · exact mem_binUnion.mpr (Or.inr (taggedCopy_second_mem hp))
  · intro p _ q _ hpq
    rcases hpq with ⟨hp, hq, hpq⟩ | ⟨hp, hq, hpq⟩ | ⟨hp, hq⟩
    · exact Or.inl ⟨taggedCopy_second_mem hp, taggedCopy_second_mem hq, hpq⟩
    · exact Or.inr (Or.inl ⟨taggedCopy_second_mem hp, taggedCopy_second_mem hq, hpq⟩)
    · exact Or.inr (Or.inr ⟨taggedCopy_second_mem hp, taggedCopy_second_mem hq⟩)
  · intro x hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact ⟨kpair empty x,
        mem_binUnion.mpr (Or.inl (mem_taggedCopy.mpr ⟨x, hx, rfl⟩)),
        pairSecond_kpair empty x⟩
    · exact ⟨kpair (vsucc empty) x,
        mem_binUnion.mpr (Or.inr (mem_taggedCopy.mpr ⟨x, hx, rfl⟩)),
        pairSecond_kpair (vsucc empty) x⟩

/-!
## The shape of an initial segment

The geometric constructions make their earlier positions visible. In a
sum, a cut inside the first block contains just the earlier part of that
block. A cut inside the second contains all of the first block followed by
the earlier part of the second. In the product, the part below $(a,b)$ is

$$\bigl(A\times B_b\bigr)\ \cup\ \bigl(A_a\times\{b\}\bigr).$$

These are all earlier complete blocks, together with the earlier portion
of the current block. The following set equalities record these
decompositions before any ordinal interpretation is imposed.
-/

/-- **Source:** Jech, Chapter 2, Definition 2.22 and proof of Lemma 2.24,
pp. 23–24, first-block cuts.
**Statement:** A cut in the first summand contains exactly its earlier
first-summand positions.
**Proof:** The other two sum-comparison cases would put the endpoint in
both disjoint carriers.
**Formalization:** An equality of the actual separated initial-segment sets. -/
theorem disjointSum_initialSegment_left {r s : V → V → Prop} {A B x : V}
    (hd : DisjointSets A B) (hx : x ∈ˢ A) :
    initialSegment (DisjointSumOrder r s A B) (binUnion A B) x =
      initialSegment r A x := by
  apply ext
  intro p
  constructor
  · intro hp
    rcases (mem_initialSegment.mp hp).2 with ⟨hpA, _, hpx⟩ | ⟨_, hxB, _⟩ | ⟨_, hxB⟩
    · exact mem_initialSegment.mpr ⟨hpA, hpx⟩
    · exact (hd x hx hxB).elim
    · exact (hd x hx hxB).elim
  · intro hp
    obtain ⟨hpA, hpx⟩ := mem_initialSegment.mp hp
    exact mem_initialSegment.mpr
      ⟨mem_binUnion.mpr (Or.inl hpA), Or.inl ⟨hpA, hx, hpx⟩⟩

/-- **Source:** Jech, Chapter 2, Definition 2.22 and proof of Lemma 2.24,
pp. 23–24, second-block cuts.
**Statement:** A cut in the second summand contains the entire first summand
and the earlier part of the second.
**Proof:** Read the second and third cases in the sum relation; disjointness
excludes the first case at this endpoint.
**Formalization:** The right side is an ordinary binary union of disjoint parts. -/
theorem disjointSum_initialSegment_right {r s : V → V → Prop} {A B x : V}
    (hd : DisjointSets A B) (hx : x ∈ˢ B) :
    initialSegment (DisjointSumOrder r s A B) (binUnion A B) x =
      binUnion A (initialSegment s B x) := by
  apply ext
  intro p
  constructor
  · intro hp
    rcases (mem_initialSegment.mp hp).2 with ⟨_, hxA, _⟩ | ⟨hpB, _, hpx⟩ | ⟨hpA, _⟩
    · exact (hd x hxA hx).elim
    · exact mem_binUnion.mpr (Or.inr (mem_initialSegment.mpr ⟨hpB, hpx⟩))
    · exact mem_binUnion.mpr (Or.inl hpA)
  · intro hp
    rcases mem_binUnion.mp hp with hpA | hpB
    · exact mem_initialSegment.mpr
        ⟨mem_binUnion.mpr (Or.inl hpA), Or.inr (Or.inr ⟨hpA, hx⟩)⟩
    · obtain ⟨hpB, hpx⟩ := mem_initialSegment.mp hpB
      exact mem_initialSegment.mpr
        ⟨mem_binUnion.mpr (Or.inr hpB), Or.inr (Or.inl ⟨hpB, hx, hpx⟩)⟩

/-- **Source:** Jech, Chapter 2, Definition 2.23 and proof of Lemma 2.24,
p. 24, product cuts.
**Statement:** The part below `(a,b)` consists of all blocks earlier than
`b`, together with the part below `a` in block `b`.
**Proof:** The two disjuncts of the reverse lexicographic relation give
exactly these two sets of pairs.
**Formalization:** Assumes only that the block index belongs to its carrier;
no order axiom is needed for this set decomposition. -/
theorem reverseLex_initialSegment {r s : V → V → Prop} {A B a b : V}
    (hb : b ∈ˢ B) :
    initialSegment (ReverseLexOrder r s) (prod A B) (kpair a b) =
      binUnion (prod A (initialSegment s B b)) (prod (initialSegment r A a) (sing b)) := by
  apply ext
  intro p
  constructor
  · intro hp
    obtain ⟨hp, hrel⟩ := mem_initialSegment.mp hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    rcases (reverseLex_kpair r s x y a b).mp hrel with hyb | ⟨hyb, hxa⟩
    · exact mem_binUnion.mpr
        (Or.inl (kpair_mem_prod.mpr ⟨hx, mem_initialSegment.mpr ⟨hy, hyb⟩⟩))
    · exact mem_binUnion.mpr
        (Or.inr (kpair_mem_prod.mpr ⟨mem_initialSegment.mpr ⟨hx, hxa⟩, mem_sing.mpr hyb⟩))
  · intro hp
    rcases mem_binUnion.mp hp with hp | hp
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
      obtain ⟨hyB, hyb⟩ := mem_initialSegment.mp hy
      exact mem_initialSegment.mpr ⟨kpair_mem_prod.mpr ⟨hx, hyB⟩,
        (reverseLex_kpair r s x y a b).mpr (Or.inl hyb)⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
      have hyb := mem_sing.mp hy
      subst y
      obtain ⟨hxA, hxa⟩ := mem_initialSegment.mp hx
      exact mem_initialSegment.mpr ⟨kpair_mem_prod.mpr ⟨hxA, hb⟩,
        (reverseLex_kpair r s x b a b).mpr (Or.inr ⟨rfl, hxa⟩)⟩

/-!
## Addition is the order type of the sum

**Lemma 2.24, addition.** For ordinals $\alpha$ and $\beta$, the ordinal
$\alpha+\beta$ is isomorphic to their geometric sum.

There is an explicit map. Keep a position in the first block at its
original ordinal value, and shift a position in the second block past the
whole first block:

$$ (0,\xi)\longmapsto\xi,\qquad
   (1,\eta)\longmapsto\alpha+\eta. $$

The recursive arithmetic laws give the interval description

$$z\in\alpha+\beta\quad\Longleftrightarrow\quad
  z\in\alpha\ \text{or}\
  z=\alpha+\eta\text{ for some }\eta\in\beta.$$

This description was proved by induction on $\beta$ in the arithmetic
development. It says precisely that the displayed map reaches every
position of the recursively defined sum.

<details class="proof" markdown="1">
<summary>Proof of the addition correspondence</summary>

Inside the first block the map leaves comparisons unchanged. Inside the
second, strict increase of addition in its right argument preserves
comparison. A first-block position $\xi<\alpha$ precedes every second
block image $\alpha+\eta$, because $\alpha\le\alpha+\eta$.

The interval description proves that the map is onto $\alpha+\beta$.
The source is linearly ordered and the target is a strict ordinal order,
so the increasing surjection is an isomorphism. Uniqueness of ordinal
representatives then says that the order type of the geometric sum is
exactly the recursively defined ordinal sum.

</details>
-/

/-- **Source:** Jech, Chapter 2, Lemma 2.24, p. 24, sum correspondence.
**Definition:** The first tagged block keeps its coordinate; the second is
sent to that coordinate added after the left ordinal.
**Rationale:** This is the explicit ordinal position of each tagged point.
**Formalization:** Defined on all sets for graph construction, with its
meaningful laws restricted to the two tagged blocks. -/
noncomputable def ordinalSumValue (a p : V) : V := by
  classical
  exact if pairFirst p = empty then pairSecond p else ordinalAdd a (pairSecond p)

/-- **Source:** Jech, Chapter 2, Lemma 2.24, p. 24, first-block map.
**Statement:** A zero-tagged position retains its original second coordinate.
**Proof:** Its first coordinate is zero, selecting the first branch.
**Formalization:** Works for any original carrier of this tagged block. -/
theorem ordinalSumValue_left (a : V) {A p : V} (hp : p ∈ˢ taggedCopy empty A) :
    ordinalSumValue a p = pairSecond p := by
  obtain ⟨x, _, rfl⟩ := mem_taggedCopy.mp hp
  rw [ordinalSumValue, pairFirst_kpair, ite_eq_left rfl]

/-- **Source:** Jech, Chapter 2, Lemma 2.24, p. 24, second-block map.
**Statement:** A one-tagged position is shifted by ordinal addition after
the first block.
**Proof:** Its first coordinate is nonzero, selecting the second branch.
**Formalization:** Uses the established inequality of zero and one tags. -/
theorem ordinalSumValue_right (a : V) {B p : V}
    (hp : p ∈ˢ taggedCopy (vsucc empty) B) :
    ordinalSumValue a p = ordinalAdd a (pairSecond p) := by
  obtain ⟨x, _, rfl⟩ := mem_taggedCopy.mp hp
  rw [ordinalSumValue, pairFirst_kpair,
    ite_eq_right (ne_empty_of_mem (self_mem_vsucc (empty : V)))]

/-- **Source:** Jech, Chapter 2, Lemma 2.24, p. 24, sum isomorphism graph.
**Definition:** The internal graph of the explicit sum-position assignment.
**Rationale:** The theorem requires a bijection of sets, not merely a
metatheoretic assignment.
**Formalization:** Replacement forms the graph on the tagged sum carrier. -/
noncomputable def ordinalSumMap (a b : V) : V :=
  graph (taggedSumCarrier a b) (ordinalSumValue a)

/-- **Source:** Jech, Chapter 2, Lemma 2.24, p. 24, addition part.
**Statement:** The explicit sum graph is an isomorphism onto ordinal addition.
**Proof:** It preserves comparison in and between blocks, and the arithmetic
interval decomposition proves surjectivity.
**Formalization:** This proves the complete geometric correspondence from
the recursive arithmetic laws, without an additional representation premise. -/
theorem ordinalSumMap_isomorphism {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    IsOrderIsomorphism
      (TaggedSumOrder (fun x y : V => x ∈ˢ y) (fun x y : V => x ∈ˢ y) a b)
      (fun x y : V => x ∈ˢ y)
      (taggedSumCarrier a b) (ordinalAdd a b) (ordinalSumMap a b) := by
  apply graph_isomorphism_of_increasing_surjective
    (taggedSum_linearOrder ha.wellOrder.toLinearOrderOn hb.wellOrder.toLinearOrderOn)
    (ordinal_add ha hb).wellOrder.toLinearOrderOn.toIsStrictOrderOn (ordinalSumValue a)
  · intro p hp
    rcases mem_binUnion.mp hp with hp | hp
    · rw [ordinalSumValue_left a hp]
      exact ordinalAdd_left_subset ha hb _ (taggedCopy_second_mem hp)
    · rw [ordinalSumValue_right a hp]
      exact ordinalAdd_strictMono ha hb (taggedCopy_second_mem hp)
  · intro p _ q _ hpq
    rcases hpq with ⟨hp, hq, hpq⟩ | ⟨hp, hq, hpq⟩ | ⟨hp, hq⟩
    · rw [ordinalSumValue_left a hp, ordinalSumValue_left a hq]
      exact hpq
    · rw [ordinalSumValue_right a hp, ordinalSumValue_right a hq]
      exact ordinalAdd_strictMono ha (hb.mem (taggedCopy_second_mem hq)) hpq
    · rw [ordinalSumValue_left a hp, ordinalSumValue_right a hq]
      exact ordinalAdd_left_subset ha (hb.mem (taggedCopy_second_mem hq)) _
        (taggedCopy_second_mem hp)
  · intro z hz
    rcases (mem_ordinalAdd_iff ha hb).mp hz with hz | ⟨d, hd, he⟩
    · have hp : kpair empty z ∈ˢ taggedCopy empty a := mem_taggedCopy.mpr ⟨z, hz, rfl⟩
      refine ⟨kpair empty z, mem_binUnion.mpr (Or.inl hp), ?_⟩
      rw [ordinalSumValue_left a hp, pairSecond_kpair]
    · have hp : kpair (vsucc empty) d ∈ˢ taggedCopy (vsucc empty) b :=
        mem_taggedCopy.mpr ⟨d, hd, rfl⟩
      refine ⟨kpair (vsucc empty) d, mem_binUnion.mpr (Or.inr hp), ?_⟩
      rw [ordinalSumValue_right a hp, pairSecond_kpair]
      exact he.symm

/-- **Source:** Jech, Chapter 2, Lemma 2.24, p. 24, addition part.
**Statement:** The ordinal sum is isomorphic to the geometric sum of its factors.
**Proof:** Invert the explicit geometric-to-ordinal graph.
**Formalization:** The direction matches the printed statement. -/
theorem ordinalAdd_isomorphic_sum {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    OrderIsomorphic (fun x y : V => x ∈ˢ y)
      (TaggedSumOrder (fun x y : V => x ∈ˢ y) (fun x y : V => x ∈ˢ y) a b)
      (ordinalAdd a b) (taggedSumCarrier a b) :=
  ⟨Jech.Chapter01.inverse (ordinalSumMap a b), (ordinalSumMap_isomorphism ha hb).inverse⟩

/-- **Source:** Jech, Chapter 2, Lemma 2.24 and Theorem 2.12, p. 24.
**Statement:** The order type of the geometric ordinal sum equals recursive
ordinal addition.
**Proof:** The explicit map supplies an ordinal representative, which is unique.
**Formalization:** Equality is between internal ordinals, not just an
isomorphism class in the metatheory. -/
theorem orderType_taggedSum_ordinals {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    orderType (TaggedSumOrder (fun x y : V => x ∈ˢ y) (fun x y : V => x ∈ˢ y) a b)
      (taggedSumCarrier a b) = ordinalAdd a b :=
  orderType_eq_of_isomorphic (ordinal_add ha hb)
    ⟨ordinalSumMap a b, ordinalSumMap_isomorphism ha hb⟩

/-- **Source:** Jech, Chapter 2, proof of Lemma 2.24, p. 24, sum cuts.
**Statement:** Restricting the sum graph below a point gives an isomorphism
onto the ordinal position assigned to that point.
**Proof:** Restrict the isomorphism and identify an ordinal initial segment
with its endpoint.
**Formalization:** Both the restriction and its domain are internal sets. -/
theorem ordinalSumMap_initialSegment {a b p : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hp : p ∈ˢ taggedSumCarrier a b) :
    IsOrderIsomorphism
      (TaggedSumOrder (fun x y : V => x ∈ˢ y) (fun x y : V => x ∈ˢ y) a b)
      (fun x y : V => x ∈ˢ y)
      (initialSegment
        (TaggedSumOrder (fun x y : V => x ∈ˢ y) (fun x y : V => x ∈ˢ y) a b)
        (taggedSumCarrier a b) p)
      (ordinalSumValue a p)
      (restrict (ordinalSumMap a b)
        (initialSegment
          (TaggedSumOrder (fun x y : V => x ∈ˢ y) (fun x y : V => x ∈ˢ y) a b)
          (taggedSumCarrier a b) p)) := by
  have hf := ordinalSumMap_isomorphism ha hb
  have h := hf.restrict_initialSegment hp
  have hmem := function_value_mem hf.1.1 hp
  have hv : value (ordinalSumMap a b) p = ordinalSumValue a p :=
    value_eq_of_pair (graph_isFunction _ _) (kpair_mem_graph.mpr ⟨hp, rfl⟩)
  rw [(ordinal_add ha hb).initialSegment_eq hmem, hv] at h
  exact h

/-!
## Multiplication is the order type of the product

**Lemma 2.24, multiplication.** For ordinals $\alpha$ and $\beta$, the
ordinal $\alpha\cdot\beta$ is isomorphic to their reverse lexicographic
product.

The block with second coordinate $\eta$ begins after $\eta$ complete
copies of $\alpha$. Its position $\xi$ is therefore sent to

$$ (\xi,\eta)\longmapsto\alpha\cdot\eta+\xi. $$

The recursive multiplication laws, together with the addition interval
description, give

$$z\in\alpha\cdot\beta\quad\Longleftrightarrow\quad
  z=\alpha\cdot\eta+\xi
  \text{ for some }\eta\in\beta\text{ and }\xi\in\alpha.$$

This includes the empty-factor cases: if either carrier has no members,
there are no pairs and no positions in the product ordinal.

<details class="proof" markdown="1">
<summary>Proof of the multiplication correspondence</summary>

The block decomposition proves that the map takes the product onto
$\alpha\cdot\beta$. Within one block, strict increase of addition in its
right argument preserves comparison. Every point of an earlier block
lies below its block endpoint, which is no later than the beginning of a
later block. Thus increasing the second coordinate also increases the
assigned ordinal position.

The reverse lexicographic product is a linear order, so the increasing
surjection is an isomorphism. Its target is the recursively defined product
ordinal. Theorem 2.12 identifies that ordinal with the product's order type.
The interval and block decompositions used here were proved by induction
from the recursive arithmetic laws; the argument therefore establishes the
agreement of the recursive and geometric definitions.

</details>
-/

/-- **Source:** Jech, Chapter 2, Lemma 2.24, p. 24, product correspondence.
**Definition:** A product point's ordinal position is the length of its
earlier complete blocks plus its position in the current block.
**Rationale:** The second coordinate indexes copies of the left factor.
**Formalization:** Uses the already defined recursive multiplication and addition. -/
noncomputable def ordinalProductValue (a p : V) : V :=
  ordinalAdd (ordinalMul a (pairSecond p)) (pairFirst p)

/-- **Source:** Jech, Chapter 2, Lemma 2.24, p. 24.
**Statement:** The product assignment sends `(x,y)` to `a*y+x`.
**Proof:** Decode the two coordinates.
**Formalization:** Records explicitly which coordinate indexes the block. -/
theorem ordinalProductValue_kpair (a x y : V) :
    ordinalProductValue a (kpair x y) = ordinalAdd (ordinalMul a y) x := by
  rw [ordinalProductValue, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 2, Lemma 2.24, p. 24, product isomorphism graph.
**Definition:** The internal graph of the product-position assignment.
**Rationale:** Its inputs are the actual pairs in the Cartesian product.
**Formalization:** Replacement constructs the graph as a set in `V`. -/
noncomputable def ordinalProductMap (a b : V) : V :=
  graph (prod a b) (ordinalProductValue a)

/-- **Source:** Jech, Chapter 2, Lemma 2.24, p. 24, multiplication part.
**Statement:** The explicit product graph is an isomorphism onto ordinal
multiplication.
**Proof:** The block decomposition gives surjectivity; strict increase
within blocks and the ordering of distinct blocks give preservation.
**Formalization:** Includes zero factors and needs no positivity premise. -/
theorem ordinalProductMap_isomorphism {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    IsOrderIsomorphism
      (ReverseLexOrder (fun x y : V => x ∈ˢ y) (fun x y : V => x ∈ˢ y))
      (fun x y : V => x ∈ˢ y)
      (prod a b) (ordinalMul a b) (ordinalProductMap a b) := by
  apply graph_isomorphism_of_increasing_surjective
    (reverseLex_linearOrder ha.wellOrder.toLinearOrderOn hb.wellOrder.toLinearOrderOn)
    (ordinal_mul ha hb).wellOrder.toLinearOrderOn.toIsStrictOrderOn (ordinalProductValue a)
  · intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    rw [ordinalProductValue_kpair]
    exact (mem_ordinalMul_iff ha hb).mpr ⟨y, hy, x, hx, rfl⟩
  · intro p hp q hq hpq
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    obtain ⟨z, hz, w, hw, rfl⟩ := mem_prod.mp hq
    rw [ordinalProductValue_kpair, ordinalProductValue_kpair]
    rcases (reverseLex_kpair _ _ x y z w).mp hpq with hyw | ⟨hyw, hxz⟩
    · exact ordinalMul_blocks_ordered ha (hb.mem hy) (hb.mem hw) hyw hx hz
    · subst w
      exact ordinalAdd_strictMono (ordinal_mul ha (hb.mem hy)) (ha.mem hz) hxz
  · intro p hp
    obtain ⟨y, hy, x, hx, he⟩ := (mem_ordinalMul_iff ha hb).mp hp
    refine ⟨kpair x y, kpair_mem_prod.mpr ⟨hx, hy⟩, ?_⟩
    rw [ordinalProductValue_kpair]
    exact he.symm

/-- **Source:** Jech, Chapter 2, Lemma 2.24, p. 24, multiplication part.
**Statement:** The ordinal product is isomorphic to the geometric product
of its factors.
**Proof:** Invert the explicit product-position graph.
**Formalization:** The direction and product convention match the book. -/
theorem ordinalMul_isomorphic_product {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    OrderIsomorphic (fun x y : V => x ∈ˢ y)
      (ReverseLexOrder (fun x y : V => x ∈ˢ y) (fun x y : V => x ∈ˢ y))
      (ordinalMul a b) (prod a b) :=
  ⟨Jech.Chapter01.inverse (ordinalProductMap a b),
    (ordinalProductMap_isomorphism ha hb).inverse⟩

/-- **Source:** Jech, Chapter 2, Lemma 2.24 and Theorem 2.12, p. 24.
**Statement:** The order type of the geometric ordinal product equals
recursive ordinal multiplication.
**Proof:** The explicit graph supplies the unique ordinal representative.
**Formalization:** An equality of set-coded ordinal numbers. -/
theorem orderType_reverseLex_ordinals {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    orderType (ReverseLexOrder (fun x y : V => x ∈ˢ y) (fun x y : V => x ∈ˢ y))
      (prod a b) = ordinalMul a b :=
  orderType_eq_of_isomorphic (ordinal_mul ha hb)
    ⟨ordinalProductMap a b, ordinalProductMap_isomorphism ha hb⟩

/-- **Source:** Jech, Chapter 2, proof of Lemma 2.24, p. 24, product cuts.
**Statement:** Restricting the product graph below a point gives an
isomorphism onto its assigned ordinal position.
**Proof:** Restrict the isomorphism and identify the target ordinal cut
with its endpoint.
**Formalization:** Exhibits the internal initial-segment map corresponding
to the earlier block decomposition. -/
theorem ordinalProductMap_initialSegment {a b p : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hp : p ∈ˢ prod a b) :
    IsOrderIsomorphism
      (ReverseLexOrder (fun x y : V => x ∈ˢ y) (fun x y : V => x ∈ˢ y))
      (fun x y : V => x ∈ˢ y)
      (initialSegment
        (ReverseLexOrder (fun x y : V => x ∈ˢ y) (fun x y : V => x ∈ˢ y)) (prod a b) p)
      (ordinalProductValue a p)
      (restrict (ordinalProductMap a b)
        (initialSegment
          (ReverseLexOrder (fun x y : V => x ∈ˢ y) (fun x y : V => x ∈ˢ y)) (prod a b) p)) := by
  have hf := ordinalProductMap_isomorphism ha hb
  have h := hf.restrict_initialSegment hp
  have hmem := function_value_mem hf.1.1 hp
  have hv : value (ordinalProductMap a b) p = ordinalProductValue a p :=
    value_eq_of_pair (graph_isFunction _ _) (kpair_mem_graph.mpr ⟨hp, rfl⟩)
  rw [(ordinal_mul ha hb).initialSegment_eq hmem, hv] at h
  exact h

/-- **Source:** Jech, Chapter 2, Lemma 2.24, p. 24.
**Statement:** Ordinal addition and multiplication are respectively
isomorphic to the geometric sum and product of their ordinal factors.
**Proof:** Combine the explicit sum and product isomorphisms.
**Formalization:** Packages both parts of the numbered lemma in one statement. -/
theorem ordinal_arithmetic_geometric {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    OrderIsomorphic (fun x y : V => x ∈ˢ y)
      (TaggedSumOrder (fun x y : V => x ∈ˢ y) (fun x y : V => x ∈ˢ y) a b)
      (ordinalAdd a b) (taggedSumCarrier a b) ∧
    OrderIsomorphic (fun x y : V => x ∈ˢ y)
      (ReverseLexOrder (fun x y : V => x ∈ˢ y) (fun x y : V => x ∈ˢ y))
      (ordinalMul a b) (prod a b) :=
  ⟨ordinalAdd_isomorphic_sum ha hb, ordinalMul_isomorphic_product ha hb⟩

end Jech.Chapter02
