import Init.Data.List.Perm
import Init.Data.List.Nat.Pairwise

/-!
# A restricted view for arguments without Infinity

Exercise 2.4 asks for implications that remain valid without assuming an
inductive set exists. The full ConLeche interface already proves Infinity
through its universe bootstrap, so a theorem conditional only on that full
interface would not establish the requested distinction.

This module exposes a smaller collection of hypotheses about the **same
carrier and membership relation**. It does not introduce a replacement
primitive universe. The data consist of Extensionality, a specified empty
set, Pairing, Union, Power Set, Separation, and Replacement. There is no
Infinity field, no inductive-set witness, no Regularity field, and no
universe tower. The later connecting theorem instantiates these operations
with the canonical ConLeche operations on the original carrier.

As elsewhere in this project, Separation and Replacement are semantic
schemata accepting Lean predicates and assignments. The theorem is about
this explicitly stated semantic fragment; it is not a first-order
conservativity theorem. External natural numbers and finite lists organize
finite constructions. Each numeral, finite carrier, and function graph
used as a mathematical set is nevertheless constructed internally. In
particular, no image indexed by the external type `Nat` is assumed to be a
set.
-/

namespace Jech.Foundations

universe u

/-- **Source:** Jech, Chapter 2, Exercise 2.4, p. 26; the permitted restricted
same-carrier view of the project's foundation.
**Definition:** Finite set-construction axioms with an explicit empty witness.
**Rationale:** Excludes every Infinity and universe-chain premise from the
restricted proof. **Formalization:** The carrier and membership are parameters,
and a separate theorem connects this view to ConLeche. **Axiom note:** The
Separation and Replacement fields are semantic schemata over Lean predicates
and functions, not claims of a syntactic first-order conservativity result. -/
structure FiniteFragment (V : Type u) (m : V → V → Prop) where
  ext : ∀ {A B : V}, (∀ x, m x A ↔ m x B) → A = B
  zero : V
  not_mem_zero : ∀ x, ¬ m x zero
  pair : V → V → V
  mem_pair : ∀ {x a b : V}, m x (pair a b) ↔ x = a ∨ x = b
  union : V → V
  mem_union : ∀ {x A : V}, m x (union A) ↔ ∃ B, m B A ∧ m x B
  power : V → V
  mem_power : ∀ {A B : V}, m A (power B) ↔ ∀ x, m x A → m x B
  sep : V → (V → Prop) → V
  mem_sep : ∀ {A x : V} {P : V → Prop}, m x (sep A P) ↔ m x A ∧ P x
  image : (V → V) → V → V
  mem_image : ∀ {A x : V} {f : V → V}, m x (image f A) ↔ ∃ y, m y A ∧ x = f y

namespace FiniteFragment

variable {V : Type u} {m : V → V → Prop} (F : FiniteFragment V m)

/-- **Source:** Jech, Chapter 1, subset notation; restricted Exercise 2.4 view.
**Definition:** Inclusion in the supplied membership relation.
**Rationale:** Inclusion is the pointwise comparison needed to bound all later restricted constructions.
**Formalization:** Contains no hidden full-foundation instance. -/
def Subset (_F : FiniteFragment V m) (A B : V) : Prop := ∀ x, m x A → m x B

/-- **Source:** Jech, Extensionality; restricted Exercise 2.4 view.
**Statement:** Mutual inclusion gives equality.
**Proof:** Apply the restricted Extensionality field.
**Formalization:** Uses only the given membership relation. -/
theorem subset_antisymm {A B : V} (hAB : F.Subset A B) (hBA : F.Subset B A) : A = B :=
  F.ext (fun x => ⟨hAB x, hBA x⟩)

/-- **Source:** Jech, Chapter 1, Pairing; restricted Exercise 2.4 view.
**Definition:** The singleton of a set.
**Rationale:** Pairing the same element twice yields the one-member set without additional hypotheses.
**Formalization:** Derived from the restricted unordered-pair operation. -/
def singleton (a : V) : V := F.pair a a

/-- **Source:** Jech, Chapter 1, Pairing.
**Statement:** Singleton membership is equality with its one member.
**Proof:** Use the pair membership field.
**Formalization:** A finite-fragment calculation. -/
theorem mem_singleton {x a : V} : m x (F.singleton a) ↔ x = a := by
  rw [singleton, F.mem_pair]
  exact ⟨fun h => h.elim id id, Or.inl⟩

/-- **Source:** Jech, Chapter 1, Union.
**Definition:** Binary union in the restricted fragment.
**Rationale:** Pairing packages the two inputs so that the Union field combines them.
**Formalization:** The union of an unordered pair. -/
def binaryUnion (A B : V) : V := F.union (F.pair A B)

/-- **Source:** Jech, Chapter 1, Union.
**Statement:** Binary-union membership is membership in either factor.
**Proof:** Apply the union and pair membership fields.
**Formalization:** No ambient set operation is used. -/
theorem mem_binaryUnion {x A B : V} :
    m x (F.binaryUnion A B) ↔ m x A ∨ m x B := by
  rw [binaryUnion, F.mem_union]
  constructor
  · rintro ⟨Y, hY, hx⟩
    rcases F.mem_pair.mp hY with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (hx | hx)
    · exact ⟨A, F.mem_pair.mpr (Or.inl rfl), hx⟩
    · exact ⟨B, F.mem_pair.mpr (Or.inr rfl), hx⟩

/-- **Source:** Jech, Chapters 1–2, successor; restricted Exercise 2.4 view.
**Definition:** Adjoin a set itself as a new member.
**Rationale:** Adjoining the preceding set itself is the finite step used to construct numerals.
**Formalization:** Constructed using only Pairing and Union. -/
def successor (a : V) : V := F.binaryUnion a (F.singleton a)

/-- **Source:** Jech, Chapters 1–2, successor.
**Statement:** A successor contains the earlier members and the predecessor.
**Proof:** Expand the finite union construction.
**Formalization:** The ordinary von Neumann successor law. -/
theorem mem_successor {x a : V} : m x (F.successor a) ↔ m x a ∨ x = a := by
  rw [successor, F.mem_binaryUnion, F.mem_singleton]

/-- **Source:** Jech, Chapters 1–2, successor.
**Statement:** Every set belongs to its successor.
**Proof:** Use the newly adjoined member.
**Formalization:** Does not assume ordinalhood or Regularity. -/
theorem self_mem_successor (a : V) : m a (F.successor a) :=
  F.mem_successor.mpr (Or.inr rfl)

/-- **Source:** Jech, Chapter 2, Definition 2.9; restricted Exercise 2.4 view.
**Definition:** Every member of a transitive set is a subset of it.
**Rationale:** Closure under taking members is what makes ordinal membership coherent across initial segments.
**Formalization:** Uses only the supplied membership predicate. -/
def Transitive (_F : FiniteFragment V m) (A : V) : Prop :=
  ∀ x y, m x A → m y x → m y A

/-- **Source:** Jech, Chapter 2, elementary ordinal construction.
**Statement:** The empty set is transitive.
**Proof:** It has no members.
**Formalization:** Uses the explicit empty witness. -/
theorem zero_transitive : F.Transitive F.zero := by
  intro x _ hx
  exact (F.not_mem_zero x hx).elim

/-- **Source:** Jech, Chapter 2, elementary ordinal construction.
**Statement:** The successor of a transitive set is transitive.
**Proof:** A member lies in the old set or equals it.
**Formalization:** Uses no Infinity or Regularity assumption. -/
theorem successor_transitive {A : V} (hA : F.Transitive A) :
    F.Transitive (F.successor A) := by
  intro x y hx hy
  rcases F.mem_successor.mp hx with hx | rfl
  · exact F.mem_successor.mpr (Or.inl (hA x y hx hy))
  · exact F.mem_successor.mpr (Or.inl hy)

/-- **Source:** Jech, Chapters 1–2, finite ordinal construction.
**Statement:** A transitive set that does not contain itself has a successor
that does not contain itself.
**Proof:** Either proposed membership alternative would force the predecessor
to belong to itself by transitivity.
**Formalization:** Supplies local irreflexivity without Regularity. -/
theorem successor_not_mem_self {A : V} (hA : F.Transitive A) (hn : ¬ m A A) :
    ¬ m (F.successor A) (F.successor A) := by
  intro h
  rcases F.mem_successor.mp h with h | h
  · exact hn (hA (F.successor A) A h (F.self_mem_successor A))
  · have hself := F.self_mem_successor A
    rw [h] at hself
    exact hn hself

/-- **Source:** Jech, Chapter 2, finite ordinals and Exercise 2.4.
**Definition:** Construct the individual finite ordinals by external finite
recursion, starting with the explicit empty set.
**Rationale:** Every individual numeral exists without assuming their total
collection is a set. **Formalization:** No Replacement image over `Nat` is formed. -/
def numeral (G : FiniteFragment V m) : Nat → V
  | 0 => G.zero
  | n + 1 => G.successor (numeral G n)

/-- **Source:** Jech, Chapter 2, finite ordinal construction.
**Statement:** Every individually constructed numeral is transitive.
**Proof:** External finite induction using successor closure.
**Formalization:** The result concerns internal sets in the original carrier. -/
theorem numeral_transitive (n : Nat) : F.Transitive (F.numeral n) := by
  induction n with
  | zero => exact F.zero_transitive
  | succ n ih => exact F.successor_transitive ih

/-- **Source:** Jech, Chapter 2, finite ordinal construction.
**Statement:** No numeral belongs to itself.
**Proof:** Induct using the local successor irreflexivity lemma.
**Formalization:** No global Regularity is present in the fragment. -/
theorem numeral_not_mem_self (n : Nat) : ¬ m (F.numeral n) (F.numeral n) := by
  induction n with
  | zero => exact F.not_mem_zero F.zero
  | succ n ih => exact F.successor_not_mem_self (F.numeral_transitive n) ih

/-- **Source:** Jech, Chapter 2, ordering of finite ordinals.
**Statement:** A smaller numeral belongs to a larger one.
**Proof:** Finite induction on the larger index and the successor membership law.
**Formalization:** External natural comparison controls constructed internal sets. -/
theorem numeral_mem_of_lt {i j : Nat} (hij : i < j) : m (F.numeral i) (F.numeral j) := by
  induction j with
  | zero => exact (Nat.not_lt_zero i hij).elim
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | he
    · exact F.mem_successor.mpr (Or.inl (ih h))
    · subst i
      exact F.self_mem_successor (F.numeral j)

/-- **Source:** Jech, Chapter 2, distinct finite ordinals.
**Statement:** Equal numerals have equal external indices.
**Proof:** Unequal indices would put the common numeral inside itself.
**Formalization:** Relies on finite local irreflexivity, not Regularity. -/
theorem numeral_injective {i j : Nat} (he : F.numeral i = F.numeral j) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · have hm := F.numeral_mem_of_lt h
    rw [he] at hm
    exact (F.numeral_not_mem_self j hm).elim
  · exact h
  · have hm := F.numeral_mem_of_lt h
    rw [← he] at hm
    exact (F.numeral_not_mem_self i hm).elim

/-- **Source:** Jech, Chapter 2, finite ordinals as predecessor sets.
**Statement:** The members of numeral `n` are exactly the numerals with
smaller indices.
**Proof:** Induct through the successor membership law.
**Formalization:** The characterization does not collect all numerals into a set. -/
theorem mem_numeral {x : V} (n : Nat) :
    m x (F.numeral n) ↔ ∃ k, k < n ∧ x = F.numeral k := by
  induction n with
  | zero =>
    constructor
    · intro hx
      exact (F.not_mem_zero x hx).elim
    · rintro ⟨k, hk, _⟩
      exact (Nat.not_lt_zero k hk).elim
  | succ n ih =>
    change m x (F.successor (F.numeral n)) ↔ _
    rw [F.mem_successor, ih]
    constructor
    · rintro (⟨k, hk, he⟩ | he)
      · exact ⟨k, Nat.lt_succ_of_lt hk, he⟩
      · exact ⟨n, Nat.lt_succ_self n, he⟩
    · rintro ⟨k, hk, he⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact Or.inl ⟨k, hk, he⟩
      · exact Or.inr he

/-- **Source:** Jech, Chapter 2, ordering of finite ordinals.
**Statement:** Membership between numerals is exactly strict comparison of
their external indices.
**Proof:** Use the member characterization and injectivity of numerals.
**Formalization:** An explicit bridge, not a substituted definition of membership. -/
theorem numeral_mem_iff {i j : Nat} : m (F.numeral i) (F.numeral j) ↔ i < j := by
  constructor
  · intro h
    obtain ⟨k, hk, he⟩ := (F.mem_numeral j).mp h
    exact (F.numeral_injective he).symm ▸ hk
  · exact F.numeral_mem_of_lt

/-!
## Recognizing ordinals inside the restricted view

The ordinal definition remains the book's definition: a transitive set
well-ordered by membership. We spell out that well-order here so its carrier
membership comes only from the restricted parameter. This is a restricted
view of the existing notion, with a connecting theorem later, rather than
a new primitive kind of ordinal.

The individual numerals are ordinals. Their well-order is verified by
translating comparisons to finite natural indices. More generally, an
ordinal that is not one of these numerals contains every numeral: once it
contains a numeral, it either equals its successor or contains that
successor too. The equality alternative would make it a numeral.
-/

/-- **Source:** Jech, Chapter 2, Definition 2.3; restricted Exercise 2.4 view.
**Definition:** Membership is a strict linear order with least members in
every nonempty subset of the specified carrier.
**Rationale:** Ordinalhood requires a well-order explicitly instead of
deriving it from Regularity.
**Formalization:** All membership premises use only the parameter `m`. -/
structure MembershipWellOrder (G : FiniteFragment V m) (A : V) : Prop where
  irrefl : ∀ {x}, m x A → ¬ m x x
  trans : ∀ {x y z}, m x A → m y A → m z A → m x y → m y z → m x z
  trichotomy : ∀ {x y}, m x A → m y A → m x y ∨ x = y ∨ m y x
  least : ∀ B, G.Subset B A → (∃ x, m x B) →
    ∃ a, m a B ∧ ∀ x, m x B → x = a ∨ m a x

/-- **Source:** Jech, Chapter 2, Definition 2.10; restricted Exercise 2.4 view.
**Definition:** An ordinal is transitive and well-ordered by membership.
**Rationale:** Transitivity and the membership well-order are the two features in the source definition.
**Formalization:** A later theorem identifies this predicate with the
canonical Chapter 2 predicate under the ConLeche instantiation. -/
def IsOrdinal (G : FiniteFragment V m) (A : V) : Prop :=
  G.Transitive A ∧ G.MembershipWellOrder A

/-- **Source:** Jech, Chapter 2, successor and limit distinction.
**Definition:** A limit ordinal is an ordinal that is no ordinal's successor.
**Rationale:** Excluding successors preserves the source convention that zero is a limit.
**Formalization:** Zero is included, exactly as in the book. -/
def IsLimitOrdinal (G : FiniteFragment V m) (A : V) : Prop :=
  G.IsOrdinal A ∧ ∀ B, G.IsOrdinal B → A ≠ G.successor B

/-- **Source:** Jech, Chapter 2, local irreflexivity of ordinals.
**Statement:** An ordinal does not belong to itself.
**Proof:** Such membership contradicts its own strict membership order.
**Formalization:** No global Regularity is needed. -/
theorem ordinal_not_mem_self {A : V} (hA : F.IsOrdinal A) : ¬ m A A := by
  intro h
  exact hA.2.irrefl h h

/-- **Source:** Jech, Chapter 2, least-element method; finite external indices.
**Statement:** An inhabited property of external natural indices has a least index.
**Proof:** Strong finite induction on one witnessing index.
**Formalization:** This is a fact of Lean's external natural numbers; it
does not assert that their image is an internal set. -/
theorem exists_least_nat (P : Nat → Prop) (hne : ∃ n, P n) :
    ∃ n, P n ∧ ∀ k, P k → n ≤ k := by
  classical
  obtain ⟨n, hn⟩ := hne
  have h : ∀ n, P n → ∃ i, P i ∧ ∀ k, P k → i ≤ k := by
    intro n
    apply Nat.strongRecOn (motive := fun n => P n → ∃ i, P i ∧ ∀ k, P k → i ≤ k) n
    intro n ih hn
    by_cases hs : ∃ k, k < n ∧ P k
    · obtain ⟨k, hk, hP⟩ := hs
      exact ih k hk hP
    · refine ⟨n, hn, ?_⟩
      intro k hk
      exact Nat.le_of_not_gt (fun hkn => hs ⟨k, hkn, hk⟩)
  exact h n hn

/-- **Source:** Jech, Chapter 2, finite ordinal construction.
**Statement:** Every individually constructed numeral is an ordinal.
**Proof:** Transitivity was proved by finite induction; membership comparisons
translate to natural-index comparisons, and a least index gives leastness.
**Formalization:** The proof assumes no set of all numerals. -/
theorem numeral_ordinal (n : Nat) : F.IsOrdinal (F.numeral n) := by
  refine ⟨F.numeral_transitive n, ?_⟩
  refine { irrefl := ?_, trans := ?_, trichotomy := ?_, least := ?_ }
  · intro x hx
    obtain ⟨i, _, rfl⟩ := (F.mem_numeral n).mp hx
    exact F.numeral_not_mem_self i
  · intro x y z hx hy hz hxy hyz
    obtain ⟨i, _, rfl⟩ := (F.mem_numeral n).mp hx
    obtain ⟨j, _, rfl⟩ := (F.mem_numeral n).mp hy
    obtain ⟨k, _, rfl⟩ := (F.mem_numeral n).mp hz
    exact F.numeral_mem_of_lt (Nat.lt_trans (F.numeral_mem_iff.mp hxy) (F.numeral_mem_iff.mp hyz))
  · intro x y hx hy
    obtain ⟨i, _, rfl⟩ := (F.mem_numeral n).mp hx
    obtain ⟨j, _, rfl⟩ := (F.mem_numeral n).mp hy
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact Or.inl (F.numeral_mem_of_lt h)
    · exact Or.inr (Or.inl (congrArg F.numeral h))
    · exact Or.inr (Or.inr (F.numeral_mem_of_lt h))
  · intro B hB hne
    obtain ⟨x, hx⟩ := hne
    obtain ⟨i, _, he⟩ := (F.mem_numeral n).mp (hB x hx)
    obtain ⟨k, hk, hmin⟩ := exists_least_nat (fun j => m (F.numeral j) B)
      ⟨i, he ▸ hx⟩
    refine ⟨F.numeral k, hk, ?_⟩
    intro y hy
    obtain ⟨j, _, rfl⟩ := (F.mem_numeral n).mp (hB y hy)
    rcases Nat.lt_or_eq_of_le (hmin j hy) with hkj | hkj
    · exact Or.inr (F.numeral_mem_of_lt hkj)
    · exact Or.inl (congrArg F.numeral hkj.symm)

/-- **Source:** Jech, Chapter 2, Lemma 2.11(iii); restricted Exercise 2.4 view.
**Statement:** A proper ordinal subset of an ordinal is one of its members.
**Proof:** The least member of the larger ordinal outside the smaller is
exactly the smaller ordinal.
**Formalization:** The difference set uses only the restricted Separation field. -/
theorem ordinal_mem_of_subset_of_ne {A B : V} (hA : F.IsOrdinal A) (hB : F.IsOrdinal B)
    (hAB : F.Subset A B) (hne : A ≠ B) : m A B := by
  classical
  let D := F.sep B (fun x => ¬ m x A)
  have hD : ∃ x, m x D := by
    apply Classical.byContradiction
    intro hn
    apply hne
    apply F.ext
    intro x
    constructor
    · exact hAB x
    · intro hx
      apply Classical.byContradiction
      intro hxA
      exact hn ⟨x, F.mem_sep.mpr ⟨hx, hxA⟩⟩
  obtain ⟨a, haD, hmin⟩ := hB.2.least D (fun x hx => (F.mem_sep.mp hx).1) hD
  obtain ⟨haB, haA⟩ := F.mem_sep.mp haD
  have he : A = a := by
    apply F.ext
    intro x
    constructor
    · intro hxA
      rcases hB.2.trichotomy (hAB x hxA) haB with hxa | hxa | hax
      · exact hxa
      · exact (haA (hxa ▸ hxA)).elim
      · exact (haA (hA.1 x a hxA hax)).elim
    · intro hxa
      apply Classical.byContradiction
      intro hxA
      have hxB := hB.1 a x haB hxa
      rcases hmin x (F.mem_sep.mpr ⟨hxB, hxA⟩) with he | hax
      · subst x
        exact hB.2.irrefl haB hxa
      · exact hB.2.irrefl haB (hB.2.trans haB hxB haB hax hxa)
  exact he.symm ▸ haB

/-- **Source:** Jech, Chapter 2, least ordinal facts; restricted Exercise 2.4 view.
**Statement:** Every nonzero ordinal contains the empty ordinal.
**Proof:** Its least member can have no member of its own and therefore is empty.
**Formalization:** The argument uses the ordinal's local well-order, not Regularity. -/
theorem zero_mem_ordinal {A : V} (hA : F.IsOrdinal A) (hne : A ≠ F.zero) : m F.zero A := by
  classical
  have hex : ∃ x, m x A := by
    apply Classical.byContradiction
    intro hn
    apply hne
    apply F.ext
    intro x
    exact ⟨fun hx => (hn ⟨x, hx⟩).elim, fun hx => (F.not_mem_zero x hx).elim⟩
  obtain ⟨a, ha, hmin⟩ := hA.2.least A (fun _ hx => hx) hex
  have he : a = F.zero := by
    apply F.ext
    intro x
    constructor
    · intro hx
      have hxA := hA.1 a x ha hx
      rcases hmin x hxA with hxa | hax
      · subst x
        exact (hA.2.irrefl ha hx).elim
      · exact (hA.2.irrefl ha (hA.2.trans ha hxA ha hax hx)).elim
    · intro hx
      exact (F.not_mem_zero x hx).elim
  exact he ▸ ha

/-- **Source:** Jech, Chapter 2, Exercise 2.4, finite versus unbounded ordinal case.
**Statement:** An ordinal unequal to every finite numeral contains all numerals.
**Proof:** Zero belongs to it. At a successor step, the next numeral is an
ordinal subset; equality is excluded, so it is a member.
**Formalization:** A bound is obtained without constructing an external-Nat image. -/
theorem ordinal_contains_all_numerals {A : V} (hA : F.IsOrdinal A)
    (hne : ∀ n, A ≠ F.numeral n) : ∀ n, m (F.numeral n) A := by
  intro n
  induction n with
  | zero => exact F.zero_mem_ordinal hA (hne 0)
  | succ n ih =>
    apply F.ordinal_mem_of_subset_of_ne (F.numeral_ordinal (n + 1)) hA
    · intro x hx
      rcases F.mem_successor.mp hx with hx | he
      · exact hA.1 (F.numeral n) x ih hx
      · exact he.symm ▸ ih
    · exact Ne.symm (hne (n + 1))

/-!
## Internal graphs in the restricted fragment

Counting a set still means giving an internal bijection graph. We derive
the Kuratowski pair and its injectivity from the restricted Pairing laws,
then describe a bijection by its typed pairs, totality, single-valuedness,
surjectivity, and injectivity. A proved bridge connects these graphs with
convenient external assignments on their specified domains. Replacement is
used only to turn such an assignment on an already existing set into a
graph.
-/

/-- **Source:** Jech, Chapter 1, ordered pairs; restricted Exercise 2.4 view.
**Definition:** The Kuratowski pair using only restricted Pairing.
**Rationale:** Kuratowski coding represents ordered coordinates using only finite set constructors.
**Formalization:** Agrees with the canonical ordered pair under the connecting view. -/
def orderedPair (a b : V) : V := F.pair (F.singleton a) (F.pair a b)

/-- **Source:** Jech, Chapter 1, singleton injectivity.
**Statement:** Equal singletons have equal members.
**Proof:** Transfer one membership across the equality.
**Formalization:** A restricted Pairing calculation. -/
theorem singleton_injective {a b : V} (h : F.singleton a = F.singleton b) : a = b :=
  F.mem_singleton.mp (h ▸ F.mem_singleton.mpr rfl)

/-- **Source:** Jech, Chapter 1, ordered-pair proof infrastructure.
**Statement:** If an unordered pair is a singleton, both entries equal its member.
**Proof:** Transfer both pair memberships into the singleton.
**Formalization:** Uses only the restricted membership laws. -/
theorem pair_eq_singleton {a b c : V} (h : F.pair a b = F.singleton c) : a = c ∧ b = c :=
  ⟨F.mem_singleton.mp (h ▸ F.mem_pair.mpr (Or.inl rfl)),
   F.mem_singleton.mp (h ▸ F.mem_pair.mpr (Or.inr rfl))⟩

/-- **Source:** Jech, Chapter 1, Exercise 1.1, reused in the restricted fragment.
**Statement:** Equal ordered pairs have equal first coordinates.
**Proof:** The first singleton of one pair is either the singleton or the
unordered pair occurring in the other.
**Formalization:** Does not import the full-foundation pair theorem. -/
theorem orderedPair_first_injective {a b c d : V}
    (h : F.orderedPair a b = F.orderedPair c d) : a = c := by
  have hm : m (F.singleton a) (F.orderedPair c d) :=
    h ▸ F.mem_pair.mpr (Or.inl rfl)
  rcases F.mem_pair.mp hm with h | h
  · exact F.singleton_injective h
  · exact (F.pair_eq_singleton h.symm).1.symm

/-- **Source:** Jech, Chapter 1, Exercise 1.1, reused in the restricted fragment.
**Statement:** Equal ordered pairs have equal coordinates.
**Proof:** Recover the first coordinate, then compare the two unordered
pairs; singleton collapses are included.
**Formalization:** Derived within the restricted fields, without Regularity. -/
theorem orderedPair_injective {a b c d : V}
    (h : F.orderedPair a b = F.orderedPair c d) : a = c ∧ b = d := by
  have hac := F.orderedPair_first_injective h
  subst c
  refine ⟨rfl, ?_⟩
  have hb : m (F.pair a b) (F.orderedPair a d) := h ▸ F.mem_pair.mpr (Or.inr rfl)
  have hd : m (F.pair a d) (F.orderedPair a b) := h.symm ▸ F.mem_pair.mpr (Or.inr rfl)
  rcases F.mem_pair.mp hb with h₁ | h₁
  · have hba := (F.pair_eq_singleton h₁).2
    rcases F.mem_pair.mp hd with h₂ | h₂
    · exact hba.trans (F.pair_eq_singleton h₂).2.symm
    · rcases F.mem_pair.mp (h₂ ▸ F.mem_pair.mpr (Or.inr rfl) : m d (F.pair a b)) with hda | hdb
      · exact hba.trans hda.symm
      · exact hdb.symm
  · rcases F.mem_pair.mp (h₁ ▸ F.mem_pair.mpr (Or.inr rfl) : m b (F.pair a d)) with hba | hbd
    · rcases F.mem_pair.mp (h₁.symm ▸ F.mem_pair.mpr (Or.inr rfl) : m d (F.pair a b)) with hda | hdb
      · exact hba.trans hda.symm
      · exact hdb.symm
    · exact hbd

/-- **Source:** Jech, Chapter 1, functions and bijections; restricted Exercise 2.4.
**Definition:** An internal graph is a typed, total, single-valued, onto,
one-to-one relation between the specified carriers.
**Rationale:** Counting must be witnessed by an actual internal relation
with unique inputs and outputs.
**Formalization:** Every graph witness is a set in `V`; the conditions are
later connected to the canonical Chapter 1 bijection predicate. -/
structure IsBijectionGraph (G : FiniteFragment V m) (f A B : V) : Prop where
  typed : ∀ p, m p f → ∃ x, m x A ∧ ∃ y, m y B ∧ p = G.orderedPair x y
  total : ∀ x, m x A → ∃ y, m (G.orderedPair x y) f
  singleValued : ∀ x y z, m (G.orderedPair x y) f → m (G.orderedPair x z) f → y = z
  onto : ∀ y, m y B → ∃ x, m (G.orderedPair x y) f
  injective : ∀ x y z, m (G.orderedPair x z) f → m (G.orderedPair y z) f → x = y

/-- **Source:** Jech, Chapter 1, bijection graph domain and range.
**Statement:** The coordinates of a pair in a bijection graph belong to
its specified domain and codomain.
**Proof:** Decode its typed representation and use pair injectivity.
**Formalization:** Keeps internal graph membership explicit. -/
theorem bijectionGraph_pair_typed {f A B x y : V} (hf : F.IsBijectionGraph f A B)
    (hxy : m (F.orderedPair x y) f) : m x A ∧ m y B := by
  obtain ⟨a, ha, b, hb, he⟩ := hf.typed _ hxy
  obtain ⟨he₁, he₂⟩ := F.orderedPair_injective he
  exact ⟨he₁.symm ▸ ha, he₂.symm ▸ hb⟩

/-- **Source:** Jech, Chapter 1, functions; restricted Exercise 2.4 bridge.
**Definition:** An assignment is bijective on the members of two sets.
**Rationale:** Conveniently describes a graph that Replacement will construct.
**Formalization:** This auxiliary predicate is not substituted for internal graphs. -/
def AssignmentBijection (_G : FiniteFragment V m) (g : V → V) (A B : V) : Prop :=
  (∀ x, m x A → m (g x) B) ∧
  (∀ x y, m x A → m y A → g x = g y → x = y) ∧
  (∀ y, m y B → ∃ x, m x A ∧ g x = y)

/-- **Source:** Jech, Chapter 1, Replacement graph construction.
**Definition:** The graph of an assignment on an existing set.
**Rationale:** Replacement over the internal domain collects exactly the pairs of an assignment.
**Formalization:** Uses only the restricted Replacement and Pairing fields. -/
def graph (A : V) (g : V → V) : V := F.image (fun x => F.orderedPair x (g x)) A

/-- **Source:** Jech, Chapter 1, Replacement graph construction.
**Statement:** A pair belongs to the graph precisely when its input is in
the domain and its output is the assigned value.
**Proof:** Decode the image witness and use pair injectivity.
**Formalization:** The graph is an internal set. -/
theorem pair_mem_graph {A x y : V} {g : V → V} :
    m (F.orderedPair x y) (F.graph A g) ↔ m x A ∧ y = g x := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := F.mem_image.mp h
    obtain ⟨he₁, he₂⟩ := F.orderedPair_injective he
    subst a
    exact ⟨ha, he₂⟩
  · rintro ⟨hx, rfl⟩
    exact F.mem_image.mpr ⟨x, hx, rfl⟩

/-- **Source:** Jech, Chapter 1, functions and Replacement; Exercise 2.4 bridge.
**Statement:** A bijective assignment has an internal bijection graph.
**Proof:** The graph membership law gives totality, uniqueness, onto-ness,
and injectivity; its image definition supplies typed pairs.
**Formalization:** No unbounded collection of graph pairs is postulated. -/
theorem graph_bijection {A B : V} {g : V → V} (hg : F.AssignmentBijection g A B) :
    F.IsBijectionGraph (F.graph A g) A B := by
  refine { typed := ?_, total := ?_, singleValued := ?_, onto := ?_, injective := ?_ }
  · intro p hp
    obtain ⟨x, hx, he⟩ := F.mem_image.mp hp
    exact ⟨x, hx, g x, hg.1 x hx, he⟩
  · intro x hx
    exact ⟨g x, F.pair_mem_graph.mpr ⟨hx, rfl⟩⟩
  · intro x y z hy hz
    exact (F.pair_mem_graph.mp hy).2.trans (F.pair_mem_graph.mp hz).2.symm
  · intro y hy
    obtain ⟨x, hx, he⟩ := hg.2.2 y hy
    exact ⟨x, F.pair_mem_graph.mpr ⟨hx, he.symm⟩⟩
  · intro x y z hx hy
    obtain ⟨hxA, hzx⟩ := F.pair_mem_graph.mp hx
    obtain ⟨hyA, hzy⟩ := F.pair_mem_graph.mp hy
    exact hg.2.1 x y hxA hyA (hzx.symm.trans hzy)

/-- **Source:** Jech, Chapter 1, function evaluation; restricted Exercise 2.4 bridge.
**Statement:** An internal bijection graph admits a bijective assignment on
its domain.
**Proof:** Select its uniquely determined output at each domain member;
the graph conditions prove all three assignment properties.
**Formalization:** Values outside the domain are irrelevant and default to empty.
**Axiom note:** Selection of unique outputs adds no set-theoretic Choice premise. -/
theorem assignment_of_bijectionGraph {f A B : V} (hf : F.IsBijectionGraph f A B) :
    ∃ g, F.AssignmentBijection g A B := by
  classical
  let g : V → V := fun x =>
    if h : ∃ y, m (F.orderedPair x y) f then Classical.choose h else F.zero
  have hp : ∀ x, m x A → m (F.orderedPair x (g x)) f := by
    intro x hx
    dsimp [g]
    rw [dite_eq_left (hf.total x hx)]
    exact Classical.choose_spec (hf.total x hx)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x hx
    exact (F.bijectionGraph_pair_typed hf (hp x hx)).2
  · intro x y hx hy he
    apply hf.injective x y (g x) (hp x hx)
    rw [he]
    exact hp y hy
  · intro y hy
    obtain ⟨x, hxy⟩ := hf.onto y hy
    have hx := (F.bijectionGraph_pair_typed hf hxy).1
    exact ⟨x, hx, hf.singleValued x (g x) y (hp x hx) hxy⟩

/-- **Source:** Jech, Chapter 1, bijections; restricted Exercise 2.4 view.
**Definition:** Two carriers have an internal bijection graph.
**Rationale:** Existence of an internal graph expresses equal size without retaining a chosen graph.
**Formalization:** The witness has type `V`. -/
def HasBijection (G : FiniteFragment V m) (A B : V) : Prop :=
  ∃ f, G.IsBijectionGraph f A B

/-- **Source:** Jech, Chapter 1, graph/assignment bridge; Exercise 2.4.
**Statement:** An internal bijection exists exactly when a bijective
assignment exists on the specified members.
**Proof:** Construct a Replacement graph or evaluate the given graph.
**Formalization:** This is the explicit bridge used for finite list enumerations. -/
theorem hasBijection_iff_assignment {A B : V} :
    F.HasBijection A B ↔ ∃ g, F.AssignmentBijection g A B := by
  constructor
  · rintro ⟨f, hf⟩
    exact F.assignment_of_bijectionGraph hf
  · rintro ⟨g, hg⟩
    exact ⟨F.graph A g, F.graph_bijection hg⟩

/-!
## Finite enumerations and internal counting graphs

A finite list can be turned into a set by finitely many applications of
Pairing and Union. If the list has no repetitions, its positions count the
resulting set. Conversely, a bijection from an individual numeral lists
every member of its target exactly once. We prove both directions, so the
external lists used to organize the argument do not replace the book's
graph-based notion of finiteness.

Two lists without repetitions that enumerate the same set have the same
length. This finite counting fact gives a uniquely determined numeral size
for every finite subset. Later Replacement will be applied to that
assignment on the **set of finite subsets of a given set**.
-/

/-- **Source:** Jech, Chapter 1, finite set construction; Exercise 2.4 bridge.
**Definition:** The internal set of entries of an external finite list.
**Rationale:** Finite unions turn a finite external description into a represented internal carrier.
**Formalization:** Uses finite recursion with Empty, Pairing, and Union only. -/
def listSet (G : FiniteFragment V m) : List V → V
  | [] => G.zero
  | x :: xs => G.binaryUnion (G.singleton x) (listSet G xs)

/-- **Source:** Jech, finite set construction; restricted Exercise 2.4 bridge.
**Statement:** Membership in the constructed list set is occurrence in the list.
**Proof:** Finite induction and the binary-union membership law.
**Formalization:** Connects an external finite description to an internal set. -/
theorem mem_listSet (l : List V) (x : V) : m x (F.listSet l) ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨fun h => (F.not_mem_zero x h).elim, fun h => (List.not_mem_nil h).elim⟩
  | cons a l ih =>
    change m x (F.binaryUnion (F.singleton a) (F.listSet l)) ↔ x ∈ a :: l
    rw [F.mem_binaryUnion, F.mem_singleton, ih, List.mem_cons]

/-- **Source:** Jech, finite cardinality; restricted Exercise 2.4 bridge.
**Definition:** A list enumerates exactly the members of a set.
**Rationale:** A list describes the carrier exactly when it contains every member and no other element.
**Formalization:** Repetitions are excluded separately by `List.Nodup`. -/
def Enumerates (_G : FiniteFragment V m) (l : List V) (A : V) : Prop :=
  ∀ x, m x A ↔ x ∈ l

/-- **Source:** Jech, finite cardinality; restricted Exercise 2.4 bridge.
**Definition:** A set has a finite enumeration without repetitions.
**Rationale:** This is auxiliary proof data for finite counting.
**Formalization:** Equivalence to internal numeral bijections is proved below. -/
def ListFinite (G : FiniteFragment V m) (A : V) : Prop :=
  ∃ l : List V, l.Nodup ∧ G.Enumerates l A

/-- **Source:** Jech, finite ordinal counting; restricted Exercise 2.4 view.
**Definition:** A set is counted by an individual numeral when it has an
internal bijection from that numeral.
**Rationale:** Counting by one individually constructed numeral does not require the whole numeral class to be a set.
**Formalization:** The later omega-class identification connects this to
the exercise's definition of finite. -/
def NumeralFinite (G : FiniteFragment V m) (A : V) : Prop :=
  ∃ n : Nat, G.HasBijection (G.numeral n) A

/-- **Source:** Jech, finite ordinals as predecessor sets.
**Definition:** A finite list of all earlier numerals, in reverse order.
**Formalization:** This external list is used only as finite proof machinery. -/
def numeralList (G : FiniteFragment V m) : Nat → List V
  | 0 => []
  | n + 1 => G.numeral n :: numeralList G n

/-- **Source:** Jech, finite ordinals as predecessor sets.
**Statement:** The numeral list enumerates precisely the members of its numeral.
**Proof:** Both constructions add the preceding numeral at each finite step.
**Formalization:** A proved correspondence between external and internal membership. -/
theorem mem_numeralList (n : Nat) (x : V) :
    x ∈ F.numeralList n ↔ m x (F.numeral n) := by
  induction n with
  | zero => exact ⟨fun h => (List.not_mem_nil h).elim, fun h => (F.not_mem_zero x h).elim⟩
  | succ n ih =>
    change x ∈ F.numeral n :: F.numeralList n ↔ m x (F.successor (F.numeral n))
    rw [List.mem_cons, ih, F.mem_successor]
    exact Or.comm

/-- **Source:** Jech, finite ordinal counting.
**Statement:** The list of earlier numerals has the indicated finite length.
**Proof:** Finite induction on its construction.
**Formalization:** An external length calculation only. -/
theorem length_numeralList (n : Nat) : (F.numeralList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (F.numeralList n).length + 1 = n + 1
    rw [ih]

/-- **Source:** Jech, distinct finite ordinals.
**Statement:** The numeral list has no repeated entries.
**Proof:** The next numeral does not belong to itself, so it is absent
from the earlier-numeral list.
**Formalization:** Uses the already proved local irreflexivity. -/
theorem numeralList_nodup (n : Nat) : (F.numeralList n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    apply List.nodup_cons.mpr
    exact ⟨fun h => F.numeral_not_mem_self n ((F.mem_numeralList n _).mp h), ih⟩

/-- **Source:** Jech, finite counting; restricted Exercise 2.4 graph bridge.
**Definition:** Read a finite list at the index named by an internal numeral,
using empty outside the list's index domain.
**Rationale:** Describes a total assignment whose relevant part is a counting map.
**Formalization:** Numeral injectivity guarantees the unique valid index. -/
noncomputable def listValue (l : List V) (x : V) : V := by
  classical
  exact if h : ∃ i, i < l.length ∧ x = F.numeral i then
    l[Classical.choose h]'(Classical.choose_spec h).1
  else F.zero

/-- **Source:** Jech, finite counting; restricted Exercise 2.4 graph bridge.
**Statement:** At a valid numeral index, the list assignment returns that entry.
**Proof:** Uniqueness of the numeral index identifies the selected index.
**Formalization:** The outside-domain totalization does not enter the claim. -/
theorem listValue_numeral (l : List V) (i : Nat) (hi : i < l.length) :
    F.listValue l (F.numeral i) = l[i]'hi := by
  classical
  have h : ∃ j, j < l.length ∧ F.numeral i = F.numeral j := ⟨i, hi, rfl⟩
  unfold listValue
  rw [dite_eq_left h]
  have he : Classical.choose h = i :=
    (F.numeral_injective (Classical.choose_spec h).2).symm
  simp only [he]

/-- **Source:** Jech, finite cardinality; restricted Exercise 2.4 graph bridge.
**Statement:** A finite set counted by an internal numeral has a duplicate-free
finite enumeration.
**Proof:** Evaluate the counting graph on the numeral list; injectivity
prevents repetitions and onto-ness ensures every target member occurs.
**Formalization:** Uses the proved graph/assignment bridge. -/
theorem listFinite_of_numeralFinite {A : V} (hA : F.NumeralFinite A) : F.ListFinite A := by
  obtain ⟨n, hn⟩ := hA
  obtain ⟨g, hg⟩ := F.hasBijection_iff_assignment.mp hn
  refine ⟨(F.numeralList n).map g, ?_, ?_⟩
  · change List.Pairwise (fun x y => x ≠ y) ((F.numeralList n).map g)
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (F.numeralList_nodup n)
    intro x y hx hy hne he
    exact hne (hg.2.1 x y ((F.mem_numeralList n x).mp hx)
      ((F.mem_numeralList n y).mp hy) he)
  · intro y
    constructor
    · intro hy
      obtain ⟨x, hx, he⟩ := hg.2.2 y hy
      exact List.mem_map.mpr ⟨x, (F.mem_numeralList n x).mpr hx, he⟩
    · intro hy
      obtain ⟨x, hx, he⟩ := List.mem_map.mp hy
      exact he ▸ hg.1 x ((F.mem_numeralList n x).mp hx)

/-- **Source:** Jech, finite cardinality; restricted Exercise 2.4 graph bridge.
**Statement:** A duplicate-free finite enumeration supplies an internal
bijection from its length numeral.
**Proof:** Assign each numeral index the corresponding list entry, prove
bijectivity, and take its Replacement graph.
**Formalization:** Constructs the required internal counting graph explicitly. -/
theorem numeralFinite_of_listFinite {A : V} (hA : F.ListFinite A) : F.NumeralFinite A := by
  obtain ⟨l, hnd, hl⟩ := hA
  refine ⟨l.length, F.hasBijection_iff_assignment.mpr ⟨F.listValue l, ?_, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := (F.mem_numeral l.length).mp hx
    rw [F.listValue_numeral l i hi]
    exact (hl _).mpr (List.getElem_mem hi)
  · intro x y hx hy he
    obtain ⟨i, hi, rfl⟩ := (F.mem_numeral l.length).mp hx
    obtain ⟨j, hj, rfl⟩ := (F.mem_numeral l.length).mp hy
    rw [F.listValue_numeral l i hi, F.listValue_numeral l j hj] at he
    exact congrArg F.numeral (hnd.eq_of_getElem_eq hi hj he)
  · intro y hy
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem ((hl y).mp hy)
    refine ⟨F.numeral i, F.numeral_mem_of_lt hi, ?_⟩
    rw [F.listValue_numeral l i hi]
    exact he

/-- **Source:** Jech, finite cardinality; restricted Exercise 2.4 representation bridge.
**Statement:** Internal numeral finiteness and duplicate-free finite
enumerability are equivalent.
**Proof:** Evaluate an internal counting graph or construct one from the list.
**Formalization:** Makes the finite-list machinery faithful to internal bijections. -/
theorem numeralFinite_iff_listFinite {A : V} : F.NumeralFinite A ↔ F.ListFinite A :=
  ⟨F.listFinite_of_numeralFinite, F.numeralFinite_of_listFinite⟩

/-- **Source:** Jech, finite cardinality uniqueness; Exercise 2.4 size assignment.
**Statement:** Two duplicate-free enumerations of one set have the same length.
**Proof:** Each list includes in the other; finite-list cardinal bounds give
both length inequalities.
**Formalization:** Uses Lean's proved finite pigeonhole inequality, not an
internal infinite set. -/
theorem enumeration_length_unique {A : V} {l k : List V} (hl : l.Nodup) (hk : k.Nodup)
    (hlA : F.Enumerates l A) (hkA : F.Enumerates k A) : l.length = k.length := by
  apply Nat.le_antisymm
  · exact hl.length_le_of_subset (fun x hx => (hkA x).mp ((hlA x).mpr hx))
  · exact hk.length_le_of_subset (fun x hx => (hlA x).mp ((hkA x).mpr hx))

/-- **Source:** Jech, Chapter 2, Exercise 2.4 hint, finite-subset sizes.
**Definition:** The unique external length of a finite enumeration, with zero
as an irrelevant default on sets without one.
**Rationale:** Its internal numeral will be the value of the Replacement map.
**Formalization:** This definition does not claim that all external lengths
form an internal set. -/
noncomputable def listCardinality (A : V) : Nat := by
  classical
  exact if h : F.ListFinite A then (Classical.choose h).length else 0

/-- **Source:** Jech, Chapter 2, Exercise 2.4 hint, well-defined finite size.
**Statement:** The chosen finite cardinality equals the length of every
duplicate-free enumeration of the set.
**Proof:** Compare the chosen enumeration with the supplied one.
**Formalization:** Removes dependence on the implementation-level selection. -/
theorem listCardinality_eq {A : V} {l : List V} (hl : l.Nodup) (hA : F.Enumerates l A) :
    F.listCardinality A = l.length := by
  classical
  have hex : F.ListFinite A := ⟨l, hl, hA⟩
  unfold listCardinality
  rw [dite_eq_left hex]
  exact F.enumeration_length_unique (Classical.choose_spec hex).1 hl
    (Classical.choose_spec hex).2 hA

end FiniteFragment
end Jech.Foundations
