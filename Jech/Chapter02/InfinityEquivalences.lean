import Jech.Foundations.FiniteFragmentCounting
import Jech.Chapter02.Limits
import Jech.Chapter01.Finiteness

/-!
# Exercise 2.4: three forms of Infinity

**Statement.** Work without the Axiom of Infinity. If a nonzero limit
ordinal exists, let $\omega$ be the least one; otherwise let $\omega$ be
the class of all ordinals. Prove that the following are equivalent:

1. An inductive set exists.
2. An infinite set exists.
3. The class $\omega$ is represented by a set.

Here an inductive set contains $0$ and is closed under successor. A finite
set has a bijection with an ordinal in the specified class $\omega$; an
infinite set has no such finite counting. The distinction between a class
and a set is essential: without Infinity, the construction of each
individual numeral does not itself collect all numerals into one set.

The restricted proof works on the same carrier and uses no Infinity
or universe tower. Least-element induction and counting take place on
the actual ordinals of the conditional class. The construction is in
`FiniteFragmentCounting.lean`, and this section gives the comparison with
externally indexed numerals and the full ConLeche universe. The restricted
Separation and Replacement schemata accept Lean predicates and assignments.
The restricted result is about that semantic fragment.

<details class="proof" markdown="1">
<summary>Solution</summary>

An inductive set contains every member of the conditional class
$\omega$ by least-element induction. If a finite ordinal $n$ counted
the inductive set, the inverse bijection would restrict to an injection
of $n+1$ into $n$. The finite ordinal counting theorem rules this out.

For an infinite set, every class ordinal counts some finite subset.
Start with the empty subset and adjoin a point at each successor step.
A finite subset cannot exhaust an infinite set. Separation from the
power set gives all the finite subsets, and Replacement collects their
unique ordinal sizes. That collection represents the class $\omega$.

Finally, a set representing the class contains zero and is closed under
successor by the class induction laws. It is therefore inductive.

</details>

## The class of individually constructed numerals

Write $\bar n$ for the internal set obtained by starting at the explicit
empty set and taking successor $n$ times, where $n$ is an external finite
index. The restricted development has already proved that these sets are
distinct ordinals and that $\bar i\in\bar j$ exactly when $i<j$.

If one set contains all the $\bar n$, Separation forms the set consisting
of exactly them. An inductive set is one possible bound, since finite
induction puts every $\bar n$ inside it. Conversely, a set consisting of
all the numerals is itself inductive.
-/

namespace Jech.Foundations.FiniteFragment

universe u
variable {V : Type u} {m : V → V → Prop} (F : FiniteFragment V m)

/-- **Source:** Jech, Chapter 2, finite ordinals and Exercise 2.4, pp. 20, 26.
**Definition:** The class of individually constructed finite numerals.
**Rationale:** Its members exist separately before it is known to be a set.
**Formalization:** External indexing describes a class, not an internal image of `Nat`. -/
def NumeralClass (G : FiniteFragment V m) (x : V) : Prop := ∃ n, x = G.numeral n

/-- **Source:** Jech, Chapter 2, Exercise 2.4, individual finite induction.
**Statement:** Every numeral belongs to any inductive set.
**Proof:** Finite induction using the two defining closure conditions.
**Formalization:** Does not require a set of all external indices. -/
theorem numeral_mem_inductive {I : V} (hI : F.IsInductive I) :
    ∀ n, m (F.numeral n) I := by
  intro n
  induction n with
  | zero => exact hI.1
  | succ n ih => exact hI.2 (F.numeral n) ih

/-- **Source:** Jech, Chapter 2, Exercise 2.4, bounding the numeral class.
**Statement:** If a set contains every numeral, the numeral class is a set.
**Proof:** Separate the numeral predicate from the given bound.
**Formalization:** Uses only restricted Separation, with no external-Nat image. -/
theorem numeralClass_set_of_bound {A : V} (hA : ∀ n, m (F.numeral n) A) :
    F.IsSetClass F.NumeralClass := by
  refine ⟨F.sep A F.NumeralClass, ?_⟩
  intro x
  constructor
  · intro hx
    exact (F.mem_sep.mp hx).2
  · rintro ⟨n, rfl⟩
    exact F.mem_sep.mpr ⟨hA n, n, rfl⟩

/-- **Source:** Jech, Chapter 2, Exercise 2.4, inductive numeral collection.
**Statement:** A set representing exactly the numeral class is inductive.
**Proof:** Zero is the zeroth numeral and successor takes each numeral to
the next one.
**Formalization:** The conclusion is about an actual representing set. -/
theorem represents_numerals_inductive {W : V} (hW : F.Represents F.NumeralClass W) :
    F.IsInductive W := by
  refine ⟨(hW F.zero).mpr ⟨0, rfl⟩, ?_⟩
  intro x hx
  obtain ⟨n, rfl⟩ := (hW x).mp hx
  exact (hW (F.successor (F.numeral n))).mpr ⟨n + 1, rfl⟩

/-!
## Why this is the exercise's class omega

The numeral class must be connected to the conditional definition in the
exercise. If it is represented by a set $W$, that set is a transitive set
of numerals with the usual membership well-order. It is nonzero, is not a
successor, and is contained in every nonzero limit ordinal. It is therefore
the least nonzero limit ordinal.

In the other direction, any nonzero limit ordinal contains all numerals.
It cannot equal a numeral: zero is excluded, and every positive numeral is
a successor. Hence it gives a bound from which Separation constructs $W$.

Finally, if no nonzero limit ordinal exists, every ordinal is a numeral.
Indeed, an ordinal not equal to any numeral would contain every numeral;
Separation would then produce the nonzero limit $W$, a contradiction.
Thus the numeral class agrees with the class specified in the exercise in
both cases, including the case where it is the entire ordinal class.

<details class="proof" markdown="1">
<summary>Proof of the omega-class identification</summary>

For a set $W$ of all numerals, transitivity and the strict order laws follow
from the numeral membership calculation. A nonempty subset of $W$ has a
least member by choosing the least external index of one of its members.
If $W$ were the successor of $a$, then $a\in W$ would make $a$ a numeral
$\bar n$. This would identify $W$ with $\overline{n+1}$, even though
$\overline{n+1}$ itself belongs to $W$, contradicting numeral irreflexivity.

For a nonzero limit $L$, zero belongs to $L$. The next numeral after a
numeral already in $L$ is an ordinal subset of $L$. It cannot equal $L$,
which is a limit; a proper ordinal subset is a member. Finite induction
therefore puts every numeral into $L$. This proves both the needed bound
and leastness of $W$.

If no nonzero limit exists, the same bounded-numeral construction rules
out any ordinal outside the numeral class. These two cases prove the exact
conditional class identification.

</details>
-/

/-- **Source:** Jech, Chapter 2, Exercise 2.4, represented numeral ordinal.
**Statement:** A set of exactly the numerals is an ordinal.
**Proof:** Use the numerical membership characterization and least external
indices for the well-order condition.
**Formalization:** The representing set is an explicit hypothesis, not an
Infinity assumption smuggled into the fragment. -/
theorem represents_numerals_ordinal {W : V} (hW : F.Represents F.NumeralClass W) :
    F.IsOrdinal W := by
  refine ⟨?_, ?_⟩
  · intro x y hx hy
    obtain ⟨n, rfl⟩ := (hW x).mp hx
    obtain ⟨k, _, he⟩ := (F.mem_numeral n).mp hy
    exact (hW y).mpr ⟨k, he⟩
  · refine { irrefl := ?_, trans := ?_, trichotomy := ?_, least := ?_ }
    · intro x hx
      obtain ⟨n, rfl⟩ := (hW x).mp hx
      exact F.numeral_not_mem_self n
    · intro x y z hx hy hz hxy hyz
      obtain ⟨i, rfl⟩ := (hW x).mp hx
      obtain ⟨j, rfl⟩ := (hW y).mp hy
      obtain ⟨k, rfl⟩ := (hW z).mp hz
      exact F.numeral_mem_of_lt (Nat.lt_trans (F.numeral_mem_iff.mp hxy) (F.numeral_mem_iff.mp hyz))
    · intro x y hx hy
      obtain ⟨i, rfl⟩ := (hW x).mp hx
      obtain ⟨j, rfl⟩ := (hW y).mp hy
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact Or.inl (F.numeral_mem_of_lt h)
      · exact Or.inr (Or.inl (congrArg F.numeral h))
      · exact Or.inr (Or.inr (F.numeral_mem_of_lt h))
    · intro B hB hne
      obtain ⟨x, hx⟩ := hne
      obtain ⟨i, he⟩ := (hW x).mp (hB x hx)
      obtain ⟨k, hk, hmin⟩ := exists_least_nat (fun j => m (F.numeral j) B) ⟨i, he ▸ hx⟩
      refine ⟨F.numeral k, hk, ?_⟩
      intro y hy
      obtain ⟨j, rfl⟩ := (hW y).mp (hB y hy)
      rcases Nat.lt_or_eq_of_le (hmin j hy) with h | h
      · exact Or.inr (F.numeral_mem_of_lt h)
      · exact Or.inl (congrArg F.numeral h.symm)

/-- **Source:** Jech, Chapter 2, Exercise 2.4, least-limit construction.
**Statement:** A set of exactly the numerals is a nonzero limit ordinal.
**Proof:** It contains zero; being a successor would make it a numeral
that contains itself.
**Formalization:** No ambient omega or Infinity theorem is used. -/
theorem represents_numerals_nonzeroLimit {W : V} (hW : F.Represents F.NumeralClass W) :
    F.IsNonzeroLimit W := by
  refine ⟨⟨F.represents_numerals_ordinal hW, ?_⟩, ?_⟩
  · intro B _ he
    have hBW : m B W := he.symm ▸ F.self_mem_successor B
    obtain ⟨n, hn⟩ := (hW B).mp hBW
    have hself := (hW (F.numeral (n + 1))).mpr ⟨n + 1, rfl⟩
    rw [he, hn] at hself
    exact F.numeral_not_mem_self (n + 1) hself
  · intro he
    exact F.not_mem_zero F.zero (he ▸ (hW F.zero).mpr ⟨0, rfl⟩)

/-- **Source:** Jech, Chapter 2, Exercise 2.4, bounding by a nonzero limit.
**Statement:** Every nonzero limit ordinal contains every numeral.
**Proof:** It is neither zero nor a positive successor numeral, so the
restricted ordinal comparison argument applies.
**Formalization:** Does not presuppose a least nonzero limit exists. -/
theorem nonzeroLimit_contains_numerals {L : V} (hL : F.IsNonzeroLimit L) :
    ∀ n, m (F.numeral n) L := by
  apply F.ordinal_contains_all_numerals hL.1.1
  intro n
  cases n with
  | zero => exact hL.2
  | succ n => exact hL.1.2 (F.numeral n) (F.numeral_ordinal n)

/-- **Source:** Jech, Chapter 2, Exercise 2.4, least-limit construction.
**Statement:** A set of all numerals is the least nonzero limit ordinal.
**Proof:** It is a nonzero limit, and every other such limit contains all
of its numeral members.
**Formalization:** Leastness is proved with respect to internal inclusion. -/
theorem represents_numerals_leastLimit {W : V} (hW : F.Represents F.NumeralClass W) :
    F.IsLeastNonzeroLimit W := by
  refine ⟨F.represents_numerals_nonzeroLimit hW, ?_⟩
  intro L hL x hx
  obtain ⟨n, rfl⟩ := (hW x).mp hx
  exact F.nonzeroLimit_contains_numerals hL n

/-- **Source:** Jech, Chapter 2, Exercise 2.4, existence of the least limit.
**Statement:** If any nonzero limit exists, the numeral class is represented
by a set.
**Proof:** Such a limit bounds all numerals, so Separation applies.
**Formalization:** The argument makes no appeal to an already constructed omega. -/
theorem numeralClass_set_of_nonzeroLimit {L : V} (hL : F.IsNonzeroLimit L) :
    F.IsSetClass F.NumeralClass :=
  F.numeralClass_set_of_bound (F.nonzeroLimit_contains_numerals hL)

/-- **Source:** Jech, Chapter 2, Exercise 2.4, the least-limit branch.
**Statement:** Every least nonzero limit represents exactly the numeral class.
**Proof:** Construct the numeral set using that limit as a bound; both
leastness properties give equality.
**Formalization:** Also ensures uniqueness of the least-limit witness. -/
theorem leastLimit_represents_numerals {L : V} (hL : F.IsLeastNonzeroLimit L) :
    F.Represents F.NumeralClass L := by
  obtain ⟨W, hW⟩ := F.numeralClass_set_of_nonzeroLimit hL.1
  have hWL := F.represents_numerals_leastLimit hW
  have he : L = W := F.subset_antisymm (hL.2 W hWL.1) (hWL.2 L hL.1)
  exact he.symm ▸ hW

/-- **Source:** Jech, Chapter 2, Exercise 2.4, the no-limit branch.
**Statement:** If no nonzero limit ordinal exists, every ordinal is a numeral.
**Proof:** A non-numeral ordinal would bound all numerals and hence yield
a represented numeral set, which is a nonzero limit.
**Formalization:** Establishes the otherwise-Ord clause rather than assuming it. -/
theorem ordinal_numeral_of_no_nonzeroLimit
    (hn : ¬ ∃ L, F.IsNonzeroLimit L) {A : V} (hA : F.IsOrdinal A) : F.NumeralClass A := by
  classical
  apply Classical.byContradiction
  intro hnot
  have hne : ∀ n, A ≠ F.numeral n := fun n he => hnot ⟨n, he⟩
  obtain ⟨W, hW⟩ := F.numeralClass_set_of_bound (F.ordinal_contains_all_numerals hA hne)
  exact hn ⟨W, F.represents_numerals_nonzeroLimit hW⟩

/-- **Source:** Jech, Chapter 2, Exercise 2.4, p. 26, exact omega-class identification.
**Statement:** The exercise's conditional omega class consists precisely of
the individually constructed numerals.
**Proof:** If a nonzero limit exists, its least representative is the numeral
set; otherwise every ordinal is a numeral.
**Formalization:** Both branches of the printed definition are proved from
the restricted axioms alone. -/
theorem omegaClass_iff_numeral {x : V} : F.OmegaClass x ↔ F.NumeralClass x := by
  classical
  constructor
  · rintro (⟨L, hL, hx⟩ | ⟨hn, hx⟩)
    · exact (F.leastLimit_represents_numerals hL x).mp hx
    · exact F.ordinal_numeral_of_no_nonzeroLimit hn hx
  · intro hx
    by_cases hex : ∃ L, F.IsNonzeroLimit L
    · obtain ⟨L, hL⟩ := hex
      obtain ⟨W, hW⟩ := F.numeralClass_set_of_nonzeroLimit hL
      exact Or.inl ⟨W, F.represents_numerals_leastLimit hW, (hW x).mpr hx⟩
    · obtain ⟨n, rfl⟩ := hx
      exact Or.inr ⟨hex, F.numeral_ordinal n⟩

/-!
## External finite enumeration comparisons

The conditional omega class indexes the internal counting proof in
the restricted fragment. Its identification with the numeral class
also gives comparison theorems for the earlier external finite-index
and list presentations of the same sets.
-/

/-- **Source:** Jech, Chapter 2, Exercise 2.4, finite-ordinal identification.
**Statement:** The exercise's finiteness predicate is equivalent to being
counted by an individually constructed numeral.
**Proof:** Substitute the proved identification of the omega class.
**Formalization:** No numeral-set existence assumption enters this equivalence. -/
theorem finiteSet_iff_numeralFinite {X : V} : F.FiniteSet X ↔ F.NumeralFinite X := by
  constructor
  · rintro ⟨n, hn, hbij⟩
    obtain ⟨k, he⟩ := F.omegaClass_iff_numeral.mp hn
    subst n
    exact ⟨k, hbij⟩
  · rintro ⟨k, hbij⟩
    exact ⟨F.numeral k, F.omegaClass_iff_numeral.mpr ⟨k, rfl⟩, hbij⟩

/-- **Source:** Jech, Chapter 2, Exercise 2.4, finite-enumeration bridge.
**Statement:** The exercise's graph-based finite sets are exactly those
with duplicate-free finite enumerations.
**Proof:** Combine numeral-class identification with the internal graph/list bridge.
**Formalization:** The external list characterization is a comparison to internal counting. -/
theorem finiteSet_iff_listFinite {X : V} : F.FiniteSet X ↔ F.ListFinite X :=
  F.finiteSet_iff_numeralFinite.trans F.numeralFinite_iff_listFinite

/-- **Source:** Jech, Chapter 2, Exercise 2.4(ii) implies (iii), p. 26.
**Statement:** An infinite set has finite lists of distinct members of
every external finite length.
**Proof:** Extend an existing list by a member outside it; otherwise that
list would enumerate the whole set.
**Formalization:** Each list is constructed by finite induction; no infinite
sequence or choice function on external naturals is collected as a set. -/
theorem infinite_has_finite_lists {X : V} (hX : F.InfiniteSet X) :
    ∀ n, ∃ l : List V, l.Nodup ∧ l.length = n ∧ ∀ x, x ∈ l → m x X := by
  classical
  have hXL : ¬ F.ListFinite X := fun h => hX (F.finiteSet_iff_listFinite.mpr h)
  intro n
  induction n with
  | zero =>
    exact ⟨[], List.nodup_nil, rfl, fun _ hx => (List.not_mem_nil hx).elim⟩
  | succ n ih =>
    obtain ⟨l, hl, hlen, hsub⟩ := ih
    have hex : ∃ x, m x X ∧ ¬ x ∈ l := by
      apply Classical.byContradiction
      intro hn
      apply hXL
      refine ⟨l, hl, ?_⟩
      intro x
      constructor
      · intro hx
        apply Classical.byContradiction
        intro hnot
        exact hn ⟨x, hx, hnot⟩
      · exact hsub x
    obtain ⟨x, hx, hnot⟩ := hex
    refine ⟨x :: l, List.nodup_cons.mpr ⟨hnot, hl⟩, ?_, ?_⟩
    · change l.length + 1 = n + 1
      rw [hlen]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hsub y hy

/-- **Source:** Jech, Chapter 2, Exercise 2.4(ii) implies (iii), p. 26.
**Statement:** The ordinal sizes of finite subsets of an infinite set represent the
external numeral class as well as the conditional omega class.
**Proof:** Apply the internal counting theorem and then identify the two classes.
**Formalization:** The comparison retains the existing numeral-class predicate. -/
theorem finiteSubsetSizes_represents {X : V} (hX : F.InfiniteSet X) :
    F.Represents F.NumeralClass (F.finiteSubsetSizes X) := by
  intro z
  exact (F.finiteSubsetSizes_represents_omegaClass hX z).trans F.omegaClass_iff_numeral

end Jech.Foundations.FiniteFragment

/-!
## Connecting the restricted argument to the original development

The restricted equivalence connects to the original universe by using
the canonical ConLeche operations on the same carrier and membership
relation. The individual numerals
agree with `vnat`; ordinalhood and limit ordinalhood agree with the Chapter
2 definitions; internal counting agrees with the Chapter 1 bijection-based
notion; and the exercise's omega class agrees with membership in the
canonical `omega`.

This instantiation uses ConLeche's concrete empty set and Separation,
whose documented construction has a stronger bootstrap. That dependency
belongs to this connecting instantiation. It is absent from the
restricted equivalence theorem, whose type and proof depend only on the explicit
finite-fragment fields. The distinction is visible to the dependency audit.
-/

namespace Jech.Foundations

open ConLeche ConLeche.SetTheory

universe u

/-- **Source:** Project foundation bridge for Jech, Chapter 2, Exercise 2.4.
**Definition:** The restricted finite-axiom view obtained from the canonical
ConLeche operations on the same carrier and membership.
**Rationale:** Connects the independently proved restricted theorem to the
rest of the formalization without replacing the primitive universe.
**Formalization:** No ordinal or finiteness theorem is assumed as a field.
**Axiom note:** This instantiation inherits the canonical empty/Separation
bootstrap; the restricted theorem proved above does not depend on this bridge. -/
noncomputable def conLecheFiniteFragment (V : Type u) [SetTheory V] :
    FiniteFragment V (Mem (V := V)) where
  ext := SetTheory.ext
  zero := empty
  not_mem_zero := not_mem_empty
  pair := upair
  mem_pair := mem_upair
  union := sUnion
  mem_union := mem_sUnion
  power := power
  mem_power := mem_power
  sep := sep
  mem_sep := mem_sep
  image := image
  mem_image := mem_image

variable {V : Type u} [SetTheory V]

/-- **Source:** Restricted/canonical representation bridge for Exercise 2.4.
**Statement:** Every restricted numeral is the corresponding canonical `vnat`.
**Proof:** Both use the same empty set and the same successor operation.
**Formalization:** Equality holds in the original ConLeche carrier. -/
theorem conLecheFragment_numeral (n : Nat) :
    (conLecheFiniteFragment V).numeral n = (vnat n : V) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change vsucc ((conLecheFiniteFragment V).numeral n) = vsucc (vnat n)
    rw [ih]

/-- **Source:** Restricted/canonical representation bridge for Exercise 2.4.
**Statement:** Restricted ordinalhood is exactly canonical Chapter 2 ordinalhood.
**Proof:** The transitivity conditions coincide, and the well-order fields
transfer unchanged in both directions.
**Formalization:** Confirms that the fragment has not substituted another
primitive ordinal representation. -/
theorem conLecheFragment_ordinal_iff {A : V} :
    (conLecheFiniteFragment V).IsOrdinal A ↔ Jech.Chapter02.IsOrdinal A := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    exact {
      irrefl := h.2.irrefl
      trans := h.2.trans
      trichotomy := h.2.trichotomy
      least := h.2.least }
  · intro h
    refine ⟨h.1, ?_⟩
    exact {
      irrefl := h.2.irrefl
      trans := h.2.trans
      trichotomy := h.2.trichotomy
      least := h.2.least }

/-- **Source:** Restricted/canonical representation bridge for Exercise 2.4.
**Statement:** Restricted limit ordinalhood is exactly canonical limit ordinalhood.
**Proof:** Ordinalhood agrees, and the successor operations are definitionally equal.
**Formalization:** Both predicates retain zero as a limit. -/
theorem conLecheFragment_limit_iff {A : V} :
    (conLecheFiniteFragment V).IsLimitOrdinal A ↔ Jech.Chapter02.IsLimitOrdinal A := by
  constructor
  · rintro ⟨hA, hn⟩
    refine ⟨conLecheFragment_ordinal_iff.mp hA, ?_⟩
    intro B hB
    exact hn B (conLecheFragment_ordinal_iff.mpr hB)
  · rintro ⟨hA, hn⟩
    refine ⟨conLecheFragment_ordinal_iff.mpr hA, ?_⟩
    intro B hB
    exact hn B (conLecheFragment_ordinal_iff.mp hB)

/-- **Source:** Restricted/canonical representation bridge for Exercise 2.4(i).
**Statement:** The two inductive-set predicates agree.
**Proof:** They use the same zero and successor constructions.
**Formalization:** A definitional equality of the two conditions. -/
theorem conLecheFragment_inductive_iff {I : V} :
    (conLecheFiniteFragment V).IsInductive I ↔ Inductive I := Iff.rfl

/-- **Source:** Restricted/canonical representation bridge for Exercise 2.4.
**Statement:** The exercise's conditional omega class is membership in the
canonical set `omega` under the full ConLeche instantiation.
**Proof:** Both classes consist exactly of the same individual numerals.
**Formalization:** The restricted class identification was proved before this
use of the full interface's canonical omega construction. -/
theorem conLecheFragment_omegaClass_iff {x : V} :
    (conLecheFiniteFragment V).OmegaClass x ↔ x ∈ˢ (omega : V) := by
  rw [(conLecheFiniteFragment V).omegaClass_iff_numeral, mem_omega_iff]
  constructor
  · rintro ⟨n, he⟩
    exact ⟨n, he.trans (conLecheFragment_numeral n)⟩
  · rintro ⟨n, he⟩
    exact ⟨n, he.trans (conLecheFragment_numeral n).symm⟩

/-- **Source:** Restricted/canonical graph bridge for Exercise 2.4.
**Statement:** A restricted internal bijection exists exactly when the
canonical Chapter 1 counting graph exists between the same two sets.
**Proof:** Both internal graph notions are equivalent to a bijective
assignment on the given members.
**Formalization:** Graph existence, not merely an unverified external
cardinality interpretation, is connected in both directions. -/
theorem conLecheFragment_hasBijection_iff {A B : V} :
    (conLecheFiniteFragment V).HasBijection A B ↔ Jech.Chapter01.HasSize B A := by
  rw [(conLecheFiniteFragment V).hasBijection_iff_assignment,
    Jech.Chapter01.hasSize_iff_equinumerous]
  rfl

/-- **Source:** Restricted/canonical representation bridge for Exercise 2.4(ii).
**Statement:** Restricted source finiteness agrees exactly with the canonical
Chapter 1 finite-set predicate.
**Proof:** Transfer the omega-member label and its internal counting bijection.
**Formalization:** Preserves the original graph-based finite definition. -/
theorem conLecheFragment_finiteSet_iff {X : V} :
    (conLecheFiniteFragment V).FiniteSet X ↔ Jech.Chapter01.FiniteSet X := by
  constructor
  · rintro ⟨n, hn, hbij⟩
    exact ⟨n, conLecheFragment_omegaClass_iff.mp hn,
      conLecheFragment_hasBijection_iff.mp hbij⟩
  · rintro ⟨n, hn, hbij⟩
    exact ⟨n, conLecheFragment_omegaClass_iff.mpr hn,
      conLecheFragment_hasBijection_iff.mpr hbij⟩

/-- **Source:** Restricted/canonical representation bridge for Exercise 2.4(ii).
**Statement:** Restricted infinitude agrees with canonical Chapter 1 infinitude.
**Proof:** Negate the proved equivalence of the finite predicates.
**Formalization:** The same sets and graph-based finite notion occur on both sides. -/
theorem conLecheFragment_infiniteSet_iff {X : V} :
    (conLecheFiniteFragment V).InfiniteSet X ↔ Jech.Chapter01.InfiniteSet X :=
  not_congr conLecheFragment_finiteSet_iff

end Jech.Foundations

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Foundations

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 2, Exercise 2.4, p. 26; canonical instantiation.
**Statement:** In the project's original universe, existence of an inductive
set, existence of an infinite set, and representability of the natural-number
class satisfy the restricted equivalence proved above.
**Proof:** Instantiate the finite-fragment theorem and use the explicit
connecting theorems for inductive sets, finite counting, and omega membership.
**Formalization:** This corollary connects the result to the existing chapter API.
**Axiom note:** The without-Infinity result is the separate generic theorem
`FiniteFragment.infinity_equivalences_without_infinity`; this instantiation
inherits the full interface and its documented bootstrap. -/
theorem infinity_equivalences :
    ((∃ I : V, Inductive I) ↔ ∃ X : V, InfiniteSet X) ∧
    ((∃ I : V, Inductive I) ↔ ∃ W : V, ∀ x, x ∈ˢ W ↔ x ∈ˢ (omega : V)) := by
  let F := conLecheFiniteFragment V
  have h := F.infinity_equivalences_without_infinity
  have hi : (∃ I, F.IsInductive I) ↔ ∃ I : V, Inductive I := by
    constructor
    · rintro ⟨I, hI⟩
      exact ⟨I, conLecheFragment_inductive_iff.mp hI⟩
    · rintro ⟨I, hI⟩
      exact ⟨I, conLecheFragment_inductive_iff.mpr hI⟩
  have hx : (∃ X, F.InfiniteSet X) ↔ ∃ X : V, InfiniteSet X := by
    constructor
    · rintro ⟨X, hX⟩
      exact ⟨X, conLecheFragment_infiniteSet_iff.mp hX⟩
    · rintro ⟨X, hX⟩
      exact ⟨X, conLecheFragment_infiniteSet_iff.mpr hX⟩
  have hw : F.IsSetClass F.OmegaClass ↔ ∃ W : V, ∀ x, x ∈ˢ W ↔ x ∈ˢ (omega : V) := by
    constructor
    · rintro ⟨W, hW⟩
      exact ⟨W, fun x => (hW x).trans conLecheFragment_omegaClass_iff⟩
    · rintro ⟨W, hW⟩
      exact ⟨W, fun x => (hW x).trans conLecheFragment_omegaClass_iff.symm⟩
  exact ⟨hi.symm.trans (h.1.trans hx), hi.symm.trans (h.2.trans hw)⟩

end Jech.Chapter02
