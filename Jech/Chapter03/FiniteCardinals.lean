import Jech.Chapter03.InitialOrdinals
import Jech.Chapter02.InfinityEquivalences
import Jech.Chapter02.CantorNormalFormBridge

/-!
# Finite cardinals and the first infinite cardinal

A finite counting bijection labels every member of a set with exactly one
index in a natural ordinal. An injection between two natural ordinals
forces inclusion of the source in the target. To see this, remove the
last source index and free its image. If an earlier index mapped to the
last target point, send that earlier index to the freed point. This gives
an injection between the predecessors, to which induction applies.
Injections in both directions therefore force the counting ordinals to
be equal.

Consequently every natural ordinal is already the least ordinal of its
cardinality. In the terminology of this chapter, every natural ordinal is
a **cardinal**, and these are precisely the finite cardinal numbers.

The ordinal $\omega$ is also a cardinal. A bijection between $\omega$ and
one of its members would make $\omega$ finite, contrary to Chapter 1.
Thus $\omega$ is the first infinite cardinal. More generally, an ordinal
is infinite exactly when it contains every natural ordinal.

Exercise 2.4 also permits comparison with duplicate-free finite
enumerations. The list and numeral formulations below record those
comparisons for callers that present finite sets in this way.
-/

namespace Jech.Chapter03

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Foundations

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 3, finite cardinal agreement, p. 27.
**Statement:** A set is finite exactly when it has a duplicate-free finite
list enumerating all its members.
**Proof:** Instantiate the restricted internal-graph/list bridge and its
canonical finiteness connection from Exercise 2.4.
**Formalization:** The public finite predicate remains graph-based. -/
theorem finiteSet_iff_finite_list {A : V} :
    FiniteSet A ↔ ∃ l : List V, l.Nodup ∧ ∀ x, x ∈ˢ A ↔ x ∈ l :=
  conLecheFragment_finiteSet_iff.symm.trans
    (conLecheFiniteFragment V).finiteSet_iff_listFinite

/-- **Source:** Jech, Chapter 3, finite cardinal agreement, p. 27.
**Statement:** The internal numeral `vnat n` has a duplicate-free enumeration
of external length `n`.
**Proof:** Use the previously constructed list of its numeral predecessors.
**Formalization:** The membership equivalence is proved rather than assumed. -/
theorem vnat_enumeration (n : Nat) :
    ∃ l : List V, l.Nodup ∧ l.length = n ∧ ∀ x, x ∈ˢ (vnat n : V) ↔ x ∈ l := by
  let F := conLecheFiniteFragment V
  refine ⟨F.numeralList n, F.numeralList_nodup n, F.length_numeralList n, ?_⟩
  intro x
  rw [← conLecheFragment_numeral n]
  exact (F.mem_numeralList n x).symm

/-- **Source:** Jech, Chapter 3, uniqueness of finite cardinality, p. 27.
**Statement:** An internal injection between sets with duplicate-free finite
enumerations bounds the source length by the target length.
**Proof:** Map the first list through the graph's evaluation; injectivity
keeps it duplicate-free, and its values form a sublist in the membership
sense of the target list.
**Formalization:** Uses the proved finite-list cardinal inequality and an
actual internal injection witness. -/
theorem injection_enumeration_length_le {A B f : V} {l k : List V}
    (hf : IsInjectionFrom f A B) (hl : l.Nodup)
    (hAl : ∀ x, x ∈ˢ A ↔ x ∈ l) (hBk : ∀ x, x ∈ˢ B ↔ x ∈ k) :
    l.length ≤ k.length := by
  have hm : (l.map (value f)).Nodup := by
    change List.Pairwise (fun x y => x ≠ y) (l.map (value f))
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hl
    intro x y hx hy hne he
    exact hne (hf.value_injective ((hAl x).mpr hx) ((hAl y).mpr hy) he)
  have hsub : l.map (value f) ⊆ k := by
    intro y hy
    obtain ⟨x, hx, he⟩ := List.mem_map.mp hy
    apply (hBk y).mp
    exact he ▸ function_value_mem hf.1 ((hAl x).mpr hx)
  have hlen := hm.length_le_of_subset hsub
  rwa [List.length_map] at hlen

/-- **Source:** Jech, Chapter 3, finite cardinal ordering, p. 27.
**Statement:** One natural ordinal injects into another exactly when it is included in it.
**Proof:** For successor domains, free the value at the last source position.
If an earlier position uses the last target value, move its image to the
freed value. Induction compares the two predecessor ordinals.
**Formalization:** The shortened injection is an actual graph, and the induction is on omega. -/
theorem natural_cardinalLE_iff_subset {m n : V} (hm : m ∈ˢ (omega : V))
    (hn : n ∈ˢ (omega : V)) : CardinalLE m n ↔ m ⊆ˢ n := by
  refine ⟨?_, cardinalLE_of_subset⟩
  classical
  intro hinj
  refine natural_induction (fun n => ∀ m, m ∈ˢ (omega : V) → CardinalLE m n → m ⊆ˢ n)
    ?_ ?_ hn m hm hinj
  · rintro k _ ⟨f, hf⟩ x hx
    exact (not_mem_empty _ (function_value_mem hf.1 hx)).elim
  · rintro k hk ih m hm ⟨f, hf⟩
    by_cases hz : m = empty
    · exact hz.symm ▸ empty_subset _
    obtain ⟨j, hj, rfl⟩ := natural_is_successor hm hz
    let a := value f j
    let G := fun x : V => if value f x = k then a else value f x
    have hl : a ∈ˢ vsucc k := function_value_mem hf.1 (self_mem_vsucc j)
    have hearlier {x : V} (hx : x ∈ˢ j) : x ∈ˢ vsucc j := mem_vsucc.mpr (Or.inl hx)
    have hne {x : V} (hx : x ∈ˢ j) : value f x ≠ a := by
      intro he
      have h := hf.value_injective (hearlier hx) (self_mem_vsucc j) he
      exact (ordinal_natural hj).not_mem_self (h ▸ hx)
    have hG {x : V} (hx : x ∈ˢ j) : G x ∈ˢ k := by
      have hv := function_value_mem hf.1 (hearlier hx)
      by_cases he : value f x = k
      · simp only [G, ite_eq_left he]
        rcases mem_vsucc.mp hl with ha | ha
        · exact ha
        · exact (hne hx (he.trans ha.symm)).elim
      · simp only [G, ite_eq_right he]
        exact (mem_vsucc.mp hv).resolve_right he
    have hsmall : CardinalLE j k := by
      refine ⟨graph j G, graph_isInjectionFrom (fun _ hx => hG hx) ?_⟩
      intro x y hx hy he
      apply hf.value_injective (hearlier hx) (hearlier hy)
      by_cases hX : value f x = k
      · by_cases hY : value f y = k
        · exact hX.trans hY.symm
        · simp only [G, ite_eq_left hX, ite_eq_right hY] at he
          exact (hne hy he.symm).elim
      · by_cases hY : value f y = k
        · simp only [G, ite_eq_right hX, ite_eq_left hY] at he
          exact (hne hx he).elim
        · simpa only [G, ite_eq_right hX, ite_eq_right hY] using he
    rcases ((ordinal_natural hj).subset_iff (ordinal_natural hk)).mp (ih j hj hsmall) with he | h
    · exact he.symm ▸ Subset.refl _
    · exact Subset.trans ((ordinal_natural hk).succ_subset_iff.mpr h)
        (fun x hx => mem_vsucc.mpr (Or.inl hx))

/-- **Source:** Jech, Chapter 3, finite cardinal ordering, p. 27.
**Statement:** An internal injection between two natural numerals exists
exactly when their external finite indices are ordered.
**Proof:** The internal injection comparison gives ordinal inclusion,
and the numeral comparison identifies inclusion with the external order.
**Formalization:** This is a compatibility theorem for numeral indices. -/
theorem vnat_cardinalLE_iff {n k : Nat} :
    CardinalLE (vnat n : V) (vnat k) ↔ n ≤ k := by
  rw [natural_cardinalLE_iff_subset (vnat_mem_omega n) (vnat_mem_omega k),
    (ordinal_natural (vnat_mem_omega n)).subset_iff (ordinal_natural (vnat_mem_omega k)),
    finiteOrdinal_eq_iff, finiteOrdinal_mem_iff]
  exact ⟨fun h => h.elim (fun he => he ▸ Nat.le_refl _) Nat.le_of_lt, Nat.eq_or_lt_of_le⟩

/-- **Source:** Jech, Chapter 3, finite cardinal agreement, p. 27.
**Statement:** Two natural numerals are equinumerous exactly when their
external indices are equal.
**Proof:** A bijection gives injections in both directions, hence both
finite length inequalities.
**Formalization:** Handles the empty numeral as well as positive ones. -/
theorem vnat_equinumerous_iff {n k : Nat} :
    EquinumerousSets (vnat n : V) (vnat k) ↔ n = k := by
  constructor
  · intro h
    exact Nat.le_antisymm (vnat_cardinalLE_iff.mp h.cardinalLE)
      (vnat_cardinalLE_iff.mp h.symm.cardinalLE)
  · intro h
    subst k
    exact EquinumerousSets.refl _

/-- **Source:** Jech, Chapter 3, finite cardinal agreement, p. 27.
**Statement:** Natural ordinals are equinumerous exactly when they are equal.
**Proof:** A bijection and its inverse give mutually including natural ordinals.
**Formalization:** Both comparisons use actual internal injection graphs. -/
theorem naturals_equinumerous_iff_eq {n k : V} (hn : n ∈ˢ (omega : V))
    (hk : k ∈ˢ (omega : V)) : EquinumerousSets n k ↔ n = k := by
  refine ⟨fun h => Subset.antisymm ?_ ?_, ?_⟩
  · exact (natural_cardinalLE_iff_subset hn hk).mp h.cardinalLE
  · exact (natural_cardinalLE_iff_subset hk hn).mp h.symm.cardinalLE
  · rintro rfl
    exact EquinumerousSets.refl _

/-- **Source:** Jech, Chapter 3, finite cardinals, p. 29.
**Statement:** Every natural ordinal is a cardinal.
**Proof:** An equinumerous smaller ordinal would be another natural with
the same finite count and hence equal to the original, contradicting strictness.
**Formalization:** Uses the initial-ordinal cardinal definition already introduced. -/
theorem natural_isCardinal {n : V} (hn : n ∈ˢ (omega : V)) : IsCardinal n := by
  refine ⟨ordinal_natural hn, ?_⟩
  intro b hb he
  have hbω := omega_transitive n b hn hb
  have hnb := (naturals_equinumerous_iff_eq hn hbω).mp he
  have hself : n ∈ˢ n := hnb.symm ▸ hb
  exact (ordinal_natural hn).not_mem_self hself

/-- **Source:** Jech, Chapter 3, finite cardinals, p. 29.
**Statement:** Every external finite numeral names an internal cardinal.
**Proof:** It is a member of omega, so the natural-cardinal theorem applies.
**Formalization:** An explicit numeral instance of the internal theorem. -/
theorem vnat_isCardinal (n : Nat) : IsCardinal (vnat n : V) :=
  natural_isCardinal (vnat_mem_omega n)

/-- **Source:** Jech, Chapter 3, the first infinite cardinal, p. 29.
**Statement:** Omega is a cardinal.
**Proof:** A bijection with one of its members would make omega finite,
contrary to its already proved infinitude.
**Formalization:** The contradiction uses the original internal counting predicate. -/
theorem omega_isCardinal : IsCardinal (omega : V) := by
  refine ⟨ordinal_omega, ?_⟩
  intro n hn he
  exact omega_infiniteSet ⟨n, hn, he.symm⟩

/-- **Source:** Jech, Chapter 3, finite cardinals, pp. 27, 29.
**Statement:** Each natural ordinal is a finite set.
**Proof:** Its identity graph is a counting bijection.
**Formalization:** Finite ordinalhood and graph-based finiteness agree. -/
theorem natural_finiteSet {n : V} (hn : n ∈ˢ (omega : V)) : FiniteSet n :=
  ⟨n, hn, EquinumerousSets.refl n⟩

/-- **Source:** Jech, Chapter 3, cardinal representatives of finite sets, p. 29.
**Statement:** Every finite set has an ordinal cardinality witness.
**Proof:** Its counting bijection identifies it with a natural ordinal.
**Formalization:** No arbitrary well-orderability assumption is needed. -/
theorem finiteSet_hasOrdinalCardinality {A : V} (hA : FiniteSet A) : HasOrdinalCardinality A := by
  obtain ⟨n, hn, hf⟩ := hA
  exact ⟨n, ordinal_natural hn, (show EquinumerousSets n A from hf).symm⟩

/-- **Source:** Jech, Chapter 3, finite cardinal representatives, p. 29.
**Statement:** A finite counting label equals the cardinal representative
of the set it counts.
**Proof:** The label is a cardinal and is equinumerous with the set.
**Formalization:** Connects the original `HasSize` predicate to `cardinalOf`. -/
theorem cardinalOf_eq_finite_size {A n : V} (hA : HasOrdinalCardinality A)
    (hn : n ∈ˢ (omega : V)) (hsize : HasSize A n) : cardinalOf A hA = n :=
  cardinalOf_eq_of_cardinal hA (natural_isCardinal hn)
    (show EquinumerousSets n A from hsize).symm

/-- **Source:** Jech, Chapter 3, finite cardinal representatives, p. 29.
**Statement:** A well-orderable set is finite exactly when its cardinal
representative belongs to omega.
**Proof:** Transfer a finite counting label to the representative in one
direction; use the representative's bijection in the other.
**Formalization:** Gives the exact finite-cardinal boundary. -/
theorem finiteSet_iff_cardinalOf_mem_omega {A : V} (hA : HasOrdinalCardinality A) :
    FiniteSet A ↔ cardinalOf A hA ∈ˢ (omega : V) := by
  constructor
  · rintro ⟨n, hn, hs⟩
    rw [cardinalOf_eq_finite_size hA hn hs]
    exact hn
  · intro hk
    exact ⟨cardinalOf A hA, hk, (cardinalOf_equinumerous hA).symm⟩

/-!
## The finite–infinite boundary for ordinals

**Proposition.** An ordinal is finite exactly when it is a member of
$\omega$. It is infinite exactly when $\omega$ is included in it.

<details class="proof" markdown="1">
<summary>Proof</summary>

A member of $\omega$ is finite by its identity counting map. Conversely,
suppose an ordinal $\alpha$ is equinumerous with a natural number $n$.
Ordinal comparison places $\alpha$ below $\omega$, equal to it, or above
it. In either of the last two cases, the inclusion of $\omega$ into
$\alpha$, followed by the proposed counting bijection, would inject
$\omega$ into $n$. This contradicts the initiality of the cardinal
$\omega$. Hence $\alpha\in\omega$.

The infinite characterization follows from the same ordinal comparison:
an ordinal outside $\omega$ must contain all of $\omega$, and an ordinal
containing $\omega$ cannot have a finite counting bijection.

</details>
-/

/-- **Source:** Jech, Chapter 3, the first infinite cardinal, p. 29.
**Statement:** An ordinal is finite exactly when it belongs to omega.
**Proof:** Otherwise ordinal comparison embeds omega in it, contradicting
the impossibility of injecting omega into its smaller finite counting label.
**Formalization:** Uses cardinal initiality, not an unstated cardinal arithmetic law. -/
theorem finite_ordinal_iff_mem_omega {a : V} (ha : IsOrdinal a) :
    FiniteSet a ↔ a ∈ˢ (omega : V) := by
  constructor
  · rintro ⟨n, hn, hsize⟩
    have han : CardinalLE a n := (show EquinumerousSets n a from hsize).symm.cardinalLE
    rcases ha.trichotomy ordinal_omega with haω | haω | hωa
    · exact haω
    · subst a
      exact (omega_isCardinal.not_cardinalLE_smaller hn han).elim
    · exact (omega_isCardinal.not_cardinalLE_smaller hn
        ((cardinalLE_of_subset (ha.subset_of_mem hωa)).trans han)).elim
  · exact natural_finiteSet

/-- **Source:** Jech, Chapter 3, the first infinite cardinal, p. 29.
**Statement:** An ordinal is infinite exactly when it contains every natural ordinal.
**Proof:** Ordinal trichotomy and the finite ordinal characterization give
one direction; a finite counting would inject omega into a natural number.
**Formalization:** The lower bound is actual inclusion of the internal omega set. -/
theorem ordinal_infinite_iff_omega_subset {a : V} (ha : IsOrdinal a) :
    InfiniteSet a ↔ (omega : V) ⊆ˢ a := by
  constructor
  · intro hinf
    rcases ha.trichotomy ordinal_omega with haω | haω | hωa
    · exact (hinf (natural_finiteSet haω)).elim
    · exact haω.symm ▸ (Subset.refl (omega : V))
    · exact ha.subset_of_mem hωa
  · intro hωa hfin
    have haω := (finite_ordinal_iff_mem_omega ha).mp hfin
    exact ha.not_mem_self (hωa a haω)

/-- **Source:** Jech, Chapter 3, the first infinite cardinal, p. 29.
**Statement:** Every infinite cardinal is at least omega.
**Proof:** Apply the ordinal infinite characterization to its ordinalhood.
**Formalization:** Includes equality with the first infinite cardinal. -/
theorem omega_subset_infinite_cardinal {k : V} (hk : IsCardinal k) (hinf : InfiniteSet k) :
    (omega : V) ⊆ˢ k :=
  (ordinal_infinite_iff_omega_subset hk.ordinal).mp hinf

/-!
## An infinite cardinal cannot be a successor ordinal

If an ordinal $\alpha$ contains $\omega$, adding one new last position
does not increase its cardinality. There is an explicit injection from
$\alpha+1$ into $\alpha$: send the new point $\alpha$ to $0$, shift each
natural number $n$ to $n+1$, and leave all nonnatural members unchanged.
The shifted natural part supplies room for the new point.

An infinite cardinal therefore cannot be a successor ordinal. If
$\kappa=\alpha+1$, its predecessor cannot be finite, since the successor
of a natural ordinal is natural. The displayed injection would then embed
$\kappa$ into the smaller ordinal $\alpha$, contradicting initiality.

<details class="proof" markdown="1">
<summary>Proof of the successor compression and the limit conclusion</summary>

Every value of the map lies in $\alpha$: zero and shifted naturals lie in
its omega subset, and the remaining inputs were already members of
$\alpha$. The new point is the only input sent to zero. Among the other
inputs, two naturals have distinct successors; a shifted natural cannot
equal a nonnatural fixed point; and two nonnatural inputs retain their
distinct values. This proves injectivity.

For the cardinal conclusion, suppose an infinite cardinal were a successor.
Its predecessor is infinite and hence contains omega. The compression
graph gives an injection into that predecessor, which an initial ordinal
does not permit. Thus every infinite cardinal is a limit ordinal.

</details>
-/

/-- **Source:** Jech, Chapter 3, infinite cardinals are limits, p. 29.
**Definition:** Send the new endpoint to zero, shift the natural part, and
fix all remaining positions.
**Rationale:** An infinite ordinal has an omega segment in which to absorb
one extra point. **Formalization:** The assignment will be realized as an
internal injection graph. -/
noncomputable def infiniteSuccessorMapValue (a x : V) : V := by
  classical
  exact if x = a then empty else if x ∈ˢ (omega : V) then vsucc x else x

/-- **Source:** Jech, Chapter 3, infinite successor compression, p. 29.
**Statement:** The new endpoint is the unique input sent to zero.
**Proof:** A successor is nonempty, while a fixed nonnatural input cannot be zero.
**Formalization:** This identity controls the exceptional branch of the map. -/
theorem infiniteSuccessorMapValue_zero_iff (a x : V) :
    infiniteSuccessorMapValue a x = empty ↔ x = a := by
  classical
  by_cases hxa : x = a
  · subst x
    rw [infiniteSuccessorMapValue, ite_eq_left rfl]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · constructor
    · intro he
      unfold infiniteSuccessorMapValue at he
      rw [ite_eq_right hxa] at he
      by_cases hxω : x ∈ˢ (omega : V)
      · rw [ite_eq_left hxω] at he
        exact (vsucc_ne_empty x he).elim
      · rw [ite_eq_right hxω] at he
        exact (hxω (he.symm ▸ empty_mem_omega)).elim
    · intro he
      exact (hxa he).elim

/-- **Source:** Jech, Chapter 3, infinite successor compression, p. 29.
**Statement:** Whenever omega is included in a set, its successor injects
back into the original set.
**Proof:** Use the explicit endpoint/natural-shift assignment and separate
its zero, successor-natural, and fixed-nonnatural outputs.
**Formalization:** Replacement supplies the internal graph; no enumeration
of arbitrary infinite sets or mathematical Choice is used. -/
theorem successor_cardinalLE_of_omega_subset {a : V} (hωa : (omega : V) ⊆ˢ a) :
    CardinalLE (vsucc a) a := by
  classical
  refine ⟨graph (vsucc a) (infiniteSuccessorMapValue a), graph_isInjectionFrom ?_ ?_⟩
  · intro x hx
    unfold infiniteSuccessorMapValue
    by_cases hxa : x = a
    · rw [ite_eq_left hxa]
      exact hωa empty empty_mem_omega
    · rw [ite_eq_right hxa]
      by_cases hxω : x ∈ˢ (omega : V)
      · rw [ite_eq_left hxω]
        exact hωa (vsucc x) (vsucc_mem_omega hxω)
      · rw [ite_eq_right hxω]
        rcases mem_vsucc.mp hx with hx | he
        · exact hx
        · exact (hxa he).elim
  · intro x y _ _ he
    by_cases hxa : x = a
    · have hxzero := (infiniteSuccessorMapValue_zero_iff a x).mpr hxa
      have hyzero := he.symm.trans hxzero
      exact hxa.trans ((infiniteSuccessorMapValue_zero_iff a y).mp hyzero).symm
    by_cases hya : y = a
    · have hyzero := (infiniteSuccessorMapValue_zero_iff a y).mpr hya
      exact ((infiniteSuccessorMapValue_zero_iff a x).mp (he.trans hyzero)).trans hya.symm
    unfold infiniteSuccessorMapValue at he
    rw [ite_eq_right hxa, ite_eq_right hya] at he
    by_cases hxω : x ∈ˢ (omega : V)
    · by_cases hyω : y ∈ˢ (omega : V)
      · rw [ite_eq_left hxω, ite_eq_left hyω] at he
        have hu := congrArg sUnion he
        rwa [(ordinal_natural hxω).union_succ, (ordinal_natural hyω).union_succ] at hu
      · rw [ite_eq_left hxω, ite_eq_right hyω] at he
        exact (hyω (he ▸ vsucc_mem_omega hxω)).elim
    · by_cases hyω : y ∈ˢ (omega : V)
      · rw [ite_eq_right hxω, ite_eq_left hyω] at he
        exact (hxω (he.symm ▸ vsucc_mem_omega hyω)).elim
      · rwa [ite_eq_right hxω, ite_eq_right hyω] at he

/-- **Source:** Jech, Chapter 3, infinite cardinals are limits, p. 29.
**Statement:** Every infinite cardinal is a limit ordinal.
**Proof:** A successor predecessor would also be infinite and therefore
contain omega; its successor compression contradicts cardinal initiality.
**Formalization:** Distinguishes ordinal successors from the later notion
of cardinal successor. -/
theorem infinite_cardinal_isLimit {k : V} (hk : IsCardinal k) (hinf : InfiniteSet k) :
    IsLimitOrdinal k := by
  refine ⟨hk.ordinal, ?_⟩
  intro b hb he
  have hbinf : InfiniteSet b := by
    intro hfin
    have hbω := (finite_ordinal_iff_mem_omega hb).mp hfin
    have hkω : k ∈ˢ (omega : V) := he.symm ▸ vsucc_mem_omega hbω
    exact hinf (natural_finiteSet hkω)
  have hωb := (ordinal_infinite_iff_omega_subset hb).mp hbinf
  have hle := successor_cardinalLE_of_omega_subset hωb
  rw [← he] at hle
  have hbk : b ∈ˢ k := he.symm ▸ self_mem_vsucc b
  exact hk.not_cardinalLE_smaller hbk hle

/-!
## Exercise 3.1: closure properties of finite sets

**Statement.** Prove each of the following.

1. Every subset of a finite set is finite.
2. The union of a finite family of finite sets is finite.
3. The power set of a finite set is finite.
4. The image of a finite set under a mapping is finite.

These are closure claims about the book's counting-bijection definition,
not a new definition of finite. Two earlier viewpoints make their proofs
efficient. Tarski finiteness transfers to subsets and to covered images.
Finite enumerations give induction by adjoining one element, which proves
the union and power-set assertions.

<details class="proof" markdown="1">
<summary>Solution</summary>

For a subset $B\subseteq A$, every family of subsets of $B$ is also a
family of subsets of $A$. The maximal-member property of Tarski finiteness
therefore passes from $A$ to $B$, and Chapter 1 identifies it with ordinary
finiteness. For an image, pull a family of target subsets back to the finite
domain; the previously proved image-coverage argument transfers the same
maximal-member property. Surjectivity onto the image is enough; the map need
not be injective.

For unions, first adjoin the elements of one finite set to another, proving
that a union of two finite sets is finite. Now induct on the finite family
of sets, adding one finite member set at each step. This uses only finitely
many witnesses and does not choose enumerations across an arbitrary family.

For the power set, start with $\mathcal P(\varnothing)=\{\varnothing\}$.
When a point $a$ is adjoined to $A$, every subset of $A\cup\{a\}$ either
is already a subset of $A$, or has the form $Y\cup\{a\}$ for some
$Y\subseteq A$. Hence the new power set is the union of the old power set
and the image of the old power set under adjoining $a$. The first two
closure properties and the image result finish the induction.

</details>
-/

/-- **Source:** Jech, Chapter 3, Exercise 3.1(i), p. 34.
**Statement:** A subset of a finite set is finite.
**Proof:** Its subset families are subset families of the larger set, so
Tarski finiteness restricts; use the proved equivalence of finite notions.
**Formalization:** No selection of a new counting enumeration is assumed. -/
theorem finiteSet_subset {A B : V} (hA : FiniteSet A) (hBA : B ⊆ˢ A) : FiniteSet B := by
  apply finiteSet_iff_tFinite.mpr
  intro X hX hne
  apply finiteSet_tFinite hA X ?_ hne
  intro Y hY
  apply mem_power.mpr
  intro x hx
  exact hBA x ((mem_power.mp (hX Y hY)) x hx)

/-- **Source:** Jech, Chapter 3, Exercise 3.1(iv), p. 34, coverage form.
**Statement:** A set covered by the values of an assignment on a finite
domain is finite.
**Proof:** Transfer Tarski finiteness along the covering assignment.
**Formalization:** This is the previously checked graph/assignment-compatible
coverage argument; injectivity is unnecessary. -/
theorem finiteSet_of_cover {A B : V} (hA : FiniteSet A) (F : V → V)
    (hcover : ∀ y, y ∈ˢ B → ∃ x, x ∈ˢ A ∧ F x = y) : FiniteSet B :=
  finiteSet_iff_tFinite.mpr (tFinite_of_cover (finiteSet_tFinite hA) F hcover)

/-- **Source:** Jech, Chapter 3, Exercise 3.1(iv), p. 34.
**Statement:** The Replacement image of a finite set is finite.
**Proof:** Every member of the image has a domain preimage, so coverage applies.
**Formalization:** The image is the existing internal image operation. -/
theorem finiteSet_image {A : V} (hA : FiniteSet A) (F : V → V) : FiniteSet (image F A) := by
  apply finiteSet_of_cover hA F
  intro y hy
  obtain ⟨x, hx, he⟩ := mem_image.mp hy
  exact ⟨x, hx, he.symm⟩

/-- **Source:** Jech, Chapter 3, Exercise 3.1(iv), p. 34, internal function form.
**Statement:** The direct image of a finite set under an internal function
graph is finite.
**Proof:** Each image pair identifies the output with the function's value,
giving the required finite-domain cover.
**Formalization:** Inputs outside the graph domain contribute no outputs. -/
theorem finiteSet_directImage {f A : V} (hf : IsFunction f) (hA : FiniteSet A) :
    FiniteSet (directImage f A) := by
  apply finiteSet_of_cover hA (value f)
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_directImage.mp hy
  exact ⟨x, hx, value_eq_of_pair hf hxy⟩

/-- **Source:** Jech, Chapter 3, finite induction underlying Exercise 3.1, p. 34.
**Statement:** A property true of empty and preserved by adjoining a point
holds of every finite set.
**Proof:** Take a counting graph from a finite ordinal onto the given
set. The image of each successor initial segment adjoins one point to
the earlier image. **Formalization:** The intermediate images and both
the final segment and the counting graph are internal sets. -/
theorem finiteSet_induction (P : V → Prop) (hzero : P empty)
    (hstep : ∀ A a, FiniteSet A → P A → P (binUnion A (sing a)))
    {X : V} (hX : FiniteSet X) : P X := by
  obtain ⟨n, hn, f, hf⟩ := hX
  have hfun := hf.1.1
  have hdom := hf.1.2.1
  have hfull : directImage f n = X := by
    apply ext
    intro x
    rw [← hf.2.2]
    constructor
    · intro h
      obtain ⟨i, _, hi⟩ := mem_directImage.mp h
      exact mem_ran.mpr ⟨i, hi⟩
    · intro h
      obtain ⟨i, hi⟩ := mem_ran.mp h
      exact mem_directImage.mpr ⟨i, hdom ▸ mem_dom.mpr ⟨x, hi⟩, hi⟩
  have hprefix : ∀ k, k ∈ˢ (omega : V) → k ⊆ˢ n → P (directImage f k) := by
    apply natural_induction (fun k => k ⊆ˢ n → P (directImage f k))
    · intro _
      have hempty : directImage f empty = empty := by
        apply eq_empty
        intro x hx
        obtain ⟨i, hi, _⟩ := mem_directImage.mp hx
        exact not_mem_empty i hi
      rw [hempty]
      exact hzero
    · intro k hk ih hkn
      have hkdom : k ∈ˢ dom f := hdom.symm ▸ hkn _ (self_mem_vsucc k)
      have he : directImage f (vsucc k) = binUnion (directImage f k) (sing (value f k)) := by
        apply ext
        intro x
        constructor
        · intro hx
          obtain ⟨i, hi, hix⟩ := mem_directImage.mp hx
          rcases mem_vsucc.mp hi with hi | rfl
          · exact mem_binUnion.mpr (Or.inl (mem_directImage.mpr ⟨i, hi, hix⟩))
          · exact mem_binUnion.mpr (Or.inr (mem_sing.mpr (value_eq_of_pair hfun hix).symm))
        · intro hx
          rcases mem_binUnion.mp hx with hx | hx
          · obtain ⟨i, hi, hix⟩ := mem_directImage.mp hx
            exact mem_directImage.mpr ⟨i, mem_vsucc.mpr (Or.inl hi), hix⟩
          · have hex := mem_sing.mp hx
            exact mem_directImage.mpr ⟨k, self_mem_vsucc k, hex.symm ▸ pair_value_mem hfun hkdom⟩
      rw [he]
      exact hstep _ _ (finiteSet_directImage hfun (natural_finiteSet hk))
        (ih (fun i hi => hkn i (mem_vsucc.mpr (Or.inl hi))))
  exact hfull ▸ hprefix n hn (Subset.refl n)

/-- **Source:** Jech, Chapter 3, Exercise 3.1(ii), p. 34, two-set case.
**Statement:** The union of two finite sets is finite.
**Proof:** Adjoin the elements of the second set to the first by finite induction.
**Formalization:** Does not require the two sets to be disjoint. -/
theorem finiteSet_binUnion {A B : V} (hA : FiniteSet A) (hB : FiniteSet B) :
    FiniteSet (binUnion A B) := by
  apply finiteSet_induction (fun B => FiniteSet (binUnion A B)) ?_ ?_ hB
  · have he : binUnion A empty = A := by
      apply ext
      intro x
      rw [mem_binUnion]
      exact ⟨fun h => h.elim id (fun h => (not_mem_empty x h).elim), Or.inl⟩
    exact he.symm ▸ hA
  · intro C c _ ih
    have he : binUnion A (binUnion C (sing c)) = binUnion (binUnion A C) (sing c) := by
      apply ext
      intro x
      simp only [mem_binUnion]
      exact or_assoc.symm
    rw [he]
    exact finiteSet_adjoin ih c

/-- **Source:** Jech, Chapter 3, Exercise 3.1(ii), p. 34.
**Statement:** The union of a finite family of finite sets is finite.
**Proof:** Induct on the finite family; adjoining a member set adds a
binary union to the previous union.
**Formalization:** The member-set finiteness hypotheses are used one at a time. -/
theorem finiteSet_sUnion {X : V} (hX : FiniteSet X)
    (hm : ∀ A, A ∈ˢ X → FiniteSet A) : FiniteSet (sUnion X) := by
  apply finiteSet_induction
    (fun X => (∀ A, A ∈ˢ X → FiniteSet A) → FiniteSet (sUnion X)) ?_ ?_ hX hm
  · intro _
    have he : sUnion (empty : V) = empty := by
      apply ext
      intro x
      constructor
      · intro hx
        obtain ⟨A, hA, _⟩ := mem_sUnion.mp hx
        exact (not_mem_empty A hA).elim
      · intro hx
        exact (not_mem_empty x hx).elim
    exact he.symm ▸ empty_finiteSet
  · intro Y A _ ih hmembers
    have hY : FiniteSet (sUnion Y) := ih (fun B hB => hmembers B (mem_binUnion.mpr (Or.inl hB)))
    have hA : FiniteSet A := hmembers A (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)))
    have he : sUnion (binUnion Y (sing A)) = binUnion (sUnion Y) A := by
      apply ext
      intro x
      constructor
      · intro hx
        obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
        rcases mem_binUnion.mp hB with hB | hB
        · exact mem_binUnion.mpr (Or.inl (mem_sUnion.mpr ⟨B, hB, hxB⟩))
        · exact mem_binUnion.mpr (Or.inr ((mem_sing.mp hB) ▸ hxB))
      · intro hx
        rcases mem_binUnion.mp hx with hx | hx
        · obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
          exact mem_sUnion.mpr ⟨B, mem_binUnion.mpr (Or.inl hB), hxB⟩
        · exact mem_sUnion.mpr ⟨A, mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)), hx⟩
    rw [he]
    exact finiteSet_binUnion hY hA

/-- **Source:** Jech, Chapter 3, Exercise 3.1(iii), p. 34, power-set decomposition.
**Statement:** Subsets of a set with one adjoined point are either old
subsets or old subsets with that point adjoined.
**Proof:** Separate according to whether the new point belongs; in the
positive case intersect with the old carrier and then adjoin the point.
**Formalization:** An equality of actual power, union, and image sets. -/
theorem power_adjoin_eq_union_image (A a : V) :
    power (binUnion A (sing a)) =
      binUnion (power A) (image (fun Y => binUnion Y (sing a)) (power A)) := by
  classical
  apply ext
  intro X
  constructor
  · intro hX
    have hsub := mem_power.mp hX
    by_cases haX : a ∈ˢ X
    · let Y := Jech.Chapter01.inter A X
      have hYA : Y ⊆ˢ A := inter_subset_left A X
      have he : X = binUnion Y (sing a) := by
        apply ext
        intro x
        constructor
        · intro hx
          rcases mem_binUnion.mp (hsub x hx) with hxA | hxa
          · exact mem_binUnion.mpr (Or.inl (mem_inter.mpr ⟨hxA, hx⟩))
          · exact mem_binUnion.mpr (Or.inr hxa)
        · intro hx
          rcases mem_binUnion.mp hx with hxY | hxa
          · exact (mem_inter.mp hxY).2
          · exact (mem_sing.mp hxa).symm ▸ haX
      exact mem_binUnion.mpr (Or.inr (mem_image.mpr ⟨Y, mem_power.mpr hYA, he⟩))
    · apply mem_binUnion.mpr
      apply Or.inl
      apply mem_power.mpr
      intro x hx
      rcases mem_binUnion.mp (hsub x hx) with hxA | hxa
      · exact hxA
      · exact (haX ((mem_sing.mp hxa) ▸ hx)).elim
  · intro hX
    rcases mem_binUnion.mp hX with hXA | hXimage
    · apply mem_power.mpr
      intro x hx
      exact mem_binUnion.mpr (Or.inl ((mem_power.mp hXA) x hx))
    · obtain ⟨Y, hY, rfl⟩ := mem_image.mp hXimage
      apply mem_power.mpr
      intro x hx
      rcases mem_binUnion.mp hx with hxY | hxa
      · exact mem_binUnion.mpr (Or.inl ((mem_power.mp hY) x hxY))
      · exact mem_binUnion.mpr (Or.inr hxa)

/-- **Source:** Jech, Chapter 3, Exercise 3.1(iii), p. 34.
**Statement:** The power set of a finite set is finite.
**Proof:** Induct by adjoining points; the new power set is a union of the
old power set with an image of it.
**Formalization:** Uses only the already proved finite union and image properties. -/
theorem finiteSet_power {A : V} (hA : FiniteSet A) : FiniteSet (power A) := by
  apply finiteSet_induction (fun A => FiniteSet (power A)) ?_ ?_ hA
  · have he : power (empty : V) = vsucc empty := by
      apply ext
      intro X
      constructor
      · intro hX
        have heX : X = empty := by
          apply ext
          intro x
          exact ⟨fun hx => (not_mem_empty x ((mem_power.mp hX) x hx)).elim,
            fun hx => (not_mem_empty x hx).elim⟩
        exact mem_vsucc.mpr (Or.inr heX)
      · intro hX
        rcases mem_vsucc.mp hX with hX | rfl
        · exact (not_mem_empty X hX).elim
        · exact mem_power.mpr (empty_subset empty)
    rw [he]
    exact natural_finiteSet (vsucc_mem_omega empty_mem_omega)
  · intro B b _ ih
    rw [power_adjoin_eq_union_image]
    exact finiteSet_binUnion ih (finiteSet_image ih (fun Y => binUnion Y (sing b)))

end Jech.Chapter03
