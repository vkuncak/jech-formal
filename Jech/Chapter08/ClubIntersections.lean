import Jech.Chapter08.ClosedUnbounded
import Jech.Chapter04.Topology

/-!
# Small intersections and diagonal intersections

## Theorem 8.3: fewer than kappa clubs

**Statement.** The intersection of fewer than $\kappa$ closed
unbounded subsets of a regular uncountable cardinal $\kappa$ is
closed unbounded. The intersection of the empty family is taken
inside $\kappa$, so its value is $\kappa$ itself.

Closedness is preserved by arbitrary intersections. Unboundedness
is the substantial assertion: there must be one point high enough
to be a limit point of every club in the small family.

<details class="proof" markdown="1">
<summary>Proof by simultaneous bounded approximations</summary>

For each current point $x<\kappa$, take the least point above $x$
in each club. There are fewer than $\kappa$ such points, so
regularity bounds their supremum below $\kappa$. Move above that
supremum and above $x$, and repeat this operation countably many
times. The final supremum is below $\kappa$ because $\kappa$ is
regular and uncountable. Between each recorded term and its
successor lies a point of every prescribed club. Consequently the
final supremum is a limit point of each club and belongs to all of
them.

This proof groups all clubs into each approximation step. The
book instead first makes its family decreasing and uses a
transfinite sequence through that family. Both constructions use
the same two bounds: fewer than $\kappa$ intermediate points,
and a countable iteration still bounded below $\kappa$. The
internal graphs below make the simultaneous construction explicit.
No arbitrary set choice is needed: the next point in an ordinal
set is uniquely determined by leastness.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, Theorem 8.3, p.92.
**Definition:** The indexed intersection is the relative intersection of the actual image of the index family.
**Rationale:** Reuses the existing empty-family convention and does not require the displayed family to be injectively indexed.
**Formalization:** The indexing object is an internal graph; its values form a Replacement image. -/
noncomputable def indexedInter (k I F : V) : V :=
  familyInter k (image (value F) I)

/-- **Source:** Jech, Chapter 8, indexed intersections in Theorem 8.3, p.92.
**Statement:** Membership in the indexed intersection means membership in the ambient carrier and in every indexed value.
**Proof:** Expand relative family intersection and image membership.
**Formalization:** Works for the empty domain as well. -/
theorem mem_indexedInter {k I F x : V} :
    x ∈ˢ indexedInter k I F ↔ x ∈ˢ k ∧ ∀ i, i ∈ˢ I → x ∈ˢ value F i := by
  constructor
  · intro h
    have hh := mem_familyInter.mp h
    exact ⟨hh.1, fun i hi => hh.2 _ (mem_image.mpr ⟨i, hi, rfl⟩)⟩
  · rintro ⟨hx, h⟩
    refine mem_familyInter.mpr ⟨hx, ?_⟩
    intro C hC
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hC
    exact h i hi

/-- **Source:** Jech, Chapter 8, closedness argument in Theorem 8.3, p.92.
**Statement:** Any relative intersection of closed subsets is closed.
**Proof:** A limit point of the intersection is a limit point of each member by monotonicity.
**Formalization:** No bound on the size of the family is needed for closedness. -/
theorem isClosedIn_familyInter {k H : V}
    (hH : ∀ C, C ∈ˢ H → IsClosedIn k C) : IsClosedIn k (familyInter k H) := by
  refine ⟨familyInter_subset k H, ?_⟩
  intro a ha hp
  refine mem_familyInter.mpr ⟨ha, ?_⟩
  intro C hC
  exact (hH C hC).mem_of_limitPoint a ha
    (hp.mono (fun x hx => (mem_familyInter.mp hx).2 C hC))

/-- **Source:** Jech, Chapter 8, Theorem 8.3, p.92.
**Statement:** An ordinal-indexed intersection of clubs of length below a regular uncountable cardinal is club.
**Proof:** Bound the simultaneous least-next-point graph at every step and use a countable iteration whose supremum is a common limit point.
**Formalization:** Every approximation is a set-coded graph, including the empty index boundary. -/
theorem isClub_indexedInter {k g F : V} (hk : IsRegularCardinal k)
    (hu : (omega : V) ∈ˢ k) (hg : g ∈ˢ k)
    (hF : ∀ i, i ∈ˢ g → IsClub k (value F i)) : IsClub k (indexedInter k g F) := by
  have hkl := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  have hn : k ≠ empty := ne_empty_of_mem hu
  have hclosed : IsClosedIn k (indexedInter k g F) := isClosedIn_familyInter (by
    intro C hC
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hC
    exact (hF i hi).toIsClosedIn)
  refine ⟨hclosed, (cofinalSubset_iff_above hk.1.ordinal hclosed.subset).mpr ?_⟩
  intro a ha
  let t := fun x => graph g (fun i => nextIn k (value F i) x)
  have ht : ∀ x, x ∈ˢ k → IsFunctionFrom (t x) g k := by
    intro x hx
    exact graph_isFunctionFrom (fun i hi =>
      (nextIn_spec hk.1.ordinal (hF i hi).unbounded hx).1)
  have hb : ∀ x, x ∈ˢ k → sequenceSup (t x) ∈ˢ k := by
    intro x hx
    exact (small_domain_bounded hkl hn (hk.2.2.symm ▸ hg) (ht x hx)).2
  let H := fun x => vsucc (ordinalMax x (sequenceSup (t x)))
  have hH : ∀ x, x ∈ˢ k → H x ∈ˢ k ∧ x ∈ˢ H x := by
    intro x hx
    have hxO := hk.1.ordinal.mem hx
    have hbO := hk.1.ordinal.mem (hb x hx)
    have hm := (ordinalMax_mem_iff hxO hbO hk.1.ordinal).mpr ⟨hx, hb x hx⟩
    refine ⟨hkl.succ_mem hm, ?_⟩
    rcases (hxO.subset_iff (ordinal_max hxO hbO)).mp
      (subset_binUnion_left x (sequenceSup (t x))) with he | hxm
    · exact mem_vsucc.mpr (Or.inr he)
    · exact mem_vsucc.mpr (Or.inl hxm)
  have hi := omegaIteration_bounded_limit hk hu ha H hH
  refine ⟨sequenceSup (omegaIteration H a), mem_indexedInter.mpr ⟨hi.2.2.1, ?_⟩, ?_⟩
  · intro i hix
    apply (hF i hix).mem_of_limitPoint _ hi.2.2.1
    apply omegaIteration_limitPoint_of_between hk hu ha H hH (hF i hix).subset
    intro x hx
    have hc := nextIn_spec hk.1.ordinal (hF i hix).unbounded hx
    refine ⟨nextIn k (value F i) x, hc.2.1, hc.2.2, ?_⟩
    have hs := value_subset_sequenceSup (ht x hx).1 ((ht x hx).2.1.symm ▸ hix)
    change value (graph g (fun i => nextIn k (value F i) x)) i ⊆ˢ sequenceSup (t x) at hs
    rw [value_graph_on g _ hix] at hs
    exact Subset.trans hs (Subset.trans
      (subset_binUnion_right x (sequenceSup (t x))) (fun z hz => mem_vsucc.mpr (Or.inl hz)))
  · have h := hi.2.2.2 empty empty_mem_omega
    rwa [omegaIteration_zero] at h

/-- **Source:** Jech, Chapter 8, Theorem 8.3 in family form, p.92.
**Statement:** The intersection of any internal family of clubs whose cardinality is below the ambient regular uncountable cardinal is club.
**Proof:** Its injection into the ordinal ambient set gives a well-order and a smaller cardinal representative. Enumerate the family by an internal bijection and apply the indexed theorem.
**Formalization:** The cardinal comparison already supplies the required well-orderability, so no set Choice principle is added. -/
theorem isClub_familyInter {k H : V} (hk : IsRegularCardinal k)
    (hu : (omega : V) ∈ˢ k) (hsmall : CardinalLT H k)
    (hH : ∀ C, C ∈ˢ H → IsClub k C) : IsClub k (familyInter k H) := by
  obtain ⟨j, hj⟩ := hsmall.1
  have hrep := (HasOrdinalCardinality.of_ordinal hk.1.ordinal).of_injection hj
  let g := cardinalOf H hrep
  have he := cardinalOf_equinumerous hrep
  have hg : g ∈ˢ k := (cardinalLT_iff_mem_of_cardinals (cardinalOf_cardinal hrep) hk.1).mp
    (cardinalLT_iff.mpr ⟨he.symm.cardinalLE.trans hsmall.1,
      fun h => (cardinalLT_iff.mp hsmall).2 (h.trans he.symm.cardinalLE)⟩)
  obtain ⟨f, hf⟩ := he.symm
  have hc := isClub_indexedInter hk hu hg
    (F := f) (fun i hi => hH _ (function_value_mem hf.1 hi))
  have heq : indexedInter k g f = familyInter k H := by
    apply ext
    intro x
    rw [mem_indexedInter, mem_familyInter]
    constructor
    · rintro ⟨hx, hh⟩
      refine ⟨hx, ?_⟩
      intro C hC
      obtain ⟨i, hi⟩ := mem_ran.mp (hf.2.2.symm ▸ hC)
      have hiDom := hf.1.2.1 ▸ mem_dom.mpr ⟨C, hi⟩
      exact (value_eq_of_pair hf.1.1 hi) ▸ hh i hiDom
    · rintro ⟨hx, hh⟩
      exact ⟨hx, fun i hi => hh _ (function_value_mem hf.1 hi)⟩
  exact heq ▸ hc

/-!
## Equation (8.3): a moving intersection

The intersection of $\kappa$ clubs can be empty: intersect all
strict final segments. A **diagonal intersection** asks less at
each point. The point $\xi$ is tested only against the sets with
indices below $\xi$:

$$\mathop{\triangle}_{\alpha<\kappa}X_\alpha
  =\{\xi<\kappa:(\forall\alpha<\xi)\ \xi\in X_\alpha\}.$$

There is no test at zero. Removing the bounded beginning through
the index from each $X_\alpha$ leaves this diagonal unchanged.
Equivalently, enlarge each $X_\alpha$ by that bounded beginning
and take an ordinary intersection. These identities explain how
the diagonal permits a different bounded exception at each index.

## Lemma 8.4: the diagonal of clubs is club

**Statement.** The diagonal intersection of a $\kappa$-sequence
of clubs in regular uncountable $\kappa$ is club.

<details class="proof" markdown="1">
<summary>Proof</summary>

For closedness, fix an index $i$ below a limit point $\beta$ of
the diagonal. Diagonal members above $i$ belong to the $i$-th
club, and such members still approach $\beta$. Thus $\beta$
belongs to every club whose index is below it.

For unboundedness, from $x$ move to the least higher point in the
intersection of the first $x+1$ clubs. Theorem 8.3 guarantees that
this intersection is club. Iterate the move countably many times.
Its supremum $\beta<\kappa$ exceeds the prescribed starting
point. If $i<\beta$, eventually an iteration term exceeds $i$;
all following moves lie in the $i$-th club. Hence $\beta$ is a
limit point of that club. This holds for every $i<\beta$ and
therefore puts $\beta$ in the diagonal.

</details>
-/

/-- **Source:** Jech, Chapter 8, equation (8.3), p.92.
**Definition:** The diagonal intersection tests membership only in family values whose indices lie below the tested point.
**Rationale:** Allows a bounded initial exception for each coordinate.
**Formalization:** Separation constructs an actual subset of the ambient ordinal. -/
noncomputable def diagonalInter (k F : V) : V :=
  sep k (fun x => ∀ i, i ∈ˢ x → x ∈ˢ value F i)

/-- **Source:** Jech, Chapter 8, equation (8.3), p.92.
**Statement:** Diagonal membership is exactly the ambient bound and the tests at earlier indices.
**Proof:** Expand Separation.
**Formalization:** The zero case has no earlier indices. -/
theorem mem_diagonalInter {k F x : V} :
    x ∈ˢ diagonalInter k F ↔ x ∈ˢ k ∧ ∀ i, i ∈ˢ x → x ∈ˢ value F i := mem_sep

private theorem ordinal_le_lt_mem {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | h
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc h

/-- **Source:** Jech, Chapter 8, tail-trimming identity after equation (8.3), p.92.
**Statement:** Trimming each coordinate below and including its index leaves the diagonal intersection unchanged.
**Proof:** Whenever a coordinate is tested, its index is already strictly below the tested point.
**Formalization:** The trimmed sequence is the actual graph of intersections with strict final segments. -/
theorem diagonalInter_trim {k F : V} (hk : IsOrdinal k) :
    diagonalInter k (graph k (fun i => inter (value F i) (finalSegment k i))) =
      diagonalInter k F := by
  apply ext
  intro x
  rw [mem_diagonalInter, mem_diagonalInter]
  constructor
  · rintro ⟨hx, hh⟩
    refine ⟨hx, ?_⟩
    intro i hi
    have h := hh i hi
    rw [value_graph_on k _ (hk.transitive _ _ hx hi)] at h
    exact (mem_inter.mp h).1
  · rintro ⟨hx, hh⟩
    refine ⟨hx, ?_⟩
    intro i hi
    rw [value_graph_on k _ (hk.transitive _ _ hx hi)]
    exact mem_inter.mpr ⟨hh i hi, mem_finalSegment.mpr ⟨hx, hi⟩⟩

/-- **Source:** Jech, Chapter 8, ordinary-intersection identity after equation (8.3), p.92.
**Statement:** The diagonal is the ordinary intersection of each coordinate enlarged by its initial segment through the index.
**Proof:** Earlier indices force genuine coordinate membership; at all other indices the added initial segment supplies membership.
**Formalization:** Identifies the two internal Separation constructions extensionally. -/
theorem diagonalInter_eq_indexedInter {k F : V} (hk : IsOrdinal k) :
    diagonalInter k F = indexedInter k k (graph k (fun i => binUnion (value F i) (vsucc i))) := by
  apply ext
  intro x
  rw [mem_diagonalInter, mem_indexedInter]
  constructor
  · rintro ⟨hx, hh⟩
    refine ⟨hx, ?_⟩
    intro i hi
    rw [value_graph_on k _ hi]
    rcases (hk.mem hi).trichotomy (hk.mem hx) with hix | he | hxi
    · exact mem_binUnion.mpr (Or.inl (hh i hix))
    · exact mem_binUnion.mpr (Or.inr (mem_vsucc.mpr (Or.inr he.symm)))
    · exact mem_binUnion.mpr (Or.inr (mem_vsucc.mpr (Or.inl hxi)))
  · rintro ⟨hx, hh⟩
    refine ⟨hx, ?_⟩
    intro i hi
    have hik := hk.transitive _ _ hx hi
    have h := hh i hik
    rw [value_graph_on k _ hik] at h
    rcases mem_binUnion.mp h with h | h
    · exact h
    · rcases mem_vsucc.mp h with hxi | he
      · exact ((hk.mem hx).mem_asymm hi hxi).elim
      · exact ((hk.mem hx).not_mem_self (he.symm ▸ hi)).elim

/-- **Source:** Jech, Chapter 8, decreasing-family reduction in Lemma 8.4, pp.92–93.
**Statement:** Replacing each coordinate by the intersection of all coordinates through it preserves the diagonal.
**Proof:** Every earlier test remains below the tested point, and conversely each coordinate appears in its own prefix.
**Formalization:** The replacement family is an internal graph of relative indexed intersections. -/
theorem diagonalInter_prefix {k F : V} (hk : IsOrdinal k) :
    diagonalInter k (graph k (fun i => indexedInter k (vsucc i) F)) = diagonalInter k F := by
  apply ext
  intro x
  rw [mem_diagonalInter, mem_diagonalInter]
  constructor
  · rintro ⟨hx, hh⟩
    refine ⟨hx, ?_⟩
    intro i hi
    have h := hh i hi
    rw [value_graph_on k _ (hk.transitive _ _ hx hi)] at h
    exact (mem_indexedInter.mp h).2 i (self_mem_vsucc i)
  · rintro ⟨hx, hh⟩
    refine ⟨hx, ?_⟩
    intro i hi
    rw [value_graph_on k _ (hk.transitive _ _ hx hi)]
    refine mem_indexedInter.mpr ⟨hx, ?_⟩
    intro j hj
    rcases mem_vsucc.mp hj with hj | rfl
    · exact hh j ((hk.mem hx).transitive _ _ hi hj)
    · exact hh _ hi

/-- **Source:** Jech, Chapter 8, closedness part of Lemma 8.4, p.93.
**Statement:** The diagonal intersection of closed coordinate sets is closed.
**Proof:** At a limit point, each fixed earlier coordinate contains a cofinal tail of diagonal members.
**Formalization:** This part uses only ordinal order, not regularity or uncountability. -/
theorem isClosedIn_diagonalInter {k F : V} (hk : IsOrdinal k)
    (hF : ∀ i, i ∈ˢ k → IsClosedIn k (value F i)) : IsClosedIn k (diagonalInter k F) := by
  refine ⟨sep_subset, ?_⟩
  intro a hak hp
  refine mem_diagonalInter.mpr ⟨hak, ?_⟩
  intro i hia
  apply (hF i (hk.transitive _ _ hak hia)).mem_of_limitPoint a hak
  apply (isLimitPoint_iff_above hp.1 hp.2.1).mpr
  intro x hxa
  have hiO := hp.1.1.mem hia
  have hxO := hp.1.1.mem hxa
  let m := ordinalMax i x
  have hm := ordinal_max hiO hxO
  have hma := (ordinalMax_mem_iff hiO hxO hp.1.1).mpr ⟨hia, hxa⟩
  obtain ⟨y, hy, hya, hmy⟩ := (isLimitPoint_iff_above hp.1 hp.2.1).mp hp m hma
  have hiy := ordinal_le_lt_mem hiO hm (hp.1.1.mem hya)
    (subset_binUnion_left i x) hmy
  exact ⟨y, (mem_diagonalInter.mp hy).2 i hiy, hya,
    ordinal_le_lt_mem hxO hm (hp.1.1.mem hya) (subset_binUnion_right i x) hmy⟩

/-- **Source:** Jech, Chapter 8, Lemma 8.4, pp.92–93.
**Statement:** The diagonal intersection of a cardinal-length sequence of clubs in a regular uncountable cardinal is club.
**Proof:** Iteratively take the least higher member of the intersection through the current index. The bounded countable supremum is a limit point of every coordinate below it.
**Formalization:** Uses the actual prefix intersections and omega-recursion graph, with no additional Choice premise. -/
theorem isClub_diagonalInter {k F : V} (hk : IsRegularCardinal k)
    (hu : (omega : V) ∈ˢ k) (hF : ∀ i, i ∈ˢ k → IsClub k (value F i)) :
    IsClub k (diagonalInter k F) := by
  have hkl := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  have hc : ∀ x, x ∈ˢ k → IsClub k (indexedInter k (vsucc x) F) := by
    intro x hx
    exact isClub_indexedInter hk hu (hkl.succ_mem hx)
      (fun i hi => hF i (hk.1.ordinal.transitive _ _ (hkl.succ_mem hx) hi))
  have hclosed := isClosedIn_diagonalInter hk.1.ordinal (fun i hi => (hF i hi).toIsClosedIn)
  refine ⟨hclosed, (cofinalSubset_iff_above hk.1.ordinal hclosed.subset).mpr ?_⟩
  intro a ha
  let H := fun x => nextIn k (indexedInter k (vsucc x) F) x
  have hnext : ∀ x, x ∈ˢ k → H x ∈ˢ k ∧ H x ∈ˢ indexedInter k (vsucc x) F ∧ x ∈ˢ H x := by
    intro x hx
    exact nextIn_spec hk.1.ordinal (hc x hx).unbounded hx
  have hH : ∀ x, x ∈ˢ k → H x ∈ˢ k ∧ x ∈ˢ H x :=
    fun x hx => ⟨(hnext x hx).1, (hnext x hx).2.2⟩
  have hi := omegaIteration_bounded_limit hk hu ha H hH
  let b := sequenceSup (omegaIteration H a)
  have hs := omegaIteration_sequence H a
  refine ⟨b, mem_diagonalInter.mpr ⟨hi.2.2.1, ?_⟩, ?_⟩
  · intro i hib
    have hik := hk.1.ordinal.transitive _ _ hi.2.2.1 hib
    apply (hF i hik).mem_of_limitPoint b hi.2.2.1
    apply (isLimitPoint_iff_above hi.2.1.1 hi.2.1.2.1).mpr
    intro x hxb
    have hiO := hi.2.1.1.1.mem hib
    have hxO := hi.2.1.1.1.mem hxb
    let m := ordinalMax i x
    have hm := ordinal_max hiO hxO
    have hmb := (ordinalMax_mem_iff hiO hxO hi.2.1.1.1).mpr ⟨hib, hxb⟩
    obtain ⟨n, hn, hmn⟩ := (mem_sequenceSup hs.2.1).mp hmb
    have hnω := hs.2.2 ▸ hn
    have hnk := function_value_mem hi.1 hnω
    have hin := ordinal_le_lt_mem hiO hm (hk.1.ordinal.mem hnk)
      (subset_binUnion_left i x) hmn
    have hxn := ordinal_le_lt_mem hxO hm (hk.1.ordinal.mem hnk)
      (subset_binUnion_right i x) hmn
    have hnb : H (value (omegaIteration H a) n) ∈ˢ b := by
      have hh := hi.2.2.2 (vsucc n) (vsucc_mem_omega hnω)
      rwa [omegaIteration_succ H a hnω] at hh
    refine ⟨H (value (omegaIteration H a) n),
      (mem_indexedInter.mp (hnext _ hnk).2.1).2 i (mem_vsucc.mpr (Or.inl hin)), hnb, ?_⟩
    exact (hk.1.ordinal.mem (hH _ hnk).1).transitive _ _ (hH _ hnk).2 hxn
  · have h := hi.2.2.2 empty empty_mem_omega
    rwa [omegaIteration_zero] at h

/-!
## The dual diagonal union

Taking complements exchanges the diagonal intersection with a
**diagonal union**: a point belongs when it already belongs to
one coordinate whose index is below it. This pointwise De Morgan
law is the link between normal filters and normal ideals.
-/

/-- **Source:** Jech, Chapter 8, diagonal union following Corollary 8.5, p.93.
**Definition:** The diagonal union contains points appearing in some coordinate whose index is earlier than the point.
**Rationale:** This is the complement-dual of the diagonal intersection.
**Formalization:** The union is bounded by the actual ambient carrier. -/
noncomputable def diagonalUnion (k F : V) : V :=
  sep k (fun x => ∃ i, i ∈ˢ x ∧ x ∈ˢ value F i)

/-- **Source:** Jech, Chapter 8, diagonal union formula, p.93.
**Statement:** Diagonal union membership supplies an earlier index and membership in its coordinate.
**Proof:** Expand Separation.
**Formalization:** Retains the ambient membership condition. -/
theorem mem_diagonalUnion {k F x : V} :
    x ∈ˢ diagonalUnion k F ↔ x ∈ˢ k ∧ ∃ i, i ∈ˢ x ∧ x ∈ˢ value F i := mem_sep

/-- **Source:** Jech, Chapter 8, dual normality after Corollary 8.5, p.93.
**Statement:** The complement of a diagonal intersection is the diagonal union of the coordinate complements.
**Proof:** Negating the universal earlier-index test gives a failing coordinate, and ordinal transitivity puts that index in the family domain.
**Formalization:** Complementation is relative to the carrier and is applied through an actual graph. -/
theorem complement_diagonalInter {k F : V} (hk : IsOrdinal k) :
    diff k (diagonalInter k F) = diagonalUnion k (graph k (fun i => diff k (value F i))) := by
  classical
  apply ext
  intro x
  rw [mem_diff, mem_diagonalUnion]
  constructor
  · rintro ⟨hx, hn⟩
    have hfail : ∃ i, i ∈ˢ x ∧ ¬ x ∈ˢ value F i := by
      apply Classical.byContradiction
      intro hh
      apply hn
      refine mem_diagonalInter.mpr ⟨hx, ?_⟩
      intro i hi
      apply Classical.byContradiction
      intro hf
      exact hh ⟨i, hi, hf⟩
    obtain ⟨i, hi, hf⟩ := hfail
    refine ⟨hx, i, hi, ?_⟩
    rw [value_graph_on k _ (hk.transitive _ _ hx hi)]
    exact mem_diff.mpr ⟨hx, hf⟩
  · rintro ⟨hx, i, hi, hh⟩
    rw [value_graph_on k _ (hk.transitive _ _ hx hi)] at hh
    exact ⟨hx, fun hd => (mem_diff.mp hh).2 ((mem_diagonalInter.mp hd).2 i hi)⟩

/-- **Source:** Jech, Chapter 8, Corollary 8.5, p.93.
**Statement:** Enlarging every coordinate enlarges the diagonal intersection.
**Proof:** Each earlier coordinate comparison applies by ordinal transitivity.
**Formalization:** No closedness or graph-function hypothesis is needed for this pointwise inclusion. -/
theorem diagonalInter_mono {k F G : V} (hk : IsOrdinal k)
    (hFG : ∀ i, i ∈ˢ k → value F i ⊆ˢ value G i) :
    diagonalInter k F ⊆ˢ diagonalInter k G := by
  intro x hx
  obtain ⟨hxk, hh⟩ := mem_diagonalInter.mp hx
  exact mem_diagonalInter.mpr ⟨hxk, fun i hi => hFG i (hk.transitive _ _ hxk hi) x (hh i hi)⟩

end Jech.Chapter08
