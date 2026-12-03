import Jech.Chapter05.SmallAvoidance
import Jech.Chapter04.RealPerfectCardinals
import Jech.Chapter04.TopologicalCardinals

/-!
# A large set with no perfect subset

## Exercise 5.1: protecting two selections at every stage

**Statement.** Assuming AC, there is a subset of the real line of
cardinality $2^{\aleph_0}$ that contains no nonempty perfect set.

Every nonempty perfect real set has continuum cardinality, by
Theorem 4.5. There are at most continuum many such sets, because
the entire family of closed real sets has that size. Enumerate
the perfect sets, allowing repetitions, over the continuum cardinal.

At each stage choose two fresh points of the current perfect set.
Put the first point into a family $A$ and reserve the second in
a disjoint family $B$. Later first points must avoid **both** earlier
families. This protection is essential: reserving a point outside
the first family at its own stage alone would not prevent a later
stage from putting it into $A$.

The earlier-stage estimate guarantees that fresh points remain.
Before stage $\alpha<\mathfrak c$, the forbidden set has cardinality
at most the size of two images of $\alpha$, plus one point. This is
strictly less than $\mathfrak c$, even if $\mathfrak c$ is singular.
The current perfect set has size $\mathfrak c$, so it cannot have
been exhausted.

The first points are all distinct, hence $|A|=\mathfrak c$.
Every perfect set contains one of the reserved second points, and
none of these belong to $A$. Therefore no perfect set is contained
in $A$. Our construction also puts a first point in each perfect
set, so both $A$ and its complement meet every perfect set.

<details class="proof" markdown="1">
<summary>Solution to Exercise 5.1</summary>

Fix one choice function on all nonempty subsets of the real line.
For an earlier history $s$, let $D_s$ be the union of its first-
and second-coordinate images. At stage $\alpha$, first choose
$a_\alpha\in P_\alpha\setminus D_s$, then choose
$b_\alpha\in P_\alpha\setminus(D_s\cup\{a_\alpha\})$.
Both differences are nonempty by the preceding cardinal estimate.
The transfinite recursion theorem collects these ordered pairs
into one actual graph of length $\mathfrak c$.

If $\alpha<\beta$, both points chosen at $\alpha$ occur in the
forbidden history at $\beta$. Thus first points do not repeat,
second points do not repeat, and points in the two families never
coincide. Replacement forms their ranges $A$ and $B$ as sets.
Each range has a bijective enumeration of length $\mathfrak c$.

Given a perfect set $P$, choose an index at which the enumeration
lists it. The corresponding second point belongs to $P\cap B$
and therefore lies outside $A$. This excludes $P\subseteq A$.
The same index supplies a first point in $P\cap A$.

The formal construction below first proves this argument for any
bounded family of sufficiently large sets. The real specialization
then uses the already checked cardinality theorems for perfect and
closed real sets.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def bernsteinUsed (s : V) : V :=
  binUnion (image (fun i => pairFirst (value s i)) (dom s))
    (image (fun i => pairSecond (value s i)) (dom s))

private noncomputable def bernsteinFirst (c e s : V) : V :=
  value c (diff (value e (dom s)) (bernsteinUsed s))

private noncomputable def bernsteinSecond (c e s : V) : V :=
  value c (diff (value e (dom s))
    (binUnion (bernsteinUsed s) (sing (bernsteinFirst c e s))))

private noncomputable def bernsteinStep (c e s : V) : V :=
  kpair (bernsteinFirst c e s) (bernsteinSecond c e s)

private structure IsFreshPair (P S p : V) : Prop where
  left_mem : pairFirst p ∈ˢ P
  right_mem : pairSecond p ∈ˢ P
  left_fresh : ¬ pairFirst p ∈ˢ S
  right_fresh : ¬ pairSecond p ∈ˢ S
  distinct : pairFirst p ≠ pairSecond p

private theorem bernsteinStep_spec (hAC : AxiomOfChoice V) {k X c e s : V}
    (hk : IsCardinal k) (hω : (omega : V) ∈ˢ k)
    (hc : IsChoiceFunction c (nonemptySubsets X))
    (hs : dom s ∈ˢ k) (hPX : value e (dom s) ⊆ˢ X)
    (hPk : CardinalLE k (value e (dom s))) :
    IsFreshPair (value e (dom s)) (bernsteinUsed s) (bernsteinStep c e s) := by
  have hfull : ∀ z : V, CardinalLT (binUnion (bernsteinUsed s) (sing z)) k := by
    intro z
    exact cardinalLT_two_images_adjoin hAC hk hω hs
      (fun i => pairFirst (value s i)) (fun i => pairSecond (value s i)) z
  have hsub : bernsteinUsed s ⊆ˢ binUnion (bernsteinUsed s) (sing (empty : V)) :=
    fun _ hx => mem_binUnion.mpr (Or.inl hx)
  have hsmall : CardinalLT (bernsteinUsed s) k := by
    apply cardinalLT_iff.mpr
    exact ⟨(cardinalLE_of_subset hsub).trans (hfull empty).1,
      fun h => (cardinalLT_iff.mp (hfull empty)).2 (h.trans (cardinalLE_of_subset hsub))⟩
  have hfirst : bernsteinFirst c e s ∈ˢ diff (value e (dom s)) (bernsteinUsed s) :=
    hc.2.2 _ (mem_nonemptySubsets.mpr
      ⟨Subset.trans sep_subset hPX, large_set_diff_nonempty hPk hsmall⟩)
  have hsecond : bernsteinSecond c e s ∈ˢ
      diff (value e (dom s)) (binUnion (bernsteinUsed s) (sing (bernsteinFirst c e s))) :=
    hc.2.2 _ (mem_nonemptySubsets.mpr
      ⟨Subset.trans sep_subset hPX,
        large_set_diff_nonempty hPk (hfull (bernsteinFirst c e s))⟩)
  have ha := mem_diff.mp hfirst
  have hb := mem_diff.mp hsecond
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [bernsteinStep, pairFirst_kpair, pairSecond_kpair]
  · exact ha.1
  · exact hb.1
  · exact ha.2
  · exact fun h => hb.2 (mem_binUnion.mpr (Or.inl h))
  · intro he
    exact hb.2 (mem_binUnion.mpr (Or.inr (mem_sing.mpr he.symm)))

private theorem bernstein_history_dom {f k a : V} (_hf : IsFunction f)
    (hd : dom f = k) (hk : IsOrdinal k) (ha : a ∈ˢ k) :
    dom (restrict f a) = a :=
  dom_restrict_eq_of_subset (by rw [hd]; exact hk.subset_of_mem ha)

private theorem bernstein_previous_left {f k a b : V} (hf : IsFunction f)
    (hd : dom f = k) (hk : IsOrdinal k) (hb : b ∈ˢ k) (hab : a ∈ˢ b) :
    pairFirst (value f a) ∈ˢ bernsteinUsed (restrict f b) := by
  have ha := hk.transitive _ _ hb hab
  unfold bernsteinUsed
  apply mem_binUnion.mpr
  apply Or.inl
  refine mem_image.mpr ⟨a, ?_, ?_⟩
  · rw [bernstein_history_dom hf hd hk hb]
    exact hab
  · rw [value_restrict hf (hd.symm ▸ ha) hab]

private theorem bernstein_previous_right {f k a b : V} (hf : IsFunction f)
    (hd : dom f = k) (hk : IsOrdinal k) (hb : b ∈ˢ k) (hab : a ∈ˢ b) :
    pairSecond (value f a) ∈ˢ bernsteinUsed (restrict f b) := by
  have ha := hk.transitive _ _ hb hab
  unfold bernsteinUsed
  apply mem_binUnion.mpr
  apply Or.inr
  refine mem_image.mpr ⟨a, ?_, ?_⟩
  · rw [bernstein_history_dom hf hd hk hb]
    exact hab
  · rw [value_restrict hf (hd.symm ▸ ha) hab]

/-- **Source:** Jech, Chapter 5, simultaneous recursive selections in
Exercise 5.1, p.59.
**Statement:** A nonempty family of at most k subsets of X, each of size
at least k, admits two disjoint k-sized subsets of X that each meet every
family member, whenever k is uncountable and AC holds.
**Proof:** Enumerate the family over k; recursively choose two points of
the current member avoiding both earlier coordinate images and each other.
**Formalization:** The recursion, its two coordinate graphs, their ranges,
and all intersections are actual internal set constructions.
**Axiom note:** AC is explicit; no regularity of k is assumed. -/
theorem two_disjoint_transversals (hAC : AxiomOfChoice V) {k X S : V}
    (hk : IsCardinal k) (hω : (omega : V) ∈ˢ k)
    (hS : CardinalLE S k) (hne : S ≠ empty)
    (hfamily : ∀ P, P ∈ˢ S → P ⊆ˢ X ∧ CardinalLE k P) :
    ∃ A B, A ⊆ˢ X ∧ B ⊆ˢ X ∧ DisjointSets A B ∧
      EquinumerousSets A k ∧ EquinumerousSets B k ∧
      ∀ P, P ∈ˢ S →
        (∃ x, x ∈ˢ P ∧ x ∈ˢ A) ∧ (∃ x, x ∈ˢ P ∧ x ∈ˢ B) := by
  obtain ⟨e, he⟩ := projectsOnto_of_cardinalLE hS (nonempty_iff_ne_empty.mpr hne)
  obtain ⟨c, hc⟩ := hAC (nonemptySubsets X)
    (fun h => (mem_nonemptySubsets.mp h).2 rfl)
  let f := recursionSequence (bernsteinStep c e) hk.1
  have hf : IsFunction f := recursionSequence_isFunction _ _
  have hd : dom f = k := dom_recursionSequence _ _
  have hstage : ∀ a, a ∈ˢ k →
      IsFreshPair (value e a) (bernsteinUsed (restrict f a)) (value f a) := by
    intro a ha
    have hda := bernstein_history_dom hf hd hk.1 ha
    have hP := hfamily _ (function_value_mem he.1 ha)
    have h := bernsteinStep_spec hAC hk hω hc
      (hda.symm ▸ ha) (by rw [hda]; exact hP.1) (by rw [hda]; exact hP.2)
    rw [hda] at h
    rw [recursionSequence_equation (bernsteinStep c e) hk.1 ha]
    exact h
  have hleft : IsInjectionFrom (graph k (fun a => pairFirst (value f a))) k X := by
    apply graph_isInjectionFrom
    · intro a ha
      exact (hfamily _ (function_value_mem he.1 ha)).1 _ (hstage a ha).left_mem
    · intro a b ha hb hab
      rcases (hk.1.mem ha).trichotomy (hk.1.mem hb) with h | h | h
      · exact ((hstage b hb).left_fresh
          (hab ▸ bernstein_previous_left hf hd hk.1 hb h)).elim
      · exact h
      · exact ((hstage a ha).left_fresh
          (hab.symm ▸ bernstein_previous_left hf hd hk.1 ha h)).elim
  have hright : IsInjectionFrom (graph k (fun a => pairSecond (value f a))) k X := by
    apply graph_isInjectionFrom
    · intro a ha
      exact (hfamily _ (function_value_mem he.1 ha)).1 _ (hstage a ha).right_mem
    · intro a b ha hb hab
      rcases (hk.1.mem ha).trichotomy (hk.1.mem hb) with h | h | h
      · exact ((hstage b hb).right_fresh
          (hab ▸ bernstein_previous_right hf hd hk.1 hb h)).elim
      · exact h
      · exact ((hstage a ha).right_fresh
          (hab.symm ▸ bernstein_previous_right hf hd hk.1 ha h)).elim
  have hcross : ∀ a b, a ∈ˢ k → b ∈ˢ k →
      pairFirst (value f a) ≠ pairSecond (value f b) := by
    intro a b ha hb hab
    rcases (hk.1.mem ha).trichotomy (hk.1.mem hb) with h | heq | h
    · exact (hstage b hb).right_fresh
        (hab ▸ bernstein_previous_left hf hd hk.1 hb h)
    · subst b
      exact (hstage a ha).distinct hab
    · exact (hstage a ha).left_fresh
        (hab.symm ▸ bernstein_previous_right hf hd hk.1 ha h)
  let A := ran (graph k (fun a => pairFirst (value f a)))
  let B := ran (graph k (fun a => pairSecond (value f a)))
  have hAmem : ∀ x, x ∈ˢ A ↔ ∃ a, a ∈ˢ k ∧ x = pairFirst (value f a) := by
    intro x
    constructor
    · intro hx
      obtain ⟨a, hpair⟩ := mem_ran.mp hx
      have h := kpair_mem_graph.mp hpair
      exact ⟨a, h.1, h.2⟩
    · rintro ⟨a, ha, he⟩
      exact mem_ran.mpr ⟨a, kpair_mem_graph.mpr ⟨ha, he⟩⟩
  have hBmem : ∀ x, x ∈ˢ B ↔ ∃ a, a ∈ˢ k ∧ x = pairSecond (value f a) := by
    intro x
    constructor
    · intro hx
      obtain ⟨a, hpair⟩ := mem_ran.mp hx
      have h := kpair_mem_graph.mp hpair
      exact ⟨a, h.1, h.2⟩
    · rintro ⟨a, ha, he⟩
      exact mem_ran.mpr ⟨a, kpair_mem_graph.mpr ⟨ha, he⟩⟩
  refine ⟨A, B, hleft.1.2.2, hright.1.2.2, ?_,
    (show EquinumerousSets k A from ⟨_, hleft.toRange⟩).symm,
    (show EquinumerousSets k B from ⟨_, hright.toRange⟩).symm, ?_⟩
  · intro x hxA hxB
    obtain ⟨a, ha, hxa⟩ := (hAmem x).mp hxA
    obtain ⟨b, hb, hxb⟩ := (hBmem x).mp hxB
    exact hcross a b ha hb (hxa.symm.trans hxb)
  · intro P hP
    obtain ⟨a, ha, hea⟩ := surjection_value_surjective he hP
    have hp := hstage a ha
    rw [hea] at hp
    exact ⟨⟨_, hp.left_mem, (hAmem _).mpr ⟨a, ha, rfl⟩⟩,
      ⟨_, hp.right_mem, (hBmem _).mpr ⟨a, ha, rfl⟩⟩⟩

/-- **Source:** Jech, Chapter 5, family enumerated in Exercise 5.1, p.59.
**Definition:** The internal family of nonempty perfect real subsets.
**Rationale:** It is the family that the recursive construction must meet.
**Formalization:** Separation from the real power set makes it an actual set;
the source convention that perfect sets are nonempty is retained. -/
noncomputable def perfectRealSets : V :=
  sep (power realSet) (IsPerfectSet realTopology realSet)

/-- **Source:** Jech, Chapter 5, perfect-set family in Exercise 5.1, p.59.
**Statement:** Membership in the constructed family is exactly perfectness
as a real subset.
**Proof:** Closedness supplies the power-set bound needed by Separation.
**Formalization:** Uses the already verified real topology and perfect-set predicate. -/
theorem mem_perfectRealSets {P : V} :
    P ∈ˢ (perfectRealSets : V) ↔ IsPerfectSet realTopology realSet P := by
  constructor
  · exact fun h => (mem_sep.mp h).2
  · intro h
    exact mem_sep.mpr ⟨mem_power.mpr h.2.1.1, h⟩

/-- **Source:** Jech, Chapter 5, perfect-set enumeration in Exercise 5.1, p.59.
**Statement:** There are at most continuum many perfect real sets, and
the family is nonempty.
**Proof:** It is a subfamily of the closed real sets, whose cardinality is
continuum; the whole real line is perfect.
**Formalization:** The bound is an internal injection between actual set carriers. -/
theorem perfectRealSets_size :
    CardinalLE (perfectRealSets : V) realSet ∧ (perfectRealSets : V) ≠ empty := by
  refine ⟨(cardinalLE_of_subset ?_).trans real_closed_sets_equinumerous_reals.cardinalLE, ?_⟩
  · intro P hP
    exact mem_closedSets.mpr (mem_perfectRealSets.mp hP).2.1
  · exact ne_empty_of_mem (mem_perfectRealSets.mpr (real_perfect (V := V)))

/-- **Source:** Jech, Chapter 5, strengthened construction in Exercise 5.1, p.59.
**Statement:** Under AC there is a continuum-sized real subset such that
every nonempty perfect real set meets both it and its complement.
**Proof:** Apply the two-transversal construction to the actual perfect-set family;
the perfect-set and closed-family cardinality theorems supply its hypotheses.
**Formalization:** Neither CH nor regularity of the continuum is assumed. -/
theorem bernstein_real_set_exists (hAC : AxiomOfChoice V) :
    ∃ A : V, A ⊆ˢ realSet ∧ EquinumerousSets A realSet ∧
      ∀ P, IsPerfectSet realTopology realSet P →
        (∃ x, x ∈ˢ P ∧ x ∈ˢ A) ∧ (∃ x, x ∈ˢ P ∧ ¬ x ∈ˢ A) := by
  let k := cardinality hAC (realSet : V)
  have hk : IsCardinal k := cardinality_isCardinal hAC realSet
  have hRk : EquinumerousSets (realSet : V) k := cardinality_equinumerous hAC realSet
  have hω : (omega : V) ∈ˢ k := by
    have h := (cardinality_lt_iff hAC).mpr (omega_cardinalLT_reals (V := V))
    rwa [cardinality_omega] at h
  have hSk : CardinalLE (perfectRealSets : V) k :=
    perfectRealSets_size.1.trans hRk.cardinalLE
  have hfamily : ∀ P, P ∈ˢ (perfectRealSets : V) →
      P ⊆ˢ realSet ∧ CardinalLE k P := by
    intro P hP
    have hp := mem_perfectRealSets.mp hP
    exact ⟨hp.2.1.1, hRk.symm.cardinalLE.trans (perfect_real_equinumerous hp).symm.cardinalLE⟩
  obtain ⟨A, B, hA, _, hdisjoint, hAk, _, hmeet⟩ :=
    two_disjoint_transversals hAC hk hω hSk perfectRealSets_size.2 hfamily
  refine ⟨A, hA, hAk.trans hRk.symm, ?_⟩
  intro P hP
  obtain ⟨ha, b, hbP, hbB⟩ := hmeet P (mem_perfectRealSets.mpr hP)
  exact ⟨ha, ⟨b, hbP, fun hbA => hdisjoint b hbA hbB⟩⟩

/-- **Source:** Jech, Chapter 5, Exercise 5.1, p.59.
**Statement:** Under AC, a real subset of continuum cardinality exists
that contains no nonempty perfect subset.
**Proof:** Every perfect set meets the complement of the constructed
Bernstein set, so it cannot be contained in that set.
**Formalization:** Cardinality is witnessed by an internal bijection with
the real carrier, already proved to have cardinality two to the aleph zero. -/
theorem exercise_5_1 (hAC : AxiomOfChoice V) :
    ∃ A : V, A ⊆ˢ realSet ∧ EquinumerousSets A realSet ∧
      ∀ P, IsPerfectSet realTopology realSet P → ¬ P ⊆ˢ A := by
  obtain ⟨A, hA, he, hmeet⟩ := bernstein_real_set_exists hAC
  refine ⟨A, hA, he, ?_⟩
  intro P hP hPA
  obtain ⟨x, hxP, hxA⟩ := (hmeet P hP).2
  exact hxA (hPA x hxP)

end Jech.Chapter05
