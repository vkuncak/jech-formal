import Jech.Chapter03.Countability

/-!
# Dedekind finiteness

## Recognizing infinity by shifting a set into itself

A set is **Dedekind finite** if it has no bijection with a proper subset
of itself. A set that fails this condition is **Dedekind infinite**.
This definition concerns self-embeddings, whereas ordinary finiteness
concerns counting by one natural ordinal.

An injective map from a set to itself is a bijection onto its range.
Consequently Dedekind infinitude is equivalent to the existence of an
injective self-map that misses at least one member. The equivalence is
useful because such a missing member can start a sequence of distinct
iterates.

The natural numbers give the first example: successor maps them
injectively into themselves and misses zero. More generally, a set
containing a countable subset can shift that subset one place and fix
every point outside it.

## Exercise 3.14: a countable subset is exactly what is needed

**Statement.** A set is Dedekind infinite if and only if it contains a
countable subset.

<details class="proof" markdown="1">
<summary>Solution</summary>

Let $f:S\to S$ be injective and let $a$ be outside its range. Form the
internal sequence $a_0=a$, $a_{n+1}=f(a_n)$. Every term lies in $S$.
If two terms were equal, repeated cancellation of $f$ would either
identify their indices or put the starting point in the range of $f$.
The latter is impossible. Thus the sequence injects $\omega$ into $S$,
and its range is a countable subset.

Conversely, let $i:\omega\to S$ be injective. Send $i(n)$ to $i(n+1)$
and fix every point outside the range of $i$. The two pieces do not
interfere: the shifted points stay in that range, while all fixed points
stay outside it. The resulting self-map is injective and misses $i(0)$.
It is therefore a bijection onto a proper subset of $S$.

The iteration uses the already proved recursion theorem. Its domain,
range, and graph are actual internal sets. No choice of a countable
sequence from arbitrary nonempty sets is assumed: the next term is
uniquely determined by the given function.

</details>
-/

namespace Jech.Chapter03

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 3, Dedekind finiteness before Exercise 3.14,
pp. 34–35. **Definition:** Every subset equinumerous with the carrier is
the whole carrier. **Rationale:** This excludes bijections onto proper
subsets. **Formalization:** Subsets and bijection witnesses are internal sets. -/
def DedekindFinite (A : V) : Prop :=
  ∀ B, B ⊆ˢ A → EquinumerousSets A B → B = A

/-- **Source:** Jech, Chapter 3, Dedekind infinitude, pp. 34–35.
**Definition:** A set is Dedekind infinite when it is not Dedekind finite.
**Rationale:** This retains the source distinction from ordinary infinitude.
**Formalization:** The proper-subset witness is derived below by classical logic. -/
def DedekindInfinite (A : V) : Prop := ¬ DedekindFinite A

/-- **Source:** Jech, Chapter 3, self-map formulation of Dedekind infinitude,
pp. 34–35. **Statement:** Dedekind infinitude is equivalent to an injective
self-map with proper range. **Proof:** A bijection to a subset is an
injection into the whole set; an injection is bijective onto its range.
**Formalization:** The range inequality is explicit. -/
theorem dedekindInfinite_iff_self_injection {A : V} :
    DedekindInfinite A ↔ ∃ f, IsInjectionFrom f A A ∧ ran f ≠ A := by
  classical
  constructor
  · intro hA
    have hB : ∃ B, B ⊆ˢ A ∧ EquinumerousSets A B ∧ B ≠ A := by
      apply Classical.byContradiction
      intro hn
      apply hA
      intro B hBA he
      apply Classical.byContradiction
      intro hne
      exact hn ⟨B, hBA, he, hne⟩
    obtain ⟨B, hBA, ⟨f, hf⟩, hne⟩ := hB
    refine ⟨f, ⟨⟨hf.1.1, hf.1.2.1, fun x hx => hBA x (hf.1.2.2 x hx)⟩,
      hf.2.1⟩, ?_⟩
    exact fun he => hne (hf.2.2.symm.trans he)
  · rintro ⟨f, hf, hne⟩ hA
    exact hne (hA (ran f) hf.1.2.2 ⟨f, hf.toRange⟩)

/-- **Source:** Jech, Chapter 3, the orbit in Exercise 3.14, p. 35.
**Statement:** Iterating a map that preserves a carrier keeps every natural
iterate in that carrier. **Proof:** Internal natural induction uses the
iteration's zero and successor equations. **Formalization:** This is a value
property of the existing set-coded omega sequence. -/
theorem omegaIteration_mem_carrier {A a : V} (H : V → V) (ha : a ∈ˢ A)
    (hH : ∀ x, x ∈ˢ A → H x ∈ˢ A) {n : V} (hn : n ∈ˢ (omega : V)) :
    value (omegaIteration H a) n ∈ˢ A := by
  apply natural_induction (fun n => value (omegaIteration H a) n ∈ˢ A) _ _ hn
  · rw [omegaIteration_zero]
    exact ha
  · intro n hn ih
    rw [omegaIteration_succ H a hn]
    exact hH _ ih

/-- **Source:** Jech, Chapter 3, distinct orbit values in Exercise 3.14, p. 35.
**Statement:** The orbit of a point omitted by an injective self-map has distinct values at distinct natural ordinals.
**Proof:** Induct on the first ordinal index. An equality with zero would put the
initial point in the range unless both indices are zero. At two successors,
cancel the injective map and apply the earlier case.
**Formalization:** The indices and the orbit are internal sets. -/
theorem omitted_orbit_injective {f A a i j : V} (hf : IsInjectionFrom f A A)
    (ha : a ∈ˢ A) (hmiss : ¬ a ∈ˢ ran f) (hi : i ∈ˢ (omega : V)) (hj : j ∈ˢ (omega : V))
    (he : value (omegaIteration (value f) a) i = value (omegaIteration (value f) a) j) : i = j := by
  let s := omegaIteration (value f) a
  have hm {n : V} (hn : n ∈ˢ (omega : V)) : value s n ∈ˢ A :=
    omegaIteration_mem_carrier (value f) ha (fun _ hx => function_value_mem hf.1 hx) hn
  have hz : value s empty = a := omegaIteration_zero (value f) a
  have hs {n : V} (hn : n ∈ˢ (omega : V)) : value s (vsucc n) = value f (value s n) :=
    omegaIteration_succ (value f) a hn
  have hnext {n : V} (hn : n ∈ˢ (omega : V)) : value s (vsucc n) ≠ a := by
    intro h
    apply hmiss
    rw [hs hn] at h
    exact h ▸ value_mem_ran hf.1.1 (hf.1.2.1.symm ▸ hm hn)
  let P (n : V) := ∀ m, m ∈ˢ (omega : V) → value s n = value s m → n = m
  have hbase : P empty := by
    intro m hm heq
    classical
    by_cases h : m = empty
    · exact h.symm
    · obtain ⟨m', hm', rfl⟩ := natural_is_successor hm h
      exact (hnext hm' (heq.symm.trans hz)).elim
  have hstep (n : V) (hn : n ∈ˢ (omega : V)) (ih : P n) : P (vsucc n) := by
    intro m hm' heq
    classical
    by_cases h : m = empty
    · exact (hnext hn (heq.trans (h.symm ▸ hz))).elim
    · obtain ⟨k, hk, rfl⟩ := natural_is_successor hm' h
      rw [hs hn, hs hk] at heq
      exact congrArg vsucc (ih _ hk (hf.value_injective (hm hn) (hm hk) heq))
  exact (natural_induction P hbase hstep hi) _ hj he

/-- **Source:** Jech, Chapter 3, distinct orbit values in Exercise 3.14, p. 35.
**Statement:** Distinct numeral names give distinct values in the omitted-point orbit.
**Proof:** Apply ordinal-index injectivity and read equality of the two numeral codes.
**Formalization:** The Lean numeral type is used in this compatibility theorem. -/
theorem omitted_orbit_vnat_injective {f A a : V} (hf : IsInjectionFrom f A A)
    (ha : a ∈ˢ A) (hmiss : ¬ a ∈ˢ ran f) {i j : Nat}
    (he : value (omegaIteration (value f) a) (vnat i) =
      value (omegaIteration (value f) a) (vnat j)) : i = j :=
  finiteOrdinal_eq_iff.mp (omitted_orbit_injective hf ha hmiss (vnat_mem_omega i) (vnat_mem_omega j) he)

/-- **Source:** Jech, Chapter 3, forward implication of Exercise 3.14, p. 35.
**Statement:** Every Dedekind infinite set admits an injection from omega.
**Proof:** Choose one point omitted by the injective self-map and use its
distinct internal orbit. **Formalization:** The injection witness is the
omega iteration graph itself. -/
theorem DedekindInfinite.omega_cardinalLE {A : V} (hA : DedekindInfinite A) :
    CardinalLE (omega : V) A := by
  classical
  obtain ⟨f, hf, hne⟩ := dedekindInfinite_iff_self_injection.mp hA
  have hmiss : ∃ a, a ∈ˢ A ∧ ¬ a ∈ˢ ran f := by
    apply Classical.byContradiction
    intro hn
    apply hne
    apply Subset.antisymm hf.1.2.2
    intro a ha
    apply Classical.byContradiction
    intro hnr
    exact hn ⟨a, ha, hnr⟩
  obtain ⟨a, ha, hnr⟩ := hmiss
  let s := omegaIteration (value f) a
  have hs : IsSequence s omega := omegaIteration_sequence _ _
  have hm : ∀ n, n ∈ˢ (omega : V) → value s n ∈ˢ A :=
    fun _ hn => omegaIteration_mem_carrier (value f) ha
      (fun _ hx => function_value_mem hf.1 hx) hn
  have ht : IsFunctionFrom s omega A := by
    refine ⟨hs.2.1, hs.2.2, ?_⟩
    intro y hy
    obtain ⟨n, hn, rfl⟩ := (sequence_enumerates_range hs).mp hy
    exact hm n hn
  refine ⟨s, ht, ?_⟩
  intro x y z hx hy
  have hxω : x ∈ˢ (omega : V) := hs.2.2 ▸ mem_dom.mpr ⟨z, hx⟩
  have hyω : y ∈ˢ (omega : V) := hs.2.2 ▸ mem_dom.mpr ⟨z, hy⟩
  have he : value s x = value s y :=
    (value_eq_of_pair hs.2.1 hx).trans (value_eq_of_pair hs.2.1 hy).symm
  exact omitted_orbit_injective hf ha hnr hxω hyω he

/-- **Source:** Jech, Chapter 3, shifting a countable subset in Exercise 3.14,
p. 35. **Statement:** A set admitting an injection from omega is Dedekind
infinite. **Proof:** Shift the injected copy by successor and fix its
complement. The resulting injection misses the image of zero.
**Formalization:** The inverse is used only on the injection's range; all
pieces form one internal graph on the original carrier. -/
theorem dedekindInfinite_of_omega_cardinalLE {A : V} (h : CardinalLE (omega : V) A) :
    DedekindInfinite A := by
  classical
  obtain ⟨f, hf⟩ := h
  have hi := inverse_isBijectionFrom hf.toRange
  let F := fun x : V => if x ∈ˢ ran f then
    value f (vsucc (value (Jech.Chapter01.inverse f) x)) else x
  have hn : ∀ x, x ∈ˢ ran f → value (Jech.Chapter01.inverse f) x ∈ˢ (omega : V) :=
    fun _ hx => function_value_mem hi.1 hx
  have hF_range : ∀ x, x ∈ˢ ran f → F x ∈ˢ ran f := by
    intro x hx
    dsimp [F]
    rw [ite_eq_left hx]
    exact value_mem_ran hf.1.1 (hf.1.2.1.symm ▸ vsucc_mem_omega (hn x hx))
  have hm : ∀ x, x ∈ˢ A → F x ∈ˢ A := by
    intro x hx
    by_cases hr : x ∈ˢ ran f
    · exact hf.1.2.2 _ (hF_range x hr)
    · simpa only [F, ite_eq_right hr] using hx
  have hFi : ∀ x y, x ∈ˢ A → y ∈ˢ A → F x = F y → x = y := by
    intro x y _ _ he
    by_cases hx : x ∈ˢ ran f <;> by_cases hy : y ∈ˢ ran f
    · dsimp [F] at he
      rw [ite_eq_left hx, ite_eq_left hy] at he
      have hs := hf.value_injective (vsucc_mem_omega (hn x hx))
        (vsucc_mem_omega (hn y hy)) he
      have hnxy := congrArg sUnion hs
      rw [(ordinal_natural (hn x hx)).union_succ,
        (ordinal_natural (hn y hy)).union_succ] at hnxy
      exact (bijection_value_inverse hf.toRange hx).symm.trans
        ((congrArg (value f) hnxy).trans (bijection_value_inverse hf.toRange hy))
    · have hfy : F y = y := ite_eq_right hy
      exact False.elim (hy ((he.trans hfy) ▸ hF_range x hx))
    · have hfx : F x = x := ite_eq_right hx
      exact False.elim (hx ((he.symm.trans hfx) ▸ hF_range y hy))
    · simpa only [F, ite_eq_right hx, ite_eq_right hy] using he
  have hzero : value f empty ∈ˢ ran f :=
    value_mem_ran hf.1.1 (hf.1.2.1.symm ▸ empty_mem_omega)
  have hmiss : ∀ x, x ∈ˢ A → F x ≠ value f empty := by
    intro x _ he
    by_cases hx : x ∈ˢ ran f
    · dsimp [F] at he
      rw [ite_eq_left hx] at he
      have hs := hf.value_injective (vsucc_mem_omega (hn x hx)) empty_mem_omega he
      exact not_mem_empty _ (hs ▸ self_mem_vsucc (value (Jech.Chapter01.inverse f) x))
    · have hfx : F x = x := ite_eq_right hx
      exact hx ((hfx.symm.trans he).symm ▸ hzero)
  apply dedekindInfinite_iff_self_injection.mpr
  refine ⟨graph A F, graph_isInjectionFrom hm hFi, ?_⟩
  intro hr
  have hz : value f empty ∈ˢ ran (graph A F) :=
    hr.symm ▸ function_value_mem hf.1 empty_mem_omega
  obtain ⟨x, hx⟩ := mem_ran.mp hz
  obtain ⟨hxA, he⟩ := kpair_mem_graph.mp hx
  exact hmiss x hxA he.symm

/-- **Source:** Jech, Chapter 3, Exercise 3.14, p. 35.
**Statement:** Dedekind infinitude is equivalent to admitting an injection
from omega. **Proof:** Combine the distinct-orbit and shifting constructions.
**Formalization:** Both implications produce actual internal function graphs. -/
theorem dedekindInfinite_iff_omega_cardinalLE {A : V} :
    DedekindInfinite A ↔ CardinalLE (omega : V) A :=
  ⟨DedekindInfinite.omega_cardinalLE, dedekindInfinite_of_omega_cardinalLE⟩

/-- **Source:** Jech, Chapter 3, Exercise 3.14, p. 35.
**Statement:** A set is Dedekind infinite exactly when it contains a
countable subset. **Proof:** The range of an omega injection is countable;
conversely a countable subset supplies such an injection by inclusion.
**Formalization:** Uses the exact-countability convention established earlier. -/
theorem dedekindInfinite_iff_countable_subset {A : V} :
    DedekindInfinite A ↔ ∃ B, B ⊆ˢ A ∧ CountableSet B := by
  rw [dedekindInfinite_iff_omega_cardinalLE]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨ran f, hf.1.2.2, (show EquinumerousSets omega (ran f) from ⟨f, hf.toRange⟩).symm⟩
  · rintro ⟨B, hBA, hB⟩
    exact hB.symm.cardinalLE.trans (cardinalLE_of_subset hBA)

/-!
## Ordinary finiteness and Dedekind finiteness

Every finite set is Dedekind finite: an injection of $\omega$ into a
finite set would make $\omega$ finite by taking the inverse map on its
range. Choice implies the converse for arbitrary sets; ZF alone does not
establish it. We retain that distinction rather than identifying the two notions in this chapter.

Within an at most countable set, however, the distinction disappears.
An infinite at most countable set is countable, hence Dedekind infinite.
In particular, every at most countable subset of a Dedekind finite set
is finite. This observation is the main tool in the next closure results.

<details class="proof" markdown="1">
<summary>Proof of the finite and countable boundaries</summary>

If $i:\omega\to A$ is injective and $A$ is finite, its inverse on
the range covers $\omega$ using inputs from the finite set $A$.
Finite-image closure would make $\omega$ finite, a contradiction.
Thus a finite $A$ has no omega injection and is Dedekind finite.

If a subset $B$ of a Dedekind finite $A$ were countable, an enumeration
of $B$ followed by inclusion would inject $\omega$ into $A$. Hence an
at most countable $B$ must fall in the finite alternative of that definition.

</details>
-/

/-- **Source:** Jech, Chapter 3, Exercise 3.14 and its finiteness consequences,
pp. 34–35. **Statement:** Dedekind finiteness is equivalent to having no
omega injection. **Proof:** Negate the proved characterization of Dedekind
infinitude, using classical propositional reasoning.
**Formalization:** No simultaneous set-level choice is used. -/
theorem dedekindFinite_iff_no_omega_cardinalLE {A : V} :
    DedekindFinite A ↔ ¬ CardinalLE (omega : V) A := by
  constructor
  · intro hA hi
    exact dedekindInfinite_of_omega_cardinalLE hi hA
  · intro hn
    apply Classical.byContradiction
    intro hd
    exact hn (DedekindInfinite.omega_cardinalLE hd)

/-- **Source:** Jech, Chapter 3, hereditary Dedekind finiteness, pp. 34–35.
**Statement:** Every subset of a Dedekind finite set is Dedekind finite.
**Proof:** An omega injection into the subset would compose with inclusion.
**Formalization:** Inclusion has an explicit internal injection witness. -/
theorem DedekindFinite.subset {A B : V} (hA : DedekindFinite A) (hBA : B ⊆ˢ A) :
    DedekindFinite B := by
  apply dedekindFinite_iff_no_omega_cardinalLE.mpr
  intro hi
  exact (dedekindFinite_iff_no_omega_cardinalLE.mp hA)
    (hi.trans (cardinalLE_of_subset hBA))

/-- **Source:** Jech, Chapter 3, finite sets are Dedekind finite, p. 34.
**Statement:** Ordinary finiteness implies Dedekind finiteness.
**Proof:** The inverse of a hypothetical omega injection would cover omega
from a finite set, contradicting omega's infinitude.
**Formalization:** Uses only the finite-cover theorem and a single given map. -/
theorem finiteSet_dedekindFinite {A : V} (hA : FiniteSet A) : DedekindFinite A := by
  apply dedekindFinite_iff_no_omega_cardinalLE.mpr
  rintro ⟨f, hf⟩
  apply omega_infiniteSet (V := V)
  apply finiteSet_of_cover hA (value (Jech.Chapter01.inverse f))
  intro n hn
  exact ⟨value f n, function_value_mem hf.1 hn, bijection_inverse_value hf.toRange hn⟩

/-- **Source:** Jech, Chapter 3, natural numbers are Dedekind infinite, p. 34.
**Statement:** Omega is Dedekind infinite.
**Proof:** Its identity map is an omega injection, and the checked shifting
construction supplies the omitted-zero self-map.
**Formalization:** This is an internal-set assertion. -/
theorem omega_dedekindInfinite : DedekindInfinite (omega : V) :=
  dedekindInfinite_of_omega_cardinalLE (CardinalLE.refl _)

/-- **Source:** Jech, Chapter 3, comparison of the two finiteness notions,
p. 34. **Statement:** Every Dedekind infinite set is ordinarily infinite.
**Proof:** A finite set would be Dedekind finite by the preceding theorem.
**Formalization:** The reverse implication is not inferred without Choice. -/
theorem DedekindInfinite.infinite {A : V} (hA : DedekindInfinite A) : InfiniteSet A :=
  fun hf => hA (finiteSet_dedekindFinite hf)

/-- **Source:** Jech, Chapter 3, countable subsets in Exercise 3.15, p. 35.
**Statement:** An at most countable subset of a Dedekind finite set is finite.
**Proof:** The countable alternative would inject omega into the containing
set. **Formalization:** Uses exact countability and the proved omega criterion. -/
theorem DedekindFinite.finite_countable_subset {A B : V} (hA : DedekindFinite A)
    (hBA : B ⊆ˢ A) (hB : AtMostCountable B) : FiniteSet B := by
  rcases hB with hB | hB
  · exact hB
  · exact False.elim ((dedekindFinite_iff_no_omega_cardinalLE.mp hA)
      (hB.symm.cardinalLE.trans (cardinalLE_of_subset hBA)))

/-- **Source:** Jech, Chapter 3, finite closure used in Exercise 3.15(i),
p. 35. **Statement:** The Cartesian product of two finite sets is finite.
**Proof:** Kuratowski pairs lie in the double power set of the finite union.
**Formalization:** Uses the already proved finite power-set and subset laws,
so no external product type stands in for the internal carrier. -/
theorem finiteSet_prod {A B : V} (hA : FiniteSet A) (hB : FiniteSet B) :
    FiniteSet (prod A B) := by
  apply finiteSet_subset (finiteSet_power (finiteSet_power (finiteSet_binUnion hA hB)))
  intro p hp
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hp
  apply mem_power.mpr
  intro C hC
  change C ∈ˢ upair (sing a) (upair a b) at hC
  apply mem_power.mpr
  intro x hx
  rcases mem_upair.mp hC with rfl | rfl
  · exact mem_binUnion.mpr (Or.inl ((mem_sing.mp hx).symm ▸ ha))
  · rcases mem_upair.mp hx with rfl | rfl
    · exact mem_binUnion.mpr (Or.inl ha)
    · exact mem_binUnion.mpr (Or.inr hb)

/-!
## Exercise 3.15(i): unions and products of two Dedekind finite sets

**Statement.** If $A$ and $B$ are Dedekind finite, prove that both
$A\cup B$ and $A\times B$ are Dedekind finite.

<details class="proof" markdown="1">
<summary>Solution</summary>

Suppose first that $C\subseteq A\cup B$ is countable. Each of
$C\cap A$ and $C\cap B$ is at most countable and lies in a Dedekind
finite set, so each is finite. Their union is $C$, making $C$ finite,
a contradiction. Hence the union has no countable subset.

For a countable $C\subseteq A\times B$, take the images of $C$ under
the two coordinate maps. These images are at most countable and lie in
$A$ and $B$, respectively, so they are finite. The product of these
two finite coordinate sets contains $C$ and is finite. Again $C$ would
be finite. By Exercise 3.14, both constructions are Dedekind finite.

</details>
-/

/-- **Source:** Jech, Chapter 3, Exercise 3.15(i), p. 35, union part.
**Statement:** The binary union of Dedekind finite sets is Dedekind finite.
**Proof:** A countable subset splits into two at most countable intersections;
Dedekind finiteness makes both intersections finite.
**Formalization:** No countable union or family-choice principle is used. -/
theorem DedekindFinite.binUnion {A B : V} (hA : DedekindFinite A) (hB : DedekindFinite B) :
    DedekindFinite (binUnion A B) := by
  apply Classical.byContradiction
  intro hd
  obtain ⟨C, hC, hc⟩ := dedekindInfinite_iff_countable_subset.mp hd
  have hfA : FiniteSet (Jech.Chapter01.inter C A) := hA.finite_countable_subset
    (fun _ hx => (mem_inter.mp hx).2)
    (countable_subset_atMostCountable hc (fun _ hx => (mem_inter.mp hx).1))
  have hfB : FiniteSet (Jech.Chapter01.inter C B) := hB.finite_countable_subset
    (fun _ hx => (mem_inter.mp hx).2)
    (countable_subset_atMostCountable hc (fun _ hx => (mem_inter.mp hx).1))
  apply hc.infinite
  apply finiteSet_subset (finiteSet_binUnion hfA hfB)
  intro x hx
  rcases mem_binUnion.mp (hC x hx) with ha | hb
  · exact mem_binUnion.mpr (Or.inl (mem_inter.mpr ⟨hx, ha⟩))
  · exact mem_binUnion.mpr (Or.inr (mem_inter.mpr ⟨hx, hb⟩))

/-- **Source:** Jech, Chapter 3, Exercise 3.15(i), p. 35, product part.
**Statement:** The product of Dedekind finite sets is Dedekind finite.
**Proof:** The two coordinate images of a countable subset would be finite;
their finite product would then contain that countable subset.
**Formalization:** Coordinates are recovered from internal Kuratowski pairs. -/
theorem DedekindFinite.prod {A B : V} (hA : DedekindFinite A) (hB : DedekindFinite B) :
    DedekindFinite (prod A B) := by
  apply Classical.byContradiction
  intro hd
  obtain ⟨C, hC, hc⟩ := dedekindInfinite_iff_countable_subset.mp hd
  have hpA : image pairFirst C ⊆ˢ A := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨a, ha, b, _, rfl⟩ := mem_prod.mp (hC p hp)
    simpa only [pairFirst_kpair] using ha
  have hpB : image pairSecond C ⊆ˢ B := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨a, _, b, hb, rfl⟩ := mem_prod.mp (hC p hp)
    simpa only [pairSecond_kpair] using hb
  have hfA := hA.finite_countable_subset hpA (atMostCountable_image (Or.inr hc) pairFirst)
  have hfB := hB.finite_countable_subset hpB (atMostCountable_image (Or.inr hc) pairSecond)
  apply hc.infinite
  apply finiteSet_subset (finiteSet_prod hfA hfB)
  intro p hp
  obtain ⟨a, _, b, _, he⟩ := mem_prod.mp (hC p hp)
  rw [he]
  exact kpair_mem_prod.mpr
    ⟨mem_image.mpr ⟨p, hp, by rw [he, pairFirst_kpair]⟩,
      mem_image.mpr ⟨p, hp, by rw [he, pairSecond_kpair]⟩⟩

/-!
## Exercise 3.15(ii): finite injective sequences

**Statement.** If $A$ is Dedekind finite, prove that the set of all finite
one-to-one sequences in $A$ is Dedekind finite.

<details class="proof" markdown="1">
<summary>Solution</summary>

Suppose a countable collection $C$ of such sequences existed. Enumerate
its members as $s_0,s_1,\ldots$. Every entry used anywhere in these
sequences can be located by two natural indices: the sequence number and
the position within that finite sequence. The set of all entries is
therefore at most countable. More explicitly, use a fixed entry as a
default when the second index is outside the chosen sequence's domain;
if no entries occur, their union is simply empty.

All these entries lie in $A$, so Dedekind finiteness makes their set $E$
finite. If $E$ has $n$ members, a one-to-one sequence in $E$ has length
at most $n$. Its graph is consequently a subset of $n\times E$.
Thus all the sequences in $C$ belong to the finite set
$\mathcal P(n\times E)$, contradicting their countability.

The argument uses the order already present within each finite sequence.
It does not assert that an arbitrary countable union of finite sets is
countable without Choice.

</details>
-/

/-- **Source:** Jech, Chapter 3, Exercise 3.15(ii), p. 35.
**Definition:** The internal finite sequences whose graph is injective.
**Rationale:** Distinct positions must carry distinct entries.
**Formalization:** Separation restricts the established set of all finite
function graphs; no external list replaces the carrier. -/
noncomputable def finiteInjectiveSequences (A : V) : V :=
  sep (finiteSequences A) IsInjective

/-- **Source:** Jech, Chapter 3, coordinate collection in Exercise 3.15(ii),
p. 35. **Definition:** All values used in a set of sequence graphs.
**Rationale:** Two natural indices enumerate this set when the collection
of finite sequences is countable. **Formalization:** Replacement collects
their internal ranges and Union collects the values. -/
noncomputable def sequenceValues (C : V) : V := sUnion (image ran C)

/-- **Source:** Jech, Chapter 3, coordinate collection in Exercise 3.15(ii),
p. 35. **Statement:** A value occurs in the collection exactly when it
belongs to the range of one of its graphs.
**Proof:** Unpack Union and Replacement membership.
**Formalization:** No function or finiteness hypothesis is needed for this law. -/
theorem mem_sequenceValues {C x : V} :
    x ∈ˢ sequenceValues C ↔ ∃ s, s ∈ˢ C ∧ x ∈ˢ ran s := by
  constructor
  · intro hx
    obtain ⟨R, hR, hxR⟩ := mem_sUnion.mp hx
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hR
    exact ⟨s, hs, hxR⟩
  · rintro ⟨s, hs, hx⟩
    exact mem_sUnion.mpr ⟨ran s, mem_image.mpr ⟨s, hs, rfl⟩, hx⟩

/-- **Source:** Jech, Chapter 3, explicit double enumeration in Exercise 3.15(ii),
p. 35. **Statement:** All entries of a countable set of finite sequences
form an at most countable set. **Proof:** Enumerate the sequences, then
enumerate each sequence by its natural positions; use a fixed default only
for unused positions. **Formalization:** The covering domain is the internal
natural square, so no countable family of finite enumerations is selected. -/
theorem atMostCountable_sequenceValues {C A : V} (hC : CountableSet C)
    (hCA : C ⊆ˢ finiteSequences A) : AtMostCountable (sequenceValues C) := by
  classical
  by_cases he : sequenceValues C = empty
  · exact Or.inl (he.symm ▸ empty_finiteSet)
  have hne : ∃ x, x ∈ˢ sequenceValues C := by
    apply Classical.byContradiction
    intro hn
    apply he
    apply ext
    intro x
    exact ⟨fun hx => (hn ⟨x, hx⟩).elim, fun hx => (not_mem_empty x hx).elim⟩
  obtain ⟨a, ha⟩ := hne
  obtain ⟨f, hf⟩ := hC.symm
  let F := fun p : V =>
    let s := value f (pairFirst p)
    if pairSecond p ∈ˢ dom s then value s (pairSecond p) else a
  have hs : ∀ n, n ∈ˢ (omega : V) →
      ∃ k, k ∈ˢ (omega : V) ∧ IsFunctionFrom (value f n) k A :=
    fun _ hn => mem_finiteSequences.mp (hCA _ (function_value_mem hf.1 hn))
  apply atMostCountable_of_cover (Or.inr omega_square_countable) F
  · intro p hp
    obtain ⟨n, hn, m, _, rfl⟩ := mem_prod.mp hp
    obtain ⟨k, _, hsk⟩ := hs n hn
    dsimp [F]
    simp only [pairFirst_kpair, pairSecond_kpair]
    split
    · exact mem_sequenceValues.mpr ⟨value f n, function_value_mem hf.1 hn,
        value_mem_ran hsk.1 ‹m ∈ˢ dom (value f n)›⟩
    · exact ha
  · intro x hx
    obtain ⟨s, hsC, hxs⟩ := mem_sequenceValues.mp hx
    obtain ⟨n, hn, hfn⟩ := surjection_value_surjective ⟨hf.1, hf.2.2⟩ hsC
    obtain ⟨k, hk, hsk⟩ := mem_finiteSequences.mp (hCA s hsC)
    obtain ⟨m, hmx⟩ := mem_ran.mp hxs
    have hmd : m ∈ˢ dom s := mem_dom.mpr ⟨x, hmx⟩
    have hmω : m ∈ˢ (omega : V) := ordinal_omega.transitive k m hk (hsk.2.1 ▸ hmd)
    refine ⟨kpair n m, kpair_mem_prod.mpr ⟨hn, hmω⟩, ?_⟩
    dsimp [F]
    simp only [pairFirst_kpair, pairSecond_kpair, hfn, ite_eq_left hmd]
    exact value_eq_of_pair hsk.1 hmx

/-- **Source:** Jech, Chapter 3, finite bound in Exercise 3.15(ii), p. 35.
**Statement:** A finite set has only finitely many finite injective sequences.
**Proof:** If the carrier has size `n`, each injective sequence has length
at most `n`, so its graph lies in the finite power set of `n × A`.
**Formalization:** The length bound follows from finite cardinal comparison. -/
theorem finiteInjectiveSequences_finite {A : V} (hA : FiniteSet A) :
    FiniteSet (finiteInjectiveSequences A) := by
  obtain ⟨n, hn, g, hg⟩ := hA
  have hAn : EquinumerousSets A n := (show EquinumerousSets n A from ⟨g, hg⟩).symm
  apply finiteSet_subset (finiteSet_power (finiteSet_prod (natural_finiteSet hn)
    (show FiniteSet A from ⟨n, hn, g, hg⟩)))
  intro s hs
  obtain ⟨hsSeq, hsInj⟩ := mem_sep.mp hs
  obtain ⟨m, hm, hsm⟩ := mem_finiteSequences.mp hsSeq
  have hmn : CardinalLE m n :=
    (show CardinalLE m A from ⟨s, hsm, hsInj⟩).trans hAn.cardinalLE
  have hsub : m ⊆ˢ n :=
    (cardinalLE_iff_subset_of_cardinals (natural_isCardinal hm) (natural_isCardinal hn)).mp hmn
  apply mem_power.mpr
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp (function_subset_prod hsm p hp)
  exact kpair_mem_prod.mpr ⟨hsub x hx, hy⟩

/-- **Source:** Jech, Chapter 3, Exercise 3.15(ii), p. 35.
**Statement:** Finite injective sequences over a Dedekind finite set form
a Dedekind finite set. **Proof:** A countable subcollection uses an at most
countable set of entries, hence finitely many; finite injective sequences
over that finite set are finite in number.
**Formalization:** Keeps the sequence ordering data throughout, avoiding
any invocation of countable Choice for finite sets. -/
theorem DedekindFinite.finiteInjectiveSequences {A : V} (hA : DedekindFinite A) :
    DedekindFinite (finiteInjectiveSequences A) := by
  apply Classical.byContradiction
  intro hd
  obtain ⟨C, hC, hc⟩ := dedekindInfinite_iff_countable_subset.mp hd
  have hSeq : C ⊆ˢ finiteSequences A := fun s hs => (mem_sep.mp (hC s hs)).1
  have hvalsA : sequenceValues C ⊆ˢ A := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_sequenceValues.mp hx
    obtain ⟨_, _, hsf⟩ := mem_finiteSequences.mp (hSeq s hs)
    exact hsf.2.2 x hxs
  have hvals := hA.finite_countable_subset hvalsA (atMostCountable_sequenceValues hc hSeq)
  apply hc.infinite
  apply finiteSet_subset (finiteInjectiveSequences_finite hvals)
  intro s hs
  obtain ⟨hsSeq, hsInj⟩ := mem_sep.mp (hC s hs)
  obtain ⟨n, hn, hsf⟩ := mem_finiteSequences.mp hsSeq
  apply mem_sep.mpr
  refine ⟨mem_finiteSequences.mpr ⟨n, hn, hsf.1, hsf.2.1, ?_⟩, hsInj⟩
  intro x hx
  exact mem_sequenceValues.mpr ⟨s, hs, hx⟩

/-!
## Exercise 3.15(iii): disjoint families

**Statement.** The union of a pairwise disjoint Dedekind finite family of
Dedekind finite sets is Dedekind finite.

<details class="proof" markdown="1">
<summary>Solution</summary>

Assume that a countable set $C$ lies in the union. Every point of $C$
belongs to a unique member of the family, because the members are
pairwise disjoint. Map each point to this containing member. The image
is at most countable and is a subset of a Dedekind finite family, so it
is a finite subfamily.

The set $C$ is contained in the union of that finite subfamily. A finite
union of Dedekind finite sets is Dedekind finite by induction using
part (i). Such a union cannot contain the countable set $C$, a
contradiction. Disjointness is what makes the containing member unique;
the argument does not choose among overlapping members of an arbitrary
family. Empty members cause no difficulty, since they contain no point.

</details>
-/

/-- **Source:** Jech, Chapter 3, finite-union step in Exercise 3.15(iii),
p. 35. **Statement:** A finite family of Dedekind finite sets has Dedekind
finite union. **Proof:** Induct through the finite family using the binary
union result. **Formalization:** Does not require disjointness for a finite family. -/
theorem dedekindFinite_finite_sUnion {P : V} (hP : FiniteSet P)
    (hm : ∀ A, A ∈ˢ P → DedekindFinite A) : DedekindFinite (sUnion P) := by
  apply finiteSet_induction
    (fun P => (∀ A, A ∈ˢ P → DedekindFinite A) → DedekindFinite (sUnion P))
    ?_ ?_ hP hm
  · intro _
    exact finiteSet_dedekindFinite (finiteSet_sUnion empty_finiteSet
      (fun A hA => (not_mem_empty A hA).elim))
  · intro P A _ ih hmembers
    have hP := ih (fun B hB => hmembers B (mem_binUnion.mpr (Or.inl hB)))
    have hA := hmembers A (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)))
    have he : sUnion (binUnion P (sing A)) = binUnion (sUnion P) A := by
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
    exact hP.binUnion hA

/-- **Source:** Jech, Chapter 3, containing-part map in Exercise 3.15(iii),
p. 35. **Definition:** Take the union of all family members containing a
specified point. **Rationale:** In a disjoint family this is its unique
containing member. **Formalization:** Separation and Union define the map
without invoking a family selector. -/
noncomputable def containingPart (P x : V) : V := sUnion (sep P (fun A => x ∈ˢ A))

/-- **Source:** Jech, Chapter 3, unique parts in Exercise 3.15(iii), p. 35.
**Statement:** In a disjoint family, the containing-part assignment recovers
any member containing the point. **Proof:** The selected family is exactly
the singleton of that member. **Formalization:** Empty parts are harmless. -/
theorem containingPart_eq {P A x : V} (hd : PairwiseDisjoint P)
    (hA : A ∈ˢ P) (hx : x ∈ˢ A) : containingPart P x = A := by
  classical
  have he : sep P (fun B => x ∈ˢ B) = sing A := by
    apply ext
    intro B
    constructor
    · intro hB
      obtain ⟨hBP, hxB⟩ := mem_sep.mp hB
      apply mem_sing.mpr
      by_cases he : B = A
      · exact he
      · exact False.elim (hd B A hBP hA he x hxB hx)
    · intro hB
      obtain rfl := mem_sing.mp hB
      exact mem_sep.mpr ⟨hA, hx⟩
  rw [containingPart, he, sUnion_sing]

/-- **Source:** Jech, Chapter 3, Exercise 3.15(iii), p. 35.
**Statement:** A disjoint Dedekind finite family of Dedekind finite sets has
Dedekind finite union. **Proof:** A countable subset meets at most countably
many uniquely determined parts, hence finitely many; their union is
Dedekind finite and cannot contain that subset.
**Formalization:** Disjointness remains an explicit hypothesis. -/
theorem DedekindFinite.disjoint_sUnion {P : V} (hP : DedekindFinite P)
    (hd : PairwiseDisjoint P) (hm : ∀ A, A ∈ˢ P → DedekindFinite A) :
    DedekindFinite (sUnion P) := by
  apply Classical.byContradiction
  intro hinf
  obtain ⟨C, hC, hc⟩ := dedekindInfinite_iff_countable_subset.mp hinf
  have hpart : ∀ x, x ∈ˢ C → containingPart P x ∈ˢ P ∧ x ∈ˢ containingPart P x := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp (hC x hx)
    rw [containingPart_eq hd hA hxA]
    exact ⟨hA, hxA⟩
  let R := image (containingPart P) C
  have hRP : R ⊆ˢ P := by
    intro A hA
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
    exact (hpart x hx).1
  have hRf : FiniteSet R :=
    hP.finite_countable_subset hRP (atMostCountable_image (Or.inr hc) (containingPart P))
  have hRD : DedekindFinite (sUnion R) :=
    dedekindFinite_finite_sUnion hRf (fun A hA => hm A (hRP A hA))
  apply (dedekindInfinite_iff_countable_subset.mpr (show
    ∃ B, B ⊆ˢ sUnion R ∧ CountableSet B from ?_)) hRD
  refine ⟨C, ?_, hc⟩
  intro x hx
  exact mem_sUnion.mpr ⟨containingPart P x, mem_image.mpr ⟨x, hx, rfl⟩, (hpart x hx).2⟩

/-!
## Exercise 3.16: two power sets always reveal a countable subset

**Statement.** If $A$ is infinite, prove that $\mathcal P(\mathcal P(A))$
is Dedekind infinite.

<details class="proof" markdown="1">
<summary>Solution</summary>

For each natural number $n$, let $E_n$ be the family of all subsets of
$A$ with exactly $n$ members. Every $E_n$ is a member of
$\mathcal P(\mathcal P(A))$. Each is nonempty: begin with the empty
subset and, at each finite step, adjoin a point outside the finite set
already constructed. Such a point exists because $A$ is infinite.

If $E_n=E_m$, take a member of this nonempty family. It would have both
$n$ and $m$ members, so uniqueness of finite cardinality gives $n=m$.
Thus $n\mapsto E_n$ is an injection of $\omega$ into the double power
set. Exercise 3.14 now proves Dedekind infinitude.

Only the families $E_n$, which are canonically specified by their size,
are collected. The proof does not select one finite subset from every
$E_n$, and therefore does not assert that the original infinite set $A$
itself contains a countable subset without Choice.

</details>
-/

/-- **Source:** Jech, Chapter 3, finite-size witnesses in Exercise 3.16,
p. 35. **Statement:** An infinite set has a subset of every natural size.
**Proof:** Start empty and adjoin a point outside the current finite subset.
**Formalization:** Induction proves existence separately at each size;
it does not choose one subset at every size simultaneously. -/
theorem InfiniteSet.subset_of_size {A n : V} (hA : InfiniteSet A)
    (hn : n ∈ˢ (omega : V)) : ∃ X, X ⊆ˢ A ∧ HasSize X n := by
  classical
  apply natural_induction (fun n => ∃ X, X ⊆ˢ A ∧ HasSize X n) _ _ hn
  · exact ⟨empty, empty_subset _, empty_hasSize_zero⟩
  · intro n hn ih
    obtain ⟨X, hXA, hXn⟩ := ih
    have hne : X ≠ A := fun he => hA (he ▸ (show FiniteSet X from ⟨n, hn, hXn⟩))
    have hmiss : ∃ a, a ∈ˢ A ∧ ¬ a ∈ˢ X := by
      apply Classical.byContradiction
      intro hnone
      apply hne
      apply Subset.antisymm hXA
      intro a ha
      apply Classical.byContradiction
      intro hax
      exact hnone ⟨a, ha, hax⟩
    obtain ⟨a, ha, hax⟩ := hmiss
    refine ⟨binUnion X (sing a), ?_, hasSize_adjoin hXn hn hax⟩
    intro x hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact hXA x hx
    · exact (mem_sing.mp hx).symm ▸ ha

/-- **Source:** Jech, Chapter 3, Exercise 3.16, p. 35.
**Definition:** All subsets of a set with a specified natural size.
**Rationale:** These families are canonically different at different sizes.
**Formalization:** Bounded Separation produces an actual subset of the power set. -/
noncomputable def subsetsOfSize (A n : V) : V := sep (power A) (fun X => HasSize X n)

/-- **Source:** Jech, Chapter 3, distinct size families in Exercise 3.16,
p. 35. **Statement:** For an infinite set, the map sending a natural number
to its family of subsets of that size is an injection into the double
power set. **Proof:** Each family is nonempty, and a common member recovers
its unique natural size. **Formalization:** Replacement collects the families,
not a chosen element from each of them. -/
theorem subsetsOfSize_isInjection {A : V} (hA : InfiniteSet A) :
    IsInjectionFrom (graph omega (subsetsOfSize A)) omega (power (power A)) := by
  refine graph_isInjectionFrom ?_ ?_
  · intro n _
    exact mem_power.mpr (fun X hX => (mem_sep.mp hX).1)
  · intro n m hn hm he
    obtain ⟨X, hXA, hXn⟩ := InfiniteSet.subset_of_size hA hn
    have hXF : X ∈ˢ subsetsOfSize A n := mem_sep.mpr ⟨mem_power.mpr hXA, hXn⟩
    have hXFm : X ∈ˢ subsetsOfSize A m := he ▸ hXF
    have hXm : HasSize X m := (mem_sep.mp hXFm).2
    apply (naturals_equinumerous_iff_eq hn hm).mp
    exact (show EquinumerousSets n X from hXn).trans
      (show EquinumerousSets m X from hXm).symm

/-- **Source:** Jech, Chapter 3, Exercise 3.16, p. 35.
**Statement:** The double power set of every infinite set is Dedekind infinite.
**Proof:** Apply the omega-injection criterion to the distinct size families.
**Formalization:** The proof makes no set-level Choice step. -/
theorem InfiniteSet.double_power_dedekindInfinite {A : V} (hA : InfiniteSet A) :
    DedekindInfinite (power (power A)) :=
  dedekindInfinite_of_omega_cardinalLE ⟨graph omega (subsetsOfSize A), subsetsOfSize_isInjection hA⟩

end Jech.Chapter03
