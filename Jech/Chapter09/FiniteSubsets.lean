import Jech.Chapter05.CardinalArithmeticSubsets

/-!
# Finite subsets as the objects being colored

## From points to finite configurations

The pigeonhole principle concerns colors assigned to individual points.
Ramsey theory asks a stronger question: what if colors are assigned to
pairs, triples, or larger finite configurations? We seek a large set of
points whose configurations all receive the same color.

For a set $A$ and a natural ordinal $n$, write

$$[A]^n=\{X\subseteq A:|X|=n\}.\tag{9.1}$$

This is an actual set: first form $\mathcal P(A)$, then separate the
subsets that admit a bijection from $n$. No simultaneous choice of those
bijections is needed to define the family. This matters even though the
chapter will later use Choice for some recursive selections.

The zero case is useful when organizing induction. There is exactly one
zero-element subset of any set, namely $\varnothing$. One-element subsets
are singletons; two-element subsets are unordered pairs of distinct points.
The word *distinct* prevents a repeated point from being counted twice.

<details class="proof" markdown="1">
<summary>Finite size, images, and removal of a point</summary>

A bijection from $n$ onto a subset supplies its size. Composing with an
injective assignment preserves that size. Conversely, no set can have
two different natural sizes, since the counting bijections would give
a bijection between distinct finite ordinals.

Removing a point from an $(n+1)$-element set leaves a finite set of
some size $m$. Adjoining the removed point again gives size $m+1$.
Uniqueness of finite size then gives $m=n$. This argument avoids choosing
a particular enumeration with the removed point in a designated position.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, equation (9.1), p.107.
**Definition:** The n-sized subsets of A are its subsets admitting an internal bijection from n.
**Rationale:** These are the configurations on which finite-arity colorings are defined.
**Formalization:** Separation in the power set uses the original graph-based HasSize predicate; no AC is assumed. -/
noncomputable def subsetsOfSize (A n : V) : V :=
  sep (power A) (fun X => HasSize X n)

/-- **Source:** Jech, Chapter 9, membership in (9.1), p.107.
**Statement:** Membership in the n-subset family is inclusion in A together with an n-element counting bijection.
**Proof:** Unfold Separation and power-set membership.
**Formalization:** Valid for every internal parameter n, with naturalness supplied by finite-arity uses. -/
theorem mem_subsetsOfSize {A n X : V} :
    X ∈ˢ subsetsOfSize A n ↔ X ⊆ˢ A ∧ HasSize X n := by
  rw [subsetsOfSize, mem_sep, mem_power]
  rfl

/-- **Source:** Jech, Chapter 9, boundedness of (9.1), p.107.
**Statement:** Every n-sized configuration is a subset of its stated carrier.
**Proof:** Take the first component of its membership characterization.
**Formalization:** This provides the actual bounded family used in later coloring domains. -/
theorem subsetsOfSize_subset_power (A n : V) : subsetsOfSize A n ⊆ˢ power A :=
  fun _ h => mem_power.mpr (mem_subsetsOfSize.mp h).1

/-- **Source:** Jech, Chapter 9, restricting the carrier of a coloring, p.107.
**Statement:** Enlarging the point carrier enlarges each fixed-size configuration family.
**Proof:** Compose subset inclusions while retaining the same counting graph.
**Formalization:** No cardinal representatives or Choice hypotheses enter. -/
theorem subsetsOfSize_mono {A B n : V} (hAB : A ⊆ˢ B) :
    subsetsOfSize A n ⊆ˢ subsetsOfSize B n := by
  intro X hX
  obtain ⟨hXA, hsize⟩ := mem_subsetsOfSize.mp hX
  exact mem_subsetsOfSize.mpr ⟨fun x hx => hAB x (hXA x hx), hsize⟩

/-- **Source:** Jech, Chapter 9, finite size used in (9.1), p.107.
**Statement:** Two natural numbers counting the same set are equal.
**Proof:** Compose one counting bijection with the inverse of the other and use uniqueness of finite cardinals.
**Formalization:** The comparison is witnessed by the existing internal graph composition. -/
theorem hasSize_unique {X n m : V} (hn : n ∈ˢ (omega : V))
    (hm : m ∈ˢ (omega : V)) (hXn : HasSize X n) (hXm : HasSize X m) : n = m :=
  (naturals_equinumerous_iff_eq hn hm).mp
    (EquinumerousSets.trans hXn (EquinumerousSets.symm hXm))

/-- **Source:** Jech, Chapter 9, zero-arity boundary in (9.1), p.107.
**Statement:** A set has zero elements exactly when it is empty.
**Proof:** A surjection from the empty set has no output; the reverse implication uses the empty counting graph.
**Formalization:** The empty family of inputs is handled directly. -/
theorem hasSize_zero_iff {X : V} : HasSize X empty ↔ X = empty := by
  constructor
  · intro h
    obtain ⟨F, _, _, hs⟩ := hasSize_iff_equinumerous.mp h
    apply eq_empty
    intro x hx
    obtain ⟨i, hi, _⟩ := hs x hx
    exact not_mem_empty i hi
  · intro he
    exact he.symm ▸ empty_hasSize_zero

/-- **Source:** Jech, Chapter 9, zero-arity family in (9.1), p.107.
**Statement:** Every carrier has exactly one zero-element subset, the empty set.
**Proof:** Combine the zero-size characterization with the empty subset inclusion.
**Formalization:** This supplies a genuine singleton coloring domain at arity zero. -/
theorem subsetsOfSize_zero (A : V) : subsetsOfSize A empty = sing empty := by
  apply ext
  intro X
  rw [mem_subsetsOfSize, hasSize_zero_iff, mem_sing]
  exact ⟨And.right, fun he => ⟨he.symm ▸ empty_subset A, he⟩⟩

/-- **Source:** Jech, Chapter 9, singleton configurations, p.107.
**Statement:** Every singleton has one element.
**Proof:** Use the unique bijection between its point and the unique point of the ordinal one.
**Formalization:** The counting witness is an internal graph. -/
theorem hasSize_singleton (a : V) : HasSize (sing a) (vsucc empty) := by
  change EquinumerousSets (vsucc empty) (sing a)
  have he : (vsucc empty : V) = sing empty := by
    apply ext
    intro x
    rw [mem_vsucc, mem_sing]
    exact ⟨fun h => h.resolve_left (not_mem_empty x), Or.inr⟩
  rw [he]
  exact singletons_equinumerous empty a

/-- **Source:** Jech, Chapter 9, arity one in (9.1), p.107.
**Statement:** One-element sets are exactly singletons.
**Proof:** A counting assignment has only the input zero, so every output is its value there.
**Formalization:** The point is extracted from an already supplied counting bijection. -/
theorem hasSize_one_iff {X : V} : HasSize X (vsucc empty) ↔ ∃ a, X = sing a := by
  constructor
  · intro h
    obtain ⟨F, hm, _, hs⟩ := hasSize_iff_equinumerous.mp h
    refine ⟨F empty, ext fun x => ?_⟩
    rw [mem_sing]
    constructor
    · intro hx
      obtain ⟨i, hi, he⟩ := hs x hx
      have hie := (mem_vsucc.mp hi).resolve_left (not_mem_empty i)
      exact he.symm.trans (congrArg F hie)
    · intro he
      exact he.symm ▸ hm empty (self_mem_vsucc empty)
  · rintro ⟨a, rfl⟩
    exact hasSize_singleton a

/-- **Source:** Jech, Chapter 9, point colorings as singleton colorings, p.107.
**Statement:** The one-subset family is the image of the carrier under singleton formation.
**Proof:** A singleton lies in the carrier power set exactly when its point belongs to the carrier.
**Formalization:** This identifies the domains by an equality of internal sets. -/
theorem subsetsOfSize_one (A : V) : subsetsOfSize A (vsucc empty) = image sing A := by
  apply ext
  intro X
  constructor
  · intro hX
    obtain ⟨hXA, hsize⟩ := mem_subsetsOfSize.mp hX
    obtain ⟨a, rfl⟩ := hasSize_one_iff.mp hsize
    exact mem_image.mpr ⟨a, hXA a (mem_sing.mpr rfl), rfl⟩
  · intro hX
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hX
    refine mem_subsetsOfSize.mpr ⟨?_, hasSize_singleton a⟩
    intro x hx
    exact (mem_sing.mp hx).symm ▸ ha

/-- **Source:** Jech, Chapter 9, two-element configurations, p.107.
**Statement:** An unordered pair of distinct points has two elements.
**Proof:** Adjoin the second point to the singleton consisting of the first.
**Formalization:** Distinctness is necessary; repeated points give a singleton instead. -/
theorem hasSize_upair {a b : V} (hab : a ≠ b) : HasSize (upair a b) (vsucc (vsucc empty)) := by
  have hnew : ¬ b ∈ˢ sing a := fun hb => hab (mem_sing.mp hb).symm
  have h := hasSize_adjoin (hasSize_singleton a) (vsucc_mem_omega empty_mem_omega) hnew
  have he : binUnion (sing a) (sing b) = upair a b := by
    apply ext
    intro x
    simp only [mem_binUnion, mem_sing, mem_upair]
  exact he ▸ h

/-- **Source:** Jech, Chapter 9, pair colorings, pp.107–110.
**Statement:** Every two-element set is the unordered pair of two distinct points.
**Proof:** Evaluate a counting bijection at zero and one, using injectivity to distinguish the values and surjectivity to exhaust the set.
**Formalization:** This bridges actual pair-subset colorings and formulas in two variables. -/
theorem hasSize_two_iff {X : V} :
    HasSize X (vsucc (vsucc empty)) ↔ ∃ a b, a ≠ b ∧ X = upair a b := by
  constructor
  · intro h
    obtain ⟨F, hm, hi, hs⟩ := hasSize_iff_equinumerous.mp h
    have hzero : (empty : V) ∈ˢ (vsucc (vsucc empty)) := mem_two_iff.mpr (Or.inl rfl)
    have hone : (vsucc empty : V) ∈ˢ (vsucc (vsucc empty)) := mem_two_iff.mpr (Or.inr rfl)
    refine ⟨F empty, F (vsucc empty), ?_, ext fun x => ?_⟩
    · intro he
      exact natural_ne_vsucc empty_mem_omega (hi empty (vsucc empty) hzero hone he)
    · rw [mem_upair]
      constructor
      · intro hx
        obtain ⟨i, hi, he⟩ := hs x hx
        rcases mem_two_iff.mp hi with hie | hie
        · exact Or.inl (he.symm.trans (congrArg F hie))
        · exact Or.inr (he.symm.trans (congrArg F hie))
      · intro hx
        rcases hx with he | he
        · exact he.symm ▸ hm empty hzero
        · exact he.symm ▸ hm (vsucc empty) hone
  · rintro ⟨a, b, hab, rfl⟩
    exact hasSize_upair hab

/-- **Source:** Jech, Chapter 9, pair configurations in a carrier, pp.107–110.
**Statement:** The two-subsets of A are precisely unordered pairs of distinct members of A.
**Proof:** Expand the size-two characterization and subset membership.
**Formalization:** The resulting formula retains the distinctness condition required by pair colorings. -/
theorem mem_subsetsOfSize_two {A X : V} :
    X ∈ˢ subsetsOfSize A (vsucc (vsucc empty)) ↔
      ∃ a, a ∈ˢ A ∧ ∃ b, b ∈ˢ A ∧ a ≠ b ∧ X = upair a b := by
  constructor
  · intro hX
    obtain ⟨hXA, hsize⟩ := mem_subsetsOfSize.mp hX
    obtain ⟨a, b, hab, he⟩ := hasSize_two_iff.mp hsize
    subst X
    exact ⟨a, hXA a (mem_upair.mpr (Or.inl rfl)),
      b, hXA b (mem_upair.mpr (Or.inr rfl)), hab, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    refine mem_subsetsOfSize.mpr ⟨?_, hasSize_upair hab⟩
    intro x hx
    rcases mem_upair.mp hx with he | he
    · exact he.symm ▸ ha
    · exact he.symm ▸ hb

/-- **Source:** Jech, Chapter 9, deleting the first point in Ramsey's induction, p.108.
**Statement:** Removing a member of a successor-sized finite set leaves a set of the predecessor size.
**Proof:** The remainder is finite; adjoining the deleted point and uniqueness of finite counting identify its size.
**Formalization:** No chosen enumeration or Choice principle is required. -/
theorem hasSize_diff_singleton {X n a : V} (hn : n ∈ˢ (omega : V))
    (hX : HasSize X (vsucc n)) (ha : a ∈ˢ X) :
    HasSize (diff X (sing a)) n := by
  have hfin : FiniteSet (diff X (sing a)) :=
    finiteSet_subset ⟨vsucc n, vsucc_mem_omega hn, hX⟩ (fun _ h => (mem_diff.mp h).1)
  obtain ⟨m, hm, hXm⟩ := hfin
  have hnot : ¬ a ∈ˢ diff X (sing a) :=
    fun h => (mem_diff.mp h).2 (mem_sing.mpr rfl)
  have he : binUnion (diff X (sing a)) (sing a) = X := by
    apply ext
    intro x
    constructor
    · intro hx
      rcases mem_binUnion.mp hx with hx | hx
      · exact (mem_diff.mp hx).1
      · exact (mem_sing.mp hx).symm ▸ ha
    · intro hx
      classical
      by_cases hxa : x = a
      · exact mem_binUnion.mpr (Or.inr (mem_sing.mpr hxa))
      · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hx, fun h => hxa (mem_sing.mp h)⟩))
  have hs : HasSize X (vsucc m) := he ▸ hasSize_adjoin hXm hm hnot
  have heq := hasSize_unique (vsucc_mem_omega hm) (vsucc_mem_omega hn) hs hX
  have hmn := congrArg sUnion heq
  rw [(ordinal_natural hm).union_succ, (ordinal_natural hn).union_succ] at hmn
  exact hmn ▸ hXm

/-- **Source:** Jech, Chapter 9, invariance of configurations under relabeling, p.107.
**Statement:** An assignment injective on a set preserves its size under direct image.
**Proof:** Its graph bijects the set with its image; compose with the given counting bijection.
**Formalization:** The image and both bijections are internal sets. -/
theorem hasSize_image_injective {X n : V} {F : V → V} (hX : HasSize X n)
    (hinj : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → F x = F y → x = y) :
    HasSize (image F X) n := by
  have hmap : EquinumerousSets X (image F X) := by
    refine ⟨graph X F, graph_isBijectionFrom ?_ ?_ ?_⟩
    · intro x hx
      exact mem_image.mpr ⟨x, hx, rfl⟩
    · intro x y hx hy he
      exact hinj x hx y hy he
    · intro y hy
      obtain ⟨x, hx, he⟩ := mem_image.mp hy
      exact ⟨x, hx, he.symm⟩
  exact EquinumerousSets.trans hX hmap

/-- **Source:** Jech, Chapter 9, relabeling configuration carriers, p.107.
**Statement:** The n-subsets of an injective image are precisely the images of the original n-subsets.
**Proof:** Pull a target subset back by bounded Separation; the restricted injection bijects that preimage with the target subset.
**Formalization:** Both directions use actual image sets and internal counting graphs, with no selected inverse assignment. -/
theorem subsetsOfSize_image {A n : V} {F : V → V}
    (hinj : ∀ x, x ∈ˢ A → ∀ y, y ∈ˢ A → F x = F y → x = y) :
    subsetsOfSize (image F A) n = image (image F) (subsetsOfSize A n) := by
  apply ext
  intro X
  constructor
  · intro hX
    obtain ⟨hXA, hsize⟩ := mem_subsetsOfSize.mp hX
    let Y := sep A (fun x => F x ∈ˢ X)
    have hY : Y ⊆ˢ A := sep_subset
    have he : image F Y = X := by
      apply ext
      intro z
      constructor
      · intro hz
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        exact (mem_sep.mp hx).2
      · intro hz
        obtain ⟨x, hx, hzx⟩ := mem_image.mp (hXA z hz)
        exact mem_image.mpr ⟨x, mem_sep.mpr ⟨hx, hzx ▸ hz⟩, hzx⟩
    have hbij : EquinumerousSets Y X := by
      refine ⟨graph Y F, graph_isBijectionFrom ?_ ?_ ?_⟩
      · exact fun x hx => (mem_sep.mp hx).2
      · intro x y hx hy hxy
        exact hinj x (hY x hx) y (hY y hy) hxy
      · intro z hz
        obtain ⟨x, hx, hzx⟩ := mem_image.mp (he.symm ▸ hz)
        exact ⟨x, hx, hzx.symm⟩
    have hYsize : HasSize Y n := EquinumerousSets.trans hsize hbij.symm
    exact mem_image.mpr ⟨Y, mem_subsetsOfSize.mpr ⟨hY, hYsize⟩, he.symm⟩
  · intro hX
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp hX
    obtain ⟨hYA, hsize⟩ := mem_subsetsOfSize.mp hY
    refine mem_subsetsOfSize.mpr ⟨?_, hasSize_image_injective hsize ?_⟩
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨x, hYA x hx, rfl⟩
    · intro x hx y hy he
      exact hinj x (hYA x hx) y (hYA y hy) he

/-- **Source:** Jech, Chapter 9, comparison of (9.1) with Chapter 5 subset notation, p.107.
**Statement:** For natural n the choice-free n-subset family equals the earlier canonical-cardinality family when AC is supplied.
**Proof:** A counting bijection identifies the finite cardinal representative, and representative equality supplies a counting bijection in return.
**Formalization:** The hypothesis appears only in this comparison, not in the new definition. -/
theorem subsetsOfSize_eq_cardinalSubsets (hAC : AxiomOfChoice V) {A n : V}
    (hn : n ∈ˢ (omega : V)) : subsetsOfSize A n = cardinalSubsets hAC A n := by
  apply ext
  intro X
  rw [mem_subsetsOfSize, mem_cardinalSubsets]
  constructor
  · rintro ⟨hXA, hsize⟩
    exact ⟨hXA, cardinality_eq_of_cardinal hAC (natural_isCardinal hn)
      (EquinumerousSets.symm hsize)⟩
  · rintro ⟨hXA, he⟩
    refine ⟨hXA, ?_⟩
    have hsize := (cardinality_equinumerous hAC X).symm
    rw [he] at hsize
    exact hsize

/-!
## There are enough finite configurations

An infinite set has an $n$-element subset for every natural $n$. The
proof only makes finitely many choices at each fixed size: start with
the empty subset and repeatedly choose a point outside the subset
already constructed. If no such point existed, the whole set would
be finite.

This assertion does not by itself choose a countably infinite sequence
from an arbitrary infinite set. Later uses of a whole sequence will
either exploit the natural order on $\omega$ or state the required
Choice hypothesis explicitly.

<details class="proof" markdown="1">
<summary>Existence and decomposition of configurations</summary>

The finite subsets of $A$ are precisely the union of its $n$-subset
families over $n\in\omega$. Natural induction supplies a member of
each family when $A$ is infinite. For a nonempty finite subset of
$\omega$, take its least member $a$ and remove it. Every remaining
point is larger than $a$, and the preceding removal theorem gives
the exact smaller size. This is the decomposition used in Ramsey's
induction on arity.

</details>
-/

/-- **Source:** Jech, Chapter 9, finite configuration families, pp.107 and 121.
**Statement:** The family of all finite subsets is the union of its exact finite-size families.
**Proof:** Unpack the original existential definition of finiteness.
**Formalization:** Replacement and Union collect the actual families indexed by omega. -/
theorem finiteSubsets_eq_union_subsetsOfSize (A : V) :
    finiteSubsets A = sUnion (image (subsetsOfSize A) omega) := by
  apply ext
  intro X
  constructor
  · intro hX
    obtain ⟨hXA, n, hn, hsize⟩ := mem_finiteSubsets.mp hX
    exact mem_sUnion.mpr ⟨subsetsOfSize A n, mem_image.mpr ⟨n, hn, rfl⟩,
      mem_subsetsOfSize.mpr ⟨hXA, hsize⟩⟩
  · intro hX
    obtain ⟨C, hC, hXC⟩ := mem_sUnion.mp hX
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hC
    obtain ⟨hXA, hsize⟩ := mem_subsetsOfSize.mp hXC
    exact mem_finiteSubsets.mpr ⟨hXA, n, hn, hsize⟩

/-- **Source:** Jech, Chapter 9, availability of finite configurations in infinite sets, p.107.
**Statement:** An infinite set has a subset of every prescribed natural size.
**Proof:** Natural induction adjoins a new point; otherwise the whole carrier would be a subset of a finite set.
**Formalization:** Each conclusion is an individual existence theorem, with no hidden countable selection. -/
theorem subsetsOfSize_nonempty_of_infinite {A n : V} (hA : InfiniteSet A)
    (hn : n ∈ˢ (omega : V)) : ∃ X, X ∈ˢ subsetsOfSize A n := by
  apply natural_induction (fun n => ∃ X, X ∈ˢ subsetsOfSize A n) ?_ ?_ hn
  · exact ⟨empty, mem_subsetsOfSize.mpr ⟨empty_subset A, empty_hasSize_zero⟩⟩
  · intro m hm ih
    obtain ⟨X, hX⟩ := ih
    obtain ⟨hXA, hsize⟩ := mem_subsetsOfSize.mp hX
    have hpoint : ∃ a, a ∈ˢ A ∧ ¬ a ∈ˢ X := by
      classical
      apply Classical.byContradiction
      intro hnone
      apply hA
      apply finiteSet_subset ⟨m, hm, hsize⟩
      intro x hx
      exact Classical.byContradiction (fun hnX => hnone ⟨x, hx, hnX⟩)
    obtain ⟨a, ha, haX⟩ := hpoint
    refine ⟨binUnion X (sing a), mem_subsetsOfSize.mpr ⟨?_, hasSize_adjoin hsize hm haX⟩⟩
    intro x hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact hXA x hx
    · exact (mem_sing.mp hx).symm ▸ ha

/-- **Source:** Jech, Chapter 9, removing finitely many points during Ramsey thinning, p.108.
**Statement:** Removing a finite set from an infinite set leaves an infinite set.
**Proof:** Otherwise the original carrier is covered by two finite sets.
**Formalization:** Uses only the proved finite-union theorem, without Choice. -/
theorem infinite_diff_finite {A F : V} (hA : InfiniteSet A) (hF : FiniteSet F) :
    InfiniteSet (diff A F) := by
  intro hdiff
  apply hA
  apply finiteSet_subset (finiteSet_binUnion hdiff hF)
  intro x hx
  classical
  by_cases hxF : x ∈ˢ F
  · exact mem_binUnion.mpr (Or.inr hxF)
  · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hx, hxF⟩))

/-- **Source:** Jech, Chapter 9, least-point decomposition in the proof of Ramsey's theorem, p.108.
**Statement:** Every successor-sized finite subset of omega has a least member, whose deletion has the predecessor size and leaves only larger points.
**Proof:** Take the least member in omega's well-order and apply the finite removal theorem.
**Formalization:** The removed subset is the actual internal set difference. -/
theorem successor_subset_minimum {A n X : V} (hA : A ⊆ˢ (omega : V))
    (hn : n ∈ˢ (omega : V)) (hX : X ∈ˢ subsetsOfSize A (vsucc n)) :
    ∃ a, a ∈ˢ X ∧ HasSize (diff X (sing a)) n ∧
      ∀ x, x ∈ˢ diff X (sing a) → a ∈ˢ x := by
  obtain ⟨hXA, hsize⟩ := mem_subsetsOfSize.mp hX
  have hXω : X ⊆ˢ omega := fun x hx => hA x (hXA x hx)
  obtain ⟨f, hf⟩ := hsize
  have hne : ∃ x, x ∈ˢ X :=
    ⟨value f n, function_value_mem hf.1 (self_mem_vsucc n)⟩
  obtain ⟨a, ha, hleast⟩ := ordinal_omega.wellOrder.least X hXω hne
  refine ⟨a, ha, hasSize_diff_singleton hn ⟨f, hf⟩ ha, ?_⟩
  intro x hx
  obtain ⟨hxX, hxa⟩ := mem_diff.mp hx
  rcases hleast x hxX with he | hax
  · exact (hxa (mem_sing.mpr he)).elim
  · exact hax

/-!
## Increasing enumerations

When the points lie in an ordinal, a finite subset has a unique increasing
enumeration. Its order type is a finite ordinal with the same number of
elements, so it must be the ordinal $n$ that already counts the subset.
The inverse of the canonical order-type map is the desired enumeration.

Thus the book's two descriptions of $[A]^n$—finite subsets and increasing
finite sequences—are interchangeable through actual internal graphs.
An arbitrary enumeration has many possible orderings; the increasing one
is unique, so this identification requires no choice of enumerations.

<details class="proof" markdown="1">
<summary>Why the order type equals the finite size</summary>

The canonical order-type isomorphism sends the finite set bijectively
onto an ordinal. That ordinal is finite because it is an image of a
finite set. Finite ordinals are natural numbers, and uniqueness of finite
cardinality identifies it with $n$. Inverting the order-type map gives
the enumeration; uniqueness of isomorphisms between well-orders gives
its uniqueness.

</details>
-/

/-- **Source:** Jech, Chapter 9, increasing-sequence interpretation after (9.1), p.107.
**Statement:** A finite well-order has order type equal to its natural size.
**Proof:** Its ordinal type is a finite image, and equinumerous natural ordinals are equal.
**Formalization:** Uses the checked canonical internal order-type graph. -/
theorem finite_orderType_eq_size {r : V → V → Prop} {X n : V}
    (hX : IsWellOrderOn r X) (hn : n ∈ˢ (omega : V)) (hsize : HasSize X n) :
    orderType r X = n := by
  obtain ⟨f, hf⟩ := orderType_isomorphic hX
  have he : EquinumerousSets X (orderType r X) := ⟨f, hf.1⟩
  have hs : HasSize (orderType r X) n := EquinumerousSets.trans hsize he
  have ht : orderType r X ∈ˢ (omega : V) :=
    (finite_ordinal_iff_mem_omega (orderType_isOrdinal hX)).mp ⟨n, hn, hs⟩
  exact hasSize_unique ht hn (EquinumerousSets.refl _) hs

/-- **Source:** Jech, Chapter 9, canonical increasing enumeration after (9.1), p.107.
**Definition:** The increasing enumeration is the inverse of the membership order-type map.
**Rationale:** It labels the points in their unique increasing order.
**Formalization:** The result is an actual inverse relation graph; the next theorem states its exact domain on finite ordinal subsets. -/
noncomputable def increasingEnumeration (X : V) : V :=
  Jech.Chapter01.inverse (orderTypeMap (fun x y : V => x ∈ˢ y) X)

/-- **Source:** Jech, Chapter 9, increasing-sequence interpretation after (9.1), p.107.
**Statement:** The canonical increasing enumeration is an isomorphism from n onto every n-element subset of an ordinal.
**Proof:** Restrict the ordinal well-order, identify its finite order type with n, and invert the canonical isomorphism.
**Formalization:** The isomorphism contains an internal bijection graph with domain exactly n and range exactly X. -/
theorem increasingEnumeration_isomorphism {A n X : V} (hA : IsOrdinal A)
    (hn : n ∈ˢ (omega : V)) (hX : X ∈ˢ subsetsOfSize A n) :
    IsOrderIsomorphism (fun x y : V => x ∈ˢ y) (fun x y : V => x ∈ˢ y)
      n X (increasingEnumeration X) := by
  obtain ⟨hXA, hsize⟩ := mem_subsetsOfSize.mp hX
  have hWO := hA.wellOrder.mono hXA
  have hi := (orderTypeMap_isomorphism hWO).inverse
  rw [finite_orderType_eq_size hWO hn hsize] at hi
  exact hi

/-- **Source:** Jech, Chapter 9, uniqueness of the increasing sequence representing a finite subset, p.107.
**Statement:** Every increasing bijection from n onto the same finite ordinal subset equals the canonical enumeration.
**Proof:** Apply uniqueness of isomorphisms between well-orders.
**Formalization:** Equality is equality of the internal graphs, not only pointwise agreement. -/
theorem increasingEnumeration_unique {A n X f : V} (hA : IsOrdinal A)
    (hn : n ∈ˢ (omega : V)) (hX : X ∈ˢ subsetsOfSize A n)
    (hf : IsOrderIsomorphism (fun x y : V => x ∈ˢ y) (fun x y : V => x ∈ˢ y) n X f) :
    f = increasingEnumeration X := by
  exact order_isomorphism_unique (ordinal_natural hn).wellOrder
    hf (increasingEnumeration_isomorphism hA hn hX)

end Jech.Chapter09
