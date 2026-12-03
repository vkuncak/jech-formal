import Jech.Chapter03.CofinalityExamples

/-!
# Chapter 8: closed unbounded and stationary sets

## Accumulation along an ordinal

The order on an ordinal is already a well-order, so it makes sense
to approach a point from below. A positive limit ordinal $\alpha$
is a **limit point** of a set of ordinals $X$ when members of $X$
below $\alpha$ occur arbitrarily high below it. Equivalently,

$$\sup(X\cap\alpha)=\alpha.$$

The positivity requirement excludes zero. Without it the empty
intersection would make zero a limit point of every set, which is
not the convention used here.

**Definition 8.1.** Let $\kappa$ be a regular uncountable cardinal.
A subset $C$ is **closed** in $\kappa$ if it contains all its
limit points below $\kappa$. It is **closed unbounded**, or a
**club**, if it is also unbounded in $\kappa$. A subset $S$ is
**stationary** if it meets every club.

Unboundedness says that one can keep moving upward inside the set.
Closedness says that a limit reached while remaining below the
ambient ordinal still belongs to the set. Their combination is
stable under intersections in a way that unboundedness alone is
not. Stationarity expresses that no club can avoid the set.

The predicates below keep the ambient ordinal visible. This also
allows their later use on limit ordinals of uncountable cofinality.
Every theorem states the exact regularity or cofinality hypothesis
it needs; merely writing a predicate does not assume those facts.

<details class="proof" markdown="1">
<summary>Suprema and the pointwise formulation</summary>

The supremum of a set of ordinals is its union. Thus a point is
below that supremum exactly when it belongs to some member of the
set. Applied to $X\cap\alpha$, this identifies the displayed
supremum equation with the assertion that each $\xi<\alpha$
has some $\eta\in X$ satisfying $\xi<\eta<\alpha$.
All intersections and suprema used here are the actual set
operations in the existing universe.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, limit points before Definition 8.1, p.91.
**Definition:** A limit point is a nonzero limit ordinal equal to the supremum of the given set below it.
**Rationale:** Captures arbitrarily close approach from below and excludes the empty zero boundary.
**Formalization:** Uses the actual relative intersection and set union. -/
def IsLimitPoint (X a : V) : Prop :=
  IsLimitOrdinal a ∧ a ≠ empty ∧ sUnion (inter X a) = a

/-- **Source:** Jech, Chapter 8, Definition 8.1, p.91.
**Definition:** A set is closed in an ambient ordinal if it is a subset and contains all its limit points below that ordinal.
**Rationale:** The ambient bound matters: a supremum equal to the ambient ordinal need not belong to the set.
**Formalization:** Ordinality assumptions are supplied by the theorems using this reusable predicate. -/
structure IsClosedIn (k C : V) : Prop where
  subset : C ⊆ˢ k
  mem_of_limitPoint : ∀ a, a ∈ˢ k → IsLimitPoint C a → a ∈ˢ C

/-- **Source:** Jech, Chapter 8, Definition 8.1, p.91.
**Definition:** A club is a closed subset that is cofinal in its ambient ordinal.
**Rationale:** Combines closure at internal limits with the ability to move arbitrarily far up the ordinal.
**Formalization:** Reuses Chapter 3's exact subset-and-supremum definition of cofinality. -/
structure IsClub (k C : V) : Prop extends IsClosedIn k C where
  unbounded : IsCofinalSubset C k

/-- **Source:** Jech, Chapter 8, Definition 8.1, p.91.
**Definition:** A stationary subset meets every club in the ambient ordinal.
**Rationale:** Every proposed closed unbounded avoiding set must fail.
**Formalization:** The intersection is expressed by an explicit member of both actual sets. -/
structure IsStationary (k S : V) : Prop where
  subset : S ⊆ˢ k
  meets : ∀ C, IsClub k C → ∃ x, x ∈ˢ S ∧ x ∈ˢ C

/-- **Source:** Jech, Chapter 8, unboundedness in Definition 8.1, p.91.
**Statement:** A subset of an ordinal is cofinal exactly when each ordinal below the target lies below some member of the subset.
**Proof:** Expand the union equation in the existing cofinal-subset predicate.
**Formalization:** The forward witness is an actual set member, not an externally indexed sequence. -/
theorem cofinalSubset_iff_above {C k : V} (hk : IsOrdinal k) (hC : C ⊆ˢ k) :
    IsCofinalSubset C k ↔ ∀ x, x ∈ˢ k → ∃ y, y ∈ˢ C ∧ x ∈ˢ y := by
  constructor
  · intro h x hx
    exact mem_sUnion.mp (h.2.symm ▸ hx)
  · intro h
    refine ⟨hC, Subset.antisymm ?_ ?_⟩
    · exact union_subset_iff.mpr (fun y hy => hk.subset_of_mem (hC y hy))
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := h x hx
      exact mem_sUnion.mpr ⟨y, hy, hxy⟩

/-- **Source:** Jech, Chapter 8, limit-point characterization, p.91.
**Statement:** A positive limit ordinal is a limit point exactly when the given set has points strictly between every predecessor and it.
**Proof:** Read membership in the union of the intersection in both directions.
**Formalization:** Records the membership in the set and the strict upper bound separately. -/
theorem isLimitPoint_iff_above {X a : V} (ha : IsLimitOrdinal a) (han : a ≠ empty) :
    IsLimitPoint X a ↔ ∀ x, x ∈ˢ a → ∃ y, y ∈ˢ X ∧ y ∈ˢ a ∧ x ∈ˢ y := by
  constructor
  · intro h x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion.mp (h.2.2.symm ▸ hx)
    exact ⟨y, (mem_inter.mp hy).1, (mem_inter.mp hy).2, hxy⟩
  · intro h
    refine ⟨ha, han, Subset.antisymm ?_ ?_⟩
    · exact union_subset_iff.mpr (fun y hy => ha.1.subset_of_mem (mem_inter.mp hy).2)
    · intro x hx
      obtain ⟨y, hyX, hya, hxy⟩ := h x hx
      exact mem_sUnion.mpr ⟨y, mem_inter.mpr ⟨hyX, hya⟩, hxy⟩

/-- **Source:** Jech, Chapter 8, elementary limit-point facts used in Lemma 8.2, p.91.
**Statement:** Enlarging a set preserves its limit points.
**Proof:** Every witnessing point in the smaller set also lies in the larger one.
**Formalization:** No ambient regularity or Choice is used. -/
theorem IsLimitPoint.mono {X Y a : V} (h : IsLimitPoint X a) (hXY : X ⊆ˢ Y) :
    IsLimitPoint Y a := by
  apply (isLimitPoint_iff_above h.1 h.2.1).mpr
  intro x hx
  obtain ⟨y, hy, hya, hxy⟩ := (isLimitPoint_iff_above h.1 h.2.1).mp h x hx
  exact ⟨y, hXY y hy, hya, hxy⟩

/-- **Source:** Jech, Chapter 8, closedness part of Lemma 8.2, p.91.
**Statement:** The intersection of two closed sets is closed.
**Proof:** A limit point of the intersection is a limit point of each factor.
**Formalization:** This closure fact does not require either factor to be unbounded. -/
theorem IsClosedIn.inter {k C D : V} (hC : IsClosedIn k C) (hD : IsClosedIn k D) :
    IsClosedIn k (inter C D) := by
  refine ⟨Subset.trans (inter_subset_left C D) hC.subset, ?_⟩
  intro a ha hp
  exact mem_inter.mpr ⟨hC.mem_of_limitPoint a ha (hp.mono (inter_subset_left C D)),
    hD.mem_of_limitPoint a ha (hp.mono (inter_subset_right C D))⟩

/-- **Source:** Jech, Chapter 8, full-carrier club used by the club filter, p.91.
**Statement:** Every limit ordinal is a club in itself.
**Proof:** Closure is immediate from the ambient bound and the union of a limit ordinal is itself.
**Formalization:** The equality is the already proved ordinal limit criterion. -/
theorem isClub_whole {k : V} (hk : IsLimitOrdinal k) : IsClub k k :=
  ⟨⟨Subset.refl k, fun _ ha _ => ha⟩, Subset.refl k, hk.1.limit_iff_union_eq.mp hk⟩

/-- **Source:** Jech, Chapter 8, canonical upward choices in equations (8.1)–(8.2), pp.91–92.
**Definition:** Select the least member of the cofinal set strictly above the specified point, using zero only outside the successful specification.
**Rationale:** Ordinal leastness replaces arbitrary choices in the upward constructions.
**Formalization:** Reuses the existing unique ordinal selection and its internal graph construction. -/
noncomputable def nextIn (k C a : V) : V := ordinalLeast k (fun b => b ∈ˢ C ∧ a ∈ˢ b)

/-- **Source:** Jech, Chapter 8, upward step in the club intersection proof, p.91.
**Statement:** The selected next point lies below the ambient ordinal, belongs to the cofinal set, and is strictly above the starting point.
**Proof:** Unboundedness supplies a witness; the ordinal least-witness specification supplies the selected one.
**Formalization:** Requires no set-theoretic Axiom of Choice. -/
theorem nextIn_spec {k C a : V} (hk : IsOrdinal k) (hC : IsCofinalSubset C k) (ha : a ∈ˢ k) :
    nextIn k C a ∈ˢ k ∧ nextIn k C a ∈ˢ C ∧ a ∈ˢ nextIn k C a := by
  obtain ⟨b, hb, hab⟩ := (cofinalSubset_iff_above hk hC.1).mp hC a ha
  have h := ordinalLeast_spec hk (fun b => b ∈ˢ C ∧ a ∈ˢ b) ⟨b, hC.1 b hb, hb, hab⟩
  exact ⟨h.1, h.2.1⟩

/-!
## Why countable upward constructions stay below the cardinal

The essential role of regular uncountability is precise. An
omega-sequence of ordinals below $\kappa$ has supremum below
$\kappa$, because $\omega<\operatorname{cf}\kappa=\kappa$.
If every step is strictly increasing, that supremum is a positive
limit and every term is strictly below it.

<details class="proof" markdown="1">
<summary>Bounded iteration</summary>

Use the existing internal omega-recursion graph for the upward
rule. Induction on the natural index keeps all values below
$\kappa$. Every term belongs to the next term, so it belongs
to the union of the range. The earlier supremum lemma then makes
the union a limit ordinal. Chapter 3's small-domain boundedness
places it strictly below $\kappa$. Its range is cofinal below
that supremum by the definition of union.

</details>
-/

/-- **Source:** Jech, Chapter 8, bounded increasing iteration in Lemma 8.2 and its later variants, pp.91–93.
**Statement:** Iterating a strictly upward rule within a regular uncountable cardinal gives an internal omega-sequence whose positive limit is below the cardinal and strictly above every term.
**Proof:** Natural induction preserves the carrier, consecutive terms witness strict membership in the supremum, and regularity bounds the countable domain.
**Formalization:** Packages the actual sequence graph, its limit-point property, and both strict bounds; uses no additional Choice premise. -/
theorem omegaIteration_bounded_limit {k a : V} (hk : IsRegularCardinal k)
    (hu : (omega : V) ∈ˢ k) (ha : a ∈ˢ k) (H : V → V)
    (hH : ∀ x, x ∈ˢ k → H x ∈ˢ k ∧ x ∈ˢ H x) :
    IsFunctionFrom (omegaIteration H a) omega k ∧
      IsLimitPoint (ran (omegaIteration H a)) (sequenceSup (omegaIteration H a)) ∧
      sequenceSup (omegaIteration H a) ∈ˢ k ∧
      ∀ n, n ∈ˢ (omega : V) → value (omegaIteration H a) n ∈ˢ sequenceSup (omegaIteration H a) := by
  let s := omegaIteration H a
  have hs := omegaIteration_sequence H a
  have hval : ∀ n, n ∈ˢ (omega : V) → value s n ∈ˢ k := by
    apply natural_induction
    · rw [omegaIteration_zero]
      exact ha
    · intro n hn ih
      rw [omegaIteration_succ H a hn]
      exact (hH _ ih).1
  have hf : IsFunctionFrom s omega k := ⟨hs.2.1, hs.2.2, by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := (sequence_enumerates_range hs).mp hy
    exact hval n hn⟩
  have hbelow : ∀ n, n ∈ˢ (omega : V) → value s n ∈ˢ sequenceSup s := by
    intro n hn
    apply (mem_sequenceSup hs.2.1).mpr
    refine ⟨vsucc n, hs.2.2.symm ▸ vsucc_mem_omega hn, ?_⟩
    rw [omegaIteration_succ H a hn]
    exact (hH _ (hval n hn)).2
  have hlim : IsLimitOrdinal (sequenceSup s) := sequenceSup_limit_of_terms_below hs.2.1
    (fun n hn => hk.1.ordinal.mem (hval n (hs.2.2 ▸ hn)))
    (fun n hn => hbelow n (hs.2.2 ▸ hn))
  have hne : sequenceSup s ≠ empty := ne_empty_of_mem (hbelow empty empty_mem_omega)
  have hklim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  refine ⟨hf, (isLimitPoint_iff_above hlim hne).mpr ?_,
    (small_domain_bounded hklim (ne_empty_of_mem hu) (hk.2.2.symm ▸ hu) hf).2, hbelow⟩
  intro x hx
  obtain ⟨n, hn, hxn⟩ := (mem_sequenceSup hs.2.1).mp hx
  have hnω := hs.2.2 ▸ hn
  exact ⟨value s n, (sequence_enumerates_range hs).mpr ⟨n, hnω, rfl⟩, hbelow n hnω, hxn⟩

private theorem ordinal_le_lt_mem {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | h
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc h

/-- **Source:** Jech, Chapter 8, limit argument in Lemma 8.2 and the limit-point club construction, pp.91–92.
**Statement:** If every iteration step passes through a point of a given subset, the supremum of the increasing iteration is a limit point of that subset.
**Proof:** Above a prescribed point of the supremum, first choose a sequence term and then the supplied intermediate subset point, which remains below the next term's bound.
**Formalization:** The intermediate point may equal the next term, covering both alternating and single-set iteration. -/
theorem omegaIteration_limitPoint_of_between {k a C : V} (hk : IsRegularCardinal k)
    (hu : (omega : V) ∈ˢ k) (ha : a ∈ˢ k) (H : V → V)
    (hH : ∀ x, x ∈ˢ k → H x ∈ˢ k ∧ x ∈ˢ H x) (hC : C ⊆ˢ k)
    (hbetween : ∀ x, x ∈ˢ k → ∃ y, y ∈ˢ C ∧ x ∈ˢ y ∧ y ⊆ˢ H x) :
    IsLimitPoint C (sequenceSup (omegaIteration H a)) := by
  have hs := omegaIteration_sequence H a
  have hi := omegaIteration_bounded_limit hk hu ha H hH
  apply (isLimitPoint_iff_above hi.2.1.1 hi.2.1.2.1).mpr
  intro x hx
  obtain ⟨n, hn, hxn⟩ := (mem_sequenceSup hs.2.1).mp hx
  have hnω := hs.2.2 ▸ hn
  have hnk := function_value_mem hi.1 hnω
  obtain ⟨y, hyC, hny, hyH⟩ := hbetween _ hnk
  have hyO := hk.1.ordinal.mem (hC y hyC)
  have hnext : H (value (omegaIteration H a) n) ∈ˢ sequenceSup (omegaIteration H a) := by
    have h := hi.2.2.2 (vsucc n) (vsucc_mem_omega hnω)
    rwa [omegaIteration_succ H a hnω] at h
  exact ⟨y, hyC,
    ordinal_le_lt_mem hyO (hk.1.ordinal.mem (hH _ hnk).1) hi.2.1.1.1 hyH hnext,
    hyO.transitive _ _ hny hxn⟩

/-!
## Lemma 8.2: intersecting two clubs

**Statement.** The intersection of two closed unbounded subsets
of a regular uncountable cardinal is closed unbounded.

Closedness follows immediately from the limit-point definition.
For unboundedness, moving just once into the first club and then
into the second is not enough: the second point need not remain
in the first club. Repeat the two moves countably many times.
The limit belongs to both closed sets.

<details class="proof" markdown="1">
<summary>Proof and equation (8.1)</summary>

Start above the requested lower bound. From each current point,
take the least higher point in $C$ and then the least still higher
point in $D$. The resulting internal omega-iteration records every
second point of the alternating sequence in (8.1). The intervening
$C$ points and the recorded $D$ points are both cofinal in its
supremum. Regular uncountability puts this positive limit below
$\kappa$, and closedness puts it in $C\cap D$.

</details>
-/

/-- **Source:** Jech, Chapter 8, Lemma 8.2 and equation (8.1), p.91.
**Statement:** The intersection of two clubs in a regular uncountable cardinal is club.
**Proof:** Alternate canonical next points from the two clubs and use the bounded countable supremum as a common limit point above any starting ordinal.
**Formalization:** The alternating construction is an actual omega-recursion graph; no arbitrary choice sequence is assumed. -/
theorem IsClub.inter {k C D : V} (hC : IsClub k C) (hD : IsClub k D)
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) : IsClub k (inter C D) := by
  refine ⟨hC.toIsClosedIn.inter hD.toIsClosedIn, ?_⟩
  apply (cofinalSubset_iff_above hk.1.ordinal
    (Subset.trans (inter_subset_left C D) hC.subset)).mpr
  intro a ha
  let H := fun x => nextIn k D (nextIn k C x)
  have hc : ∀ x, x ∈ˢ k → nextIn k C x ∈ˢ k ∧ nextIn k C x ∈ˢ C ∧ x ∈ˢ nextIn k C x :=
    fun _ hx => nextIn_spec hk.1.ordinal hC.unbounded hx
  have hd : ∀ x, x ∈ˢ k → H x ∈ˢ k ∧ H x ∈ˢ D ∧ nextIn k C x ∈ˢ H x :=
    fun x hx => nextIn_spec hk.1.ordinal hD.unbounded (hc x hx).1
  have hH : ∀ x, x ∈ˢ k → H x ∈ˢ k ∧ x ∈ˢ H x := by
    intro x hx
    exact ⟨(hd x hx).1, (hk.1.ordinal.mem (hd x hx).1).transitive _ _
      (hd x hx).2.2 (hc x hx).2.2⟩
  have hi := omegaIteration_bounded_limit hk hu ha H hH
  have hpC := omegaIteration_limitPoint_of_between hk hu ha H hH hC.subset (by
    intro x hx
    exact ⟨nextIn k C x, (hc x hx).2.1, (hc x hx).2.2,
      (hk.1.ordinal.mem (hd x hx).1).subset_of_mem (hd x hx).2.2⟩)
  have hpD := omegaIteration_limitPoint_of_between hk hu ha H hH hD.subset (by
    intro x hx
    exact ⟨H x, (hd x hx).2.1, (hH x hx).2, Subset.refl _⟩)
  refine ⟨sequenceSup (omegaIteration H a),
    mem_inter.mpr ⟨hC.mem_of_limitPoint _ hi.2.2.1 hpC, hD.mem_of_limitPoint _ hi.2.2.1 hpD⟩, ?_⟩
  have h := hi.2.2.2 empty empty_mem_omega
  rwa [omegaIteration_zero] at h

/-!
## A club of limit points

Every unbounded subset has many accumulation points below the
regular uncountable cardinal: its set of limit points is itself
club. To find one above a given ordinal, repeatedly move to the
least higher point of the unbounded set. To prove closedness,
observe that a limit of limit points is again approached by points
of the original set.

In particular the limit ordinals below $\kappa$ form a club.
Whether zero is included in that last club does not affect its
unboundedness; our set of all limit ordinals includes zero, while
the limit-point construction always excludes it.

<details class="proof" markdown="1">
<summary>Proof</summary>

The increasing iteration has a positive supremum below
$\kappa$, and its next terms witness approach by members of the
given unbounded set. For closure, suppose $\alpha$ is approached
by limit points. Given $\xi<\alpha$, choose such a limit point
$\beta$ above $\xi$, and then a point of the original set
strictly between $\xi$ and $\beta$. This point is still below
$\alpha$, as required.

</details>
-/

/-- **Source:** Jech, Chapter 8, club of limit points, p.92.
**Definition:** Collect the limit points of a set which lie below the stated ambient bound.
**Rationale:** Keeps the ambient cut and the positive-limit convention explicit.
**Formalization:** Bounded Separation produces an actual set. -/
noncomputable def limitPoints (k A : V) : V := sep k (IsLimitPoint A)

/-- **Source:** Jech, Chapter 8, limit-point set membership, p.92.
**Statement:** Membership in the limit-point set is exactly membership below the ambient bound together with the limit-point property.
**Proof:** Expand bounded Separation.
**Formalization:** Exposes both components for later trace and club constructions. -/
theorem mem_limitPoints {k A a : V} : a ∈ˢ limitPoints k A ↔ a ∈ˢ k ∧ IsLimitPoint A a := mem_sep

/-- **Source:** Jech, Chapter 8, closedness of the limit-point set, p.92.
**Statement:** The set of limit points is closed in its ambient bound.
**Proof:** Approach a limit of limit points by first finding an intermediate limit point and then a point of the original set.
**Formalization:** This closure argument alone requires neither unboundedness nor regularity. -/
theorem limitPoints_closed (k A : V) : IsClosedIn k (limitPoints k A) := by
  refine ⟨fun _ hx => (mem_limitPoints.mp hx).1, ?_⟩
  intro a hak ha
  apply mem_limitPoints.mpr
  refine ⟨hak, (isLimitPoint_iff_above ha.1 ha.2.1).mpr ?_⟩
  intro x hx
  obtain ⟨b, hb, hba, hxb⟩ := (isLimitPoint_iff_above ha.1 ha.2.1).mp ha x hx
  have hp := (mem_limitPoints.mp hb).2
  obtain ⟨y, hy, hyb, hxy⟩ := (isLimitPoint_iff_above hp.1 hp.2.1).mp hp x hxb
  exact ⟨y, hy, ha.1.1.transitive _ _ hba hyb, hxy⟩

/-- **Source:** Jech, Chapter 8, limit points of an unbounded set form a club, p.92.
**Statement:** In a regular uncountable cardinal, the limit points of every unbounded subset form a club.
**Proof:** Closedness is the limit-of-limit-points argument; iterating the least higher point of the unbounded set supplies a limit point above every prescribed bound.
**Formalization:** The unbounded set and the iteration are actual internal sets and graphs. -/
theorem isClub_limitPoints {k A : V} (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k)
    (hA : IsCofinalSubset A k) : IsClub k (limitPoints k A) := by
  refine ⟨limitPoints_closed k A, ?_⟩
  apply (cofinalSubset_iff_above hk.1.ordinal (limitPoints_closed k A).subset).mpr
  intro a ha
  let H := nextIn k A
  have hspec := fun x hx => nextIn_spec hk.1.ordinal hA (a := x) hx
  have hH : ∀ x, x ∈ˢ k → H x ∈ˢ k ∧ x ∈ˢ H x :=
    fun x hx => ⟨(hspec x hx).1, (hspec x hx).2.2⟩
  have hi := omegaIteration_bounded_limit hk hu ha H hH
  have hp := omegaIteration_limitPoint_of_between hk hu ha H hH hA.1 (by
    intro x hx
    exact ⟨H x, (hspec x hx).2.1, (hH x hx).2, Subset.refl _⟩)
  refine ⟨sequenceSup (omegaIteration H a), mem_limitPoints.mpr ⟨hi.2.2.1, hp⟩, ?_⟩
  have h := hi.2.2.2 empty empty_mem_omega
  rwa [omegaIteration_zero] at h

/-- **Source:** Jech, Chapter 8, first club example, p.92.
**Definition:** The limit ordinals below the ambient bound, including zero under the established ordinal convention.
**Rationale:** This club is used to restrict later arguments to genuine limit stages; zero can be removed by a final segment when necessary.
**Formalization:** Separation reuses the existing IsLimitOrdinal predicate. -/
noncomputable def limitOrdinals (k : V) : V := sep k IsLimitOrdinal

/-- **Source:** Jech, Chapter 8, first club example, p.92.
**Statement:** The set of limit ordinals below a regular uncountable cardinal is club.
**Proof:** It is closed because every limit point is a limit ordinal, and it contains the unbounded limit-point set of the whole cardinal.
**Formalization:** Handles the zero convention explicitly rather than identifying all limits with positive limit points. -/
theorem isClub_limitOrdinals {k : V} (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    IsClub k (limitOrdinals k) := by
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  have hpoints := isClub_limitPoints hk hu (isClub_whole hlim).unbounded
  refine ⟨⟨fun _ hx => (mem_sep.mp hx).1, fun a ha hp => mem_sep.mpr ⟨ha, hp.1⟩⟩, ?_⟩
  apply (cofinalSubset_iff_above hk.1.ordinal (fun _ hx => (mem_sep.mp hx).1)).mpr
  intro x hx
  obtain ⟨a, ha, hxa⟩ := (cofinalSubset_iff_above hk.1.ordinal hpoints.subset).mp hpoints.unbounded x hx
  exact ⟨a, mem_sep.mpr ⟨(mem_limitPoints.mp ha).1, (mem_limitPoints.mp ha).2.1⟩, hxa⟩

/-!
## Closedness and short increasing sequences

The source also describes closedness by limits of increasing
sequences of length less than $\kappa$. The sequence must be
nonempty. If its supremum is one of its terms, that supremum
already belongs to the closed set. Otherwise every term lies
strictly below the supremum, making it a limit point.

In fact this reasoning does not need the sequence to be increasing:
a closed set contains the supremum of any nonempty family of its
points, provided that supremum remains below $\kappa$. Regularity
ensures this last bound for every ordinal domain shorter than
$\kappa$. Conversely, the increasing enumeration of the points
below a limit point recovers closedness from the source's sequence
criterion.

<details class="proof" markdown="1">
<summary>The two directions of the sequence criterion</summary>

For the forward direction, split according to whether the
supremum is attained. If it is not, each term is strictly below
the union of the range; the union is a positive limit approached
by the terms, and closedness applies. For the converse, enumerate
$C\cap\alpha$ in increasing order at a limit point
$\alpha<\kappa$. Its order type is at most $\alpha$ and
hence below $\kappa$, its domain is nonempty, and its supremum
is $\alpha$. The sequence criterion therefore places
$\alpha$ in $C$.

</details>
-/

/-- **Source:** Jech, Chapter 8, sequence characterization after Definition 8.1, p.91.
**Statement:** A closed set contains the supremum of a nonempty family of its points whenever that supremum is below the ambient ordinal.
**Proof:** An attained supremum is already a member; otherwise it is a positive limit point witnessed by the range.
**Formalization:** This stronger auxiliary statement allows any internal function domain, with its nonemptiness explicit. -/
theorem IsClosedIn.sequenceSup_mem {k C f I : V} (hC : IsClosedIn k C)
    (hk : IsOrdinal k) (hf : IsFunctionFrom f I C) (hI : I ≠ empty)
    (hbound : sequenceSup f ∈ˢ k) : sequenceSup f ∈ˢ C := by
  classical
  by_cases hattained : ∃ i, i ∈ˢ I ∧ value f i = sequenceSup f
  · obtain ⟨i, hi, he⟩ := hattained
    exact he ▸ function_value_mem hf hi
  have ho : ∀ i, i ∈ˢ I → IsOrdinal (value f i) :=
    fun _ hi => hk.mem (hC.subset _ (function_value_mem hf hi))
  have hb : ∀ i, i ∈ˢ I → value f i ∈ˢ sequenceSup f := by
    intro i hi
    exact (ho i hi).mem_of_subset_of_ne (hk.mem hbound)
      (value_subset_sequenceSup hf.1 (hf.2.1.symm ▸ hi))
      (fun he => hattained ⟨i, hi, he⟩)
  have hlim : IsLimitOrdinal (sequenceSup f) := sequenceSup_limit_of_terms_below hf.1
    (fun i hi => ho i (hf.2.1 ▸ hi)) (fun i hi => hb i (hf.2.1 ▸ hi))
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hI
  have hne : sequenceSup f ≠ empty := ne_empty_of_mem (hb i hi)
  apply hC.mem_of_limitPoint _ hbound
  apply (isLimitPoint_iff_above hlim hne).mpr
  intro x hx
  obtain ⟨j, hj, hxj⟩ := (mem_sequenceSup hf.1).mp hx
  have hjI := hf.2.1 ▸ hj
  exact ⟨value f j, function_value_mem hf hjI, hb j hjI, hxj⟩

/-- **Source:** Jech, Chapter 8, short-sequence characterization of closedness, p.91.
**Statement:** In a regular cardinal, a closed set contains the supremum of every nonempty ordinal-indexed sequence of its members whose length is smaller than the cardinal.
**Proof:** Regularity bounds the range supremum below the cardinal, and the preceding closedness theorem applies.
**Formalization:** Strict increase is unnecessary for this forward implication; the empty domain is excluded. -/
theorem IsClosedIn.short_sequenceSup_mem {k C f g : V} (hC : IsClosedIn k C)
    (hk : IsRegularCardinal k) (hg : g ∈ˢ k) (hgn : g ≠ empty)
    (hf : IsFunctionFrom f g C) : sequenceSup f ∈ˢ C := by
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  have hkn := ne_empty_of_mem (hk.2.1 _ empty_mem_omega)
  have hfK : IsFunctionFrom f g k := ⟨hf.1, hf.2.1, Subset.trans hf.2.2 hC.subset⟩
  exact hC.sequenceSup_mem hk.1.ordinal hf hgn
    (small_domain_bounded hlim hkn (hk.2.2.symm ▸ hg) hfK).2

/-- **Source:** Jech, Chapter 8, exact short-increasing-sequence criterion following Definition 8.1, p.91.
**Statement:** A subset of a regular cardinal is closed exactly when it contains the supremum of every nonempty strictly increasing sequence in it of shorter ordinal length.
**Proof:** The forward direction uses regular boundedness; the reverse direction increasingly enumerates the set below a positive limit point by its actual order-type isomorphism.
**Formalization:** Makes the implicit nonempty-length boundary explicit, and retains strict increase in the source-facing equivalence. -/
theorem isClosedIn_iff_short_increasing_sup {k C : V} (hk : IsRegularCardinal k)
    (hC : C ⊆ˢ k) :
    IsClosedIn k C ↔ ∀ g, g ∈ˢ k → g ≠ empty → ∀ f, IsFunctionFrom f g C →
      (∀ i, i ∈ˢ g → ∀ j, j ∈ˢ g → i ∈ˢ j → value f i ∈ˢ value f j) →
      sequenceSup f ∈ˢ C := by
  constructor
  · intro h g hg hgn f hf _
    exact h.short_sequenceSup_mem hk hg hgn hf
  · intro h
    refine ⟨hC, ?_⟩
    intro a hak hp
    let X := inter C a
    have hX : X ⊆ˢ a := inter_subset_right C a
    have hW := hp.1.1.wellOrder.mono hX
    let g := orderType Mem X
    have hg : IsOrdinal g := orderType_isOrdinal hW
    have hgk : g ∈ˢ k := ordinal_le_lt_mem hg hp.1.1 hk.1.ordinal
      (orderType_subset_ordinal_le hp.1.1 hX) hak
    have hi := (orderTypeMap_isomorphism hW).inverse
    have hgn : g ≠ empty := by
      obtain ⟨y, hyC, hya, _⟩ := (isLimitPoint_iff_above hp.1 hp.2.1).mp hp empty
        (hp.1.1.zero_mem_iff.mpr hp.2.1)
      exact ne_empty_of_mem (function_value_mem (orderTypeMap_isomorphism hW).1.1
        (mem_inter.mpr ⟨hyC, hya⟩))
    have hf : IsFunctionFrom (Jech.Chapter01.inverse (orderTypeMap Mem X)) g C :=
      ⟨hi.1.1.1, hi.1.1.2.1, Subset.trans hi.1.1.2.2 (inter_subset_left C a)⟩
    have hs := h g hgk hgn _ hf (fun i hi' j hj hij => (hi.2 i hi' j hj).mp hij)
    change sUnion (ran (Jech.Chapter01.inverse (orderTypeMap Mem X))) ∈ˢ C at hs
    rwa [hi.1.2.2, hp.2.2] at hs

/-!
## Final segments

Removing a bounded beginning of the ambient ordinal leaves a club.
For a fixed $\alpha<\kappa$, the strict final segment consists
of the points $\xi$ with $\alpha<\xi<\kappa$. It is
unbounded because a limit ordinal has points above any two of its
members. If a positive limit point is approached by points of this
final segment, it too lies above $\alpha$, so the segment is
closed.

Final segments will let us remove zero and other bounded exceptions
without changing stationary arguments. They also specify the
minimal filter requirement in Lemma 8.11.
-/

/-- **Source:** Jech, Chapter 8, complements of bounded sets and final segments, pp.93,96.
**Definition:** The strict final segment above a is the set of members of k which strictly exceed a.
**Rationale:** Removes a specified bounded initial part while retaining the ambient carrier.
**Formalization:** Separation gives an actual subset even when the supplied point is outside the carrier. -/
noncomputable def finalSegment (k a : V) : V := sep k (fun x => a ∈ˢ x)

/-- **Source:** Jech, Chapter 8, final-segment membership, p.96.
**Statement:** A member of the strict final segment is below the ambient bound and above its specified starting point.
**Proof:** Expand Separation.
**Formalization:** Both comparisons are internal ordinal membership. -/
theorem mem_finalSegment {k a x : V} : x ∈ˢ finalSegment k a ↔ x ∈ˢ k ∧ a ∈ˢ x := mem_sep

/-- **Source:** Jech, Chapter 8, final segments belong to the club filter, p.96.
**Statement:** A strict final segment above any member of a limit ordinal is club in that ordinal.
**Proof:** A limit of points above the starting point remains above it; successors of maxima provide arbitrarily high points.
**Formalization:** This elementary club result needs no regularity, uncountability, or Choice. -/
theorem isClub_finalSegment {k a : V} (hk : IsLimitOrdinal k) (ha : a ∈ˢ k) :
    IsClub k (finalSegment k a) := by
  have hsub : finalSegment k a ⊆ˢ k := fun _ hx => (mem_finalSegment.mp hx).1
  refine ⟨⟨hsub, ?_⟩, (cofinalSubset_iff_above hk.1 hsub).mpr ?_⟩
  · intro b hbk hp
    obtain ⟨c, hc, hcb, _⟩ := (isLimitPoint_iff_above hp.1 hp.2.1).mp hp empty
      (hp.1.1.zero_mem_iff.mpr hp.2.1)
    exact mem_finalSegment.mpr ⟨hbk, hp.1.1.transitive _ _ hcb (mem_finalSegment.mp hc).2⟩
  · intro x hx
    let m := ordinalMax a x
    have hm : IsOrdinal m := ordinal_max (hk.1.mem ha) (hk.1.mem hx)
    have hmk : m ∈ˢ k := (ordinalMax_mem_iff (hk.1.mem ha) (hk.1.mem hx) hk.1).mpr ⟨ha, hx⟩
    have ham : a ⊆ˢ m := fun _ hz => mem_binUnion.mpr (Or.inl hz)
    have hxm : x ⊆ˢ m := fun _ hz => mem_binUnion.mpr (Or.inr hz)
    have has : a ∈ˢ vsucc m := by
      rcases ((hk.1.mem ha).subset_iff hm).mp ham with he | h
      · exact mem_vsucc.mpr (Or.inr he)
      · exact mem_vsucc.mpr (Or.inl h)
    have hxs : x ∈ˢ vsucc m := by
      rcases ((hk.1.mem hx).subset_iff hm).mp hxm with he | h
      · exact mem_vsucc.mpr (Or.inr he)
      · exact mem_vsucc.mpr (Or.inl h)
    exact ⟨vsucc m, mem_finalSegment.mpr ⟨hk.succ_mem hmk, has⟩, hxs⟩

end Jech.Chapter08
