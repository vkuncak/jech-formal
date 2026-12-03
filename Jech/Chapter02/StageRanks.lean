import Jech.Chapter02.WellFounded

/-!
# Rank and the successive stages of a well-founded relation

## Building the carrier from its minimal elements

The proof of Theorem 2.27 in the book describes a well-founded relation
through an increasing family of sets. Begin with no elements. At each
successor stage, admit every element all of whose predecessors have
already appeared. At a limit, collect everything that has appeared
earlier. Thus, for a relation $E$ on $P$,

$$P_0=\varnothing,$$

$$P_{\alpha+1}=\{x\in P:
\text{every }y\in P\text{ with }yEx\text{ belongs to }P_\alpha\},$$

$$P_\lambda=\bigcup_{\xi<\lambda}P_\xi
\qquad(\lambda\text{ a limit ordinal}).$$

In particular, $P_1$ is the set of minimal elements. The stage $P_2$
adds elements whose predecessors are all minimal, and so on. Infinite
stages are needed when finite rounds do not exhaust all dependencies.

The preceding module constructed the rank function by well-founded
recursion. We now prove that this construction and the book's stages
describe exactly the same objects. Define

$$P_\alpha=\{x\in P:\rho(x)<\alpha\}.$$

We will verify all three stage equations, prove their uniqueness, identify
the first stationary stage with the height, and prove that $\rho(x)$
is the least $\alpha$ with $x\in P_{\alpha+1}$. This proceeds from
rank to stages; the book proceeds from stages to rank. The proved
identifications make the connection precise in both directions.

Each stage is an actual set obtained by Separation inside $P$. The
ordinal-indexed family is a class operation: no set containing all stages
or all ordinals is asserted. Unions indexed by one ordinal are sets,
formed using Replacement and Union.
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 2, stage construction in the proof of
Theorem 2.27, p. 25. **Definition:** The stage at `a` consists of carrier
members whose rank belongs to `a`. **Rationale:** At ordinal indices this
means exactly that the rank is strictly below the index.
**Formalization:** Each stage is a bounded Separation set; the family is
an external semantic operation. -/
noncomputable def rankStage (E : V → V → Prop) {P : V}
    (h : IsWellFoundedOn E P) (a : V) : V :=
  sep P (fun x => value (wellFoundedRank E h) x ∈ˢ a)

/-- **Source:** Jech, Chapter 2, rank and stages in Theorem 2.27, p. 25.
**Statement:** Stage membership means membership in the carrier and rank
below the stage index. **Proof:** This is the Separation membership law.
**Formalization:** The equation is meaningful for arbitrary set indices,
although the stage recurrence is asserted at ordinals. -/
theorem mem_rankStage (E : V → V → Prop) {P a x : V}
    (h : IsWellFoundedOn E P) :
    x ∈ˢ rankStage E h a ↔ x ∈ˢ P ∧ value (wellFoundedRank E h) x ∈ˢ a :=
  mem_sep

/-- **Source:** Jech, Chapter 2, stage construction in Theorem 2.27, p. 25.
**Statement:** Every stage is contained in the carrier.
**Proof:** It is a Separation subset of the carrier.
**Formalization:** No ordinal hypothesis is needed for this bound. -/
theorem rankStage_subset (E : V → V → Prop) {P : V}
    (h : IsWellFoundedOn E P) (a : V) : rankStage E h a ⊆ˢ P :=
  sep_subset

/-- **Source:** Jech, Chapter 2, initial stage in Theorem 2.27, p. 25.
**Statement:** The zero stage is empty.
**Proof:** No rank belongs to the empty ordinal.
**Formalization:** Equality is established by the empty-set criterion. -/
theorem rankStage_zero (E : V → V → Prop) {P : V}
    (h : IsWellFoundedOn E P) : rankStage E h empty = empty := by
  apply eq_empty
  intro x hx
  exact not_mem_empty _ (mem_rankStage E h |>.mp hx).2

/-!
### Why the stage equations hold

Stages increase with their indices because being below a smaller ordinal
implies being below a larger one. The successor equation follows from
the rank bound already proved: $\rho(x)\leq\alpha$ exactly when every
predecessor has rank strictly below $\alpha$.

<details class="proof" markdown="1">
<summary>Proof of the successor and limit equations</summary>

An element lies in $P_{\alpha+1}$ exactly when its rank is at most
$\alpha$. By the rank equation, this is equivalent to every predecessor
rank being strictly below $\alpha$, or equivalently to every
predecessor lying in $P_\alpha$. This proves the successor equation,
including the case of an element without predecessors.

For a limit $\lambda$, an element of an earlier stage has rank below
some $\xi<\lambda$, and therefore below $\lambda$. Conversely, if
$\rho(x)<\lambda$, successor closure of a limit gives
$\rho(x)+1<\lambda$. The element already belongs to the earlier
stage $P_{\rho(x)+1}$. Thus the stage at the limit is exactly the
union of earlier stages. The argument also includes the zero limit,
where both sides are empty.

</details>
-/

/-- **Source:** Jech, Chapter 2, increasing stages in Theorem 2.27, p. 25.
**Statement:** Inclusion between stage indices gives inclusion between stages.
**Proof:** Transfer each rank's membership through the index inclusion.
**Formalization:** This stronger set-indexed form includes ordinal monotonicity. -/
theorem rankStage_mono (E : V → V → Prop) {P a b : V}
    (h : IsWellFoundedOn E P) (hab : a ⊆ˢ b) :
    rankStage E h a ⊆ˢ rankStage E h b := by
  intro x hx
  obtain ⟨hxP, hxr⟩ := (mem_rankStage E h).mp hx
  exact (mem_rankStage E h).mpr ⟨hxP, hab _ hxr⟩

/-- **Source:** Jech, Chapter 2, successive stage inclusion in Theorem 2.27,
p. 25. **Statement:** Every stage is included in its successor stage.
**Proof:** Every member of an index is a member of its successor.
**Formalization:** Makes the increasing-chain assertion explicit. -/
theorem rankStage_subset_succ (E : V → V → Prop) {P : V}
    (h : IsWellFoundedOn E P) (a : V) :
    rankStage E h a ⊆ˢ rankStage E h (vsucc a) :=
  rankStage_mono E h (fun _ hx => mem_vsucc.mpr (Or.inl hx))

/-- **Source:** Jech, Chapter 2, first-entry rank description in Theorem 2.27,
p. 25. **Statement:** A carrier member belongs to the successor stage at
`a` exactly when its rank is at most `a`.
**Proof:** Membership in an ordinal successor means smaller rank or equality.
**Formalization:** Non-strict ordinal comparison is set inclusion. -/
theorem mem_rankStage_succ_iff (E : V → V → Prop) {P a x : V}
    (h : IsWellFoundedOn E P) (ha : IsOrdinal a) (hx : x ∈ˢ P) :
    x ∈ˢ rankStage E h (vsucc a) ↔ value (wellFoundedRank E h) x ⊆ˢ a := by
  have hr := wellFoundedRank_ordinal E h hx
  constructor
  · intro hs
    rcases mem_vsucc.mp ((mem_rankStage E h).mp hs).2 with hlt | he
    · exact (hr.subset_iff ha).mpr (Or.inr hlt)
    · exact (hr.subset_iff ha).mpr (Or.inl he)
  · intro hle
    apply (mem_rankStage E h).mpr
    refine ⟨hx, ?_⟩
    rcases (hr.subset_iff ha).mp hle with he | hlt
    · exact mem_vsucc.mpr (Or.inr he)
    · exact mem_vsucc.mpr (Or.inl hlt)

/-- **Source:** Jech, Chapter 2, successor stage in Theorem 2.27, p. 25.
**Statement:** The next stage consists exactly of the carrier members all
of whose predecessors belong to the current stage.
**Proof:** Combine the successor-stage membership criterion with the rank
bound criterion. **Formalization:** Predecessors are explicitly bounded by
the relation's carrier, as required for a relation on that set. -/
theorem rankStage_succ (E : V → V → Prop) {P a : V}
    (h : IsWellFoundedOn E P) (ha : IsOrdinal a) :
    rankStage E h (vsucc a) =
      sep P (fun x => ∀ y, y ∈ˢ P → E y x → y ∈ˢ rankStage E h a) := by
  apply ext
  intro x
  constructor
  · intro hx
    have hxP := (mem_rankStage E h).mp hx |>.1
    have hle := (mem_rankStage_succ_iff E h ha hxP).mp hx
    have hb := (wellFoundedRank_subset_iff E h hxP ha).mp hle
    exact mem_sep.mpr ⟨hxP, fun y hy hyx =>
      (mem_rankStage E h).mpr ⟨hy, hb y hy hyx⟩⟩
  · intro hx
    obtain ⟨hxP, hpred⟩ := mem_sep.mp hx
    apply (mem_rankStage_succ_iff E h ha hxP).mpr
    apply (wellFoundedRank_subset_iff E h hxP ha).mpr
    intro y hy hyx
    exact ((mem_rankStage E h).mp (hpred y hy hyx)).2

/-- **Source:** Jech, Chapter 2, limit stage in Theorem 2.27, p. 25.
**Statement:** A limit stage is the union of all earlier stages.
**Proof:** Earlier membership persists by ordinal transitivity; an element
of a limit stage already appears at the successor of its own rank.
**Formalization:** Replacement forms the set of earlier stages before Union. -/
theorem rankStage_limit (E : V → V → Prop) {P a : V}
    (h : IsWellFoundedOn E P) (ha : IsLimitOrdinal a) :
    rankStage E h a = sUnion (image (rankStage E h) a) := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxP, hxr⟩ := (mem_rankStage E h).mp hx
    exact mem_sUnion.mpr ⟨rankStage E h (vsucc (value (wellFoundedRank E h) x)),
      mem_image.mpr ⟨vsucc (value (wellFoundedRank E h) x), ha.succ_mem hxr, rfl⟩,
      (mem_rankStage E h).mpr ⟨hxP, self_mem_vsucc _⟩⟩
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hB
    obtain ⟨hxP, hxr⟩ := (mem_rankStage E h).mp hxB
    exact (mem_rankStage E h).mpr ⟨hxP, ha.1.transitive b _ hb hxr⟩

/-!
## The equations determine the stages uniquely

The sublevel construction really gives the stages specified in the book,
because the three equations leave no freedom at any ordinal index.
An arbitrary family satisfying the same equations must agree with it.

<details class="proof" markdown="1">
<summary>Proof of uniqueness</summary>

Use transfinite induction to compare two proposed stage families. Their
zero stages are both empty. At a successor, equality of the preceding
stages makes the predecessor conditions identical, hence gives equal
next stages by Separation. At a limit, the induction hypotheses identify
every earlier stage; their Replacement images and unions are therefore
equal. This proves equality at every ordinal, without comparing the
families at indices that are not ordinals.

</details>
-/

/-- **Source:** Jech, Chapter 2, the three stage equations in the proof of
Theorem 2.27, p. 25. **Definition:** A stage family begins with the empty
set, takes predecessor-closed successor stages, and unions at limits.
**Rationale:** These equations are the full transfinite specification.
**Formalization:** The family is class-sized; each of its values is a set. -/
def IsRankStageFamily (E : V → V → Prop) (P : V) (S : V → V) : Prop :=
  S empty = empty ∧
    (∀ a, IsOrdinal a → S (vsucc a) =
      sep P (fun x => ∀ y, y ∈ˢ P → E y x → y ∈ˢ S a)) ∧
    ∀ a, IsLimitOrdinal a → S a = sUnion (image S a)

/-- **Source:** Jech, Chapter 2, stage construction in Theorem 2.27, p. 25.
**Statement:** The rank sublevel sets satisfy all three stage equations.
**Proof:** Combine the proved zero, successor, and limit identities.
**Formalization:** Establishes existence of a stage family without any new
recursion axiom or set of all stages. -/
theorem rankStage_isStageFamily (E : V → V → Prop) {P : V}
    (h : IsWellFoundedOn E P) : IsRankStageFamily E P (rankStage E h) :=
  ⟨rankStage_zero E h, fun _ ha => rankStage_succ E h ha,
    fun _ ha => rankStage_limit E h ha⟩

/-- **Source:** Jech, Chapter 2, transfinite stage specification in
Theorem 2.27, p. 25. **Statement:** Two stage families agree at every ordinal.
**Proof:** Transfinite induction identifies the zero, successor, and limit
values. **Formalization:** No well-foundedness assumption is needed for
uniqueness of families already satisfying the same equations. -/
theorem rankStageFamily_unique {E : V → V → Prop} {P : V} {S T : V → V}
    (hS : IsRankStageFamily E P S) (hT : IsRankStageFamily E P T) :
    ∀ a, IsOrdinal a → S a = T a := by
  apply transfinite_induction (fun a => S a = T a)
  · exact hS.1.trans hT.1.symm
  · intro a ha ih
    rw [hS.2.1 a ha, hT.2.1 a ha, ih]
  · intro a ha _ ih
    rw [hS.2.2 a ha, hT.2.2 a ha]
    apply congrArg sUnion
    exact image_congr ih

/-- **Source:** Jech, Chapter 2, rank/stage identification in Theorem 2.27,
p. 25. **Statement:** Every family with the book's stage equations equals
the rank sublevel construction at ordinal indices.
**Proof:** Apply stage-family uniqueness to the constructed family.
**Formalization:** This is the explicit bridge between the two construction
directions. -/
theorem IsRankStageFamily.eq_rankStage {E : V → V → Prop} {P : V}
    {S : V → V} (hS : IsRankStageFamily E P S) (h : IsWellFoundedOn E P)
    {a : V} (ha : IsOrdinal a) : S a = rankStage E h a :=
  rankStageFamily_unique hS (rankStage_isStageFamily E h) a ha

/-!
## A stationary stage has already reached the whole carrier

The stages cannot stop growing while an element of $P$ remains outside.
This is the key use of well-foundedness in the book's stage argument.

<details class="proof" markdown="1">
<summary>Proof that a stationary stage is all of the carrier</summary>

Suppose $P_{\alpha+1}=P_\alpha$, but some element has not yet
appeared. By Separation, the missing elements form a nonempty subset
of $P$. Choose an $E$-minimal missing element $x$. Every predecessor
of $x$ in $P$ must already lie in $P_\alpha$, since otherwise it
would contradict the minimality of $x$ among the missing elements.
The successor rule therefore puts $x$ in $P_{\alpha+1}$. Equality
of the two stages puts it in $P_\alpha$, contradicting its choice.

This proof applies to every family satisfying the stage equations, and
does not depend on the formula used to construct our particular family.

</details>
-/

/-- **Source:** Jech, Chapter 2, minimal-complement argument in the proof
of Theorem 2.27, p. 25. **Statement:** If two consecutive stages of a
stage family are equal, the earlier stage is the entire carrier.
**Proof:** An `E`-minimal missing member has all its predecessors in the
earlier stage and hence enters the next, a contradiction.
**Formalization:** Proves the book's exhaustion argument for any family
satisfying the three stage equations. -/
theorem IsRankStageFamily.eq_carrier_of_stable {E : V → V → Prop} {P a : V}
    {S : V → V} (hS : IsRankStageFamily E P S) (h : IsWellFoundedOn E P)
    (ha : IsOrdinal a) (hstable : S (vsucc a) = S a) : S a = P := by
  classical
  apply ext
  intro x
  constructor
  · intro hx
    rw [hS.eq_rankStage h ha] at hx
    exact rankStage_subset E h a x hx
  · intro hxP
    apply Classical.byContradiction
    intro hxnot
    obtain ⟨m, hmP, hmnot, hmin⟩ :=
      h.minimal_of_predicate (fun y => ¬ y ∈ˢ S a) ⟨x, hxP, hxnot⟩
    have hmnext : m ∈ˢ S (vsucc a) := by
      rw [hS.2.1 a ha]
      apply mem_sep.mpr
      refine ⟨hmP, ?_⟩
      intro y hy hym
      apply Classical.byContradiction
      intro hynot
      exact hmin y hy hynot hym
    exact hmnot (hstable ▸ hmnext)

/-!
### The first stationary stage is the height

Let $\theta$ be the height, the ordinal consisting of all attained
ranks. Every rank belongs to $\theta$, so $P_\theta=P$. Hence the
family has reached its final value by a set-sized ordinal stage.

The existence of this bound is where a set-collection principle matters.
The rank function is a set-coded function on $P$, and its range is a
set by the function and Replacement constructions. The no-gap theorem
proved that this range is an ordinal. We can therefore use that ordinal
itself as a bound. This supplies the existence of a stationary stage
which the book obtains by Replacement before introducing the rank.

More precisely,

$$P_\alpha=P\quad\Longleftrightarrow\quad\theta\subseteq\alpha,$$

and, for ordinal $\alpha$,

$$P_{\alpha+1}=P_\alpha
\quad\Longleftrightarrow\quad\theta\leq\alpha.$$

Thus $\theta$ is exactly the least stationary stage. If
$\alpha<\theta$, the stage at $\alpha+1$ is strictly larger than
the stage at $\alpha$. Once all of $P$ has appeared, every later
ordinal stage is still $P$.

<details class="proof" markdown="1">
<summary>Proof of the height and stabilization characterizations</summary>

The equality $P_\alpha=P$ says that every member of $P$ has rank
in $\alpha$. This is precisely the inclusion of the rank range
$\theta$ in $\alpha$.

If consecutive stages are equal, the minimal-complement argument gives
$P_\alpha=P$, hence $\theta\subseteq\alpha$. Conversely, that
inclusion puts every member in $P_\alpha$, and the increasing stages
bounded by $P$ force $P_{\alpha+1}=P_\alpha=P$.

At $\alpha=\theta$ the inclusion holds, so a stationary stage
exists. If $\alpha\in\theta$ and stationarity already held at
$\alpha$, then $\theta\subseteq\alpha$ would imply
$\alpha\in\alpha$, impossible for an ordinal. This proves leastness.
The same argument, together with uniqueness of stage families, identifies
the least stationary index in any solution of the stage equations with
the height.

</details>
-/

/-- **Source:** Jech, Chapter 2, exhaustion and height in Theorem 2.27,
p. 25. **Statement:** A rank stage equals the carrier exactly when its
index contains the entire height.
**Proof:** The stage contains all carrier members exactly when the index
contains all values of the rank function.
**Formalization:** The height is the actual range of the internal rank graph. -/
theorem rankStage_eq_carrier_iff (E : V → V → Prop) {P a : V}
    (h : IsWellFoundedOn E P) :
    rankStage E h a = P ↔ wellFoundedHeight E h ⊆ˢ a := by
  constructor
  · intro he z hz
    have hf := wellFoundedRank_isFunctionOn E h
    obtain ⟨x, hxz⟩ := mem_ran.mp hz
    have hxP : x ∈ˢ P := hf.2 ▸ mem_dom.mpr ⟨z, hxz⟩
    have hxS : x ∈ˢ rankStage E h a := he.symm ▸ hxP
    have hval := ((mem_rankStage E h).mp hxS).2
    rw [value_eq_of_pair hf.1 hxz] at hval
    exact hval
  · intro hle
    apply ext
    intro x
    constructor
    · exact rankStage_subset E h a x
    · intro hx
      exact (mem_rankStage E h).mpr
        ⟨hx, hle _ (wellFoundedRank_mem_height E h hx)⟩

/-- **Source:** Jech, Chapter 2, stage reaching the carrier in Theorem 2.27,
p. 25. **Statement:** The stage at the height is the whole carrier.
**Proof:** The height contains all attained ranks by definition.
**Formalization:** Supplies a specific ordinal bound for exhaustion. -/
theorem rankStage_height (E : V → V → Prop) {P : V}
    (h : IsWellFoundedOn E P) : rankStage E h (wellFoundedHeight E h) = P :=
  (rankStage_eq_carrier_iff E h).mpr (fun _ hx => hx)

/-- **Source:** Jech, Chapter 2, stabilization in Theorem 2.27, p. 25.
**Statement:** An ordinal stage is stationary exactly when its index is
at least the height. **Proof:** A stationary stage exhausts the carrier;
conversely, an exhausted increasing stage cannot change.
**Formalization:** Identifies the exact stationary tail of ordinal indices. -/
theorem rankStage_stable_iff (E : V → V → Prop) {P a : V}
    (h : IsWellFoundedOn E P) (ha : IsOrdinal a) :
    rankStage E h (vsucc a) = rankStage E h a ↔ wellFoundedHeight E h ⊆ˢ a := by
  constructor
  · intro hstable
    exact (rankStage_eq_carrier_iff E h).mp
      ((rankStage_isStageFamily E h).eq_carrier_of_stable h ha hstable)
  · intro hle
    have he := (rankStage_eq_carrier_iff E h).mpr hle
    have hle' : wellFoundedHeight E h ⊆ˢ vsucc a :=
      fun z hz => mem_vsucc.mpr (Or.inl (hle z hz))
    exact ((rankStage_eq_carrier_iff E h).mpr hle').trans he.symm

/-- **Source:** Jech, Chapter 2, existence of a stationary stage in
Theorem 2.27, p. 25. **Statement:** The height is a stationary stage index.
**Proof:** Apply the stationarity criterion to reflexive inclusion of the
height. **Formalization:** Its ordinalhood and set existence have already
been proved through the rank range. -/
theorem rankStage_height_stable (E : V → V → Prop) {P : V}
    (h : IsWellFoundedOn E P) :
    rankStage E h (vsucc (wellFoundedHeight E h)) =
      rankStage E h (wellFoundedHeight E h) :=
  (rankStage_stable_iff E h (wellFoundedHeight_ordinal E h)).mpr (fun _ hx => hx)

/-- **Source:** Jech, Chapter 2, least stationary stage in Theorem 2.27,
p. 25. **Statement:** No stage below the height is stationary.
**Proof:** Stationarity would put the height inside its own smaller member,
forcing that ordinal to belong to itself.
**Formalization:** Uses ordinal irreflexivity, not global Regularity. -/
theorem rankStage_not_stable_before_height (E : V → V → Prop) {P a : V}
    (h : IsWellFoundedOn E P) (ha : a ∈ˢ wellFoundedHeight E h) :
    rankStage E h (vsucc a) ≠ rankStage E h a := by
  intro he
  have haO := (wellFoundedHeight_ordinal E h).mem ha
  have hle := (rankStage_stable_iff E h haO).mp he
  exact haO.not_mem_self (hle a ha)

/-- **Source:** Jech, Chapter 2, final stage in Theorem 2.27, p. 25.
**Statement:** Any stage family reaches the carrier at the height.
**Proof:** Identify its ordinal stages with rank sublevel stages.
**Formalization:** Transfers exhaustion to the book's recursively specified
family independently of its chosen construction. -/
theorem IsRankStageFamily.at_height {E : V → V → Prop} {P : V}
    {S : V → V} (hS : IsRankStageFamily E P S) (h : IsWellFoundedOn E P) :
    S (wellFoundedHeight E h) = P := by
  rw [hS.eq_rankStage h (wellFoundedHeight_ordinal E h), rankStage_height E h]

/-- **Source:** Jech, Chapter 2, stationary stages in Theorem 2.27, p. 25.
**Statement:** In any stage family, stationarity at an ordinal is equivalent
to that ordinal being at least the height.
**Proof:** Use uniqueness of stage families and the constructed family's
stationarity criterion. **Formalization:** Makes the threshold independent
of the representation of the family. -/
theorem IsRankStageFamily.stable_iff {E : V → V → Prop} {P a : V}
    {S : V → V} (hS : IsRankStageFamily E P S) (h : IsWellFoundedOn E P)
    (ha : IsOrdinal a) : S (vsucc a) = S a ↔ wellFoundedHeight E h ⊆ˢ a := by
  rw [hS.eq_rankStage h ha.succ, hS.eq_rankStage h ha]
  exact rankStage_stable_iff E h ha

/-- **Source:** Jech, Chapter 2, choice of the least stationary ordinal in
Theorem 2.27, p. 25. **Statement:** The height is stationary and is at most
every stationary ordinal of any stage family.
**Proof:** Apply the exact stationarity criterion at the height and at
an arbitrary stationary index. **Formalization:** Gives existence and
leastness together, with non-strict comparison expressed as inclusion. -/
theorem IsRankStageFamily.height_isLeastStable {E : V → V → Prop} {P : V}
    {S : V → V} (hS : IsRankStageFamily E P S) (h : IsWellFoundedOn E P) :
    S (vsucc (wellFoundedHeight E h)) = S (wellFoundedHeight E h) ∧
      ∀ a, IsOrdinal a → S (vsucc a) = S a → wellFoundedHeight E h ⊆ˢ a :=
  ⟨(hS.stable_iff h (wellFoundedHeight_ordinal E h)).mpr (fun _ hx => hx),
    fun _ ha he => (hS.stable_iff h ha).mp he⟩

/-- **Source:** Jech, Chapter 2, identification of height with the least
stationary index in Theorem 2.27, p. 25.
**Statement:** An ordinal chosen as the least stationary index is exactly
the height. **Proof:** Its leastness bounds it by the height, and its
stationarity bounds the height by it; use extensionality.
**Formalization:** Identifies the book's chosen ordinal with the previously
constructed rank range. -/
theorem IsRankStageFamily.least_stable_eq_height {E : V → V → Prop}
    {P a : V} {S : V → V} (hS : IsRankStageFamily E P S)
    (h : IsWellFoundedOn E P) (ha : IsOrdinal a) (hstable : S (vsucc a) = S a)
    (hleast : ∀ b, IsOrdinal b → S (vsucc b) = S b → a ⊆ˢ b) :
    a = wellFoundedHeight E h := by
  have hab := hleast _ (wellFoundedHeight_ordinal E h) (hS.height_isLeastStable h).1
  have hba := (hS.stable_iff h ha).mp hstable
  apply ext
  intro x
  exact ⟨hab x, hba x⟩

/-!
## Recovering rank as the first stage of appearance

For each $x\in P$, its rank $\rho(x)$ has two adjacent-stage
properties:

$$x\notin P_{\rho(x)},\qquad x\in P_{\rho(x)+1}.$$

Moreover, $x\in P_{\alpha+1}$ exactly when
$\rho(x)\leq\alpha$. Thus $\rho(x)$ is precisely the least ordinal
$\alpha$ whose successor stage contains $x$, as the book defines it.
Equivalently,

$$\rho(x)=\alpha\quad\Longleftrightarrow\quad
x\in P_{\alpha+1}\setminus P_\alpha.$$

This last identity describes the layer introduced by one successor
step. Distinct elements can enter at the same step; rank measures their
position in the dependency construction, not a linear ordering of all
the elements.

<details class="proof" markdown="1">
<summary>Proof of the first-stage characterization</summary>

Every ordinal belongs to its successor, so the rank-sublevel definition
puts $x$ in $P_{\rho(x)+1}$. No ordinal belongs to itself, so $x$
does not belong to $P_{\rho(x)}$.

If $x\in P_{\alpha+1}$, its rank belongs to the successor of
$\alpha$. It is therefore below or equal to $\alpha$, proving
leastness of $\rho(x)$. If the element was not already in
$P_\alpha$, the strict alternative is excluded, leaving
$\rho(x)=\alpha$.

Finally, suppose an ordinal $\alpha$ is chosen by the book's least-entry
definition. The leastness of $\rho(x)$ gives
$\rho(x)\leq\alpha$, and the defining leastness of $\alpha$ gives
$\alpha\leq\rho(x)$. Antisymmetry identifies the two ordinals. Stage
uniqueness transfers all these conclusions to every family satisfying
the three equations, completing the bridge between the constructions.

</details>
-/

/-- **Source:** Jech, Chapter 2, least-entry definition of rank in
Theorem 2.27, p. 25. **Statement:** An element enters at the successor
of its rank and is absent at its rank.
**Proof:** Its rank belongs to its successor but not to itself.
**Formalization:** Both membership assertions refer to the same internal
sublevel stages. -/
theorem rankStage_first_entry (E : V → V → Prop) {P x : V}
    (h : IsWellFoundedOn E P) (hx : x ∈ˢ P) :
    x ∈ˢ rankStage E h (vsucc (value (wellFoundedRank E h) x)) ∧
      ¬ x ∈ˢ rankStage E h (value (wellFoundedRank E h) x) := by
  constructor
  · exact (mem_rankStage E h).mpr ⟨hx, self_mem_vsucc _⟩
  · intro hs
    exact (wellFoundedRank_ordinal E h hx).not_mem_self
      ((mem_rankStage E h).mp hs).2

/-- **Source:** Jech, Chapter 2, rank layer in Theorem 2.27, p. 25.
**Statement:** Rank equals an index exactly when the element belongs to
the next stage but not to the indexed stage.
**Proof:** Successor membership allows a smaller rank or equality, and
absence from the earlier stage excludes the smaller-rank case.
**Formalization:** States the exact layer criterion without a separate
set-difference notation. -/
theorem rankStage_rank_eq_iff (E : V → V → Prop) {P x a : V}
    (h : IsWellFoundedOn E P) (hx : x ∈ˢ P) :
    value (wellFoundedRank E h) x = a ↔
      x ∈ˢ rankStage E h (vsucc a) ∧ ¬ x ∈ˢ rankStage E h a := by
  constructor
  · intro he
    rw [← he]
    exact rankStage_first_entry E h hx
  · intro hs
    rcases mem_vsucc.mp ((mem_rankStage E h).mp hs.1).2 with hlt | he
    · exact (hs.2 ((mem_rankStage E h).mpr ⟨hx, hlt⟩)).elim
    · exact he

/-- **Source:** Jech, Chapter 2, least-entry definition of rank in
Theorem 2.27, p. 25. **Statement:** Rank is the least ordinal whose
successor stage contains the element.
**Proof:** Entry at the rank's successor is known; every other entry gives
the rank bound from successor-stage membership.
**Formalization:** Includes the witnessing entry and the leastness assertion. -/
theorem rankStage_rank_isLeast (E : V → V → Prop) {P x : V}
    (h : IsWellFoundedOn E P) (hx : x ∈ˢ P) :
    x ∈ˢ rankStage E h (vsucc (value (wellFoundedRank E h) x)) ∧
      ∀ a, IsOrdinal a → x ∈ˢ rankStage E h (vsucc a) →
        value (wellFoundedRank E h) x ⊆ˢ a :=
  ⟨(rankStage_first_entry E h hx).1,
    fun _ ha hs => (mem_rankStage_succ_iff E h ha hx).mp hs⟩

/-- **Source:** Jech, Chapter 2, least-entry definition of rank in
Theorem 2.27, p. 25. **Statement:** The element cannot enter at the
successor of an ordinal strictly below its rank.
**Proof:** Such entry would bound the rank by one of its own members,
forcing that member to belong to itself.
**Formalization:** Supplies the strict exclusion form of leastness. -/
theorem rankStage_no_earlier_entry (E : V → V → Prop) {P x a : V}
    (h : IsWellFoundedOn E P) (hx : x ∈ˢ P)
    (ha : a ∈ˢ value (wellFoundedRank E h) x) :
    ¬ x ∈ˢ rankStage E h (vsucc a) := by
  intro hs
  have haO := (wellFoundedRank_ordinal E h hx).mem ha
  have hle := (mem_rankStage_succ_iff E h haO hx).mp hs
  exact haO.not_mem_self (hle a ha)

/-- **Source:** Jech, Chapter 2, rank layers in Theorem 2.27, p. 25.
**Statement:** For any stage family, the layer at an ordinal consists
exactly of the elements having that rank.
**Proof:** Identify both stages with the rank sublevel stages and apply
the layer criterion. **Formalization:** This transfers the pointwise rank
description to the book's recursively specified stages. -/
theorem IsRankStageFamily.rank_eq_iff {E : V → V → Prop} {P x a : V}
    {S : V → V} (hS : IsRankStageFamily E P S) (h : IsWellFoundedOn E P)
    (hx : x ∈ˢ P) (ha : IsOrdinal a) :
    value (wellFoundedRank E h) x = a ↔ x ∈ˢ S (vsucc a) ∧ ¬ x ∈ˢ S a := by
  rw [hS.eq_rankStage h ha.succ, hS.eq_rankStage h ha]
  exact rankStage_rank_eq_iff E h hx

/-- **Source:** Jech, Chapter 2, least-entry definition of rank in
Theorem 2.27, p. 25. **Statement:** Rank is the least entry index for
every family satisfying the book's stage equations.
**Proof:** Transfer the constructed stages' least-entry theorem through
stage-family uniqueness. **Formalization:** Confirms the least-stage
description independently of construction direction. -/
theorem IsRankStageFamily.rank_isLeast {E : V → V → Prop} {P x : V}
    {S : V → V} (hS : IsRankStageFamily E P S) (h : IsWellFoundedOn E P)
    (hx : x ∈ˢ P) :
    x ∈ˢ S (vsucc (value (wellFoundedRank E h) x)) ∧
      ∀ a, IsOrdinal a → x ∈ˢ S (vsucc a) → value (wellFoundedRank E h) x ⊆ˢ a := by
  constructor
  · rw [hS.eq_rankStage h (wellFoundedRank_ordinal E h hx).succ]
    exact (rankStage_first_entry E h hx).1
  · intro a ha hs
    rw [hS.eq_rankStage h ha.succ] at hs
    exact (mem_rankStage_succ_iff E h ha hx).mp hs

/-- **Source:** Jech, Chapter 2, identification of the stage-defined rank
in Theorem 2.27, p. 25. **Statement:** An ordinal chosen as an element's
least entry index equals its constructed rank.
**Proof:** The two leastness properties give opposite inclusions, so
extensionality identifies the ordinals.
**Formalization:** Completes the bridge from the book's rank definition
back to the previously constructed rank function. -/
theorem IsRankStageFamily.rank_eq_of_least_entry {E : V → V → Prop}
    {P x a : V} {S : V → V} (hS : IsRankStageFamily E P S)
    (h : IsWellFoundedOn E P) (hx : x ∈ˢ P) (ha : IsOrdinal a)
    (hentry : x ∈ˢ S (vsucc a))
    (hleast : ∀ b, IsOrdinal b → x ∈ˢ S (vsucc b) → a ⊆ˢ b) :
    value (wellFoundedRank E h) x = a := by
  have hrleast := hS.rank_isLeast h hx
  have hra := hrleast.2 a ha hentry
  have har := hleast _ (wellFoundedRank_ordinal E h hx) hrleast.1
  apply ext
  intro z
  exact ⟨hra z, har z⟩

end Jech.Chapter02
