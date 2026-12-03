import Jech.Chapter04.DenseOrders
import Jech.Chapter04.Rationals
import Jech.Chapter04.BackAndForth

/-!
# Completing a dense order by Dedekind cuts

## Theorem 4.4: filling the gaps

**Theorem statement.** Every nonempty dense linear order without endpoints
has a completion: a complete linear order without endpoints containing
a dense order-isomorphic copy of the original order. A separate relabelling
can make this a literal extension of the original carrier.

The construction first creates new objects, called **Dedekind cuts**.
In the source a cut is a pair $(A,B)$ of nonempty disjoint subsets of $P$
whose union is $P$, such that every member of $A$ is below every member
of $B$, and $A$ has no greatest member. The lower part says which old
points lie strictly before the proposed new point; the upper part says
which points lie at or after it.

We represent a cut by its lower part $A$. Its upper part is uniquely
$P\setminus A$, so this discards no information. The conditions become:
$A$ is a nonempty proper lower subset of $P$, and each member of $A$
has a larger member in $A$. The exact equivalence with the source pair
conditions is proved below. The set of lower cuts is obtained by
Separation inside $\mathcal P(P)$; all its elements remain ordinary
sets in the same universe.

Cuts compare by proper inclusion of their lower parts. The non-strict
comparison is simply inclusion. Although arbitrary subsets need not be
comparable by inclusion, lower cuts of a linear order are: if $x$ belongs
to one cut and not the other, every point of the other cut is below $x$,
so that entire cut lies inside the first.

<details class="proof" markdown="1">
<summary>Why the lower-set description is equivalent to a cut pair</summary>

Suppose $A$ is a lower cut. Its complement is nonempty because $A$ is
proper. If $a\in A$ and $b\in P\setminus A$, linearity forces $a<b$:
equality would put $b$ in $A$, and $b<a$ would do so by downward closure.
The no-greatest-member condition is already explicit.

Conversely, suppose $(A,B)$ satisfies the source conditions. The
partition condition gives $B=P\setminus A$. If $y\in A$ and $x<y$
is in $P$, then $x$ cannot be in $B$, since all members of $A$ precede
all members of $B$. Hence $x\in A$. Finally, in a linear order,
absence of a greatest member means that each member has a strictly
larger member. Thus the lower-part representation has precisely the
same cuts as the source pair representation.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, Dedekind cuts in Theorem 4.4, p.39.
**Definition:** A lower cut is a nonempty proper lower subset without a
greatest member. **Rationale:** The upper half is its complement in the
source carrier. **Formalization:** All members and bounds are internal sets. -/
structure IsDedekindCut (r : V → V → Prop) (P A : V) : Prop where
  /-- The cut is a subset of its original order. -/
  subset : A ⊆ˢ P
  /-- The lower part contains a point. -/
  inhabited : ∃ a, a ∈ˢ A
  /-- The upper part contains a point. -/
  excluded : ∃ b, b ∈ˢ P ∧ ¬ b ∈ˢ A
  /-- A point below a lower-part point is again in the lower part. -/
  downward : ∀ x, x ∈ˢ P → ∀ y, y ∈ˢ A → r x y → x ∈ˢ A
  /-- Every lower-part point has a larger lower-part point. -/
  rounded : ∀ x, x ∈ˢ A → ∃ y, y ∈ˢ A ∧ r x y

/-- **Source:** Jech, Chapter 4, original cut-pair conditions, p.39.
**Definition:** A cut pair partitions the source into nonempty lower and
upper parts, strictly separates them, and has no greatest lower member.
**Rationale:** This records the source's two-part presentation explicitly.
**Formalization:** The last condition uses its equivalent strict-witness form. -/
def IsDedekindCutPair (r : V → V → Prop) (P A B : V) : Prop :=
  A ⊆ˢ P ∧ B ⊆ˢ P ∧ (∃ a, a ∈ˢ A) ∧ (∃ b, b ∈ˢ B) ∧
    DisjointSets A B ∧ binUnion A B = P ∧
    (∀ a, a ∈ˢ A → ∀ b, b ∈ˢ B → r a b) ∧
    ∀ a, a ∈ˢ A → ∃ c, c ∈ˢ A ∧ r a c

/-- **Source:** Jech, Chapter 4, cut separation in Theorem 4.4, p.39.
**Statement:** Every member of a lower cut precedes every carrier point
outside that cut. **Proof:** The other trichotomy alternatives contradict
exclusion or downward closure.
**Formalization:** This supplies the cross-part condition of a source cut pair. -/
theorem IsDedekindCut.lt_excluded {r : V → V → Prop} {P A a b : V}
    (hP : IsLinearOrderOn r P) (hA : IsDedekindCut r P A)
    (ha : a ∈ˢ A) (hb : b ∈ˢ P) (hbn : ¬ b ∈ˢ A) : r a b := by
  rcases hP.trichotomy (hA.subset a ha) hb with h | he | h
  · exact h
  · exact False.elim (hbn (he ▸ ha))
  · exact False.elim (hbn (hA.downward b hb a ha h))

/-- **Source:** Jech, Chapter 4, lower-cut and cut-pair correspondence,
p.39. **Statement:** A lower cut and its complement satisfy all source
cut-pair conditions. **Proof:** Complement laws give the partition;
linearity and downward closure give strict separation.
**Formalization:** The upper part is an actual internal set difference. -/
theorem IsDedekindCut.toPair {r : V → V → Prop} {P A : V}
    (hP : IsLinearOrderOn r P) (hA : IsDedekindCut r P A) :
    IsDedekindCutPair r P A (diff P A) := by
  refine ⟨hA.subset, fun _ h => (mem_diff.mp h).1, hA.inhabited, ?_, ?_, ?_, ?_, hA.rounded⟩
  · obtain ⟨b, hb, hbn⟩ := hA.excluded
    exact ⟨b, mem_diff.mpr ⟨hb, hbn⟩⟩
  · intro x hx hxn
    exact (mem_diff.mp hxn).2 hx
  · apply ext
    intro x
    constructor
    · intro hx
      rcases mem_binUnion.mp hx with h | h
      · exact hA.subset x h
      · exact (mem_diff.mp h).1
    · intro hx
      classical
      by_cases hxA : x ∈ˢ A
      · exact mem_binUnion.mpr (Or.inl hxA)
      · exact mem_binUnion.mpr (Or.inr (mem_diff.mpr ⟨hx, hxA⟩))
  · intro a ha b hb
    exact hA.lt_excluded hP ha (mem_diff.mp hb).1 (mem_diff.mp hb).2

/-- **Source:** Jech, Chapter 4, exact source cut-pair correspondence, p.39.
**Statement:** A source cut pair is precisely a lower cut with its unique
complementary upper part. **Proof:** Partition and disjointness identify
the complement; cross-part comparison forces downward closure.
**Formalization:** Proves representation equivalence, not merely an informal identification. -/
theorem dedekindCutPair_iff {r : V → V → Prop} {P A B : V}
    (hP : IsLinearOrderOn r P) :
    IsDedekindCutPair r P A B ↔ IsDedekindCut r P A ∧ B = diff P A := by
  classical
  constructor
  · rintro ⟨hAP, hBP, hAi, hBi, hdis, hcover, hcross, hround⟩
    have hB : B = diff P A := by
      apply ext
      intro x
      constructor
      · intro hx
        exact mem_diff.mpr ⟨hBP x hx, fun hxA => hdis x hxA hx⟩
      · intro hx
        have h := hcover.symm ▸ (mem_diff.mp hx).1
        rcases mem_binUnion.mp h with hxA | hxB
        · exact False.elim ((mem_diff.mp hx).2 hxA)
        · exact hxB
    refine ⟨⟨hAP, hAi, ?_, ?_, hround⟩, hB⟩
    · obtain ⟨b, hb⟩ := hBi
      exact ⟨b, hBP b hb, fun h => hdis b h hb⟩
    · intro x hx y hy hxy
      by_cases hxA : x ∈ˢ A
      · exact hxA
      have hxB : x ∈ˢ B := hB.symm ▸ mem_diff.mpr ⟨hx, hxA⟩
      exact False.elim (hP.toIsStrictOrderOn.asymm hx (hAP y hy) hxy (hcross y hy x hxB))
  · rintro ⟨hA, rfl⟩
    exact hA.toPair hP

/-- **Source:** Jech, Chapter 4, completion carrier in Theorem 4.4, p.39.
**Definition:** The cut carrier consists of all lower cuts among the subsets
of the original carrier. **Rationale:** Power Set bounds the construction.
**Formalization:** Separation forms an actual internal set of cuts. -/
noncomputable def dedekindCuts (r : V → V → Prop) (P : V) : V :=
  sep (power P) (IsDedekindCut r P)

/-- **Source:** Jech, Chapter 4, completion carrier in Theorem 4.4, p.39.
**Statement:** Membership in the cut carrier is exactly the lower-cut
predicate. **Proof:** The predicate already supplies the subset condition
required for membership in the bounding power set.
**Formalization:** This is the exact construction specification. -/
theorem mem_dedekindCuts {r : V → V → Prop} {P A : V} :
    A ∈ˢ dedekindCuts r P ↔ IsDedekindCut r P A := by
  constructor
  · exact fun h => (mem_sep.mp h).2
  · exact fun h => mem_sep.mpr ⟨mem_power.mpr h.subset, h⟩

/-- **Source:** Jech, Chapter 4, strict cut order in Theorem 4.4, p.39.
**Definition:** One cut precedes another when its lower part is a proper
subset. **Rationale:** Inclusion records the position of the new points.
**Formalization:** The non-strict inclusion displayed in the source is
converted to the project's strict-order convention. -/
def CutLT (A B : V) : Prop := A ⊆ˢ B ∧ A ≠ B

private theorem subset_antisymmetric {A B : V} (hAB : A ⊆ˢ B) (hBA : B ⊆ˢ A) : A = B :=
  ext (fun x => ⟨hAB x, hBA x⟩)

private theorem witness_not_subset {A B : V} (h : ¬ A ⊆ˢ B) :
    ∃ x, x ∈ˢ A ∧ ¬ x ∈ˢ B := by
  classical
  apply Classical.byContradiction
  intro hn
  apply h
  intro x hx
  apply Classical.byContradiction
  intro hxn
  exact hn ⟨x, hx, hxn⟩

/-- **Source:** Jech, Chapter 4, non-strict cut comparison, p.39.
**Statement:** Equality or strict cut comparison is equivalent to inclusion.
**Proof:** Split inclusion according to whether the sets are equal.
**Formalization:** Matches the source's displayed non-strict ordering. -/
theorem cut_le_iff {A B : V} : (A = B ∨ CutLT A B) ↔ A ⊆ˢ B := by
  classical
  constructor
  · rintro (rfl | h)
    · exact Subset.refl _
    · exact h.1
  · intro h
    by_cases he : A = B
    · exact Or.inl he
    · exact Or.inr ⟨h, he⟩

/-- **Source:** Jech, Chapter 4, linearity of the completion, p.39.
**Statement:** Two lower cuts in a linear order are comparable by inclusion.
**Proof:** A point in one cut and outside the other lies above every point
of the latter, putting that entire cut inside the former.
**Formalization:** Uses source-order trichotomy only on actual carrier members. -/
theorem IsDedekindCut.subset_total {r : V → V → Prop} {P A B : V}
    (hP : IsLinearOrderOn r P) (hA : IsDedekindCut r P A)
    (hB : IsDedekindCut r P B) : A ⊆ˢ B ∨ B ⊆ˢ A := by
  classical
  by_cases hAB : A ⊆ˢ B
  · exact Or.inl hAB
  · obtain ⟨x, hx, hxn⟩ := witness_not_subset hAB
    refine Or.inr ?_
    intro y hy
    exact hA.downward y (hB.subset y hy) x hx
      (hB.lt_excluded hP hy (hA.subset x hx) hxn)

/-- **Source:** Jech, Chapter 4, completion order in Theorem 4.4, p.39.
**Statement:** Proper inclusion linearly orders the cut carrier.
**Proof:** Inclusion is transitive and antisymmetric; cuts are comparable
by inclusion. **Formalization:** Gives the project's strict linear-order laws. -/
theorem dedekindCuts_linearOrder {r : V → V → Prop} {P : V}
    (hP : IsLinearOrderOn r P) : IsLinearOrderOn CutLT (dedekindCuts r P) := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro A _ h
    exact h.2 rfl
  · intro A B C _ _ _ hAB hBC
    refine ⟨fun x hx => hBC.1 x (hAB.1 x hx), ?_⟩
    intro he
    exact hAB.2 (subset_antisymmetric hAB.1 (fun x hx => he.symm ▸ hBC.1 x hx))
  · intro A B hA hB
    by_cases he : A = B
    · exact Or.inr (Or.inl he)
    rcases (mem_dedekindCuts.mp hA).subset_total hP (mem_dedekindCuts.mp hB) with h | h
    · exact Or.inl ⟨h, he⟩
    · exact Or.inr (Or.inr ⟨h, Ne.symm he⟩)

/-!
## Suprema are unions of lower parts

Let $X$ be a nonempty family of cuts with an upper-bound cut $B$. The
union $U=\bigcup X$ is still nonempty and lower. It remains proper,
since it is contained in $B$ and every point excluded from $B$ is
excluded from $U$. It has no greatest point: any point in the union
already belongs to one constituent cut, where a larger point is available.
Thus $U$ is a cut.

Every constituent cut is included in $U$, and any cut bounding all the
constituents contains their union. Hence $U$ is the supremum. In the
source's two-part notation, its upper part is the intersection of the
upper parts, because complement turns a union into an intersection.

<details class="proof" markdown="1">
<summary>Proof of completeness</summary>

Choose one cut in $X$ and one of its lower points to prove that the union
is nonempty. Fix an upper-bound cut $B$; each member of $X$ is included
in it. A point outside $B$ therefore witnesses properness of the union.
Downward closure and absence of a greatest member are inherited from
whichever cut contains the point under consideration. Inclusion then
proves both upper-bound and leastness assertions directly.

</details>
-/

/-- **Source:** Jech, Chapter 4, supremum construction in Theorem 4.4, p.39.
**Statement:** A nonempty family of cuts bounded by a cut has a cut as its
union. **Proof:** Inherit lower closure and rounding from a member cut,
inhabitedness from a chosen constituent, and properness from the upper bound.
**Formalization:** The supremum candidate is the internal Union operation. -/
theorem dedekindCut_union {r : V → V → Prop} {P X B : V}
    (hX : X ⊆ˢ dedekindCuts r P) (hne : ∃ A, A ∈ˢ X)
    (hB : IsUpperBoundOf CutLT (dedekindCuts r P) X B) :
    IsDedekindCut r P (sUnion X) := by
  have hBX := mem_dedekindCuts.mp hB.1
  have hsub : sUnion X ⊆ˢ B := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    exact cut_le_iff.mp (hB.2 A hA) x hxA
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => hBX.subset x (hsub x hx)
  · obtain ⟨A, hA⟩ := hne
    obtain ⟨x, hx⟩ := (mem_dedekindCuts.mp (hX A hA)).inhabited
    exact ⟨x, mem_sUnion.mpr ⟨A, hA, hx⟩⟩
  · obtain ⟨b, hb, hbn⟩ := hBX.excluded
    exact ⟨b, hb, fun h => hbn (hsub b h)⟩
  · intro x hx y hy hxy
    obtain ⟨A, hA, hyA⟩ := mem_sUnion.mp hy
    exact mem_sUnion.mpr ⟨A, hA, (mem_dedekindCuts.mp (hX A hA)).downward x hx y hyA hxy⟩
  · intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    obtain ⟨y, hy, hxy⟩ := (mem_dedekindCuts.mp (hX A hA)).rounded x hxA
    exact ⟨y, mem_sUnion.mpr ⟨A, hA, hy⟩, hxy⟩

/-- **Source:** Jech, Chapter 4, supremum formula in Theorem 4.4, p.39.
**Statement:** The union of a nonempty bounded family of cuts is its
supremum. **Proof:** Union contains every constituent and is included
in every common upper bound.
**Formalization:** Gives the exact source supremum, not merely existence. -/
theorem dedekindCuts_union_supremum {r : V → V → Prop} {P X B : V}
    (hX : X ⊆ˢ dedekindCuts r P) (hne : ∃ A, A ∈ˢ X)
    (hB : IsUpperBoundOf CutLT (dedekindCuts r P) X B) :
    IsSupremumOf CutLT (dedekindCuts r P) X (sUnion X) := by
  refine ⟨⟨mem_dedekindCuts.mpr (dedekindCut_union hX hne hB), ?_⟩, ?_⟩
  · intro A hA
    exact cut_le_iff.mpr (fun x hx => mem_sUnion.mpr ⟨A, hA, hx⟩)
  · intro C hC
    apply cut_le_iff.mpr
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    exact cut_le_iff.mp (hC.2 A hA) x hxA

/-- **Source:** Jech, Chapter 4, completeness in Theorem 4.4, p.39.
**Statement:** The cut carrier of a linear order is complete.
**Proof:** Its linear order was proved above, and unions give suprema of
all nonempty bounded cut families.
**Formalization:** The dense and no-endpoint source hypotheses are needed
for the later principal embedding, not for this union argument. -/
theorem dedekindCuts_complete {r : V → V → Prop} {P : V}
    (hP : IsLinearOrderOn r P) : IsCompleteOrderOn CutLT (dedekindCuts r P) := by
  refine ⟨dedekindCuts_linearOrder hP, ?_⟩
  intro X hX hne hb
  obtain ⟨B, hB⟩ := hb
  exact ⟨sUnion X, dedekindCuts_union_supremum hX hne hB⟩

/-!
## Principal cuts embed the original order

For $p\in P$, its **principal cut** is
$A_p=\{x\in P:x<p\}$. A point below $p$ makes this set nonempty;
$p$ itself is excluded. Density ensures that no lower point is the
last one. Hence every original point determines a cut.

If $p<q$, then $A_p$ is properly included in $A_q$: all predecessors
of $p$ precede $q$, while $p$ itself belongs to $A_q$ but not $A_p$.
The converse follows from trichotomy. Thus the principal-cut graph is
an internal order embedding, and an isomorphism onto its image.

The image is dense among all cuts. If $A\subsetneq B$, choose
$b\in B\setminus A$ and then $c\in B$ with $b<c$. Every member of
$A$ is below $b$, so $A\subsetneq A_c$; downward closure gives
$A_c\subsetneq B$. This finds an original point strictly between the
two proposed completed points.

<details class="proof" markdown="1">
<summary>Proof that the completion has no endpoints</summary>

For a cut $A$, choose $a\in A$. Its principal cut is contained in
$A$, and the containment is proper because $a$ belongs only to $A$.
This gives a completed point below $A$.

Choose $b\in P\setminus A$ and a source point $c>b$. Every point of
$A$ is below $b<c$, so $A\subseteq A_c$. The inclusion is proper
because $b\in A_c\setminus A$. This gives a completed point above
$A$. Both arguments use points from the original source order and
therefore apply uniformly to every new cut.

</details>
-/

/-- **Source:** Jech, Chapter 4, principal cuts in Theorem 4.4, p.39.
**Definition:** The principal cut at a point consists of its strict
predecessors in the source carrier.
**Rationale:** It represents the original point in the completion.
**Formalization:** Reuses the internal initial-segment construction. -/
noncomputable def principalCut (r : V → V → Prop) (P p : V) : V :=
  initialSegment r P p

/-- **Source:** Jech, Chapter 4, principal-cut formula, p.39.
**Statement:** Principal-cut membership is exactly source membership
and strict comparison to the defining point.
**Proof:** Apply the initial-segment membership law.
**Formalization:** The defining point is excluded by strictness. -/
theorem mem_principalCut {r : V → V → Prop} {P p x : V} :
    x ∈ˢ principalCut r P p ↔ x ∈ˢ P ∧ r x p := mem_initialSegment

/-- **Source:** Jech, Chapter 4, validity of principal cuts, p.39.
**Statement:** Every source point in a dense order without endpoints has
a valid principal Dedekind cut.
**Proof:** A smaller point witnesses inhabitedness, the point itself is
excluded, transitivity gives downward closure, and density gives rounding.
**Formalization:** All required source hypotheses are explicit. -/
theorem principalCut_isCut {r : V → V → Prop} {P p : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P) (hp : p ∈ˢ P) :
    IsDedekindCut r P (principalCut r P p) := by
  refine ⟨fun _ h => (mem_principalCut.mp h).1, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha, hap⟩ := hno.below p hp
    exact ⟨a, mem_principalCut.mpr ⟨ha, hap⟩⟩
  · exact ⟨p, hp, fun h => hP.irrefl hp (mem_principalCut.mp h).2⟩
  · intro x hx y hy hxy
    have hy' := mem_principalCut.mp hy
    exact mem_principalCut.mpr ⟨hx, hP.trans hx hy'.1 hp hxy hy'.2⟩
  · intro x hx
    have hx' := mem_principalCut.mp hx
    obtain ⟨y, hy, hxy, hyp⟩ := hP.between hx'.1 hp hx'.2
    exact ⟨y, mem_principalCut.mpr ⟨hy, hyp⟩, hxy⟩

/-- **Source:** Jech, Chapter 4, order preservation of principal cuts, p.39.
**Statement:** Source points compare exactly as their principal lower sets
do by proper inclusion.
**Proof:** Forward inclusion uses transitivity and the first point witnesses
properness; reversed comparison contradicts the second point's self-exclusion.
**Formalization:** This equivalence needs linearity but not completeness. -/
theorem principalCut_order_iff {r : V → V → Prop} {P p q : V}
    (hP : IsLinearOrderOn r P) (hp : p ∈ˢ P) (hq : q ∈ˢ P) :
    r p q ↔ CutLT (principalCut r P p) (principalCut r P q) := by
  constructor
  · intro hpq
    refine ⟨?_, ?_⟩
    · intro x hx
      have hx' := mem_principalCut.mp hx
      exact mem_principalCut.mpr ⟨hx'.1, hP.trans hx'.1 hp hq hx'.2 hpq⟩
    · intro he
      have h : p ∈ˢ principalCut r P p := he.symm ▸ mem_principalCut.mpr ⟨hp, hpq⟩
      exact hP.irrefl hp (mem_principalCut.mp h).2
  · intro h
    rcases hP.trichotomy hp hq with hpq | he | hqp
    · exact hpq
    · subst q
      exact False.elim (h.2 rfl)
    · have hqq := h.1 q (mem_principalCut.mpr ⟨hq, hqp⟩)
      exact False.elim (hP.irrefl hq (mem_principalCut.mp hqq).2)

/-- **Source:** Jech, Chapter 4, distinct principal cuts, p.39.
**Statement:** Equal principal cuts of source points have equal defining
points. **Proof:** Either strict comparison gives a proper inclusion,
contradicting equality.
**Formalization:** Injectivity is restricted to the actual source carrier. -/
theorem principalCut_injective {r : V → V → Prop} {P p q : V}
    (hP : IsLinearOrderOn r P) (hp : p ∈ˢ P) (hq : q ∈ˢ P)
    (he : principalCut r P p = principalCut r P q) : p = q := by
  rcases hP.trichotomy hp hq with h | h | h
  · exact False.elim (((principalCut_order_iff hP hp hq).mp h).2 he)
  · exact h
  · exact False.elim (((principalCut_order_iff hP hq hp).mp h).2 he.symm)

/-- **Source:** Jech, Chapter 4, principal embedding in Theorem 4.4, p.39.
**Definition:** The principal embedding is the graph of the principal-cut
assignment on the source carrier.
**Rationale:** It realizes the original order as an internal copy in the cuts.
**Formalization:** Replacement constructs the complete function graph. -/
noncomputable def principalCutMap (r : V → V → Prop) (P : V) : V :=
  graph P (principalCut r P)

/-- **Source:** Jech, Chapter 4, principal embedding in Theorem 4.4, p.39.
**Statement:** The principal-cut graph is an internal order embedding into
the cut completion.
**Proof:** Principal cuts are valid, injective, and preserve and reflect
strict comparison.
**Formalization:** Does not assert literal inclusion of the original carrier. -/
theorem principalCutMap_embedding {r : V → V → Prop} {P : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P) :
    IsOrderEmbeddingFrom r CutLT P (dedekindCuts r P) (principalCutMap r P) := by
  refine ⟨graph_isInjectionFrom (fun _ hp => mem_dedekindCuts.mpr (principalCut_isCut hP hno hp))
    (fun _ _ hp hq he => principalCut_injective hP.toIsLinearOrderOn hp hq he), ?_⟩
  intro p hp q hq
  change r p q ↔ CutLT (value (graph P (principalCut r P)) p)
    (value (graph P (principalCut r P)) q)
  rw [value_graph_on _ _ hp, value_graph_on _ _ hq]
  exact principalCut_order_iff hP.toIsLinearOrderOn hp hq

/-- **Source:** Jech, Chapter 4, dense principal-copy carrier, p.39.
**Definition:** The embedded source is the replacement image of the
principal-cut assignment.
**Rationale:** The source's symbols are initially represented by new cut sets.
**Formalization:** This image is distinguished from literal source membership. -/
noncomputable def principalCutImage (r : V → V → Prop) (P : V) : V :=
  image (principalCut r P) P

/-- **Source:** Jech, Chapter 4, principal-copy isomorphism, p.39.
**Statement:** The source order is internally isomorphic to its principal
cut image.
**Proof:** An embedding is an isomorphism onto its exact range, and the
range of this graph is the replacement image.
**Formalization:** Supplies the actual source-to-image isomorphism graph. -/
theorem principalCutMap_isomorphism {r : V → V → Prop} {P : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P) :
    IsOrderIsomorphism r CutLT P (principalCutImage r P) (principalCutMap r P) := by
  have h := (principalCutMap_embedding hP hno).toRange
  change IsOrderIsomorphism r CutLT P (ran (graph P (principalCut r P))) _ at h
  rw [ran_graph_eq_image] at h
  exact h

/-- **Source:** Jech, Chapter 4, density assertion in Theorem 4.4, p.39.
**Statement:** Principal cuts form a dense subset of the completion.
**Proof:** Between two properly nested cuts, move above a point in their
difference inside the larger cut and take that point's principal cut.
**Formalization:** The dense carrier is the proved source image. -/
theorem principalCutImage_dense {r : V → V → Prop} {P : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P) :
    IsDenseSubset CutLT (dedekindCuts r P) (principalCutImage r P) := by
  refine ⟨?_, ?_⟩
  · intro A hA
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hA
    exact mem_dedekindCuts.mpr (principalCut_isCut hP hno hp)
  · intro A hA B hB hAB
    have hAc := mem_dedekindCuts.mp hA
    have hBc := mem_dedekindCuts.mp hB
    have hn : ¬ B ⊆ˢ A := fun hBA => hAB.2 (subset_antisymmetric hAB.1 hBA)
    obtain ⟨b, hb, hbn⟩ := witness_not_subset hn
    obtain ⟨c, hc, hbc⟩ := hBc.rounded b hb
    have hbP := hBc.subset b hb
    have hcP := hBc.subset c hc
    refine ⟨principalCut r P c, mem_image.mpr ⟨c, hcP, rfl⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro a ha
      exact mem_principalCut.mpr ⟨hAc.subset a ha,
        hP.trans (hAc.subset a ha) hbP hcP (hAc.lt_excluded hP.toIsLinearOrderOn ha hbP hbn) hbc⟩
    · intro he
      exact hbn (he.symm ▸ mem_principalCut.mpr ⟨hbP, hbc⟩)
    · intro x hx
      have hx' := mem_principalCut.mp hx
      exact hBc.downward x hx'.1 c hc hx'.2
    · intro he
      have h : c ∈ˢ principalCut r P c := he.symm ▸ hc
      exact hP.irrefl hcP (mem_principalCut.mp h).2

/-- **Source:** Jech, Chapter 4, density of the completion, p.39.
**Statement:** The completed cut order is dense.
**Proof:** Its principal image is dense in the cut carrier.
**Formalization:** Uses the general dense-subset-to-dense-order implication. -/
theorem dedekindCuts_dense {r : V → V → Prop} {P : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P) :
    IsDenseOrderOn CutLT (dedekindCuts r P) :=
  (principalCutImage_dense hP hno).denseOrder (dedekindCuts_linearOrder hP.toIsLinearOrderOn)

/-- **Source:** Jech, Chapter 4, no endpoints in Theorem 4.4, p.39.
**Statement:** The completed cut order has no endpoints.
**Proof:** A point in a cut produces a strictly smaller principal cut;
a source point above an excluded point produces a strictly larger one.
**Formalization:** Uses only the original dense order and its endpoint witnesses. -/
theorem dedekindCuts_noEndpoints {r : V → V → Prop} {P : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P) :
    HasNoEndpoints CutLT (dedekindCuts r P) := by
  constructor
  · intro A hA
    have hAc := mem_dedekindCuts.mp hA
    obtain ⟨a, ha⟩ := hAc.inhabited
    have haP := hAc.subset a ha
    refine ⟨principalCut r P a, mem_dedekindCuts.mpr (principalCut_isCut hP hno haP), ?_, ?_⟩
    · intro x hx
      have hx' := mem_principalCut.mp hx
      exact hAc.downward x hx'.1 a ha hx'.2
    · intro he
      have h : a ∈ˢ principalCut r P a := he.symm ▸ ha
      exact hP.irrefl haP (mem_principalCut.mp h).2
  · intro A hA
    have hAc := mem_dedekindCuts.mp hA
    obtain ⟨b, hb, hbn⟩ := hAc.excluded
    obtain ⟨c, hc, hbc⟩ := hno.above b hb
    refine ⟨principalCut r P c, mem_dedekindCuts.mpr (principalCut_isCut hP hno hc), ?_, ?_⟩
    · intro a ha
      exact mem_principalCut.mpr ⟨hAc.subset a ha,
        hP.trans (hAc.subset a ha) hb hc (hAc.lt_excluded hP.toIsLinearOrderOn ha hb hbn) hbc⟩
    · intro he
      exact hbn (he.symm ▸ mem_principalCut.mpr ⟨hb, hbc⟩)

/-- **Source:** Jech, Chapter 4, Theorem 4.4, p.39, embedding formulation.
**Statement:** Every nonempty dense order without endpoints has an inhabited
complete order without endpoints containing a dense isomorphic image.
**Proof:** Use the cut carrier, its inclusion order, and the principal-cut graph.
**Formalization:** This is the exact conclusion of the source's cut construction;
a literal-extension presentation requires the separate relabelling step. -/
theorem dedekind_completion_embedding {r : V → V → Prop} {P : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P) (hne : ∃ p, p ∈ˢ P) :
    ∃ C, ∃ s : V → V → Prop, ∃ f,
      (∃ c, c ∈ˢ C) ∧ IsCompleteOrderOn s C ∧ HasNoEndpoints s C ∧
      IsOrderEmbeddingFrom r s P C f ∧ IsDenseSubset s C (ran f) := by
  refine ⟨dedekindCuts r P, CutLT, principalCutMap r P, ?_,
    dedekindCuts_complete hP.toIsLinearOrderOn, dedekindCuts_noEndpoints hP hno,
    principalCutMap_embedding hP hno, ?_⟩
  · obtain ⟨p, hp⟩ := hne
    exact ⟨principalCut r P p, mem_dedekindCuts.mpr (principalCut_isCut hP hno hp)⟩
  · change IsDenseSubset CutLT (dedekindCuts r P) (ran (graph P (principalCut r P)))
    rw [ran_graph_eq_image]
    exact principalCutImage_dense hP hno

/-!
## A complete order is recovered from any dense suborder

Let $D$ be dense in a complete order $C$ without endpoints. Send
$x\in C$ to $\{d\in D:d<x\}$. This is a cut in the inherited order
on $D$, and different points give different cuts. Conversely, any cut
$A$ in $D$ is nonempty and bounded above in $C$, so it has a supremum
$x$. The no-greatest-point condition ensures that every member of $A$
is strictly below $x$. If a point of $D$ below $x$ were outside $A$,
it would itself be an upper bound of $A$, contradicting leastness of
$x$. Thus $A$ is exactly the dense lower section of $x$.

<details class="proof" markdown="1">
<summary>Proof that the dense-section map is an isomorphism</summary>

Points of $D$ below and above $x$ make its section nonempty and proper.
Transitivity makes it lower, and density supplies a later point of $D$
inside every strict interval ending at $x$. If $x<y$, density supplies
a point in the section of $y$ but not that of $x$, so the sections are
properly nested. The supremum argument in the preceding paragraph proves
surjectivity onto all cuts. An increasing surjection from a linear order
to a strict order is an order isomorphism.

</details>
-/

/-- **Source:** Jech, Chapter 4, completion uniqueness in Theorem 4.3(ii),
p.38. **Statement:** Every dense lower section in an order without endpoints
is a cut in the dense suborder.
**Proof:** Use dense points below and above, transitivity, and density between
a predecessor and the endpoint.
**Formalization:** The cut's carrier is the actual specified dense subset. -/
theorem denseLowerSection_isCut {r : V → V → Prop} {C D x : V}
    (hC : IsLinearOrderOn r C) (hno : HasNoEndpoints r C)
    (hD : IsDenseSubset r C D) (hx : x ∈ˢ C) :
    IsDedekindCut r D (denseLowerSection r D x) := by
  refine ⟨fun _ h => (mem_denseLowerSection.mp h).1, ?_, ?_, ?_, ?_⟩
  · obtain ⟨d, hd, hdx⟩ := hD.below hno hx
    exact ⟨d, mem_denseLowerSection.mpr ⟨hd, hdx⟩⟩
  · obtain ⟨d, hd, hxd⟩ := hD.above hno hx
    exact ⟨d, hd, fun h => hC.toIsStrictOrderOn.asymm hx (hD.1 d hd)
      hxd (mem_denseLowerSection.mp h).2⟩
  · intro a ha b hb hab
    have hb' := mem_denseLowerSection.mp hb
    exact mem_denseLowerSection.mpr ⟨ha, hC.trans (hD.1 a ha) (hD.1 b hb'.1) hx hab hb'.2⟩
  · intro a ha
    have ha' := mem_denseLowerSection.mp ha
    obtain ⟨d, hd, had, hdx⟩ := hD.2 a (hD.1 a ha'.1) x hx ha'.2
    exact ⟨d, mem_denseLowerSection.mpr ⟨hd, hdx⟩, had⟩

private theorem denseLowerSection_strict {r : V → V → Prop} {C D x y : V}
    (hC : IsLinearOrderOn r C) (hD : IsDenseSubset r C D)
    (hx : x ∈ˢ C) (hy : y ∈ˢ C) (hxy : r x y) :
    CutLT (denseLowerSection r D x) (denseLowerSection r D y) := by
  refine ⟨?_, ?_⟩
  · intro d hd
    have hd' := mem_denseLowerSection.mp hd
    exact mem_denseLowerSection.mpr ⟨hd'.1, hC.trans (hD.1 d hd'.1) hx hy hd'.2 hxy⟩
  · intro he
    obtain ⟨d, hd, hxd, hdy⟩ := hD.2 x hx y hy hxy
    have h : d ∈ˢ denseLowerSection r D x := he.symm ▸ mem_denseLowerSection.mpr ⟨hd, hdy⟩
    exact hC.toIsStrictOrderOn.asymm hx (hD.1 d hd) hxd (mem_denseLowerSection.mp h).2

/-- **Source:** Jech, Chapter 4, completion uniqueness in Theorem 4.3(ii),
p.38. **Statement:** Every cut of a dense suborder is the strict lower
section of some point of the complete ambient order.
**Proof:** Take its ambient supremum; rounding gives strict lower membership,
and an excluded predecessor would be a smaller upper bound.
**Formalization:** Completeness is invoked only for the actual bounded cut set. -/
theorem denseLowerSection_surjective {r : V → V → Prop} {C D A : V}
    (hC : IsCompleteOrderOn r C) (hD : IsDenseSubset r C D)
    (hA : IsDedekindCut r D A) :
    ∃ x, x ∈ˢ C ∧ denseLowerSection r D x = A := by
  have hAC : A ⊆ˢ C := fun a ha => hD.1 a (hA.subset a ha)
  obtain ⟨b, hb, hbn⟩ := hA.excluded
  have hbound : IsUpperBoundOf r C A b :=
    ⟨hD.1 b hb, fun a ha => Or.inr (hA.lt_excluded (hC.toIsLinearOrderOn.mono hD.1) ha hb hbn)⟩
  obtain ⟨x, hx⟩ := hC.supremum A hAC hA.inhabited ⟨b, hbound⟩
  refine ⟨x, hx.1.1, ?_⟩
  apply ext
  intro d
  constructor
  · intro hd
    have hd' := mem_denseLowerSection.mp hd
    classical
    by_cases hdA : d ∈ˢ A
    · exact hdA
    have hdb : IsUpperBoundOf r C A d := ⟨hD.1 d hd'.1,
      fun a ha => Or.inr (hA.lt_excluded (hC.toIsLinearOrderOn.mono hD.1) ha hd'.1 hdA)⟩
    rcases hx.2 d hdb with he | hxd
    · subst x
      exact False.elim (hC.irrefl hx.1.1 hd'.2)
    · exact False.elim (hC.toIsStrictOrderOn.asymm (hD.1 d hd'.1) hx.1.1 hd'.2 hxd)
  · intro hd
    obtain ⟨e, he, hde⟩ := hA.rounded d hd
    refine mem_denseLowerSection.mpr ⟨hA.subset d hd, ?_⟩
    rcases hx.1.2 e he with heq | hex
    · exact heq ▸ hde
    · exact hC.trans (hAC d hd) (hAC e he) hx.1.1 hde hex

/-- **Source:** Jech, Chapter 4, dense-section isomorphism used in
Theorem 4.3(ii), p.38.
**Definition:** The dense-cut map sends each ambient point to its strict
section in the chosen dense subset.
**Rationale:** A complete order is represented faithfully by these cuts.
**Formalization:** This is an internal graph on the ambient carrier. -/
noncomputable def denseCutMap (r : V → V → Prop) (C D : V) : V :=
  graph C (denseLowerSection r D)

/-- **Source:** Jech, Chapter 4, completion uniqueness in Theorem 4.3(ii),
p.38. **Statement:** A complete order without endpoints is isomorphic to
the cuts of any dense suborder.
**Proof:** Its dense lower sections are cuts, strictly preserve comparison,
and cover all cuts by the supremum theorem.
**Formalization:** This uses the corrected explicit no-endpoint hypothesis. -/
theorem denseCutMap_isomorphism {r : V → V → Prop} {C D : V}
    (hC : IsCompleteOrderOn r C) (hno : HasNoEndpoints r C)
    (hD : IsDenseSubset r C D) :
    IsOrderIsomorphism r CutLT C (dedekindCuts r D) (denseCutMap r C D) := by
  apply graph_isomorphism_of_increasing_surjective hC.toIsLinearOrderOn
    (dedekindCuts_linearOrder (hC.toIsLinearOrderOn.mono hD.1)).toIsStrictOrderOn
    (denseLowerSection r D)
  · exact fun _ hx => mem_dedekindCuts.mpr (denseLowerSection_isCut hC.toIsLinearOrderOn hno hD hx)
  · exact fun _ hx _ hy hxy => denseLowerSection_strict hC.toIsLinearOrderOn hD hx hy hxy
  · intro A hA
    exact denseLowerSection_surjective hC hD (mem_dedekindCuts.mp hA)

private theorem image_cancel_on (F G : V → V) {A : V}
    (h : ∀ a, a ∈ˢ A → G (F a) = a) : image G (image F A) = A := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    rwa [h a ha]
  · intro hx
    exact mem_image.mpr ⟨F x, mem_image.mpr ⟨x, hx, rfl⟩, (h x hx).symm⟩

/-- **Source:** Jech, Chapter 4, extending a dense-suborder isomorphism,
Theorem 4.3(ii), p.38. **Statement:** The image of a cut under an order
isomorphism is a cut in the target order.
**Proof:** Transport inhabitedness, excluded points, lower closure, and
rounding using the isomorphism and its inverse.
**Formalization:** The transported cut is an internal replacement image. -/
theorem orderIsomorphism_image_cut {r s : V → V → Prop} {P Q f A : V}
    (hf : IsOrderIsomorphism r s P Q f) (hA : IsDedekindCut r P A) :
    IsDedekindCut s Q (image (value f) A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    exact function_value_mem hf.1.1 (hA.subset a ha)
  · obtain ⟨a, ha⟩ := hA.inhabited
    exact ⟨_, mem_image.mpr ⟨a, ha, rfl⟩⟩
  · obtain ⟨b, hb, hbn⟩ := hA.excluded
    refine ⟨value f b, function_value_mem hf.1.1 hb, ?_⟩
    intro h
    obtain ⟨a, ha, he⟩ := mem_image.mp h
    have he' := bijection_value_injective hf.1 hb (hA.subset a ha) he
    exact hbn (he'.symm ▸ ha)
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    have hxi := function_value_mem hf.inverse.1.1 hx
    have hia : r (value (Jech.Chapter01.inverse f) x) a := by
      apply (hf.2 _ hxi a (hA.subset a ha)).mpr
      rwa [bijection_value_inverse hf.1 hx]
    exact mem_image.mpr ⟨_, hA.downward _ hxi a ha hia,
      (bijection_value_inverse hf.1 hx).symm⟩
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    obtain ⟨b, hb, hab⟩ := hA.rounded a ha
    exact ⟨value f b, mem_image.mpr ⟨b, hb, rfl⟩,
      (hf.2 a (hA.subset a ha) b (hA.subset b hb)).mp hab⟩

/-- **Source:** Jech, Chapter 4, cut transport in Theorem 4.3(ii), p.38.
**Definition:** The cut-transport graph sends each source cut to its image
under the given dense-suborder isomorphism.
**Rationale:** An isomorphism identifies exactly which old points lie
below a proposed completed point.
**Formalization:** Replacement is bounded by the source cut carrier. -/
noncomputable def cutTransportMap (r : V → V → Prop) (P f : V) : V :=
  graph (dedekindCuts r P) (image (value f))

/-- **Source:** Jech, Chapter 4, cut transport in Theorem 4.3(ii), p.38.
**Statement:** An order isomorphism induces an internal isomorphism between
the corresponding cut completions.
**Proof:** Images preserve proper inclusion; inverse images recover every
cut and give both inverse identities.
**Formalization:** The displayed cut-transport graph is the actual witness. -/
theorem cutTransportMap_isomorphism {r s : V → V → Prop} {P Q f : V}
    (hP : IsLinearOrderOn r P) (hf : IsOrderIsomorphism r s P Q f) :
    IsOrderIsomorphism CutLT CutLT (dedekindCuts r P) (dedekindCuts s Q)
      (cutTransportMap r P f) := by
  have hQ := hf.linearOrder_target hP
  apply graph_isomorphism_of_increasing_surjective (dedekindCuts_linearOrder hP)
    (dedekindCuts_linearOrder hQ).toIsStrictOrderOn (image (value f))
  · exact fun _ hA => mem_dedekindCuts.mpr (orderIsomorphism_image_cut hf (mem_dedekindCuts.mp hA))
  · intro A hA B hB hAB
    refine ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨a, hAB.1 a ha, rfl⟩
    · intro he
      have he' := congrArg (image (value (Jech.Chapter01.inverse f))) he
      rw [image_cancel_on (value f) (value (Jech.Chapter01.inverse f))
        (fun a ha => bijection_inverse_value hf.1 ((mem_dedekindCuts.mp hA).subset a ha)),
        image_cancel_on (value f) (value (Jech.Chapter01.inverse f))
          (fun b hb => bijection_inverse_value hf.1 ((mem_dedekindCuts.mp hB).subset b hb))] at he'
      exact hAB.2 he'
  · intro B hB
    refine ⟨image (value (Jech.Chapter01.inverse f)) B,
      mem_dedekindCuts.mpr (orderIsomorphism_image_cut hf.inverse (mem_dedekindCuts.mp hB)), ?_⟩
    exact image_cancel_on (value (Jech.Chapter01.inverse f)) (value f)
      (fun b hb => bijection_value_inverse hf.1 ((mem_dedekindCuts.mp hB).subset b hb))

/-- **Source:** Jech, Chapter 4, agreement of a completion extension with
its original map, Theorem 4.3(ii), p.38.
**Statement:** Transporting a principal cut gives the principal cut at
the mapped point. **Proof:** Use comparison preservation in one direction
and the inverse map in the other.
**Formalization:** This exact set identity supplies the extension equation. -/
theorem orderIsomorphism_image_principalCut {r s : V → V → Prop} {P Q f p : V}
    (hf : IsOrderIsomorphism r s P Q f) (hp : p ∈ˢ P) :
    image (value f) (principalCut r P p) = principalCut s Q (value f p) := by
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hx' := mem_principalCut.mp hx
    exact mem_principalCut.mpr ⟨function_value_mem hf.1.1 hx'.1,
      (hf.2 x hx'.1 p hp).mp hx'.2⟩
  · intro hy
    have hy' := mem_principalCut.mp hy
    have hxi := function_value_mem hf.inverse.1.1 hy'.1
    refine mem_image.mpr ⟨_, mem_principalCut.mpr ⟨hxi, ?_⟩,
      (bijection_value_inverse hf.1 hy'.1).symm⟩
    apply (hf.2 _ hxi p hp).mpr
    rw [bijection_value_inverse hf.1 hy'.1]
    exact hy'.2

/-!
## Theorem 4.3(ii): extending an isomorphism of dense suborders

**Corrected theorem statement.** Let $C$ and $C'$ be complete linear
orders without endpoints, with dense subsets $D$ and $D'$. Every
isomorphism $f:D\to D'$ extends uniquely to an isomorphism
$f^*:C\to C'$.

Represent both complete orders as cuts of their dense suborders. Map a
cut in $D$ to its image under $f$, then use the inverse cut representation
in $C'$. All three maps are internal isomorphism graphs, so their
composition supplies the promised extension. Principal sections show
that it agrees with $f$ on every point of $D$.

<details class="proof" markdown="1">
<summary>Proof of uniqueness</summary>

Suppose two extensions give different images of a point $x$. Put a
point $d'$ of the target dense subset strictly between the two images,
and write $d'=f(d)$. Both extensions agree on $d$. The first comparison
then implies $x<d$, while the second implies $d<x$. This contradiction
shows pointwise equality. The two internal graphs have the same domain,
so pointwise equality gives equality of the graphs.

</details>
-/

/-- **Source:** Jech, Chapter 4, Theorem 4.3(ii), p.38.
**Definition:** The completion extension passes to dense cuts, transports
them by the dense-suborder isomorphism, and returns through the inverse
target cut representation.
**Rationale:** All three maps have proved exact mathematical meanings.
**Formalization:** The result is a composition of actual internal graphs. -/
noncomputable def completionExtension (r s : V → V → Prop) (C D C' D' f : V) : V :=
  compose (Jech.Chapter01.inverse (denseCutMap s C' D'))
    (compose (cutTransportMap r D f) (denseCutMap r C D))

/-- **Source:** Jech, Chapter 4, Theorem 4.3(ii), p.38.
**Statement:** The constructed completion extension is an isomorphism
between the complete ambient orders.
**Proof:** Compose the two dense-cut representations and the intervening
cut-transport isomorphism.
**Formalization:** Both complete orders explicitly have no endpoints. -/
theorem completionExtension_isomorphism {r s : V → V → Prop} {C D C' D' f : V}
    (hC : IsCompleteOrderOn r C) (hno : HasNoEndpoints r C) (hD : IsDenseSubset r C D)
    (hC' : IsCompleteOrderOn s C') (hno' : HasNoEndpoints s C') (hD' : IsDenseSubset s C' D')
    (hf : IsOrderIsomorphism r s D D' f) :
    IsOrderIsomorphism r s C C' (completionExtension r s C D C' D' f) :=
  (denseCutMap_isomorphism hC' hno' hD').inverse.compose
    ((cutTransportMap_isomorphism (hC.toIsLinearOrderOn.mono hD.1) hf).compose
      (denseCutMap_isomorphism hC hno hD))

/-- **Source:** Jech, Chapter 4, extension equation in Theorem 4.3(ii), p.38.
**Statement:** The completion extension agrees with the given isomorphism
at every point of its dense source suborder.
**Proof:** A dense point gives a principal cut, which transports to the
principal cut of its image; the inverse target representation recovers that image.
**Formalization:** Records equality of internal function values. -/
theorem completionExtension_agrees {r s : V → V → Prop} {C D C' D' f p : V}
    (hC : IsCompleteOrderOn r C) (hno : HasNoEndpoints r C) (hD : IsDenseSubset r C D)
    (hC' : IsCompleteOrderOn s C') (hno' : HasNoEndpoints s C') (hD' : IsDenseSubset s C' D')
    (hf : IsOrderIsomorphism r s D D' f) (hp : p ∈ˢ D) :
    value (completionExtension r s C D C' D' f) p = value f p := by
  have hM := denseCutMap_isomorphism hC hno hD
  have hN := denseCutMap_isomorphism hC' hno' hD'
  have hT := cutTransportMap_isomorphism (hC.toIsLinearOrderOn.mono hD.1) hf
  have hpC := hD.1 p hp
  have hfp := function_value_mem hf.1.1 hp
  have hfpC := hD'.1 _ hfp
  have hpCut : principalCut r D p ∈ˢ dedekindCuts r D :=
    mem_dedekindCuts.mpr (denseLowerSection_isCut hC.toIsLinearOrderOn hno hD hpC)
  unfold completionExtension
  rw [value_compose_from hN.inverse.1.1 (hT.compose hM).1.1 hpC,
    value_compose_from hT.1.1 hM.1.1 hpC]
  change value (Jech.Chapter01.inverse (denseCutMap s C' D'))
    (value (cutTransportMap r D f) (value (graph C (denseLowerSection r D)) p)) = value f p
  rw [value_graph_on _ _ hpC]
  change value (Jech.Chapter01.inverse (denseCutMap s C' D'))
    (value (graph (dedekindCuts r D) (image (value f))) (principalCut r D p)) = value f p
  rw [value_graph_on _ _ hpCut, orderIsomorphism_image_principalCut hf hp]
  have he : value (denseCutMap s C' D') (value f p) = principalCut s D' (value f p) :=
    value_graph_on _ _ hfpC
  rw [← he]
  exact bijection_inverse_value hN.1 hfpC

/-- **Source:** Jech, Chapter 4, uniqueness in Theorem 4.3(ii), p.38.
**Statement:** Two ambient order isomorphisms agreeing with the same dense
suborder isomorphism are equal as internal graphs.
**Proof:** A dense point between two distinct proposed images reflects
back to opposite comparisons in the source.
**Formalization:** Graph extensionality uses the common exact domain. -/
theorem dense_extension_unique {r s : V → V → Prop} {C D C' D' f g h : V}
    (hC : IsLinearOrderOn r C) (hC' : IsLinearOrderOn s C')
    (hD : IsDenseSubset r C D) (hD' : IsDenseSubset s C' D')
    (hf : IsOrderIsomorphism r s D D' f)
    (hg : IsOrderIsomorphism r s C C' g) (hh : IsOrderIsomorphism r s C C' h)
    (hag : ∀ p, p ∈ˢ D → value g p = value f p)
    (hah : ∀ p, p ∈ˢ D → value h p = value f p) : g = h := by
  have hnot : ∀ g h : V, IsOrderIsomorphism r s C C' g →
      IsOrderIsomorphism r s C C' h →
      (∀ p, p ∈ˢ D → value g p = value f p) →
      (∀ p, p ∈ˢ D → value h p = value f p) →
      ∀ x, x ∈ˢ C → ¬ s (value g x) (value h x) := by
    intro g h hg hh hag hah x hx hlt
    obtain ⟨q, hq, hgq, hqh⟩ := hD'.2 _ (function_value_mem hg.1.1 hx)
      _ (function_value_mem hh.1.1 hx) hlt
    let p := value (Jech.Chapter01.inverse f) q
    have hp : p ∈ˢ D := function_value_mem hf.inverse.1.1 hq
    have he : value f p = q := bijection_value_inverse hf.1 hq
    have hge : value g p = q := (hag p hp).trans he
    have hhe : value h p = q := (hah p hp).trans he
    have hxp : r x p := (hg.2 x hx p (hD.1 p hp)).mpr (hge.symm ▸ hgq)
    have hpx : r p x := (hh.2 p (hD.1 p hp) x hx).mpr (hhe.symm ▸ hqh)
    exact hC.toIsStrictOrderOn.asymm hx (hD.1 p hp) hxp hpx
  apply function_ext hg.1.1.1 hh.1.1.1 (hg.1.1.2.1.trans hh.1.1.2.1.symm)
  intro x hx
  have hxC : x ∈ˢ C := hg.1.1.2.1 ▸ hx
  rcases hC'.trichotomy (function_value_mem hg.1.1 hxC)
    (function_value_mem hh.1.1 hxC) with hlt | he | hlt
  · exact False.elim (hnot g h hg hh hag hah x hxC hlt)
  · exact he
  · exact False.elim (hnot h g hh hg hah hag x hxC hlt)

/-- **Source:** Jech, Chapter 4, Theorem 4.3(ii), p.38, full extension theorem.
**Statement:** A dense-suborder isomorphism between complete orders without
endpoints extends to exactly one ambient internal order isomorphism.
**Proof:** The constructed graph is an extension; dense separation proves
its uniqueness.
**Formalization:** The corrected no-endpoint premises and dense carriers
are explicit, with no reliance on literal identification of their elements. -/
theorem dense_isomorphism_extension_unique {r s : V → V → Prop} {C D C' D' f : V}
    (hC : IsCompleteOrderOn r C) (hno : HasNoEndpoints r C) (hD : IsDenseSubset r C D)
    (hC' : IsCompleteOrderOn s C') (hno' : HasNoEndpoints s C') (hD' : IsDenseSubset s C' D')
    (hf : IsOrderIsomorphism r s D D' f) :
    ∃ g, IsOrderIsomorphism r s C C' g ∧
      (∀ p, p ∈ˢ D → value g p = value f p) ∧
      ∀ h, IsOrderIsomorphism r s C C' h →
        (∀ p, p ∈ˢ D → value h p = value f p) → h = g := by
  let g := completionExtension r s C D C' D' f
  have hg : IsOrderIsomorphism r s C C' g := completionExtension_isomorphism hC hno hD hC' hno' hD' hf
  have hag : ∀ p, p ∈ˢ D → value g p = value f p :=
    fun _ hp => completionExtension_agrees hC hno hD hC' hno' hD' hf hp
  exact ⟨g, hg, hag, fun h hh hah =>
    dense_extension_unique hC.toIsLinearOrderOn hC'.toIsLinearOrderOn hD hD' hf hh hg hah hag⟩

/-!
## The real line as the completion of the rationals

Apply the construction to the internal rational carrier and its verified
dense linear order without endpoints. The resulting **real carrier** is
the set of rational lower cuts, and its strict order is proper inclusion.
It is nonempty, complete, dense, and without endpoints.

A rational number $q$ is represented by its principal rational cut
$\{p\in\mathbb Q:p<q\}$. The graph of this assignment is an
isomorphism from the rational carrier onto a countable dense subset of
the real carrier. We name that image separately: a rational code and its
principal-cut real representative are different sets. Every use of a
rational as a real is supported by this proved identification map.

<details class="proof" markdown="1">
<summary>Verification of the rational specialization</summary>

The rational bridge has already established the carrier's linearity,
intermediate rational points, points below and above, and countability.
These give precisely the hypotheses of the cut completion. Specialize
its completeness, density, endpoint, and principal-image theorems.
Countability of the principal image follows by composing the inverse
principal isomorphism with the existing rational counting bijection.

</details>
-/

/-- **Source:** Jech, Chapter 4, dense rational order used in Theorem 4.4,
pp.38–39. **Statement:** The internal rational order is dense.
**Proof:** Package its verified linear order and intermediate-rational theorem.
**Formalization:** Uses the actual rational set and its exact core-Rat bridge. -/
theorem rational_denseOrder : IsDenseOrderOn (RationalLT (V := V)) rationalSet :=
  ⟨rational_linearOrder, fun ha hb hab => rational_between ha hb hab⟩

/-- **Source:** Jech, Chapter 4, unbounded rational order, pp.38–39.
**Statement:** The internal rational order has no endpoints.
**Proof:** The proved rational-below and rational-above constructions supply
both witnesses. **Formalization:** These witnesses belong to the rational carrier. -/
theorem rational_noEndpoints : HasNoEndpoints (RationalLT (V := V)) rationalSet :=
  ⟨fun _ h => rational_below h, fun _ h => rational_above h⟩

/-- **Source:** Jech, Chapter 4, existence of the real order by Theorem 4.4,
p.39. **Definition:** The real carrier is the set of Dedekind lower cuts
of the internal rationals.
**Rationale:** The preceding construction proves this order complete.
**Formalization:** A bounded internal power-set construction defines the carrier. -/
noncomputable def realSet : V := dedekindCuts RationalLT rationalSet

/-- **Source:** Jech, Chapter 4, real ordering from rational cuts, p.39.
**Definition:** Strict real comparison is proper inclusion of lower cuts.
**Rationale:** A larger real point has more rational predecessors.
**Formalization:** Real-order laws are restricted to the constructed real carrier. -/
def RealLT (x y : V) : Prop := CutLT x y

/-- **Source:** Jech, Chapter 4, real cut membership, p.39.
**Statement:** An internal set is a real exactly when it is a rational
Dedekind lower cut.
**Proof:** Specialize the cut-carrier membership theorem.
**Formalization:** Exposes the exact construction to later real arithmetic. -/
theorem mem_realSet {x : V} :
    x ∈ˢ (realSet : V) ↔ IsDedekindCut RationalLT rationalSet x := mem_dedekindCuts

/-- **Source:** Jech, Chapter 4, rational identification in the completion,
p.39. **Definition:** The real representative of a rational point is its
principal rational lower cut.
**Rationale:** This is the canonical map identifying rationals within the reals.
**Formalization:** Keeps source rational codes and their image sets distinct. -/
noncomputable def rationalReal (q : V) : V := principalCut RationalLT rationalSet q

/-- **Source:** Jech, Chapter 4, rational identification graph, p.39.
**Definition:** The rational-to-real map is the internal graph of principal
rational cuts.
**Rationale:** It witnesses the source-to-image order identification.
**Formalization:** Its domain is exactly the internal rational carrier. -/
noncomputable def rationalRealMap : V := principalCutMap RationalLT rationalSet

/-- **Source:** Jech, Chapter 4, rational dense image in the real line, p.39.
**Definition:** The rational real image is the set of principal rational cuts.
**Rationale:** This is the actual dense subset of the constructed real carrier.
**Formalization:** It is an internal replacement image, rather than a literal
claim that the original rational codes are themselves cuts. -/
noncomputable def rationalRealImage : V := principalCutImage RationalLT rationalSet

/-- **Source:** Jech, Chapter 4, principal real membership, p.39.
**Statement:** The real representative of every rational belongs to the
real carrier. **Proof:** Principal cuts in the rational dense order are valid.
**Formalization:** Requires actual source rational membership. -/
theorem rationalReal_mem {q : V} (hq : q ∈ˢ (rationalSet : V)) :
    rationalReal q ∈ˢ (realSet : V) :=
  mem_realSet.mpr (principalCut_isCut rational_denseOrder rational_noEndpoints hq)

/-- **Source:** Jech, Chapter 4, rational principal-cut formula, p.39.
**Statement:** A set belongs to the real representative of a rational
exactly when it is a rational strictly below it.
**Proof:** Unfold principal-cut membership.
**Formalization:** This exact law supports later arithmetic preservation proofs. -/
theorem mem_rationalReal {p q : V} :
    p ∈ˢ rationalReal q ↔ p ∈ˢ (rationalSet : V) ∧ RationalLT p q := mem_principalCut

/-- **Source:** Jech, Chapter 4, rational order identification, p.39.
**Statement:** Rational comparison agrees with comparison of the principal
real representatives.
**Proof:** Specialize the principal-cut order equivalence.
**Formalization:** This is agreement through an embedding, not literal carrier equality. -/
theorem rationalReal_lt_iff {p q : V} (hp : p ∈ˢ (rationalSet : V))
    (hq : q ∈ˢ (rationalSet : V)) :
    RealLT (rationalReal p) (rationalReal q) ↔ RationalLT p q :=
  (principalCut_order_iff rational_linearOrder hp hq).symm

/-- **Source:** Jech, Chapter 4, rational-to-real order embedding, p.39.
**Statement:** The rational-real graph is an internal order embedding.
**Proof:** Specialize the principal embedding theorem.
**Formalization:** Gives the graph required whenever rationals are used as reals. -/
theorem rationalRealMap_embedding :
    IsOrderEmbeddingFrom RationalLT RealLT (rationalSet : V) realSet rationalRealMap :=
  principalCutMap_embedding rational_denseOrder rational_noEndpoints

/-- **Source:** Jech, Chapter 4, rational image isomorphism, p.39.
**Statement:** The internal rationals and the rational real image are
isomorphic by the principal-cut graph.
**Proof:** Specialize the isomorphism onto the principal image.
**Formalization:** The image is named explicitly in the target carrier. -/
theorem rationalRealMap_isomorphism :
    IsOrderIsomorphism RationalLT RealLT (rationalSet : V) rationalRealImage rationalRealMap :=
  principalCutMap_isomorphism rational_denseOrder rational_noEndpoints

/-- **Source:** Jech, Chapter 4, completeness of the real line, pp.37–39.
**Statement:** The constructed real order is complete.
**Proof:** Unions give suprema of all nonempty bounded families of rational cuts.
**Formalization:** Completeness is proved of the constructed carrier. -/
theorem real_complete : IsCompleteOrderOn (RealLT (V := V)) realSet :=
  dedekindCuts_complete rational_linearOrder

/-- **Source:** Jech, Chapter 4, real-line density, pp.38–39.
**Statement:** The constructed real order is dense.
**Proof:** Its principal rational image is dense.
**Formalization:** The comparison is proper inclusion of lower cuts. -/
theorem real_dense : IsDenseOrderOn (RealLT (V := V)) realSet :=
  dedekindCuts_dense rational_denseOrder rational_noEndpoints

/-- **Source:** Jech, Chapter 4, no real endpoints, pp.38–39.
**Statement:** The constructed real order has no endpoints.
**Proof:** Every rational cut has principal rational cuts below and above it.
**Formalization:** This supplies the corrected endpoint premise of Theorem 4.3(ii). -/
theorem real_noEndpoints : HasNoEndpoints (RealLT (V := V)) realSet :=
  dedekindCuts_noEndpoints rational_denseOrder rational_noEndpoints

/-- **Source:** Jech, Chapter 4, nonempty real carrier, pp.37–39.
**Statement:** The constructed real carrier is inhabited.
**Proof:** The principal cut of rational zero is a real.
**Formalization:** Avoids treating local density or endpoint conditions as an
implicit nonemptiness assertion. -/
theorem real_inhabited : ∃ x : V, x ∈ˢ realSet :=
  ⟨rationalReal (rationalCode 0), rationalReal_mem (rationalCode_mem 0)⟩

/-- **Source:** Jech, Chapter 4, rational density in the reals, pp.38–39.
**Statement:** The rational real image is dense in the constructed real order.
**Proof:** Specialize the principal-image density theorem.
**Formalization:** Density refers to the actual image subset of the real carrier. -/
theorem rationalRealImage_dense :
    IsDenseSubset RealLT (realSet : V) rationalRealImage :=
  principalCutImage_dense rational_denseOrder rational_noEndpoints

/-- **Source:** Jech, Chapter 4, countable rational dense subset, p.38.
**Statement:** The rational real image is countable.
**Proof:** It is internally bijective with the rational carrier, which was
proved countable.
**Formalization:** Composes the actual image inverse with the rational counting bijection. -/
theorem rationalRealImage_countable : CountableSet (rationalRealImage : V) :=
  (show EquinumerousSets (rationalSet : V) rationalRealImage from
    ⟨rationalRealMap, rationalRealMap_isomorphism.1⟩).symm.trans rational_countable

/-- **Source:** Jech, Chapter 4, real-cut extensionality, p.39.
**Statement:** Two reals with the same rational members are equal.
**Proof:** Every member of either cut is rational, so rational-membership
agreement is full set extensionality.
**Formalization:** Useful for proving algebraic identities of the actual cut sets. -/
theorem real_ext {x y : V} (hx : x ∈ˢ (realSet : V)) (hy : y ∈ˢ (realSet : V))
    (h : ∀ q, q ∈ˢ (rationalSet : V) → (q ∈ˢ x ↔ q ∈ˢ y)) : x = y := by
  apply ext
  intro q
  exact ⟨fun hq => (h q ((mem_realSet.mp hx).subset q hq)).mp hq,
    fun hq => (h q ((mem_realSet.mp hy).subset q hq)).mpr hq⟩

/-- **Source:** Jech, Chapter 4, rational predecessors of a real cut, p.39.
**Statement:** A rational's principal real lies below a real cut exactly
when that rational belongs to the cut.
**Proof:** Membership gives proper principal inclusion; exclusion would put
the whole cut below the principal cut and contradict properness.
**Formalization:** Identifies internal rational membership with mixed real comparison. -/
theorem rationalReal_lt_real_iff {q x : V} (hq : q ∈ˢ (rationalSet : V))
    (hx : x ∈ˢ (realSet : V)) : RealLT (rationalReal q) x ↔ q ∈ˢ x := by
  have hxc := mem_realSet.mp hx
  constructor
  · intro hlt
    classical
    by_cases hqx : q ∈ˢ x
    · exact hqx
    have hback : x ⊆ˢ rationalReal q := fun a ha => mem_rationalReal.mpr
      ⟨hxc.subset a ha, hxc.lt_excluded rational_linearOrder ha hq hqx⟩
    exact False.elim (hlt.2 (subset_antisymmetric hlt.1 hback))
  · intro hqx
    refine ⟨?_, ?_⟩
    · intro a ha
      have ha' := mem_rationalReal.mp ha
      exact hxc.downward a ha'.1 q hqx ha'.2
    · intro he
      have h : q ∈ˢ rationalReal q := he.symm ▸ hqx
      exact rational_linearOrder.irrefl hq (mem_rationalReal.mp h).2

/-!
## Making the completion a literal extension

The source states $P\subseteq C$, while its cut construction initially
produces an isomorphic **copy** of $P$. We now justify the passage from
one presentation to the other. Retain each original point of $P$ as
itself. Replace each genuinely new cut by a tagged copy outside $P$.
The principal cuts are relabelled by their unique original points.
Transport the completed order along this proved bijection.

A fresh tag can be obtained without any use of Regularity. Let
$Z=\bigcup\bigcup P$ and take its Russell subset
$t=\{z\in Z:z\notin z\}$. The elementary diagonal argument gives
$t\notin Z$. Consequently no ordered pair $(t,c)$ belongs to $P$:
if it did, its first coordinate would belong to $\bigcup\bigcup P$.
Thus all the tagged new points are disjoint from the old carrier.

<details class="proof" markdown="1">
<summary>Proof of the literal-extension construction</summary>

Let $e:P\to C$ be the principal embedding, and put
$C^*=P\cup\{(t,c):c\in C\setminus\operatorname{ran}(e)\}$.
Map a point of $\operatorname{ran}(e)$ to its inverse image under $e$,
and map any remaining $c$ to $(t,c)$. The two branches have disjoint
ranges. Each is injective, and together they cover $C^*$, so the map
is an internal bijection. It sends $e(p)$ exactly to $p$.

Pull the order back through the inverse of this bijection. The resulting
order is isomorphic to the cut completion and hence complete and without
endpoints. The dense principal image becomes exactly $P$. Because
$e$ preserved and reflected the original order, the transported order
agrees with the original comparison on the literal subset $P$.

</details>
-/

/-- **Source:** Jech, Chapter 4, literal-extension presentation of
Theorem 4.4, p.39, with the Chapter 1 Russell diagonal construction.
**Definition:** The fresh extension tag is the Russell subset of the double
union of the source carrier.
**Rationale:** Pairs with this first coordinate cannot be old carrier elements.
**Formalization:** Uses Separation, without a Regularity assumption. -/
noncomputable def extensionFreshTag (P : V) : V :=
  sep (sUnion (sUnion P)) (fun x => ¬ x ∈ˢ x)

private theorem extensionFreshTag_not_mem (P : V) :
    ¬ extensionFreshTag P ∈ˢ sUnion (sUnion P) := by
  have hself : ¬ extensionFreshTag P ∈ˢ extensionFreshTag P :=
    fun h => (mem_sep.mp h).2 h
  intro h
  exact hself (mem_sep.mpr ⟨h, hself⟩)

private theorem extensionTag_pair_not_mem (P c : V) :
    ¬ kpair (extensionFreshTag P) c ∈ˢ P := by
  intro hp
  apply extensionFreshTag_not_mem P
  refine mem_sUnion.mpr ⟨sing (extensionFreshTag P), ?_, mem_sing.mpr rfl⟩
  exact mem_sUnion.mpr ⟨kpair (extensionFreshTag P) c, hp,
    mem_upair.mpr (Or.inl rfl)⟩

/-- **Source:** Jech, Chapter 4, literal-extension presentation of
Theorem 4.4, p.39.
**Definition:** The extension carrier keeps the source points and adjoins
freshly tagged copies of the target points outside the embedding range.
**Rationale:** Old points occur literally; only new points need new names.
**Formalization:** Union, Difference, and Replacement form the internal carrier. -/
noncomputable def extensionCarrier (P C e : V) : V :=
  binUnion P (image (kpair (extensionFreshTag P)) (diff C (ran e)))

/-- **Source:** Jech, Chapter 4, relabelling the cut completion, p.39.
**Definition:** Relabel an embedded point by its unique source preimage
and a new point by its fresh ordered-pair tag.
**Rationale:** This assignment converts an image inclusion into literal inclusion.
**Formalization:** Values are used only on the specified completion carrier. -/
noncomputable def extensionRelabelValue (P e c : V) : V := by
  classical
  exact if c ∈ˢ ran e then value (Jech.Chapter01.inverse e) c
    else kpair (extensionFreshTag P) c

/-- **Source:** Jech, Chapter 4, literal-extension map, p.39.
**Definition:** The relabelling graph records the assignment on the whole
completion carrier.
**Rationale:** The following theorem proves this graph is bijective.
**Formalization:** It is an actual internal function graph. -/
noncomputable def extensionRelabelMap (P C e : V) : V :=
  graph C (extensionRelabelValue P e)

/-- **Source:** Jech, Chapter 4, literal-extension relabelling, p.39.
**Statement:** Relabelling the range of an internal injection and freshly
tagging its complement gives a bijection onto the extension carrier.
**Proof:** The two branches are injective with disjoint images; original
points and tagged points both have explicit preimages.
**Formalization:** No global Regularity or arbitrary carrier identification is used. -/
theorem extensionRelabelMap_bijective {P C e : V} (he : IsInjectionFrom e P C) :
    IsBijectionFrom (extensionRelabelMap P C e) C (extensionCarrier P C e) := by
  classical
  have hi := inverse_isBijectionFrom he.toRange
  apply graph_isBijectionFrom
  · intro c hc
    unfold extensionRelabelValue
    split
    · rename_i hcr
      exact mem_binUnion.mpr (Or.inl (function_value_mem hi.1 hcr))
    · rename_i hcn
      exact mem_binUnion.mpr (Or.inr (mem_image.mpr ⟨c, mem_diff.mpr ⟨hc, hcn⟩, rfl⟩))
  · intro c d hc hd hcd
    unfold extensionRelabelValue at hcd
    by_cases hcr : c ∈ˢ ran e
    · rw [ite_eq_left hcr] at hcd
      by_cases hdr : d ∈ˢ ran e
      · rw [ite_eq_left hdr] at hcd
        exact bijection_value_injective hi hcr hdr hcd
      · rw [ite_eq_right hdr] at hcd
        exact False.elim (extensionTag_pair_not_mem P d (hcd ▸ function_value_mem hi.1 hcr))
    · rw [ite_eq_right hcr] at hcd
      by_cases hdr : d ∈ˢ ran e
      · rw [ite_eq_left hdr] at hcd
        exact False.elim (extensionTag_pair_not_mem P c (hcd.symm ▸ function_value_mem hi.1 hdr))
      · rw [ite_eq_right hdr] at hcd
        exact (kpair_inj hcd).2
  · intro x hx
    rcases mem_binUnion.mp hx with hxP | hxT
    · have hxr := function_value_mem he.toRange.1 hxP
      refine ⟨value e x, he.1.2.2 _ hxr, ?_⟩
      unfold extensionRelabelValue
      rw [ite_eq_left hxr]
      exact bijection_inverse_value he.toRange hxP
    · obtain ⟨c, hc, rfl⟩ := mem_image.mp hxT
      refine ⟨c, (mem_diff.mp hc).1, ?_⟩
      unfold extensionRelabelValue
      rw [ite_eq_right (mem_diff.mp hc).2]

/-- **Source:** Jech, Chapter 4, agreement of literal relabelling, p.39.
**Statement:** Relabelling an embedded source point returns that original
point exactly. **Proof:** Its image lies in the embedding range and the
inverse graph cancels the embedding.
**Formalization:** This is a literal equality of original internal elements. -/
theorem extensionRelabelMap_on_source {P C e p : V} (he : IsInjectionFrom e P C)
    (hp : p ∈ˢ P) : value (extensionRelabelMap P C e) (value e p) = p := by
  have hpr := function_value_mem he.toRange.1 hp
  have hpC := he.1.2.2 _ hpr
  change value (graph C (extensionRelabelValue P e)) (value e p) = p
  rw [value_graph_on _ _ hpC]
  unfold extensionRelabelValue
  rw [ite_eq_left hpr]
  exact bijection_inverse_value he.toRange hp

private theorem extensionRelabel_image_range {P C e : V} (he : IsInjectionFrom e P C) :
    image (value (extensionRelabelMap P C e)) (ran e) = P := by
  apply ext
  intro p
  constructor
  · intro hp
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hp
    have hcC := he.1.2.2 c hc
    change value (graph C (extensionRelabelValue P e)) c ∈ˢ P
    rw [value_graph_on _ _ hcC]
    unfold extensionRelabelValue
    rw [ite_eq_left hc]
    exact function_value_mem (inverse_isBijectionFrom he.toRange).1 hc
  · intro hp
    exact mem_image.mpr ⟨value e p, function_value_mem he.toRange.1 hp,
      (extensionRelabelMap_on_source he hp).symm⟩

/-- **Source:** Jech, Chapter 4, transported literal-extension order, p.39.
**Definition:** Compare relabelled points by their unique preimages in
the original completion.
**Rationale:** This transfers the complete order without altering its structure.
**Formalization:** The inverse of the proved internal bijection supplies preimages. -/
def extensionRelabelOrder (t : V → V → Prop) (P C e : V) (x y : V) : Prop :=
  t (value (Jech.Chapter01.inverse (extensionRelabelMap P C e)) x)
    (value (Jech.Chapter01.inverse (extensionRelabelMap P C e)) y)

/-- **Source:** Jech, Chapter 4, literal-extension transport, p.39.
**Statement:** The relabelling graph is an order isomorphism for the
transported comparison.
**Proof:** The graph is bijective, and both inverse-value identities reduce
the transported comparison to the original one.
**Formalization:** No order laws are assumed beyond those later transported. -/
theorem extensionRelabelMap_isomorphism {P C e : V} (he : IsInjectionFrom e P C)
    (t : V → V → Prop) :
    IsOrderIsomorphism t (extensionRelabelOrder t P C e) C
      (extensionCarrier P C e) (extensionRelabelMap P C e) := by
  have hb := extensionRelabelMap_bijective he
  refine ⟨hb, ?_⟩
  intro x hx y hy
  unfold extensionRelabelOrder
  rw [bijection_inverse_value hb hx, bijection_inverse_value hb hy]

/-- **Source:** Jech, Chapter 4, Theorem 4.4, p.39, literal-extension form.
**Statement:** Every nonempty dense linear order without endpoints is a
literal dense subset of an inhabited complete order without endpoints,
and the new comparison agrees with the original comparison on that subset.
**Proof:** Relabel principal cuts by their original points and tag all
remaining cuts outside the source; transport the proved completion order.
**Formalization:** Proves the source's literal inclusion after, and separately
from, the canonical embedding construction. -/
theorem dedekind_completion {r : V → V → Prop} {P : V}
    (hP : IsDenseOrderOn r P) (hno : HasNoEndpoints r P) (hne : ∃ p, p ∈ˢ P) :
    ∃ C, ∃ s : V → V → Prop,
      P ⊆ˢ C ∧ (∃ c, c ∈ˢ C) ∧ IsCompleteOrderOn s C ∧ HasNoEndpoints s C ∧
      IsDenseSubset s C P ∧ ∀ p, p ∈ˢ P → ∀ q, q ∈ˢ P → (r p q ↔ s p q) := by
  let K := dedekindCuts r P
  let e := principalCutMap r P
  have he : IsOrderEmbeddingFrom r CutLT P K e := principalCutMap_embedding hP hno
  have hL := extensionRelabelMap_isomorphism he.1 CutLT
  have hsub : P ⊆ˢ extensionCarrier P K e := fun _ hp => mem_binUnion.mpr (Or.inl hp)
  have hD : IsDenseSubset CutLT K (ran e) := by
    change IsDenseSubset CutLT K (ran (graph P (principalCut r P)))
    rw [ran_graph_eq_image]
    exact principalCutImage_dense hP hno
  have hD' := orderIsomorphism_denseSubset_image hL hD
  rw [extensionRelabel_image_range he.1] at hD'
  refine ⟨extensionCarrier P K e, extensionRelabelOrder CutLT P K e, hsub, ?_,
    orderIsomorphism_complete_target hL (dedekindCuts_complete hP.toIsLinearOrderOn),
    orderIsomorphism_noEndpoints_target hL (dedekindCuts_noEndpoints hP hno), hD', ?_⟩
  · obtain ⟨p, hp⟩ := hne
    exact ⟨p, hsub p hp⟩
  · intro p hp q hq
    have hpC := function_value_mem he.1.1 hp
    have hqC := function_value_mem he.1.1 hq
    have hpI := bijection_inverse_value hL.1 hpC
    have hqI := bijection_inverse_value hL.1 hqC
    rw [extensionRelabelMap_on_source he.1 hp] at hpI
    rw [extensionRelabelMap_on_source he.1 hq] at hqI
    unfold extensionRelabelOrder
    rw [hpI, hqI]
    exact he.2 p hp q hq

/-!
## The source's supremum formula and the characterization over the rationals

The cut construction of the extension agrees with the formula printed in
the proof of Theorem 4.3(ii):

$$f^*(x)=\sup\{f(d):d\in D\text{ and }d\leq x\}.$$

Indeed $x$ is the supremum of those dense predecessors (including $x$
itself when it belongs to $D$). Isomorphisms preserve suprema, and the
extension agrees with $f$ on every member of the set. Thus the displayed
supremum is a proved description of the very same internal extension graph.

For the real line, this gives an exact characterization **over the
rationals**: if a complete order without endpoints contains a dense copy
of our rational carrier, there is a unique isomorphism from the constructed
real order carrying each principal rational real to its specified rational
image. If only a countable dense subset is given, Theorem 4.3(i) first
identifies it with the rationals, after verifying its inherited density
and absence of endpoints.

<details class="proof" markdown="1">
<summary>Proof of the characterization</summary>

The principal rational map identifies the rationals with the dense
rational real image. Compose its inverse with the proposed rational
embedding into the other dense subset. This is an isomorphism between
the two dense suborders. The proved extension theorem gives an ambient
isomorphism. Agreement on the dense suborder is exactly the required
agreement on rational representatives. Uniqueness follows from the same
dense-separation theorem.

</details>
-/

/-- **Source:** Jech, Chapter 4, displayed extension formula in
Theorem 4.3(ii), p.38.
**Definition:** The closed dense lower section includes the dense points
at or below the proposed endpoint.
**Rationale:** This is the exact indexing set of the source supremum formula.
**Formalization:** Non-strict comparison is written as equality or strict order. -/
noncomputable def denseClosedLowerSection (r : V → V → Prop) (D x : V) : V :=
  sep D (fun d => d = x ∨ r d x)

/-- **Source:** Jech, Chapter 4, extension formula in Theorem 4.3(ii), p.38.
**Statement:** A point is the supremum of its closed dense lower section.
**Proof:** It bounds the section, and any bound also bounds the strict
lower section whose supremum was already identified.
**Formalization:** Includes the endpoint only when it belongs to the dense subset. -/
theorem denseClosedLowerSection_supremum {r : V → V → Prop} {C D x : V}
    (hC : IsLinearOrderOn r C) (hD : IsDenseSubset r C D) (hx : x ∈ˢ C) :
    IsSupremumOf r C (denseClosedLowerSection r D x) x := by
  refine ⟨⟨hx, fun _ h => (mem_sep.mp h).2⟩, ?_⟩
  intro b hb
  apply (denseLowerSection_supremum hC hD hx).2 b
  refine ⟨hb.1, ?_⟩
  intro d hd
  have hd' := mem_denseLowerSection.mp hd
  exact hb.2 d (mem_sep.mpr ⟨hd'.1, Or.inr hd'.2⟩)

/-- **Source:** Jech, Chapter 4, displayed formula in Theorem 4.3(ii), p.38.
**Statement:** The constructed extension value is exactly the supremum of
the images of dense points at or below the original point.
**Proof:** Transport the source point's dense-section supremum through the
extension and replace its dense values by the original isomorphism values.
**Formalization:** Proves the source formula for the constructed internal graph. -/
theorem completionExtension_supremum_formula {r s : V → V → Prop} {C D C' D' f x : V}
    (hC : IsCompleteOrderOn r C) (hno : HasNoEndpoints r C) (hD : IsDenseSubset r C D)
    (hC' : IsCompleteOrderOn s C') (hno' : HasNoEndpoints s C') (hD' : IsDenseSubset s C' D')
    (hf : IsOrderIsomorphism r s D D' f) (hx : x ∈ˢ C) :
    IsSupremumOf s C' (image (value f) (denseClosedLowerSection r D x))
      (value (completionExtension r s C D C' D' f) x) := by
  have hg := completionExtension_isomorphism hC hno hD hC' hno' hD' hf
  have hX : denseClosedLowerSection r D x ⊆ˢ C :=
    fun p hp => hD.1 p (mem_sep.mp hp).1
  have hs := orderIsomorphism_supremum_image hg hX
    (denseClosedLowerSection_supremum hC.toIsLinearOrderOn hD hx)
  have he : image (value (completionExtension r s C D C' D' f)) (denseClosedLowerSection r D x) =
      image (value f) (denseClosedLowerSection r D x) :=
    image_congr (fun _ hp => completionExtension_agrees hC hno hD hC' hno' hD' hf (mem_sep.mp hp).1)
  rw [he] at hs
  exact hs

/-- **Source:** Jech, Chapter 4, Theorem 4.3(ii), p.38, characterization over Q.
**Statement:** A complete order without endpoints containing a specified
dense rational copy is uniquely isomorphic to the constructed real order,
with the isomorphism preserving that specified rational identification.
**Proof:** Identify the rational real image with the proposed dense copy
and apply the unique dense-isomorphism extension theorem.
**Formalization:** The rational map is explicit; no literal subset identification is assumed. -/
theorem real_order_characterization_over_rationals {s : V → V → Prop} {C D f : V}
    (hC : IsCompleteOrderOn s C) (hno : HasNoEndpoints s C) (hD : IsDenseSubset s C D)
    (hf : IsOrderIsomorphism RationalLT s rationalSet D f) :
    ∃ g, IsOrderIsomorphism RealLT s realSet C g ∧
      (∀ q, q ∈ˢ rationalSet → value g (rationalReal q) = value f q) ∧
      ∀ h, IsOrderIsomorphism RealLT s realSet C h →
        (∀ q, q ∈ˢ rationalSet → value h (rationalReal q) = value f q) → h = g := by
  have hQ := rationalRealMap_isomorphism (V := V)
  let fD := compose f (Jech.Chapter01.inverse rationalRealMap)
  have hfD : IsOrderIsomorphism RealLT s rationalRealImage D fD := hf.compose hQ.inverse
  have hval : ∀ q : V, q ∈ˢ rationalSet → value fD (rationalReal q) = value f q := by
    intro q hq
    have hqI : rationalReal q ∈ˢ (rationalRealImage : V) := mem_image.mpr ⟨q, hq, rfl⟩
    change value (compose f (Jech.Chapter01.inverse rationalRealMap)) (rationalReal q) = value f q
    rw [value_compose_from hf.1.1 hQ.inverse.1.1 hqI]
    have he : value (rationalRealMap : V) q = rationalReal q := value_graph_on _ _ hq
    rw [← he, bijection_inverse_value hQ.1 hq]
  obtain ⟨g, hg, hag, huniq⟩ := dense_isomorphism_extension_unique
    (real_complete (V := V)) real_noEndpoints rationalRealImage_dense hC hno hD hfD
  refine ⟨g, hg, ?_, ?_⟩
  · intro q hq
    exact (hag _ (mem_image.mpr ⟨q, hq, rfl⟩)).trans (hval q hq)
  · intro h hh hah
    apply huniq h hh
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact (hah q hq).trans (hval q hq).symm

/-- **Source:** Jech, Chapter 4, Theorem 4.3(ii) together with part (i),
p.38. **Statement:** Every complete order without endpoints having a
countable dense subset is isomorphic to the constructed real order.
**Proof:** The dense subset is itself a dense order without endpoints,
so back-and-forth identifies it with the rationals; extend this identification.
**Formalization:** Preserves the necessary no-endpoint premise omitted from
the abbreviated printed statement. -/
theorem complete_countable_dense_order_isomorphic_reals {s : V → V → Prop} {C D : V}
    (hC : IsCompleteOrderOn s C) (hno : HasNoEndpoints s C)
    (hD : IsDenseSubset s C D) (hcD : CountableSet D) :
    OrderIsomorphic RealLT s (realSet : V) C := by
  have hdD : IsDenseOrderOn s D := by
    refine ⟨hC.toIsLinearOrderOn.mono hD.1, ?_⟩
    exact fun ha hb hab => hD.2 _ (hD.1 _ ha) _ (hD.1 _ hb) hab
  have hnD : HasNoEndpoints s D :=
    ⟨fun _ h => hD.below hno (hD.1 _ h), fun _ h => hD.above hno (hD.1 _ h)⟩
  obtain ⟨f, hf⟩ := countable_dense_orders_isomorphic
    (rational_denseOrder (V := V)) hdD rational_noEndpoints hnD rational_countable hcD
  obtain ⟨g, hg, _⟩ := real_order_characterization_over_rationals hC hno hD hf
  exact ⟨g, hg⟩

/-!
## Exact correspondence with the two-part cut carrier

The lower-cut presentation and the source's pair presentation are linked
by an explicit internal isomorphism, not only by a verbal convention.
Send $A$ to $(A,P\setminus A)$. Pair injectivity recovers the lower
part, and the cut-pair characterization shows that every source cut
pair occurs. The pair order compares the recovered first coordinates,
so the map preserves and reflects the order exactly.

For a nonempty bounded cut family, the upper half of its supremum is
$P\setminus\bigcup A_i$. Membership in this set is equivalent to
membership in every $P\setminus A_i$, which verifies the intersection
formula for the source's upper parts. Transporting the union supremum
through the pair isomorphism therefore gives precisely the displayed
pair supremum in the book.

<details class="proof" markdown="1">
<summary>Verification of the source conditions and formulas</summary>

In a linear order, if a member has no larger member of the lower part,
then trichotomy makes it greatest. Thus the strict-witness rounding
condition is equivalent to absence of a greatest lower member. All
other source conditions were already retained explicitly in the cut-pair
predicate. The pair carrier is a bounded replacement image of the lower
cut carrier, and its graph is bijective by pair injectivity and image
membership. Complement-of-union membership proves the upper intersection
formula directly; nonemptiness ensures that membership in every upper
part also entails membership in the common source carrier.

</details>
-/

private theorem noGreatest_iff_rounded {r : V → V → Prop} {P A : V}
    (hP : IsLinearOrderOn r P) (hA : A ⊆ˢ P) :
    (¬ ∃ a, IsGreatestIn r A a) ↔ ∀ a, a ∈ˢ A → ∃ b, b ∈ˢ A ∧ r a b := by
  classical
  constructor
  · intro hn a ha
    apply Classical.byContradiction
    intro hnone
    apply hn
    refine ⟨a, ha, ?_⟩
    intro b hb
    rcases hP.trichotomy (hA b hb) (hA a ha) with hba | he | hab
    · exact Or.inr hba
    · exact Or.inl he
    · exact False.elim (hnone ⟨b, hb, hab⟩)
  · intro h hgreat
    obtain ⟨a, ha⟩ := hgreat
    obtain ⟨b, hb, hab⟩ := h a ha.1
    rcases ha.2 b hb with he | hba
    · subst b
      exact hP.irrefl (hA a ha.1) hab
    · exact hP.toIsStrictOrderOn.asymm (hA a ha.1) (hA b hb) hab hba

/-- **Source:** Jech, Chapter 4, exact Dedekind-pair definition in
Theorem 4.4, p.39.
**Statement:** The cut-pair predicate is equivalent to the printed conditions,
including absence of a greatest lower member.
**Proof:** In a linear order the strict-witness rounding condition is
exactly the negation of having a greatest member.
**Formalization:** Verifies the last representation normalization explicitly. -/
theorem dedekindCutPair_iff_source {r : V → V → Prop} {P A B : V}
    (hP : IsLinearOrderOn r P) : IsDedekindCutPair r P A B ↔
      A ⊆ˢ P ∧ B ⊆ˢ P ∧ (∃ a, a ∈ˢ A) ∧ (∃ b, b ∈ˢ B) ∧
      DisjointSets A B ∧ binUnion A B = P ∧
      (∀ a, a ∈ˢ A → ∀ b, b ∈ˢ B → r a b) ∧ ¬ ∃ a, IsGreatestIn r A a := by
  constructor
  · rintro ⟨hA, hB, hiA, hiB, hd, hc, ho, hr⟩
    exact ⟨hA, hB, hiA, hiB, hd, hc, ho, (noGreatest_iff_rounded hP hA).mpr hr⟩
  · rintro ⟨hA, hB, hiA, hiB, hd, hc, ho, hn⟩
    exact ⟨hA, hB, hiA, hiB, hd, hc, ho, (noGreatest_iff_rounded hP hA).mp hn⟩

/-- **Source:** Jech, Chapter 4, pair cut carrier in Theorem 4.4, p.39.
**Definition:** The pair carrier consists of each lower cut paired with
its complementary upper part.
**Rationale:** It is the exact two-part representation used in the source.
**Formalization:** Replacement forms this actual internal set of ordered pairs. -/
noncomputable def dedekindCutPairs (r : V → V → Prop) (P : V) : V :=
  image (fun A => kpair A (diff P A)) (dedekindCuts r P)

/-- **Source:** Jech, Chapter 4, pair cut carrier specification, p.39.
**Statement:** An ordered pair belongs to the constructed pair carrier
exactly when it satisfies the source cut-pair predicate.
**Proof:** The cut-pair equivalence identifies its unique upper complement;
pair injectivity identifies the image's lower coordinate.
**Formalization:** Establishes exact membership of the internal source-style carrier. -/
theorem kpair_mem_dedekindCutPairs {r : V → V → Prop} {P A B : V}
    (hP : IsLinearOrderOn r P) :
    kpair A B ∈ˢ dedekindCutPairs r P ↔ IsDedekindCutPair r P A B := by
  constructor
  · intro h
    obtain ⟨C, hC, he⟩ := mem_image.mp h
    obtain ⟨rfl, rfl⟩ := kpair_inj he
    exact (mem_dedekindCuts.mp hC).toPair hP
  · intro h
    obtain ⟨hA, rfl⟩ := (dedekindCutPair_iff hP).mp h
    exact mem_image.mpr ⟨A, mem_dedekindCuts.mpr hA, rfl⟩

/-- **Source:** Jech, Chapter 4, comparison of cut pairs, p.39.
**Definition:** Compare two cut pairs by proper inclusion of their lower
coordinates. **Rationale:** This is the strict version of the source's
lower-inclusion, upper-reverse-inclusion ordering.
**Formalization:** Pair decoders are used only on the verified pair carrier. -/
def CutPairLT (c d : V) : Prop := CutLT (pairFirst c) (pairFirst d)

/-- **Source:** Jech, Chapter 4, equivalence of cut representations, p.39.
**Definition:** The pair-cut graph adds the complementary upper part to
each lower cut.
**Rationale:** This graph realizes the two presentations as internal orders.
**Formalization:** Its domain is exactly the constructed lower-cut carrier. -/
noncomputable def dedekindCutPairMap (r : V → V → Prop) (P : V) : V :=
  graph (dedekindCuts r P) (fun A => kpair A (diff P A))

/-- **Source:** Jech, Chapter 4, equivalence of cut presentations, p.39.
**Statement:** The lower-cut carrier and source-style pair carrier are
internally order-isomorphic by the explicit pair-cut graph.
**Proof:** Pair injectivity and image membership prove bijectivity;
decoding the first coordinate proves the order equivalence.
**Formalization:** No information is lost by the lower-part representation. -/
theorem dedekindCutPairMap_isomorphism (r : V → V → Prop) (P : V) :
    IsOrderIsomorphism CutLT CutPairLT (dedekindCuts r P)
      (dedekindCutPairs r P) (dedekindCutPairMap r P) := by
  refine ⟨graph_isBijectionFrom ?_ ?_ ?_, ?_⟩
  · exact fun A hA => mem_image.mpr ⟨A, hA, rfl⟩
  · exact fun _ _ _ _ he => (kpair_inj he).1
  · intro c hc
    obtain ⟨A, hA, he⟩ := mem_image.mp hc
    exact ⟨A, hA, he.symm⟩
  · intro A hA B hB
    change CutLT A B ↔ CutPairLT
      (value (graph (dedekindCuts r P) (fun A => kpair A (diff P A))) A)
      (value (graph (dedekindCuts r P) (fun A => kpair A (diff P A))) B)
    rw [value_graph_on _ _ hA, value_graph_on _ _ hB]
    simp only [CutPairLT, pairFirst_kpair]

/-- **Source:** Jech, Chapter 4, completeness of the source pair carrier,
p.39. **Statement:** The cut-pair carrier is a complete linear order.
**Proof:** Transport the proved lower-cut completeness through the explicit
pair-cut isomorphism.
**Formalization:** Confirms completeness of the source's actual two-part representation. -/
theorem dedekindCutPairs_complete {r : V → V → Prop} {P : V}
    (hP : IsLinearOrderOn r P) : IsCompleteOrderOn CutPairLT (dedekindCutPairs r P) :=
  orderIsomorphism_complete_target (dedekindCutPairMap_isomorphism r P) (dedekindCuts_complete hP)

/-- **Source:** Jech, Chapter 4, upper-half intersection formula in
Theorem 4.4, p.39.
**Statement:** For a nonempty family of lower sets, belonging to the upper
complement of their union is equivalent to belonging to every individual
upper complement.
**Proof:** Unpack union and difference membership in both directions.
**Formalization:** Verifies the displayed intersection formula without an
undefined empty-family intersection convention. -/
theorem cut_upper_union_iff {P X b : V} (hne : ∃ A, A ∈ˢ X) :
    b ∈ˢ diff P (sUnion X) ↔ ∀ A, A ∈ˢ X → b ∈ˢ diff P A := by
  constructor
  · intro hb A hA
    have hb' := mem_diff.mp hb
    exact mem_diff.mpr ⟨hb'.1, fun hbA => hb'.2 (mem_sUnion.mpr ⟨A, hA, hbA⟩)⟩
  · intro h
    obtain ⟨A, hA⟩ := hne
    refine mem_diff.mpr ⟨(mem_diff.mp (h A hA)).1, ?_⟩
    intro hb
    obtain ⟨B, hB, hbB⟩ := mem_sUnion.mp hb
    exact (mem_diff.mp (h B hB)).2 hbB

end Jech.Chapter04
