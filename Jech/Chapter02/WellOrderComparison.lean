import Jech.Chapter02.OrderIsomorphisms

/-!
# How two well-orders compare

## Matching points by everything that precedes them

A point in a well-order is determined by the ordered arrangement of its
predecessors. If two distinct points had isomorphic predecessor segments,
the longer of those segments would be isomorphic to one of its own proper
initial segments, contrary to Lemma 2.7.

This gives a way to compare two well-orders without first assigning them
ordinal names. Match $x\in A$ with $y\in B$ when the segment of $A$
below $x$ is isomorphic to the segment of $B$ below $y$:

$$x\mathrel{M}y\quad\Longleftrightarrow\quad A(x)\cong B(y).$$

The graph of these matches is a subset of $A\times B$, so Separation
makes it a set. We will show that it matches each initial portion in order
until one or both carriers are exhausted. This is the construction in
the proof of Theorem 2.8.
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01
universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 2, pp. 18–19, Theorem 2.8, segments within segments.
**Statement:** If `a` lies below `b`, the segment below `a` within the segment
below `b` is the original segment below `a`.
**Proof:** Transitivity supplies the otherwise redundant comparison with `b`.
**Formalization:** Equality is equality of the separated internal sets. -/
theorem initialSegment_nested {r : V → V → Prop} {A a b : V}
    (hA : IsStrictOrderOn r A) (hb : b ∈ˢ A)
    (ha : a ∈ˢ initialSegment r A b) :
    initialSegment r (initialSegment r A b) a = initialSegment r A a := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxb, hxa⟩ := mem_initialSegment.mp hx
    exact mem_initialSegment.mpr ⟨(mem_initialSegment.mp hxb).1, hxa⟩
  · intro hx
    obtain ⟨hxA, hxa⟩ := mem_initialSegment.mp hx
    obtain ⟨haA, hab⟩ := mem_initialSegment.mp ha
    exact mem_initialSegment.mpr
      ⟨mem_initialSegment.mpr ⟨hxA, hA.trans hxA haA hb hxa hab⟩, hxa⟩

/-- **Source:** Jech, Chapter 2, pp. 18–19, Theorem 2.8, restricted isomorphisms.
**Statement:** Restricting an order isomorphism below a domain point gives an
isomorphism onto the segment below its image.
**Proof:** Order preservation maps the first segment into the second, while
reflection and surjectivity supply every member of the second segment.
**Formalization:** The witness is the Chapter 1 restriction graph, formed by
Separation rather than by a new choice of values. -/
theorem IsOrderIsomorphism.restrict_initialSegment {r s : V → V → Prop} {A B f x : V}
    (hf : IsOrderIsomorphism r s A B f) (hx : x ∈ˢ A) :
    IsOrderIsomorphism r s (initialSegment r A x)
      (initialSegment s B (value f x)) (restrict f (initialSegment r A x)) := by
  let D := initialSegment r A x
  let E := initialSegment s B (value f x)
  have hdom : dom (restrict f D) = D := by
    apply ext
    intro z
    constructor
    · intro hz
      exact (mem_dom_restrict.mp hz).2
    · intro hz
      exact mem_dom_restrict.mpr
        ⟨hf.1.1.2.1.symm ▸ (mem_initialSegment.mp hz).1, hz⟩
  have hmap : ran (restrict f D) ⊆ˢ E := by
    intro y hy
    obtain ⟨z, hzy⟩ := mem_ran.mp hy
    obtain ⟨hzf, hzD⟩ := kpair_mem_restrict.mp hzy
    obtain ⟨hzA, hzx⟩ := mem_initialSegment.mp hzD
    have hv : value f z = y := value_eq_of_pair hf.1.1.1 hzf
    refine mem_initialSegment.mpr ⟨hf.1.1.2.2 y (mem_ran.mpr ⟨z, hzf⟩), ?_⟩
    rw [← hv]
    exact (hf.2 z hzA x hx).mp hzx
  have hfun : IsFunctionFrom (restrict f D) D E :=
    ⟨restrict_isFunction hf.1.1.1 D, hdom, hmap⟩
  have hinj : IsInjective (restrict f D) := by
    intro a b c hac hbc
    exact hf.1.2.1 a b c (restrict_subset f D _ hac) (restrict_subset f D _ hbc)
  have hran : ran (restrict f D) = E := by
    apply Subset.antisymm hmap
    intro y hy
    obtain ⟨hyB, hyx⟩ := mem_initialSegment.mp hy
    obtain ⟨z, hzy⟩ := mem_ran.mp (hf.1.2.2.symm ▸ hyB)
    have hzA : z ∈ˢ A := hf.1.1.2.1 ▸ mem_dom.mpr ⟨y, hzy⟩
    have hv : value f z = y := value_eq_of_pair hf.1.1.1 hzy
    have hzx : r z x := (hf.2 z hzA x hx).mpr (hv.symm ▸ hyx)
    exact mem_ran.mpr ⟨z, kpair_mem_restrict.mpr
      ⟨hzy, mem_initialSegment.mpr ⟨hzA, hzx⟩⟩⟩
  refine ⟨⟨hfun, hinj, hran⟩, ?_⟩
  intro a ha b hb
  have haA : a ∈ˢ A := (mem_initialSegment.mp ha).1
  have hbA : b ∈ˢ A := (mem_initialSegment.mp hb).1
  rw [value_restrict hf.1.1.1 (hf.1.1.2.1.symm ▸ haA) ha,
    value_restrict hf.1.1.1 (hf.1.1.2.1.symm ▸ hbA) hb]
  exact hf.2 a haA b hbA

/-- **Source:** Jech, Chapter 2, pp. 18–19, Theorem 2.8, uniqueness of cuts.
**Statement:** Isomorphic initial segments of one well-order have the same
cutting point.
**Proof:** If the cuts differed, the longer segment would be isomorphic to
a proper initial segment of itself, contradicting Lemma 2.7.
**Formalization:** The endpoints are required to lie in the carrier. -/
theorem initialSegments_isomorphic_eq {r : V → V → Prop} {A a b : V}
    (hA : IsWellOrderOn r A) (ha : a ∈ˢ A) (hb : b ∈ˢ A)
    (h : OrderIsomorphic r r (initialSegment r A a) (initialSegment r A b)) : a = b := by
  rcases hA.trichotomy ha hb with hab | he | hba
  · have has : a ∈ˢ initialSegment r A b := mem_initialSegment.mpr ⟨ha, hab⟩
    have hn := not_isomorphic_initialSegment (hA.initialSegment b) has
    rw [initialSegment_nested hA.toLinearOrderOn.toIsStrictOrderOn hb has] at hn
    exact False.elim (hn h.symm)
  · exact he
  · have hbs : b ∈ˢ initialSegment r A a := mem_initialSegment.mpr ⟨hb, hba⟩
    have hn := not_isomorphic_initialSegment (hA.initialSegment a) hbs
    rw [initialSegment_nested hA.toLinearOrderOn.toIsStrictOrderOn ha hbs] at hn
    exact False.elim (hn h)

/-!
**Proposition.** An order isomorphism carries the segment below each
point onto the segment below its image. Consequently, two points of a
single well-order have isomorphic predecessor segments only when they
are equal.

<details class="proof" markdown="1">
<summary>Proof</summary>

If $z<x$, order preservation gives $f(z)<f(x)$. Conversely, if
$y<f(x)$, surjectivity gives $y=f(z)$ for some domain point $z$, and
order reflection gives $z<x$. Thus the original isomorphism restricts
to a bijection between precisely the two predecessor segments, preserving
and reflecting their orders.

Now suppose $A(a)\cong A(b)$ with $a<b$. Within $A(b)$, the segment
below $a$ is just $A(a)$, by transitivity. The supposed isomorphism
contradicts Lemma 2.7 for $A(b)$. The case $b<a$ is symmetric, so
linear comparison forces $a=b$.

</details>
-/

/-- **Source:** Jech, Chapter 2, pp. 18–19, Theorem 2.8, matching relation.
**Definition:** Two carrier points match when their predecessor segments are
order-isomorphic.
**Rationale:** The comparison graph pairs points with the same earlier order
type without presupposing ordinal representatives.
**Formalization:** The carrier bounds are included in the predicate. -/
def SegmentMatch (r s : V → V → Prop) (A B x y : V) : Prop :=
  x ∈ˢ A ∧ y ∈ˢ B ∧
    OrderIsomorphic r s (initialSegment r A x) (initialSegment s B y)

/-- **Source:** Jech, Chapter 2, pp. 18–19, Theorem 2.8, symmetric matching.
**Statement:** Matching predecessor segments can be read in the reverse
direction.
**Proof:** Reverse their order isomorphism.
**Formalization:** The two carriers and predicate relations are exchanged. -/
theorem SegmentMatch.symm {r s : V → V → Prop} {A B x y : V}
    (h : SegmentMatch r s A B x y) : SegmentMatch s r B A y x :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- **Source:** Jech, Chapter 2, pp. 18–19, Theorem 2.8, single-valued matching.
**Statement:** One point has at most one matching point in a fixed target
well-order.
**Proof:** Two matches would give isomorphic target segments; their cuts must
be equal.
**Formalization:** This proves functionality before constructing a value map. -/
theorem SegmentMatch.unique_right {r s : V → V → Prop} {A B x y z : V}
    (hB : IsWellOrderOn s B) (hy : SegmentMatch r s A B x y)
    (hz : SegmentMatch r s A B x z) : y = z :=
  initialSegments_isomorphic_eq hB hy.2.1 hz.2.1 (hy.2.2.symm.trans hz.2.2)

/-- **Source:** Jech, Chapter 2, pp. 18–19, Theorem 2.8, injective matching.
**Statement:** A target point has at most one matching point in a fixed
source well-order.
**Proof:** Apply single-valued matching in the reverse direction.
**Formalization:** This is the input-uniqueness condition for the graph. -/
theorem SegmentMatch.unique_left {r s : V → V → Prop} {A B x y z : V}
    (hA : IsWellOrderOn r A) (hx : SegmentMatch r s A B x z)
    (hy : SegmentMatch r s A B y z) : x = y :=
  hx.symm.unique_right hA hy.symm

/-- **Source:** Jech, Chapter 2, pp. 18–19, Theorem 2.8, predecessor matching.
**Statement:** Every predecessor of a matched point has a matching predecessor
of its partner.
**Proof:** Use an isomorphism between the two predecessor segments and restrict
it below the chosen predecessor.
**Formalization:** Nested-segment equalities identify the resulting restricted
carriers with their original predecessor sets. -/
theorem SegmentMatch.predecessor {r s : V → V → Prop} {A B x y z : V}
    (hA : IsWellOrderOn r A) (hB : IsWellOrderOn s B)
    (hxy : SegmentMatch r s A B x y) (hz : z ∈ˢ A) (hzx : r z x) :
    ∃ w, s w y ∧ SegmentMatch r s A B z w := by
  obtain ⟨f, hf⟩ := hxy.2.2
  have hzs : z ∈ˢ initialSegment r A x := mem_initialSegment.mpr ⟨hz, hzx⟩
  have hws := function_value_mem hf.1.1 hzs
  have hiso : OrderIsomorphic r s
      (initialSegment r (initialSegment r A x) z)
      (initialSegment s (initialSegment s B y) (value f z)) :=
    ⟨restrict f (initialSegment r (initialSegment r A x) z), hf.restrict_initialSegment hzs⟩
  rw [initialSegment_nested hA.toLinearOrderOn.toIsStrictOrderOn hxy.1 hzs,
    initialSegment_nested hB.toLinearOrderOn.toIsStrictOrderOn hxy.2.1 hws] at hiso
  exact ⟨value f z, (mem_initialSegment.mp hws).2,
    hz, (mem_initialSegment.mp hws).1, hiso⟩

/-- **Source:** Jech, Chapter 2, pp. 18–19, Theorem 2.8, increasing matching.
**Statement:** Matching points preserve strict order.
**Proof:** The later match supplies a predecessor match, and uniqueness
identifies it with the earlier given partner.
**Formalization:** This proof does not assume totality of the matching graph. -/
theorem SegmentMatch.preserves {r s : V → V → Prop} {A B x y x' y' : V}
    (hA : IsWellOrderOn r A) (hB : IsWellOrderOn s B)
    (hxy : SegmentMatch r s A B x y) (hxy' : SegmentMatch r s A B x' y')
    (hxx' : r x x') : s y y' := by
  obtain ⟨w, hwy', hxw⟩ := hxy'.predecessor hA hB hxy.1 hxx'
  have he : y = w := hxy.unique_right hB hxw
  exact he.symm ▸ hwy'

/-- **Source:** Jech, Chapter 2, pp. 18–19, Theorem 2.8, comparison graph.
**Definition:** The graph consists of carrier pairs whose predecessor
segments are isomorphic.
**Rationale:** The product of the carriers is a set bound for Separation.
**Formalization:** No collection of all well-orders or ordinals is used.
**Axiom note:** This graph uses bounded Separation and the Chapter 1 product. -/
noncomputable def orderMatchGraph (r s : V → V → Prop) (A B : V) : V :=
  sep (prod A B) (fun p => ∃ x y, p = kpair x y ∧
    OrderIsomorphic r s (initialSegment r A x) (initialSegment s B y))

/-- **Source:** Jech, Chapter 2, pp. 18–19, Theorem 2.8, graph membership.
**Statement:** A pair belongs to the comparison graph precisely when its
coordinates match.
**Proof:** Recover both coordinates from product and ordered-pair membership.
**Formalization:** This is the exact membership specification of the graph. -/
theorem kpair_mem_orderMatchGraph {r s : V → V → Prop} {A B x y : V} :
    kpair x y ∈ˢ orderMatchGraph r s A B ↔ SegmentMatch r s A B x y := by
  constructor
  · intro h
    obtain ⟨hprod, a, b, he, hiso⟩ := mem_sep.mp h
    obtain ⟨rfl, rfl⟩ := kpair_inj he
    obtain ⟨hx, hy⟩ := kpair_mem_prod.mp hprod
    exact ⟨hx, hy, hiso⟩
  · rintro ⟨hx, hy, hiso⟩
    exact mem_sep.mpr ⟨kpair_mem_prod.mpr ⟨hx, hy⟩, x, y, rfl, hiso⟩

/-- **Source:** Jech, Chapter 2, pp. 18–19, Theorem 2.8, comparison function.
**Statement:** When the target carrier is well-ordered, the comparison graph
is a function on its domain.
**Proof:** The graph is a relation and uniqueness of matching cuts gives
single-valuedness.
**Formalization:** Totality on the whole source carrier is not assumed. -/
theorem orderMatchGraph_isFunction {r s : V → V → Prop} {A B : V}
    (hB : IsWellOrderOn s B) : IsFunction (orderMatchGraph r s A B) := by
  refine ⟨(prod_isRelation A B).mono sep_subset, ?_⟩
  intro x y z hxy hxz
  exact (kpair_mem_orderMatchGraph.mp hxy).unique_right hB
    (kpair_mem_orderMatchGraph.mp hxz)

/-- **Source:** Jech, Chapter 2, pp. 18–19, Theorem 2.8, injectivity.
**Statement:** When the source is well-ordered, the comparison graph is
injective.
**Proof:** A shared target match makes the source cuts equal.
**Formalization:** Functionality is established independently. -/
theorem orderMatchGraph_isInjective {r s : V → V → Prop} {A B : V}
    (hA : IsWellOrderOn r A) : IsInjective (orderMatchGraph r s A B) := by
  intro x y z hxz hyz
  exact (kpair_mem_orderMatchGraph.mp hxz).unique_left hA
    (kpair_mem_orderMatchGraph.mp hyz)

/-- **Source:** Jech, Chapter 2, pp. 18–19, Theorem 2.8, domain bound.
**Statement:** Every member of the comparison graph's domain belongs to its
source carrier.
**Proof:** A witnessing graph pair contains that carrier bound.
**Formalization:** This does not require any order assumptions. -/
theorem orderMatchGraph_dom_subset (r s : V → V → Prop) (A B : V) :
    dom (orderMatchGraph r s A B) ⊆ˢ A := by
  intro x hx
  obtain ⟨y, hxy⟩ := mem_dom.mp hx
  exact (kpair_mem_orderMatchGraph.mp hxy).1

/-- **Source:** Jech, Chapter 2, pp. 18–19, Theorem 2.8, range bound.
**Statement:** Every member of the comparison graph's range belongs to its
target carrier.
**Proof:** A witnessing graph pair contains that carrier bound.
**Formalization:** This does not require any order assumptions. -/
theorem orderMatchGraph_ran_subset (r s : V → V → Prop) (A B : V) :
    ran (orderMatchGraph r s A B) ⊆ˢ B := by
  intro y hy
  obtain ⟨x, hxy⟩ := mem_ran.mp hy
  exact (kpair_mem_orderMatchGraph.mp hxy).2.1

/-- **Source:** Jech, Chapter 2, pp. 18–19, Theorem 2.8, matched portions.
**Statement:** The comparison graph is an order isomorphism between its
actual domain and actual range.
**Proof:** It is an injective function onto its range, and matching points
preserve comparison in either direction.
**Formalization:** Both carriers remain sets recovered from the graph. -/
theorem orderMatchGraph_isomorphism {r s : V → V → Prop} {A B : V}
    (hA : IsWellOrderOn r A) (hB : IsWellOrderOn s B) :
    IsOrderIsomorphism r s (dom (orderMatchGraph r s A B))
      (ran (orderMatchGraph r s A B)) (orderMatchGraph r s A B) := by
  have hfun : IsFunction (orderMatchGraph r s A B) := orderMatchGraph_isFunction hB
  refine ⟨⟨⟨hfun, rfl, fun _ hy => hy⟩, orderMatchGraph_isInjective hA, rfl⟩, ?_⟩
  intro x hx y hy
  have hxm := kpair_mem_orderMatchGraph.mp (pair_value_mem hfun hx)
  have hym := kpair_mem_orderMatchGraph.mp (pair_value_mem hfun hy)
  exact ⟨hxm.preserves hA hB hym, hxm.symm.preserves hB hA hym.symm⟩

/-!
## Why the matching stops at an initial segment

Call $D\subseteq A$ **downward closed** when every predecessor of a
member of $D$ also belongs to $D$. This permits $D=A$.

**Proposition.** A downward-closed subset of a well-order is either
the whole carrier or the initial segment below its least omitted point.
The domain and range of the comparison graph are downward closed in
their respective carriers.

<details class="proof" markdown="1">
<summary>Proof</summary>

If a downward-closed subset $D$ is proper, let $a$ be the least point
of $A\setminus D$. Every earlier point belongs to $D$, by minimality.
No point of $D$ can equal $a$ or lie after $a$, because downward closure
would then force $a\in D$. Thus $D=A(a)$.

For the matching graph, suppose $x$ has been matched with $y$ and
$z<x$. An isomorphism $A(x)\to B(y)$ takes $z$ to some $w<y$.
Its restriction below $z$ matches $A(z)$ with $B(w)$, so $z$ also
lies in the domain of the matching graph. This proves downward closure
of the domain. Reading the matching relation in reverse proves the
same property for its range.

</details>
-/

/-- **Source:** Jech, Chapter 2, p. 19, proof of Theorem 2.8.
**Definition:** A carrier subset is downward closed if it contains every
carrier predecessor of each of its members.
**Rationale:** This describes a full initial portion, including the whole
carrier as a possible case.
**Formalization:** It does not require a cutting point to exist. -/
def IsDownwardClosed (r : V → V → Prop) (A D : V) : Prop :=
  D ⊆ˢ A ∧ ∀ x, x ∈ˢ D → ∀ y, y ∈ˢ A → r y x → y ∈ˢ D

/-- **Source:** Jech, Chapter 2, p. 19, proof of Theorem 2.8.
**Statement:** A downward-closed subset of a well-order is the whole carrier
or the segment below one of its members.
**Proof:** In the proper case choose the least omitted point. Its predecessors
are included, and downward closure excludes every later point.
**Formalization:** The excluded set is specified by a bounded predicate. -/
theorem downwardClosed_eq_or_initialSegment {r : V → V → Prop} {A D : V}
    (hA : IsWellOrderOn r A) (hD : IsDownwardClosed r A D) :
    D = A ∨ ∃ a, a ∈ˢ A ∧ D = initialSegment r A a := by
  classical
  by_cases he : D = A
  · exact Or.inl he
  · have hex : ∃ a, a ∈ˢ A ∧ ¬ a ∈ˢ D := by
      apply Classical.byContradiction
      intro hnone
      apply he
      apply Subset.antisymm hD.1
      intro x hx
      apply Classical.byContradiction
      intro hnot
      exact hnone ⟨x, hx, hnot⟩
    obtain ⟨a, ha, hnot, hleast⟩ := hA.least_of_predicate (fun x => ¬ x ∈ˢ D) hex
    refine Or.inr ⟨a, ha, Subset.antisymm ?_ ?_⟩
    · intro x hx
      have hxA := hD.1 x hx
      rcases hA.trichotomy hxA ha with hxa | heq | hax
      · exact mem_initialSegment.mpr ⟨hxA, hxa⟩
      · exact False.elim (hnot (heq ▸ hx))
      · exact False.elim (hnot (hD.2 x hx a ha hax))
    · intro x hx
      obtain ⟨hxA, hxa⟩ := mem_initialSegment.mp hx
      apply Classical.byContradiction
      intro hnotx
      rcases hleast x hxA hnotx with heq | hax
      · rw [heq] at hxa
        exact hA.irrefl ha hxa
      · exact hA.irrefl ha (hA.trans ha hxA ha hax hxa)

/-- **Source:** Jech, Chapter 2, p. 19, proof of Theorem 2.8.
**Statement:** The domain of the comparison graph is downward closed in the
source well-order.
**Proof:** Every predecessor of a matched point receives a predecessor match.
**Formalization:** The proof retains graph membership as the domain witness. -/
theorem orderMatchGraph_dom_downward {r s : V → V → Prop} {A B : V}
    (hA : IsWellOrderOn r A) (hB : IsWellOrderOn s B) :
    IsDownwardClosed r A (dom (orderMatchGraph r s A B)) := by
  refine ⟨orderMatchGraph_dom_subset r s A B, ?_⟩
  intro x hx z hz hzx
  obtain ⟨y, hxy⟩ := mem_dom.mp hx
  obtain ⟨w, _, hzw⟩ := (kpair_mem_orderMatchGraph.mp hxy).predecessor hA hB hz hzx
  exact mem_dom.mpr ⟨w, kpair_mem_orderMatchGraph.mpr hzw⟩

/-- **Source:** Jech, Chapter 2, p. 19, proof of Theorem 2.8.
**Statement:** The range of the comparison graph is downward closed in the
target well-order.
**Proof:** Apply predecessor matching with source and target reversed.
**Formalization:** No separate inverse comparison graph is required. -/
theorem orderMatchGraph_ran_downward {r s : V → V → Prop} {A B : V}
    (hA : IsWellOrderOn r A) (hB : IsWellOrderOn s B) :
    IsDownwardClosed s B (ran (orderMatchGraph r s A B)) := by
  refine ⟨orderMatchGraph_ran_subset r s A B, ?_⟩
  intro y hy z hz hzy
  obtain ⟨x, hxy⟩ := mem_ran.mp hy
  obtain ⟨w, _, hzw⟩ := (kpair_mem_orderMatchGraph.mp hxy).symm.predecessor hB hA hz hzy
  exact mem_ran.mpr ⟨w, kpair_mem_orderMatchGraph.mpr hzw.symm⟩

/-- **Source:** Jech, Chapter 2, pp. 18–19, Theorem 2.8, proper comparison.
**Definition:** The first structure is isomorphic to a point-initial segment
of the second.
**Rationale:** This expresses strict comparison of their well-ordered lengths.
**Formalization:** The endpoint is explicitly a member of the target carrier. -/
def InitialSegmentIsomorphic (r s : V → V → Prop) (A B : V) : Prop :=
  ∃ b, b ∈ˢ B ∧ OrderIsomorphic r s A (initialSegment s B b)

/-- **Source:** Jech, Chapter 2, pp. 18–19, Theorem 2.8, exhaustion argument.
**Statement:** Two well-orders are isomorphic, or one is isomorphic to a
proper initial segment of the other.
**Proof:** The comparison graph matches downward-closed portions. If both
were proper, their least omitted points would themselves match, a contradiction.
**Formalization:** This is the exhaustive part; mutual exclusion is proved
separately before the final exactly-one formulation. -/
theorem wellOrder_comparable {r s : V → V → Prop} {A B : V}
    (hA : IsWellOrderOn r A) (hB : IsWellOrderOn s B) :
    OrderIsomorphic r s A B ∨ InitialSegmentIsomorphic r s A B ∨
      InitialSegmentIsomorphic s r B A := by
  let f := orderMatchGraph r s A B
  have hiso : IsOrderIsomorphism r s (dom f) (ran f) f := orderMatchGraph_isomorphism hA hB
  rcases downwardClosed_eq_or_initialSegment hA (orderMatchGraph_dom_downward hA hB)
      with hdom | ⟨a, ha, hdom⟩
  · rcases downwardClosed_eq_or_initialSegment hB (orderMatchGraph_ran_downward hA hB)
        with hran | ⟨b, hb, hran⟩
    · change dom f = A at hdom
      change ran f = B at hran
      rw [hdom, hran] at hiso
      exact Or.inl ⟨f, hiso⟩
    · change dom f = A at hdom
      change ran f = initialSegment s B b at hran
      rw [hdom, hran] at hiso
      exact Or.inr (Or.inl ⟨b, hb, f, hiso⟩)
  · rcases downwardClosed_eq_or_initialSegment hB (orderMatchGraph_ran_downward hA hB)
        with hran | ⟨b, hb, hran⟩
    · change dom f = initialSegment r A a at hdom
      change ran f = B at hran
      rw [hdom, hran] at hiso
      exact Or.inr (Or.inr ⟨a, ha, Jech.Chapter01.inverse f, hiso.inverse⟩)
    · change dom f = initialSegment r A a at hdom
      change ran f = initialSegment s B b at hran
      have hm : SegmentMatch r s A B a b := by
        refine ⟨ha, hb, f, ?_⟩
        rw [hdom, hran] at hiso
        exact hiso
      have ham : a ∈ˢ dom f := mem_dom.mpr ⟨b, kpair_mem_orderMatchGraph.mpr hm⟩
      rw [hdom] at ham
      exact False.elim (hA.irrefl ha (mem_initialSegment.mp ham).2)

/-- **Source:** Jech, Chapter 2, p. 19, mutual exclusion in Theorem 2.8.
**Statement:** Being isomorphic to a proper initial segment is transitive
when the final carrier is well-ordered.
**Proof:** Restrict the second isomorphism at the cutting point supplied by
the first, identify its nested target segment, and compose.
**Formalization:** The new cutting point is the image of the old one. -/
theorem InitialSegmentIsomorphic.trans {r s t : V → V → Prop} {A B C : V}
    (hC : IsWellOrderOn t C) (hAB : InitialSegmentIsomorphic r s A B)
    (hBC : InitialSegmentIsomorphic s t B C) : InitialSegmentIsomorphic r t A C := by
  obtain ⟨b, hb, f, hf⟩ := hAB
  obtain ⟨c, hc, g, hg⟩ := hBC
  have hgb := function_value_mem hg.1.1 hb
  have hres := hg.restrict_initialSegment hb
  rw [initialSegment_nested hC.toLinearOrderOn.toIsStrictOrderOn hc hgb] at hres
  refine ⟨value g b, (mem_initialSegment.mp hgb).1, ?_⟩
  exact (show OrderIsomorphic r s A (initialSegment s B b) from ⟨f, hf⟩).trans
    ⟨restrict g (initialSegment s B b), hres⟩

/-- **Source:** Jech, Chapter 2, pp. 18–19, Lemma 2.7 and Theorem 2.8.
**Statement:** A well-order is not strictly shorter than itself in the
initial-segment comparison.
**Proof:** Unpack the cutting point and apply Lemma 2.7.
**Formalization:** This reformulates the earlier obstruction in the comparison
predicate used by the trichotomy theorem. -/
theorem not_initialSegmentIsomorphic_self {r : V → V → Prop} {A : V}
    (hA : IsWellOrderOn r A) : ¬ InitialSegmentIsomorphic r r A A := by
  rintro ⟨a, ha, h⟩
  exact not_isomorphic_initialSegment hA ha h

/-- **Source:** Jech, Chapter 2, p. 19, Theorem 2.8, first exclusivity pair.
**Statement:** Two isomorphic well-orders cannot also have the first
isomorphic to a proper initial segment of the second.
**Proof:** Compose the inverse full isomorphism with the segment isomorphism
to contradict the target's initial-segment obstruction.
**Formalization:** Only the target well-order is needed for this exclusion. -/
theorem not_isomorphic_and_initialSegment {r s : V → V → Prop} {A B : V}
    (hB : IsWellOrderOn s B) :
    ¬ (OrderIsomorphic r s A B ∧ InitialSegmentIsomorphic r s A B) := by
  rintro ⟨hiso, b, hb, hshort⟩
  exact not_isomorphic_initialSegment hB hb (hiso.symm.trans hshort)

/-- **Source:** Jech, Chapter 2, p. 19, Theorem 2.8, second exclusivity pair.
**Statement:** Two isomorphic well-orders cannot also have the second
isomorphic to a proper initial segment of the first.
**Proof:** Compose the full isomorphism with the segment isomorphism.
**Formalization:** Only the first well-order is needed for this exclusion. -/
theorem not_isomorphic_and_reverse_initialSegment {r s : V → V → Prop} {A B : V}
    (hA : IsWellOrderOn r A) :
    ¬ (OrderIsomorphic r s A B ∧ InitialSegmentIsomorphic s r B A) := by
  rintro ⟨hiso, a, ha, hshort⟩
  exact not_isomorphic_initialSegment hA ha (hiso.trans hshort)

/-- **Source:** Jech, Chapter 2, p. 19, Theorem 2.8, third exclusivity pair.
**Statement:** Two well-orders cannot each be isomorphic to a proper initial
segment of the other.
**Proof:** Transitivity would make the first shorter than itself.
**Formalization:** The transitivity lemma constructs the composite segment
witness explicitly. -/
theorem not_initialSegment_both {r s : V → V → Prop} {A B : V}
    (hA : IsWellOrderOn r A) :
    ¬ (InitialSegmentIsomorphic r s A B ∧ InitialSegmentIsomorphic s r B A) := by
  rintro ⟨hAB, hBA⟩
  exact not_initialSegmentIsomorphic_self hA (hAB.trans hA hBA)

/-!
## The comparison theorem

**Theorem 2.8.** If $A$ and $B$ are well-ordered sets, exactly one of
the following statements holds:

1. $A$ and $B$ are isomorphic.
2. $A$ is isomorphic to an initial segment of $B$.
3. $B$ is isomorphic to an initial segment of $A$.

Here an initial segment is cut at a member of its carrier, so the
second and third cases are proper comparisons.

<details class="proof" markdown="1">
<summary>Proof</summary>

Let $f$ be the graph matching points whose predecessor segments are
isomorphic. We have proved that it is an isomorphism between its domain
$D$ and its range $E$, and that these are downward-closed portions of
$A$ and $B$.

If both portions were proper, they would have the form $D=A(a)$ and
$E=B(b)$ for their least omitted points. But $f$ itself would then be
an isomorphism between $A(a)$ and $B(b)$. By the definition of the
matching graph, $(a,b)$ would belong to $f$, contradicting $a\notin D$.
Thus at least one portion is the whole of its carrier. If both are whole,
$f$ witnesses the first case. If only $D=A$, it witnesses the second.
If only $E=B$, its inverse witnesses the third.

For exclusivity, a full isomorphism together with either proper comparison
would give a well-order isomorphic to one of its own proper initial
segments. Two opposite proper comparisons lead to the same contradiction:
restrict one isomorphism at the other's cutting point and compose.
Lemma 2.7 excludes each possibility. Thus one case holds and no pair of
cases can hold together.

</details>

We say that isomorphic well-orders have the same **order type**. The
comparison theorem shows that their possible lengths line up in a linear
order. The next construction will represent each length by a particular
set, its ordinal number, rather than leaving it as an informal collection
of isomorphic arrangements.
-/

/-- **Source:** Jech, Chapter 2, pp. 18–19, Theorem 2.8.
**Statement:** Exactly one of full isomorphism, an isomorphism from the first
well-order to a proper initial segment of the second, or the reverse proper
comparison holds.
**Proof:** The predecessor-matching graph exhausts at least one carrier;
Lemma 2.7 excludes simultaneous alternatives.
**Formalization:** Exactly one is written as an exhaustive disjunction and
all three pairwise exclusions. Every map witness is a set-coded graph.
**Axiom note:** The construction uses Separation inside a Cartesian product;
it does not use ordinal representatives, transfinite recursion, or Regularity. -/
theorem wellOrder_comparison {r s : V → V → Prop} {A B : V}
    (hA : IsWellOrderOn r A) (hB : IsWellOrderOn s B) :
    (OrderIsomorphic r s A B ∨ InitialSegmentIsomorphic r s A B ∨
      InitialSegmentIsomorphic s r B A) ∧
    ¬ (OrderIsomorphic r s A B ∧ InitialSegmentIsomorphic r s A B) ∧
    ¬ (OrderIsomorphic r s A B ∧ InitialSegmentIsomorphic s r B A) ∧
    ¬ (InitialSegmentIsomorphic r s A B ∧ InitialSegmentIsomorphic s r B A) :=
  ⟨wellOrder_comparable hA hB, not_isomorphic_and_initialSegment hB,
    not_isomorphic_and_reverse_initialSegment hA, not_initialSegment_both hA⟩

/-- **Source:** Jech, Chapter 2, pp. 18–19, Theorem 2.8, internal relation form.
**Statement:** The same exactly-one comparison holds for two relations which
are themselves sets of ordered pairs and well-order their carriers.
**Proof:** Apply the predicate theorem to the exact pair-membership relations.
**Formalization:** Carriers, ordering relations, and isomorphism witnesses all
belong to the original ConLeche set universe. -/
theorem setWellOrder_comparison {R S A B : V}
    (hA : IsSetWellOrderOn R A) (hB : IsSetWellOrderOn S B) :
    (OrderIsomorphic (RelationHolds R) (RelationHolds S) A B ∨
      InitialSegmentIsomorphic (RelationHolds R) (RelationHolds S) A B ∨
      InitialSegmentIsomorphic (RelationHolds S) (RelationHolds R) B A) ∧
    ¬ (OrderIsomorphic (RelationHolds R) (RelationHolds S) A B ∧
      InitialSegmentIsomorphic (RelationHolds R) (RelationHolds S) A B) ∧
    ¬ (OrderIsomorphic (RelationHolds R) (RelationHolds S) A B ∧
      InitialSegmentIsomorphic (RelationHolds S) (RelationHolds R) B A) ∧
    ¬ (InitialSegmentIsomorphic (RelationHolds R) (RelationHolds S) A B ∧
      InitialSegmentIsomorphic (RelationHolds S) (RelationHolds R) B A) :=
  wellOrder_comparison hA.2 hB.2

end Jech.Chapter02
