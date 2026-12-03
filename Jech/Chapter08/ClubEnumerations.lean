import Jech.Chapter08.ClosurePoints

/-!
# Normal enumerations of clubs

## Increasing maps that respect limits

A function from $\kappa$ to itself is **normal** when it is
strictly increasing and continuous at every positive limit below
$\kappa$. Continuity means that the value at a limit is the
supremum of the earlier values. The function is an actual internal
graph; an earlier-value graph records its restriction for the
displayed supremum equation.

Normal maps and clubs are two descriptions of the same ordinal
geometry. A normal map has club range. Conversely, every club
in a regular cardinal has a unique increasing continuous
enumeration with that cardinal as its domain.

<details class="proof" markdown="1">
<summary>Why a normal map has club range</summary>

Every strictly increasing ordinal map is at least its argument.
One can see this by comparing the order type of the values before
an index with the value at that index. Therefore its range is
unbounded at a limit domain.

Let $\beta$ be a positive limit point of the range. Take the
least index $j$ whose value is at least $\beta$. Such an index
exists because the value at $\beta$ is at least $\beta$.
Earlier values are below $\beta$, and the limit-point property
makes them cofinal in $\beta$. The index $j$ can be neither
zero nor a successor, since either case would leave a last earlier
value. Thus $j$ is a positive limit and continuity gives
$f(j)=\beta$, putting the limit point back in the range.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, normal functions on k, p.92.
**Definition:** A normal internal self-map of an ordinal is strictly increasing and has each positive limit value equal to the supremum of its earlier values.
**Rationale:** This is the bounded-domain version of Chapter 2's normal class functions.
**Formalization:** Stores the actual function graph and uses an exact earlier-value graph at each limit. -/
structure IsNormalOn (f k : V) : Prop where
  ordinal : IsOrdinal k
  function : IsFunctionFrom f k k
  strict : ∀ i, i ∈ˢ k → ∀ j, j ∈ˢ k → i ∈ˢ j → value f i ∈ˢ value f j
  continuous : ∀ a, a ∈ˢ k → IsLimitOrdinal a → a ≠ empty →
    value f a = sequenceSup (graph a (value f))

private theorem ordinal_le_lt_mem {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | h
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc h

/-- **Source:** Jech, Chapter 8, unboundedness of a normal range, p.92.
**Statement:** A strictly increasing self-map of an ordinal is at least its argument at every domain position.
**Proof:** The earlier domain is order-embedded in the value at that position, so its order type is at most that value.
**Formalization:** Uses the proved internal order-type comparison theorem and requires no continuity assumption. -/
theorem increasing_self_extensive {k f a : V} (hk : IsOrdinal k)
    (hf : IsFunctionFrom f k k)
    (hs : ∀ i, i ∈ˢ k → ∀ j, j ∈ˢ k → i ∈ˢ j → value f i ∈ˢ value f j)
    (ha : a ∈ˢ k) : a ⊆ˢ value f a := by
  have hao := hk.mem ha
  have h := orderType_le_of_increasing_assignment hao.wellOrder
    (hk.mem (function_value_mem hf ha)) (value f)
    (fun i hi => hs i (hk.transitive _ _ ha hi) a ha hi)
    (fun i hi j hj hij => hs i (hk.transitive _ _ ha hi) j (hk.transitive _ _ ha hj) hij)
  rwa [orderType_ordinal hao] at h

/-- **Source:** Jech, Chapter 8, normal maps and unbounded ranges, p.92.
**Statement:** Every normal map is at least its argument.
**Proof:** Apply the strictly increasing self-map comparison.
**Formalization:** The comparison is internal ordinal inclusion. -/
theorem IsNormalOn.extensive {k f a : V} (hf : IsNormalOn f k) (ha : a ∈ˢ k) :
    a ⊆ˢ value f a := increasing_self_extensive hf.ordinal hf.function hf.strict ha

/-- **Source:** Jech, Chapter 8, increasing normal enumerations, p.92.
**Statement:** Strict comparison of values of a normal map is equivalent to strict comparison of their indices.
**Proof:** Increasingness gives one direction; ordinal trichotomy excludes equality and reversal in the other.
**Formalization:** Both indices are restricted to the actual graph domain. -/
theorem IsNormalOn.lt_iff {k f i j : V} (hf : IsNormalOn f k)
    (hi : i ∈ˢ k) (hj : j ∈ˢ k) : i ∈ˢ j ↔ value f i ∈ˢ value f j := by
  refine ⟨hf.strict i hi j hj, ?_⟩
  intro h
  rcases (hf.ordinal.mem hi).trichotomy (hf.ordinal.mem hj) with hij | he | hji
  · exact hij
  · exact ((hf.ordinal.mem (function_value_mem hf.function hj)).not_mem_self (he ▸ h)).elim
  · exact ((hf.ordinal.mem (function_value_mem hf.function hi)).mem_asymm
      (hf.strict j hj i hi hji) h).elim

/-- **Source:** Jech, Chapter 8, club range of a normal function, p.92.
**Statement:** The range of a normal self-map of a limit ordinal is club.
**Proof:** Extensiveness gives unboundedness; the least index reaching a positive range limit point is a positive limit index, where continuity identifies its value with that point.
**Formalization:** All least indices and range witnesses are internal; regularity is unnecessary for this direction. -/
theorem IsNormalOn.range_isClub {k f : V} (hf : IsNormalOn f k)
    (hk : IsLimitOrdinal k) : IsClub k (ran f) := by
  refine ⟨⟨hf.function.2.2, ?_⟩, ?_⟩
  · intro b hbk hp
    let j := ordinalLeast k (fun i => b ⊆ˢ value f i)
    have hj := ordinalLeast_spec hk.1 (fun i => b ⊆ˢ value f i) ⟨b, hbk, hf.extensive hbk⟩
    have hjo := hk.1.mem hj.1
    have hbo := hk.1.mem hbk
    have hprior : ∀ i, i ∈ˢ j → value f i ∈ˢ b := by
      intro i hij
      have hik := hk.1.transitive _ _ hj.1 hij
      have hfiO := hk.1.mem (function_value_mem hf.function hik)
      rcases hfiO.trichotomy hbo with h | he | h
      · exact h
      · rcases hj.2.2 i hik (he.symm ▸ Subset.refl b) with he' | hji
        · have hiEq : i = j := he'
          exact (hjo.not_mem_self ((congrArg (fun z => z ∈ˢ j) hiEq).mp hij)).elim
        · exact (hjo.mem_asymm hij hji).elim
      · rcases hj.2.2 i hik (hfiO.subset_of_mem h) with he | hji
        · have hiEq : i = j := he
          exact (hjo.not_mem_self ((congrArg (fun z => z ∈ˢ j) hiEq).mp hij)).elim
        · exact (hjo.mem_asymm hij hji).elim
    have habove : ∀ x, x ∈ˢ b → ∃ i, i ∈ˢ j ∧ x ∈ˢ value f i := by
      intro x hx
      obtain ⟨y, hyR, hyb, hxy⟩ := (isLimitPoint_iff_above hp.1 hp.2.1).mp hp x hx
      obtain ⟨i, hip⟩ := mem_ran.mp hyR
      have hik := hf.function.2.1 ▸ mem_dom.mpr ⟨y, hip⟩
      have hv := value_eq_of_pair hf.function.1 hip
      have hiy : value f i ∈ˢ value f j := hj.2.1 _ (hv.symm ▸ hyb)
      exact ⟨i, (hf.lt_iff hik hj.1).mpr hiy, hv.symm ▸ hxy⟩
    have hjn : j ≠ empty := by
      obtain ⟨i, hi, _⟩ := habove empty (hbo.zero_mem_iff.mpr hp.2.1)
      exact ne_empty_of_mem hi
    have hjl : IsLimitOrdinal j := hjo.limit_iff_succ_closed.mpr (by
      intro i hi
      obtain ⟨t, ht, hit⟩ := habove (value f i) (hprior i hi)
      have hik := hk.1.transitive _ _ hj.1 hi
      have htk := hk.1.transitive _ _ hj.1 ht
      have hit' := (hf.lt_iff hik htk).mpr hit
      exact ordinal_le_lt_mem (hjo.mem hi).succ (hjo.mem ht) hjo
        ((hjo.mem ht).succ_subset_iff.mpr hit') ht)
    have he : sequenceSup (graph j (value f)) = b := by
      rw [sequenceSup_graph]
      apply Subset.antisymm
      · apply union_subset_iff.mpr
        intro y hy
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
        exact hbo.subset_of_mem (hprior i hi)
      · intro x hx
        obtain ⟨i, hi, hxi⟩ := habove x hx
        exact mem_sUnion.mpr ⟨value f i, mem_image.mpr ⟨i, hi, rfl⟩, hxi⟩
    have hv : value f j = b := (hf.continuous j hj.1 hjl hjn).trans he
    exact hv ▸ value_mem_ran hf.function.1 (hf.function.2.1.symm ▸ hj.1)
  · apply (cofinalSubset_iff_above hk.1 hf.function.2.2).mpr
    intro a ha
    have hs := hk.succ_mem ha
    exact ⟨value f (vsucc a), value_mem_ran hf.function.1 (hf.function.2.1.symm ▸ hs),
      hf.extensive hs a (self_mem_vsucc a)⟩

/-!
## Every club has one normal enumeration

The inherited order on a club $C\subseteq\kappa$ is a
well-order. Its order type is at most $\kappa$ because it is a
subset of that ordinal. It also has cardinality $\kappa$,
because a cofinal subset of a regular cardinal cannot be smaller.
The initiality of the cardinal forces its order type to be
exactly $\kappa$. The inverse order-type map therefore gives
an actual increasing bijection from $\kappa$ onto $C$.

<details class="proof" markdown="1">
<summary>Continuity and uniqueness of the enumeration</summary>

At a positive limit index $a$, let $b$ be the supremum of the
earlier enumeration values. It is at most the value at $a$.
If it were strictly smaller, closedness would put $b$ in $C$,
so $b$ itself would appear at some earlier index $i<a$.
Since $a$ is a limit, there is a later index still below $a$;
its larger value contradicts $b$ being the supremum. Hence the
value at $a$ equals the earlier supremum.

Any normal map onto $C$ is an order isomorphism. Two order
isomorphisms from the same well-order onto the same ordered set
are equal by the rigidity theorem from Chapter 2. Uniqueness
therefore concerns equality of the full internal graphs.

</details>
-/

/-- **Source:** Jech, Chapter 8, continuity of the increasing club enumeration, p.92.
**Statement:** An increasing bijection from an ordinal onto a closed subset of that ordinal is normal as a self-map.
**Proof:** The earlier supremum is at most the current value; if smaller, closedness and surjectivity would make it an earlier value with a later value still below the limit index, a contradiction.
**Formalization:** Uses the exact order-isomorphism graph and proves continuity through internal earlier-value graphs. -/
theorem orderIsomorphism_normal_of_closed {k C f : V} (hk : IsOrdinal k)
    (hC : IsClosedIn k C) (hf : IsOrderIsomorphism Mem Mem k C f) : IsNormalOn f k := by
  classical
  have hmap : IsFunctionFrom f k k :=
    ⟨hf.1.1.1, hf.1.1.2.1, Subset.trans hf.1.1.2.2 hC.subset⟩
  have hs : ∀ i, i ∈ˢ k → ∀ j, j ∈ˢ k → i ∈ˢ j → value f i ∈ˢ value f j :=
    fun i hi j hj hij => (hf.2 i hi j hj).mp hij
  refine ⟨hk, hmap, hs, ?_⟩
  intro a ha hl hn
  let q := graph a (value f)
  have hq : IsFunctionFrom q a (value f a) := graph_isFunctionFrom
    (fun i hi => hs i (hk.transitive _ _ ha hi) a ha hi)
  have hvaO := hk.mem (function_value_mem hmap ha)
  have hsup := ordinal_sup_of_function hvaO hq
  by_cases he : sequenceSup q = value f a
  · exact he.symm
  have hlt := hsup.1.mem_of_subset_of_ne hvaO hsup.2 he
  have hqC : IsFunctionFrom q a C := graph_isFunctionFrom
    (fun i hi => function_value_mem hf.1.1 (hk.transitive _ _ ha hi))
  have hbk := hk.transitive _ _ (function_value_mem hmap ha) hlt
  have hbC := hC.sequenceSup_mem hk hqC hn hbk
  obtain ⟨i, hip⟩ := mem_ran.mp (hf.1.2.2.symm ▸ hbC)
  have hik := hf.1.1.2.1 ▸ mem_dom.mpr ⟨sequenceSup q, hip⟩
  have hval := value_eq_of_pair hf.1.1.1 hip
  have hia := (hf.2 i hik a ha).mpr (hval.symm ▸ hlt)
  have hsi := hl.succ_mem hia
  have hsub := value_subset_sequenceSup hq.1 (hq.2.1.symm ▸ hsi)
  change value (graph a (value f)) (vsucc i) ⊆ˢ sequenceSup q at hsub
  rw [value_graph_on a _ hsi] at hsub
  have hself := hsub (value f i) (hs i hik (vsucc i)
    (hk.transitive _ _ ha hsi) (self_mem_vsucc i))
  exact (hsup.1.not_mem_self (hval ▸ hself)).elim

/-- **Source:** Jech, Chapter 8, domain of the increasing club enumeration, p.92.
**Statement:** A club in a regular cardinal has that cardinal as its inherited ordinal order type.
**Proof:** Subset order type is at most the cardinal, while regular unboundedness gives the full cardinality; initiality rules out a smaller order type.
**Formalization:** Composes actual order-type and cofinal-subset bijections. -/
theorem club_orderType {k C : V} (hk : IsRegularCardinal k) (hC : IsClub k C) :
    orderType Mem C = k := by
  have hW := hk.1.ordinal.wellOrder.mono hC.subset
  have htype := orderType_isOrdinal hW
  have hle := orderType_subset_ordinal_le hk.1.ordinal hC.subset
  have hCt : EquinumerousSets C (orderType Mem C) :=
    ⟨orderTypeMap Mem C, (orderTypeMap_isomorphism hW).1⟩
  have htk := hCt.symm.trans (regular_unbounded_equinumerous hk hC.unbounded)
  rcases (htype.subset_iff hk.1.ordinal).mp hle with he | hlt
  · exact he
  · exact (hk.1.2 _ hlt htk.symm).elim

/-- **Source:** Jech, Chapter 8, unique normal enumeration of a club, p.92.
**Definition:** The canonical club enumeration is the inverse of its inherited order-type map.
**Rationale:** A well-order already determines its enumeration uniquely, without arbitrary choices.
**Formalization:** The enumeration is an internal inverse relation; theorems identify its domain with the ambient regular cardinal. -/
noncomputable def clubEnumeration (C : V) : V :=
  Jech.Chapter01.inverse (orderTypeMap Mem C)

/-- **Source:** Jech, Chapter 8, normal enumeration of a club, p.92.
**Statement:** The canonical enumeration is an order isomorphism from the ambient regular cardinal onto the club.
**Proof:** Invert the order-type isomorphism and use the proved equality of the club's order type with the cardinal.
**Formalization:** Supplies the actual bijection graph and both directions of order preservation. -/
theorem clubEnumeration_isomorphism {k C : V} (hk : IsRegularCardinal k)
    (hC : IsClub k C) : IsOrderIsomorphism Mem Mem k C (clubEnumeration C) := by
  have h := (orderTypeMap_isomorphism (hk.1.ordinal.wellOrder.mono hC.subset)).inverse
  rwa [club_orderType hk hC] at h

/-- **Source:** Jech, Chapter 8, continuity of the club enumeration, p.92.
**Statement:** The canonical club enumeration is a normal self-map of the ambient regular cardinal.
**Proof:** An increasing bijection onto the closed club is normal by the supremum argument.
**Formalization:** The resulting self-map uses the club subset inclusion for its codomain bound. -/
theorem clubEnumeration_normal {k C : V} (hk : IsRegularCardinal k)
    (hC : IsClub k C) : IsNormalOn (clubEnumeration C) k :=
  orderIsomorphism_normal_of_closed hk.1.ordinal hC.toIsClosedIn (clubEnumeration_isomorphism hk hC)

/-- **Source:** Jech, Chapter 8, enumeration range, p.92.
**Statement:** The range of the canonical enumeration is exactly the given club.
**Proof:** Read surjectivity from the order isomorphism.
**Formalization:** The conclusion is equality of internal sets. -/
theorem clubEnumeration_range {k C : V} (hk : IsRegularCardinal k)
    (hC : IsClub k C) : ran (clubEnumeration C) = C :=
  (clubEnumeration_isomorphism hk hC).1.2.2

/-- **Source:** Jech, Chapter 8, uniqueness of the normal enumeration, p.92.
**Statement:** A normal self-map is an order isomorphism onto its range.
**Proof:** Strict increase gives graph injectivity and reflects order; the range gives surjectivity by definition.
**Formalization:** No alternate representation of the range or map is introduced. -/
theorem IsNormalOn.isomorphism_range {k f : V} (hf : IsNormalOn f k) :
    IsOrderIsomorphism Mem Mem k (ran f) f := by
  refine ⟨⟨⟨hf.function.1, hf.function.2.1, Subset.refl _⟩, ?_, rfl⟩,
    fun i hi j hj => hf.lt_iff hi hj⟩
  intro i j z hip hjp
  have hi := hf.function.2.1 ▸ mem_dom.mpr ⟨z, hip⟩
  have hj := hf.function.2.1 ▸ mem_dom.mpr ⟨z, hjp⟩
  have he := (value_eq_of_pair hf.function.1 hip).trans (value_eq_of_pair hf.function.1 hjp).symm
  rcases (hf.ordinal.mem hi).trichotomy (hf.ordinal.mem hj) with hij | hij | hji
  · have h := hf.strict i hi j hj hij
    rw [he] at h
    exact ((hf.ordinal.mem (function_value_mem hf.function hj)).not_mem_self h).elim
  · exact hij
  · have h := hf.strict j hj i hi hji
    rw [he] at h
    exact ((hf.ordinal.mem (function_value_mem hf.function hj)).not_mem_self h).elim

/-- **Source:** Jech, Chapter 8, unique normal enumeration, p.92.
**Statement:** Exactly one normal internal self-map enumerates a given club in a regular cardinal.
**Proof:** The inverse order-type map supplies existence; rigidity identifies every other normal map onto the club with it.
**Formalization:** Uniqueness is literal graph equality and does not use a choice principle. -/
theorem club_normal_enumeration_unique {k C : V} (hk : IsRegularCardinal k)
    (hC : IsClub k C) : ∃ f, IsNormalOn f k ∧ ran f = C ∧
      ∀ g, IsNormalOn g k → ran g = C → g = f := by
  refine ⟨clubEnumeration C, clubEnumeration_normal hk hC, clubEnumeration_range hk hC, ?_⟩
  intro f hf hr
  have hi := hf.isomorphism_range
  rw [hr] at hi
  exact order_isomorphism_unique hk.1.ordinal.wellOrder hi (clubEnumeration_isomorphism hk hC)

/-!
## Exercise 8.1: fixed points of a normal self-map

**Statement.** The fixed points of a normal function
$f:\kappa\to\kappa$ form a club in regular uncountable
$\kappa$.

Normality combines two inequalities at a positive limit closure
point. Increasingness gives $\alpha\leq f(\alpha)$;
continuity and closure of earlier values give
$f(\alpha)\leq\alpha$. Their agreement makes the point
fixed.

<details class="proof" markdown="1">
<summary>Solution</summary>

Exercise 8.2 supplies a club of closure points of $f$.
Intersect it with the club of positive limit points of the whole
cardinal. Every point in the intersection is fixed by the two
inequalities just described, so fixed points are unbounded.

For closedness, let $\alpha$ be a positive limit of fixed
points. Given $i<\alpha$, find a fixed point $\beta$ with
$i<\beta<\alpha$. Then increasingness gives
$f(i)<f(\beta)=\beta<\alpha$. Thus $\alpha$ is a
closure point as well as a positive limit, so it too is fixed.

</details>
-/

/-- **Source:** Jech, Chapter 8, Exercise 8.1, p.103.
**Definition:** The fixed-point set consists of carrier positions equal to their normal-function value.
**Rationale:** Distinguishes pointwise fixedness from closure of all earlier values.
**Formalization:** Separation constructs an actual subset of the ordinal carrier. -/
noncomputable def normalFixedPoints (k f : V) : V := sep k (fun a => value f a = a)

/-- **Source:** Jech, Chapter 8, Exercise 8.1, p.103.
**Statement:** Fixed-point membership is the carrier bound and equality with the function value.
**Proof:** Expand Separation.
**Formalization:** Only points in the actual function domain can be members. -/
theorem mem_normalFixedPoints {k f a : V} :
    a ∈ˢ normalFixedPoints k f ↔ a ∈ˢ k ∧ value f a = a := mem_sep

/-- **Source:** Jech, Chapter 8, Exercise 8.1 via Exercise 8.2, p.103.
**Statement:** A positive limit closure point of a normal self-map is fixed.
**Proof:** Continuity bounds the limit value by the point, and extensiveness gives the reverse inclusion.
**Formalization:** Both inequalities concern the actual ordinal values and earlier-value graph. -/
theorem IsNormalOn.fixed_of_limit_closure {k f a : V} (hf : IsNormalOn f k)
    (ha : a ∈ˢ k) (hl : IsLimitOrdinal a) (hn : a ≠ empty)
    (hc : ∀ i, i ∈ˢ a → value f i ∈ˢ a) : value f a = a := by
  apply Subset.antisymm
  · rw [hf.continuous a ha hl hn]
    exact (ordinal_sup_of_function hl.1 (graph_isFunctionFrom hc)).2
  · exact hf.extensive ha

/-- **Source:** Jech, Chapter 8, closedness of the fixed points in Exercise 8.1, p.103.
**Statement:** The fixed points of a normal self-map form a closed subset of its ordinal carrier.
**Proof:** A limit of fixed points is a closure point, since a higher fixed point bounds each earlier value; continuity then gives fixedness.
**Formalization:** This closure direction does not require regularity or uncountability. -/
theorem IsNormalOn.fixedPoints_closed {k f : V} (hf : IsNormalOn f k) :
    IsClosedIn k (normalFixedPoints k f) := by
  refine ⟨sep_subset, ?_⟩
  intro a ha hp
  refine mem_normalFixedPoints.mpr ⟨ha, hf.fixed_of_limit_closure ha hp.1 hp.2.1 ?_⟩
  intro i hi
  obtain ⟨b, hb, hba, hib⟩ := (isLimitPoint_iff_above hp.1 hp.2.1).mp hp i hi
  have hbf := mem_normalFixedPoints.mp hb
  have h := hf.strict i (hf.ordinal.transitive _ _ ha hi) b hbf.1 hib
  rw [hbf.2] at h
  exact (hf.ordinal.mem ha).transitive _ _ hba h

/-- **Source:** Jech, Chapter 8, Exercise 8.1, p.103.
**Statement:** Fixed points of a normal self-map of a regular uncountable cardinal form a club.
**Proof:** Their closedness is already proved; they contain the intersection of the closure-point club with the positive-limit-point club, which makes them unbounded.
**Formalization:** Uses exact internal club constructions and no additional Choice premise. -/
theorem normalFixedPoints_isClub {k f : V} (hk : IsRegularCardinal k)
    (hu : (omega : V) ∈ˢ k) (hf : IsNormalOn f k) : IsClub k (normalFixedPoints k f) := by
  have hkl := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  have hclos := closurePoints_isClub hk hu hf.function
  have hlim := isClub_limitPoints hk hu (isClub_whole hkl).unbounded
  have hcommon := hclos.inter hlim hk hu
  refine ⟨hf.fixedPoints_closed, (cofinalSubset_iff_above hk.1.ordinal sep_subset).mpr ?_⟩
  intro a ha
  obtain ⟨b, hb, hab⟩ := (cofinalSubset_iff_above hk.1.ordinal hcommon.subset).mp
    hcommon.unbounded a ha
  have hc := mem_closurePoints.mp (mem_inter.mp hb).1
  have hp := (mem_limitPoints.mp (mem_inter.mp hb).2).2
  exact ⟨b, mem_normalFixedPoints.mpr ⟨hc.1,
    hf.fixed_of_limit_closure hc.1 hp.1 hp.2.1 hc.2⟩, hab⟩

/-- **Source:** Jech, Chapter 8, bounded normal maps from ordinal normal functions, p.92.
**Statement:** Restricting a normal ordinal class function to an ordinal closed under its values gives a normal internal self-map.
**Proof:** Graph evaluation transfers strictness; equality of the two earlier-value graphs transfers continuity.
**Formalization:** Connects Chapter 2's semantic class presentation to the actual bounded graph used here. -/
theorem normalOn_of_normalClass {F : V → V} (hF : IsNormalOrdinalFunction F)
    {k : V} (hk : IsOrdinal k) (hb : ∀ a, a ∈ˢ k → F a ∈ˢ k) :
    IsNormalOn (graph k F) k := by
  refine ⟨hk, graph_isFunctionFrom hb, ?_, ?_⟩
  · intro i hi j hj hij
    rw [value_graph_on k F hi, value_graph_on k F hj]
    exact hF.strict (hk.mem hi) (hk.mem hj) hij
  · intro a ha hl hn
    rw [value_graph_on k F ha]
    have he : graph a (value (graph k F)) = graph a F := by
      apply function_ext (graph_isFunction a _) (graph_isFunction a _) (by rw [dom_graph, dom_graph])
      intro i hi
      have hia : i ∈ˢ a := (dom_graph a _ ) ▸ hi
      rw [value_graph_on a _ hia, value_graph_on a _ hia,
        value_graph_on k F (hk.transitive _ _ ha hia)]
    rw [he, sequenceSup_graph]
    exact hF.continuous a hl hn

end Jech.Chapter08
