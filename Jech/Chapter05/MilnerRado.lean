import Jech.Chapter05.IndexedCardinalBounds
import Jech.Chapter03.CofinalityExamples

/-!
# Exercise 5.8: the Milner–Rado paradox

**Statement.** For every ordinal $\alpha<\kappa^+$ there
are subsets $X_n\subseteq\alpha$, indexed by $n<\omega$,
whose union is $\alpha$ and such that
$\operatorname{otp}(X_n)\leq\kappa^n$ for every $n$.
Here $\kappa$ is a cardinal, $\kappa^+$ is its **cardinal**
successor, and $\kappa^n$ is an **ordinal** power.

The bound concerns the inherited ordering of each subset. A mere
cardinality bound would miss the point: an ordinal below
$\kappa^+$ can have size $\kappa$ and order type much larger
than $\kappa$. The countable cover controls the order types by
successively larger finite ordinal powers.

We first give the ordering construction used in the limit step.
When a set is arranged in at most $\kappa$ ordered blocks, and
each block has order type at most $\kappa^n$, its order type is
at most $\kappa^n\cdot\kappa=\kappa^{n+1}$. An element
is assigned the start of its block plus its canonical order rank
inside that block. This is an increasing map into the stated
ordinal product.

<details class="proof" markdown="1">
<summary>The ordered-block estimate</summary>

Let $I(x)$ be the block containing $x$. Assume block indices never
decrease as $x$ increases. Write $r(x)$ for the canonical position
of $x$ in its block and let $b$ bound all block order types. The
assignment $x\mapsto b\cdot I(x)+r(x)$ lands in $b\cdot\lambda$,
where $\lambda$ bounds the block indices. Within a block its
strict increase is the order-rank isomorphism. Between distinct
blocks it is the ordinal-product block comparison. An increasing
map into an ordinal bounds the domain's order type.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, Exercise 5.8 and its cofinal-sequence hint, p.60.
**Statement:** A subset of an ordinal with nondecreasing block indices and uniformly bounded block order types has order type at most the corresponding ordinal product.
**Proof:** Map each point to the beginning of its ordinal block plus its canonical order rank; compare points within and between blocks.
**Formalization:** The assignment has an internal Replacement graph, and every local rank comes from the existing actual order-type isomorphism. -/
theorem orderType_le_ordered_blocks {a l b X : V} (ha : IsOrdinal a)
    (hl : IsOrdinal l) (hb : IsOrdinal b) (hX : X ⊆ˢ a)
    (I : V → V) (T : V → V)
    (hI : ∀ x, x ∈ˢ X → I x ∈ˢ l)
    (hmono : ∀ x, x ∈ˢ X → ∀ y, y ∈ˢ X → x ∈ˢ y → I x ⊆ˢ I y)
    (hT : ∀ i, i ∈ˢ l → T i ⊆ˢ a)
    (hwithin : ∀ x, x ∈ˢ X → x ∈ˢ T (I x))
    (hbound : ∀ i, i ∈ˢ l → orderType Mem (T i) ⊆ˢ b) :
    orderType Mem X ⊆ˢ ordinalMul b l := by
  let rank := fun x => value (orderTypeMap Mem (T (I x))) x
  have hrank : ∀ x, x ∈ˢ X → rank x ∈ˢ b := by
    intro x hx
    exact hbound (I x) (hI x hx) _
      (function_value_mem (orderTypeMap_isomorphism (ha.wellOrder.mono (hT (I x) (hI x hx)))).1.1
        (hwithin x hx))
  apply orderType_le_of_increasing_assignment (ha.wellOrder.mono hX) (ordinal_mul hb hl)
    (fun x => ordinalAdd (ordinalMul b (I x)) (rank x))
  · intro x hx
    exact (mem_ordinalMul_iff hb hl).mpr ⟨I x, hI x hx, rank x, hrank x hx, rfl⟩
  · intro x hx y hy hxy
    rcases ((hl.mem (hI x hx)).subset_iff (hl.mem (hI y hy))).mp
      (hmono x hx y hy hxy) with he | h
    · have hlocal : rank x ∈ˢ rank y := by
        have hs := (orderTypeMap_isomorphism
          (ha.wellOrder.mono (hT (I y) (hI y hy)))).2 x (he ▸ hwithin x hx) y (hwithin y hy)
        change value (orderTypeMap Mem (T (I x))) x ∈ˢ value (orderTypeMap Mem (T (I y))) y
        rw [he]
        exact hs.mp hxy
      rw [he]
      exact ordinalAdd_strictMono (ordinal_mul hb (hl.mem (hI y hy)))
        (hb.mem (hrank y hy)) hlocal
    · exact ordinalMul_blocks_ordered hb (hl.mem (hI x hx)) (hl.mem (hI y hy)) h
        (hrank x hx) (hrank y hy)

/-- **Source:** Jech, Chapter 5, Exercise 5.8, p.60.
**Definition:** A Milner–Rado cover is an actual omega-indexed graph of subsets covering the ordinal, with each inherited order type bounded by the corresponding finite ordinal power.
**Rationale:** Keeps the cover, ordering, exponent convention, and all bounds in one explicit specification.
**Formalization:** The codomain is the actual power set and the union is the indexed union of the graph's values. -/
def IsMilnerRadoCover (k a F : V) : Prop :=
  IsFunctionFrom F omega (power a) ∧ indexedUnion omega F = a ∧
    ∀ n, n ∈ˢ (omega : V) → orderType Mem (value F n) ⊆ˢ ordinalPower k n

/-- **Source:** Jech, Chapter 5, Exercise 5.8, initial and finite-cardinal boundary.
**Statement:** Every ordinal at most the base has a cover concentrated at exponent one.
**Proof:** Put the entire ordinal at index one and the empty set at every other natural index.
**Formalization:** Works for arbitrary ordinal bases, including zero, using ordinal power one exactly. -/
theorem milnerRado_cover_below_base {k a : V} (hk : IsOrdinal k) (ha : IsOrdinal a)
    (hak : a ⊆ˢ k) : ∃ F, IsMilnerRadoCover k a F := by
  classical
  let F := graph (omega : V) (fun n => if n = vnat 1 then a else empty)
  have hv : ∀ n, n ∈ˢ (omega : V) → value F n = if n = vnat 1 then a else empty :=
    fun _ hn => value_graph_on _ _ hn
  refine ⟨F, graph_isFunctionFrom ?_, ?_, ?_⟩
  · intro n _
    by_cases hn : n = vnat 1
    · rw [ite_eq_left hn]
      exact mem_power.mpr (Subset.refl a)
    · rw [ite_eq_right hn]
      exact mem_power.mpr (empty_subset a)
  · apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨n, hn, hx⟩ := mem_indexedUnion.mp hx
      rw [hv n hn] at hx
      by_cases he : n = vnat 1
      · rwa [ite_eq_left he] at hx
      · rw [ite_eq_right he] at hx
        exact False.elim (not_mem_empty x hx)
    · intro hx
      apply mem_indexedUnion.mpr
      refine ⟨vnat 1, vnat_mem_omega 1, ?_⟩
      rw [hv _ (vnat_mem_omega 1), ite_eq_left rfl]
      exact hx
  · intro n hn
    rw [hv n hn]
    by_cases he : n = vnat 1
    · rw [ite_eq_left he, he, orderType_ordinal ha]
      change a ⊆ˢ ordinalPower k (vsucc empty)
      rw [ordinalPower_one hk]
      exact hak
    · rw [ite_eq_right he, orderType_ordinal ordinal_empty]
      exact empty_subset _

private theorem cover_value_subset {k a F n : V} (hF : IsMilnerRadoCover k a F)
    (hn : n ∈ˢ (omega : V)) : value F n ⊆ˢ a :=
  mem_power.mp (function_value_mem hF.1 hn)

private theorem cover_lift_codomain {k a b F : V} (hF : IsMilnerRadoCover k a F)
    (hab : a ⊆ˢ b) : F ∈ˢ functionSet omega (power b) := by
  apply mem_functionSet.mpr
  refine ⟨hF.1.1, hF.1.2.1, ?_⟩
  intro X hX
  exact mem_power.mpr (Subset.trans (mem_power.mp (hF.1.2.2 X hX)) hab)

/-- **Source:** Jech, Chapter 5, Exercise 5.8, successor step of the induction.
**Statement:** For an infinite ordinal base, a cover of an ordinal extends to a cover of its successor.
**Proof:** Put the new last point at index zero and move every previous covering set from index n to index n plus one; ordinal powers increase.
**Formalization:** The shifted graph is defined by the natural predecessor union and includes its exact zero and successor value formulas. -/
theorem milnerRado_cover_successor {k a F : V} (hk : IsOrdinal k)
    (hω : (omega : V) ⊆ˢ k) (ha : IsOrdinal a) (hF : IsMilnerRadoCover k a F) :
    ∃ G, IsMilnerRadoCover k (vsucc a) G := by
  classical
  let G := graph (omega : V) (fun n => if n = empty then sing a else value F (sUnion n))
  have hzero : value G empty = sing a := by
    rw [value_graph_on _ _ empty_mem_omega, ite_eq_left rfl]
  have hsucc : ∀ n, n ∈ˢ (omega : V) → value G (vsucc n) = value F n := by
    intro n hn
    rw [value_graph_on _ _ (vsucc_mem_omega hn), ite_eq_right (vsucc_ne_empty n),
      (ordinal_natural hn).union_succ]
  have hpow : ∀ n, n ∈ˢ (omega : V) → ordinalPower k n ⊆ˢ ordinalPower k (vsucc n) := by
    intro n hn
    exact (ordinalPower_normal hk (hω _ (vsucc_mem_omega empty_mem_omega))).monotone
      (ordinal_natural hn) (ordinal_natural hn).succ
      (fun _ hx => mem_vsucc.mpr (Or.inl hx))
  have hG : IsFunctionFrom G omega (power (vsucc a)) := by
    apply graph_isFunctionFrom
    intro n hn
    by_cases he : n = empty
    · rw [ite_eq_left he]
      exact mem_power.mpr (fun x hx => (mem_sing.mp hx).symm ▸ self_mem_vsucc a)
    · obtain ⟨m, hm, rfl⟩ := natural_is_successor hn he
      rw [ite_eq_right (vsucc_ne_empty m), (ordinal_natural hm).union_succ]
      exact mem_power.mpr (fun x hx => mem_vsucc.mpr (Or.inl (cover_value_subset hF hm x hx)))
  refine ⟨G, hG, ?_, ?_⟩
  · apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨n, hn, hx⟩ := mem_indexedUnion.mp hx
      exact mem_power.mp (function_value_mem hG hn) x hx
    · intro hx
      rcases mem_vsucc.mp hx with hx | he
      · obtain ⟨n, hn, hx⟩ := mem_indexedUnion.mp (hF.2.1.symm ▸ hx)
        exact mem_indexedUnion.mpr ⟨vsucc n, vsucc_mem_omega hn, (hsucc n hn).symm ▸ hx⟩
      · apply mem_indexedUnion.mpr
        exact ⟨empty, empty_mem_omega, hzero.symm ▸ mem_sing.mpr he⟩
  · intro n hn
    by_cases he : n = empty
    · rw [he, hzero, ordinalPower_zero]
      apply orderType_le_of_increasing_assignment (ha.succ.wellOrder.mono
        (fun x hx => (mem_sing.mp hx).symm ▸ self_mem_vsucc a)) ordinal_empty.succ
        (fun _ => empty)
      · intro _ _
        exact self_mem_vsucc empty
      · intro x hx y hy hxy
        have hxa := mem_sing.mp hx
        have hya := mem_sing.mp hy
        rw [hxa, hya] at hxy
        exact False.elim (ha.not_mem_self hxy)
    · obtain ⟨m, hm, rfl⟩ := natural_is_successor hn he
      rw [hsucc m hm]
      exact Subset.trans (hF.2.2 m hm) (hpow m hm)

/-!
At a limit stage, smaller initial segments already have countable
covers. Choice is used here in a bounded, explicit way: all their
covering graphs lie in the one function set from $\omega$ into
$\mathcal P(\alpha)$, and we select one graph for each cofinal
stage. This is the simultaneous selection required by the source's
induction argument.

Assign a point to the **first** cofinal stage that contains it.
These first indices are nondecreasing along the ordinal: every
initial segment containing a later point also contains an earlier
one. For each fixed $n$, take the points assigned to a stage whose
selected $n$-th covering set contains them. The ordered-block
estimate bounds the resulting set by $\kappa^{n+1}$. These
sets cover the limit ordinal, and the zeroth set can be empty.
-/

/-- **Source:** Jech, Chapter 5, Exercise 5.8, cofinal-family step of its induction hint, p.60.
**Statement:** Covers of a cofinal family of proper ordinal initial segments combine into a cover when the ordinal length of the family is at most the base.
**Proof:** Select the smaller covers from a single bounded function set, use least containing stages to form ordered blocks, and move exponent n to n plus one.
**Formalization:** The selecting map, the new covering graph, all separated fibres, and the ordinal-product rank assignment are internal sets; the set-theoretic choice use is explicit. -/
theorem milnerRado_cover_cofinal (hAC : AxiomOfChoice V) {k a l S : V}
    (hk : IsOrdinal k) (ha : IsOrdinal a) (hl : IsOrdinal l) (hlk : l ⊆ˢ k)
    (hS : IsCofinalMap S l a)
    (hprev : ∀ i, i ∈ˢ l → ∃ F, IsMilnerRadoCover k (value S i) F) :
    ∃ G, IsMilnerRadoCover k a G := by
  classical
  obtain ⟨C, _, hC⟩ := hAC.select l (functionSet omega (power a))
    (fun i F => IsMilnerRadoCover k (value S i) F) (by
      intro i hi
      obtain ⟨F, hF⟩ := hprev i hi
      exact ⟨F, cover_lift_codomain hF (ha.subset_of_mem (function_value_mem hS.1 hi)), hF⟩)
  let I := fun x => ordinalLeast l (fun i => x ∈ˢ value S i)
  have hI : ∀ x, x ∈ˢ a → I x ∈ˢ l ∧ x ∈ˢ value S (I x) := by
    intro x hx
    have hxS : x ∈ˢ sequenceSup S := hS.2.symm ▸ hx
    obtain ⟨i, hi, hxi⟩ := (mem_sequenceSup hS.1.1).mp hxS
    exact (ordinalLeast_spec hl _ ⟨i, hS.1.2.1 ▸ hi, hxi⟩).imp_right And.left
  have hmono : ∀ x, x ∈ˢ a → ∀ y, y ∈ˢ a → x ∈ˢ y → I x ⊆ˢ I y := by
    intro x _ y hy hxy
    have hiy := hI y hy
    exact ordinalLeast_subset hl (fun i => x ∈ˢ value S i) hiy.1
      ((ha.mem (function_value_mem hS.1 hiy.1)).transitive _ _ hiy.2 hxy)
  let W := fun n => sep a (fun x => x ∈ˢ value (value C (I x)) n)
  have hWsub : ∀ n, W n ⊆ˢ a := fun _ _ hx => (mem_sep.mp hx).1
  have hWbound : ∀ n, n ∈ˢ (omega : V) →
      orderType Mem (W n) ⊆ˢ ordinalPower k (vsucc n) := by
    intro n hn
    rw [ordinalPower_succ k (ordinal_natural hn)]
    apply Subset.trans (y := ordinalMul (ordinalPower k n) l)
    · apply orderType_le_ordered_blocks ha hl (ordinal_power hk (ordinal_natural hn))
        (hWsub n) I (fun i => value (value C i) n)
      · intro x hx
        exact (hI x ((mem_sep.mp hx).1)).1
      · intro x hx y hy hxy
        exact hmono x ((mem_sep.mp hx).1) y ((mem_sep.mp hy).1) hxy
      · intro i hi
        exact Subset.trans (cover_value_subset (hC i hi) hn)
          (ha.subset_of_mem (function_value_mem hS.1 hi))
      · intro x hx
        exact (mem_sep.mp hx).2
      · intro i hi
        exact (hC i hi).2.2 n hn
    · exact ordinalMul_mono_right (ordinal_power hk (ordinal_natural hn)) hl hk hlk
  let G := graph (omega : V) (fun n => if n = empty then empty else W (sUnion n))
  have hzero : value G empty = empty := by
    rw [value_graph_on _ _ empty_mem_omega, ite_eq_left rfl]
  have hsucc : ∀ n, n ∈ˢ (omega : V) → value G (vsucc n) = W n := by
    intro n hn
    rw [value_graph_on _ _ (vsucc_mem_omega hn), ite_eq_right (vsucc_ne_empty n),
      (ordinal_natural hn).union_succ]
  have hG : IsFunctionFrom G omega (power a) := by
    apply graph_isFunctionFrom
    intro n _
    by_cases he : n = empty
    · rw [ite_eq_left he]
      exact mem_power.mpr (empty_subset a)
    · rw [ite_eq_right he]
      exact mem_power.mpr (hWsub _)
  refine ⟨G, hG, ?_, ?_⟩
  · apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨n, hn, hx⟩ := mem_indexedUnion.mp hx
      exact mem_power.mp (function_value_mem hG hn) x hx
    · intro hx
      have hix := hI x hx
      obtain ⟨n, hn, hxn⟩ := mem_indexedUnion.mp ((hC (I x) hix.1).2.1.symm ▸ hix.2)
      apply mem_indexedUnion.mpr
      refine ⟨vsucc n, vsucc_mem_omega hn, ?_⟩
      rw [hsucc n hn]
      exact mem_sep.mpr ⟨hx, hxn⟩
  · intro n hn
    by_cases he : n = empty
    · rw [he, hzero, orderType_ordinal ordinal_empty]
      exact empty_subset _
    · obtain ⟨m, hm, rfl⟩ := natural_is_successor hn he
      rw [hsucc m hm]
      exact hWbound m hm

/-!
<details class="proof" markdown="1">
<summary>Solution</summary>

For an infinite cardinal $\kappa$, induct on $\alpha$. The
empty ordinal has the empty cover. At a successor, place the last
point alone in $X_0$ and shift a cover of the predecessor by one
index; $\kappa^n\leq\kappa^{n+1}$ preserves every bound.

At a nonzero limit $\alpha<\kappa^+$, choose an increasing
cofinal sequence of length $\operatorname{cf}\alpha$.
This length is at most $\kappa$: it injects into $\alpha$,
and $\alpha$ injects into $\kappa$ by the defining property
of the cardinal successor. Apply the induction hypothesis to each
sequence value and use the bounded selection and ordered-block
construction above. The shifted sets cover $\alpha$ and have
the required power bounds.

The source develops the result in its infinite-cardinal context.
The same displayed assertion also holds for finite cardinals,
including zero. A finite cardinal's cardinal successor is its
ordinal successor. Hence $\alpha<\kappa^+$ gives
$\alpha\leq\kappa$. Put $X_1=\alpha$ and all other
$X_n=\varnothing$; the only nonempty fibre is bounded by
$\kappa^1=\kappa$. This verifies the boundary separately.

</details>
-/

/-- **Source:** Jech, Chapter 5, Exercise 5.8 and its induction hint, p.60.
**Statement:** Every ordinal below the cardinal successor of an infinite cardinal has a Milner–Rado cover.
**Proof:** Transfinite induction uses the shifted successor construction and combines covers along a cofinal sequence whose cardinal length is at most the base.
**Formalization:** The length comparison follows from the actual Hartogs injection characterization, and all simultaneous cover choices occur in the explicit cofinal construction. -/
theorem milnerRado_infinite (hAC : AxiomOfChoice V) {k a : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) (ha : a ∈ˢ cardinalSuccessor k) :
    ∃ F, IsMilnerRadoCover k a F := by
  have hS := (cardinalSuccessor_isCardinal k).ordinal
  apply transfinite_induction (fun a => a ∈ˢ cardinalSuccessor k →
    ∃ F, IsMilnerRadoCover k a F) _ _ _ a (hS.mem ha) ha
  · intro _
    exact milnerRado_cover_below_base hk.ordinal ordinal_empty (empty_subset k)
  · intro b hb ih hbs
    have hbsmall := hS.transitive _ _ hbs (self_mem_vsucc b)
    obtain ⟨F, hF⟩ := ih hbsmall
    exact milnerRado_cover_successor hk.ordinal hω hb hF
  · intro b hb hbn ih hbs
    obtain ⟨S, hSmap⟩ := (cofinality_spec hb hbn).1
    have hcf := cofinality_isCardinal hb hbn
    have hcfk : cofinality b ⊆ˢ k := (cardinalLE_iff_subset_of_cardinals hcf hk).mp
      ((cardinalLE_of_subset (cofinality_le hb hbn)).trans (mem_hartogs_iff.mp hbs).2)
    apply milnerRado_cover_cofinal hAC hk.ordinal hb.1 hcf.ordinal hcfk hSmap.1
    intro i hi
    have hiv := function_value_mem hSmap.1.1 hi
    exact ih (value S i) hiv (hS.transitive _ _ hbs hiv)

/-- **Source:** Jech, Chapter 5, finite-cardinal boundary of Exercise 5.8; Chapter 3 finite cardinals.
**Statement:** The cardinal successor of a finite ordinal is its ordinal successor.
**Proof:** The ordinal successor is again a finite cardinal and is the least ordinal strictly above its predecessor.
**Formalization:** Includes the empty ordinal and derives the identity from the existing cardinal-successor specification. -/
theorem cardinalSuccessor_natural {n : V} (hn : n ∈ˢ (omega : V)) :
    cardinalSuccessor n = vsucc n := by
  apply Eq.symm
  apply cardinalSuccessor_unique (natural_isCardinal (vsucc_mem_omega hn)) (self_mem_vsucc n)
  intro l hl hnl
  exact hl.ordinal.succ_subset_iff.mpr hnl

/-- **Source:** Jech, Chapter 5, finite and zero boundaries of Exercise 5.8, p.60.
**Statement:** Every ordinal below a finite cardinal's successor has a Milner–Rado cover, without Choice.
**Proof:** It is at most the finite base, so use the cover concentrated at exponent one.
**Formalization:** The zero base is included; its only eligible ordinal is empty. -/
theorem milnerRado_finite {k a : V} (hk : k ∈ˢ (omega : V))
    (ha : a ∈ˢ cardinalSuccessor k) : ∃ F, IsMilnerRadoCover k a F := by
  have hkO := ordinal_natural hk
  have haO := (cardinalSuccessor_isCardinal k).ordinal.mem ha
  have hak : a ⊆ˢ k := by
    rw [cardinalSuccessor_natural hk] at ha
    rcases mem_vsucc.mp ha with h | he
    · exact hkO.subset_of_mem h
    · exact he ▸ Subset.refl a
  exact milnerRado_cover_below_base hkO haO hak

/-- **Source:** Jech, Chapter 5, Exercise 5.8, p.60, with finite boundaries verified.
**Statement:** Every ordinal below any cardinal successor has an actual Milner–Rado cover by the finite ordinal powers of that cardinal.
**Proof:** Apply the transfinite cofinal-block induction for infinite cardinals and the one-fibre construction for finite cardinals.
**Formalization:** The base is an actual cardinal ordinal; the bound is ordinalPower rather than cardinalPow. -/
theorem milnerRado (hAC : AxiomOfChoice V) {k a : V} (hk : IsCardinal k)
    (ha : a ∈ˢ cardinalSuccessor k) : ∃ F, IsMilnerRadoCover k a F := by
  rcases hk.ordinal.trichotomy ordinal_omega with h | he | h
  · exact milnerRado_finite h ha
  · exact milnerRado_infinite hAC hk (he.symm ▸ Subset.refl omega) ha
  · exact milnerRado_infinite hAC hk (hk.ordinal.subset_of_mem h) ha

/-- **Source:** Jech, Chapter 5, exact Exercise 5.8, the Milner–Rado paradox, p.60.
**Statement:** An ordinal below kappa plus is the union of an actual omega-sequence of subsets whose inherited order types are bounded by the finite ordinal powers of kappa.
**Proof:** Take the proved covering graph and identify its indexed union with the union of its exact range.
**Formalization:** Displays the graph, power-set codomain, union of range, and all ordinal order-type bounds explicitly; finite and zero cardinal cases are included. -/
theorem exercise_5_8 (hAC : AxiomOfChoice V) {k a : V} (hk : IsCardinal k)
    (ha : a ∈ˢ cardinalSuccessor k) :
    ∃ F, IsFunctionFrom F omega (power a) ∧ sUnion (ran F) = a ∧
      ∀ n, n ∈ˢ (omega : V) → orderType Mem (value F n) ⊆ˢ ordinalPower k n := by
  obtain ⟨F, hF⟩ := milnerRado hAC hk ha
  refine ⟨F, hF.1, ?_, hF.2.2⟩
  have he : sUnion (ran F) = indexedUnion omega F := by
    apply ext
    intro x
    change x ∈ˢ sequenceSup F ↔ x ∈ˢ indexedUnion omega F
    rw [mem_sequenceSup hF.1.1, hF.1.2.1, mem_indexedUnion]
  exact he.trans hF.2.1

end Jech.Chapter05
