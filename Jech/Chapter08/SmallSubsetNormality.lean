import Jech.Chapter08.SmallSubsetIntersections
import Jech.Chapter08.Stationary

/-!
# Diagonal intersections and generalized pressing down

## Lemma 8.23: test only elements already present

Let $\langle X_a:a\in A\rangle$ be a family of subsets
of $P_\kappa(A)$. Its **diagonal intersection** is

$$\mathop{\triangle}_{a\in A}X_a
 =\{x\in P_\kappa(A):(\forall a\in x)\ x\in X_a\}.$$

Each point $x$ has fewer than $\kappa$ elements, so it asks
for fewer than $\kappa$ coordinate conditions. The indices
are elements of $A$, rather than ordinals below an ordinal
point. The empty point has no coordinate tests.

**Lemma 8.23.** A diagonal intersection of clubs on
$P_\kappa(A)$ is club.

For closedness, once an element $a$ enters an increasing chain,
it remains in all subsequent points. Those later points belong
to the coordinate club $C_a$, whose closedness therefore puts
the chain union in $C_a$. The union satisfies every required
coordinate condition.

<details class="proof" markdown="1">
<summary>Closure and the diagonal extension construction</summary>

To apply the literal chain-closure definition to a chain which
is only eventually in a club, replace each earlier value by
the value at the start of the tail. Formally, replace index
$j$ by $\max(i,j)$. This is an increasing chain entirely in
the club, with exactly the original union.

For unboundedness, extend $x_n$ to a point in the intersection
of the clubs indexed by its elements. This intersection is club
by Theorem 8.22, because $x_n$ is small. An actual selector on
the small-subset carrier supplies the iteration step. Let
$x=\bigcup_{n<\omega}x_n$. If $a\in x$, then $a\in x_i$
at some stage, and all points from stage $i+1$ onward belong
to $C_a$. Eventual chain closure gives $x\in C_a$. The
countable union is still small and extends the initial point.

</details>

## Theorem 8.24: choice functions are constant stationarily often

**Statement.** Suppose $S\subseteq P_\kappa(A)$ is
stationary, $f$ is a function on $S$, and $f(x)\in x$ for
every nonempty $x\in S$. Then there are a stationary
$T\subseteq S$ and an $a\in A$ such that $f(x)=a$ for
every $x\in T$.

The regressiveness condition now means choosing an element of
the input set. A cone requiring one fixed element of $A$
removes the exceptional empty input. The diagonal condition
then supplies exactly the coordinate indexed by the chosen
value $f(x)$.

<details class="proof" markdown="1">
<summary>Proof of generalized pressing down</summary>

If every fibre were nonstationary, choose for each $a\in A$
a club avoiding the fibre with value $a$. Their diagonal
intersection is club. Intersect it with a singleton cone and
meet it with $S$, obtaining a nonempty $x$. Since $f(x)\in x$,
the diagonal condition puts $x$ in the club assigned to
$f(x)$. But $x$ also belongs to that value's fibre, which the
club avoids. This contradiction yields a stationary fibre.

The source's final quantifier is read as “for every $x\in T$”;
the input variable denotes a small subset, and the common
output $a$ denotes an element of $A$.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, eventual membership in the proof of Lemma 8.23, p.101.
**Statement:** A closed small-subset family contains an increasing chain's union whenever a tail of the nonempty small chain lies in that family.
**Proof:** Clamp each index to the beginning of the tail using ordinal maximum; the resulting full chain lies in the family and has the same union.
**Formalization:** Constructs the clamped chain as an actual graph and proves its exact union equality. -/
theorem IsClosedOnSmallSubsets.eventual_chain_union {hAC : AxiomOfChoice V} {k A C a f P i : V}
    (hC : IsClosedOnSmallSubsets hAC k A C) (ha : IsOrdinal a) (han : a ≠ empty) (hak : a ∈ˢ k)
    (hf : IsFunctionFrom f a P) (hmono : IsInclusionIncreasing f a) (hi : i ∈ˢ a)
    (htail : ∀ j, j ∈ˢ a → i ⊆ˢ j → value f j ∈ˢ C) : sequenceSup f ∈ˢ C := by
  let g := graph a (fun j => value f (ordinalMax i j))
  have hmax : ∀ j, j ∈ˢ a → ordinalMax i j ∈ˢ a := by
    intro j hj
    exact (ordinalMax_mem_iff (ha.mem hi) (ha.mem hj) ha).mpr ⟨hi, hj⟩
  have hg : IsFunctionFrom g a C := graph_isFunctionFrom
    (fun j hj => htail _ (hmax j hj) (subset_binUnion_left _ _))
  have hgmono : IsInclusionIncreasing g a := by
    intro j hj t ht hjt
    rw [value_graph_on _ _ hj, value_graph_on _ _ ht]
    apply hmono.mono_le ha (hmax j hj) (hmax t ht)
    intro x hx
    rcases mem_binUnion.mp hx with hx | hx
    · exact mem_binUnion.mpr (Or.inl hx)
    · exact mem_binUnion.mpr (Or.inr ((ha.mem ht).transitive j x hjt hx))
  have he : sequenceSup g = sequenceSup f := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨j, hj, hxj⟩ := (mem_sequenceSup hg.1).mp hx
      have hja := hg.2.1 ▸ hj
      rw [value_graph_on _ _ hja] at hxj
      exact (mem_sequenceSup hf.1).mpr ⟨ordinalMax i j, hf.2.1.symm ▸ hmax j hja, hxj⟩
    · intro hx
      obtain ⟨j, hj, hxj⟩ := (mem_sequenceSup hf.1).mp hx
      have hja := hf.2.1 ▸ hj
      apply (mem_sequenceSup hg.1).mpr
      refine ⟨j, hg.2.1.symm ▸ hja, ?_⟩
      rw [value_graph_on _ _ hja]
      exact hmono.mono_le ha hja (hmax j hja) (subset_binUnion_right _ _) x hxj
  exact he ▸ hC.chain_union ha han hak hg hgmono

/-- **Source:** Jech, Chapter 8, diagonal intersection preceding Lemma 8.23, p.101.
**Definition:** A point is in the diagonal when it belongs to every family coordinate indexed by one of its own elements.
**Rationale:** Every small point imposes only a small number of coordinate tests.
**Formalization:** The family is an internal graph, and Separation is over the exact small-subset carrier. -/
noncomputable def smallSubsetDiagonal (hAC : AxiomOfChoice V) (k A F : V) : V :=
  sep (smallCardinalSubsets hAC A k) (fun x => ∀ a, a ∈ˢ x → x ∈ˢ value F a)

/-- **Source:** Jech, Chapter 8, generalized diagonal membership, p.101.
**Statement:** Diagonal membership is the small-point condition together with all coordinate tests at elements of that point.
**Proof:** Expand Separation.
**Formalization:** The empty-point boundary has no coordinate obligations. -/
theorem mem_smallSubsetDiagonal (hAC : AxiomOfChoice V) {k A F x : V} :
    x ∈ˢ smallSubsetDiagonal hAC k A F ↔ x ∈ˢ smallCardinalSubsets hAC A k ∧
      ∀ a, a ∈ˢ x → x ∈ˢ value F a := mem_sep

/-- **Source:** Jech, Chapter 8, closedness part of Lemma 8.23, p.101.
**Statement:** The diagonal of closed small-subset families is closed.
**Proof:** A coordinate that belongs to the chain union occurs at some stage, after which that coordinate is tested at every point; apply eventual chain closure in that coordinate family.
**Formalization:** Uses the actual range-union membership witness to locate the stage. -/
theorem smallSubsetDiagonal_closed (hAC : AxiomOfChoice V) {k A F : V}
    (hk : IsRegularCardinal k) (hlarge : CardinalLE k A)
    (hF : ∀ a, a ∈ˢ A → IsClosedOnSmallSubsets hAC k A (value F a)) :
    IsClosedOnSmallSubsets hAC k A (smallSubsetDiagonal hAC k A F) := by
  refine ⟨sep_subset, ?_⟩
  intro b f hb hbn hbk hf hmono
  have hfP : IsFunctionFrom f b (smallCardinalSubsets hAC A k) :=
    ⟨hf.1, hf.2.1, fun x hx => ((mem_smallSubsetDiagonal hAC).mp (hf.2.2 x hx)).1⟩
  have hsup := smallSubsets_sequenceUnion_mem hAC hk hlarge hb hbk hfP
  refine (mem_smallSubsetDiagonal hAC).mpr ⟨hsup, ?_⟩
  intro a ha
  have haA := ((mem_smallCardinalSubsets hAC).mp hsup).1 a ha
  obtain ⟨i, hi, hai⟩ := (mem_sequenceSup hf.1).mp ha
  have hib := hf.2.1 ▸ hi
  apply (hF a haA).eventual_chain_union hb hbn hbk hfP hmono hib
  intro j hj hij
  have haj := hmono.mono_le hb hib hj hij a hai
  exact ((mem_smallSubsetDiagonal hAC).mp (function_value_mem hf hj)).2 a haj

/-- **Source:** Jech, Chapter 8, full Lemma 8.23, p.101.
**Statement:** A diagonal intersection of clubs on the small-subset space is club.
**Proof:** Select an extension in the intersection indexed by the current point, iterate countably often, and use eventual coordinate membership to put the union in every required club.
**Formalization:** All pointwise intersections have genuinely small index sets; the iteration and simultaneous extension selector are internal graphs. -/
theorem lemma_8_23 (hAC : AxiomOfChoice V) {k A F : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hlarge : CardinalLE k A)
    (hF : ∀ a, a ∈ˢ A → IsClubOnSmallSubsets hAC k A (value F a)) :
    IsClubOnSmallSubsets hAC k A (smallSubsetDiagonal hAC k A F) := by
  let P := smallCardinalSubsets hAC A k
  obtain ⟨E, hEfun, hE⟩ := hAC.select P P
    (fun x y => x ⊆ˢ y ∧ ∀ a, a ∈ˢ x → y ∈ˢ value F a) (by
      intro x hx
      have hxd := (mem_smallCardinalSubsets hAC).mp hx
      have hxsmall : CardinalLT x k := by
        apply (cardinality_lt_iff hAC).mp
        rw [cardinality_of_cardinal hAC hk.1]
        exact hxd.2
      have hc := smallSubset_familyInter_isClub hAC hk hu hlarge
        (smallSubsets_image_small hAC hxsmall (value F)) (by
          intro C hC
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hC
          exact hF a (hxd.1 a ha))
      obtain ⟨y, hy, hxy⟩ := hc.unbounded x hx
      exact ⟨y, (mem_familyInter.mp hy).1, hxy,
        fun a ha => (mem_familyInter.mp hy).2 _ (mem_image.mpr ⟨a, ha, rfl⟩)⟩)
  have hstep := fun x (hx : x ∈ˢ P) => function_value_mem hEfun hx
  refine ⟨smallSubsetDiagonal_closed hAC hk hlarge (fun a ha => (hF a ha).toIsClosedOnSmallSubsets), ?_⟩
  intro x hx
  let f := omegaIteration (value E) x
  have hf : IsFunctionFrom f omega P := inclusionIteration_isFunction (value E) hx hstep
  have hmono : IsInclusionIncreasing f omega :=
    inclusionIteration_increasing (value E) hx hstep (fun y hy => (hE y hy).1)
  have hsup := smallSubsets_sequenceUnion_mem hAC hk hlarge ordinal_omega hu hf
  refine ⟨sequenceSup f, (mem_smallSubsetDiagonal hAC).mpr ⟨hsup, ?_⟩, ?_⟩
  · intro a ha
    have haA := ((mem_smallCardinalSubsets hAC).mp hsup).1 a ha
    obtain ⟨i, hi, hai⟩ := (mem_sequenceSup hf.1).mp ha
    have hiω : i ∈ˢ (omega : V) := hf.2.1 ▸ hi
    apply (hF a haA).toIsClosedOnSmallSubsets.eventual_chain_union ordinal_omega omega_ne_zero hu hf hmono
      (vsucc_mem_omega hiω)
    intro j hj hij
    have hijmem : i ∈ˢ j := hij i (self_mem_vsucc i)
    obtain ⟨n, hn, rfl⟩ := natural_is_successor hj (ne_empty_of_mem hijmem)
    have hin : i ⊆ˢ n := by
      rcases mem_vsucc.mp hijmem with h | he
      · exact (ordinal_natural hn).subset_of_mem h
      · exact he ▸ Subset.refl _
    have han := hmono.mono_le ordinal_omega hiω hn hin a hai
    rw [show value f (vsucc n) = value E (value f n) from omegaIteration_succ (value E) x hn]
    exact (hE _ (function_value_mem hf hn)).2 a han
  · have hzero := value_subset_sequenceSup hf.1 (hf.2.1.symm ▸ empty_mem_omega)
    rw [show value f empty = x from omegaIteration_zero (value E) x] at hzero
    exact hzero

/-- **Source:** Jech, Chapter 8, intersection with a club in generalized stationarity, p.101.
**Statement:** Intersecting a stationary small-subset family with a club preserves stationarity.
**Proof:** Meet the original stationary family with the intersection of the given club and an arbitrary test club.
**Formalization:** Uses the checked generalized binary club-intersection theorem. -/
theorem IsStationaryOnSmallSubsets.inter_club {hAC : AxiomOfChoice V} {k A S C : V}
    (hS : IsStationaryOnSmallSubsets hAC k A S) (hC : IsClubOnSmallSubsets hAC k A C)
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hlarge : CardinalLE k A) :
    IsStationaryOnSmallSubsets hAC k A (inter S C) := by
  refine ⟨Subset.trans (inter_subset_left _ _) hS.subset, ?_⟩
  intro D hD
  obtain ⟨x, hxS, hxCD⟩ := hS.meets _ (hC.inter hD hk hu hlarge)
  exact ⟨x, mem_inter.mpr ⟨hxS, (mem_inter.mp hxCD).1⟩, (mem_inter.mp hxCD).2⟩

/-- **Source:** Jech, Chapter 8, exact-fibre form of Theorem 8.24, p.101.
**Statement:** A function selecting an element from each nonempty member of a stationary small-subset family has a stationary fibre at some element of A.
**Proof:** Choose avoiding clubs for all supposedly nonstationary fibres, use their club diagonal, and force a nonempty input with a singleton cone.
**Formalization:** Reuses the existing exact fibre carrier, proves the selected value is in A, and treats the empty input explicitly. -/
theorem smallSubset_fodor_fibre (hAC : AxiomOfChoice V) {k A S f : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hlarge : CardinalLE k A)
    (hS : IsStationaryOnSmallSubsets hAC k A S) (_hf : IsFunctionOn f S)
    (hchoice : ∀ x, x ∈ˢ S → x ≠ empty → value f x ∈ˢ x) :
    ∃ a, a ∈ˢ A ∧ IsStationaryOnSmallSubsets hAC k A (stationaryFiber f S a) := by
  classical
  apply Classical.byContradiction
  intro hnone
  let P := smallCardinalSubsets hAC A k
  obtain ⟨E, _, hE⟩ := hAC.select A (power P)
    (fun a C => IsClubOnSmallSubsets hAC k A C ∧ ∀ x, x ∈ˢ stationaryFiber f S a → ¬ x ∈ˢ C) (by
      intro a ha
      have hn : ¬ IsStationaryOnSmallSubsets hAC k A (stationaryFiber f S a) :=
        fun h => hnone ⟨a, ha, h⟩
      obtain ⟨C, hC, hav⟩ := (smallSubsets_nonstationary_iff_avoidingClub hAC
        (Subset.trans (sep_subset : stationaryFiber f S a ⊆ˢ S) hS.subset)).mp hn
      exact ⟨C, mem_power.mpr hC.subset, hC, hav⟩)
  have hd := lemma_8_23 hAC hk hu hlarge (fun a ha => (hE a ha).1)
  obtain ⟨q, hq⟩ := hlarge
  have hzero : (empty : V) ∈ˢ k := hk.2.1 empty empty_mem_omega
  have ha₀ : value q empty ∈ˢ A := function_value_mem hq.1 hzero
  have hc := smallSubset_singletonCone_isClub hAC hk ⟨q, hq⟩ ha₀
  obtain ⟨x, hxS, hxDC⟩ := hS.meets _ (hd.inter hc hk hu ⟨q, hq⟩)
  have hxc := (mem_smallSubsetCone hAC).mp (mem_inter.mp hxDC).2
  have hxne : x ≠ empty := ne_empty_of_mem (hxc.2 _ (mem_sing.mpr rfl))
  have hfx := hchoice x hxS hxne
  have hfxA := ((mem_smallCardinalSubsets hAC).mp (hS.subset x hxS)).1 _ hfx
  exact (hE _ hfxA).2 x (mem_stationaryFiber.mpr ⟨hxS, rfl⟩)
    (((mem_smallSubsetDiagonal hAC).mp (mem_inter.mp hxDC).1).2 _ hfx)

/-- **Source:** Jech, Chapter 8, full Theorem 8.24, p.101.
**Statement:** A choice-like function on a stationary small-subset family is constant on a stationary subfamily, with common value in A.
**Proof:** Take the stationary fibre supplied by generalized pressing down.
**Formalization:** The final universal quantifier ranges over small-subset inputs in T, correcting the printed repeated output variable. -/
theorem theorem_8_24 (hAC : AxiomOfChoice V) {k A S f : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hlarge : CardinalLE k A)
    (hS : IsStationaryOnSmallSubsets hAC k A S) (hf : IsFunctionOn f S)
    (hchoice : ∀ x, x ∈ˢ S → x ≠ empty → value f x ∈ˢ x) :
    ∃ T, IsStationaryOnSmallSubsets hAC k A T ∧ T ⊆ˢ S ∧
      ∃ a, a ∈ˢ A ∧ ∀ x, x ∈ˢ T → value f x = a := by
  obtain ⟨a, ha, hT⟩ := smallSubset_fodor_fibre hAC hk hu hlarge hS hf hchoice
  exact ⟨stationaryFiber f S a, hT, sep_subset, a, ha,
    fun x hx => (mem_stationaryFiber.mp hx).2⟩

end Jech.Chapter08
