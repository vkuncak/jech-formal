import Jech.Chapter08.ClubEnumerations

/-!
# Splitting stationary sets

## What a stationary partition must provide

The splitting theorems require $\kappa$ pairwise disjoint
stationary pieces whose union is the original stationary set.
Finding many disjoint stationary subsets alone leaves a small
but real gap: their union may omit points. We keep the union
condition explicit and handle all leftover points in the internal
construction.

The useful intermediate object is a function with unboundedly
many stationary fibres. Its distinct fibres are already disjoint.
The set of labels of stationary fibres is an unbounded subset
of regular $\kappa$, hence has size $\kappa$. Reindex these
labels by an internal bijection. Points not belonging to a
selected fibre receive label zero. This preserves every
stationary fibre, makes every piece stationary, and gives an
exact partition of the whole original set.

<details class="proof" markdown="1">
<summary>From labels to an exact partition</summary>

An internal function $h:S\to\kappa$ partitions $S$ into
its fibres. Each point lies in the fibre of its own value, and
two different values cannot share a point. Thus totality proves
coverage, and single-valuedness proves disjointness.

For a cofinal set $G$ of good old labels, fix a bijection
$e:\kappa\to G$. If a point's old label lies in $G$, its
new label is the uniquely determined inverse value under $e$.
Otherwise its new label is zero. The old fibre at $e(i)$ is
contained in the new fibre at $i$, which preserves stationarity.
The default case accounts for all omitted points explicitly.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, Lemma 8.8 and Theorem 8.10, pp.94–95.
**Definition:** A stationary partition is a cardinal-indexed graph of stationary subsets, pairwise disjoint, whose union is exactly the specified set.
**Rationale:** Records all three conclusions of the source's splitting assertions, including full coverage.
**Formalization:** The pieces, indexing graph, power-set codomain, and union of the range are actual internal sets. -/
structure IsStationaryPartition (P k S : V) : Prop where
  function : IsFunctionFrom P k (power S)
  stationary : ∀ i, i ∈ˢ k → IsStationary k (value P i)
  disjoint : ∀ i, i ∈ˢ k → ∀ j, j ∈ˢ k → i ≠ j → inter (value P i) (value P j) = empty
  cover : sUnion (ran P) = S

/-- **Source:** Jech, Chapter 8, fibre partitions in Lemma 8.8, p.94.
**Definition:** The partition graph assigns to each label its fibre in the specified source set.
**Rationale:** A total labelling makes disjointness and exact coverage transparent.
**Formalization:** The family itself is formed by the internal graph construction. -/
noncomputable def fibrePartition (k S f : V) : V := graph k (fun i => stationaryFiber f S i)

/-- **Source:** Jech, Chapter 8, completing the partition in Lemma 8.8, p.94.
**Statement:** A total function into the cardinal with stationary fibres gives an exact stationary partition.
**Proof:** Equal labels characterize each fibre, every source point has one label, and two unequal labels cannot share a point.
**Formalization:** Verifies the internal power-set function, pairwise intersection emptiness, and union equality separately. -/
theorem stationaryPartition_of_label {k S f : V} (hf : IsFunctionFrom f S k)
    (hstat : ∀ i, i ∈ˢ k → IsStationary k (stationaryFiber f S i)) :
    IsStationaryPartition (fibrePartition k S f) k S := by
  refine ⟨graph_isFunctionFrom (fun _ _ => mem_power.mpr sep_subset), ?_, ?_, ?_⟩
  · intro i hi
    rw [show value (fibrePartition k S f) i = stationaryFiber f S i from value_graph_on k _ hi]
    exact hstat i hi
  · intro i hi j hj hij
    rw [show value (fibrePartition k S f) i = stationaryFiber f S i from value_graph_on k _ hi,
      show value (fibrePartition k S f) j = stationaryFiber f S j from value_graph_on k _ hj]
    apply Subset.antisymm ?_ (empty_subset _)
    intro x hx
    have hh := mem_inter.mp hx
    exact (hij ((mem_stationaryFiber.mp hh.1).2.symm.trans (mem_stationaryFiber.mp hh.2).2)).elim
  · change sUnion (ran (graph k (fun i => stationaryFiber f S i))) = S
    rw [ran_graph_eq_image]
    apply Subset.antisymm
    · intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hA
      exact (mem_stationaryFiber.mp hxA).1
    · intro x hx
      exact mem_sUnion.mpr ⟨stationaryFiber f S (value f x),
        mem_image.mpr ⟨value f x, function_value_mem hf hx, rfl⟩,
        mem_stationaryFiber.mpr ⟨hx, rfl⟩⟩

/-- **Source:** Jech, Chapter 8, passage from disjoint stationary fibres to a full partition, pp.94–95.
**Statement:** Cofinally many stationary fibre labels on a subset yield an exact stationary partition of every containing carrier subset.
**Proof:** Reindex the cofinal label set by the regular cardinal and assign all unselected points the default label zero.
**Formalization:** Uses an actual bijection and its internal inverse; the leftover assignment is explicit and needs no additional Choice premise. -/
theorem stationaryPartition_of_cofinal_fibres {k S T f G : V}
    (hk : IsRegularCardinal k) (hS : S ⊆ˢ k) (hTS : T ⊆ˢ S)
    (hG : IsCofinalSubset G k)
    (hstat : ∀ g, g ∈ˢ G → IsStationary k (stationaryFiber f T g)) :
    ∃ P, IsStationaryPartition P k S := by
  classical
  obtain ⟨e, he⟩ := (regular_unbounded_equinumerous hk hG).symm
  let L := fun a => if value f a ∈ˢ G then
    value (Jech.Chapter01.inverse e) (value f a) else empty
  let l := graph S L
  have hl : IsFunctionFrom l S k := by
    apply graph_isFunctionFrom
    intro a _
    change (if value f a ∈ˢ G then value (Jech.Chapter01.inverse e) (value f a) else empty) ∈ˢ k
    by_cases hg : value f a ∈ˢ G
    · rw [ite_eq_left hg]
      exact function_value_mem (inverse_isBijectionFrom he).1 hg
    · rw [ite_eq_right hg]
      exact hk.2.1 empty empty_mem_omega
  refine ⟨fibrePartition k S l, stationaryPartition_of_label hl ?_⟩
  intro i hi
  have hei := function_value_mem he.1 hi
  apply (hstat (value e i) hei).mono ?_ (Subset.trans sep_subset hS)
  intro a ha
  have hh := mem_stationaryFiber.mp ha
  have haS := hTS a hh.1
  refine mem_stationaryFiber.mpr ⟨haS, ?_⟩
  rw [show value l a = L a from value_graph_on S _ haS]
  have hg : value f a ∈ˢ G := hh.2.symm ▸ hei
  change (if value f a ∈ˢ G then value (Jech.Chapter01.inverse e) (value f a) else empty) = i
  rw [ite_eq_left hg, hh.2]
  exact bijection_inverse_value he hi

/-!
## High stationary tails force many stationary fibres

Suppose a regressive function has the following stronger property:
for every $\eta<\kappa$, its values are at least $\eta$ on
a stationary set. Apply Fodor on that set. The constant value
obtained must be at least $\eta$, so stationary fibre labels
occur arbitrarily high. The preceding construction turns those
fibres into a full stationary partition.

The splitting proofs below concentrate on finding just one
coordinate with this high-tail property. After that point the
same verified fibre argument applies in every case.

<details class="proof" markdown="1">
<summary>Proof of the high-tail criterion</summary>

For each desired lower bound, apply the premise at its successor.
Restrict the regressive graph to that stationary high-value set
and apply Fodor. Its stationary constant fibre is contained in the
original fibre, which is therefore stationary. Any point of the
constant fibre confirms that its value is above the original
lower bound. This proves cofinality of the good-label set.

</details>
-/

/-- **Source:** Jech, Chapter 8, restrictions used in Lemma 8.8 and Theorem 8.10, pp.94–95.
**Statement:** Restricting a regressive graph to a subset preserves regressiveness.
**Proof:** Restriction preserves its exact retained domain and values.
**Formalization:** The restriction is an internal graph, including its behavior at zero. -/
theorem IsRegressiveOn.restrict {f S T : V} (hf : IsRegressiveOn f S)
    (hT : T ⊆ˢ S) : IsRegressiveOn (restrict f T) T := by
  have hdom : T ⊆ˢ dom f := fun x hx => hf.2.1.symm ▸ hT x hx
  refine ⟨restrict_isFunction hf.1 T, dom_restrict_eq_of_subset hdom, ?_, ?_⟩
  · intro a ha
    rw [value_restrict hf.1 (hdom a ha) ha]
    exact hf.2.2.1 a (hT a ha)
  · intro a ha han
    rw [value_restrict hf.1 (hdom a ha) ha]
    exact hf.2.2.2 a (hT a ha) han

/-- **Source:** Jech, Chapter 8, high coordinate tails in equations (8.5)–(8.6), pp.94–95.
**Definition:** The high-value set retains domain arguments whose function values are at least the given ordinal bound.
**Rationale:** These are the stationary domains on which Fodor produces large constant labels.
**Formalization:** The non-strict ordinal comparison is actual inclusion. -/
noncomputable def highValues (f S a : V) : V := sep S (fun x => a ⊆ˢ value f x)

/-- **Source:** Jech, Chapter 8, equations (8.5)–(8.6), pp.94–95.
**Statement:** High-value membership is domain membership and the inclusive lower bound on the value.
**Proof:** Expand Separation.
**Formalization:** Equality at the threshold is included. -/
theorem mem_highValues {f S a x : V} :
    x ∈ˢ highValues f S a ↔ x ∈ˢ S ∧ a ⊆ˢ value f x := mem_sep

/-- **Source:** Jech, Chapter 8, final fibre argument in Lemma 8.8 and Theorem 8.10, pp.94–95.
**Statement:** A regressive graph with stationary high-value tails has cofinally many stationary fibre labels.
**Proof:** Apply Fodor to the restriction to each stationary tail and use a point of its constant fibre to retain the requested lower bound.
**Formalization:** The good-label set and all restrictions are internal; Fodor consumes the displayed Choice argument. -/
theorem cofinal_stationary_fibres_of_highValues (hAC : AxiomOfChoice V)
    {k S f : V} (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k)
    (hS : S ⊆ˢ k) (hf : IsRegressiveOn f S)
    (hhigh : ∀ a, a ∈ˢ k → IsStationary k (highValues f S a)) :
    IsCofinalSubset (sep k (fun g => IsStationary k (stationaryFiber f S g))) k := by
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  apply (cofinalSubset_iff_above hk.1.ordinal sep_subset).mpr
  intro a ha
  let T := highValues f S (vsucc a)
  have hTk : T ⊆ˢ S := sep_subset
  have hT := hhigh (vsucc a) (hlim.succ_mem ha)
  obtain ⟨g, hg, hstat⟩ := fodor_fibre hAC hk hu hT (hf.restrict hTk)
  have hsub : stationaryFiber (restrict f T) T g ⊆ˢ stationaryFiber f S g := by
    intro x hx
    have hh := mem_stationaryFiber.mp hx
    refine mem_stationaryFiber.mpr ⟨hTk x hh.1, ?_⟩
    rw [value_restrict hf.1 (hf.2.1.symm ▸ hTk x hh.1) hh.1] at hh
    exact hh.2
  have hfull := hstat.mono hsub (Subset.trans sep_subset hS)
  obtain ⟨x, hx⟩ := hstat.inhabited hlim
  have hxT := (mem_stationaryFiber.mp hx).1
  have hxg := (mem_stationaryFiber.mp (hsub x hx)).2
  have hbound := (mem_highValues.mp hxT).2
  rw [hxg] at hbound
  exact ⟨g, mem_sep.mpr ⟨hg, hfull⟩, hbound a (self_mem_vsucc a)⟩

/-- **Source:** Jech, Chapter 8, partition conclusion from equations (8.5)–(8.6), pp.94–95.
**Statement:** A stationary high-tail regressive graph on a subset produces an exact stationary partition of every containing carrier subset.
**Proof:** Its good fibre labels are cofinal, and the canonical reindexing plus default-label construction completes the partition.
**Formalization:** Explicitly includes all leftover points of the larger original set. -/
theorem stationaryPartition_of_highValues (hAC : AxiomOfChoice V)
    {k S T f : V} (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k)
    (hS : S ⊆ˢ k) (hTS : T ⊆ˢ S) (hf : IsRegressiveOn f T)
    (hhigh : ∀ a, a ∈ˢ k → IsStationary k (highValues f T a)) :
    ∃ P, IsStationaryPartition P k S := by
  have hcof := cofinal_stationary_fibres_of_highValues hAC hk hu (Subset.trans hTS hS) hf hhigh
  exact stationaryPartition_of_cofinal_fibres hk hS hTS hcof
    (fun _ hg => (mem_sep.mp hg).2)

/-!
## A coordinate with stationary high tails

Suppose every point $\alpha$ of a stationary set comes with
a cofinal sequence of the same length $\lambda<\kappa$.
Some one coordinate has stationary high-value tails at every
bound. This is the content of equation (8.5), with $\lambda$
in place of $\omega$.

<details class="proof" markdown="1">
<summary>The common-length coordinate argument</summary>

Otherwise, for each coordinate $i<\lambda$, choose a bound
$\eta_i<\kappa$ and a club on which that coordinate stays
below $\eta_i$ whenever its argument lies in the stationary
set. Intersect the fewer than $\kappa$ clubs and bound the
supremum $\eta$ of all the $\eta_i$ below $\kappa$.
Choose a stationary point $\alpha$ in this intersection and
strictly above $\eta$. Every coordinate of its cofinal sequence
is at most $\eta$, which forces $\alpha\leq\eta$, a
contradiction. The bound and club choices are both explicit
applications of Choice to internal bounded families.

</details>
-/

/-- **Source:** Jech, Chapter 8, coordinate functions in equation (8.5), p.94.
**Definition:** A coordinate graph evaluates the indicated coordinate of each sequence in the indexed family.
**Rationale:** Fodor is applied to one actual function on the stationary argument set.
**Formalization:** Both levels of the sequence family are set-coded graphs. -/
noncomputable def cofinalCoordinate (F S i : V) : V :=
  graph S (fun a => value (value F a) i)

/-- **Source:** Jech, Chapter 8, equation (8.5) and its generalization, p.94.
**Statement:** A stationary family of cofinal maps of one common length below the cardinal has a coordinate whose every high-value tail is stationary.
**Proof:** Select one failing bound and avoiding club per coordinate, intersect the clubs, bound the selected values, and contradict cofinality above their common bound.
**Formalization:** Works for any internal common domain ordinal below k; all selected bounds and clubs are actual functions from that domain.
**Axiom note:** The two simultaneous selections consume the explicit Choice premise. -/
theorem uniform_cofinal_high_coordinate (hAC : AxiomOfChoice V) {k S g F : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (hg : g ∈ˢ k)
    (hS : IsStationary k S)
    (hF : ∀ a, a ∈ˢ S → IsCofinalMap (value F a) g a) :
    ∃ i, i ∈ˢ g ∧ ∀ b, b ∈ˢ k → IsStationary k (highValues (cofinalCoordinate F S i) S b) := by
  classical
  apply Classical.byContradiction
  intro hnone
  have hbad : ∀ i, i ∈ˢ g → ∃ b, b ∈ˢ k ∧
      ¬ IsStationary k (highValues (cofinalCoordinate F S i) S b) := by
    intro i hi
    apply Classical.byContradiction
    intro hn
    apply hnone
    refine ⟨i, hi, ?_⟩
    intro b hb
    apply Classical.byContradiction
    intro hstat
    exact hn ⟨b, hb, hstat⟩
  obtain ⟨e, he, hbad_e⟩ := hAC.select g k
    (fun i b => ¬ IsStationary k (highValues (cofinalCoordinate F S i) S b)) hbad
  obtain ⟨C, _, hC⟩ := hAC.select g (power k)
    (fun i D => IsClub k D ∧ ∀ a, a ∈ˢ highValues (cofinalCoordinate F S i) S (value e i) → ¬ a ∈ˢ D) (by
      intro i hi
      obtain ⟨D, hD, hav⟩ := (nonstationary_iff_avoidingClub
        (Subset.trans (sep_subset : highValues (cofinalCoordinate F S i) S (value e i) ⊆ˢ S) hS.subset)).mp
          (hbad_e i hi)
      exact ⟨D, mem_power.mpr hD.subset, hD, hav⟩)
  have hclub := isClub_indexedInter hk hu hg (fun i hi => (hC i hi).1)
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  have hb := (small_domain_bounded hlim (ne_empty_of_mem hu) (hk.2.2.symm ▸ hg) he).2
  have ht := isClub_finalSegment hlim hb
  obtain ⟨a, haS, haBoth⟩ := hS.meets _ (hclub.inter ht hk hu)
  have haC := mem_indexedInter.mp (mem_inter.mp haBoth).1
  have hba := (mem_finalSegment.mp (mem_inter.mp haBoth).2).2
  have hseq := hF a haS
  have hao := hk.1.ordinal.mem (hS.subset a haS)
  have hvals : ∀ i, i ∈ˢ g → value (value F a) i ⊆ˢ sequenceSup e := by
    intro i hi
    have hvO := hao.mem (function_value_mem hseq.1 hi)
    have heO := hk.1.ordinal.mem (function_value_mem he hi)
    have hnot : ¬ value e i ⊆ˢ value (value F a) i := by
      intro hge
      apply (hC i hi).2 a ?_ (haC.2 i hi)
      refine mem_highValues.mpr ⟨haS, ?_⟩
      rwa [show value (cofinalCoordinate F S i) a = value (value F a) i from value_graph_on S _ haS]
    have hle : value (value F a) i ⊆ˢ value e i := by
      rcases hvO.subset_total heO with h | h
      · exact h
      · exact (hnot h).elim
    exact Subset.trans hle (value_subset_sequenceSup he.1 (he.2.1.symm ▸ hi))
  have hab : a ⊆ˢ sequenceSup e := by
    rw [← hseq.2]
    apply union_subset_iff.mpr
    intro y hy
    obtain ⟨i, hip⟩ := mem_ran.mp hy
    have hi := hseq.1.2.1 ▸ mem_dom.mpr ⟨y, hip⟩
    exact (value_eq_of_pair hseq.1.1 hip) ▸ hvals i hi
  exact (hk.1.ordinal.mem hb).not_mem_self (hab _ hba)

/-- **Source:** Jech, Chapter 8, cofinal sequences at members of equation (8.4), p.94.
**Statement:** A nonzero value of the canonical cofinality operation has an increasing cofinal sequence of exactly that length.
**Proof:** A nonzero value excludes the failed totalization branch of the existing least-length definition; its successful branch supplies the sequence.
**Formalization:** This is an existence statement extracted from Chapter 3's definition, not a simultaneous selection over many ordinals. -/
theorem cofinality_nonzero_has_sequence {a : V} (hne : cofinality a ≠ empty) :
    ∃ f, IsIncreasingCofinalSequence f (cofinality a) a := by
  classical
  unfold cofinality at hne ⊢
  split at hne
  next h =>
    rw [dite_eq_left h]
    exact (Classical.choose_spec h).1
  next h => exact (hne rfl).elim

/-!
## Lemma 8.8: splitting a fixed cofinality class

**Statement.** Every stationary subset of $E^\kappa_\omega$
is the disjoint union of $\kappa$ stationary sets. More
generally the same conclusion holds for a stationary subset of
$E^\kappa_\lambda$, whenever $\lambda<\kappa$ is an
infinite regular cardinal.

<details class="proof" markdown="1">
<summary>Proof</summary>

Choose for each stationary argument an increasing cofinal graph
of length $\lambda$. Such graphs all lie in the fixed set
$\mathcal P(\kappa\times\kappa)$, which provides a bounded
candidate carrier for Choice. The preceding coordinate theorem
gives one coordinate with stationary high tails. Each of its
values lies below its argument, so the coordinate graph is
regressive. Fodor and the high-tail criterion supply cofinally
many stationary fibre labels. Reindex them and assign leftover
points label zero to obtain the exact partition.

</details>
-/

/-- **Source:** Jech, Chapter 8, Lemma 8.8 and its regular-lambda generalization, p.94.
**Statement:** A stationary subset of a fixed infinite regular cofinality class can be partitioned into the ambient cardinal's many disjoint stationary pieces; the partition can cover any larger carrier subset as well.
**Proof:** Select the increasing cofinal graphs, find a high stationary coordinate, apply the regressive high-tail partition criterion, and include leftovers by its total labelling.
**Formalization:** Bounds every selected graph in the same internal power set of the cardinal square and retains exact union coverage.
**Axiom note:** The selection and Fodor steps use the explicit Choice argument. -/
theorem stationary_partition_of_cofinalityClass (hAC : AxiomOfChoice V)
    {k l S W : V} (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k)
    (hl : IsRegularCardinal l) (hlk : l ∈ˢ k)
    (hS : S ⊆ˢ k) (hW : IsStationary k W) (hWS : W ⊆ˢ S)
    (hWE : W ⊆ˢ cofinalityClass k l) : ∃ P, IsStationaryPartition P k S := by
  have hln : l ≠ empty := ne_empty_of_mem (hl.2.1 empty empty_mem_omega)
  obtain ⟨F, _, hF⟩ := hAC.select W (power (prod k k))
    (fun a s => IsIncreasingCofinalSequence s l a) (by
      intro a ha
      have hacf := (mem_cofinalityClass.mp (hWE a ha)).2
      have hcfne : cofinality a ≠ empty := fun he => hln (hacf.symm.trans he)
      obtain ⟨s, hs⟩ := cofinality_nonzero_has_sequence hcfne
      rw [hacf] at hs
      refine ⟨s, mem_power.mpr ?_, hs⟩
      intro p hp
      obtain ⟨i, hi, y, hy, rfl⟩ := mem_prod.mp (function_subset_prod hs.1.1 p hp)
      exact kpair_mem_prod.mpr ⟨hk.1.ordinal.transitive _ _ hlk hi,
        hk.1.ordinal.transitive _ _ (hW.subset a ha) hy⟩)
  obtain ⟨i, hi, hhigh⟩ := uniform_cofinal_high_coordinate hAC hk hu hlk hW
    (fun a ha => (hF a ha).1)
  let f := cofinalCoordinate F W i
  have hf : IsRegressiveOn f W := by
    refine ⟨graph_isFunction _ _, dom_graph _ _, ?_, ?_⟩
    · intro a ha
      rw [show value f a = value (value F a) i from value_graph_on W _ ha]
      exact (hk.1.ordinal.mem (hW.subset a ha)).mem (function_value_mem (hF a ha).1.1 hi)
    · intro a ha _
      rw [show value f a = value (value F a) i from value_graph_on W _ ha]
      exact function_value_mem (hF a ha).1.1 hi
  exact stationaryPartition_of_highValues hAC hk hu hS hWS hf hhigh

/-- **Source:** Jech, Chapter 8, Lemma 8.8, p.94.
**Statement:** Every stationary subset of the cofinality-omega class is the exact disjoint union of k stationary sets.
**Proof:** Specialize the stronger regular-cofinality theorem to the proved regularity of omega.
**Formalization:** Returns the actual cardinal-indexed partition graph with full coverage. -/
theorem stationary_omega_partition (hAC : AxiomOfChoice V) {k W : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k)
    (hW : IsStationary k W) (hWE : W ⊆ˢ cofinalityClass k omega) :
    ∃ P, IsStationaryPartition P k W :=
  stationary_partition_of_cofinalityClass hAC hk hu
    ⟨omega_isCardinal, Subset.refl omega, cofinality_omega⟩ hu hW.subset hW (Subset.refl W) hWE

/-!
## The singular-ordinal reduction

If a stationary set consists of positive limit ordinals whose
cofinalities are strictly smaller than themselves, the cofinality
assignment is regressive. Fodor makes its value constant on a
stationary subset. That constant is an infinite regular cardinal,
because it is the cofinality of any point in the subset. The
fixed-cofinality splitting theorem then partitions the original
set, with the same explicit treatment of leftover points.

To reach this reduction in the general theorem, we may divide a
stationary set by any property: at least one of the two parts
remains stationary. If the first part is avoided by a club, the
stationary set's intersection with that club lies in the second
part.
-/

/-- **Source:** Jech, Chapter 8, stationary case divisions before Theorem 8.10, pp.94–95.
**Statement:** One of the two parts cut out by a predicate on a stationary set is stationary.
**Proof:** If the first part is nonstationary, intersect the original set with an avoiding club and include that stationary intersection in the complementary part.
**Formalization:** Both parts are actual separated subsets; the proof needs no simultaneous Choice. -/
theorem IsStationary.either_part {k S : V} (hS : IsStationary k S)
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) (P : V → Prop) :
    IsStationary k (sep S P) ∨ IsStationary k (sep S (fun a => ¬ P a)) := by
  classical
  by_cases hp : IsStationary k (sep S P)
  · exact Or.inl hp
  · obtain ⟨C, hC, hav⟩ := (nonstationary_iff_avoidingClub (Subset.trans sep_subset hS.subset)).mp hp
    apply Or.inr
    apply (hS.inter_club hC hk hu).mono ?_ (Subset.trans sep_subset hS.subset)
    intro a ha
    have hh := mem_inter.mp ha
    exact mem_sep.mpr ⟨hh.1, fun hPa => hav a (mem_sep.mpr ⟨hh.1, hPa⟩) hh.2⟩

/-- **Source:** Jech, Chapter 8, singular-ordinal reduction after Lemma 8.8, p.94.
**Statement:** If a stationary subset consists of positive limit ordinals with strictly smaller cofinalities, every containing carrier subset has an exact stationary partition into k pieces.
**Proof:** Fodor makes the regressive cofinality map constant on a stationary subset; its value is regular, and the fixed-cofinality partition theorem applies.
**Formalization:** Explicit positive-limit premises match the domain of Chapter 3's cofinality specification and avoid relying on its out-of-domain totalization. -/
theorem stationary_partition_of_regressive_cofinality (hAC : AxiomOfChoice V)
    {k S W : V} (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k)
    (hS : S ⊆ˢ k) (hW : IsStationary k W) (hWS : W ⊆ˢ S)
    (hpoints : ∀ a, a ∈ˢ W → IsLimitOrdinal a ∧ a ≠ empty ∧ cofinality a ∈ˢ a) :
    ∃ P, IsStationaryPartition P k S := by
  let f := graph W cofinality
  have hf : IsRegressiveOn f W := by
    refine ⟨graph_isFunction _ _, dom_graph _ _, ?_, ?_⟩
    · intro a ha
      rw [show value f a = cofinality a from value_graph_on W _ ha]
      exact (cofinality_isCardinal (hpoints a ha).1 (hpoints a ha).2.1).ordinal
    · intro a ha _
      rw [show value f a = cofinality a from value_graph_on W _ ha]
      exact (hpoints a ha).2.2
  obtain ⟨l, hlk, hT⟩ := fodor_fibre hAC hk hu hW hf
  let T := stationaryFiber f W l
  have hTcof : ∀ a, a ∈ˢ T → cofinality a = l := by
    intro a ha
    have hh := mem_stationaryFiber.mp ha
    have he := hh.2
    rwa [show value f a = cofinality a from value_graph_on W _ hh.1] at he
  have hkl := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  obtain ⟨a, ha⟩ := hT.inhabited hkl
  have haW := (mem_stationaryFiber.mp ha).1
  have hl : IsRegularCardinal l := hTcof a ha ▸
    cofinality_regular (hpoints a haW).1 (hpoints a haW).2.1
  apply stationary_partition_of_cofinalityClass hAC hk hu hl hlk hS hT
    (Subset.trans sep_subset hWS)
  intro b hb
  exact mem_cofinalityClass.mpr ⟨hT.subset b hb, hTcof b hb⟩

end Jech.Chapter08
