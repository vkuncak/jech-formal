import Jech.Chapter07.FunctionPartitions

/-!
# A filter whose ultrafilter extensions are not p-points

## Cofinite behavior in almost every block

Partition a carrier $S$ into countably infinitely many infinite
pieces. Declare $X\subseteq S$ large when, in all but finitely
many pieces $A$, the set $A\setminus X$ is finite. Thus a large
set must occupy almost all of almost every block. The two occurrences
of “almost all” refer to different finite exceptions: finitely many
blocks may be ignored, and each remaining block may lose finitely
many of its own points.

This is the filter in equation **(7.6)**. We first construct it
directly from the family of parts. The indexed-membership theorem
then verifies exactly the source formula for any actual enumeration
of those parts by $\omega$.

<details class="proof" markdown="1">
<summary>Proof that this is a proper filter</summary>

The whole carrier loses no point in any block. The empty set loses
infinitely many points in every block, so it has infinitely many bad
blocks and is not large. Enlarging a set can only reduce its bad-block
family. For an intersection, a block that is good for both sets is
still good: its missing points lie in the union of their two finite
exception sets. The bad blocks of the intersection therefore lie in
the union of the two finite bad-block families.

The family formulation and the indexed formulation agree because an
enumerating bijection carries the bad indices bijectively onto the bad
parts. Finite image and inverse-image arguments transfer finiteness in
both directions.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, equation (7.6), p.76.
**Definition:** Bad blocks are partition parts with infinitely many points outside X.
**Rationale:** The source's outer finite exception is a finite family of these blocks.
**Formalization:** Separation forms the actual bad-block subfamily. -/
noncomputable def badCofiniteBlocks (P X : V) : V :=
  sep P (fun A => ¬ FiniteSet (diff A X))

/-- **Source:** Jech, Chapter 7, equation (7.6), p.76.
**Definition:** The eventual-cofinite family consists of carrier subsets with finitely many bad blocks.
**Rationale:** This is cofinite behavior inside all but finitely many partition pieces.
**Formalization:** The resulting family is a set bounded by the carrier's power set. -/
noncomputable def eventualCofiniteFilter (S P : V) : V :=
  sep (power S) (fun X => FiniteSet (badCofiniteBlocks P X))

/-- **Source:** Jech, Chapter 7, equation (7.6), p.76.
**Statement:** Membership is carrier inclusion and finiteness of the bad-block family.
**Proof:** Expand Separation and power-set membership.
**Formalization:** Applies before any partition hypotheses. -/
theorem mem_eventualCofiniteFilter {S P X : V} :
    X ∈ˢ eventualCofiniteFilter S P ↔
      X ⊆ˢ S ∧ FiniteSet (badCofiniteBlocks P X) := by
  rw [eventualCofiniteFilter, mem_sep, mem_power_iff_subset]

private theorem all_blocks_good {S P X : V} (hXS : X ⊆ˢ S)
    (hgood : ∀ A, A ∈ˢ P → FiniteSet (diff A X)) :
    X ∈ˢ eventualCofiniteFilter S P := by
  have he : badCofiniteBlocks P X = empty := eq_empty
    (fun A hA => (mem_sep.mp hA).2 (hgood A (mem_sep.mp hA).1))
  exact mem_eventualCofiniteFilter.mpr ⟨hXS, he.symm ▸ empty_finiteSet⟩

/-- **Source:** Jech, Chapter 7, exact indexed reading of equation (7.6), p.76.
**Statement:** Under a bijective enumeration of the parts, membership means that only finitely many natural indices have a noncofinite trace.
**Proof:** The enumerating map and its inverse carry bad indices and bad parts to each other, preserving finiteness.
**Formalization:** The index exception set is an actual subset of omega and the enumeration is an internal bijection. -/
theorem mem_eventualCofiniteFilter_indexed {S P X e : V}
    (he : IsBijectionFrom e omega P) :
    X ∈ˢ eventualCofiniteFilter S P ↔ X ⊆ˢ S ∧
      FiniteSet (sep (omega : V) (fun n => ¬ FiniteSet (diff (value e n) X))) := by
  rw [mem_eventualCofiniteFilter]
  let I := sep (omega : V) (fun n => ¬ FiniteSet (diff (value e n) X))
  have hforward : FiniteSet (badCofiniteBlocks P X) → FiniteSet I := by
    intro hf
    apply finiteSet_subset (finiteSet_image hf (value (inverse e)))
    intro n hn
    have hh := mem_sep.mp hn
    exact mem_image.mpr ⟨value e n,
      mem_sep.mpr ⟨function_value_mem he.1 hh.1, hh.2⟩,
      (bijection_inverse_value he hh.1).symm⟩
  have hback : FiniteSet I → FiniteSet (badCofiniteBlocks P X) := by
    intro hf
    apply finiteSet_subset (finiteSet_image hf (value e))
    intro A hA
    have hh := mem_sep.mp hA
    obtain ⟨n, hn, hv⟩ := surjection_value_surjective ⟨he.1, he.2.2⟩ hh.1
    exact mem_image.mpr ⟨n, mem_sep.mpr ⟨hn, hv.symm ▸ hh.2⟩, hv.symm⟩
  exact ⟨fun h => ⟨h.1, hforward h.2⟩, fun h => ⟨h.1, hback h.2⟩⟩

/-- **Source:** Jech, Chapter 7, properness of the filter in equation (7.6), p.76.
**Statement:** A countably infinite partition into infinite pieces defines a proper eventual-cofinite filter.
**Proof:** Verify the carrier and empty cases, bound intersection bad blocks by a finite union, and use monotonicity under enlargement.
**Formalization:** Every block and every exceptional family is an internal set; no Choice premise is used. -/
theorem eventualCofiniteFilter_isFilter {S P : V} (hP : IsPartition P S)
    (hc : CountableSet P) (hinf : ∀ A, A ∈ˢ P → InfiniteSet A) :
    IsFilterOn (eventualCofiniteFilter S P) S := by
  classical
  refine ⟨sep_subset, ?_, ?_, ?_, ?_⟩
  · apply all_blocks_good (Subset.refl S)
    intro A hA
    have he : diff A S = empty := eq_empty
      (fun x hx => (mem_diff.mp hx).2 (partition_part_subset hP hA x (mem_diff.mp hx).1))
    exact he.symm ▸ empty_finiteSet
  · intro h
    have he : badCofiniteBlocks P empty = P := by
      apply ext
      intro A
      constructor
      · exact fun ha => (mem_sep.mp ha).1
      · intro hA
        apply mem_sep.mpr
        refine ⟨hA, ?_⟩
        have hd : diff A (empty : V) = A := by
          apply ext
          intro x
          exact ⟨fun hx => (mem_diff.mp hx).1,
            fun hx => mem_diff.mpr ⟨hx, not_mem_empty x⟩⟩
        intro hf
        exact hinf A hA (hd ▸ hf)
    exact hc.infinite (he ▸ (mem_eventualCofiniteFilter.mp h).2)
  · intro X Y hX hY
    have hx := mem_eventualCofiniteFilter.mp hX
    have hy := mem_eventualCofiniteFilter.mp hY
    refine mem_eventualCofiniteFilter.mpr
      ⟨Subset.trans (inter_subset_left X Y) hx.1,
        finiteSet_subset (finiteSet_binUnion hx.2 hy.2) ?_⟩
    intro A hA
    have hh := mem_sep.mp hA
    by_cases hbadX : ¬ FiniteSet (diff A X)
    · exact mem_binUnion.mpr (Or.inl (mem_sep.mpr ⟨hh.1, hbadX⟩))
    · by_cases hbadY : ¬ FiniteSet (diff A Y)
      · exact mem_binUnion.mpr (Or.inr (mem_sep.mpr ⟨hh.1, hbadY⟩))
      · apply (hh.2 ?_).elim
        apply finiteSet_subset (finiteSet_binUnion
          (Classical.not_not.mp hbadX) (Classical.not_not.mp hbadY))
        intro x hxA
        have hp := mem_diff.mp hxA
        by_cases hxx : x ∈ˢ X
        · exact mem_binUnion.mpr (Or.inr (mem_diff.mpr
            ⟨hp.1, fun hyy => hp.2 (mem_inter.mpr ⟨hxx, hyy⟩)⟩))
        · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hp.1, hxx⟩))
  · intro X Y hX hYS hXY
    refine mem_eventualCofiniteFilter.mpr
      ⟨hYS, finiteSet_subset (mem_eventualCofiniteFilter.mp hX).2 ?_⟩
    intro A hA
    have hh := mem_sep.mp hA
    refine mem_sep.mpr ⟨hh.1, ?_⟩
    intro hf
    apply hh.2
    apply finiteSet_subset hf
    intro x hx
    have hp := mem_diff.mp hx
    exact mem_diff.mpr ⟨hp.1, fun hxX => hp.2 (hXY x hxX)⟩

/-!
## Why every extension fails the p-point condition

Each individual partition piece is small in every ultrafilter
extending this filter: its complement is cofinite in every other
piece, so the complement belongs to the filter. Yet a set meeting
every piece only finitely is also small. Its complement is cofinite
inside every piece and therefore belongs to the filter as well.

Thus the original partition witnesses failure of the p-point
condition in every ultrafilter extension. The filter also contains
every cofinite subset of the carrier, so every such extension is
nonprincipal. Applying the ultrafilter extension theorem gives the
required example once such a partition has been supplied.

<details class="proof" markdown="1">
<summary>Proof of the obstruction</summary>

For one part $A$, the only possible bad block for $S\setminus A$
is $A$ itself, a finite family of exceptions. If $X$ meets every
part finitely, then $A\setminus(S\setminus X)=A\cap X$ is finite
for every part $A$, so there are no bad blocks for $S\setminus X$.
A proper filter cannot contain both a set and its complement.

For a cofinite $X$, each difference $A\setminus X$ lies in the
finite set $S\setminus X$. Hence the entire Fréchet filter is
included. The existence of an ultrafilter extension uses the explicit
set-theoretic Axiom of Choice; the obstruction for any given extension
does not add Choice.

</details>
-/

/-- **Source:** Jech, Chapter 7, nonprincipality in the example following (7.6), p.76.
**Statement:** The eventual-cofinite family contains the Fréchet family of its carrier.
**Proof:** Every block exception is contained in the finite carrier complement.
**Formalization:** Only the partition carrier bounds are needed for this inclusion. -/
theorem frechet_subset_eventualCofiniteFilter {S P : V} (hP : IsPartition P S) :
    frechetFilter S ⊆ˢ eventualCofiniteFilter S P := by
  intro X hX
  have hh := mem_frechetFilter.mp hX
  apply all_blocks_good hh.1
  intro A hA
  apply finiteSet_subset hh.2
  intro x hx
  have hp := mem_diff.mp hx
  exact mem_diff.mpr ⟨partition_part_subset hP hA x hp.1, hp.2⟩

/-- **Source:** Jech, Chapter 7, small pieces in the example following (7.6), p.76.
**Statement:** The complement of each partition piece belongs to the eventual-cofinite family.
**Proof:** All other blocks have empty exception; the sole possible bad block is the named piece.
**Formalization:** Finiteness concerns the singleton family of exceptional blocks. -/
theorem eventualCofiniteFilter_complement_part {S P A : V}
    (hP : IsPartition P S) (hA : A ∈ˢ P) :
    diff S A ∈ˢ eventualCofiniteFilter S P := by
  classical
  refine mem_eventualCofiniteFilter.mpr
    ⟨sep_subset, finiteSet_subset (finiteSet_singleton A) ?_⟩
  intro B hB
  have hh := mem_sep.mp hB
  apply mem_sing.mpr
  apply Classical.byContradiction
  intro hne
  apply hh.2
  have he : diff B (diff S A) = empty := by
    apply eq_empty
    intro x hx
    have hp := mem_diff.mp hx
    apply hp.2
    exact mem_diff.mpr ⟨partition_part_subset hP hh.1 x hp.1,
      fun hxA => hP.2.1 B A hh.1 hA hne x hp.1 hxA⟩
  exact he.symm ▸ empty_finiteSet

/-- **Source:** Jech, Chapter 7, failure of the p-point property after (7.6), p.76.
**Statement:** Every ultrafilter extending the eventual-cofinite filter of a countable partition fails the p-point condition.
**Proof:** Its pieces are small, but the complement of every finite-on-pieces selector is already large.
**Formalization:** The supplied partition is the actual witness to failure; the conclusion is not an assumed independence result. -/
theorem eventualCofinite_extension_not_pPoint {S P U : V}
    (hP : IsPartition P S) (hc : CountableSet P)
    (hU : IsUltrafilterOn U S) (hext : eventualCofiniteFilter S P ⊆ˢ U) :
    ¬ IsPPointOn U S := by
  intro hp
  have hsmall : ∀ A, A ∈ˢ P → ¬ A ∈ˢ U := by
    intro A hA hAU
    exact hU.complement_not_mem hAU (hext _ (eventualCofiniteFilter_complement_part hP hA))
  obtain ⟨X, hX, hfinite⟩ := hp.partition_finite P hP hc hsmall
  have hcomp : diff S X ∈ˢ eventualCofiniteFilter S P := by
    apply all_blocks_good sep_subset
    intro A hA
    apply finiteSet_subset (hfinite A hA)
    intro x hx
    have hh := mem_diff.mp hx
    have hxX : x ∈ˢ X := Classical.byContradiction
      (fun hn => hh.2 (mem_diff.mpr ⟨partition_part_subset hP hA x hh.1, hn⟩))
    exact mem_inter.mpr ⟨hxX, hh.1⟩
  exact hU.complement_not_mem hX (hext _ hcomp)

/-- **Source:** Jech, Chapter 7, existence example following equation (7.6), p.76.
**Statement:** A countably infinite partition into infinite pieces yields a nonprincipal ultrafilter that is not a p-point.
**Proof:** Extend the constructed proper filter, use its Fréchet inclusion, and apply the partition obstruction.
**Formalization:** Returns the actual ultrafilter family and its inclusion of the specified filter.
**Axiom note:** Existence of the extension uses the explicit AC premise. -/
theorem non_pPoint_extension_exists {S P : V} (hAC : AxiomOfChoice V)
    (hP : IsPartition P S) (hc : CountableSet P)
    (hinf : ∀ A, A ∈ˢ P → InfiniteSet A) :
    ∃ U, IsUltrafilterOn U S ∧ ¬ IsPrincipalFilterOn U S ∧
      ¬ IsPPointOn U S ∧ eventualCofiniteFilter S P ⊆ˢ U := by
  obtain ⟨U, hU, hext⟩ := ultrafilter_extension hAC
    (eventualCofiniteFilter_isFilter hP hc hinf)
  exact ⟨U, hU, hU.nonprincipal_of_frechet
      (Subset.trans (frechet_subset_eventualCofiniteFilter hP) hext),
    eventualCofinite_extension_not_pPoint hP hc hU hext, hext⟩

/-!
## The example exists on the natural numbers

The required partition of $\omega$ can be built without any Choice
assumption. Chapter 3 constructed a bijection between $\omega\times
\omega$ and $\omega$. Send each row $\{n\}\times\omega$ through
that bijection. The row images are pairwise disjoint, cover $\omega$,
and are each countably infinite. Distinct rows give distinct parts,
so their family is countably infinite as well.

Combining this concrete partition with the preceding extension theorem
gives a nonprincipal ultrafilter on $\omega$ that is not a p-point,
under the explicit Axiom of Choice used for the extension.

<details class="proof" markdown="1">
<summary>Proof of the concrete existence statement</summary>

For a fixed row index $n$, the map sending $m$ to the code of $(n,m)$
is a bijection onto its row image. If two row images share a point,
injectivity of the pairing bijection makes their first coordinates
equal. Surjectivity of the pairing map makes their union all of
$\omega$. The map from $n$ to its row image is itself a bijection
onto the partition family. These are actual graph witnesses for
every claimed countability assertion.

</details>
-/

/-- **Source:** Jech, Chapter 7, infinite-piece partition used in (7.6), p.76.
**Statement:** Omega has a countably infinite partition all of whose parts are countably infinite.
**Proof:** Transport the rows of the natural-number square through its proved bijection with omega.
**Formalization:** Each row image and the whole partition are Replacement images, with explicit internal bijection graphs. -/
theorem countably_infinite_partition_omega :
    ∃ P, IsPartition P (omega : V) ∧ CountableSet P ∧
      ∀ A, A ∈ˢ P → CountableSet A := by
  obtain ⟨b, hb⟩ := omega_square_countable (V := V)
  let row := fun n => image (fun m => value b (kpair n m)) (omega : V)
  let P := image row (omega : V)
  have hrow_mem : ∀ n, n ∈ˢ (omega : V) → row n ⊆ˢ (omega : V) := by
    intro n hn x hx
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
    exact function_value_mem hb.1 (kpair_mem_prod.mpr ⟨hn, hm⟩)
  have hrow_countable : ∀ n, n ∈ˢ (omega : V) → CountableSet (row n) := by
    intro n hn
    apply EquinumerousSets.symm
    refine ⟨graph (omega : V) (fun m => value b (kpair n m)),
      graph_isBijectionFrom ?_ ?_ ?_⟩
    · intro m hm
      exact mem_image.mpr ⟨m, hm, rfl⟩
    · intro m k hm hk he
      have hp := bijection_value_injective hb
        (kpair_mem_prod.mpr ⟨hn, hm⟩) (kpair_mem_prod.mpr ⟨hn, hk⟩) he
      exact (ordered_pair_eq_iff.mp hp).2
    · intro x hx
      obtain ⟨m, hm, he⟩ := mem_image.mp hx
      exact ⟨m, hm, he.symm⟩
  have hrow_same : ∀ n m, n ∈ˢ (omega : V) → m ∈ˢ (omega : V) →
      ∀ x, x ∈ˢ row n → x ∈ˢ row m → n = m := by
    intro n m hn hm x hx hy
    obtain ⟨i, hi, hxi⟩ := mem_image.mp hx
    obtain ⟨j, hj, hxj⟩ := mem_image.mp hy
    have hp := bijection_value_injective hb
      (kpair_mem_prod.mpr ⟨hn, hi⟩) (kpair_mem_prod.mpr ⟨hm, hj⟩)
      (hxi.symm.trans hxj)
    exact (ordered_pair_eq_iff.mp hp).1
  have hrow_inj : ∀ n m, n ∈ˢ (omega : V) → m ∈ˢ (omega : V) → row n = row m → n = m := by
    intro n m hn hm he
    have hx : value b (kpair n empty) ∈ˢ row n :=
      mem_image.mpr ⟨empty, empty_mem_omega, rfl⟩
    exact hrow_same n m hn hm _ hx (he ▸ hx)
  refine ⟨P, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro A hA
      obtain ⟨n, _hn, rfl⟩ := mem_image.mp hA
      exact ⟨value b (kpair n empty), mem_image.mpr ⟨empty, empty_mem_omega, rfl⟩⟩
    · intro A C hA hC hne x hxA hxC
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hA
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hC
      exact hne (congrArg row (hrow_same n m hn hm x hxA hxC))
    · apply ext
      intro x
      constructor
      · intro hx
        obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hA
        exact hrow_mem n hn x hxA
      · intro hx
        obtain ⟨p, hp, hpx⟩ := surjection_value_surjective ⟨hb.1, hb.2.2⟩ hx
        obtain ⟨n, hn, m, hm, rfl⟩ := mem_prod.mp hp
        exact mem_sUnion.mpr ⟨row n, mem_image.mpr ⟨n, hn, rfl⟩,
          mem_image.mpr ⟨m, hm, hpx.symm⟩⟩
  · apply EquinumerousSets.symm
    refine ⟨graph (omega : V) row, graph_isBijectionFrom ?_ hrow_inj ?_⟩
    · intro n hn
      exact mem_image.mpr ⟨n, hn, rfl⟩
    · intro A hA
      obtain ⟨n, hn, he⟩ := mem_image.mp hA
      exact ⟨n, hn, he.symm⟩
  · intro A hA
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hA
    exact hrow_countable n hn

/-- **Source:** Jech, Chapter 7, non-p-point existence following equation (7.6), p.76.
**Statement:** Assuming AC, there is a nonprincipal ultrafilter on omega that is not a p-point.
**Proof:** Use the explicitly constructed countably infinite partition of omega into infinite pieces, then extend its eventual-cofinite filter.
**Formalization:** Both the witnessing partition and the ultrafilter are actual sets in the original universe.
**Axiom note:** AC is needed only for the proved ultrafilter-extension step. -/
theorem non_pPoint_ultrafilter_exists (hAC : AxiomOfChoice V) :
    ∃ U, IsUltrafilterOn U (omega : V) ∧ ¬ IsPrincipalFilterOn U omega ∧
      ¬ IsPPointOn U omega := by
  obtain ⟨P, hP, hc, hparts⟩ := countably_infinite_partition_omega (V := V)
  obtain ⟨U, hU, hnon, hnot, _hext⟩ := non_pPoint_extension_exists
    hAC hP hc (fun A hA => (hparts A hA).infinite)
  exact ⟨U, hU, hnon, hnot⟩

end Jech.Chapter07
