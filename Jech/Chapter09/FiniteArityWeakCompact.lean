import Jech.Chapter09.FiniteProfileReduction
import Jech.Chapter09.WeakCompactTrees

/-!
# Every fixed finite arity at a weakly compact cardinal

## The strengthening after Lemma 9.26

**Statement.** If $\kappa$ is inaccessible and has the tree property,
then, for every natural number $n$ and every color carrier $I$ of
size below $\kappa$,

$$\kappa\longrightarrow(\kappa)^n_{|I|}.$$

In particular, every weakly compact cardinal has this property.
The conclusion is about each fixed finite arity. It does not assert
that one subset works simultaneously for all arities of a given
coloring of all finite subsets; that stronger demand is the Ramsey
cardinal property introduced next in the source.

The source indicates that a more elaborate version of the coloring-tree
argument gives this result. The construction here makes that elaboration
explicit. Pair colors record all earlier configuration colors, and
although the common profile carrier can be large, each fixed earlier
label admits fewer than $\kappa$ profiles. The locally bounded version
of the coloring-tree argument gives a full-sized end-homogeneous label
set. Its canonical endpoint coloring lowers the arity by one.

<details class="proof" markdown="1">
<summary>Proof by induction on the finite arity</summary>

At arity zero there is only the empty configuration. At arity one,
regularity gives a full-sized fiber of the point-coloring function.
These arguments include the empty-color boundary: a coloring with a
nonempty domain into the empty carrier cannot satisfy its stated typing.

For the step from a positive $n$ to $n+1$, start with the actual
successor-arity coloring. Form its pair-profile graph, whose later
colors at each label are bounded by the smaller function space on
that label's earlier $n$-configurations. The locally bounded tree
argument produces a set of size $\kappa$ on which these profiles
are end-homogeneous.

Retain a cardinal-length increasing suborder with no greatest point.
This permits the canonical later endpoint for every finite configuration.
Transport the induction hypothesis to this equinumerous carrier and
apply it to the lowered coloring. A full-sized homogeneous subset
results. Removing the largest point from each $(n+1)$-configuration
and using endpoint independence proves that the same subset is
homogeneous for the original coloring.

All colorings, profiles, endpoint assignments, suborders, and size
comparisons are internal graphs or internal sets. The same explicit
Axiom of Choice hypothesis supplies the cardinal estimates throughout;
the canonical least endpoints do not introduce a further selection
principle.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, the one-point case of the finite-arity strengthening after Lemma 9.26, p.121.
**Statement:** At a regular infinite cardinal, every singleton coloring with fewer colors has a full-sized homogeneous subset.
**Proof:** View singleton colors as an actual function on the points and use the regular full-fiber theorem.
**Formalization:** The exact singleton-configuration domain and the internal separated fiber are retained; AC is explicit in the cardinal fiber bound. -/
theorem regular_partition_one (hAC : AxiomOfChoice V) {k I : V}
    (hk : IsRegularCardinal k) (hI : CardinalLT I k) :
    PartitionRelation k k (vsucc empty) I := by
  intro f hf
  let g := graph k (fun x => value f (sing x))
  have hg : IsFunctionFrom g k I := by
    apply graph_isFunctionFrom
    intro x hx
    apply function_value_mem hf
    rw [subsetsOfSize_one]
    exact mem_image.mpr ⟨x, hx, rfl⟩
  obtain ⟨i, _, hsize⟩ := regular_function_full_fibre hAC hk (EquinumerousSets.refl k) hg hI
  let H := sep k (fun x => value g x = i)
  have hmono : IsMonochromaticOn f H (vsucc empty) i := by
    intro X hX
    obtain ⟨x, rfl⟩ := hasSize_one_iff.mp (mem_subsetsOfSize.mp hX).2
    have hx := mem_sep.mp ((mem_subsetsOfSize.mp hX).1 x (mem_sing.mpr rfl))
    have hv : value g x = i := hx.2
    rwa [show value g x = value f (sing x) from value_graph_on _ _ hx.1] at hv
  exact ⟨H, sep_subset, hsize, hmono.homogeneous⟩

/-- **Source:** Jech, Chapter 9, the inductive step in the finite-arity strengthening after Lemma 9.26, p.121.
**Statement:** At an inaccessible cardinal with the tree property, its full-sized partition relation at a positive finite arity implies the relation at the successor arity, with the same smaller color carrier.
**Proof:** Obtain a full-sized end-homogeneous pair-profile set from local smallness, retain a cardinal-length suborder with no greatest point, apply the given lower-arity relation to its canonical endpoint coloring, and recover every successor-configuration color.
**Formalization:** The pair profile, locally bounded tree, transported coloring, and final exact-size homogeneous subset are all proved internal constructions. -/
theorem treeProperty_partition_successor (hAC : AxiomOfChoice V) {k I n : V}
    (hk : IsInaccessibleCardinal hAC k) (hTP : HasTreeProperty k)
    (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) (hI : CardinalLT I k)
    (hpart : PartitionRelation k k n I) : PartitionRelation k k (vsucc n) I := by
  intro f hf
  obtain ⟨H, hH, hHsize, hend⟩ := treeProperty_locally_small_pair_coloring hAC hk hTP
    (pairProfileColoring_isColoring hk.1.1.ordinal hf hn)
    (pairProfileColoring_later_small hAC hk hf hn hI)
  obtain ⟨K, hKH, hKsize, hne, hnext⟩ := infinite_cardinal_suborder_noMaximum
    hk.1.1.ordinal hH hk.1.1 hk.1.2.1 hHsize
  have hK : K ⊆ˢ k := Subset.trans hKH hH
  have hendK : IsEndHomogeneousPairOn (pairProfileColoring k n f) K := by
    intro b hb a ha c hc hba hbc
    exact hend b (hKH b hb) a (hKH a ha) c (hKH c hc) hba hbc
  have hg := loweredProfileColoring_isColoring hk.1.1.ordinal hf hn hK hne hnext
  obtain ⟨L, hL, hLsize, hhom⟩ := (hpart.mono_source hKsize.symm.cardinalLE)
    (loweredProfileColoring k K n f) hg
  exact ⟨L, Subset.trans hL hK, hLsize,
    homogeneous_successor_of_loweredProfile hk.1.1.ordinal hn hn0 hK hne hnext hendK hL hhom⟩

/-- **Source:** Jech, Chapter 9, finite-arity strengthening immediately after Lemma 9.26, p.121.
**Statement:** An inaccessible cardinal with the tree property satisfies its full-sized partition relation at every fixed natural arity for every smaller actual color carrier.
**Proof:** Natural induction separates the empty-configuration and one-point bases, then applies the proved profile-coloring successor step at every positive lower arity.
**Formalization:** Arity ranges over the actual internal omega, every homogeneous subset has an internal bijection with k, and AC remains an explicit hypothesis. -/
theorem treeProperty_finite_partition (hAC : AxiomOfChoice V) {k I n : V}
    (hk : IsInaccessibleCardinal hAC k) (hTP : HasTreeProperty k)
    (hn : n ∈ˢ (omega : V)) (hI : CardinalLT I k) :
    PartitionRelation k k n I := by
  classical
  apply natural_induction (fun m => PartitionRelation k k m I) ?_ ?_ hn
  · exact partitionRelation_zero (CardinalLE.refl k)
  · intro m hm ih
    by_cases he : m = empty
    · subst m
      exact regular_partition_one hAC hk.1 hI
    · exact treeProperty_partition_successor hAC hk hTP hm he hI ih

/-- **Source:** Jech, Chapter 9, finite-arity consequence of weak compactness after Lemma 9.26, p.121.
**Statement:** A weakly compact cardinal satisfies the full-sized partition relation for each natural arity and every smaller actual color carrier.
**Proof:** Use its proved inaccessibility and tree property, then apply the full finite-arity induction.
**Formalization:** This is the fixed-arity conclusion; no simultaneous all-arities homogeneous subset or existence of a weakly compact cardinal is assumed. -/
theorem IsWeaklyCompactCardinal.finite_partition (hAC : AxiomOfChoice V) {k I n : V}
    (hk : IsWeaklyCompactCardinal k) (hn : n ∈ˢ (omega : V)) (hI : CardinalLT I k) :
    PartitionRelation k k n I :=
  treeProperty_finite_partition hAC (hk.inaccessible hAC) (lemma_9_26_i hAC hk) hn hI

end Jech.Chapter09
