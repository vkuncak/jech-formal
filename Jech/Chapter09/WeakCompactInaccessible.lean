import Jech.Chapter09.PartitionCardinals
import Jech.Chapter09.PairFibres
import Jech.Chapter09.SierpinskiPartition
import Jech.Chapter05.StrongLimits

/-!
# Why weak compactness implies inaccessibility

## Lemma 9.9

**Statement.** Every weakly compact cardinal is inaccessible: it is
uncountable, regular, and a strong limit.

Uncountability is already part of weak compactness. The other two
requirements express distinct obstructions to a homogeneous set of full
size. Singularity would split the cardinal into too few small pieces;
failure of the strong-limit property would embed it into a binary
function space whose two-order coloring rules out the required size.

<details class="proof" markdown="1">
<summary>Regularity</summary>

Suppose $\kappa$ were covered by $\lambda<\kappa$ sets, each of
cardinality below $\kappa$. Assign each point the least index of a set
containing it. This produces an actual function from $\kappa$ to
$\lambda$, with every fibre contained in one of the small covering sets.
It also disjointifies the cover without choosing anything arbitrarily.

Color a pair zero when the two labels agree and one otherwise. A
homogeneous set of cardinality $\kappa$ cannot have color zero, because
it would lie in a small fibre. It cannot have color one either, because
its distinct labels would inject it into $\lambda$. The small-cover
characterization of singularity therefore shows that $\kappa$ is regular.

</details>

<details class="proof" markdown="1">
<summary>The strong-limit property</summary>

Let $\mu<\kappa$ be a cardinal. A finite $\mu$ has finite binary power,
so this case is already below the uncountable $\kappa$. If $\mu$ is
infinite and $\kappa\le 2^\mu$, weak compactness would give

$$2^\mu\longrightarrow(\kappa)^2
  \quad\text{and hence}\quad
  2^\mu\longrightarrow(\mu^+)^2,$$

by enlarging the source and decreasing the requested homogeneous size.
The last relation contradicts Lemma 9.4. Consequently
$2^\mu<\kappa$ for every smaller cardinal $\mu$.

</details>

The regularity argument is choice-free once the internal partition
property is given. The strong-limit formulation uses the explicit
Choice parameter of the cardinal binary-power operation and of
Lemma 9.4. These are conditional implications; no inaccessible or weakly
compact cardinal is asserted to exist. The book's stronger statement
about how many inaccessible cardinals lie below a weakly compact one is
a forward reference to Chapter 17, not part of this proof.
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, the small-piece partition in Lemma 9.9, p.113.
**Statement:** A cardinal's binary pair partition property excludes a cover by fewer than that many smaller sets.
**Proof:** Label each point by its least covering index; same-fibre homogeneity would put a full-size set in one small member, and different-fibre homogeneity would inject it into the smaller index ordinal.
**Formalization:** The source's disjoint pieces are realized as fibres of a canonical actual graph, starting from the more general small-cover API. -/
theorem pair_partition_excludes_small_cover {k l F : V} (hk : IsCardinal k)
    (hpart : PartitionRelation k k (vsucc (vsucc empty)) (vsucc (vsucc empty))) (hl : IsOrdinal l)
    (hlk : l ∈ˢ k) (hF : IsSmallCover F l k) : False := by
  let I : V → V := fun x => ordinalLeast l (fun i => x ∈ˢ value F i)
  have hI (x : V) (hx : x ∈ˢ k) : I x ∈ˢ l ∧ x ∈ˢ value F (I x) := by
    have hsup : x ∈ˢ sUnion (ran F) := hF.2.1.symm ▸ hx
    obtain ⟨i, hi, hxi⟩ := (mem_sequenceSup hF.1.1).mp hsup
    exact (ordinalLeast_spec hl _ ⟨i, hF.1.2.1 ▸ hi, hxi⟩).imp_right And.left
  let f := graph k I
  have hf : IsFunctionFrom f k l := graph_isFunctionFrom (fun x hx => (hI x hx).1)
  have hv (x : V) (hx : x ∈ˢ k) : value f x = I x := value_graph_on _ _ hx
  obtain ⟨H, hH, he, hhom⟩ := hpart (sameFibreColoring k f) (sameFibreColoring_isColoring k f)
  rcases (sameFibreColoring_homogeneous_iff hH).mp hhom with hconstant | hinjective
  · obtain ⟨e, heF⟩ := he.symm
    let x := value e l
    have hx : x ∈ˢ H := function_value_mem heF.1 hlk
    have hxk := hH x hx
    have hsub : H ⊆ˢ value F (I x) := by
      intro y hy
      have heq := hconstant y hy x hx
      rw [hv y (hH y hy), hv x hxk] at heq
      exact heq ▸ (hI y (hH y hy)).2
    exact (cardinalLT_iff.mp (hF.2.2 (I x) (hI x hxk).1)).2
      (he.symm.cardinalLE.trans (cardinalLE_of_subset hsub))
  · have hinj : CardinalLE H l := ⟨graph H (value f), graph_isInjectionFrom
      (fun x hx => function_value_mem hf (hH x hx)) hinjective⟩
    exact hk.not_cardinalLE_smaller hlk (he.symm.cardinalLE.trans hinj)

/-- **Source:** Jech, Chapter 9, regularity conclusion in Lemma 9.9, p.113.
**Statement:** Every weakly compact cardinal is regular.
**Proof:** The singular alternative supplies a smaller-indexed small cover, contradicted by the same-fibre pair coloring.
**Formalization:** This implication does not consume a Choice hypothesis; the existing cover characterization and least-index labeling suffice. -/
theorem IsWeaklyCompactCardinal.regular {k : V} (hk : IsWeaklyCompactCardinal k) :
    IsRegularCardinal k := by
  have hω := hk.1.ordinal.subset_of_mem hk.2.1
  rcases infinite_cardinal_regular_or_singular hk.1 hω with hr | hs
  · exact hr
  · obtain ⟨l, hl, hlk, F, hF⟩ := (singular_iff_small_cover hk.1 hω).mp hs
    exact (pair_partition_excludes_small_cover hk.1 hk.2.2 hl.ordinal hlk hF).elim

/-- **Source:** Jech, Chapter 9, strong-limit conclusion in Lemma 9.9, p.113.
**Statement:** Under the explicit Choice principle, every weakly compact cardinal is strong limit.
**Proof:** A smaller infinite cardinal with binary power at least k would contradict Lemma 9.4 after source and target monotonicity; finite smaller cardinals are treated separately.
**Formalization:** The finite boundary prevents an illicit application of the infinite-cardinal negative-arrow theorem. -/
theorem IsWeaklyCompactCardinal.strongLimit (hAC : AxiomOfChoice V) {k : V}
    (hk : IsWeaklyCompactCardinal k) : IsStrongLimitCardinal hAC k := by
  have hωk := hk.1.ordinal.subset_of_mem hk.2.1
  refine ⟨hk.1, hωk, ?_⟩
  intro m hm hmk
  have hinfinite (hωm : (omega : V) ⊆ˢ m) : continuum hAC m ∈ˢ k := by
    rcases (continuum_isCardinal hAC m).ordinal.trichotomy hk.1.ordinal with h | he | h
    · exact h
    · have hsource : k ⊆ˢ continuum hAC m := he.symm ▸ Subset.refl k
      have htarget : cardinalSuccessor m ⊆ˢ k := cardinalSuccessor_minimal hk.1 hmk
      exact (negative_binary_successor_partition hAC hm hωm
        ((hk.2.2.mono_source_subset hsource).mono_target (cardinalLE_of_subset htarget))).elim
    · have hsource := (continuum_isCardinal hAC m).ordinal.subset_of_mem h
      have htarget : cardinalSuccessor m ⊆ˢ k := cardinalSuccessor_minimal hk.1 hmk
      exact (negative_binary_successor_partition hAC hm hωm
        ((hk.2.2.mono_source_subset hsource).mono_target (cardinalLE_of_subset htarget))).elim
  rcases hm.ordinal.trichotomy ordinal_omega with hfinite | he | hωm
  · exact hωk _ (continuum_finite hAC hfinite)
  · exact hinfinite (he.symm ▸ Subset.refl omega)
  · exact hinfinite (hm.ordinal.subset_of_mem hωm)

/-- **Source:** Jech, Chapter 9, Lemma 9.9, p.113.
**Statement:** Every weakly compact cardinal is inaccessible under the stated Choice principle.
**Proof:** Combine the choice-free regularity implication, definitional uncountability, and the strong-limit implication from the binary countercoloring.
**Formalization:** Inaccessibility is the already established Chapter 5 predicate, not a fresh weaker substitute. -/
theorem IsWeaklyCompactCardinal.inaccessible (hAC : AxiomOfChoice V) {k : V}
    (hk : IsWeaklyCompactCardinal k) : IsInaccessibleCardinal hAC k :=
  ⟨hk.regular, hk.2.1, hk.strongLimit hAC⟩

end Jech.Chapter09
