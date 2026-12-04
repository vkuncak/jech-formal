import Jech.Chapter09.SingularPairGluing

/-!
# The Dushnik–Miller theorem

## Theorem 9.7

For every infinite cardinal $\kappa$,

$$\kappa\longrightarrow(\kappa,\omega)^2.$$

Thus every binary coloring of the unordered pairs from $\kappa$
has either a color-zero subset of order type $\kappa$ or a
color-one subset of order type $\omega$. The two colors have
different required target sizes. At $\kappa=\omega$ this recovers
the binary pair instance of the infinite Ramsey theorem; at an
uncountable cardinal it still guarantees a full-sized subset in
the first color unless the second color already contains an
infinite homogeneous set.

All infinite cardinals occur in the conclusion. In particular,
singular cardinals are included; their proof cannot be obtained
by silently applying a regular small-union estimate at the
singular target.

<details class="proof" markdown="1">
<summary>How the two main cases and the singular argument fit together</summary>

For a point $x$, write $B_x$ for its forward color-one neighbors.
Suppose first that every full-sized subset has a point whose
forward color-one neighborhood within it is still full-sized.
Repeatedly retain such a neighborhood and choose its least
suitable point. The resulting increasing omega-sequence has
color one on every pair.

Otherwise there is a full-sized subset $S$ such that every
$B_x\cap S$ is smaller than $\kappa$. If $\kappa$ is regular,
recursively choose increasing points from $S$ avoiding the
earlier color-one neighborhoods. At every stage the forbidden
union remains small, and the sequence's image is a full-sized
color-zero set.

For singular $\kappa$, put $\lambda=\operatorname{cf}\kappa$
and assume that the color-one omega-alternative fails. Take an
increasing cofinal sequence of regular successor cardinals
$\kappa_i>\lambda$. The regular result, transported to subsets
of $S$ of these sizes, gives full-sized color-zero blocks.
Thin each block to a full-sized subset with one common bound
on the forbidden neighborhoods of its points. Choose a cofinal
subsequence of indices passing all earlier bound labels.

Remove from each selected block the forbidden sets of all
points in earlier selected blocks. Two applications of
regularity at the current block cardinal show that the removed
set is smaller. The retained block therefore keeps its full
size. Their union is color zero, and cofinality of their sizes
makes the union have size $\kappa$.

The formal construction adds $x+1$ to each forbidden
neighborhood. This enforces the increasing orientation of
cross-block pairs and permits the initial selected carriers to
overlap; disjointness follows after removal. The final
full-sized subset of the initial ordinal $\kappa$ has exact
order type $\kappa$. Every sequence, block family, and witnessing
isomorphism used in these steps is an actual internal set.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, the singular-cardinal case of Theorem 9.7, pp.112–113.
**Statement:** Every singular cardinal satisfies the asymmetric pair relation with itself in color zero and omega in color one.
**Proof:** If no color-one omega-suborder exists, the large-neighborhood alternative is impossible. The remaining large carrier supplies the cofinal regular scale and uniform color-zero blocks, whose verified gluing has full size and exact ordinal type.
**Formalization:** Includes the complete singular construction with actual internal graphs and explicit Choice, rather than assuming the regular-cardinal case extends to singulars. -/
theorem dushnik_miller_singular (hAC : AxiomOfChoice V) {k : V}
    (hk : IsSingularCardinal k) : AsymmetricPartitionRelation k k omega (vsucc (vsucc empty)) := by
  classical
  intro f hf
  by_cases hω : ∃ H, H ⊆ˢ k ∧ OrderIsomorphic Mem Mem H omega ∧
      IsMonochromaticOn f H (vsucc (vsucc empty)) (vsucc empty)
  · exact Or.inr hω
  · rcases forward_neighbourhood_dichotomy k f with hlarge | ⟨S, hS, hsize, hsmall⟩
    · exact (hω (large_forward_point_omega hk.1.ordinal hlarge)).elim
    · obtain ⟨M, hM⟩ := singular_successor_cardinal_scale hAC hk
      obtain ⟨Z, b, hZ⟩ := singular_uniform_pair_blocks hAC hk hS hsize hf hsmall hω hM
      obtain ⟨H, hHS, _, htype, hzero⟩ := singular_pair_gluing hAC hk hS hf hM hZ
      exact Or.inl ⟨H, Subset.trans hHS hS, htype, hzero⟩

/-- **Source:** Jech, Chapter 9, Theorem 9.7 (Dushnik–Miller), pp.112–113.
**Statement:** Every infinite cardinal satisfies kappa arrows (kappa, omega) for binary colorings of pairs, with the prescribed respective colors and exact ordinal target types.
**Proof:** An infinite cardinal is regular or singular; apply the fully proved corresponding construction.
**Formalization:** The infinitude and Axiom of Choice hypotheses are explicit. Both alternatives return actual internal subsets and actual order-isomorphism graphs. -/
theorem theorem_9_7 (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) :
    AsymmetricPartitionRelation k k omega (vsucc (vsucc empty)) := by
  rcases infinite_cardinal_regular_or_singular hk hω with hr | hs
  · exact dushnik_miller_regular hAC hr
  · exact dushnik_miller_singular hAC hs

end Jech.Chapter09

