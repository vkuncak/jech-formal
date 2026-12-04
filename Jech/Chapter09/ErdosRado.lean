import Jech.Chapter09.ErdosRadoLifting
import Jech.Chapter09.PointPartitionBounds
import Jech.Chapter09.SierpinskiPartition
import Jech.Chapter05.Beths

/-!
# The Erdős–Rado theorem

## Theorem 9.6

**Statement.** For every natural number $n$,

$$\beth_n^+\longrightarrow(\aleph_1)^{n+1}_{\aleph_0}.$$

In particular,

$$(2^{\aleph_0})^+\longrightarrow(\aleph_1)^2_{\aleph_0}.$$

A successor of a sufficiently large finite binary-power tower therefore
contains an uncountable homogeneous subset for every countable coloring
of the indicated finite configurations. The homogeneous target is
smaller than the source in the higher-arity cases, which separates this
phenomenon from the full-sized weak-compactness properties.

The reflected-pattern closure and endpoint sequence have already been
proved as actual internal constructions. Their lifting theorem raises
the arity by one while replacing an infinite cardinal bound $\lambda$
by $2^\lambda$. The remaining proof is an induction starting from the
one-point relation at a successor cardinal.

<details class="proof" markdown="1">
<summary>Proof, including the general cardinal induction</summary>

For an infinite cardinal $\kappa$, set
$\exp_0(\kappa)=\kappa$ and
$\exp_{n+1}(\kappa)=2^{\exp_n(\kappa)}$.
The iteration is represented by an actual omega-domain graph. Every
finite stage is an infinite cardinal containing the initial cardinal.

At stage zero, regularity of $\kappa^+$ gives
$\kappa^+\longrightarrow(\kappa^+)^1_\kappa$.
Suppose the corresponding result holds for $\exp_n(\kappa)$ at
arity $n+1$. The color carrier $\kappa$ is no larger than that tower
stage. Apply the proved lifting theorem with that stage as its bound.
The new source is $\exp_{n+1}(\kappa)^+$ and the arity is $n+2$,
while the target and the color carrier remain unchanged.

Starting at omega, finite binary iteration agrees with the existing
beth recursion by its zero and successor equations. The general
induction therefore gives the displayed beth formulation exactly.
All successor regularity and cardinal counting uses the same explicit
Axiom of Choice premise; the reflected witnesses and endpoints remain
canonical least-ordinal constructions.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, the finite binary-power iteration preceding Exercise 9.2, p.121.
**Definition:** The n-th binary-power tower value is evaluation at n of the actual omega-iteration of the cardinal continuum operation, starting at k.
**Rationale:** This realizes exp-zero equal to k and each next exp value equal to the binary power of its predecessor.
**Formalization:** The iteration is an internal set-coded sequence; its mathematical clauses are specified on the actual internal omega. -/
noncomputable def binaryPowerTower (hAC : AxiomOfChoice V) (k n : V) : V :=
  value (omegaIteration (continuum hAC) k) n

/-- **Source:** Jech, Chapter 9, the initial exp clause preceding Exercise 9.2.
**Statement:** The zero-th binary-power tower value is its starting set.
**Proof:** Evaluate the proved omega-iteration equation at zero.
**Formalization:** This is equality with the original internal empty-index value. -/
theorem binaryPowerTower_zero (hAC : AxiomOfChoice V) (k : V) :
    binaryPowerTower hAC k empty = k := omegaIteration_zero _ _

/-- **Source:** Jech, Chapter 9, the successor exp clause preceding Exercise 9.2.
**Statement:** The next finite tower value is the continuum value of the preceding one.
**Proof:** Apply the exact successor equation for the internal omega-iteration graph.
**Formalization:** The natural-index hypothesis prevents off-domain evaluation from entering the stated recurrence. -/
theorem binaryPowerTower_succ (hAC : AxiomOfChoice V) (k : V) {n : V}
    (hn : n ∈ˢ (omega : V)) :
    binaryPowerTower hAC k (vsucc n) = continuum hAC (binaryPowerTower hAC k n) :=
  omegaIteration_succ _ _ hn

/-- **Source:** Jech, Chapter 9, cardinal tower parameters in Theorem 9.6 and Exercise 9.2.
**Statement:** Starting at a cardinal, every natural-indexed binary-power tower value is a cardinal.
**Proof:** Natural induction uses the initial value and cardinalhood of every continuum value.
**Formalization:** The conclusion uses the existing internal initial-ordinal predicate. -/
theorem binaryPowerTower_isCardinal (hAC : AxiomOfChoice V) {k n : V}
    (hk : IsCardinal k) (hn : n ∈ˢ (omega : V)) : IsCardinal (binaryPowerTower hAC k n) := by
  apply natural_induction (fun m => IsCardinal (binaryPowerTower hAC k m)) ?_ ?_ hn
  · rw [binaryPowerTower_zero]
    exact hk
  · intro m hm _
    rw [binaryPowerTower_succ hAC k hm]
    exact continuum_isCardinal hAC _

/-- **Source:** Jech, Chapter 9, persistence of the color bound in the induction of Theorem 9.6 and Exercise 9.2.
**Statement:** Every finite binary-power tower stage contains its starting cardinal.
**Proof:** Natural induction composes the previous inclusion with Cantor's strict increase at the preceding cardinal stage.
**Formalization:** This is actual inclusion of internal cardinal ordinals, so it also preserves infinitude and supplies an internal color injection. -/
theorem binaryPowerTower_contains_base (hAC : AxiomOfChoice V) {k n : V}
    (hk : IsCardinal k) (hn : n ∈ˢ (omega : V)) : k ⊆ˢ binaryPowerTower hAC k n := by
  apply natural_induction (fun m => k ⊆ˢ binaryPowerTower hAC k m) ?_ ?_ hn
  · rw [binaryPowerTower_zero]
    exact Subset.refl _
  · intro m hm ih
    rw [binaryPowerTower_succ hAC k hm]
    exact Subset.trans ih ((continuum_isCardinal hAC _).ordinal.subset_of_mem
      (cardinal_lt_continuum hAC (binaryPowerTower_isCardinal hAC hk hm)))

/-- **Source:** Jech, Chapter 9, identification of finite beth values in Theorem 9.6, p.111.
**Statement:** The finite binary-power tower starting at omega agrees exactly with the existing beth function at every natural index.
**Proof:** Both have the same zero value and the same continuum successor step; natural induction identifies their values.
**Formalization:** This bridges the internal omega-sequence with the already proved transfinite beth recursion. -/
theorem binaryPowerTower_omega_beth (hAC : AxiomOfChoice V) {n : V}
    (hn : n ∈ˢ (omega : V)) : binaryPowerTower hAC omega n = beth hAC n := by
  apply natural_induction (fun m => binaryPowerTower hAC omega m = beth hAC m) ?_ ?_ hn
  · rw [binaryPowerTower_zero, beth_zero]
  · intro m hm ih
    rw [binaryPowerTower_succ hAC omega hm, beth_succ hAC (ordinal_omega.mem hm), ih]

/-- **Source:** Jech, Chapter 9, the induction proving Theorem 9.6 and its generalization in Exercise 9.2, pp.111,121.
**Statement:** For every infinite cardinal k and natural n, the successor of its n-th binary-power tower has the k-colored partition property at arity n plus one with target k-successor.
**Proof:** The zero step is the cofinality characterization at the regular successor cardinal; each successor step applies the fully constructed reflected-pattern lifting theorem and the preserved color bound.
**Formalization:** The induction ranges over internal omega and includes all actual closure, reflected-sequence, and configuration-image constructions in its dependencies under explicit AC. -/
theorem erdosRado_iterated (hAC : AxiomOfChoice V) {k n : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) (hn : n ∈ˢ (omega : V)) :
    PartitionRelation (cardinalSuccessor (binaryPowerTower hAC k n))
      (cardinalSuccessor k) (vsucc n) k := by
  apply natural_induction (fun m => PartitionRelation (cardinalSuccessor (binaryPowerTower hAC k m))
    (cardinalSuccessor k) (vsucc m) k) ?_ ?_ hn
  · rw [binaryPowerTower_zero]
    have hs := cardinalSuccessor_regular hAC hk hω
    apply (partitionRelation_one_self_iff hs.1 hs.2.1 hk.ordinal).mpr
    rw [hs.2.2]
    exact cardinalSuccessor_gt hk.ordinal
  · intro m hm ih
    have hstage := binaryPowerTower_isCardinal hAC hk hm
    have hbase := binaryPowerTower_contains_base hAC hk hm
    rw [binaryPowerTower_succ hAC k hm]
    exact erdosRado_lifting hAC hstage (Subset.trans hω hbase) (vsucc_mem_omega hm)
      (cardinalLE_of_subset hbase) ih

/-- **Source:** Jech, Chapter 9, Theorem 9.6 (Erdős–Rado), p.111.
**Statement:** For every natural n, beth-n-successor arrows aleph one in arity n plus one with countably many colors.
**Proof:** Specialize the fully proved iterated-cardinal theorem at omega and identify its finite power tower with beth.
**Formalization:** Aleph one is the actual cardinal successor of omega, and the conclusion is the internal graph-and-bijection partition relation with explicit AC. -/
theorem theorem_9_6 (hAC : AxiomOfChoice V) {n : V} (hn : n ∈ˢ (omega : V)) :
    PartitionRelation (cardinalSuccessor (beth hAC n))
      (cardinalSuccessor omega) (vsucc n) (omega : V) := by
  have h := erdosRado_iterated hAC omega_isCardinal (Subset.refl omega) hn
  rwa [binaryPowerTower_omega_beth hAC hn] at h

/-!
## Exercise 9.2

**Statement.** For an infinite cardinal $\kappa$, let
$\exp_0(\kappa)=\kappa$ and
$\exp_{n+1}(\kappa)=2^{\exp_n(\kappa)}$.
Prove, for every natural number $n$,

$$\exp_n(\kappa)^+\longrightarrow(\kappa^+)^{n+1}_\kappa.$$

In particular, prove

$$(2^\kappa)^+\longrightarrow(\kappa^+)^2_\kappa.$$

<details class="proof" markdown="1">
<summary>Solution: retain the arbitrary initial cardinal</summary>

The theorem's reflection closure was proved for any infinite support
bound $\lambda$, rather than only for countable supports. At stage
$n$, use $\lambda=\exp_n(\kappa)$; the original $\kappa$ colors
still inject into this bound. The same finite induction therefore
proves the displayed general relation. Setting $n=1$ gives the pair
case after evaluating the first tower step.

The surrounding infinite-cardinal hypothesis is retained. The
assertion is not presented as an unrestricted finite-cardinal formula.

</details>
-/

/-- **Source:** Jech, Chapter 9, Exercise 9.2, p.121.
**Statement:** The full finite binary-tower partition relation holds for every infinite starting cardinal and every internal natural index.
**Proof:** Apply the general reflected-pattern induction just proved.
**Formalization:** This is the exact exercise with the surrounding infinite-cardinal context explicit; it includes the natural zero-index base. -/
theorem exercise_9_2 (hAC : AxiomOfChoice V) {k n : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) (hn : n ∈ˢ (omega : V)) :
    PartitionRelation (cardinalSuccessor (binaryPowerTower hAC k n))
      (cardinalSuccessor k) (vsucc n) k := erdosRado_iterated hAC hk hω hn

/-- **Source:** Jech, Chapter 9, the particular pair case of Exercise 9.2, p.121, and Theorem 9.6 at omega, p.111.
**Statement:** The successor of two to any infinite cardinal k arrows k-successor in arity two with k colors.
**Proof:** Evaluate the first binary-power tower step in the natural-index-one instance of the general theorem.
**Formalization:** The arity is the actual two-element natural ordinal, and both successors are internal cardinal successors. -/
theorem erdosRado_pairs (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) :
    PartitionRelation (cardinalSuccessor (continuum hAC k))
      (cardinalSuccessor k) (vsucc (vsucc empty)) k := by
  have h := erdosRado_iterated hAC hk hω (vsucc_mem_omega empty_mem_omega)
  change PartitionRelation (cardinalSuccessor (binaryPowerTower hAC k (vsucc empty)))
    (cardinalSuccessor k) (vsucc (vsucc empty)) k at h
  rwa [binaryPowerTower_succ hAC k empty_mem_omega, binaryPowerTower_zero] at h

/-!
## The exact continuum threshold for pairs

Combining Erdős–Rado with the earlier Sierpiński coloring gives the
threshold announced before Theorem 9.6:

$$\kappa\longrightarrow(\aleph_1)^2
\quad\Longleftrightarrow\quad
2^{\aleph_0}<\kappa.$$

<details class="proof" markdown="1">
<summary>Proof of both sides of the threshold</summary>

Above the continuum, the source contains its successor cardinal.
The pair case of Erdős–Rado on that successor, followed by reducing
the countable color carrier to two colors, supplies the relation.
Below or at the continuum, enlarging a supposed positive source to
the continuum would contradict the earlier binary-power obstruction.

</details>
-/

/-- **Source:** Jech, Chapter 9, the threshold paragraph preceding Theorem 9.6, pp.110–111.
**Statement:** A cardinal has the binary pair partition relation with target aleph one exactly when it is strictly above the continuum.
**Proof:** Above the continuum use the successor-minimality bound and the pair Erdős–Rado theorem; at or below it, source monotonicity contradicts the proved Sierpiński negative relation.
**Formalization:** Both directions use actual ordinal cardinal comparison and the existing internal partition relation; no continuum hypothesis is assumed. -/
theorem omegaOne_pair_partition_iff_above_continuum (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) :
    PartitionRelation k (cardinalSuccessor (omega : V)) (vsucc (vsucc empty)) (vsucc (vsucc empty)) ↔
      continuum hAC omega ∈ˢ k := by
  constructor
  · intro hpart
    rcases hk.ordinal.trichotomy (continuum_isCardinal hAC (omega : V)).ordinal with hlt | he | hgt
    · exact (negative_binary_successor_partition hAC omega_isCardinal (Subset.refl omega)
        (hpart.mono_source_subset ((continuum_isCardinal hAC omega).ordinal.subset_of_mem hlt))).elim
    · exact (negative_binary_successor_partition hAC omega_isCardinal (Subset.refl omega)
        (hpart.mono_source_subset (he ▸ Subset.refl _))).elim
    · exact hgt
  · intro hgt
    have hp := (erdosRado_pairs hAC omega_isCardinal (Subset.refl omega)).mono_colors
      (cardinalLE_of_subset (ordinal_omega.subset_of_mem (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega))))
    exact hp.mono_source_subset (cardinalSuccessor_minimal hk hgt)

end Jech.Chapter09
