import Jech.Chapter07.FreeUltrafilters

/-!
# P-points and countable pseudointersections

## Concentrating countably many large requirements

A **pseudointersection** of a family is a set almost contained in
every member of the family. For an ultrafilter we ask that this set
itself be large. Ordinary countable intersections may be empty, so
allowing a separate finite exception for each requirement is essential.

The partition definition of a p-point implies a useful stronger
sequence statement: every sequence of its members has a large
pseudointersection, whether or not that sequence is decreasing.
The partition records the first requirement that a point fails.
The points that fail no requirement form one additional part.

For the $n$th requirement, every failing point lies in one of the
first $n+1$ failure layers. A set meeting each layer finitely therefore
has only finitely many exceptions to that requirement. This is why
the partition and pseudointersection viewpoints describe the same
kind of concentration.

<details class="proof" markdown="1">
<summary>Proof of the sequence pseudointersection property</summary>

Let $A_n$ be the given large sets and let $K=\bigcap_n A_n$,
with the intersection relative to the carrier. If $K$ is large,
it is already a pseudointersection. Otherwise partition the carrier
into $K$ and the sets of points whose first failed requirement is
$A_n$, omitting empty parts.

Each failure layer is disjoint from its corresponding large set,
so it is small. The core $K$ is small by the case assumption. The
partition is at most countable, and cannot be finite because an
ultrafilter chooses a part of every finite partition. The p-point
property gives a large set $X$ meeting every part finitely.

If $x\in X\setminus A_n$, its first failed requirement has index
at most $n$. Thus $X\setminus A_n$ is contained in a finite union
of finite intersections of $X$ with failure layers. It is finite.
All layers, the partition, and the resulting pseudointersection are
sets in the original universe; no countable choice of witnesses is used.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, partition argument for Exercise 7.7, p.86.
**Definition:** The nth first-failure layer consists of carrier points missing the nth set but belonging to every earlier set.
**Rationale:** These layers make the exceptions to each finite-stage requirement a finite union.
**Formalization:** Bounded Separation constructs the layer from the actual sequence graph. -/
noncomputable def firstFailureLayer (S f n : V) : V :=
  sep S (fun x => ¬ x ∈ˢ value f n ∧ ∀ m, m ∈ˢ n → x ∈ˢ value f m)

/-- **Source:** Jech, Chapter 7, first-failure partition in Exercise 7.7, p.86.
**Statement:** Layer membership is carrier membership, failure at n, and success at every earlier index.
**Proof:** Expand Separation.
**Formalization:** The identity is valid before assuming that n is a natural number. -/
theorem mem_firstFailureLayer {S f n x : V} :
    x ∈ˢ firstFailureLayer S f n ↔
      x ∈ˢ S ∧ ¬ x ∈ˢ value f n ∧ ∀ m, m ∈ˢ n → x ∈ˢ value f m := mem_sep

private theorem firstFailure_disjoint {S f n m : V}
    (hn : n ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V)) (hne : n ≠ m) :
    DisjointSets (firstFailureLayer S f n) (firstFailureLayer S f m) := by
  intro x hx hy
  have hx' := mem_firstFailureLayer.mp hx
  have hy' := mem_firstFailureLayer.mp hy
  rcases (ordinal_omega.mem hn).trichotomy (ordinal_omega.mem hm) with hnm | he | hmn
  · exact hx'.2.1 (hy'.2.2 n hnm)
  · exact hne he
  · exact hy'.2.1 (hx'.2.2 m hmn)

private theorem firstFailure_exists {S f x : V} (hx : x ∈ˢ S)
    (hex : ∃ n, n ∈ˢ (omega : V) ∧ ¬ x ∈ˢ value f n) :
    ∃ n, n ∈ˢ (omega : V) ∧ x ∈ˢ firstFailureLayer S f n ∧
      ∀ m, m ∈ˢ (omega : V) → ¬ x ∈ˢ value f m → m = n ∨ n ∈ˢ m := by
  classical
  obtain ⟨n, hn, hbad, hmin⟩ := ordinal_omega.2.least_of_predicate
    (fun n => ¬ x ∈ˢ value f n) hex
  refine ⟨n, hn, mem_firstFailureLayer.mpr ⟨hx, hbad, ?_⟩, hmin⟩
  intro m hmn
  apply Classical.byContradiction
  intro hbadm
  have hm := ordinal_omega.1 n m hn hmn
  rcases hmin m hm hbadm with he | hnm
  · exact (ordinal_omega.mem hn).not_mem_self (he ▸ hmn)
  · exact (ordinal_omega.mem hn).mem_asymm hmn hnm

/-- **Source:** Jech, Chapter 7, p-point implication in Exercise 7.7, p.86.
**Statement:** Every internal sequence of p-point members has a large pseudointersection.
**Proof:** Apply the p-point partition property to first-failure layers and the common core, then bound each exception by finitely many finite layers.
**Formalization:** This stronger form needs no decreasing-sequence assumption and works on any carrier; every exception set is internally finite.
**Axiom note:** The construction adds no set-theoretic Choice premise. -/
theorem IsPPointOn.sequence_pseudointersection {D S f : V}
    (hD : IsPPointOn D S) (hf : IsFunctionFrom f omega D) :
    ∃ X, X ∈ˢ D ∧ ∀ n, n ∈ˢ (omega : V) → AlmostSubset X (value f n) := by
  classical
  let B := firstFailureLayer S f
  let K := familyInter S (image (value f) (omega : V))
  have hcore : ∀ x, x ∈ˢ K ↔ x ∈ˢ S ∧ ∀ n, n ∈ˢ (omega : V) → x ∈ˢ value f n := by
    intro x
    constructor
    · intro hx
      have hh := mem_familyInter.mp hx
      exact ⟨hh.1, fun n hn => hh.2 _ (mem_image.mpr ⟨n, hn, rfl⟩)⟩
    · intro hx
      refine mem_familyInter.mpr ⟨hx.1, ?_⟩
      intro A hA
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hA
      exact hx.2 n hn
  by_cases hKD : K ∈ˢ D
  · refine ⟨K, hKD, ?_⟩
    intro n hn
    exact almostSubset_of_subset (fun x hx => ((hcore x).mp hx).2 n hn)
  · let P := sep (binUnion (image B (omega : V)) (sing K)) (fun A => A ≠ empty)
    have hPpart : IsPartition P S := by
      refine ⟨?_, ?_, ?_⟩
      · intro A hA
        exact nonempty_iff_ne_empty.mpr (mem_sep.mp hA).2
      · intro A C hA hC hne x hxA hxC
        rcases mem_binUnion.mp (mem_sep.mp hA).1 with hA | hA
        · obtain ⟨n, hn, rfl⟩ := mem_image.mp hA
          rcases mem_binUnion.mp (mem_sep.mp hC).1 with hC | hC
          · obtain ⟨m, hm, rfl⟩ := mem_image.mp hC
            exact firstFailure_disjoint hn hm (fun he => hne (congrArg B he)) x hxA hxC
          · have hxK : x ∈ˢ K := (mem_sing.mp hC) ▸ hxC
            exact (mem_firstFailureLayer.mp hxA).2.1 (((hcore x).mp hxK).2 n hn)
        · have hxK : x ∈ˢ K := (mem_sing.mp hA) ▸ hxA
          rcases mem_binUnion.mp (mem_sep.mp hC).1 with hC | hC
          · obtain ⟨n, hn, rfl⟩ := mem_image.mp hC
            exact (mem_firstFailureLayer.mp hxC).2.1 (((hcore x).mp hxK).2 n hn)
          · exact hne ((mem_sing.mp hA).trans (mem_sing.mp hC).symm)
      · apply ext
        intro x
        constructor
        · intro hx
          obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
          rcases mem_binUnion.mp (mem_sep.mp hA).1 with hA | hA
          · obtain ⟨n, _hn, rfl⟩ := mem_image.mp hA
            exact (mem_firstFailureLayer.mp hxA).1
          · exact ((hcore x).mp ((mem_sing.mp hA) ▸ hxA)).1
        · intro hx
          by_cases hxK : x ∈ˢ K
          · exact mem_sUnion.mpr ⟨K, mem_sep.mpr
              ⟨mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)),
                fun he => not_mem_empty x (he ▸ hxK)⟩, hxK⟩
          · have hex : ∃ n, n ∈ˢ (omega : V) ∧ ¬ x ∈ˢ value f n := by
              apply Classical.byContradiction
              intro hn
              apply hxK
              apply (hcore x).mpr
              refine ⟨hx, ?_⟩
              intro n hno
              exact Classical.byContradiction (fun hbad => hn ⟨n, hno, hbad⟩)
            obtain ⟨n, hn, hxB, _⟩ := firstFailure_exists hx hex
            exact mem_sUnion.mpr ⟨B n, mem_sep.mpr
              ⟨mem_binUnion.mpr (Or.inl (mem_image.mpr ⟨n, hn, rfl⟩)),
                fun he => not_mem_empty x (he ▸ hxB)⟩, hxB⟩
    have hsmall : ∀ A, A ∈ˢ P → ¬ A ∈ˢ D := by
      intro A hA hAD
      rcases mem_binUnion.mp (mem_sep.mp hA).1 with hA | hA
      · obtain ⟨n, hn, rfl⟩ := mem_image.mp hA
        obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr
          (hD.member_ne_empty (hD.inter_mem hAD (function_value_mem hf hn)))
        have hh := mem_inter.mp hx
        exact (mem_firstFailureLayer.mp hh.1).2.1 hh.2
      · exact hKD ((mem_sing.mp hA) ▸ hAD)
    have hcount : CountableSet P := countable_iff_atMostCountable_and_infinite.mpr
      ⟨atMostCountable_subset
        (atMostCountable_binUnion (atMostCountable_image (Or.inr omega_countable) B)
          (Or.inl (finiteSet_singleton K))) sep_subset,
        hD.toIsUltrafilterOn.small_partition_infinite hPpart hsmall⟩
    obtain ⟨X, hXD, hXP⟩ := hD.partition_finite P hPpart hcount hsmall
    have hXB : ∀ n, n ∈ˢ (omega : V) → FiniteSet (inter X (B n)) := by
      intro n hn
      by_cases he : B n = empty
      · have hi : inter X (B n) = empty := eq_empty
          (fun x hx => not_mem_empty x (he ▸ (mem_inter.mp hx).2))
        exact hi.symm ▸ empty_finiteSet
      · exact hXP (B n) (mem_sep.mpr
          ⟨mem_binUnion.mpr (Or.inl (mem_image.mpr ⟨n, hn, rfl⟩)), he⟩)
    refine ⟨X, hXD, ?_⟩
    intro n hn
    let H := image (fun m => inter X (B m)) (vsucc n)
    have hHfin : FiniteSet H := finiteSet_image
      (natural_finiteSet (vsucc_mem_omega hn)) (fun m => inter X (B m))
    have hHM : ∀ A, A ∈ˢ H → FiniteSet A := by
      intro A hA
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hA
      exact hXB m (ordinal_omega.1 (vsucc n) m (vsucc_mem_omega hn) hm)
    apply finiteSet_subset (finiteSet_sUnion hHfin hHM)
    intro x hx
    have hh := mem_diff.mp hx
    obtain ⟨m, hm, hxB, hmin⟩ := firstFailure_exists
      (hD.mem_subset hXD x hh.1) ⟨n, hn, hh.2⟩
    have hmn : m ∈ˢ vsucc n := by
      rcases hmin n hn hh.2 with he | hmn
      · exact mem_vsucc.mpr (Or.inr he.symm)
      · exact mem_vsucc.mpr (Or.inl hmn)
    exact mem_sUnion.mpr ⟨inter X (B m), mem_image.mpr ⟨m, hmn, rfl⟩,
      mem_inter.mpr ⟨hh.1, hxB⟩⟩

/-!
## Exercise 7.7: the decreasing-sequence characterization

**Statement.** A nonprincipal ultrafilter $D$ on $\omega$ is a
p-point if and only if every decreasing sequence
$A_0\supseteq A_1\supseteq\cdots$ of members of $D$ has a member
$X\in D$ such that $X\setminus A_n$ is finite for every $n$.

The preceding theorem proves the forward implication in a stronger
form. To recover the partition property from the decreasing-sequence
condition, enumerate the partition pieces and discard successively
longer finite initial lists. The remaining tails are large and form
a decreasing sequence. A pseudointersection of the tails meets each
discarded piece finitely, which is the required p-point selector.

<details class="proof" markdown="1">
<summary>Solution of the converse implication</summary>

Let $P_0,P_1,\ldots$ enumerate a countable partition with every
piece outside $D$. No finite union of pieces belongs to $D$, since
finite-union primeness would put one piece in $D$. Consequently

$$A_n=S\setminus\bigcup_{i\leq n}P_i$$

belongs to $D$, and these sets decrease. By hypothesis there is
$X\in D$ almost contained in every $A_n$. Since $P_n$ is disjoint
from $A_n$, the set $X\cap P_n$ is contained in the finite exception
$X\setminus A_n$. Every piece occurs in the enumeration, so $X$
meets every piece finitely. The enumeration comes from the given
countability witness, and no additional Choice principle is required.

</details>
-/

/-- **Source:** Jech, Chapter 7, decreasing-sequence condition in Exercise 7.7, p.86.
**Definition:** Every internal decreasing omega-sequence of filter members has a large pseudointersection.
**Rationale:** Replaces an ordinary countable intersection by containment modulo finite exceptions.
**Formalization:** Decrease is stated for every pair of natural indices in their membership order. -/
def HasDecreasingPseudointersections (D : V) : Prop :=
  ∀ f, IsFunctionFrom f omega D →
    (∀ m, m ∈ˢ (omega : V) → ∀ n, n ∈ˢ (omega : V) → m ∈ˢ n →
      value f n ⊆ˢ value f m) →
    ∃ X, X ∈ˢ D ∧ ∀ n, n ∈ˢ (omega : V) → AlmostSubset X (value f n)

/-- **Source:** Jech, Chapter 7, converse argument for Exercise 7.7, p.86.
**Statement:** A nonprincipal ultrafilter with the decreasing pseudointersection property is a p-point.
**Proof:** Enumerate the small partition pieces and apply the hypothesis to complements of their finite initial unions.
**Formalization:** Constructs the decreasing sequence as an actual graph and uses the supplied internal countability bijection. -/
theorem pPoint_of_decreasing_pseudointersections {D S : V}
    (hD : IsUltrafilterOn D S) (hnon : ¬ IsPrincipalFilterOn D S)
    (hseq : HasDecreasingPseudointersections D) : IsPPointOn D S := by
  classical
  refine ⟨hD, hnon, ?_⟩
  intro P hP hc hsmall
  obtain ⟨e, he⟩ := EquinumerousSets.symm hc
  let H := fun n => image (value e) (vsucc n)
  let A := fun n => diff S (sUnion (H n))
  have hHP : ∀ n, n ∈ˢ (omega : V) → H n ⊆ˢ P := by
    intro n hn C hC
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hC
    exact function_value_mem he.1
      (ordinal_omega.1 (vsucc n) m (vsucc_mem_omega hn) hm)
  have hAD : ∀ n, n ∈ˢ (omega : V) → A n ∈ˢ D := by
    intro n hn
    have huS : sUnion (H n) ⊆ˢ S := by
      intro x hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hx
      exact partition_part_subset hP (hHP n hn C hC) x hxC
    apply (hD.not_mem_iff_complement huS).mp
    intro hu
    obtain ⟨C, hC, hCD⟩ := hD.finite_union_mem
      (finiteSet_image (natural_finiteSet (vsucc_mem_omega hn)) (value e))
      (fun C hC => mem_power.mpr (partition_part_subset hP (hHP n hn C hC))) hu
    exact hsmall C (hHP n hn C hC) hCD
  let g := graph (omega : V) A
  have hg : IsFunctionFrom g omega D := graph_isFunctionFrom hAD
  have hgv : ∀ n, n ∈ˢ (omega : V) → value g n = A n :=
    fun n hn => value_graph_on _ _ hn
  have hdec : ∀ m, m ∈ˢ (omega : V) → ∀ n, n ∈ˢ (omega : V) → m ∈ˢ n →
      value g n ⊆ˢ value g m := by
    intro m hm n hn hmn
    rw [hgv m hm, hgv n hn]
    have hprefix : vsucc m ⊆ˢ vsucc n := Subset.trans
      ((ordinal_omega.mem hn).succ_subset_iff.mpr hmn)
      (fun x hx => mem_vsucc.mpr (Or.inl hx))
    intro x hx
    have hh := mem_diff.mp hx
    refine mem_diff.mpr ⟨hh.1, ?_⟩
    intro hxU
    obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hxU
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hC
    exact hh.2 (mem_sUnion.mpr
      ⟨value e i, mem_image.mpr ⟨i, hprefix i hi, rfl⟩, hxC⟩)
  obtain ⟨X, hX, hXA⟩ := hseq g hg hdec
  refine ⟨X, hX, ?_⟩
  intro C hC
  obtain ⟨n, hn, hval⟩ := surjection_value_surjective ⟨he.1, he.2.2⟩ hC
  have hfin := hXA n hn
  rw [hgv n hn] at hfin
  apply finiteSet_subset hfin
  intro x hx
  have hh := mem_inter.mp hx
  refine mem_diff.mpr ⟨hh.1, ?_⟩
  intro hxA
  exact (mem_diff.mp hxA).2 (mem_sUnion.mpr
    ⟨C, mem_image.mpr ⟨n, mem_vsucc.mpr (Or.inr rfl), hval.symm⟩, hh.2⟩)

/-- **Source:** Jech, Chapter 7, Exercise 7.7, p.86.
**Statement:** A nonprincipal ultrafilter on omega is a p-point exactly when every decreasing sequence of its members has a large pseudointersection.
**Proof:** Use first-failure layers in one direction and finite initial unions of partition pieces in the other.
**Formalization:** Both directions use actual omega-indexed function graphs and the internal finiteness of every exception; nonprincipality is explicit. -/
theorem exercise_7_7 {D : V} (hD : IsUltrafilterOn D omega)
    (hnon : ¬ IsPrincipalFilterOn D omega) :
    IsPPointOn D omega ↔ HasDecreasingPseudointersections D := by
  constructor
  · intro hp f hf _hdec
    exact hp.sequence_pseudointersection hf
  · exact pPoint_of_decreasing_pseudointersections hD hnon

end Jech.Chapter07
