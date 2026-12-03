import Jech.Chapter11.SuslinOperation

/-!
# Closed schemes give analytic sets

## The first direction of Lemma 11.7

Let $F_s$ be closed for every finite sequence $s$. To decide whether
$x$ survives a branch $a$, one checks $x\in F_{a\restriction n}$
for every natural $n$. Keep both $x$ and its proposed branch as
coordinates. For a fixed length $n$, the resulting test set is

$$B_n=\{(x,a)\in X\times\mathcal N:x\in F_{a\restriction n}\}.$$

The test is closed. Indeed, once the prefix of length $n$ has been
specified, its index no longer varies, and failure of the test is
witnessed by the open complement of that one closed set. Intersecting
all the test sets gives a closed relation whose projection is exactly
the Suslin value. Thus a closed scheme produces an analytic set.

This argument proves a little more than the source needs: the
individual test sets are closed, and the relation is already a closed
Baire-product witness. Normalization is useful for later arguments
but is not required for this direction.

<details class="proof" markdown="1">
<summary>Proof of the closed witness construction</summary>

If $(x,a)$ fails the length-$n$ test, take the rectangle
$(X\setminus F_{a\restriction n})\times O(a\restriction n)$.
Every branch in its second factor has exactly the same prefix of
length $n$, so every point of this rectangle also fails the test.
The complement is therefore open. The intersection of all $B_n$ is
closed. Its projection says that some branch passes all the tests,
which is precisely formula (11.9). The closed-projection
characterization of analytic sets gives the conclusion.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, the sets B_n in the proof of Lemma 11.7, p.144.
**Definition:** Test whether the first coordinate belongs to the scheme
value indexed by the second coordinate's prefix of the specified length.
**Rationale:** Turns a branch test into a relation on the actual product.
**Formalization:** Separation bounds the relation by the carrier times Baire space. -/
noncomputable def suslinTestSet (X F n : V) : V :=
  sep (prod X baireSpace) (fun p => pairFirst p ∈ˢ value F (bairePrefix (pairSecond p) n))

/-- **Source:** Jech, the exact finite-length tests in Lemma 11.7, p.144.
**Statement:** Pair membership is exactly the two carrier bounds and the stated prefix test.
**Proof:** Expand Separation and decode the ordered pair.
**Formalization:** Applies even before the scheme's values have been classified. -/
theorem kpair_mem_suslinTestSet {X F n x a : V} :
    kpair x a ∈ˢ suslinTestSet X F n ↔ x ∈ˢ X ∧ a ∈ˢ (baireSpace : V) ∧
      x ∈ˢ value F (bairePrefix a n) := by
  rw [suslinTestSet, mem_sep, kpair_mem_prod, pairFirst_kpair, pairSecond_kpair]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

/-- **Source:** Jech, closed finite-length tests in the proof of Lemma 11.7, p.144.
**Statement:** Each natural-length test of a closed scheme is closed in the product.
**Proof:** At a failed test, the open complement of the indexed closed set
times the fixed-prefix cylinder is an avoiding rectangle.
**Formalization:** Exact prefix reconstruction proves constancy throughout that rectangle. -/
theorem suslinTestSet_closed {T X F n : V}
    (hF : IsFunctionFrom F (finiteSequences omega) (closedSets T X))
    (hn : n ∈ˢ (omega : V)) :
    IsClosed (productTopology T X baireTopology baireSpace)
      (prod X baireSpace) (suslinTestSet X F n) := by
  refine ⟨sep_subset, mem_productTopology.mpr ⟨relativeComplement_subset _ _, ?_⟩⟩
  intro p hp
  obtain ⟨x, hx, a, ha, rfl⟩ := mem_prod.mp (mem_diff.mp hp).1
  have hbad : ¬ x ∈ˢ value F (bairePrefix a n) := fun h =>
    (mem_diff.mp hp).2 (kpair_mem_suslinTestSet.mpr ⟨hx, ha, h⟩)
  have hprefix := bairePrefix_mem ha hn
  have hclosed := mem_closedSets.mp (function_value_mem hF hprefix)
  refine ⟨diff X (value F (bairePrefix a n)), baireCylinder (bairePrefix a n),
    hclosed.2, baireCylinder_open hprefix,
    kpair_mem_prod.mpr ⟨mem_diff.mpr ⟨hx, hbad⟩, bairePrefix_self_mem ha⟩, ?_⟩
  intro q hq
  obtain ⟨y, hy, b, hb, rfl⟩ := mem_prod.mp hq
  have hbN := (mem_baireCylinder.mp hb).1
  refine mem_diff.mpr ⟨kpair_mem_prod.mpr ⟨(mem_diff.mp hy).1, hbN⟩, ?_⟩
  intro htest
  have he := bairePrefix_eq_of_subset (bairePrefix_function ha hn) hbN hn
    (mem_baireCylinder.mp hb).2
  exact (mem_diff.mp hy).2 (he ▸ (kpair_mem_suslinTestSet.mp htest).2.2)

/-- **Source:** Jech, the witness relation in the proof of Lemma 11.7, p.144.
**Definition:** The relation of point-branch pairs that pass every natural-length test.
**Rationale:** One branch simultaneously witnesses every finite requirement.
**Formalization:** This is an actual relative intersection of an omega-indexed image family. -/
noncomputable def suslinWitnessRelation (X F : V) : V :=
  familyInter (prod X baireSpace) (image (suslinTestSet X F) omega)

/-- **Source:** Jech, simultaneous branch tests in Lemma 11.7, p.144.
**Statement:** The witness relation consists exactly of carrier points and
Baire branches satisfying every prefix test.
**Proof:** Expand the relative intersection and apply the exact test-set membership law.
**Formalization:** The same actual branch occurs in every conjunct. -/
theorem kpair_mem_suslinWitnessRelation {X F x a : V} :
    kpair x a ∈ˢ suslinWitnessRelation X F ↔
      x ∈ˢ X ∧ a ∈ˢ (baireSpace : V) ∧
        ∀ n, n ∈ˢ (omega : V) → x ∈ˢ value F (bairePrefix a n) := by
  constructor
  · intro hp
    obtain ⟨hpXN, h⟩ := mem_familyInter.mp hp
    obtain ⟨hx, ha⟩ := kpair_mem_prod.mp hpXN
    exact ⟨hx, ha, fun n hn =>
      (kpair_mem_suslinTestSet.mp (h _ (mem_image.mpr ⟨n, hn, rfl⟩))).2.2⟩
  · rintro ⟨hx, ha, h⟩
    refine mem_familyInter.mpr ⟨kpair_mem_prod.mpr ⟨hx, ha⟩, ?_⟩
    intro B hB
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hB
    exact kpair_mem_suslinTestSet.mpr ⟨hx, ha, h n hn⟩

/-- **Source:** Jech, the closed witness in Lemma 11.7, p.144.
**Statement:** The witness relation of a closed scheme is closed.
**Proof:** It is the relative intersection of the proved closed test sets.
**Formalization:** No normalization or selection premise is required. -/
theorem suslinWitnessRelation_closed {T X F : V} (hT : IsTopologyOn T X)
    (hF : IsFunctionFrom F (finiteSequences omega) (closedSets T X)) :
    IsClosed (productTopology T X baireTopology baireSpace)
      (prod X baireSpace) (suslinWitnessRelation X F) := by
  apply (productTopology_isTopology hT baire_isTopology).closed_familyInter
  intro B hB
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hB
  exact suslinTestSet_closed hF hn

/-- **Source:** Jech, the projection equality in Lemma 11.7, p.144.
**Statement:** Projecting the witness relation gives exactly the Suslin value.
**Proof:** Both sides assert the existence of one Baire branch passing all tests.
**Formalization:** Equality of actual sets, including the empty scheme-value case. -/
theorem suslinWitnessRelation_projection (X F : V) :
    firstProjectionSet X baireSpace (suslinWitnessRelation X F) = suslinOperation X F := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨hxX, a, ha, hp⟩ := mem_firstProjectionSet.mp hx
    exact mem_suslinOperation.mpr ⟨hxX, a, ha,
      (kpair_mem_suslinWitnessRelation.mp hp).2.2⟩
  · intro hx
    obtain ⟨hxX, a, ha, h⟩ := mem_suslinOperation.mp hx
    exact mem_firstProjectionSet.mpr ⟨hxX, a, ha,
      kpair_mem_suslinWitnessRelation.mpr ⟨hxX, ha, h⟩⟩

/-- **Source:** Jech, the closed-scheme-to-analytic direction of Lemma 11.7, p.144.
**Statement:** The Suslin value of a closed scheme in a Polish space is analytic.
**Proof:** Use the actual closed witness relation and its proved projection equality.
**Formalization:** Establishes the implication for every closed scheme, normalized or otherwise. -/
theorem suslin_closed_analytic {T X F : V} (hP : IsPolishSpace T X)
    (hF : IsFunctionFrom F (finiteSequences omega) (closedSets T X)) :
    IsAnalytic T X (suslinOperation X F) :=
  closedProjection_analytic hP ⟨suslinWitnessRelation X F,
    suslinWitnessRelation_closed hP.1 hF, (suslinWitnessRelation_projection X F).symm⟩

end Jech.Chapter11
