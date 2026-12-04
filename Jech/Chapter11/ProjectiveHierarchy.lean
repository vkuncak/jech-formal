import Jech.Chapter02.BoundedGraphs
import Jech.Chapter11.AnalyticPreimages

/-!
# Alternating projection and complement

The Borel hierarchy repeatedly uses countable set operations. The
**projective hierarchy** starts with analytic sets and introduces a
different operation: an existentially quantified Baire-space witness.
Projection supplies that witness, and complement reverses its logical
role. Repeating the two operations gives increasingly expressive
descriptions of subsets of a Polish space.

For every positive natural number $n$, the definitions are

$$\Sigma^1_1(X)=\{A\subseteq X:A\text{ is analytic}\},\qquad
\Pi^1_n(X)=\{X\setminus A:A\in\Sigma^1_n(X)\},$$

$$\Sigma^1_{n+1}(X)=
\{\operatorname{proj}_X(C):C\in\Pi^1_n(X\times\mathcal N)\},
\qquad \Delta^1_n(X)=\Sigma^1_n(X)\cap\Pi^1_n(X).$$

These are equation (11.12). Each displayed collection is an actual set
of subsets of its stated carrier. The topology is retained as part of
the notation in Lean, because the same carrier can support different
topologies. Level zero is assigned the empty family solely to make the
definition total; the book's hierarchy begins at level one.

The level parameter belongs to the internal $\omega$. Starting with
the given space, an internal sequence records successive products with
Baire space. Its range contains the original space and is closed under
taking the next product. A second internal sequence records the
projective levels simultaneously at all spaces in this range.

<details class="proof" markdown="1">
<summary>Why the recursion constructs sets with the stated equations</summary>

At level one, Separation from the power set supplies the analytic
family. A projection is bounded by its first carrier regardless of
the relation projected, so Separation from the power set supplies
the family at every successor too. The successor rule reads the
previous level at the next product.
Induction on the internal natural level shows that two product ranges
give the same family at every space they share, since both contain the
next product of any shared space.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, the projection clause of equation (11.12), p.144.
**Definition:** Project every member of a supplied relation family onto its first carrier.
**Rationale:** One operation constructs the entire next projective level.
**Formalization:** Separation selects the projections from the power set of the first carrier. -/
noncomputable def projectionFamily (X Y C : V) : V :=
  sep (power X) (fun A => ∃ B, B ∈ˢ C ∧ A = firstProjectionSet X Y B)

/-- **Source:** Jech, equation (11.12), p.144.
**Statement:** A member of the projection family has a witnessing relation from the original family.
**Proof:** Unfold Separation and use the carrier bound for each projected set.
**Formalization:** The witness retains an equality of internal sets. -/
theorem mem_projectionFamily {X Y C A : V} :
    A ∈ˢ projectionFamily X Y C ↔
      ∃ B, B ∈ˢ C ∧ A = firstProjectionSet X Y B := by
  constructor
  · intro h
    exact (mem_sep.mp h).2
  · rintro ⟨B, hB, rfl⟩
    exact mem_sep.mpr ⟨mem_power.mpr (firstProjectionSet_subset X Y B), B, hB, rfl⟩

/-- **Source:** Jech, carrier bounds in equation (11.12), p.144.
**Statement:** All members of a projection family are subsets of its first carrier.
**Proof:** Every bounded projection is contained in that carrier.
**Formalization:** No assumption on the original family is required. -/
theorem projectionFamily_subset (X Y C : V) : projectionFamily X Y C ⊆ˢ power X :=
  sep_subset

private noncomputable def nextProjectiveSpace (s : V) : V :=
  kpair (productTopology (pairFirst s) (pairSecond s) baireTopology baireSpace)
    (prod (pairSecond s) baireSpace)

private noncomputable def projectiveSpaces (s : V) : V :=
  ran (omegaIteration nextProjectiveSpace s)

private theorem mem_projectiveSpaces_self (s : V) : s ∈ˢ projectiveSpaces s :=
  (sequence_enumerates_range (omegaIteration_sequence _ _)).mpr
    ⟨empty, empty_mem_omega, omegaIteration_zero _ _⟩

private theorem next_mem_projectiveSpaces {s t : V} (ht : t ∈ˢ projectiveSpaces s) :
    nextProjectiveSpace t ∈ˢ projectiveSpaces s := by
  obtain ⟨n, hn, rfl⟩ := (sequence_enumerates_range (omegaIteration_sequence _ _)).mp ht
  exact (sequence_enumerates_range (omegaIteration_sequence _ _)).mpr
    ⟨vsucc n, vsucc_mem_omega hn, omegaIteration_succ _ _ hn⟩

-- Every family in the level graph is a subset of the power set of its
-- space, so two powers of the union of the carriers bound all outputs.
private noncomputable def projectiveFamilyGraph (S : V) (F : V → V) : V :=
  boundedGraph S (power (power (sUnion (image pairSecond S)))) F

private theorem value_projectiveFamilyGraph {S s : V} {F : V → V}
    (hs : s ∈ˢ S) (hF : F s ⊆ˢ power (pairSecond s)) :
    value (projectiveFamilyGraph S F) s = F s := by
  apply value_boundedGraph hs
  apply mem_power.mpr
  intro A hA
  apply mem_power.mpr
  intro a ha
  exact mem_sUnion.mpr ⟨pairSecond s, mem_image.mpr ⟨s, hs, rfl⟩,
    mem_power.mp (hF A hA) a ha⟩

private noncomputable def nextProjectiveLevel (S G : V) : V :=
  projectiveFamilyGraph S (fun s =>
    projectionFamily (pairSecond s) baireSpace
      (complementFamily (pairSecond (nextProjectiveSpace s))
        (value G (nextProjectiveSpace s))))

private noncomputable def projectiveLevels (S : V) : V :=
  omegaIteration (nextProjectiveLevel S)
    (projectiveFamilyGraph S (fun s => analyticSets (pairFirst s) (pairSecond s)))

private noncomputable def positiveProjectiveLevel (S s n : V) : V :=
  value (value (projectiveLevels S) n) s

private theorem positiveProjectiveLevel_zero {S s : V} (hs : s ∈ˢ S) :
    positiveProjectiveLevel S s empty = analyticSets (pairFirst s) (pairSecond s) := by
  rw [positiveProjectiveLevel, projectiveLevels, omegaIteration_zero, value_projectiveFamilyGraph hs]
  intro A hA
  exact mem_power.mpr (mem_analyticSets.mp hA).1

private theorem positiveProjectiveLevel_succ {S s n : V} (hs : s ∈ˢ S) (hn : n ∈ˢ (omega : V)) :
    positiveProjectiveLevel S s (vsucc n) = projectionFamily (pairSecond s) baireSpace
      (complementFamily (pairSecond (nextProjectiveSpace s))
        (positiveProjectiveLevel S (nextProjectiveSpace s) n)) := by
  rw [positiveProjectiveLevel, projectiveLevels, omegaIteration_succ _ _ hn, nextProjectiveLevel]
  exact value_projectiveFamilyGraph hs (projectionFamily_subset (pairSecond s) baireSpace _)

private theorem positiveProjectiveLevel_agree {S S' s n : V}
    (hS : ∀ t, t ∈ˢ S → nextProjectiveSpace t ∈ˢ S)
    (hS' : ∀ t, t ∈ˢ S' → nextProjectiveSpace t ∈ˢ S')
    (hs : s ∈ˢ S) (hs' : s ∈ˢ S') (hn : n ∈ˢ (omega : V)) :
    positiveProjectiveLevel S s n = positiveProjectiveLevel S' s n := by
  refine natural_induction (fun n => ∀ t, t ∈ˢ S → t ∈ˢ S' →
    positiveProjectiveLevel S t n = positiveProjectiveLevel S' t n) ?_ ?_ hn s hs hs'
  · intro t ht ht'
    rw [positiveProjectiveLevel_zero ht, positiveProjectiveLevel_zero ht']
  · intro n hn ih t ht ht'
    rw [positiveProjectiveLevel_succ ht hn, positiveProjectiveLevel_succ ht' hn,
      ih _ (hS t ht) (hS' t ht')]

/-- **Source:** Jech, the Sigma clauses of equation (11.12), p.144.
**Definition:** The projective Sigma family at an internal natural level.
**Rationale:** Alternating complement and Baire projection extends the analytic family.
**Formalization:** Internal omega recursion constructs graphs of the positive-level families.
Zero and arguments outside omega have the empty-family value. -/
noncomputable def projectiveSigma (T X n : V) : V := by
  classical
  exact if n ∈ˢ (omega : V) ∧ n ≠ empty then
    positiveProjectiveLevel (projectiveSpaces (kpair T X)) (kpair T X) (sUnion n)
  else empty

/-- **Source:** Jech, the Pi clause of equation (11.12), p.144.
**Definition:** The complements of the corresponding projective Sigma sets.
**Rationale:** Makes the complement duality of the hierarchy explicit.
**Formalization:** Complements are taken inside the stated internal carrier. -/
noncomputable def projectivePi (T X n : V) : V :=
  complementFamily X (projectiveSigma T X n)

/-- **Source:** Jech, the Delta clause of equation (11.12), p.144.
**Definition:** Sets that belong to both projective families at the same level.
**Rationale:** A Delta description works in both complementary directions.
**Formalization:** The family is the actual intersection of the Sigma and Pi families. -/
noncomputable def projectiveDelta (T X n : V) : V :=
  inter (projectiveSigma T X n) (projectivePi T X n)

private theorem projectiveSigma_at_successor (T X : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    projectiveSigma T X (vsucc n) =
      positiveProjectiveLevel (projectiveSpaces (kpair T X)) (kpair T X) n := by
  rw [projectiveSigma, ite_eq_left ⟨vsucc_mem_omega hn, ne_empty_of_mem (self_mem_vsucc n)⟩,
    (ordinal_natural hn).union_succ]

/-- **Source:** Jech, positive-level convention for equation (11.12), p.144.
**Statement:** The auxiliary level zero has no members.
**Proof:** Zero fails the positivity condition.
**Formalization:** The mathematical hierarchy remains indexed by positive naturals. -/
theorem projectiveSigma_zero (T X : V) : projectiveSigma T X empty = empty := by
  rw [projectiveSigma, ite_eq_right (fun h => h.2 rfl)]

/-- **Source:** Jech, positive-level convention for equation (11.12), p.144.
**Statement:** An index outside omega gives the empty family.
**Proof:** Such an index fails the natural-number condition.
**Formalization:** This describes the total definition beyond its mathematical domain. -/
theorem projectiveSigma_outside_omega {T X n : V} (hn : ¬ n ∈ˢ (omega : V)) :
    projectiveSigma T X n = empty := by
  rw [projectiveSigma, ite_eq_right (fun h => hn h.1)]

/-- **Source:** Jech, the first clause of equation (11.12), p.144.
**Statement:** Projective Sigma level one is exactly the analytic family.
**Proof:** The initial internal level graph assigns the analytic family at every space.
**Formalization:** The equation is equality of the two actual families. -/
theorem projectiveSigma_one (T X : V) :
    projectiveSigma T X (vsucc empty) = analyticSets T X := by
  rw [projectiveSigma_at_successor T X empty_mem_omega,
    positiveProjectiveLevel_zero (mem_projectiveSpaces_self _), pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, the successor clause of equation (11.12), p.144.
**Statement:** The next positive Sigma family consists exactly of projections of the preceding Pi family.
**Proof:** Apply the successor equation and compare the two product sequences at their shared product space.
**Formalization:** The product carrier, topology, and level are the canonical internal objects. -/
theorem projectiveSigma_succ {T X n : V} (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) :
    projectiveSigma T X (vsucc n) = projectionFamily X baireSpace
      (projectivePi (productTopology T X baireTopology baireSpace) (prod X baireSpace) n) := by
  obtain ⟨m, hm, rfl⟩ := natural_is_successor hn hn0
  let s := kpair T X
  let t := nextProjectiveSpace s
  have hs := mem_projectiveSpaces_self s
  have ht : t ∈ˢ projectiveSpaces s := next_mem_projectiveSpaces hs
  have he := positiveProjectiveLevel_agree
    (fun _ h => next_mem_projectiveSpaces h) (fun _ h => next_mem_projectiveSpaces h)
    ht (mem_projectiveSpaces_self t) hm
  rw [projectiveSigma_at_successor T X hn,
    positiveProjectiveLevel_succ hs hm]
  change projectionFamily (pairSecond s) baireSpace
      (complementFamily (pairSecond t) (positiveProjectiveLevel (projectiveSpaces s) t m)) = _
  rw [he, projectivePi, projectiveSigma_at_successor _ _ hm]
  simp only [t, s, nextProjectiveSpace, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, bounded families in equation (11.12), p.144.
**Statement:** Every projective Sigma family consists of subsets of its carrier.
**Proof:** The family is empty, analytic, or a bounded projection family.
**Formalization:** The statement holds even at the auxiliary default levels. -/
theorem projectiveSigma_subset (T X n : V) : projectiveSigma T X n ⊆ˢ power X := by
  classical
  by_cases hn : n ∈ˢ (omega : V)
  · by_cases hz : n = empty
    · rw [hz, projectiveSigma_zero]
      exact empty_subset _
    obtain ⟨m, hm, rfl⟩ := natural_is_successor hn hz
    by_cases hm0 : m = empty
    · rw [hm0, projectiveSigma_one]
      intro A hA
      exact mem_power.mpr (mem_analyticSets.mp hA).1
    · rw [projectiveSigma_succ hm hm0]
      exact projectionFamily_subset _ _ _
  · rw [projectiveSigma_outside_omega hn]
    exact empty_subset _

/-- **Source:** Jech, complementary carrier bounds in equation (11.12), p.144.
**Statement:** Each projective Pi set is a subset of its carrier.
**Proof:** Apply the bound for the complement-family operation.
**Formalization:** The family remains inside the same actual power set. -/
theorem projectivePi_subset (T X n : V) : projectivePi T X n ⊆ˢ power X :=
  complementFamily_subset X (projectiveSigma T X n)

/-- **Source:** Jech, complement duality of projective families, pp.144–145.
**Statement:** The carrier-relative complement of a Sigma set is a Pi set at the same level.
**Proof:** The original set witnesses membership in the complement family.
**Formalization:** No additional Choice or topological assumption is needed. -/
theorem projectiveSigma_complement {T X n A : V} (hA : A ∈ˢ projectiveSigma T X n) :
    diff X A ∈ˢ projectivePi T X n := mem_complementFamily.mpr ⟨A, hA, rfl⟩

/-- **Source:** Jech, complement duality of projective families, pp.144–145.
**Statement:** Complementing a Pi set returns a Sigma set at the same level.
**Proof:** Complement its witnessing Sigma set twice using the carrier bound.
**Formalization:** The double-complement equality is proved on actual subsets. -/
theorem projectivePi_complement {T X n A : V} (hA : A ∈ˢ projectivePi T X n) :
    diff X A ∈ˢ projectiveSigma T X n := by
  obtain ⟨B, hB, rfl⟩ := mem_complementFamily.mp hA
  rwa [relativeComplement_involution (mem_power.mp (projectiveSigma_subset T X n B hB))]

/-- **Source:** Jech, membership in the Pi family in (11.12), p.144.
**Statement:** A Pi set is exactly a carrier subset whose complement is Sigma.
**Proof:** One direction uses complement duality; the other uses double complementation.
**Formalization:** The carrier hypothesis is retained explicitly in the equivalence. -/
theorem mem_projectivePi {T X n A : V} : A ∈ˢ projectivePi T X n ↔
    A ⊆ˢ X ∧ diff X A ∈ˢ projectiveSigma T X n := by
  constructor
  · intro hA
    exact ⟨mem_power.mp (projectivePi_subset T X n A hA), projectivePi_complement hA⟩
  · rintro ⟨hA, hc⟩
    have h := projectiveSigma_complement hc
    rwa [relativeComplement_involution hA] at h

/-- **Source:** Jech, the Delta clause of equation (11.12), p.144.
**Statement:** Delta membership is simultaneous Sigma and Pi membership.
**Proof:** Unfold the actual intersection family.
**Formalization:** The two levels share the same topology, carrier, and natural parameter. -/
theorem mem_projectiveDelta {T X n A : V} : A ∈ˢ projectiveDelta T X n ↔
    A ∈ˢ projectiveSigma T X n ∧ A ∈ˢ projectivePi T X n := mem_inter

/-- **Source:** Jech, coanalytic sets in the projective hierarchy, p.144.
**Statement:** The first Pi family consists of carrier subsets with analytic complement.
**Proof:** Combine the Pi membership law and the first Sigma equation.
**Formalization:** This is the exact coanalytic predicate, including the empty carrier. -/
theorem mem_projectivePi_one {T X A : V} : A ∈ˢ projectivePi T X (vsucc empty) ↔
    A ⊆ˢ X ∧ IsAnalytic T X (diff X A) := by
  rw [mem_projectivePi, projectiveSigma_one, mem_analyticSets]

/-- **Source:** Jech, the ambiguous first level preceding Theorem 11.10, p.145.
**Statement:** Delta-one-one means that a set and its complement are both analytic.
**Proof:** Expand both first-level families; analyticity supplies the carrier bound.
**Formalization:** The later equality with the Borel family uses the proved separation theorem. -/
theorem mem_projectiveDelta_one {T X A : V} : A ∈ˢ projectiveDelta T X (vsucc empty) ↔
    IsAnalytic T X A ∧ IsAnalytic T X (diff X A) := by
  rw [mem_projectiveDelta, projectiveSigma_one, mem_analyticSets, mem_projectivePi_one]
  constructor
  · rintro ⟨hA, _, hc⟩
    exact ⟨hA, hc⟩
  · rintro ⟨hA, hc⟩
    exact ⟨hA, hA.1, hc⟩

end Jech.Chapter11
