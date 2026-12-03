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

The level parameter is an element of the existing internal $\omega$.
A private natural-number recursion implements the finite construction.
The proved numeral bridge identifies each internal natural with its
unique finite index, and the public equations below are stated entirely
with internal natural ordinals. No new set universe or assumed
pointclass-recursion principle is introduced.

<details class="proof" markdown="1">
<summary>Why the recursion constructs sets with the stated equations</summary>

At level one, Separation from the power set supplies the analytic
family. Complementing a family and projecting all its members are
Replacement images, so every later level is also a set. A projection
is bounded by its first carrier regardless of the relation projected;
thus the construction always remains inside the corresponding power
set. The uniqueness of finite ordinal codes identifies the zero, one,
and successor equations of the finite recursion with the internal
natural-number equations.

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
**Formalization:** Replacement produces an actual family of actual projection sets. -/
noncomputable def projectionFamily (X Y C : V) : V :=
  image (firstProjectionSet X Y) C

/-- **Source:** Jech, equation (11.12), p.144.
**Statement:** A member of the projection family has a witnessing relation from the original family.
**Proof:** Unfold the Replacement image.
**Formalization:** The witness retains an equality of internal sets. -/
theorem mem_projectionFamily {X Y C A : V} :
    A ∈ˢ projectionFamily X Y C ↔
      ∃ B, B ∈ˢ C ∧ A = firstProjectionSet X Y B := mem_image

/-- **Source:** Jech, carrier bounds in equation (11.12), p.144.
**Statement:** All members of a projection family are subsets of its first carrier.
**Proof:** Every bounded projection is contained in that carrier.
**Formalization:** No assumption on the original family is required. -/
theorem projectionFamily_subset (X Y C : V) : projectionFamily X Y C ⊆ˢ power X := by
  intro A hA
  obtain ⟨B, _, rfl⟩ := mem_projectionFamily.mp hA
  exact mem_power.mpr (firstProjectionSet_subset X Y B)

private noncomputable def projectiveNaturalIndex (n : V) : Nat := by
  classical
  exact if h : ∃ k : Nat, n = vnat k then Classical.choose h else 0

private theorem projectiveNaturalIndex_vnat (k : Nat) :
    projectiveNaturalIndex (vnat k : V) = k := by
  classical
  have he : ∃ j : Nat, (vnat k : V) = vnat j := ⟨k, rfl⟩
  rw [projectiveNaturalIndex, dite_eq_left he]
  exact (finiteOrdinal_eq_iff.mp (Classical.choose_spec he)).symm

private noncomputable def projectiveNumeralSigma : Nat → V → V → V
  | 0, _, _ => empty
  | 1, T, X => analyticSets T X
  | k + 2, T, X => projectionFamily X baireSpace
      (complementFamily (prod X baireSpace)
        (projectiveNumeralSigma (k + 1)
          (productTopology T X baireTopology baireSpace) (prod X baireSpace)))

/-- **Source:** Jech, the Sigma clauses of equation (11.12), p.144.
**Definition:** The projective Sigma family at an internal natural level.
**Rationale:** Alternating complement and Baire projection extends the analytic family.
**Formalization:** A faithful finite-numeral recursion constructs actual V-valued families;
zero and arguments outside omega have the harmless empty-family value. -/
noncomputable def projectiveSigma (T X n : V) : V :=
  projectiveNumeralSigma (projectiveNaturalIndex n) T X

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

private theorem projectiveSigma_vnat (T X : V) (k : Nat) :
    projectiveSigma T X (vnat k) = projectiveNumeralSigma k T X := by
  rw [projectiveSigma, projectiveNaturalIndex_vnat]

/-- **Source:** Jech, positive-level convention for equation (11.12), p.144.
**Statement:** The auxiliary level zero has no members.
**Proof:** It is the zero case of the faithful finite recursion.
**Formalization:** The mathematical hierarchy remains indexed by positive naturals. -/
theorem projectiveSigma_zero (T X : V) : projectiveSigma T X empty = empty := by
  change projectiveSigma T X (vnat 0) = empty
  rw [projectiveSigma_vnat]
  rfl

/-- **Source:** Jech, the first clause of equation (11.12), p.144.
**Statement:** Projective Sigma level one is exactly the analytic family.
**Proof:** Evaluate the finite recursion at its first positive index.
**Formalization:** Equality of the two actual families, not merely an informal identification. -/
theorem projectiveSigma_one (T X : V) :
    projectiveSigma T X (vsucc empty) = analyticSets T X := by
  change projectiveSigma T X (vnat 1) = analyticSets T X
  rw [projectiveSigma_vnat]
  rfl

/-- **Source:** Jech, the successor clause of equation (11.12), p.144.
**Statement:** The next positive Sigma family consists exactly of projections of the preceding Pi family.
**Proof:** Decode the nonzero natural ordinal and evaluate the successor recursion.
**Formalization:** The product carrier, topology, and level are the canonical internal objects. -/
theorem projectiveSigma_succ {T X n : V} (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) :
    projectiveSigma T X (vsucc n) = projectionFamily X baireSpace
      (projectivePi (productTopology T X baireTopology baireSpace) (prod X baireSpace) n) := by
  obtain ⟨k, rfl⟩ := mem_omega_iff.mp hn
  cases k with
  | zero => exact (hn0 rfl).elim
  | succ k =>
      change projectiveSigma T X (vnat (k + 2)) = projectionFamily X baireSpace
        (complementFamily (prod X baireSpace)
          (projectiveSigma (productTopology T X baireTopology baireSpace)
            (prod X baireSpace) (vnat (k + 1))))
      rw [projectiveSigma_vnat, projectiveSigma_vnat]
      rfl

/-- **Source:** Jech, bounded families in equation (11.12), p.144.
**Statement:** Every projective Sigma family consists of subsets of its carrier.
**Proof:** Its finite recursion is empty, analytic, or a bounded projection family.
**Formalization:** The statement holds even at the auxiliary default levels. -/
theorem projectiveSigma_subset (T X n : V) : projectiveSigma T X n ⊆ˢ power X := by
  unfold projectiveSigma
  generalize projectiveNaturalIndex n = k
  cases k with
  | zero => exact empty_subset _
  | succ k =>
      cases k with
      | zero =>
          intro A hA
          exact mem_power.mpr (mem_analyticSets.mp hA).1
      | succ k => exact projectionFamily_subset _ _ _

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
