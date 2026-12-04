import Jech.Chapter02.OmegaParity
import Jech.Chapter09.InfiniteConfigurations

/-!
# Why the infinite-arity Ramsey conclusion fails

## Exercise 9.4

**Statement.** For every infinite cardinal $\kappa$,

$$\kappa\not\longrightarrow(\omega)^\omega.$$

Here the colored objects are strictly increasing sequences of length
$\omega$ in $\kappa$. The conclusion fails even though every fixed
finite arity satisfies Ramsey's theorem on an infinite countable set.
The difference is that the present coloring can inspect a finite
modification of an entire infinite sequence.

<details class="proof" markdown="1">
<summary>Solution</summary>

Partition the increasing sequences by eventual equality, equivalently
by finite disagreement. Using the explicit Choice assumption, select
one representative in each actual class. Color a sequence by the
parity of the number of positions at which it differs from its
representative.

Suppose $H$ has order type $\omega$, and let $e$ be its increasing
enumeration. Consider $s(n)=e(2n)$, which leaves a gap after each
term. It eventually agrees with its selected representative $r$.
Choose a position $j$ beyond the agreement bound and replace the
single value $e(2j)$ by the skipped value $e(2j+1)$.

The modified sequence $t$ is still increasing and still takes values
in $H$. It belongs to the same finite-change class as $s$, hence
has the same representative $r$. At the selected position $s$ agreed
with $r$, while $t$ does not; all other differences are unchanged.
The disagreement count increases by exactly one. Thus the two
sequences have opposite colors, and $H$ is not homogeneous.

The spaced sequence and the requirement to change a coordinate past
the agreement bound make the parity argument precise. Merely replacing
an arbitrary unequal value would not suffice: both old and new values
might already differ from the representative.

</details>

The construction below actually works over any internal value carrier
which contains an ordered copy of $\omega$. The source's infinite
cardinal statement is an immediate specialization. Every class,
representative selector, coloring, and modified sequence is an actual
set in the original universe.
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

local notation "two" => (vsucc (vsucc empty))

/-- **Source:** Jech, Chapter 9, Exercise 9.4, parity coloring.
**Definition:** A sequence receives the binary color given by the parity of its finite disagreement count with its selected representative.
**Rationale:** Adding one new disagreement changes the color.
**Formalization:** The disagreement count and the parity graph both use internal natural ordinals. -/
noncomputable def omegaParityColor (R f : V) : V :=
  value omegaParity (omegaDifferenceOrdinal f (value R f))

/-- **Source:** Jech, Chapter 9, Exercise 9.4, binary range.
**Statement:** Every parity color belongs to the actual two-element ordinal.
**Proof:** The natural disagreement count is in the domain of the two-valued parity graph.
**Formalization:** Function typing gives membership in the internal ordinal two. -/
theorem omegaParityColor_mem (R f : V) : omegaParityColor R f ∈ˢ two :=
  function_value_mem omegaParity_isFunctionFrom (omegaDifferenceOrdinal_mem f (value R f))

/-- **Source:** Jech, Chapter 9, Exercise 9.4, the actual coloring graph.
**Definition:** The parity assignment is graphed over the full increasing-omega-configuration carrier.
**Rationale:** The source coloring has an exact internal domain.
**Formalization:** Replacement constructs the graph inside the same set universe. -/
noncomputable def omegaParityColoring (A R : V) : V :=
  graph (increasingSequences A omega) (omegaParityColor R)

/-- **Source:** Jech, Chapter 9, Exercise 9.4, coloring type.
**Statement:** The parity graph is a function from all increasing omega-configurations into two colors.
**Proof:** Every assigned parity value has the proved binary range membership.
**Formalization:** Graph functionality and exact domain are part of the conclusion. -/
theorem omegaParityColoring_function (A R : V) :
    IsFunctionFrom (omegaParityColoring A R) (increasingSequences A omega) two :=
  graph_isFunctionFrom (fun f _ => omegaParityColor_mem R f)

/-- **Source:** Jech, Chapter 9, Exercise 9.4, two different colors inside each omega-type subset.
**Statement:** Every increasing enumeration of an internal subset supplies two configurations there with different parity colors.
**Proof:** Take its even-indexed subsequence, change one coordinate after its agreement bound, use class constancy of representatives, and apply the exact one-point disagreement-count increment.
**Formalization:** The two configurations and their carrier membership are actual internal witnesses. -/
theorem omegaParityColoring_two_colors {A R H e : V}
    (hR : IsOmegaChangeRepresentative R (increasingSequences A omega))
    (hHA : H ⊆ˢ A) (he : IsOrderIsomorphism Mem Mem omega H e) :
    ∃ s, s ∈ˢ increasingSequences H omega ∧
      ∃ t, t ∈ˢ increasingSequences H omega ∧
        value (omegaParityColoring A R) s ≠ value (omegaParityColoring A R) t := by
  let s := spacedSequence e
  have hsH := spacedSequence_mem he
  have hsA := increasingSequences_mono hHA s hsH
  obtain ⟨j, hj, hAgree⟩ := hR.2.1 s hsA
  let t := spacedSequenceChangeAt e j
  have htH := spacedSequenceChangeAt_mem he j
  have htA := increasingSequences_mono hHA t htH
  have hts : EventuallyEqualOmega t s := spacedSequenceChangeAt_eventuallyEqual e hj
  have hsr : EventuallyEqualOmega s (value R s) := ⟨j, hj, hAgree⟩
  have htr : EventuallyEqualOmega t (value R s) := hts.trans hsr
  have hreps : value R t = value R s := hR.2.2 t htA s hsA hts
  have hagree := hAgree j hj (Subset.refl j)
  have hchange : value t j ≠ value (value R s) j := by
    rw [← hagree]
    exact spacedSequenceChangeAt_ne he hj
  have hcount := omegaDifferenceOrdinal_single_change hsr htr hj hagree hchange
    (fun _ hn hn' => spacedSequenceChangeAt_other e j hn hn')
  refine ⟨s, hsH, t, htH, ?_⟩
  intro heq
  change value (graph (increasingSequences A omega) _) s =
    value (graph (increasingSequences A omega) _) t at heq
  rw [value_graph_on _ _ hsA, value_graph_on _ _ htA] at heq
  change value omegaParity (omegaDifferenceOrdinal s (value R s)) =
    value omegaParity (omegaDifferenceOrdinal t (value R t)) at heq
  rw [hreps, hcount] at heq
  exact omegaParity_succ_ne (omegaDifferenceOrdinal_mem s (value R s)) heq.symm

/-- **Source:** Jech, Chapter 9, Exercise 9.4, the negative coloring witness.
**Statement:** Under explicit Choice, any carrier has a binary increasing-sequence coloring with no homogeneous subset of order type omega.
**Proof:** Select actual finite-change representatives and apply the two-configuration construction to the inverse order isomorphism of every proposed subset.
**Formalization:** The existential witness is the internal parity graph, and the exclusion is uniform over all actual subsets.
**Axiom note:** Choice is used only by the proved class-representative selection theorem. -/
theorem infinite_arity_coloring (hAC : AxiomOfChoice V) (A : V) :
    ∃ f, IsFunctionFrom f (increasingSequences A omega) two ∧
      ∀ H, H ⊆ˢ A → OrderIsomorphic Mem Mem H omega →
        ¬ IsSequenceHomogeneousOn f H omega := by
  obtain ⟨R, hR⟩ := omegaChange_representatives hAC (increasingSequences A omega)
  refine ⟨omegaParityColoring A R, omegaParityColoring_function A R, ?_⟩
  intro H hHA htype hhom
  obtain ⟨e, he⟩ := htype
  obtain ⟨s, hs, t, ht, hne⟩ := omegaParityColoring_two_colors hR hHA he.inverse
  exact hne (hhom s hs t ht)

/-- **Source:** Jech, Chapter 9, Exercise 9.4, general carrier form.
**Statement:** No internal carrier satisfies the binary omega-arity relation with target order type omega, under explicit Choice.
**Proof:** Apply the constructed negative coloring to the asserted arrow property.
**Formalization:** The result also covers carriers without an ordered omega-copy, where the required target subset cannot exist. -/
theorem sequencePartitionRelation_omega_false (hAC : AxiomOfChoice V) (A : V) :
    ¬ SequencePartitionRelation A omega omega two := by
  obtain ⟨f, hf, hnot⟩ := infinite_arity_coloring hAC A
  intro harrow
  obtain ⟨H, hHA, htype, hhom⟩ := harrow f hf
  exact hnot H hHA htype hhom

/-- **Source:** Jech, Chapter 9, Exercise 9.4, p.122.
**Statement:** Every infinite cardinal fails the binary omega-arity partition relation with an omega-type target.
**Proof:** Specialize the stronger carrier theorem to the given cardinal.
**Formalization:** The source's infinite-cardinal context is explicit, although the proved obstruction is stronger. -/
theorem exercise_9_4 (hAC : AxiomOfChoice V) (k : V) :
    IsCardinal k → omega ⊆ˢ k → ¬ SequencePartitionRelation k omega omega two :=
  fun _ _ => sequencePartitionRelation_omega_false hAC k

end Jech.Chapter09
