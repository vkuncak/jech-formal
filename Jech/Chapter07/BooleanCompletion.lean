import Jech.Chapter07.RegularCutAlgebra

/-!
# Embedding the original algebra densely

## Principal cuts retain the old Boolean operations

The complete algebra of regular cuts is now constructed. To make
it a completion of $B$, map each $a\in B$ to its principal cut
$U_a$. The zero and unit go to the empty cut and the full positive
carrier. The operation identities are

$$U_{a\cdot b}=U_a\cap U_b,\qquad
  U_{a+b}=U_a\vee U_b,\qquad U_{-a}=U_a^\perp.$$

For the meet identity, being below both operands is exactly being
below their meet. The complement identity was proved during the
cut construction. It and De Morgan's law give the join identity,
including the regularization required by the target join.

The map also preserves and reflects the order. If $a\ne0$, the
positive point $a$ belongs to $U_a$, so $U_a\subseteq U_b$
implies $a\le b$. If $a=0$, the same comparison holds because
zero is least. Thus equality of principal cuts implies equality
of their generators, and the actual graph is a Boolean embedding.

### Every positive new element contains an old positive element

A nonzero element of the cut algebra is a nonempty regular cut
$U$. Choose one point $p\in U$. Downwardness gives $U_p\subseteq
U$, and $U_p$ is nonempty because it contains $p$. Therefore the
embedded original algebra is **dense** in the new algebra.

This verifies the missing qualification in the source's sentence
that every cut contains a principal positive cut: the cut must
be nonempty. The empty cut remains the algebra's zero.

**Theorem 7.13.** Every Boolean algebra has a completion. The
completion here is the actual regular-cut algebra, with the actual
principal-cut graph as dense embedding. The construction needs
no Axiom of Choice premise.

<details class="proof" markdown="1">
<summary>Proof of the embedding and density assertions</summary>

Comparison between principal cuts is equivalent to comparison of
their generators by the preceding argument. The operation
identities therefore give an injective homomorphism, whose image
is an actual Boolean subalgebra. The target's arbitrary unions
and intersections were already verified to supply its complete
Boolean operations.

For a nonempty regular cut, one existentially given point yields
the principal cut below it. No family of such points is selected;
the density statement is a separate existence assertion for each
nonzero cut. The principal cut belongs to the image of the graph,
is nonzero, and lies below the original cut because target order
was proved to be inclusion. This supplies all parts of the
completion predicate.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}

/-- **Source:** Jech, Chapter 7, dense Boolean subalgebras, p.82.
**Definition:** A carrier subset is dense if every nonzero carrier element
has a nonzero member of that subset below it.
**Rationale:** Every positive requirement has a positive refinement from the old algebra.
**Formalization:** Both carrier membership and nonzeroness are explicit. -/
def IsDenseBooleanSubset (_hB : IsBooleanAlgebraOn B zero one join meet neg) (D : V) : Prop :=
  D ⊆ˢ B ∧ ∀ b, b ∈ˢ B → b ≠ zero →
    ∃ d, d ∈ˢ D ∧ d ≠ zero ∧ BooleanLE zero meet neg d b

/-- **Source:** Jech, Chapter 7, dense subalgebras, p.82.
**Definition:** A Boolean subalgebra whose carrier is dense in the ambient Boolean order.
**Rationale:** Combines algebraic closure with the positive-refinement condition.
**Formalization:** The subalgebra is an actual internal subset of the ambient carrier. -/
def IsDenseBooleanSubalgebra (hB : IsBooleanAlgebraOn B zero one join meet neg) (A : V) : Prop :=
  IsBooleanSubalgebra A B zero one join meet neg ∧ IsDenseBooleanSubset hB A

/-- **Source:** Jech, Chapter 7, completion before Lemma 7.12, p.82.
**Definition:** A Boolean embedding into a complete Boolean algebra whose image is dense.
**Rationale:** Allows the original algebra to be identified with its actual image subalgebra.
**Formalization:** The embedding witness is an internal graph; the complete target
and density properties are separate proved obligations. -/
structure IsBooleanCompletion
    (hB : IsBooleanAlgebraOn B zero one join meet neg)
    {C c0 c1 : V} {cj cm : V → V → V} {cn : V → V}
    (hC : IsBooleanAlgebraOn C c0 c1 cj cm cn) (f : V) : Prop where
  embedding : IsBooleanEmbedding hB hC f
  complete : IsCompleteBooleanAlgebra hC
  dense : IsDenseBooleanSubset hC (ran f)

variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, principal-cut order in Theorem 7.13, p.83.
**Statement:** Inclusion of principal cuts is equivalent to comparison of their generators.
**Proof:** Use the positive generator itself as a test point; handle zero by leastness.
**Formalization:** Proves order reflection as well as preservation. -/
theorem booleanPrincipalCut_subset_iff {a b : V} (ha : a ∈ˢ B) (hb : b ∈ˢ B) :
    booleanPrincipalCut hB a ⊆ˢ booleanPrincipalCut hB b ↔ BooleanLE zero meet neg a b := by
  constructor
  · intro hsub
    by_cases haz : a = zero
    · simpa only [haz] using hB.zero_le hb
    · exact (mem_booleanPrincipalCut.mp
        (hsub a (mem_own_booleanPrincipalCut (mem_booleanPositive.mpr ⟨ha, haz⟩)))).2
  · intro hab p hp
    have h := mem_booleanPrincipalCut.mp hp
    exact mem_booleanPrincipalCut.mpr ⟨h.1,
      hB.le_trans (mem_booleanPositive.mp h.1).1 ha hb h.2 hab⟩

/-- **Source:** Jech, Chapter 7, injective principal-cut embedding, p.83.
**Statement:** Equal principal cuts have equal carrier generators.
**Proof:** Apply both reflected inclusions and Boolean antisymmetry.
**Formalization:** Gives injectivity of the actual embedding assignment. -/
theorem booleanPrincipalCut_injective {a b : V} (ha : a ∈ˢ B) (hb : b ∈ˢ B)
    (he : booleanPrincipalCut hB a = booleanPrincipalCut hB b) : a = b := by
  apply hB.le_antisymm ha hb
  · apply (booleanPrincipalCut_subset_iff ha hb).mp
    rw [he]
    exact Subset.refl _
  · apply (booleanPrincipalCut_subset_iff hb ha).mp
    rw [he]
    exact Subset.refl _

/-- **Source:** Jech, Chapter 7, meet identity for principal cuts, p.83.
**Statement:** The principal cut of a meet is the intersection of the two principal cuts.
**Proof:** A positive point lies below the meet exactly when it lies below both operands.
**Formalization:** Uses the proved universal property of the original Boolean meet. -/
theorem booleanPrincipalCut_meet {a b : V} (ha : a ∈ˢ B) (hb : b ∈ˢ B) :
    booleanPrincipalCut hB (meet a b) = inter (booleanPrincipalCut hB a) (booleanPrincipalCut hB b) := by
  apply ext
  intro p
  rw [mem_booleanPrincipalCut, mem_inter, mem_booleanPrincipalCut, mem_booleanPrincipalCut]
  constructor
  · rintro ⟨hp, hle⟩
    have hpB := (mem_booleanPositive.mp hp).1
    exact ⟨⟨hp, hB.le_trans hpB (hB.meet_closed ha hb) ha hle (hB.meet_le_left ha hb)⟩,
      ⟨hp, hB.le_trans hpB (hB.meet_closed ha hb) hb hle (hB.meet_le_right ha hb)⟩⟩
  · rintro ⟨⟨hp, hpa⟩, _, hpb⟩
    exact ⟨hp, hB.le_meet (mem_booleanPositive.mp hp).1 ha hb hpa hpb⟩

/-- **Source:** Jech, Chapter 7, join identity for principal cuts, p.83.
**Statement:** The principal cut of a join is the regularized union of the principal cuts.
**Proof:** Orthogonal of a union is intersection of orthogonals;
use the principal complement and meet identities and De Morgan in the original algebra.
**Formalization:** Proves the target's regularized join, not ordinary union. -/
theorem booleanPrincipalCut_join {a b : V} (ha : a ∈ˢ B) (hb : b ∈ˢ B) :
    booleanPrincipalCut hB (join a b) = regularCutJoin hB (booleanPrincipalCut hB a)
      (booleanPrincipalCut hB b) := by
  unfold regularCutJoin booleanRegularization
  rw [booleanOrthogonal_union, booleanOrthogonal_principal ha, booleanOrthogonal_principal hb,
    ← booleanPrincipalCut_meet (hB.neg_closed ha) (hB.neg_closed hb),
    booleanOrthogonal_principal (hB.meet_closed (hB.neg_closed ha) (hB.neg_closed hb)),
    hB.neg_meet (hB.neg_closed ha) (hB.neg_closed hb), hB.neg_neg ha, hB.neg_neg hb]

/-- **Source:** Jech, Chapter 7, completion embedding in Theorem 7.13, p.83.
**Definition:** The internal graph sending each original element to its principal cut.
**Rationale:** It will identify the original algebra with a dense subalgebra of the completion.
**Formalization:** The graph has exact domain B. -/
noncomputable def booleanCompletionMap (hB : IsBooleanAlgebraOn B zero one join meet neg) : V :=
  graph B (booleanPrincipalCut hB)

/-- **Source:** Jech, Chapter 7, evaluation of the completion embedding, p.83.
**Statement:** The internal embedding graph evaluates to the stated principal cut.
**Proof:** Evaluate its graph on a carrier member.
**Formalization:** Keeps the original source-domain qualification. -/
theorem booleanCompletionMap_value {a : V} (ha : a ∈ˢ B) :
    value (booleanCompletionMap hB) a = booleanPrincipalCut hB a := value_graph_on _ _ ha

/-- **Source:** Jech, Chapter 7, Boolean embedding in Theorem 7.13, p.83.
**Statement:** The principal-cut graph is a Boolean embedding into the constructed complete algebra.
**Proof:** Use principal-cut injectivity, the endpoint equations, and all three operation identities.
**Formalization:** Proves the actual internal homomorphism and injection properties. -/
theorem booleanCompletionMap_embedding (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    IsBooleanEmbedding hB (regularCut_isBooleanAlgebra hB) (booleanCompletionMap hB) := by
  have hf : IsInjectionFrom (booleanCompletionMap hB) B (regularCutAlgebra hB) := by
    apply graph_isInjectionFrom
    · intro a ha
      exact mem_regularCutAlgebra.mpr (booleanPrincipalCut_isRegular ha)
    · intro a b ha hb he
      exact booleanPrincipalCut_injective ha hb he
  refine ⟨⟨hf.1, ?_, ?_, ?_, ?_, ?_⟩, hf.2⟩
  · rw [booleanCompletionMap_value hB.zero_mem]
    exact (booleanPrincipalCut_endpoints hB).1
  · rw [booleanCompletionMap_value hB.one_mem]
    exact (booleanPrincipalCut_endpoints hB).2
  · intro a b ha hb
    rw [booleanCompletionMap_value (hB.join_closed ha hb), booleanCompletionMap_value ha,
      booleanCompletionMap_value hb]
    exact booleanPrincipalCut_join ha hb
  · intro a b ha hb
    rw [booleanCompletionMap_value (hB.meet_closed ha hb), booleanCompletionMap_value ha,
      booleanCompletionMap_value hb]
    exact booleanPrincipalCut_meet ha hb
  · intro a ha
    rw [booleanCompletionMap_value (hB.neg_closed ha), booleanCompletionMap_value ha]
    exact (booleanOrthogonal_principal ha).symm

/-- **Source:** Jech, Chapter 7, density in Theorem 7.13, p.83.
**Statement:** The actual image of the principal-cut graph is dense in the regular-cut algebra.
**Proof:** Any nonempty cut contains a point and hence its nonempty principal cut.
**Formalization:** The nonempty qualification in the source argument is explicit;
no simultaneous point selection is made. -/
theorem booleanCompletionMap_dense (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    IsDenseBooleanSubset (regularCut_isBooleanAlgebra hB) (ran (booleanCompletionMap hB)) := by
  have hf := booleanCompletionMap_embedding hB
  refine ⟨hf.1.function.2.2, ?_⟩
  intro U hU hne
  have hu := mem_regularCutAlgebra.mp hU
  obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr hne
  have hpP := hu.1.1 p hp
  have hpB := (mem_booleanPositive.mp hpP).1
  have hpc := mem_regularCutAlgebra.mpr (booleanPrincipalCut_isRegular (hB := hB) hpB)
  refine ⟨booleanPrincipalCut hB p, ?_, ?_, ?_⟩
  · change booleanPrincipalCut hB p ∈ˢ ran (graph B (booleanPrincipalCut hB))
    rw [ran_graph_eq_image]
    exact mem_image.mpr ⟨p, hpB, rfl⟩
  · intro he
    exact not_mem_empty p (he ▸ mem_own_booleanPrincipalCut hpP)
  · apply (regularCut_le_iff_subset hpc hU).mpr
    intro q hq
    have hq' := mem_booleanPrincipalCut.mp hq
    exact hu.1.2 q hq'.1 p hp hq'.2

/-- **Source:** Jech, Chapter 7, image subalgebra in a completion, pp.82–83.
**Statement:** The image of any completion embedding is a dense Boolean subalgebra of its target.
**Proof:** A homomorphism's image is a subalgebra, and density is part of the completion data.
**Formalization:** Identifies the original algebra with an actual internal image family. -/
theorem IsBooleanCompletion.range_subalgebra
    {C c0 c1 f : V} {cj cm : V → V → V} {cn : V → V}
    {hC : IsBooleanAlgebraOn C c0 c1 cj cm cn}
    (hf : IsBooleanCompletion hB hC f) : IsDenseBooleanSubalgebra hC (ran f) :=
  ⟨hf.embedding.1.range_subalgebra, hf.dense⟩

/-- **Source:** Jech, Chapter 7, Theorem 7.13, pp.82–83.
**Statement:** Every Boolean algebra has the constructed regular-cut completion,
with its actual principal-cut graph as dense Boolean embedding.
**Proof:** Combine all verified target algebra laws, arbitrary bounds,
embedding equations and the positive-cut density argument.
**Formalization:** Exhibits a concrete internal completion rather than
postulating a complete algebra with an assumed embedding.
**Axiom note:** The construction uses no AxiomOfChoice premise. -/
theorem boolean_completion (hB : IsBooleanAlgebraOn B zero one join meet neg) :
    IsBooleanCompletion hB (regularCut_isBooleanAlgebra hB) (booleanCompletionMap hB) :=
  ⟨booleanCompletionMap_embedding hB, regularCut_complete hB, booleanCompletionMap_dense hB⟩

end Jech.Chapter07
