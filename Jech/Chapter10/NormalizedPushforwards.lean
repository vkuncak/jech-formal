import Jech.Chapter10.MeasureNormalization
import Jech.Chapter10.MeasurePushforwards

/-!
# The normalized pushforward in Lemma 10.5

## Restrict, normalize, then transport

The measure construction in (10.9) starts with a positive subset
$A\subseteq S$ and a label function $f:A\to T$. It combines the
three operations already proved:

$$\nu(B)=\frac{1}{\mu(A)}\mu(f^{-1}[B])
  \qquad(B\subseteq T). \tag{10.9}$$

First restrict the original graph to $\mathcal P(A)$, then normalize
its positive finite mass, and finally push it forward along $f$.
The inverse image in this formula is a subset of $A$, since $A$ is
the exact domain of $f$. Thus the displayed value is also the value
obtained by this composition of actual internal graphs.

For Lemma 10.5, $A$ will be a positive union of fewer than $\kappa$
null sets, and $f$ will label disjoint pieces of that union. Each
point fibre is contained in one of the old null sets. Restriction
and positive normalization retain that nullity, so the resulting
probability measure has null singletons. This gives a **nontrivial
measure on the smaller label carrier**, which is the contradiction
needed when $\kappa$ is the least possible carrier cardinal.

<details class="proof" markdown="1">
<summary>Proof of the exact value formula and nontriviality criterion</summary>

The restricted whole value is $\mu(A)$, a real between zero and one.
Its assumed positivity permits normalization. Evaluate the normalized
restriction at any $C\subseteq A$: restriction copies $\mu(C)$ and
the normalizing factor is exactly $\mu(A)^{-1}$. Evaluating the
pushforward at $B$ now substitutes $C=f^{-1}[B]$, proving (10.9).

The normalization is a probability measure, and pushforward retains
that property. Its singleton at $t$ is null if and only if the
normalized restriction is null on $f^{-1}[\{t\}]$. Positive
normalization preserves nullity, and restriction copies the old
value. Hence the final graph is nontrivial exactly when all the
original fibre values are zero. Empty fibres cause no difficulty;
surjectivity of $f$ is unnecessary.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, normalized positive restriction in (10.9), p.128.
**Definition:** The normalized restriction first takes the actual restricted graph and then normalizes its whole mass.
**Rationale:** Separates the carrier change from the mass adjustment.
**Formalization:** A composition of the previously constructed internal graphs. -/
noncomputable def normalizedRestriction (m A : V) : V :=
  measureNormalization (measureRestriction m A) A

/-- **Source:** Jech, Chapter 10, normalized restriction value used in (10.9), p.128.
**Statement:** The normalized restriction at a subset of the new carrier has value the reciprocal carrier mass times the original subset mass.
**Proof:** Evaluate scaling and restriction, including the exact whole-carrier restriction identity.
**Formalization:** Gives the literal source formula using internal real multiplication and reciprocal. -/
theorem normalizedRestriction_value {m A B : V} (hB : B ⊆ˢ A) :
    value (normalizedRestriction m A) B = realMul (realInv (value m A)) (value m B) := by
  change value (measureScale (realInv (value (measureRestriction m A) A))
    (measureRestriction m A) A) B = _
  rw [measureScale_value hB, measureRestriction_whole, measureRestriction_value hB]

/-- **Source:** Jech, Chapter 10, probability on the positive union in (10.9), p.128.
**Statement:** Normalizing a positive restriction of a total probability measure gives a total probability on that restriction.
**Proof:** The whole restricted mass is finite and positive; apply the normalization theorem.
**Formalization:** The carrier inclusion and strict positive mass are explicit hypotheses. -/
theorem normalizedRestriction_probability {m S A : V}
    (hm : IsProbabilityMeasureOn m (power S) S) (hA : A ⊆ˢ S)
    (hpos : RealLT realZero (value m A)) :
    IsProbabilityMeasureOn (normalizedRestriction m A) (power A) A := by
  apply measureNormalization_probability (measureRestriction_isMeasure hm.1 hA)
  · rw [measureRestriction_whole]
    exact probability_value_real hm (mem_power.mpr hA)
  · rwa [measureRestriction_whole]

/-- **Source:** Jech, Chapter 10, null fibres after positive restriction in (10.9), p.128.
**Statement:** A subset of a positive restriction is null after normalization exactly when its original measure is zero.
**Proof:** Normalization preserves nullity and restriction copies the original value.
**Formalization:** The equivalence applies to every actual subset of the restricted carrier. -/
theorem normalizedRestriction_null_iff {m S A B : V}
    (hm : IsProbabilityMeasureOn m (power S) S) (hA : A ⊆ˢ S)
    (hpos : RealLT realZero (value m A)) (hB : B ⊆ˢ A) :
    value (normalizedRestriction m A) B = realZero ↔ value m B = realZero := by
  have hwhole : value (measureRestriction m A) A ∈ˢ (realSet : V) := by
    rw [measureRestriction_whole]
    exact probability_value_real hm (mem_power.mpr hA)
  have hp : RealLT realZero (value (measureRestriction m A) A) := by
    rwa [measureRestriction_whole]
  have he := measureNormalization_null_iff (measureRestriction_isMeasure hm.1 hA) hwhole hp hB
  rw [measureRestriction_value hB] at he
  exact he

/-- **Source:** Jech, Chapter 10, nontrivial restriction in the measure constructions, pp.128–130.
**Statement:** Every positive normalized restriction of a nontrivial measure is nontrivial.
**Proof:** It is a probability measure and all its singletons retain their zero original mass.
**Formalization:** Preserves the source's null-singleton meaning of nontriviality. -/
theorem normalizedRestriction_nontrivial {m S A : V} (hm : IsNontrivialMeasure m S)
    (hA : A ⊆ˢ S) (hpos : RealLT realZero (value m A)) :
    IsNontrivialMeasure (normalizedRestriction m A) A := by
  have hp := normalizedRestriction_probability hm.probability hA hpos
  refine { hp.1 with whole_eq := hp.2, singleton_eq := ?_ }
  intro a ha
  exact (normalizedRestriction_null_iff hm.probability hA hpos
    (fun _ hx => (mem_sing.mp hx).symm ▸ ha)).mpr (hm.singleton_eq a (hA a ha))

/-- **Source:** Jech, Chapter 10, equation (10.9), p.128.
**Definition:** The normalized pushforward transports the normalized positive restriction along the actual label graph.
**Rationale:** It is the measure on the smaller carrier used in the minimality argument.
**Formalization:** All three operations are constructions on internal function graphs. -/
noncomputable def normalizedMeasurePushforward (m A f T : V) : V :=
  measurePushforward (normalizedRestriction m A) f T

/-- **Source:** Jech, Chapter 10, exact formula (10.9), p.128.
**Statement:** The normalized pushforward equals reciprocal restricted mass times the original inverse-image mass.
**Proof:** Evaluate pushforward and the normalized restriction on the actual fibre domain.
**Formalization:** The function has exact domain A, so every inverse image lies within the restriction. -/
theorem normalizedMeasurePushforward_value {m A f T B : V}
    (hf : IsFunctionFrom f A T) (hB : B ⊆ˢ T) :
    value (normalizedMeasurePushforward m A f T) B =
      realMul (realInv (value m A)) (value m (inverseImage f B)) := by
  change value (measurePushforward (normalizedRestriction m A) f T) B = _
  rw [measurePushforward_value hB, normalizedRestriction_value (preimage_subset hf B)]

/-- **Source:** Jech, Chapter 10, nontriviality of (10.9), pp.128–129.
**Statement:** The normalized pushforward of a positive restriction is nontrivial exactly when all original point-fibre masses vanish.
**Proof:** Apply the pushforward singleton criterion and the exact nullity equivalence for normalized restrictions.
**Formalization:** Proves the full measure construction and the exact necessary and sufficient null-fibre condition, without surjectivity or additional Choice. -/
theorem normalizedMeasurePushforward_nontrivial_iff {m S A f T : V}
    (hm : IsProbabilityMeasureOn m (power S) S) (hA : A ⊆ˢ S)
    (hpos : RealLT realZero (value m A)) (hf : IsFunctionFrom f A T) :
    IsNontrivialMeasure (normalizedMeasurePushforward m A f T) T ↔
      ∀ y, y ∈ˢ T → value m (inverseImage f (sing y)) = realZero := by
  change IsNontrivialMeasure (measurePushforward (normalizedRestriction m A) f T) T ↔ _
  rw [measurePushforward_nontrivial_iff (normalizedRestriction_probability hm hA hpos) hf]
  constructor
  · intro h y hy
    exact (normalizedRestriction_null_iff hm hA hpos (preimage_subset hf (sing y))).mp (h y hy)
  · intro h y hy
    exact (normalizedRestriction_null_iff hm hA hpos (preimage_subset hf (sing y))).mpr (h y hy)

end Jech.Chapter10
