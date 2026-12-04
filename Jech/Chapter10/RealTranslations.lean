import Jech.Chapter10.OrdinalRealTranslations
import Jech.Chapter04.RealOrdinalMetricBridge
import Jech.Chapter04.LebesgueIntervals

/-!
# Translating sets of real numbers

## Preparing the measure problem on the real line

Translation invariance is the additional geometric condition in
(10.2). To use it in the Vitali argument, we first keep track of
the translated sets themselves. For a real $t$ and a set
$A\subseteq\mathbb R$, write

$$A+t=\{x+t:x\in A\}.$$

This is an actual Replacement image in the constructed real
carrier. The map $x\mapsto x+t$ is invertible, with inverse
$y\mapsto y-t$. Consequently translation preserves unions,
intersections, and differences, and it takes $[a,b)$ to
$[a+t,b+t)$. The difference of the new endpoints is still
$b-a$. These elementary identities will allow every countable
interval cover to be translated with exactly the same cost.

It matters that both the set and its complement relative to a
test set transform correctly. Outer-measure invariance alone
compares numerical values; the Caratheodory condition for
measurability compares the two parts of every test set. The
intersection and difference identities provide that second step.

All arithmetic here uses the existing Dedekind-cut real field.
The translation parameter and every point that is evaluated are
proved to belong to that real carrier. No alternative real type
or externally supplied translation map is introduced.

<details class="proof" markdown="1">
<summary>Proof of the translation and interval identities</summary>

Associativity, additive cancellation, and the inverse law give
$(x+t)-t=x$ and $(x-t)+t=x$. A real point $y$ belongs to
$A+t$ exactly when $y-t$ belongs to $A$. Apply this membership
criterion to an intersection or difference to obtain the
corresponding set identity; applying it twice gives inverse
translation. Union follows directly from image membership.

For intervals, adding the same real to both sides preserves
and reflects the weak lower comparison and strict upper
comparison. Thus a translated point satisfies precisely the
translated endpoint bounds. Expanding subtraction, negating
the endpoint sum, and cancelling $t$ proves the length identity.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, translations in (10.2) and Exercise 10.1, pp.125,137.
**Definition:** The translate of A by t is its actual image under real addition by t.
**Rationale:** Translates are the sets whose equal measure will drive the Vitali contradiction.
**Formalization:** An internal Replacement image using the existing real addition. -/
noncomputable def realTranslate (t A : V) : V := image (fun x => realAdd x t) A

/-- **Source:** Jech, Chapter 10, translations in (10.2), p. 125.
**Statement:** Ordinal real translation gives the same translated set as the existing cut presentation.
**Proof:** Exact equality of the two additions gives equality of their images.
**Formalization:** The result compares literal internal sets for every source set and shift. -/
theorem ordinalRealTranslate_eq_realTranslate (t A : V) : ordinalRealTranslate t A = realTranslate t A := by
  simp only [ordinalRealTranslate, realTranslate, realOrdinalAdd_eq]

/-- **Source:** Jech, Chapter 10, translations in (10.2), p. 125.
**Statement:** The bounded ordinal translation graph equals the graph of the existing real translation on its carrier.
**Proof:** Its outputs are real cuts and its values agree with existing real addition.
**Formalization:** The equality compares the complete point translation graphs. -/
theorem ordinalRealTranslationGraph_eq {t : V} (ht : t ∈ˢ realOrdinalSet) :
    ordinalRealTranslationGraph t = graph realSet (fun x => realAdd x t) := by
  unfold ordinalRealTranslationGraph
  rw [boundedGraph_eq_graph (fun _ hx => realOrdinalAdd_mem hx ht)]
  simp only [realOrdinalSet_eq_realSet, realOrdinalAdd_eq]

/-- **Source:** Jech, Chapter 10, domains of the translates in Exercise 10.1, p.137.
**Statement:** Translating a real subset by a real remains within the real carrier.
**Proof:** Addition is closed on the constructed reals.
**Formalization:** Supplies the precise domain premise for every measure evaluation. -/
theorem realTranslate_subset {t A : V} (ht : t ∈ˢ (realSet : V)) (hA : A ⊆ˢ realSet) :
    realTranslate t A ⊆ˢ realSet := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact realAdd_mem_realSet (hA x hx) ht

/-- **Source:** Jech, Chapter 10, cancellation underlying real translations, pp.125,137.
**Statement:** Subtracting the translation parameter recovers the original real point.
**Proof:** Associate the sum, cancel the additive inverse, and use the zero identity.
**Formalization:** Equality of actual real cuts. -/
theorem realSub_add_right_cancel {x t : V} (hx : x ∈ˢ (realSet : V))
    (ht : t ∈ˢ (realSet : V)) : realSub (realAdd x t) t = x := by
  change realAdd (realAdd x t) (realNeg t) = x
  rw [realAdd_assoc, realAdd_neg_cancel ht, realAdd_zero hx]

/-- **Source:** Jech, Chapter 10, inverse translation in the Vitali argument, p.137.
**Statement:** A real point lies in a translate exactly when its inverse translate lies in the original set.
**Proof:** Cancel a witnessing sum in one direction and add the translation back in the other.
**Formalization:** The membership criterion is proved for the actual image. -/
theorem mem_realTranslate {t A y : V} (ht : t ∈ˢ (realSet : V))
    (hA : A ⊆ˢ realSet) (hy : y ∈ˢ realSet) :
    y ∈ˢ realTranslate t A ↔ realSub y t ∈ˢ A := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    rwa [realSub_add_right_cancel (hA x hx) ht]
  · intro h
    exact mem_image.mpr ⟨realSub y t, h, (realSub_add_cancel hy ht).symm⟩

/-- **Source:** Jech, Chapter 10, inverse set translations, pp.125,137.
**Statement:** Translating by t and then by its negative returns the original real subset.
**Proof:** Cancel the two point translations inside the image membership equation.
**Formalization:** Exact equality of the internal sets, including the empty case. -/
theorem realTranslate_inverse {t A : V} (ht : t ∈ˢ (realSet : V)) (hA : A ⊆ˢ realSet) :
    realTranslate (realNeg t) (realTranslate t A) = A := by
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    change realSub (realAdd x t) t ∈ˢ A
    rwa [realSub_add_right_cancel (hA x hx) ht]
  · intro hy
    refine mem_image.mpr ⟨realAdd y t, mem_image.mpr ⟨y, hy, rfl⟩, ?_⟩
    exact (realSub_add_right_cancel (hA y hy) ht).symm

/-- **Source:** Jech, Chapter 10, inverse set translations, pp.125,137.
**Statement:** Translating by negative t and then by t also returns the original real subset.
**Proof:** Apply the inverse identity to negative t and use double negation.
**Formalization:** Gives the orientation needed to transport arbitrary Caratheodory test sets. -/
theorem realTranslate_inverse_reverse {t A : V} (ht : t ∈ˢ (realSet : V))
    (hA : A ⊆ˢ realSet) : realTranslate t (realTranslate (realNeg t) A) = A := by
  have h := realTranslate_inverse (realNeg_mem_realSet ht) hA
  rwa [realNeg_neg ht] at h

/-- **Source:** Jech, Chapter 10, translation of split test sets in (10.2), p.125.
**Statement:** Translation preserves intersections of real subsets.
**Proof:** The inverse-point membership criterion turns both sides into the same conjunction.
**Formalization:** No selected intersection witnesses are required. -/
theorem realTranslate_inter {t A B : V} (ht : t ∈ˢ (realSet : V))
    (hA : A ⊆ˢ realSet) (hB : B ⊆ˢ realSet) :
    realTranslate t (inter A B) = inter (realTranslate t A) (realTranslate t B) := by
  apply ext
  intro y
  by_cases hy : y ∈ˢ (realSet : V)
  · rw [mem_realTranslate ht (Subset.trans (inter_subset_left A B) hA) hy,
      mem_inter, mem_inter, mem_realTranslate ht hA hy, mem_realTranslate ht hB hy]
  · constructor
    · intro h
      exact (hy (realTranslate_subset ht (Subset.trans (inter_subset_left A B) hA) y h)).elim
    · intro h
      exact (hy (realTranslate_subset ht hA y (mem_inter.mp h).1)).elim

/-- **Source:** Jech, Chapter 10, translation of split test sets in (10.2), p.125.
**Statement:** Translation preserves differences of real subsets.
**Proof:** The inverse-point membership criterion preserves membership in the first set and nonmembership in the second.
**Formalization:** Uses the actual relative difference needed in the Caratheodory equation. -/
theorem realTranslate_diff {t A B : V} (ht : t ∈ˢ (realSet : V))
    (hA : A ⊆ˢ realSet) (hB : B ⊆ˢ realSet) :
    realTranslate t (diff A B) = diff (realTranslate t A) (realTranslate t B) := by
  have hD : diff A B ⊆ˢ realSet := fun x hx => hA x (mem_diff.mp hx).1
  apply ext
  intro y
  by_cases hy : y ∈ˢ (realSet : V)
  · rw [mem_realTranslate ht hD hy, mem_diff, mem_diff,
      mem_realTranslate ht hA hy, mem_realTranslate ht hB hy]
  · constructor
    · intro h
      exact (hy (realTranslate_subset ht hD y h)).elim
    · intro h
      exact (hy (realTranslate_subset ht hA y (mem_diff.mp h).1)).elim

/-- **Source:** Jech, Chapter 10, translation of interval lengths in (10.2), p.125.
**Statement:** Adding the same real to both endpoints preserves their difference.
**Proof:** Expand subtraction, distribute negation over addition, rearrange, and cancel the translated parameter.
**Formalization:** The result is an exact cut equality, not an assumed invariance axiom. -/
theorem realSub_add_both {a b t : V} (ha : a ∈ˢ (realSet : V))
    (hb : b ∈ˢ (realSet : V)) (ht : t ∈ˢ (realSet : V)) :
    realSub (realAdd b t) (realAdd a t) = realSub b a := by
  change realAdd (realAdd b t) (realNeg (realAdd a t)) = realAdd b (realNeg a)
  rw [realNeg_add ha ht, realAdd_add_add, realAdd_neg_cancel ht]
  exact realAdd_zero (realAdd_mem_realSet hb (realNeg_mem_realSet ha))

/-- **Source:** Jech, Chapter 10, translated interval covers for (10.2), p.125.
**Statement:** A half-open real interval translates to the half-open interval with both endpoints translated.
**Proof:** Addition preserves and reflects the weak lower and strict upper comparisons; inverse translation supplies every target point.
**Formalization:** The interval and its image are the actual constructed sets. -/
theorem realTranslate_halfOpen {a b t : V} (ha : a ∈ˢ (realSet : V))
    (hb : b ∈ˢ (realSet : V)) (ht : t ∈ˢ (realSet : V)) :
    realTranslate t (halfOpenRealInterval a b) = halfOpenRealInterval (realAdd a t) (realAdd b t) := by
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have h := mem_halfOpenRealInterval.mp hx
    exact mem_halfOpenRealInterval.mpr ⟨realAdd_mem_realSet h.1 ht,
      realAdd_mono_right h.2.1, realAdd_lt_add_right h.1 hb ht h.2.2⟩
  · intro hy
    have h := mem_halfOpenRealInterval.mp hy
    apply (mem_realTranslate ht sep_subset h.1).mpr
    apply mem_halfOpenRealInterval.mpr
    have hx := realSub_mem_realSet h.1 ht
    refine ⟨hx, ?_, ?_⟩
    · apply (realAdd_subset_iff ha hx ht).mp
      rw [realSub_add_cancel h.1 ht]
      exact h.2.1
    · apply (realAdd_lt_iff hx hb ht).mp
      rw [realSub_add_cancel h.1 ht]
      exact h.2.2

end Jech.Chapter10
