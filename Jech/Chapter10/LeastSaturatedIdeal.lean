import Jech.Chapter10.IdealRestrictions
import Jech.Chapter10.IdealPushforwards
import Jech.Chapter10.SmallIdealCovers

/-!
# The least sigma-saturated ideal carrier

## Lemma 10.5(ii)

**Lemma 10.5(ii).** Let $\kappa$ be the least cardinal carrying a
countably complete sigma-saturated ideal, and let $I$ be such an
ideal on $\kappa$. Then $I$ is $\kappa$-complete.

The first part of Lemma 10.5 used numerical normalization because
the union witnessing failed completeness might have mass strictly
between zero and one. For ideals, restriction to a positive set
already supplies the proper object needed for transport. The
argument can therefore be expressed entirely in terms of smallness.

If $I$ is not $\kappa$-complete, a family of fewer than $\kappa$
small sets has a positive union $A$. The first-containing-index map
$f:A\to\gamma$, for a cardinal $\gamma<\kappa$, has only small
fibres. Restrict $I$ to $A$, then form

$$J=\{B\subseteq\gamma:f^{-1}[B]\in I\}.$$

The restriction is proper because $A$ is positive. Transport
preserves countable completeness and the disjoint positive-family
bound; the small-fibre condition puts every singleton in $J$.
Thus $J$ is a sigma-saturated ideal on the smaller cardinal,
contradicting leastness.

<details class="proof" markdown="1">
<summary>Proof of the smaller ideal and Lemma 10.5(ii)</summary>

Apply the small-ideal-cover construction to the failed closure
condition. It gives the actual positive set $A$, smaller cardinal
$\gamma$, label graph $f$, and membership of each fibre in $I$.
Every fibre also lies in $A$, so it belongs to the actual restricted
ideal $\mathcal P(A)\cap I$. The restriction and pushforward
theorems therefore produce a proper countably complete ideal on
$\gamma$, with null singletons and the exact disjoint-positive
countability property. Minimality rules it out.

As in the measure case, the least carrier is uncountable. This
follows already from countable completeness and small singletons:
a countable carrier would itself be small. The argument makes no
claim that a sigma-saturated ideal or a least carrier exists.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, induced ideal in the proof of Lemma 10.5(ii), p.129.
**Statement:** A sigma-saturated set ideal failing kappa-completeness induces such an ideal on a smaller cardinal.
**Proof:** Restrict to the positive union witnessing failure, label its disjointified parts, and push the restricted ideal forward along the actual graph.
**Formalization:** The new ideal is explicitly constructed and satisfies the literal disjoint-family condition (10.8).
**Axiom note:** No additional Choice is needed. -/
theorem not_kappaComplete_smaller_sigmaSaturatedIdeal {I S k : V} (hk : IsCardinal k)
    (hI : IsSigmaSaturatedSetIdealOn I S) (hnc : ¬ IsKappaCompleteIdealOn I S k) :
    ∃ a, IsCardinal a ∧ a ∈ˢ k ∧ ∃ J, IsSigmaSaturatedSetIdealOn J a := by
  obtain ⟨A, hA, hpos, a, ha, hak, f, hf, hsmall⟩ :=
    not_kappaCompleteIdeal_small_map hk hI.toIsIdealOn hnc
  have hr := idealRestriction_sigmaSaturated hI hA hpos
  refine ⟨a, ha, hak, pushforwardIdeal f (idealRestriction I A) a,
    pushforwardIdeal_sigmaSaturated hr hf ?_⟩
  intro i hi
  exact mem_idealRestriction.mpr ⟨preimage_subset hf (sing i), hsmall i hi⟩

/-- **Source:** Jech, Chapter 10, least carrier in Lemma 10.5(ii), p.128.
**Definition:** A least sigma-saturated ideal cardinal carries such an ideal and no smaller cardinal does.
**Rationale:** Leastness excludes the ideal constructed from a failure of completeness.
**Formalization:** Uses the exact source sigma-saturation predicate and asserts no existence of a least cardinal. -/
def IsLeastSigmaSaturatedIdealCardinal (k : V) : Prop :=
  IsCardinal k ∧ (∃ I, IsSigmaSaturatedSetIdealOn I k) ∧
    ∀ a, IsCardinal a → a ∈ˢ k → ¬ ∃ I, IsSigmaSaturatedSetIdealOn I a

/-- **Source:** Jech, Chapter 10, Lemma 10.5(ii), pp.128–129.
**Statement:** Every sigma-saturated set ideal on the least cardinal carrying such an ideal is kappa-complete.
**Proof:** Its failure would produce a sigma-saturated ideal on a smaller cardinal, contradicting minimality.
**Formalization:** The smaller object comes from the actual positive restriction and label pushforward, without an abstract transfer assumption. -/
theorem lemma_10_5_ii {k I : V} (hk : IsLeastSigmaSaturatedIdealCardinal k)
    (hI : IsSigmaSaturatedSetIdealOn I k) : IsKappaCompleteIdealOn I k k := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨a, ha, hak, J, hJ⟩ := not_kappaComplete_smaller_sigmaSaturatedIdeal hk.1 hI hn
  exact hk.2.2 a ha hak ⟨J, hJ⟩

/-- **Source:** Jech, Chapter 10, uncountability of the least sigma-saturated ideal carrier, pp.128–130.
**Statement:** The least cardinal carrying a sigma-saturated set ideal is uncountable.
**Proof:** A finite or countably infinite carrier contradicts the small-singleton countable-union argument.
**Formalization:** Gives the exact internal comparison with omega. -/
theorem IsLeastSigmaSaturatedIdealCardinal.uncountable {k : V}
    (hk : IsLeastSigmaSaturatedIdealCardinal k) : (omega : V) ∈ˢ k := by
  obtain ⟨I, hI⟩ := hk.2.1
  rcases hk.1.ordinal.trichotomy ordinal_omega with hlt | he | hgt
  · exact False.elim (hI.not_countable (Or.inl (natural_finiteSet hlt)))
  · exact False.elim (hI.not_countable (he.symm ▸ Or.inr omega_countable))
  · exact hgt

end Jech.Chapter10
