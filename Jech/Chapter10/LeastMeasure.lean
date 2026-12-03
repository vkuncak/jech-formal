import Jech.Chapter10.NormalizedPushforwards
import Jech.Chapter10.SmallIdealCovers
import Jech.Chapter10.MeasureNullIdeals

/-!
# The null ideal on a least measure carrier

## Lemma 10.5(i)

**Lemma 10.5(i).** Let $\kappa$ be the least cardinal carrying a
nontrivial countably additive measure, and let $\mu$ be any such
measure on $\kappa$. Its null ideal $I_\mu$ is $\kappa$-complete.

The argument is parallel to Lemma 10.2, but an ultrafilter can decide
each subset while a general measure can take intermediate values.
A failure of ideal completeness gives a **positive union of null
sets**, rather than a partition of the whole carrier into small
pieces. We therefore first move inside that union and normalize its
mass. The preceding graph constructions are precisely what makes
this step rigorous.

Suppose $A=\bigcup_{i<\gamma}X_i$ has positive measure, where
$\gamma<\kappa$ and each $X_i$ is null. Give each point of $A$
its least containing index. The resulting $f:A\to\gamma$ has null
fibres. Equation (10.9) then gives a nontrivial countably additive
measure on the smaller cardinal $\gamma$, contrary to leastness.

The statement applies to every nontrivial measure on the least
carrier, not merely to a specially chosen witness. It asserts no
existence of such a carrier. Later theorems draw consequences from
that existence assumption.

<details class="proof" markdown="1">
<summary>Proof of Lemma 10.5(i)</summary>

If the null ideal were not $\kappa$-complete, the small-ideal-cover
lemma would give $A\subseteq\kappa$ outside the null ideal, a
smaller cardinal $\gamma$, and an internal label graph whose fibres
belong to the null ideal. Since $A$ is a carrier subset, being
outside that ideal means its mass is not zero. Nonnegativity makes
that mass strictly positive. Construct the normalized pushforward
on $\gamma$. Its null-fibre criterion proves that every singleton
is null, while the already proved normalization and transport laws
give probability and countable additivity. This contradicts the
defining minimality of $\kappa$.

Also, any such least cardinal is uncountable: on a finite or
countably infinite carrier, the countable union of null singletons
would make the whole carrier null. This observation does not need
the completeness upgrade.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, least carrier in Lemma 10.5(i), p.128.
**Definition:** A least measure cardinal carries a nontrivial countably additive measure and no smaller cardinal does.
**Rationale:** The smaller normalized pushforward contradicts precisely this minimality property.
**Formalization:** Quantifies over actual internal measure graphs and does not assume any such cardinal exists. -/
def IsLeastNontrivialMeasureCardinal (k : V) : Prop :=
  IsCardinal k ∧ (∃ m, IsNontrivialMeasure m k) ∧
    ∀ a, IsCardinal a → a ∈ˢ k → ¬ ∃ m, IsNontrivialMeasure m a

/-- **Source:** Jech, Chapter 10, Lemma 10.5(i), pp.128–129.
**Statement:** The null ideal of every nontrivial measure on the least measure-carrying cardinal is kappa-complete.
**Proof:** A small positive union of null sets gives an actual smaller-cardinal label map; its normalized pushforward contradicts leastness.
**Formalization:** Uses the constructed positive restriction, first-index map, reciprocal normalization and pushforward from equation (10.9).
**Axiom note:** No additional Choice is required; the failed family is already well-orderable from its size bound. -/
theorem lemma_10_5_i {k m : V} (hk : IsLeastNontrivialMeasureCardinal k)
    (hm : IsNontrivialMeasure m k) : IsKappaCompleteIdealOn (measureNullIdeal m k) k k := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨A, hA, hnot, a, ha, hak, f, hf, hnull⟩ :=
    not_kappaCompleteIdeal_small_map hk.1 hm.nullIdeal.toIsIdealOn hn
  have hpos : RealLT realZero (value m A) := by
    refine ⟨(probability_value_bounds hm.probability (mem_power.mpr hA)).1, ?_⟩
    intro he
    exact hnot (mem_measureNullIdeal.mpr ⟨hA, he.symm⟩)
  have hnew : IsNontrivialMeasure (normalizedMeasurePushforward m A f a) a :=
    (normalizedMeasurePushforward_nontrivial_iff hm.probability hA hpos hf).mpr
      (fun i hi => (mem_measureNullIdeal.mp (hnull i hi)).2)
  exact hk.2.2 a ha hak ⟨normalizedMeasurePushforward m A f a, hnew⟩

/-- **Source:** Jech, Chapter 10, uncountability preceding Definition 10.8, p.130.
**Statement:** The least cardinal carrying a nontrivial measure is uncountable.
**Proof:** A carrier at most omega is finite or countably infinite, contradicting null singletons and total mass one.
**Formalization:** Uses the exact internal ordinal comparison with omega. -/
theorem IsLeastNontrivialMeasureCardinal.uncountable {k : V}
    (hk : IsLeastNontrivialMeasureCardinal k) : (omega : V) ∈ˢ k := by
  obtain ⟨m, hm⟩ := hk.2.1
  rcases hk.1.ordinal.trichotomy ordinal_omega with hlt | he | hgt
  · exact False.elim (no_nontrivial_measure_countable (Or.inl (natural_finiteSet hlt)) hm)
  · exact False.elim (no_nontrivial_measure_countable (he.symm ▸ Or.inr omega_countable) hm)
  · exact hgt

end Jech.Chapter10
