import Jech.Chapter10.UnboundedMeasureFunctions

/-!
# Constructing a normal measure

## Theorem 10.20

**Theorem 10.20.** Every measurable cardinal carries a normal
measure. More precisely, if $U$ is a nonprincipal
$\kappa$-complete ultrafilter on an uncountable cardinal
$\kappa$, there is an actual function $f:\kappa\to\kappa$
whose pushforward

$$f_*(U)=\{X\subseteq\kappa:f^{-1}(X)\in U\}$$

is a normal measure.

Take the minimal function above every constant that was
constructed in the preceding section. The pushforward of its
measure retains the ultrafilter laws and $\kappa$-completeness.
Its fibres at individual ordinals are small, so it is still
nonprincipal. The reason for the minimality choice is normality:
a regressive function composed with $f$ is smaller than $f$
on a large set, and therefore becomes constant on a large set.

There is a small domain issue in that composition. A regressive
function is defined only on its stated large set, and the
regressive inequality excludes the input zero. We therefore
use the composition on the preimage of the nonzero part of that
set and give it value zero elsewhere. This is an actual total
function from $\kappa$ to $\kappa$. The exceptional part is
small because $f$ lies above the constant zero on a large set.
The totalization changes none of the required large-set
comparisons.

<details class="proof" markdown="1">
<summary>Proof of Theorem 10.20</summary>

Choose $f$ by the proved minimal-unbounded-function theorem and
put $D=f_*(U)$. Inverse images prove that $D$ is a
$\kappa$-complete ultrafilter. If a singleton $\{\gamma\}$
were in $D$, its preimage would be large. Intersecting it with
the large event $f>\gamma$ gives a point where simultaneously
$f(\alpha)=\gamma$ and $\gamma<f(\alpha)$, impossible.
Thus $D$ is nonprincipal.

Let $X\in D$ and let $h$ be regressive on $X$. Form the
totalized composition $g$ just described. On the intersection
of $f^{-1}(X)$ and the event $f>0$, it satisfies
$g(\alpha)=h(f(\alpha))<f(\alpha)$. Hence $g<_U f$.
Minimality provides an ordinal $\delta<\kappa$ whose
$g$-fibre is large. Intersect this fibre with that same large
domain of genuine composition. Every point in the intersection
maps under $f$ into the $\delta$-fibre of $h$ in $X$.
That latter fibre has large inverse image and therefore belongs
to $D$. The proved regressive-fibre characterization gives
normality of $D$.

The construction needs Dependent Choice only to obtain the
minimal representative; all transport and fibre arguments
after that point require no additional Choice. The final
measurable-cardinal statement is also supplied with the usual
explicit Axiom of Choice hypothesis.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07 Jech.Chapter08
open scoped Classical

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, nonprincipality of the pushforward in Theorem 10.20, p.135.
**Statement:** Pushing a cardinal measure forward by a carrier function above every constant gives another cardinal measure.
**Proof:** The existing transport laws give completeness and the ultrafilter; a large singleton fibre would contradict the corresponding large upper-tail event.
**Formalization:** The pushforward is the actual inverse-image family, and nonprincipality is proved for that family.
**Axiom note:** No additional Choice is required. -/
theorem dominating_pushforward_cardinalMeasure {U k f : V} (hk : IsCardinal k)
    (hU : IsCardinalMeasure U k) (hf : IsFunctionFrom f k k)
    (hdom : MeasureDominatesConstants U k f) :
    IsCardinalMeasure (pushforwardFilter f U k) k := by
  have hp := exercise_7_5 hU.toIsUltrafilterOn hf
  have hc := kappaCompleteFilter_pushforward hk hU.toIsKappaCompleteFilterOn hf
  refine ⟨hp, hc.small_inter_mem, ?_⟩
  intro hprincipal
  obtain ⟨c, hcK, he⟩ := hp.principal_iff_point.mp hprincipal
  have hs : sing c ∈ˢ pushforwardFilter f U k := he.symm ▸ mem_principalFilter.mpr
    ⟨fun _ hx => (mem_sing.mp hx).symm ▸ hcK, Subset.refl _⟩
  have hpre := (mem_pushforwardFilter.mp hs).2
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr
    (hU.member_ne_empty (hU.inter_mem hpre (hdom c hcK)))
  have heq := mem_sing.mp ((preimage_mem_iff hf).mp (mem_inter.mp ha).1).2
  have hlt := (mem_sep.mp (mem_inter.mp ha).2).2
  rw [heq] at hlt
  exact (hk.ordinal.mem hcK).not_mem_self hlt

/-- **Source:** Jech, Chapter 10, the composition used to prove normality in Theorem 10.20, p.135.
**Definition:** Compose the regressive graph with the normalizing function on the preimage of the nonzero regressive domain, and use zero elsewhere.
**Rationale:** The source's composition must be a total carrier function before the minimality theorem applies.
**Formalization:** The totalization is an actual graph with domain kappa; its exceptional set will be proved small. -/
noncomputable def regressiveMeasurePullback (k f h S : V) : V :=
  graph k (fun a => if value f a ∈ˢ S ∧ value f a ≠ empty then value h (value f a) else empty)

/-- **Source:** Jech, Chapter 10, typing the composed function in Theorem 10.20, p.135.
**Statement:** The totalized regressive pullback is a function from the ordinal carrier to itself when zero belongs to that carrier.
**Proof:** On its genuine composition domain, regressiveness bounds the value below the normalizing value; elsewhere its value is zero.
**Formalization:** Includes the exceptional zero case and the exact internal full-domain graph. -/
theorem regressiveMeasurePullback_function {k f h S : V} (hk : IsOrdinal k)
    (hzero : (empty : V) ∈ˢ k) (hf : IsFunctionFrom f k k) (hh : IsRegressiveOn h S) :
    IsFunctionFrom (regressiveMeasurePullback k f h S) k k := by
  apply graph_isFunctionFrom
  intro a ha
  by_cases hd : value f a ∈ˢ S ∧ value f a ≠ empty
  · rw [ite_eq_left hd]
    exact hk.transitive _ _ (function_value_mem hf ha) (hh.2.2.2 _ hd.1 hd.2)
  · rw [ite_eq_right hd]
    exact hzero

/-- **Source:** Jech, Chapter 10, strict comparison of the composed function in Theorem 10.20, p.135.
**Statement:** The totalized pullback of a regressive function on a pushforward-large set is strictly below the normalizing function modulo U.
**Proof:** Intersect the large domain preimage with the large event that the normalizing function is above zero, and use regressiveness there.
**Formalization:** The exceptional domain and zero cases are excluded by actual large events. -/
theorem regressiveMeasurePullback_lt {U k f h S : V} (hzero : (empty : V) ∈ˢ k)
    (hU : IsFilterOn U k) (hf : IsFunctionFrom f k k)
    (hdom : MeasureDominatesConstants U k f) (hS : S ∈ˢ pushforwardFilter f U k)
    (hh : IsRegressiveOn h S) : MeasureFunctionLT U k (regressiveMeasurePullback k f h S) f := by
  apply hU.upwards (hU.inter_mem (mem_pushforwardFilter.mp hS).2 (hdom empty hzero)) sep_subset
  intro a ha
  have hpre := (preimage_mem_iff hf).mp (mem_inter.mp ha).1
  have hpos := (mem_sep.mp (mem_inter.mp ha).2).2
  have hn : value f a ≠ empty := ne_empty_of_mem hpos
  apply mem_sep.mpr
  refine ⟨hpre.1, ?_⟩
  rw [regressiveMeasurePullback, value_graph_on k _ hpre.1, ite_eq_left ⟨hpre.2, hn⟩]
  exact hh.2.2.2 _ hpre.2 hn

/-- **Source:** Jech, Chapter 10, the large image fibre in Theorem 10.20, p.135.
**Statement:** A large fibre of the totalized pullback gives a large fibre of the original regressive graph in the pushforward measure.
**Proof:** Intersect the pullback fibre with the genuine composition domain and the positive-value event; that intersection lies in the inverse image of the claimed fibre.
**Formalization:** Proves pushforward membership directly through the actual inverse image, without assuming an image-preservation law. -/
theorem large_fibre_of_regressive_pullback {U k f h S c : V} (hzero : (empty : V) ∈ˢ k)
    (hU : IsFilterOn U k) (hf : IsFunctionFrom f k k)
    (hdom : MeasureDominatesConstants U k f) (hS : S ∈ˢ pushforwardFilter f U k)
    (hc : stationaryFiber (regressiveMeasurePullback k f h S) k c ∈ˢ U) :
    stationaryFiber h S c ∈ˢ pushforwardFilter f U k := by
  have hSd := mem_pushforwardFilter.mp hS
  apply mem_pushforwardFilter.mpr
  refine ⟨Subset.trans sep_subset hSd.1, ?_⟩
  apply hU.upwards (hU.inter_mem hc (hU.inter_mem hSd.2 (hdom empty hzero))) (preimage_subset hf _)
  intro a ha
  have hval := mem_stationaryFiber.mp (mem_inter.mp ha).1
  have hrest := mem_inter.mp (mem_inter.mp ha).2
  have hpre := (preimage_mem_iff hf).mp hrest.1
  have hpos := (mem_sep.mp hrest.2).2
  have hn : value f a ≠ empty := ne_empty_of_mem hpos
  have he := hval.2
  rw [regressiveMeasurePullback, value_graph_on k _ hpre.1, ite_eq_left ⟨hpre.2, hn⟩] at he
  exact (preimage_mem_iff hf).mpr ⟨hpre.1, mem_stationaryFiber.mpr ⟨hpre.2, he⟩⟩

/-- **Source:** Jech, Chapter 10, normality of the constructed pushforward in Theorem 10.20, p.135.
**Statement:** A dominating carrier function whose strict predecessors all have large constant fibres pushes a cardinal measure forward to a normal measure.
**Proof:** Totalize each regressive composition, apply the predecessor fibre property, and transfer the resulting large fibre to the target.
**Formalization:** Combines proved transport and regressive-fibre characterization; the next theorem constructs the required function rather than assuming its existence. -/
theorem normalMeasure_of_minimal_dominating {U k f : V} (hk : IsCardinal k)
    (hzero : (empty : V) ∈ˢ k) (hU : IsCardinalMeasure U k) (hf : IsFunctionFrom f k k)
    (hdom : MeasureDominatesConstants U k f)
    (hmin : ∀ g, IsFunctionFrom g k k → MeasureFunctionLT U k g f →
      ∃ c, c ∈ˢ k ∧ stationaryFiber g k c ∈ˢ U) :
    IsNormalMeasure (pushforwardFilter f U k) k := by
  apply normalMeasure_of_regressive_fibres (dominating_pushforward_cardinalMeasure hk hU hf hdom) hk.ordinal
  intro S hS h hh
  obtain ⟨c, _, hc⟩ := hmin (regressiveMeasurePullback k f h S)
    (regressiveMeasurePullback_function hk.ordinal hzero hf hh)
    (regressiveMeasurePullback_lt hzero hU.toIsFilterOn hf hdom hS hh)
  exact ⟨c, large_fibre_of_regressive_pullback hzero hU.toIsFilterOn hf hdom hS hc⟩

/-- **Source:** Jech, Chapter 10, the explicit pushforward assertion of Theorem 10.20, pp.134–135.
**Statement:** Every cardinal measure on an uncountable cardinal has an actual carrier function whose pushforward is a normal measure.
**Proof:** Construct a minimal unbounded function from the actual function family and apply the proved normality argument.
**Formalization:** The theorem constructs the normalizing graph from the original measure alone; no regressive-fibre, leastness, normality or quotient witness is assumed.
**Axiom note:** Dependent Choice is explicit and suffices for the construction. -/
theorem theorem_10_20_pushforward (hDC : DependentChoice V) {U k : V}
    (hk : IsCardinal k) (hω : (omega : V) ∈ˢ k) (hU : IsCardinalMeasure U k) :
    ∃ f, IsFunctionFrom f k k ∧ IsNormalMeasure (pushforwardFilter f U k) k := by
  obtain ⟨f, hf, hdom, hmin⟩ := exists_least_unbounded_measure_function hDC hk hω hU
  exact ⟨f, hf, normalMeasure_of_minimal_dominating hk
    (hk.ordinal.transitive _ _ hω empty_mem_omega) hU hf hdom hmin⟩

/-- **Source:** Jech, Chapter 10, Theorem 10.20, pp.134–135.
**Statement:** Every measurable cardinal carries a normal measure.
**Proof:** Take its witnessing cardinal measure, construct the normalizing function, and use the actual pushforward family.
**Formalization:** The existential conclusion is an actual internal normal measure, with no existence claim for measurable cardinals themselves.
**Axiom note:** The explicit Axiom of Choice premise supplies the Dependent Choice needed in the minimization step. -/
theorem theorem_10_20 (hAC : AxiomOfChoice V) {k : V} (hk : IsMeasurableCardinal k) :
    ∃ U, IsNormalMeasure U k := by
  obtain ⟨U, hU⟩ := hk.2.2
  obtain ⟨f, _, hf⟩ := theorem_10_20_pushforward hAC.dependentChoice hk.1 hk.2.1 hU
  exact ⟨pushforwardFilter f U k, hf⟩

end Jech.Chapter10

