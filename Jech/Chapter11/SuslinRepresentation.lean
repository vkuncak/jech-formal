import Jech.Chapter11.ContinuousImageSchemes

/-!
# Lemma 11.7 — analytic sets are exactly closed Suslin values

The two constructions now meet. A closed scheme produces a closed
point-branch relation and hence an analytic projection. Conversely,
a nonempty analytic set has a continuous Baire parametrization.
The closures of its cylinder images form a normalized closed scheme,
and the singleton-intersection theorem shows that its Suslin value
is exactly the original analytic set.

The empty set is represented by the scheme whose every value is
empty. This case is necessary: there is no continuous function from
the nonempty Baire space onto the empty set, but the empty set is
both closed and a closed Suslin value.

Thus closed schemes, normalized closed schemes, and analytic sets
describe precisely the same subsets of a Polish space. The statement
provides actual scheme graphs and actual equality of their resulting
sets, rather than only a correspondence between informal codes.

<details class="proof" markdown="1">
<summary>Proof of Lemma 11.7</summary>

For an analytic image $A=f(\mathcal N)$, assign
$F_s=\overline{f(O(s))}$. Each value is closed, and prefix extension
shrinks it. Every branch intersection equals $\{f(a)\}$, so the
outer union is $A$. For the empty set use constant empty values.
Conversely, the point-branch witness relation of a closed scheme is
closed and projects exactly onto its Suslin value. The closed
projection characterization gives analyticity. A scheme that was
not originally normalized can be normalized without changing that
value or losing closedness.

</details>
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, the empty boundary of Lemma 11.7, p.144.
**Statement:** The constant-empty scheme has empty Suslin value.
**Proof:** Its length-zero test excludes every proposed point on every branch.
**Formalization:** Uses the actual empty-prefix domain membership and constant graph evaluation. -/
theorem suslinOperation_empty_scheme (X : V) :
    suslinOperation X (graph (finiteSequences omega) (fun _ : V => empty)) = empty := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨_, a, ha, h⟩ := mem_suslinOperation.mp hx
    have hzero := h empty empty_mem_omega
    rw [value_graph_on _ _ (bairePrefix_mem ha empty_mem_omega)] at hzero
    exact (not_mem_empty x hzero).elim
  · exact fun hx => (not_mem_empty x hx).elim

/-- **Source:** Jech, analytic-to-closed-scheme direction of Lemma 11.7, p.144.
**Statement:** Every analytic set in a Polish space is the exact Suslin
value of an actual normalized closed scheme.
**Proof:** Use the closure-of-cylinder-image scheme of a continuous
parametrization; for the empty set normalize the constant-empty scheme.
**Formalization:** Supplies both the exact closed-family function bound and the prefix-decreasing property. -/
theorem analytic_normalized_closed_scheme {T X A : V}
    (hP : IsPolishSpace T X) (hA : IsAnalytic T X A) :
    ∃ F, IsFunctionFrom F (finiteSequences omega) (closedSets T X) ∧
      IsNormalizedSuslinScheme X F ∧ A = suslinOperation X F := by
  rcases hA.2 with he | ⟨f, hf, hr⟩
  · let E := graph (finiteSequences omega) (fun _ : V => empty)
    have hE : IsFunctionFrom E (finiteSequences omega) (closedSets T X) :=
      graph_isFunctionFrom (fun _ _ => mem_closedSets.mpr hP.1.closed_empty)
    refine ⟨suslinNormalize X E, suslinNormalize_closed hP.1 hE,
      suslinNormalize_isNormalized X E, ?_⟩
    rw [suslinOperation_normalize, he]
    exact (suslinOperation_empty_scheme X).symm
  · exact ⟨baireClosureScheme T X f, baireClosureScheme_function hP.1 f,
      baireClosureScheme_normalized hP.1 f,
      hr.symm.trans (baireClosureScheme_suslin_range hP.1 (polish_hausdorff hP) hf).symm⟩

/-- **Source:** Jech, Lemma 11.7, p.144.
**Statement:** A subset of a Polish space is analytic exactly when it is
the Suslin value of an actual closed-set scheme.
**Proof:** Use the constructed normalized closed scheme in the forward
direction and the proved closed witness relation in the reverse direction.
**Formalization:** Both implications include empty sets; no representation premise is assumed. -/
theorem lemma_11_7 {T X A : V} (hP : IsPolishSpace T X) :
    IsAnalytic T X A ↔ ∃ F,
      IsFunctionFrom F (finiteSequences omega) (closedSets T X) ∧ A = suslinOperation X F := by
  constructor
  · intro hA
    obtain ⟨F, hF, _, he⟩ := analytic_normalized_closed_scheme hP hA
    exact ⟨F, hF, he⟩
  · rintro ⟨F, hF, he⟩
    exact he.symm ▸ suslin_closed_analytic hP hF

/-- **Source:** Jech, Lemma 11.7 with the convention (11.10), pp.143–144.
**Statement:** The same equivalence holds with the scheme required to be normalized.
**Proof:** The forward construction already has that property; the reverse
closed-projection argument applies to every closed scheme.
**Formalization:** Makes the source's normalized-scheme convention explicit in the theorem type. -/
theorem analytic_iff_normalized_closed_scheme {T X A : V} (hP : IsPolishSpace T X) :
    IsAnalytic T X A ↔ ∃ F,
      IsFunctionFrom F (finiteSequences omega) (closedSets T X) ∧
      IsNormalizedSuslinScheme X F ∧ A = suslinOperation X F := by
  constructor
  · exact analytic_normalized_closed_scheme hP
  · rintro ⟨F, hF, _, he⟩
    exact he.symm ▸ suslin_closed_analytic hP hF

end Jech.Chapter11
