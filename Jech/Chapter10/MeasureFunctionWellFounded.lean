import Jech.Chapter10.MeasureFunctionOrder
import Jech.Chapter05.DependentChoice

/-!
# Why the order modulo a measure is well founded

## A single coordinate witnesses the contradiction

Countable completeness is the decisive additional fact about the
ultrafilter. Suppose that actual functions form a descending sequence
$f_0>_U f_1>_U\cdots$. For each natural number $n$, let

$$X_n=\{\alpha<\kappa:f_{n+1}(\alpha)<f_n(\alpha)\}.$$

Every $X_n$ belongs to $U$. Their intersection belongs to $U$ by
countable completeness, and hence is nonempty by properness. At any
coordinate in that intersection, the displayed functions give an
infinite descending sequence of ordinals. Ordinals admit no such
sequence, so the proposed sequence of functions cannot exist.

There are two separate uses of well-foundedness in this argument.
The contradiction at a fixed coordinate follows directly from the
ordinal well-order. To pass from absence of descending sequences to
the assertion that every nonempty family of functions has a minimal
member, we use the Dependent Choice equivalence proved in Chapter 5.
This use of Choice is therefore visible in the theorem's hypotheses.
It is not hidden in the selection of a coordinate or in the formation
of the countable intersection.

<details class="proof" markdown="1">
<summary>Proof of well-foundedness on the function carrier</summary>

The family of comparison events is the Replacement image of
$\omega$ under the displayed definition of $X_n$. An image of a
countable set is at most countable, so the filter's countable
intersection law applies to that actual family. Choose one point
of the resulting nonempty set. The graph sending $n$ to
$f_n(\alpha)$ is an internal function with domain $\omega$ and
ordinal values below $\kappa$. Membership of the chosen point in
each event proves that its successive values descend, contrary to
the established well-order theorem for ordinals.

Now, if a nonempty subfamily of the function carrier had no minimal
member, Dependent Choice would produce precisely a descending
sequence of the prohibited kind. Thus every such subfamily has a
minimal representative. Equivalent functions may both be minimal;
the subsequent quotient construction makes the least class unique.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, descending-sequence argument in Theorem 10.20, p.135.
**Statement:** Under a countably complete proper filter, there is no internal omega sequence of ordinal-valued functions descending modulo that filter.
**Proof:** Intersect the actual countable family of comparison events and evaluate at one point of the nonempty intersection.
**Formalization:** The contradictory sequence is an actual graph from omega to the ordinal carrier.
**Axiom note:** No additional Choice is required for this direction. -/
theorem measureFunctionLT_no_descending {U k : V} (hk : IsOrdinal k)
    (hU : IsCountablyCompleteFilterOn U k) :
    ¬ ∃ F : V, IsFunctionFrom F omega (functionSet k k) ∧
      ∀ n, n ∈ˢ (omega : V) →
        MeasureFunctionLT U k (value F (vsucc n)) (value F n) := by
  rintro ⟨F, hF, hdesc⟩
  let H := image (fun n => measureLTSet k (value F (vsucc n)) (value F n)) omega
  have hH : H ⊆ˢ U := by
    intro X hX
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hX
    exact hdesc n hn
  have hcount : AtMostCountable H := by
    exact atMostCountable_image (Or.inr omega_countable) _
  have hi := hU.countable_inter_mem hH hcount
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr (hU.member_ne_empty hi)
  have hai := mem_familyInter.mp ha
  let f := fun n => value (value F n) a
  have hf : IsFunctionFrom (graph omega f) omega k := by
    apply graph_isFunctionFrom
    intro n hn
    exact function_value_mem (mem_functionSet.mp (function_value_mem hF hn)) hai.1
  apply hk.wellOrder.no_descending_sequence
  refine ⟨graph omega f, hf, ?_⟩
  intro n hn
  rw [value_graph_on omega f hn, value_graph_on omega f (vsucc_mem_omega hn)]
  exact (mem_sep.mp (hai.2 _ (mem_image.mpr ⟨n, hn, rfl⟩))).2

/-- **Source:** Jech, Chapter 10, well-foundedness used in Theorem 10.20, p.135.
**Statement:** Strict comparison modulo a countably complete filter is well founded on the actual carrier of functions from the ordinal to itself.
**Proof:** Apply the Chapter 5 Dependent Choice equivalence to the proved absence of a descending sequence.
**Formalization:** The conclusion asserts subset minimality and supplies an actual minimal function when applied to a nonempty internal family.
**Axiom note:** Dependent Choice is an explicit premise. -/
theorem measureFunctionLT_wellFounded (hDC : DependentChoice V) {U k : V}
    (hk : IsOrdinal k) (hU : IsCountablyCompleteFilterOn U k) :
    IsWellFoundedOn (MeasureFunctionLT U k) (functionSet k k) :=
  wellFounded_of_no_descending hDC (measureFunctionLT_no_descending hk hU)

end Jech.Chapter10
