import Jech.Chapter10.MeasurePushforwards
import Jech.Chapter04.MeasureOperations

/-!
# The same pushforward construction in both measure settings

Chapter 4 transported measures along functions while allowing their
domains to be arbitrary sigma-algebras. A target subset was measurable
exactly when its inverse image was measurable in the source. Chapter 10
starts with measures defined on **every** subset of the carrier.
Consequently every target subset has a measurable inverse image, and
the transported measurable family is the entire target power set.

The formulas in the two chapters therefore define the very same
internal graph in this setting. This compatibility matters when
using the earlier measure theory: completeness and other transport
results apply to the Chapter 10 graph itself, with no change in its
domain or its values. The target function still need not be onto.

<details class="proof" markdown="1">
<summary>Proof of compatibility with Chapter 4</summary>

The general transported measurable family is separated from the
target power set, so it is contained in that power set. Conversely,
the inverse image of any target subset is contained in the source
carrier. It therefore belongs to the source power set, which here
is the entire measurable domain. This proves equality of the two
domains. Substituting that equality in the definitions identifies
the two graphs, since each assigns the same inverse-image measure
to every target subset.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, measure transfer, p.44; Chapter 10, induced total measures, pp.128,130.
**Statement:** Transporting the full source power-set domain gives the full target power-set domain.
**Proof:** Every inverse image lies in the source carrier; the reverse domain inclusion is built into Separation.
**Formalization:** This identifies the actual measurable families used by the two chapter interfaces. -/
theorem pushforwardMeasurableSets_power {f S T : V} (hf : IsFunctionFrom f S T) :
    pushforwardMeasurableSets f (power S) T = power T := by
  apply Subset.antisymm sep_subset
  intro B hB
  exact mem_pushforwardMeasurableSets.mpr
    ⟨mem_power.mp hB, mem_power.mpr (preimage_subset hf B)⟩

/-- **Source:** Jech, Chapter 4, pushforward probability, p.44; Chapter 10, formulas for induced measures, pp.128,130.
**Statement:** The Chapter 10 total pushforward graph equals the Chapter 4 pushforward graph when the original measurable domain is the full power set.
**Proof:** Identify their exact domains and then unfold the identical graph-value formulas.
**Formalization:** Equality is of internal graphs, not merely agreement on a smaller family of test sets. -/
theorem measurePushforward_eq_pushforwardMeasure {m f S T : V}
    (hf : IsFunctionFrom f S T) :
    measurePushforward m f T = pushforwardMeasure m (power S) f T := by
  unfold measurePushforward pushforwardMeasure
  rw [pushforwardMeasurableSets_power hf]

end Jech.Chapter10
