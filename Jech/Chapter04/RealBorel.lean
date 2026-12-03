import Jech.Chapter04.Borel
import Jech.Chapter04.OrderTopology

/-!
# Borel sets on the constructed real line

The preceding sigma-algebra construction applies directly to the real
carrier built from rational cuts and its interval topology. In this
instance, a **Borel set of reals** is a member of the least sigma-algebra
containing the real open sets. Every closed real set is Borel as well,
since its relative complement is open. The countable intersection of
open sets and the countable union of closed sets give the real
$G_\delta$ and $F_\sigma$ sets described in the source.

Exercise 4.15 now has its literal real-to-real instance: for every
continuous internal function on the real line, the inverse image of
every Borel real set is Borel. Its proof is already available in the
general setting and is specialized here to the constructed objects.

<details class="proof" markdown="1">
<summary>Proof of the real specialization</summary>

The interval construction proves all topology laws on the real carrier.
The generated-sigma-algebra theorem therefore supplies the Borel
sigma-algebra and places every open real set in it. Complement closure
places each closed real set in it. For a continuous real function, apply
the general inverse-image theorem with both source and target equal to
this carrier and topology. The resulting preimage is the existing
set-coded inverse image of its internal function graph.

</details>

The book postpones the transfinite Borel hierarchy to Chapter 11 and
assumes basic Lebesgue measure theory when discussing measurability.
Those are separate obligations in this project. No measure theorem is
inferred merely from the sigma-algebra constructions checked here.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, Definition 4.10, p.41.
**Statement:** The Borel family of the constructed real topology is a sigma-algebra.
**Proof:** Specialize the generated Borel sigma-algebra theorem.
**Formalization:** Both the real carrier and the Borel family are internal sets. -/
theorem real_borel_sigma : IsSigmaAlgebra (borelSets (realTopology : V) realSet) realSet :=
  borel_isSigmaAlgebra realTopology realSet

/-- **Source:** Jech, Chapter 4, Definition 4.10, p.41.
**Statement:** Every open subset of the constructed real line is Borel.
**Proof:** Open sets are generators of the Borel sigma-algebra.
**Formalization:** Uses the proved real topology rather than an assumed real structure. -/
theorem real_open_isBorel {U : V} (hU : U ∈ˢ (realTopology : V)) :
    IsBorel realTopology realSet U := open_isBorel real_topology hU

/-- **Source:** Jech, Chapter 4, Borel sets, pp.41–42.
**Statement:** Every closed real subset is Borel.
**Proof:** Its open complement is Borel and the family is complement-closed.
**Formalization:** Complements are relative to the actual real carrier. -/
theorem real_closed_isBorel {C : V} (hC : IsClosed realTopology realSet C) :
    IsBorel realTopology realSet C := closed_isBorel real_topology hC

/-- **Source:** Jech, Chapter 4, Exercise 4.15, p.45, real-to-real instance.
**Statement:** A continuous real function takes Borel inverse images to Borel real sets.
**Proof:** Apply the general continuous-preimage theorem to the real topology twice.
**Formalization:** The function and its inverse-image operation are internal set-coded objects. -/
theorem real_continuous_borel_preimage {f B : V}
    (hf : IsContinuousFrom f realSet realTopology realSet realTopology)
    (hB : IsBorel realTopology realSet B) :
    IsBorel realTopology realSet (inverseImage f B) :=
  exercise_4_15 real_topology real_topology hf hB

end Jech.Chapter04
