import Jech.Chapter07.UniformGenerators

/-!
# The number of uniform ultrafilters

## The largest possible number already consists of uniform examples

Every ultrafilter on $\kappa$ is a subset of $\mathcal P(\kappa)$.
Consequently there can be at most $2^{2^\kappa}$ ultrafilters. The
independent-family construction attains this bound using uniform ones.

**Theorem 7.6 (Pospíšil).** Assuming AC, every infinite cardinal
$\kappa$ carries exactly $2^{2^\kappa}$ uniform ultrafilters.

<details class="proof" markdown="1">
<summary>Counting the actual family of ultrafilters</summary>

Take an independent family $\mathcal A$ of size $2^\kappa$. For each
$B\subseteq\mathcal A$, the previous result supplies a uniform ultrafilter
extending $G_B$. AC chooses these extensions simultaneously. All choices
are bounded by the actual set of uniform ultrafilters, itself a separated
subset of $\mathcal P(\mathcal P(\kappa))$.

Different prescriptions cannot have the same extension, so the selection
graph gives an injection of $\mathcal P(\mathcal A)$ into the uniform
ultrafilter family. Since $\mathcal A$ is equinumerous with
$\mathcal P(\kappa)$, their power sets are equinumerous as well. This gives
the lower bound $2^{2^\kappa}$. The double-power-set inclusion gives the
upper bound, and Cantor–Bernstein gives an actual bijection.

The same count holds for all ultrafilters: that family contains every
uniform ultrafilter and is bounded by the same double power set. Nothing
in the argument assumes that $\kappa$ is regular. The uses of AC are the
proved extension theorem and the simultaneous choice of extensions.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, Theorem 7.6, pp.75–76.
**Definition:** The uniform-ultrafilter family is the separated collection of uniform ultrafilters in the double power set.
**Rationale:** The cardinality theorem concerns this actual internal set.
**Formalization:** The carrier bounds prevent any class-sized collection from being treated as a set. -/
noncomputable def uniformUltrafilterFamily (k : V) : V :=
  sep (power (power k)) (fun U => IsUniformUltrafilterOn U k)

/-- **Source:** Jech, Chapter 7, the family counted in Theorem 7.6, pp.75–76.
**Statement:** Membership in the counted family is precisely being a uniform ultrafilter.
**Proof:** Proper filter axioms supply the double-power-set bound automatically.
**Formalization:** Both directions concern the same actual carrier. -/
theorem mem_uniformUltrafilterFamily {k U : V} :
    U ∈ˢ uniformUltrafilterFamily k ↔ IsUniformUltrafilterOn U k :=
  ⟨fun h => (mem_sep.mp h).2,fun h => mem_sep.mpr ⟨mem_power.mpr h.subset_power,h⟩⟩

/-- **Source:** Jech, Chapter 7, lower bound in Theorem 7.6, p.76.
**Statement:** The power set of any independent family injects into the uniform-ultrafilter family.
**Proof:** Use bounded AC to select extensions of every prescription and the incompatibility theorem to prove injectivity.
**Formalization:** The selecting and injective maps are actual internal graphs. -/
theorem independent_prescriptions_cardinalLE (hAC : AxiomOfChoice V) {k A : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) (hA : IsIndependentFamily A k) :
    CardinalLE (power A) (uniformUltrafilterFamily k) := by
  obtain ⟨f,hf,hselect⟩ := hAC.select (power A) (uniformUltrafilterFamily k)
    (fun B U => uniformGenerators k A B ⊆ˢ U) (by
      intro B hB
      obtain ⟨U,hU,hext⟩ := uniform_extension_prescribing hAC hk hω hA (mem_power.mp hB)
      exact ⟨U,mem_uniformUltrafilterFamily.mpr hU,hext⟩)
  refine ⟨graph (power A) (value f),graph_isInjectionFrom (fun B hB => function_value_mem hf hB) ?_⟩
  intro B C hB hC he
  have hUB := mem_uniformUltrafilterFamily.mp (function_value_mem hf hB)
  apply uniform_prescription_unique hUB.toIsFilterOn (mem_power.mp hB) (mem_power.mp hC)
    (hselect B hB)
  rw [he]
  exact hselect C hC

/-- **Source:** Jech, Chapter 7, Theorem 7.6 (Pospisil), pp.75–76.
**Statement:** Every infinite cardinal has exactly double-power-set many uniform ultrafilters.
**Proof:** Use the full-size independent family for the lower bound and the double-power-set carrier for the upper bound, then apply Cantor–Bernstein.
**Formalization:** The conclusion is an actual equinumerosity, including an internal witnessing bijection.
**Axiom note:** AC is explicit; no regularity of the cardinal is assumed. -/
theorem pospisil_uniform_ultrafilter_count (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) :
    EquinumerousSets (uniformUltrafilterFamily k) (power (power k)) := by
  obtain ⟨A,hA,hsize⟩ := independent_family_exists hk hω
  exact cantor_bernstein (cardinalLE_of_subset sep_subset)
    (hsize.power.symm.cardinalLE.trans (independent_prescriptions_cardinalLE hAC hk hω hA))

/-- **Source:** Jech, Chapter 7, all-ultrafilter count surrounding Theorem 7.6, p.75.
**Definition:** The ultrafilter family consists of all ultrafilters on the given carrier.
**Rationale:** Uniform ultrafilters already attain its possible upper bound.
**Formalization:** This is a separated subset of the actual double power set. -/
noncomputable def ultrafilterFamily (S : V) : V :=
  sep (power (power S)) (fun U => IsUltrafilterOn U S)

/-- **Source:** Jech, Chapter 7, ultrafilter count following Theorem 7.6, pp.75–76.
**Statement:** The family of all ultrafilters on an infinite cardinal also has double-power-set cardinality.
**Proof:** Place it between the uniform-ultrafilter family and the double power set and apply Cantor–Bernstein.
**Formalization:** The uniform-to-all inclusion retains the actual underlying families. -/
theorem ultrafilter_count (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) :
    EquinumerousSets (ultrafilterFamily k) (power (power k)) := by
  have hsub : uniformUltrafilterFamily k ⊆ˢ ultrafilterFamily k := by
    intro U hU
    have hu := mem_uniformUltrafilterFamily.mp hU
    exact mem_sep.mpr ⟨mem_power.mpr hu.subset_power,hu.toIsUltrafilterOn⟩
  exact cantor_bernstein (cardinalLE_of_subset sep_subset)
    ((pospisil_uniform_ultrafilter_count hAC hk hω).symm.cardinalLE.trans (cardinalLE_of_subset hsub))

end Jech.Chapter07
