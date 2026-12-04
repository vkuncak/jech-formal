import Jech.Chapter10.MeasureFunctionWellFounded

/-!
# The actual quotient well-order

## Equivalence classes are sets of function graphs

The preceding comparison laws now give the well-order mentioned
in Theorem 10.20. Its carrier is the actual quotient

$$({}^{\kappa}\kappa)/{\equiv_U}.$$

Each member is a set of internal function graphs, all equivalent
modulo $U$. The entire quotient is a set, by the power-set
construction of Chapter 1. We compare two classes by comparing
representatives. Congruence of the strict comparison proves that
the answer is independent of those representatives.

The quotient is linearly ordered when $U$ is an ultrafilter.
When $U$ is also countably complete, Dependent Choice upgrades
the preceding descending-sequence argument to a well-order.
In particular, every nonempty set of classes has a least class.
We also retain the representative-level minimality theorem,
which is convenient when constructing the normalizing function.

<details class="proof" markdown="1">
<summary>Proof of the quotient well-order</summary>

Encode equality modulo $U$ by its bounded ordered-pair graph on
the function carrier. The reflexive, symmetric and transitive
laws prove that this is an equivalence relation. Chapter 1 then
identifies equality of its classes with equality modulo $U$.

A comparison between named classes is equivalent to comparison
of their named representatives: witnesses using other
representatives can be replaced using congruence. Irreflexivity,
transitivity and trichotomy therefore pass to the quotient.

For well-foundedness, pull a nonempty family of classes back to
the set of all its representatives. This pullback is nonempty;
take a minimal representative there. Its class is minimal in
the original family, because a smaller class would provide a
smaller representative in the pullback. No choice of one
representative for every class is needed. In a linear order,
minimality is leastness, giving the asserted well-order.

Finally, encoding this comparison by its bounded ordered-pair
graph supplies an internal set relation well-ordering the
internal quotient carrier.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, equivalence relation in Theorem 10.20, p.135.
**Definition:** The actual relation graph encodes equality modulo the filter on the function carrier.
**Rationale:** The quotient construction takes an internal relation, not an ambient Lean quotient.
**Formalization:** Uses bounded Separation from the square of the function set. -/
noncomputable def measureFunctionEquivalence (U k : V) : V :=
  relationGraph (MeasureFunctionEq U k) (functionSet k k)

/-- **Source:** Jech, Chapter 10, the notation for equivalence classes in Theorem 10.20, p.135.
**Definition:** The class of a function is the actual set of carrier functions equivalent to it modulo U.
**Rationale:** This is the object denoted by a bracketed function in the source.
**Formalization:** Reuses Chapter 1's internal equivalence-class construction. -/
noncomputable def measureFunctionClass (U k f : V) : V :=
  equivClass (measureFunctionEquivalence U k) (functionSet k k) f

/-- **Source:** Jech, Chapter 10, quotient carrier in Theorem 10.20, p.135.
**Definition:** The quotient is the actual set of all equivalence classes of carrier functions.
**Rationale:** Provides the carrier of the well-order used to normalize the measure.
**Formalization:** The quotient is separated from the power set of the function carrier. -/
noncomputable def measureFunctionQuotient (U k : V) : V :=
  quotient (measureFunctionEquivalence U k) (functionSet k k)

/-- **Source:** Jech, Chapter 10, induced quotient comparison in Theorem 10.20, p.135.
**Definition:** Two classes are compared when they have representatives in strict comparison modulo U.
**Rationale:** The congruence theorem will prove that this existential definition gives the comparison for any representatives.
**Formalization:** All witnesses are actual functions from kappa to itself. -/
def MeasureClassLT (U k X Y : V) : Prop :=
  ∃ f g, IsFunctionFrom f k k ∧ IsFunctionFrom g k k ∧
    X = measureFunctionClass U k f ∧ Y = measureFunctionClass U k g ∧
    MeasureFunctionLT U k f g

/-- **Source:** Jech, Chapter 10, equivalence assertion in Theorem 10.20, p.135.
**Statement:** The actual equality graph is an equivalence relation on the actual function carrier.
**Proof:** Transfer the proved reflexivity, symmetry and transitivity laws through graph membership.
**Formalization:** Includes the internal relation's product bound. -/
theorem measureFunctionEquivalence_isEquivalence {U k : V} (hU : IsFilterOn U k) :
    IsEquivalenceOn (measureFunctionEquivalence U k) (functionSet k k) := by
  refine ⟨relationGraph_isRelationOn _ _, ?_, ?_, ?_⟩
  · intro f hf
    exact relationHolds_graph.mpr ⟨hf, hf, measureFunctionEq_refl hU f⟩
  · intro f g hf hg hfg
    exact relationHolds_graph.mpr ⟨hg, hf,
      measureFunctionEq_symm (relationHolds_graph.mp hfg).2.2⟩
  · intro f g h hf hg hh hfg hgh
    exact relationHolds_graph.mpr ⟨hf, hh, measureFunctionEq_trans hU
      (relationHolds_graph.mp hfg).2.2 (relationHolds_graph.mp hgh).2.2⟩

/-- **Source:** Jech, Chapter 10, equality of quotient classes in Theorem 10.20, p.135.
**Statement:** Two carrier functions have the same actual class exactly when they are equivalent modulo U.
**Proof:** Apply Chapter 1's class-equality criterion and remove the relation-graph wrapper.
**Formalization:** Equality here is extensional equality of internal sets. -/
theorem measureFunctionClass_eq_iff {U k f g : V} (hU : IsFilterOn U k)
    (hf : IsFunctionFrom f k k) (hg : IsFunctionFrom g k k) :
    measureFunctionClass U k f = measureFunctionClass U k g ↔ MeasureFunctionEq U k f g := by
  have he := equivClass_eq_iff (measureFunctionEquivalence_isEquivalence hU)
    (mem_functionSet.mpr hf) (mem_functionSet.mpr hg)
  exact he.trans ⟨fun h => (relationHolds_graph.mp h).2.2,
    fun h => relationHolds_graph.mpr ⟨mem_functionSet.mpr hf, mem_functionSet.mpr hg, h⟩⟩

/-- **Source:** Jech, Chapter 10, quotient membership in Theorem 10.20, p.135.
**Statement:** A quotient member is the actual class of a function from kappa to itself.
**Proof:** Expand the internal quotient membership law and the function-set membership law.
**Formalization:** This produces a representative only when needed; it does not choose a global representative system. -/
theorem mem_measureFunctionQuotient {U k X : V} :
    X ∈ˢ measureFunctionQuotient U k ↔
      ∃ f, IsFunctionFrom f k k ∧ X = measureFunctionClass U k f := by
  constructor
  · intro h
    obtain ⟨f, hf, he⟩ := mem_quotient.mp h
    exact ⟨f, mem_functionSet.mp hf, he⟩
  · rintro ⟨f, hf, he⟩
    exact mem_quotient.mpr ⟨f, mem_functionSet.mpr hf, he⟩

/-- **Source:** Jech, Chapter 10, well-defined quotient order in Theorem 10.20, p.135.
**Statement:** Comparison of two named classes is exactly comparison of their named representatives.
**Proof:** Replace any witnessing representatives by the named ones using class equality and strict-comparison congruence.
**Formalization:** This is the representative-independence bridge for the actual quotient predicate. -/
theorem measureClassLT_iff {U k f g : V} (hU : IsFilterOn U k)
    (hf : IsFunctionFrom f k k) (hg : IsFunctionFrom g k k) :
    MeasureClassLT U k (measureFunctionClass U k f) (measureFunctionClass U k g) ↔
      MeasureFunctionLT U k f g := by
  constructor
  · rintro ⟨a, b, ha, hb, heA, heB, hab⟩
    exact (measureFunctionLT_congr hU
      (measureFunctionEq_symm ((measureFunctionClass_eq_iff hU hf ha).mp heA))
      (measureFunctionEq_symm ((measureFunctionClass_eq_iff hU hg hb).mp heB))).mp hab
  · intro h
    exact ⟨f, g, hf, hg, rfl, rfl, h⟩

/-- **Source:** Jech, Chapter 10, quotient linear order in Theorem 10.20, p.135.
**Statement:** Strict comparison modulo an ultrafilter linearly orders the actual function quotient.
**Proof:** Transfer irreflexivity, transitivity and the ultrafilter trichotomy through the representative bridge.
**Formalization:** The middle trichotomy alternative is equality of classes, not equality of arbitrary representative graphs. -/
theorem measureClassLT_linear {U k : V} (hk : IsOrdinal k) (hU : IsUltrafilterOn U k) :
    IsLinearOrderOn (MeasureClassLT U k) (measureFunctionQuotient U k) := by
  refine { irrefl := ?_, trans := ?_, trichotomy := ?_ }
  · intro X hX hXX
    obtain ⟨f, hf, rfl⟩ := mem_measureFunctionQuotient.mp hX
    exact measureFunctionLT_irrefl hk hU.toIsFilterOn hf
      ((measureClassLT_iff hU.toIsFilterOn hf hf).mp hXX)
  · intro X Y Z hX hY hZ hXY hYZ
    obtain ⟨f, hf, rfl⟩ := mem_measureFunctionQuotient.mp hX
    obtain ⟨g, hg, rfl⟩ := mem_measureFunctionQuotient.mp hY
    obtain ⟨h, hh, rfl⟩ := mem_measureFunctionQuotient.mp hZ
    exact (measureClassLT_iff hU.toIsFilterOn hf hh).mpr
      (measureFunctionLT_trans hk hU.toIsFilterOn hh
        ((measureClassLT_iff hU.toIsFilterOn hf hg).mp hXY)
        ((measureClassLT_iff hU.toIsFilterOn hg hh).mp hYZ))
  · intro X Y hX hY
    obtain ⟨f, hf, rfl⟩ := mem_measureFunctionQuotient.mp hX
    obtain ⟨g, hg, rfl⟩ := mem_measureFunctionQuotient.mp hY
    rcases measureFunction_trichotomy hk hU hf hg with h | h | h
    · exact Or.inl ((measureClassLT_iff hU.toIsFilterOn hf hg).mpr h)
    · exact Or.inr (Or.inl ((measureFunctionClass_eq_iff hU.toIsFilterOn hf hg).mpr h))
    · exact Or.inr (Or.inr ((measureClassLT_iff hU.toIsFilterOn hg hf).mpr h))

/-- **Source:** Jech, Chapter 10, well-founded quotient in Theorem 10.20, p.135.
**Statement:** Under Dependent Choice, comparison modulo a countably complete filter is well founded on the actual quotient.
**Proof:** Pull a nonempty quotient subfamily back to all representatives and take a minimal representative.
**Formalization:** No choice of a representative for every class is assumed.
**Axiom note:** Dependent Choice is used in the established representative-level minimality theorem. -/
theorem measureClassLT_wellFounded (hDC : DependentChoice V) {U k : V}
    (hk : IsOrdinal k) (hU : IsCountablyCompleteFilterOn U k) :
    IsWellFoundedOn (MeasureClassLT U k) (measureFunctionQuotient U k) := by
  intro H hH hne
  let F := sep (functionSet k k) (fun f => measureFunctionClass U k f ∈ˢ H)
  have hFne : ∃ f, f ∈ˢ F := by
    obtain ⟨X, hX⟩ := hne
    obtain ⟨f, hf, he⟩ := mem_measureFunctionQuotient.mp (hH X hX)
    exact ⟨f, mem_sep.mpr ⟨mem_functionSet.mpr hf, he ▸ hX⟩⟩
  obtain ⟨f, hf, hmin⟩ := measureFunctionLT_wellFounded hDC hk hU F sep_subset hFne
  have hfd := mem_sep.mp hf
  have hff := mem_functionSet.mp hfd.1
  refine ⟨measureFunctionClass U k f, hfd.2, ?_⟩
  intro X hX hXf
  obtain ⟨g, hg, he⟩ := mem_measureFunctionQuotient.mp (hH X hX)
  have hgF : g ∈ˢ F := mem_sep.mpr ⟨mem_functionSet.mpr hg, he ▸ hX⟩
  rw [he] at hXf
  exact hmin g hgF ((measureClassLT_iff hU.toIsFilterOn hg hff).mp hXf)

/-- **Source:** Jech, Chapter 10, quotient well-order in Theorem 10.20, p.135.
**Statement:** Under Dependent Choice, a countably complete ultrafilter gives a well-order of the actual function quotient.
**Proof:** Combine the proved quotient linear order with quotient subset minimality.
**Formalization:** The resulting leastness property applies to every nonempty internal subset of the quotient. -/
theorem measureFunctionQuotient_wellOrder (hDC : DependentChoice V) {U k : V}
    (hk : IsOrdinal k) (hU : IsUltrafilterOn U k) (hc : IsCountablyCompleteFilterOn U k) :
    IsWellOrderOn (MeasureClassLT U k) (measureFunctionQuotient U k) := by
  have hl := measureClassLT_linear hk hU
  refine { toLinearOrderOn := hl, least := ?_ }
  intro H hH hne
  obtain ⟨X, hX⟩ := measureClassLT_wellFounded hDC hk hc H hH hne
  exact ⟨X, (hl.minimal_iff_least hH).mp hX⟩

/-- **Source:** Jech, Chapter 10, set-coded well-order used in Theorem 10.20, p.135.
**Statement:** The bounded ordered-pair graph of quotient comparison is an actual set relation well-ordering the actual quotient.
**Proof:** Apply the established predicate-to-relation graph bridge to the quotient well-order.
**Formalization:** Both the ordered carrier and its relation are internal sets. -/
theorem measureFunctionQuotient_setWellOrder (hDC : DependentChoice V) {U k : V}
    (hk : IsOrdinal k) (hU : IsUltrafilterOn U k) (hc : IsCountablyCompleteFilterOn U k) :
    IsSetWellOrderOn (relationGraph (MeasureClassLT U k) (measureFunctionQuotient U k))
      (measureFunctionQuotient U k) :=
  (measureFunctionQuotient_wellOrder hDC hk hU hc).relationGraph

end Jech.Chapter10
