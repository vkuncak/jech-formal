import Jech.Chapter07.FilterCompleteness
import Jech.Chapter03.Projections

/-!
# Indexed intersections and completeness

## Reading the subscripts literally

The book writes countable completeness as closure under
$\bigcap_{n\in\omega}X_n$, and $\kappa$-completeness as closure under
$\bigcap_{\alpha<\gamma}X_\alpha$ for $\gamma<\kappa$.
Our earlier definition speaks instead of a family of members whose size
is suitably bounded. These are equivalent formulations, but the equivalence
deserves a proof: an indexed list may repeat a member, and an arbitrary
small family initially comes without an enumeration.

An internal function graph supplies both its index set and its values.
The intersection of its values consists of the points of the carrier
that belong to every value at an index in its domain. Its union is the
union of its range. Repetitions therefore have no effect on either operation.
The empty indexed intersection is the whole carrier, and the empty indexed
union is empty.

<details class="proof" markdown="1">
<summary>Why the family and indexed formulations agree</summary>

A function on an ordinal has a range no larger than that ordinal: assign
each range value its least preimage. In particular, a sequence on $\omega$
has at most countable range. Family completeness can therefore be applied
to the range of every sequence in the book's formulas.

Conversely, a nonempty at most countable family is the range of an
$\omega$-sequence. Invert an injection into $\omega$ on its image and use
one fixed family member at unused indices. The empty family is handled by
the filter's whole-carrier axiom or the ideal's empty-set axiom.

If a family has cardinality less than a cardinal $\kappa$, its injection
into $\kappa$ makes it well-orderable. Its least cardinal representative
is an ordinal below $\kappa$, and an actual bijection enumerates the family
at that length. Applying the indexed closure law gives family closure.
This also handles the empty family with the empty enumeration.

These arguments use no additional set-theoretic Choice hypothesis. The
cardinal bridge only requires that $\kappa$ be a cardinal; regularity and
uncountability are needed in other completeness results, not in this change
of presentation.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, indexed intersections in (7.7)–(7.8), p.77.
**Definition:** The indexed intersection contains the carrier points belonging to every value at a domain index.
**Rationale:** This expresses the displayed indexed quantifier directly.
**Formalization:** The sequence and its domain are internal sets and graphs. -/
noncomputable def indexedFamilyInter (S f : V) : V :=
  sep S (fun x => ∀ i, i ∈ˢ dom f → x ∈ˢ value f i)

/-- **Source:** Jech, Chapter 7, interpretation of (7.7)–(7.8), p.77.
**Statement:** An indexed intersection equals the relative intersection of the function's range.
**Proof:** Every range member is a value at a domain index, and every such value is in the range.
**Formalization:** The equality includes empty domains and repeated values. -/
theorem indexedFamilyInter_eq {S f : V} (hf : IsFunction f) :
    indexedFamilyInter S f = familyInter S (ran f) := by
  apply ext
  intro x
  constructor
  · intro hx
    have hh := mem_sep.mp hx
    apply mem_familyInter.mpr
    refine ⟨hh.1, ?_⟩
    intro A hA
    obtain ⟨i, hi, he⟩ := surjection_value_surjective
      (show IsFunctionOnto f (dom f) (ran f) from ⟨⟨hf, rfl, Subset.refl _⟩, rfl⟩) hA
    exact he ▸ hh.2 i hi
  · intro hx
    have hh := mem_familyInter.mp hx
    exact mem_sep.mpr ⟨hh.1, fun i hi => hh.2 _ (value_mem_ran hf hi)⟩

/-- **Source:** Jech, Chapter 7, size comparison in (7.7)–(7.8), p.77.
**Statement:** The range of a function on an ordinal injects into that ordinal.
**Proof:** Use the previously constructed least-preimage section.
**Formalization:** No arbitrary choice of preimages is required. -/
theorem ordinal_function_range_cardinalLE {f a B : V}
    (ha : IsOrdinal a) (hf : IsFunctionFrom f a B) : CardinalLE (ran f) a :=
  ProjectsOnto.cardinalLE_of_ordinal ha
    ⟨f, ⟨⟨hf.1, hf.2.1, Subset.refl _⟩, rfl⟩⟩

/-- **Source:** Jech, Chapter 7, enumerating the families in (7.8), p.77.
**Statement:** Every family smaller than a cardinal has an actual bijective enumeration of ordinal length below that cardinal.
**Proof:** Its injection into the cardinal makes it well-orderable; take its least cardinal representative and inverse counting bijection.
**Formalization:** This bridge is choice-free and includes the empty family. -/
theorem small_family_ordinal_enumeration {H k : V} (hk : IsCardinal k)
    (hsmall : CardinalLT H k) :
    ∃ a, a ∈ˢ k ∧ ∃ f, IsBijectionFrom f a H := by
  obtain ⟨g, hg⟩ := hsmall.1
  have hH := (HasOrdinalCardinality.of_ordinal hk.ordinal).of_injection hg
  have he := cardinalOf_equinumerous hH
  have hs : CardinalLT (cardinalOf H hH) k := by
    apply cardinalLT_iff.mpr
    exact ⟨he.symm.cardinalLE.trans hsmall.1,
      fun h => (cardinalLT_iff.mp hsmall).2 (h.trans he.symm.cardinalLE)⟩
  exact ⟨cardinalOf H hH,
    (cardinalLT_iff_mem_of_cardinals (cardinalOf_cardinal hH) hk).mp hs, he.symm⟩

/-- **Source:** Jech, Chapter 7, equation (7.7), p.77.
**Definition:** Every omega-indexed sequence of filter members has its indexed intersection in the filter.
**Rationale:** This is the literal sequence formulation in the source.
**Formalization:** Proper filter axioms are supplied separately in the equivalence theorem. -/
def HasCountableIntersectionClosure (F S : V) : Prop :=
  ∀ f, IsFunctionFrom f omega F → indexedFamilyInter S f ∈ˢ F

/-- **Source:** Jech, Chapter 7, sigma-ideal formula after (7.7), p.77.
**Definition:** Every omega-indexed sequence of ideal members has its union in the ideal.
**Rationale:** This is the dual indexed closure law.
**Formalization:** The union is the internal union of the actual sequence range. -/
def HasCountableUnionClosure (I : V) : Prop :=
  ∀ f, IsFunctionFrom f omega I → sUnion (ran f) ∈ˢ I

/-- **Source:** Jech, Chapter 7, equation (7.8), p.77.
**Definition:** Every sequence of filter members of ordinal length below k has its indexed intersection in the filter.
**Rationale:** This records the source's bound on the index ordinal.
**Formalization:** Cardinalhood of k is a hypothesis of the equivalence theorem. -/
def HasOrdinalIntersectionClosure (F S k : V) : Prop :=
  ∀ a, a ∈ˢ k → ∀ f, IsFunctionFrom f a F → indexedFamilyInter S f ∈ˢ F

/-- **Source:** Jech, Chapter 7, dual completeness after (7.8), p.77.
**Definition:** Every sequence of ideal members of ordinal length below k has its union in the ideal.
**Rationale:** This is the indexed ideal formulation of cardinal completeness.
**Formalization:** Empty sequences remain allowed. -/
def HasOrdinalUnionClosure (I k : V) : Prop :=
  ∀ a, a ∈ˢ k → ∀ f, IsFunctionFrom f a I → sUnion (ran f) ∈ˢ I

/-- **Source:** Jech, Chapter 7, equation (7.7), p.77.
**Statement:** For a proper filter, countable family completeness is equivalent to the displayed omega-sequence law.
**Proof:** Pass to a sequence range in one direction; enumerate every nonempty countable family in the other.
**Formalization:** The empty family uses the whole-carrier axiom; no additional Choice is assumed. -/
theorem countablyCompleteFilter_iff_indexed {F S : V} (hF : IsFilterOn F S) :
    IsCountablyCompleteFilterOn F S ↔ HasCountableIntersectionClosure F S := by
  constructor
  · intro hc f hf
    rw [indexedFamilyInter_eq hf.1]
    exact hc.countable_inter_mem hf.2.2
      (atMostCountable_iff_cardinalLE_omega.mpr
        (ordinal_function_range_cardinalLE ordinal_omega hf))
  · intro hs
    refine ⟨hF, ?_⟩
    intro H hHF hcount
    by_cases he : H = empty
    · rw [he, familyInter_empty]
      exact hF.whole_mem
    · have hne : ∃ A, A ∈ˢ H := by
        apply Classical.byContradiction
        intro hn
        exact he (eq_empty (fun A hA => hn ⟨A, hA⟩))
      obtain ⟨f, hf⟩ := projectsOnto_of_cardinalLE hcount.cardinalLE hne
      have hfin : IsFunctionFrom f omega F :=
        ⟨hf.1.1, hf.1.2.1, Subset.trans hf.1.2.2 hHF⟩
      have h := hs f hfin
      rwa [indexedFamilyInter_eq hf.1.1, hf.2] at h

/-- **Source:** Jech, Chapter 7, sigma-ideal formula following (7.7), p.77.
**Statement:** For a proper ideal, countable family completeness is equivalent to closure under omega-sequence unions.
**Proof:** Use range countability and actual countable enumerations, with the empty union handled by the ideal axiom.
**Formalization:** Both implications use no additional set-theoretic Choice. -/
theorem countablyCompleteIdeal_iff_indexed {I S : V} (hI : IsIdealOn I S) :
    IsCountablyCompleteIdealOn I S ↔ HasCountableUnionClosure I := by
  constructor
  · intro hc f hf
    exact hc.countable_union_mem hf.2.2
      (atMostCountable_iff_cardinalLE_omega.mpr
        (ordinal_function_range_cardinalLE ordinal_omega hf))
  · intro hs
    refine ⟨hI, ?_⟩
    intro H hHI hcount
    by_cases he : H = empty
    · have hu : sUnion H = empty := by
        apply eq_empty
        intro x hx
        obtain ⟨A, hA, _⟩ := mem_sUnion.mp hx
        exact not_mem_empty A (he ▸ hA)
      exact hu.symm ▸ hI.empty_mem
    · have hne : ∃ A, A ∈ˢ H := by
        apply Classical.byContradiction
        intro hn
        exact he (eq_empty (fun A hA => hn ⟨A, hA⟩))
      obtain ⟨f, hf⟩ := projectsOnto_of_cardinalLE hcount.cardinalLE hne
      have hfin : IsFunctionFrom f omega I :=
        ⟨hf.1.1, hf.1.2.1, Subset.trans hf.1.2.2 hHI⟩
      have h := hs f hfin
      rwa [hf.2] at h

private theorem range_small {f a B k : V} (hk : IsCardinal k)
    (ha : a ∈ˢ k) (hf : IsFunctionFrom f a B) : CardinalLT (ran f) k := by
  have hr := ordinal_function_range_cardinalLE (hk.ordinal.mem ha) hf
  apply cardinalLT_iff.mpr
  exact ⟨hr.trans (cardinalLE_of_subset (hk.ordinal.subset_of_mem ha)),
    fun h => hk.not_cardinalLE_smaller ha (h.trans hr)⟩

/-- **Source:** Jech, Chapter 7, equation (7.8), p.77.
**Statement:** For a proper filter and a cardinal k, small-family completeness is equivalent to the source's ordinal-indexed intersection law.
**Proof:** Bound ranges by least-preimage injections; enumerate each small family by its cardinal representative below k.
**Formalization:** Regularity, uncountability and additional Choice are not required for this equivalence. -/
theorem kappaCompleteFilter_iff_indexed {F S k : V} (hF : IsFilterOn F S)
    (hk : IsCardinal k) :
    IsKappaCompleteFilterOn F S k ↔ HasOrdinalIntersectionClosure F S k := by
  constructor
  · intro hc a ha f hf
    rw [indexedFamilyInter_eq hf.1]
    exact hc.small_inter_mem hf.2.2 (range_small hk ha hf)
  · intro hs
    refine ⟨hF, ?_⟩
    intro H hHF hsmall
    obtain ⟨a, ha, f, hf⟩ := small_family_ordinal_enumeration hk hsmall
    have hfin : IsFunctionFrom f a F :=
      ⟨hf.1.1, hf.1.2.1, Subset.trans hf.1.2.2 hHF⟩
    have h := hs a ha f hfin
    rwa [indexedFamilyInter_eq hf.1.1, hf.2.2] at h

/-- **Source:** Jech, Chapter 7, dual completeness after equation (7.8), p.77.
**Statement:** For a proper ideal and a cardinal k, small-family completeness is equivalent to ordinal-indexed union closure below k.
**Proof:** Apply the same range bound and actual cardinal-length enumeration to unions.
**Formalization:** The empty enumeration is included and no additional Choice is assumed. -/
theorem kappaCompleteIdeal_iff_indexed {I S k : V} (hI : IsIdealOn I S)
    (hk : IsCardinal k) :
    IsKappaCompleteIdealOn I S k ↔ HasOrdinalUnionClosure I k := by
  constructor
  · intro hc a ha f hf
    exact hc.small_union_mem hf.2.2 (range_small hk ha hf)
  · intro hs
    refine ⟨hI, ?_⟩
    intro H hHI hsmall
    obtain ⟨a, ha, f, hf⟩ := small_family_ordinal_enumeration hk hsmall
    have hfin : IsFunctionFrom f a I :=
      ⟨hf.1.1, hf.1.2.1, Subset.trans hf.1.2.2 hHI⟩
    have h := hs a ha f hfin
    rwa [hf.2.2] at h

end Jech.Chapter07
