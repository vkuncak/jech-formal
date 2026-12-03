import Jech.Chapter07.GeneratedFilters
import Jech.Chapter05.Zorn

/-!
# Making every subset decision

## Ultrafilters and maximality

**Definition 7.3.** An **ultrafilter** is a filter that decides
every subset of its carrier: for each $A\subseteq S$, either $A$
or its complement $S\setminus A$ belongs to the filter.

Both alternatives cannot occur. Their intersection is empty,
whereas the intersection of two filter members must remain a
filter member. Thus an ultrafilter makes exactly one of the two
choices for every subset. The corresponding dual ideal is prime:
it too contains exactly one member of each complementary pair.
For an ultrafilter $U$, this dual ideal is simply
$\mathcal P(S)\setminus U$.

**Lemma 7.4.** A filter is an ultrafilter if and only if no strictly
larger proper filter on the same carrier extends it.

This equivalence explains why a decision principle can be obtained
from a maximality principle. Before every decision is made, there
is a consistent way to add another requirement.

<details class="proof" markdown="1">
<summary>Proof of the maximality characterization</summary>

Suppose an ultrafilter $U$ is contained in a proper filter $F$.
If $A\in F$ but $A\notin U$, the decision property places
$S\setminus A$ in $U$, and therefore in $F$. This contradicts
properness, so the extension has no new members.

Conversely, suppose $S\setminus Y$ does not belong to a filter
$F$. The family $F\cup\{Y\}$ has the finite intersection property.
Indeed, intersect the finitely many old requirements first,
obtaining some $B\in F$. If $B\cap Y$ were empty, then
$B\subseteq S\setminus Y$, which would put the complement in
$F$. Thus adjoining $Y$ generates a proper filter. If $F$ was
maximal, this generated filter equals $F$, so $Y$ already belongs
to $F$. Every complementary pair is therefore decided.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, Definition 7.3 and equation (7.3), p.74.
**Definition:** A proper filter is an ultrafilter when it decides every
carrier subset against its relative complement.
**Rationale:** Every subset receives a coherent large-or-small decision.
**Formalization:** Both the ultrafilter and its carrier are actual sets. -/
structure IsUltrafilterOn (U S : V) : Prop extends IsFilterOn U S where
  decides : ∀ {A : V}, A ⊆ˢ S → A ∈ˢ U ∨ diff S A ∈ˢ U

/-- **Source:** Jech, Chapter 7, prime ideals after Definition 7.3, p.74.
**Definition:** A prime ideal decides every carrier subset against its complement.
**Rationale:** This is the ideal notion dual to an ultrafilter.
**Formalization:** Properness remains part of the inherited ideal structure. -/
structure IsPrimeIdealOn (I S : V) : Prop extends IsIdealOn I S where
  decides : ∀ {A : V}, A ⊆ˢ S → A ∈ˢ I ∨ diff S A ∈ˢ I

/-- **Source:** Jech, Chapter 7, maximal filters before Lemma 7.4, p.74.
**Definition:** A maximal proper filter has no proper filter extension with new members.
**Rationale:** This expresses maximality in the inclusion order.
**Formalization:** Equality of internal set families expresses absence of a strict extension. -/
def IsMaximalFilterOn (F S : V) : Prop :=
  IsFilterOn F S ∧ ∀ G, IsFilterOn G S → F ⊆ˢ G → G = F

/-- **Source:** Jech, Chapter 7, incompatible complementary requirements, p.74.
**Statement:** A filter cannot contain both a set and its relative complement.
**Proof:** Their intersection is empty and would belong to the filter.
**Formalization:** The statement does not require an ultrafilter. -/
theorem IsFilterOn.complement_not_mem {F S A : V} (hF : IsFilterOn F S)
    (hA : A ∈ˢ F) : ¬ diff S A ∈ˢ F := by
  intro hd
  have he : inter A (diff S A) = empty :=
    eq_empty (fun x hx => (mem_diff.mp (mem_inter.mp hx).2).2 (mem_inter.mp hx).1)
  exact hF.empty_not_mem (he ▸ hF.inter_mem hA hd)

/-- **Source:** Jech, Chapter 7, exact ultrafilter decisions, p.74.
**Statement:** A carrier subset is absent from an ultrafilter exactly when its complement is present.
**Proof:** Combine the decision axiom with incompatibility of complementary members.
**Formalization:** The carrier subset premise is retained. -/
theorem IsUltrafilterOn.not_mem_iff_complement {U S A : V}
    (hU : IsUltrafilterOn U S) (hAS : A ⊆ˢ S) :
    (¬ A ∈ˢ U) ↔ diff S A ∈ˢ U := by
  constructor
  · intro hn
    exact (hU.decides hAS).elim (fun h => (hn h).elim) id
  · intro hc ha
    exact hU.toIsFilterOn.complement_not_mem ha hc

/-- **Source:** Jech, Chapter 7, the dual prime ideal, p.74.
**Statement:** The dual of an ultrafilter is a prime ideal.
**Proof:** Transfer complementary decisions across double complementation.
**Formalization:** Uses the previously proved proper filter–ideal duality. -/
theorem IsUltrafilterOn.dual {U S : V} (hU : IsUltrafilterOn U S) :
    IsPrimeIdealOn (dualFamily S U) S := by
  refine ⟨hU.toIsFilterOn.dual, ?_⟩
  intro A hAS
  rcases hU.decides hAS with ha | hd
  · exact Or.inr (mem_dualFamily.mpr
      ⟨sep_subset, (relativeComplement_involution hAS).symm ▸ ha⟩)
  · exact Or.inl (mem_dualFamily.mpr ⟨hAS, hd⟩)

/-- **Source:** Jech, Chapter 7, the dual ultrafilter, p.74.
**Statement:** The dual of a prime ideal is an ultrafilter.
**Proof:** Transfer complementary decisions across double complementation.
**Formalization:** This establishes the converse duality as well. -/
theorem IsPrimeIdealOn.dual {I S : V} (hI : IsPrimeIdealOn I S) :
    IsUltrafilterOn (dualFamily S I) S := by
  refine ⟨hI.toIsIdealOn.dual, ?_⟩
  intro A hAS
  rcases hI.decides hAS with ha | hd
  · exact Or.inr (mem_dualFamily.mpr
      ⟨sep_subset, (relativeComplement_involution hAS).symm ▸ ha⟩)
  · exact Or.inl (mem_dualFamily.mpr ⟨hAS, hd⟩)

/-- **Source:** Jech, Chapter 7, complement-family description after Definition 7.3, p.74.
**Statement:** The ideal dual to U consists exactly of the carrier subsets outside U.
**Proof:** Complement membership is equivalent to original nonmembership.
**Formalization:** Distinguishes the complement of a family from complements of its members. -/
theorem IsUltrafilterOn.dual_eq_difference {U S : V} (hU : IsUltrafilterOn U S) :
    dualFamily S U = diff (power S) U := by
  apply ext
  intro A
  rw [mem_dualFamily, mem_diff, mem_power_iff_subset]
  exact ⟨fun h => ⟨h.1, (hU.not_mem_iff_complement h.1).mpr h.2⟩,
    fun h => ⟨h.1, (hU.not_mem_iff_complement h.1).mp h.2⟩⟩

/-- **Source:** Jech, Chapter 7, extension step in Lemma 7.4, p.74.
**Statement:** If the complement of Y is absent from a filter, adjoining Y is finitely consistent.
**Proof:** An empty finite intersection would force an old filter member into the complement.
**Formalization:** Separating the old requirements handles all finite subfamilies uniformly. -/
theorem IsFilterOn.adjoin_finiteIntersectionProperty {F S Y : V}
    (hF : IsFilterOn F S) (hYS : Y ⊆ˢ S) (hn : ¬ diff S Y ∈ˢ F) :
    HasFiniteIntersectionProperty (binUnion F (sing Y)) S := by
  refine ⟨?_, ?_⟩
  · intro A hA
    rcases mem_binUnion.mp hA with h | h
    · exact hF.subset_power A h
    · exact (mem_sing.mp h).symm ▸ mem_power.mpr hYS
  · intro H hf hH he
    let K := sep H (fun A => A ∈ˢ F)
    have hK : K ⊆ˢ F := fun A hA => (mem_sep.mp hA).2
    have hi := hF.finite_familyInter (finiteSet_subset hf (sep_subset (a := H))) hK
    apply hn
    apply hF.upwards hi sep_subset
    intro x hx
    have hh := mem_familyInter.mp hx
    refine mem_diff.mpr ⟨hh.1, ?_⟩
    intro hxY
    have hxH : x ∈ˢ familyInter S H := by
      refine mem_familyInter.mpr ⟨hh.1, ?_⟩
      intro A hA
      rcases mem_binUnion.mp (hH A hA) with hAF | hAY
      · exact hh.2 A (mem_sep.mpr ⟨hA, hAF⟩)
      · exact (mem_sing.mp hAY).symm ▸ hxY
    exact not_mem_empty x (he ▸ hxH)

/-- **Source:** Jech, Chapter 7, Lemma 7.4, p.74.
**Statement:** A filter is an ultrafilter exactly when it is maximal among proper filters.
**Proof:** An ultrafilter forbids new members; an undecided requirement can be adjoined consistently.
**Formalization:** Both implications are proved without AC. -/
theorem ultrafilter_iff_maximal {F S : V} :
    IsUltrafilterOn F S ↔ IsMaximalFilterOn F S := by
  classical
  constructor
  · intro hF
    refine ⟨hF.toIsFilterOn, fun G hG hFG => Subset.antisymm ?_ hFG⟩
    intro A hA
    apply Classical.byContradiction
    intro hn
    exact hG.complement_not_mem hA
      (hFG _ ((hF.not_mem_iff_complement (hG.mem_subset hA)).mp hn))
  · intro hF
    refine ⟨hF.1, ?_⟩
    intro Y hYS
    by_cases hc : diff S Y ∈ˢ F
    · exact Or.inr hc
    · have hg := hF.1.adjoin_finiteIntersectionProperty hYS hc
      have hinc := generatedFilter_contains hg.1
      have he := hF.2 _ (generatedFilter_isFilter hg)
        (fun A hA => hinc A (mem_binUnion.mpr (Or.inl hA)))
      exact Or.inl (he ▸ hinc Y (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))))

/-!
## Extending a filter to an ultrafilter

**Theorem 7.5 (Tarski).** Every filter on a set extends to an
ultrafilter, assuming the Axiom of Choice.

The family of all filters on $S$ extending a fixed filter is a
set: it is a subfamily of $\mathcal P(\mathcal P(S))$. This gives
a legitimate internal partial order to which Zorn's lemma applies.
The theorem asserts existence of an actual set of subsets, not
merely a procedure for making finitely many decisions.

<details class="proof" markdown="1">
<summary>Proof of the ultrafilter extension theorem</summary>

Order all proper filter extensions of the given filter by
inclusion. The original filter shows that this order is nonempty.
A nonempty chain has its union as an upper bound, by Lemma 7.2(ii);
the union still contains the starting filter. Zorn's lemma yields
a maximal extension. Any further proper filter extension would
remain in the same partial order, so maximality here is full
filter maximality. Lemma 7.4 therefore makes the extension an
ultrafilter.

Choice is used through Zorn's lemma. The preceding finite
consistency construction and maximality characterization required
no Choice premise. Later independence results concern whether
such existence principles follow from weaker foundational axioms;
no such independence assertion is assumed in this construction.

</details>
-/

/-- **Source:** Jech, Chapter 7, Theorem 7.5 (Tarski), p.75.
**Statement:** Assuming AC, every proper filter extends to an ultrafilter on the same carrier.
**Proof:** Apply Zorn to the actual set of filter extensions, using chain unions.
**Formalization:** The extension family is bounded by the double power set.
**Axiom note:** AC is explicit and used only by the proved Zorn theorem. -/
theorem ultrafilter_extension {F S : V} (hAC : AxiomOfChoice V)
    (hF : IsFilterOn F S) : ∃ U, IsUltrafilterOn U S ∧ F ⊆ˢ U := by
  classical
  let P := sep (power (power S)) (fun G => IsFilterOn G S ∧ F ⊆ˢ G)
  let r := fun A B : V => A ⊆ˢ B ∧ A ≠ B
  have hr : IsStrictOrderOn r P := by
    refine ⟨fun _ h => h.2 rfl, ?_⟩
    intro A B C _ _ _ hAB hBC
    refine ⟨Subset.trans hAB.1 hBC.1, ?_⟩
    intro he
    exact hAB.2 (Subset.antisymm hAB.1 (he.symm ▸ hBC.1))
  have hFP : F ∈ˢ P := mem_sep.mpr
    ⟨mem_power.mpr hF.subset_power, hF, Subset.refl F⟩
  have hchains : HasChainUpperBounds r P := by
    intro C hC
    have hcF : ∀ G, G ∈ˢ C → IsFilterOn G S :=
      fun G hG => (mem_sep.mp (hC.1 G hG)).2.1
    have hcchain : ∀ A, A ∈ˢ C → ∀ B, B ∈ˢ C → A ⊆ˢ B ∨ B ⊆ˢ A := by
      intro A hA B hB
      rcases hC.2.2.trichotomy hA hB with h | he | h
      · exact Or.inl h.1
      · exact Or.inl (he ▸ Subset.refl A)
      · exact Or.inr h.1
    have hu := chain_union_isFilter hC.2.1 hcF hcchain
    have hFU : F ⊆ˢ sUnion C := by
      obtain ⟨G, hG⟩ := hC.2.1
      exact fun A hA => mem_sUnion.mpr
        ⟨G, hG, (mem_sep.mp (hC.1 G hG)).2.2 A hA⟩
    refine ⟨sUnion C, mem_sep.mpr ⟨mem_power.mpr hu.subset_power, hu, hFU⟩, ?_⟩
    intro G hG
    by_cases he : G = sUnion C
    · exact Or.inl he
    · exact Or.inr ⟨fun A hA => mem_sUnion.mpr ⟨G, hG, hA⟩, he⟩
  obtain ⟨U, hUP, hmax⟩ := zorn hAC hr ⟨F, hFP⟩ hchains
  have hu := (mem_sep.mp hUP).2
  refine ⟨U, ultrafilter_iff_maximal.mpr ⟨hu.1, ?_⟩, hu.2⟩
  intro G hG hUG
  apply Classical.byContradiction
  intro hne
  exact hmax G (mem_sep.mpr ⟨mem_power.mpr hG.subset_power, hG,
    Subset.trans hu.2 hUG⟩) ⟨hUG, Ne.symm hne⟩

/-- **Source:** Jech, Chapter 7, Lemma 7.2(iii) combined with Theorem 7.5, pp.74–75.
**Statement:** Under AC, every finitely consistent family of carrier subsets extends to an ultrafilter.
**Proof:** Generate its least filter, then use the extension theorem.
**Formalization:** The supplied generators are retained as actual members. -/
theorem ultrafilter_of_finiteIntersectionProperty {G S : V} (hAC : AxiomOfChoice V)
    (hG : HasFiniteIntersectionProperty G S) :
    ∃ U, IsUltrafilterOn U S ∧ G ⊆ˢ U := by
  obtain ⟨U, hU, hi⟩ := ultrafilter_extension hAC (generatedFilter_isFilter hG)
  exact ⟨U, hU, Subset.trans (generatedFilter_contains hG.1) hi⟩

/-!
## Exercise 7.3: deciding a union

**Statement.** If $U$ is an ultrafilter on $S$, and $A,B\subseteq S$,
show that $A\cup B\in U$ if and only if $A\in U$ or $B\in U$.

This is the finite-union counterpart of the complementary-pair
decision property. A merely proper filter need not have it.

<details class="proof" markdown="1">
<summary>Solution</summary>

If either set belongs to $U$, upward closure puts their union in
$U$. If neither belongs, both complements do. Their intersection,
which is the complement of the union, belongs to $U$ as well.
The union itself therefore cannot belong to $U$.

</details>
-/

/-- **Source:** Jech, Chapter 7, Exercise 7.3, p.86.
**Statement:** A binary union belongs to an ultrafilter exactly when one of its two subsets does.
**Proof:** Use upward closure in one direction and complementary decisions in the other.
**Formalization:** Both operands are explicitly subsets of the carrier. -/
theorem exercise_7_3 {U S A B : V} (hU : IsUltrafilterOn U S)
    (hAS : A ⊆ˢ S) (hBS : B ⊆ˢ S) :
    binUnion A B ∈ˢ U ↔ A ∈ˢ U ∨ B ∈ˢ U := by
  classical
  have hsub : binUnion A B ⊆ˢ S := fun x hx =>
    (mem_binUnion.mp hx).elim (hAS x) (hBS x)
  constructor
  · intro hAB
    by_cases ha : A ∈ˢ U
    · exact Or.inl ha
    · by_cases hb : B ∈ˢ U
      · exact Or.inr hb
      · have hc := hU.inter_mem ((hU.not_mem_iff_complement hAS).mp ha)
          ((hU.not_mem_iff_complement hBS).mp hb)
        rw [← relativeComplement_binUnion] at hc
        exact (hU.toIsFilterOn.complement_not_mem hAB hc).elim
  · intro h
    rcases h with ha | hb
    · exact hU.upwards ha hsub (fun x hx => mem_binUnion.mpr (Or.inl hx))
    · exact hU.upwards hb hsub (fun x hx => mem_binUnion.mpr (Or.inr hx))

end Jech.Chapter07
