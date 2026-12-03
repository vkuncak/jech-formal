import Jech.Chapter07.BooleanPrincipalFilters
import Jech.Chapter05.Zorn

/-!
# Prime ideals and Boolean ultrafilters

## Decisions and maximality

An ideal is **prime** when, for every $x\in B$, either $x$ or
$-x$ belongs to it, as in (7.19). Its dual is an **ultrafilter**.
Equivalently, an ultrafilter is a proper filter deciding every
complementary pair. Properness excludes both alternatives from
holding together.

The maximality characterization proved earlier for set filters
works in every Boolean algebra. An ultrafilter has no larger
proper filter: a newly added element would conflict with its
complement already in the ultrafilter. Conversely, a maximal
proper filter decides every element, because a missing complement
allows the element to be adjoined consistently. By duality, prime
ideals are precisely maximal proper ideals.

<details class="proof" markdown="1">
<summary>Proof of the maximality characterizations</summary>

If a proper extension of an ultrafilter contains $x$ which the
ultrafilter omits, it also contains $-x$ from the original
ultrafilter. Their meet is zero, a contradiction. If a maximal
filter omits $-x$, the proved one-element extension test produces
a proper filter containing it and $x$. Maximality makes this the
original filter, so $x$ was already present.

Complementation reverses neither inclusion between families nor
the equality of their double duals. It therefore transports
maximality between ideals and filters, as well as transporting
their complementary decisions.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}

/-- **Source:** Jech, Chapter 7, Boolean ultrafilters after (7.19), p.81.
**Definition:** A proper Boolean filter deciding every carrier element
against its complement.
**Rationale:** Generalizes the earlier subset decision property.
**Formalization:** The ultrafilter is an actual internal subset of B. -/
structure IsBooleanUltrafilter (hB : IsBooleanAlgebraOn B zero one join meet neg)
    (F : V) : Prop extends IsBooleanFilter hB F where
  decides : ∀ {x : V}, x ∈ˢ B → x ∈ˢ F ∨ neg x ∈ˢ F

/-- **Source:** Jech, Chapter 7, prime ideal (7.19), p.81.
**Definition:** A proper Boolean ideal deciding every element against its complement.
**Rationale:** This is the notion dual to a Boolean ultrafilter.
**Formalization:** Properness and all ideal closure laws are inherited explicitly. -/
structure IsBooleanPrimeIdeal (hB : IsBooleanAlgebraOn B zero one join meet neg)
    (I : V) : Prop extends IsBooleanIdeal hB I where
  decides : ∀ {x : V}, x ∈ˢ B → x ∈ˢ I ∨ neg x ∈ˢ I

/-- **Source:** Jech, Chapter 7, maximal Boolean filters, p.81.
**Definition:** A proper Boolean filter with no proper filter extension having new members.
**Rationale:** Expresses maximality in the internal inclusion order.
**Formalization:** Uses equality of actual subsets of B. -/
def IsMaximalBooleanFilter (hB : IsBooleanAlgebraOn B zero one join meet neg) (F : V) : Prop :=
  IsBooleanFilter hB F ∧ ∀ G, IsBooleanFilter hB G → F ⊆ˢ G → G = F

/-- **Source:** Jech, Chapter 7, maximal Boolean ideals, p.81.
**Definition:** A proper Boolean ideal with no larger proper ideal on the same algebra.
**Rationale:** This is the ideal maximality equivalent to primeness.
**Formalization:** The extension candidates are actual internal carrier subsets. -/
def IsMaximalBooleanIdeal (hB : IsBooleanAlgebraOn B zero one join meet neg) (I : V) : Prop :=
  IsBooleanIdeal hB I ∧ ∀ J, IsBooleanIdeal hB J → I ⊆ˢ J → J = I

variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, exact ultrafilter decisions, p.81.
**Statement:** A carrier element is absent from an ultrafilter exactly
when its complement belongs to the ultrafilter.
**Proof:** Combine the decision property with exclusion of complementary members.
**Formalization:** Retains the carrier condition on the tested element. -/
theorem IsBooleanUltrafilter.not_mem_iff_neg {F x : V}
    (hF : IsBooleanUltrafilter hB F) (hx : x ∈ˢ B) :
    (¬ x ∈ˢ F) ↔ neg x ∈ˢ F :=
  ⟨fun hn => (hF.decides hx).elim (fun h => (hn h).elim) id,
    fun hn hxF => hF.toIsBooleanFilter.neg_not_mem hxF hn⟩

/-- **Source:** Jech, Chapter 7, prime ideals dual to ultrafilters, p.81.
**Statement:** The dual of a Boolean ultrafilter is a prime ideal.
**Proof:** Transfer its decisions using double complementation.
**Formalization:** Reuses the actual Boolean dual-family construction. -/
theorem IsBooleanUltrafilter.dual {F : V} (hF : IsBooleanUltrafilter hB F) :
    IsBooleanPrimeIdeal hB (booleanDual B neg F) := by
  refine ⟨hF.toIsBooleanFilter.dual_ideal, ?_⟩
  intro x hx
  rcases hF.decides hx with h | h
  · exact Or.inr (mem_booleanDual.mpr ⟨hB.neg_closed hx, (hB.neg_neg hx).symm ▸ h⟩)
  · exact Or.inl (mem_booleanDual.mpr ⟨hx, h⟩)

/-- **Source:** Jech, Chapter 7, ultrafilters dual to prime ideals, p.81.
**Statement:** The dual of a prime Boolean ideal is an ultrafilter.
**Proof:** Transfer complementary decisions across the involution.
**Formalization:** Includes the inherited proper-filter properties. -/
theorem IsBooleanPrimeIdeal.dual {I : V} (hI : IsBooleanPrimeIdeal hB I) :
    IsBooleanUltrafilter hB (booleanDual B neg I) := by
  refine ⟨hI.toIsBooleanIdeal.dual_filter, ?_⟩
  intro x hx
  rcases hI.decides hx with h | h
  · exact Or.inr (mem_booleanDual.mpr ⟨hB.neg_closed hx, (hB.neg_neg hx).symm ▸ h⟩)
  · exact Or.inl (mem_booleanDual.mpr ⟨hx, h⟩)

/-- **Source:** Jech, Chapter 7, inclusion under duality, p.81.
**Statement:** Inclusion between families is preserved by Boolean duality.
**Proof:** Preserve the same carrier member and its included complement.
**Formalization:** Works directly with the bounded dual-family definition. -/
theorem booleanDual_mono {F G : V} (hFG : F ⊆ˢ G) :
    booleanDual B neg F ⊆ˢ booleanDual B neg G := by
  intro x hx
  have h := mem_booleanDual.mp hx
  exact mem_booleanDual.mpr ⟨h.1, hFG _ h.2⟩

/-- **Source:** Jech, Chapter 7, maximality characterization before
Theorem 7.10, p.81.
**Statement:** A Boolean filter is an ultrafilter exactly when it is maximal proper.
**Proof:** Complementary decisions forbid new members; an undecided
element can be adjoined consistently by the proved extension test.
**Formalization:** Both implications are proved without AC. -/
theorem booleanUltrafilter_iff_maximal {F : V} :
    IsBooleanUltrafilter hB F ↔ IsMaximalBooleanFilter hB F := by
  classical
  constructor
  · intro hF
    refine ⟨hF.toIsBooleanFilter, fun G hG hFG => Subset.antisymm ?_ hFG⟩
    intro x hx
    apply Classical.byContradiction
    intro hn
    exact hG.neg_not_mem hx (hFG _ ((hF.not_mem_iff_neg (hG.subset x hx)).mp hn))
  · intro hF
    refine ⟨hF.1, ?_⟩
    intro x hx
    by_cases hn : neg x ∈ˢ F
    · exact Or.inr hn
    · have hg := hF.1.adjoin_finiteIntersectionProperty hx hn
      have hinc := generatedBooleanFilter_contains (hB := hB) hg.1
      have he := hF.2 _ (generatedBooleanFilter_isFilter hg)
        (fun y hy => hinc y (mem_binUnion.mpr (Or.inl hy)))
      exact Or.inl (he ▸ hinc x (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))))

/-- **Source:** Jech, Chapter 7, prime ideals are maximal, p.81.
**Statement:** A Boolean ideal is prime exactly when it is maximal proper.
**Proof:** A new member conflicts with its already present complement;
conversely transport maximality to the dual filter and use the filter theorem.
**Formalization:** Double-dual equalities are proved for the actual families. -/
theorem booleanPrimeIdeal_iff_maximal {I : V} :
    IsBooleanPrimeIdeal hB I ↔ IsMaximalBooleanIdeal hB I := by
  classical
  constructor
  · intro hI
    refine ⟨hI.toIsBooleanIdeal, fun J hJ hIJ => Subset.antisymm ?_ hIJ⟩
    intro x hx
    apply Classical.byContradiction
    intro hn
    rcases hI.decides (hJ.subset x hx) with hi | hi
    · exact hn hi
    · exact hJ.neg_not_mem hx (hIJ _ hi)
  · intro hI
    have hm : IsMaximalBooleanFilter hB (booleanDual B neg I) := by
      refine ⟨hI.1.dual_filter, ?_⟩
      intro G hG hIG
      have hsub : I ⊆ˢ booleanDual B neg G := by
        have h := booleanDual_mono (B := B) (neg := neg) hIG
        rw [booleanDual_involution hB hI.1.subset] at h
        exact h
      have he := hI.2 _ hG.dual_ideal hsub
      have hd := congrArg (booleanDual B neg) he
      rw [booleanDual_involution hB hG.subset] at hd
      exact hd
    have hp := (booleanUltrafilter_iff_maximal.mpr hm).dual
    rwa [booleanDual_involution hB hI.1.subset] at hp

/-- **Source:** Jech, Chapter 7, Stone representation join test, p.81.
**Statement:** A join belongs to an ultrafilter exactly when at least
one operand belongs to it.
**Proof:** If both are absent, both complements belong, making the
complement of the join belong and contradicting properness.
**Formalization:** The reverse implication follows from upward closure. -/
theorem IsBooleanUltrafilter.join_mem_iff {F x y : V}
    (hF : IsBooleanUltrafilter hB F) (hx : x ∈ˢ B) (hy : y ∈ˢ B) :
    join x y ∈ˢ F ↔ x ∈ˢ F ∨ y ∈ˢ F := by
  classical
  constructor
  · intro hj
    by_cases hxf : x ∈ˢ F
    · exact Or.inl hxf
    by_cases hyf : y ∈ˢ F
    · exact Or.inr hyf
    have hn : neg (join x y) ∈ˢ F := by
      rw [hB.neg_join hx hy]
      exact hF.meet_mem ((hF.not_mem_iff_neg hx).mp hxf) ((hF.not_mem_iff_neg hy).mp hyf)
    exact (hF.toIsBooleanFilter.neg_not_mem hj hn).elim
  · intro h
    exact h.elim (fun h => hF.upwards h (hB.join_closed hx hy) (hB.le_join_left hx hy))
      (fun h => hF.upwards h (hB.join_closed hx hy) (hB.le_join_right hx hy))

/-!
## The Prime Ideal Theorem

**Theorem 7.10.** Assuming the Axiom of Choice, every ideal on a
Boolean algebra is contained in a prime ideal. Equivalently,
every proper Boolean filter is contained in an ultrafilter.

The proof applies Zorn's lemma to the set of proper filter
extensions of a given filter. The family is nonempty, and a
nonempty chain has its union as an upper bound. Its maximal
element is an ultrafilter by the characterization just proved.
Duality gives the ideal formulation.

The source notes that the Prime Ideal Theorem is weaker than full
Choice in a suitable foundational setting and is not provable
without an additional principle in general. Here the established
Chapter 5 AC-to-Zorn theorem is the stated premise of this proof.
Those metatheoretic comparisons are not being assumed as new
axioms or claimed as formalized independence proofs.

<details class="proof" markdown="1">
<summary>Proof of Theorem 7.10</summary>

Separate from $\mathcal P(B)$ the proper filters extending the
given filter. Order them by strict inclusion. The initial filter
is a member. For any nonempty chain, its union is a proper filter
by the checked chain-union theorem, and contains the initial
filter. Zorn supplies a maximal extension. Any larger proper
filter would still belong to the same partial order, so it is
maximal among all proper filters and therefore an ultrafilter.

To extend an ideal $I$, first extend its dual filter to an
ultrafilter $U$, then dualize $U$. The result is prime and contains
$I$, by monotonicity and the double-dual identity.

</details>
-/

/-- **Source:** Jech, Chapter 7, filter form of Theorem 7.10, p.81.
**Statement:** Every proper Boolean filter has an ultrafilter extension under AC.
**Proof:** Apply the proved Zorn theorem to the actual set of filter
extensions and use the verified chain-union and maximality results.
**Formalization:** The partial order is a separated subset of power B.
**Axiom note:** AC is explicit and used through the established Zorn theorem. -/
theorem boolean_ultrafilter_extension (hAC : AxiomOfChoice V)
    {F : V} (hF : IsBooleanFilter hB F) :
    ∃ U, IsBooleanUltrafilter hB U ∧ F ⊆ˢ U := by
  classical
  let P := sep (power B) (fun G => IsBooleanFilter hB G ∧ F ⊆ˢ G)
  let r := fun A C : V => A ⊆ˢ C ∧ A ≠ C
  have hr : IsStrictOrderOn r P := by
    refine ⟨fun _ h => h.2 rfl, ?_⟩
    intro A C D _ _ _ hAC hCD
    refine ⟨Subset.trans hAC.1 hCD.1, ?_⟩
    intro he
    exact hAC.2 (Subset.antisymm hAC.1 (he.symm ▸ hCD.1))
  have hFP : F ∈ˢ P := mem_sep.mpr ⟨mem_power.mpr hF.subset, hF, Subset.refl F⟩
  have hchains : HasChainUpperBounds r P := by
    intro C hC
    have hcF : ∀ G, G ∈ˢ C → IsBooleanFilter hB G :=
      fun G hG => (mem_sep.mp (hC.1 G hG)).2.1
    have hcchain : ∀ A, A ∈ˢ C → ∀ D, D ∈ˢ C → A ⊆ˢ D ∨ D ⊆ˢ A := by
      intro A hA D hD
      rcases hC.2.2.trichotomy hA hD with h | he | h
      · exact Or.inl h.1
      · exact Or.inl (he ▸ Subset.refl A)
      · exact Or.inr h.1
    have hu := booleanFilter_chain_union hC.2.1 hcF hcchain
    have hFU : F ⊆ˢ sUnion C := by
      obtain ⟨G, hG⟩ := hC.2.1
      exact fun x hx => mem_sUnion.mpr
        ⟨G, hG, (mem_sep.mp (hC.1 G hG)).2.2 x hx⟩
    refine ⟨sUnion C, mem_sep.mpr ⟨mem_power.mpr hu.subset, hu, hFU⟩, ?_⟩
    intro G hG
    by_cases he : G = sUnion C
    · exact Or.inl he
    · exact Or.inr ⟨fun x hx => mem_sUnion.mpr ⟨G, hG, hx⟩, he⟩
  obtain ⟨U, hUP, hmax⟩ := zorn hAC hr ⟨F, hFP⟩ hchains
  have hu := (mem_sep.mp hUP).2
  refine ⟨U, booleanUltrafilter_iff_maximal.mpr ⟨hu.1, ?_⟩, hu.2⟩
  intro G hG hUG
  apply Classical.byContradiction
  intro hne
  exact hmax G (mem_sep.mpr ⟨mem_power.mpr hG.subset, hG,
    Subset.trans hu.2 hUG⟩) ⟨hUG, Ne.symm hne⟩

/-- **Source:** Jech, Chapter 7, Theorem 7.10, p.81.
**Statement:** Every proper Boolean ideal extends to a prime ideal under AC.
**Proof:** Extend its dual filter and dualize the resulting ultrafilter.
**Formalization:** Gives an actual prime ideal containing the supplied ideal.
**Axiom note:** AC is the explicit premise of the filter extension theorem. -/
theorem prime_ideal_theorem (hAC : AxiomOfChoice V) {I : V}
    (hI : IsBooleanIdeal hB I) : ∃ J, IsBooleanPrimeIdeal hB J ∧ I ⊆ˢ J := by
  obtain ⟨U, hU, hinc⟩ := boolean_ultrafilter_extension hAC hI.dual_filter
  refine ⟨booleanDual B neg U, hU.dual, ?_⟩
  have h := booleanDual_mono (B := B) (neg := neg) hinc
  rwa [booleanDual_involution hB hI.subset] at h

/-- **Source:** Jech, Chapter 7, positive elements and ultrafilters in
the proof of Theorem 7.11, p.81.
**Statement:** Every nonzero carrier element belongs to an ultrafilter under AC.
**Proof:** Extend its proper principal filter.
**Formalization:** The nonzero boundary is explicit and necessary. -/
theorem boolean_ultrafilter_contains (hAC : AxiomOfChoice V)
    {a : V} (ha : a ∈ˢ B) (hne : a ≠ zero) :
    ∃ U, IsBooleanUltrafilter hB U ∧ a ∈ˢ U := by
  obtain ⟨U, hU, hinc⟩ := boolean_ultrafilter_extension hAC
    (booleanPrincipalFilter_isFilter hB ha hne)
  exact ⟨U, hU, hinc a (mem_sep.mpr ⟨ha, hB.le_refl ha⟩)⟩

/-- **Source:** Jech, Chapter 7, separating elements in Theorem 7.11, p.81.
**Statement:** If x is not below y, an ultrafilter contains x and omits y.
**Proof:** Extend the principal filter of the nonzero difference x minus y;
upward closure includes x and the complement of y.
**Formalization:** Supplies the exact separation needed for Stone injectivity.
**Axiom note:** AC enters through the explicit ultrafilter extension theorem. -/
theorem boolean_ultrafilter_separates_order (hAC : AxiomOfChoice V)
    {x y : V} (hx : x ∈ˢ B) (hy : y ∈ˢ B)
    (hnot : ¬ BooleanLE zero meet neg x y) :
    ∃ U, IsBooleanUltrafilter hB U ∧ x ∈ˢ U ∧ ¬ y ∈ˢ U := by
  obtain ⟨U, hU, hd⟩ := boolean_ultrafilter_contains hAC (hB.difference_closed hx hy) hnot
  refine ⟨U, hU, hU.upwards hd hx (hB.difference_le hx hy), ?_⟩
  intro hyU
  exact hU.toIsBooleanFilter.neg_not_mem hyU
    (hU.upwards hd (hB.neg_closed hy) (hB.meet_le_right hx (hB.neg_closed hy)))

end Jech.Chapter07
