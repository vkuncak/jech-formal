import Jech.Chapter07.BooleanSums

/-!
# Generating Boolean filters

## Consistent finite products determine a proper filter

The source observes on page 80 that Lemma 7.2 applies to Boolean
algebras as well as to families of subsets. Here intersections
are replaced by meets and nonempty sets by nonzero elements.
A family $G\subseteq B$ has the **finite intersection property**
when every finite subfamily has a nonzero product. The empty
product is one, so the empty family is consistent in every
nontrivial Boolean algebra.

The generated filter consists of the elements above a finite
product of members of $G$. It contains $G$ and is contained in
every filter containing $G$. Finite consistency says exactly that
zero does not enter this construction. Thus it is a proper filter.

Filters also have the same intersection and chain-union properties
as before. These statements concern actual internal families of
carrier subsets; the family of all filter extensions is bounded
by the power set of $B$. They will justify the application of
Zorn's lemma in the Prime Ideal Theorem.

<details class="proof" markdown="1">
<summary>Proof of the generated-filter and family constructions</summary>

One lies above the empty product. A member of $G$ lies above the
product of its singleton. If two elements lie above products of
finite families $H$ and $K$, their meet lies above the product of
$H\cup K$, by the finite product rule. Upward closure retains
the same finite witness. If zero belonged to the construction,
the witnessing finite product would lie below zero and hence
equal zero, contradicting consistency.

Any filter containing $G$ contains every witnessing finite
product and all elements above it. This proves leastness and
also the description as the intersection of all filter extensions.
For a nonempty intersection of filters, each axiom holds in every
filter. For a nonempty chain union, two members occur together
in the larger of their two witnessing stages, where meet closure
applies. Properness is inherited from the stage containing a
proposed member.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, Boolean finite intersection property, p.80.
**Definition:** Every finite subfamily of the carrier family has nonzero product.
**Rationale:** Expresses consistency of finitely many Boolean requirements.
**Formalization:** Finite products are the previously verified values on internal finite sets. -/
def HasBooleanFiniteIntersectionProperty
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (G : V) : Prop :=
  G ⊆ˢ B ∧ ∀ H, FiniteSet H → H ⊆ˢ G → booleanProduct hB H ≠ zero

/-- **Source:** Jech, Chapter 7, Boolean version of Lemma 7.2(iii), p.80.
**Definition:** The generated family consists of carrier elements above
the product of a finite subfamily of the generators.
**Rationale:** Closes requirements under finite meets and upward enlargement.
**Formalization:** Separation from B gives the actual internal generated family. -/
noncomputable def generatedBooleanFilter
    (hB : IsBooleanAlgebraOn B zero one join meet neg) (G : V) : V :=
  sep B (fun x => ∃ H, FiniteSet H ∧ H ⊆ˢ G ∧
    BooleanLE zero meet neg (booleanProduct hB H) x)

/-- **Source:** Jech, Chapter 7, membership in the generated Boolean filter, p.80.
**Statement:** Membership is precisely carrier membership together with a finite-product witness.
**Proof:** Unpack bounded Separation.
**Formalization:** The identity itself requires no consistency hypothesis. -/
theorem mem_generatedBooleanFilter {G x : V} :
    x ∈ˢ generatedBooleanFilter hB G ↔ x ∈ˢ B ∧
      ∃ H, FiniteSet H ∧ H ⊆ˢ G ∧ BooleanLE zero meet neg (booleanProduct hB H) x := mem_sep

/-- **Source:** Jech, Chapter 7, filters satisfy finite consistency, p.80.
**Statement:** Every proper Boolean filter has the finite intersection property.
**Proof:** Every finite product belongs to the filter, which excludes zero.
**Formalization:** Uses the actual finite-family closure theorem. -/
theorem IsBooleanFilter.finiteIntersectionProperty {F : V} (hF : IsBooleanFilter hB F) :
    HasBooleanFiniteIntersectionProperty hB F := by
  refine ⟨hF.subset, ?_⟩
  intro H hf hH he
  exact hF.zero_not_mem (he ▸ hF.finite_inf_mem hf hH
    (finite_boolean_values hB hf (Subset.trans hH hF.subset)).2)

/-- **Source:** Jech, Chapter 7, generators belong to their Boolean filter, p.80.
**Statement:** Every member of a carrier family belongs to its generated family.
**Proof:** Its singleton product is the member itself.
**Formalization:** Supplies an actual finite singleton witness. -/
theorem generatedBooleanFilter_contains {G : V} (hG : G ⊆ˢ B) :
    G ⊆ˢ generatedBooleanFilter hB G := by
  intro x hx
  refine mem_generatedBooleanFilter.mpr ⟨hG x hx, sing x, finiteSet_singleton x, ?_, ?_⟩
  · intro y hy
    exact (mem_sing.mp hy).symm ▸ hx
  · rw [(hB.singleton_infimum (hG x hx)).product_eq]
    exact hB.le_refl (hG x hx)

/-- **Source:** Jech, Chapter 7, Boolean version of Lemma 7.2(iii), p.80.
**Statement:** A finitely consistent carrier family generates a proper Boolean filter.
**Proof:** Combine finite witnesses by union and exclude zero using finite consistency.
**Formalization:** Checks every property of the actual constructed family without AC. -/
theorem generatedBooleanFilter_isFilter {G : V} (hG : HasBooleanFiniteIntersectionProperty hB G) :
    IsBooleanFilter hB (generatedBooleanFilter hB G) := by
  refine ⟨sep_subset, ?_, ?_, ?_, ?_⟩
  · refine mem_generatedBooleanFilter.mpr ⟨hB.one_mem, empty, empty_finiteSet,
      empty_subset G, ?_⟩
    rw [(boolean_empty_values hB).2]
    exact hB.le_refl hB.one_mem
  · intro hz
    obtain ⟨H, hf, hH, hp⟩ := (mem_generatedBooleanFilter.mp hz).2
    have hprod := (finite_boolean_values hB hf (Subset.trans hH hG.1)).2
    exact hG.2 H hf hH ((hB.le_zero_iff hprod.2.1).mp hp)
  · intro x y hx hy
    obtain ⟨hxB, H, hf, hH, hp⟩ := mem_generatedBooleanFilter.mp hx
    obtain ⟨hyB, K, hk, hK, hq⟩ := mem_generatedBooleanFilter.mp hy
    have hprodH := (finite_boolean_values hB hf (Subset.trans hH hG.1)).2
    have hprodK := (finite_boolean_values hB hk (Subset.trans hK hG.1)).2
    refine mem_generatedBooleanFilter.mpr ⟨hB.meet_closed hxB hyB,
      binUnion H K, finiteSet_binUnion hf hk, ?_, ?_⟩
    · intro z hz
      exact (mem_binUnion.mp hz).elim (hH z) (hK z)
    · rw [(hprodH.union hprodK).product_eq]
      exact hB.meet_mono hprodH.2.1 hprodK.2.1 hxB hyB hp hq
  · intro x y hx hy hxy
    obtain ⟨hxB, H, hf, hH, hp⟩ := mem_generatedBooleanFilter.mp hx
    refine mem_generatedBooleanFilter.mpr ⟨hy, H, hf, hH, ?_⟩
    exact hB.le_trans (finite_boolean_values hB hf (Subset.trans hH hG.1)).2.2.1
      hxB hy hp hxy

/-- **Source:** Jech, Chapter 7, least generated Boolean filter, p.80.
**Statement:** Every filter containing the generators contains the generated family.
**Proof:** It contains each finite product witness and everything above that witness.
**Formalization:** Leastness needs no separate consistency hypothesis. -/
theorem generatedBooleanFilter_least {G F : V} (hF : IsBooleanFilter hB F)
    (hGF : G ⊆ˢ F) : generatedBooleanFilter hB G ⊆ˢ F := by
  intro x hx
  obtain ⟨hxB, H, hf, hH, hp⟩ := mem_generatedBooleanFilter.mp hx
  exact hF.upwards (hF.finite_inf_mem hf (Subset.trans hH hGF)
    (finite_boolean_values hB hf (Subset.trans (Subset.trans hH hGF) hF.subset)).2) hxB hp

/-- **Source:** Jech, Chapter 7, Boolean version of Lemma 7.2(i), p.80.
**Statement:** A nonempty intersection of Boolean filters is a Boolean filter.
**Proof:** Verify every axiom in each filter of the family; one member excludes zero.
**Formalization:** Uses the actual relative intersection inside B. -/
theorem booleanFilter_intersection {C : V} (hne : ∃ F, F ∈ˢ C)
    (hC : ∀ F, F ∈ˢ C → IsBooleanFilter hB F) :
    IsBooleanFilter hB (familyInter B C) := by
  refine ⟨sep_subset, mem_familyInter.mpr ⟨hB.one_mem, fun F hF => (hC F hF).one_mem⟩,
    ?_, ?_, ?_⟩
  · intro hz
    obtain ⟨F, hF⟩ := hne
    exact (hC F hF).zero_not_mem ((mem_familyInter.mp hz).2 F hF)
  · intro x y hx hy
    have hx' := mem_familyInter.mp hx
    have hy' := mem_familyInter.mp hy
    exact mem_familyInter.mpr ⟨hB.meet_closed hx'.1 hy'.1,
      fun F hF => (hC F hF).meet_mem (hx'.2 F hF) (hy'.2 F hF)⟩
  · intro x y hx hy hxy
    exact mem_familyInter.mpr ⟨hy,
      fun F hF => (hC F hF).upwards ((mem_familyInter.mp hx).2 F hF) hy hxy⟩

/-- **Source:** Jech, Chapter 7, Boolean version of Lemma 7.2(ii), p.80.
**Statement:** The union of a nonempty inclusion-chain of Boolean filters is a filter.
**Proof:** Two members occur together in the larger witnessing stage.
**Formalization:** Keeps the nonempty-chain boundary explicit. -/
theorem booleanFilter_chain_union {C : V} (hne : ∃ F, F ∈ˢ C)
    (hC : ∀ F, F ∈ˢ C → IsBooleanFilter hB F)
    (hchain : ∀ F, F ∈ˢ C → ∀ G, G ∈ˢ C → F ⊆ˢ G ∨ G ⊆ˢ F) :
    IsBooleanFilter hB (sUnion C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨F, hF, hxF⟩ := mem_sUnion.mp hx
    exact (hC F hF).subset x hxF
  · obtain ⟨F, hF⟩ := hne
    exact mem_sUnion.mpr ⟨F, hF, (hC F hF).one_mem⟩
  · intro hz
    obtain ⟨F, hF, hzF⟩ := mem_sUnion.mp hz
    exact (hC F hF).zero_not_mem hzF
  · intro x y hx hy
    obtain ⟨F, hF, hxF⟩ := mem_sUnion.mp hx
    obtain ⟨G, hG, hyG⟩ := mem_sUnion.mp hy
    rcases hchain F hF G hG with hFG | hGF
    · exact mem_sUnion.mpr ⟨G, hG, (hC G hG).meet_mem (hFG x hxF) hyG⟩
    · exact mem_sUnion.mpr ⟨F, hF, (hC F hF).meet_mem hxF (hGF y hyG)⟩
  · intro x y hx hy hxy
    obtain ⟨F, hF, hxF⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨F, hF, (hC F hF).upwards hxF hy hxy⟩

/-- **Source:** Jech, Chapter 7, least-filter intersection description, p.80.
**Statement:** The generated filter of a finitely consistent family
is the intersection of all proper filter extensions of that family.
**Proof:** Every extension contains the generated filter, which is itself an extension.
**Formalization:** The extension family is a separated subset of the actual power set of B. -/
theorem generatedBooleanFilter_eq_intersection {G : V}
    (hG : HasBooleanFiniteIntersectionProperty hB G) :
    generatedBooleanFilter hB G = familyInter B
      (sep (power B) (fun F => IsBooleanFilter hB F ∧ G ⊆ˢ F)) := by
  apply ext
  intro x
  constructor
  · intro hx
    refine mem_familyInter.mpr ⟨(mem_generatedBooleanFilter.mp hx).1, ?_⟩
    intro F hF
    have hf := (mem_sep.mp hF).2
    exact generatedBooleanFilter_least hf.1 hf.2 x hx
  · intro hx
    exact (mem_familyInter.mp hx).2 (generatedBooleanFilter hB G)
      (mem_sep.mpr ⟨mem_power.mpr sep_subset, generatedBooleanFilter_isFilter hG,
        generatedBooleanFilter_contains hG.1⟩)

end Jech.Chapter07
