import Jech.Chapter11.AnalyticCantorBranches
import Jech.Chapter11.BorelAnalytic
import Jech.Chapter04.CantorPerfect
import Jech.Chapter04.TopologicalCardinals
import Jech.Chapter04.HomeomorphismTransport

/-!
# Perfect subsets and continuum cardinality

If an analytic set is uncountable, the image-sensitive derivative leaves
a surviving tree. Disjoint-image splits give a continuous binary
parametrization whose target values are all distinct. Compactness of
Cantor space makes its image closed in the ambient Hausdorff space, and
the parametrization is a homeomorphism onto that image. Every point of
the image is therefore a limit point of the image.

The perfect image has the cardinality of Cantor space. For the other
bound, a Polish carrier injects into its topology by complements of
singletons, and its topology injects into the power set of omega by
codes from a countable basis.
-/

namespace Jech.Chapter11

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Theorem 11.18(iii), pp. 151–152.
**Statement:** Every uncountable analytic subset of a Polish space has a nonempty perfect subset homeomorphic to Cantor space.
**Proof:** Use a surviving derivative tree and its disjoint-image binary split graph.
The composite of its Cantor-to-Baire map with the original analytic map is
a continuous injection, so compactness gives a closed Cantor copy.
**Formalization:** The compact image and the homeomorphism are actual internal sets. -/
theorem analytic_perfect_cantor_subset (hCC : CountableChoice V) {TY X A : V}
    (hP : IsPolishSpace TY X) (hA : IsAnalytic TY X A) (hunc : UncountableSet A) :
    ∃ P e, P ⊆ˢ A ∧ IsPerfectSet TY X P ∧
      IsHomeomorphismFrom e cantorSpace cantorTopology P (subspaceTopology TY P) := by
  rcases hA.2 with rfl | ⟨f, hf, rfl⟩
  · exact (hunc.1 empty_finiteSet).elim
  obtain ⟨T, hT, ⟨a, ha⟩, hlarge⟩ := analyticTree_exists_survivor hCC hf.1 hunc
  have hH := polish_hausdorff hP
  obtain ⟨g, hg⟩ := exists_analyticSplitGraph hCC hT hH hf hlarge
  have hs : empty ∈ˢ T := by
    obtain ⟨haB, haT⟩ := mem_treePaths.mp ha
    exact hT.downward empty_mem_finiteSequences_omega (haT empty empty_mem_omega) (empty_subset _)
  let G := analyticBinaryMap T g empty
  let e := compose f G
  have hG := analyticBinaryMap_continuous hT hg hs
  have he := hf.comp hG
  have hev {b : V} (hb : b ∈ˢ cantorSpace) :
      value e b = value f (analyticBinaryPath T g empty b) := by
    change value (compose f G) b = _
    rw [value_compose_from hf.1 hG.1 hb, analyticBinaryMap_value hb]
  have hinj : IsInjectionFrom e cantorSpace X := by
    refine ⟨he.1, ?_⟩
    intro b c y hyb hyc
    have hb : b ∈ˢ cantorSpace := he.1.2.1 ▸ mem_dom.mpr ⟨y, hyb⟩
    have hc : c ∈ˢ cantorSpace := he.1.2.1 ▸ mem_dom.mpr ⟨y, hyc⟩
    apply analyticBinaryPath_image_injective hT hg hs hb hc
    rw [← hev hb, ← hev hc, value_eq_of_pair he.1.1 hyb, value_eq_of_pair he.1.1 hyc]
  obtain ⟨hclosed, hhomeo⟩ :=
    compact_continuous_injection_embedding cantor_isTopology hP.1 cantor_compact hH hinj he
  have hperfect := hhomeo.perfect_target cantor_perfect
  refine ⟨ran e, e, ?_, ⟨hperfect.1, hclosed, ?_⟩, hhomeo⟩
  · intro y hy
    obtain ⟨b, hb⟩ := mem_ran.mp hy
    obtain ⟨c, _, hcy⟩ := kpair_mem_compose.mp hb
    exact mem_ran.mpr ⟨c, hcy⟩
  · intro y hy
    refine ⟨hclosed.1 y hy, ?_⟩
    intro U hU hyU
    obtain ⟨z, hz, hz', hne⟩ := (hperfect.2.2 y hy).2 (inter (ran e) U)
      (mem_subspaceTopology.mpr ⟨U, hU, rfl⟩) (mem_inter.mpr ⟨hy, hyU⟩)
    exact ⟨z, (mem_inter.mp hz).2, hz', hne⟩

/-- **Source:** Jech, Theorem 11.18(iii), pp. 151–152.
**Statement:** Every uncountable analytic subset of a Polish space contains a nonempty perfect subset.
**Proof:** Take the closed Cantor copy obtained by the split-tree construction.
**Formalization:** The perfect-set predicate includes nonemptiness and ambient closedness. -/
theorem theorem_11_18_iii (hCC : CountableChoice V) {T X A : V}
    (hP : IsPolishSpace T X) (hA : IsAnalytic T X A) (hunc : UncountableSet A) :
    ∃ P, P ⊆ˢ A ∧ IsPerfectSet T X P := by
  obtain ⟨P, _, hPA, hperf, _⟩ := analytic_perfect_cantor_subset hCC hP hA hunc
  exact ⟨P, hPA, hperf⟩

/-- **Source:** Jech, the ambient upper bound in Corollary 11.20, p. 150.
**Statement:** Each Polish carrier has cardinality at most the continuum.
**Proof:** Complements of singletons inject the carrier into its topology; a countable basis supplies the topology's continuum bound.
**Formalization:** The injection and the basis codes are internal graphs. -/
theorem polish_cardinalLE_continuum {T X : V} (hP : IsPolishSpace T X) :
    CardinalLE X (realSet : V) := by
  have hXT : CardinalLE X T := by
    refine ⟨graph X (fun x => diff X (sing x)), graph_isInjectionFrom ?_ ?_⟩
    · intro x hx
      exact (polish_t1 hP x hx).2
    · intro x y hx _ he
      apply Classical.byContradiction
      intro hne
      have h : x ∈ˢ diff X (sing y) := mem_diff.mpr ⟨hx, fun h => hne (mem_sing.mp h)⟩
      exact (mem_diff.mp (he.symm ▸ h)).2 (mem_sing.mpr rfl)
  exact (hXT.trans (secondCountable_topology_cardinalLE_power_omega (polish_secondCountable hP))).trans
    real_equinumerous_power_omega.symm.cardinalLE

/-- **Source:** Jech, Corollary 11.20, p. 150.
**Statement:** Every analytic subset of a Polish space is at most countable or equinumerous with the real carrier.
**Proof:** An uncountable analytic set contains a Cantor copy, giving the lower bound.
The ambient Polish carrier gives the upper bound, and Cantor–Bernstein identifies the cardinalities.
**Formalization:** The continuum is represented by the constructed real set. -/
theorem corollary_11_20 (hCC : CountableChoice V) {T X A : V}
    (hP : IsPolishSpace T X) (hA : IsAnalytic T X A) :
    AtMostCountable A ∨ EquinumerousSets A (realSet : V) := by
  classical
  by_cases h : AtMostCountable A
  · exact Or.inl h
  · obtain ⟨P, e, hPA, _, hhomeo⟩ :=
      analytic_perfect_cantor_subset hCC hP hA (uncountable_iff_not_atMostCountable.mpr h)
    have hc : EquinumerousSets (realSet : V) cantorSpace := real_equinumerous_binary_sequences
    have hp : EquinumerousSets (cantorSpace : V) P := ⟨e, hhomeo.1⟩
    exact Or.inr (cantor_bernstein ((cardinalLE_of_subset hA.1).trans (polish_cardinalLE_continuum hP))
      (((hc.trans hp).cardinalLE).trans (cardinalLE_of_subset hPA)))

/-- **Source:** Jech, the Borel case of Corollary 11.20, p. 150.
**Statement:** Every Borel subset of a Polish space is at most countable or equinumerous with the real carrier.
**Proof:** Every Borel subset is analytic, so apply the analytic cardinal dichotomy.
**Formalization:** The Borel and analytic predicates refer to the same internal subset. -/
theorem corollary_11_20_borel (hCC : CountableChoice V) {T X A : V}
    (hP : IsPolishSpace T X) (hA : IsBorel T X A) :
    AtMostCountable A ∨ EquinumerousSets A (realSet : V) :=
  corollary_11_20 hCC hP (borel_analytic hCC hP hA)

end Jech.Chapter11
