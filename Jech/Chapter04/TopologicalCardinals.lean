import Jech.Chapter04.ContinuumCardinals

/-!
# Counting open and closed sets

## A basis turns an open set into countable information

An open real set may have uncountably many points, but it is determined
by which rational-endpoint intervals it contains. There are only
countably many such basic intervals. Assign each one a distinct natural
label and record the labels of the intervals contained in the open set.
The resulting subset of omega is a complete code for the open set.

This idea works in any space with a countable basis. To recover an open
set from its code, take the union of the named basic neighborhoods.
Every point of the open set lies in one of them, by the defining
refinement property of a basis. No choice of one neighborhood for each
point is needed: the code includes all basic sets contained in the open
set.

<details class="proof" markdown="1">
<summary>Proof that basis codes distinguish open sets</summary>

Suppose two open sets have the same code, and take a point in the first.
Choose a basic neighborhood of that point lying inside the first set.
Its label belongs to the common code, so some basic set inside the
second set has the same label. Injectivity of the labelling identifies
the two basic sets. The point is therefore in the second open set.
Repeating the argument in the other direction proves equality.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, coding open sets by rational intervals,
p.40 and Exercise 4.6, p.45. **Definition:** An open-set code records the
labels of all basic sets contained in it.
**Rationale:** The basis reconstruction property makes this code complete.
**Formalization:** Separation and Replacement form an actual internal set of labels. -/
noncomputable def basisOpenCode (B e U : V) : V :=
  image (value e) (sep B (fun W => W ⊆ˢ U))

/-- **Source:** Jech, Chapter 4, countable open-set codes, p.40.
**Statement:** If the basis labels lie in omega, every basis code is a subset of omega.
**Proof:** Each label comes from a member of the injection's domain.
**Formalization:** Establishes the precise power-set codomain of the coding graph. -/
theorem basisOpenCode_subset {B e U : V} (he : IsInjectionFrom e B omega) :
    basisOpenCode B e U ⊆ˢ (omega : V) := by
  intro n hn
  obtain ⟨W, hW, rfl⟩ := mem_image.mp hn
  exact function_value_mem he.1 (mem_sep.mp hW).1

/-- **Source:** Jech, Chapter 4, reconstruction from a countable basis, p.40.
**Statement:** Equal labelled basis codes of two open sets imply their equality.
**Proof:** Refine a point's open neighborhood to a basis set, then use
injectivity of its label to transfer that neighborhood to the other set.
**Formalization:** Only individual basis witnesses are used, not a point-indexed choice function. -/
theorem basisOpenCode_injective {B e T X U W : V} (hB : IsBasisOn B T X)
    (he : IsInjectionFrom e B omega) (hU : U ∈ˢ T) (hW : W ∈ˢ T)
    (hcode : basisOpenCode B e U = basisOpenCode B e W) : U = W := by
  have hsub : ∀ A C, A ∈ˢ T → C ∈ˢ T → basisOpenCode B e A = basisOpenCode B e C → A ⊆ˢ C := by
    intro A C hA _ hAC x hx
    obtain ⟨I, hI, hxI, hIA⟩ := hB.2.2 A hA x hx
    have hi : value e I ∈ˢ basisOpenCode B e C :=
      hAC ▸ mem_image.mpr ⟨I, mem_sep.mpr ⟨hI, hIA⟩, rfl⟩
    obtain ⟨J, hJ, hlabel⟩ := mem_image.mp hi
    have hIJ := he.value_injective hI (mem_sep.mp hJ).1 hlabel
    exact (mem_sep.mp hJ).2 x (hIJ ▸ hxI)
  exact Subset.antisymm (hsub U W hU hW hcode) (hsub W U hW hU hcode.symm)

/-- **Source:** Jech, Chapter 4, cardinal bound from a countable basis,
p.40. **Statement:** A second-countable topology injects into the power set of omega.
**Proof:** Choose its one countable basis and labelling, then use all-contained-basis codes.
**Formalization:** The result includes finite and empty bases and provides an internal graph. -/
theorem secondCountable_topology_cardinalLE_power_omega {T X : V}
    (hsecond : IsSecondCountable T X) : CardinalLE T (power (omega : V)) := by
  obtain ⟨B, hB, hc⟩ := hsecond
  obtain ⟨e, he⟩ := hc.cardinalLE
  refine ⟨graph T (basisOpenCode B e), graph_isInjectionFrom ?_ ?_⟩
  · intro U _
    exact mem_power.mpr (basisOpenCode_subset he)
  · intro U W hU hW hcode
    exact basisOpenCode_injective hB he hU hW hcode

/-!
## Exercise 4.6 — the number of open sets

**Statement.** Prove that the family of all open subsets of the real
line has continuum cardinality. Deduce the corresponding assertion
for the family of all closed subsets.

The coding argument supplies the upper bound. For the lower bound,
different real points have different open singleton complements.
Complementation then pairs the open and closed families exactly.

<details class="proof" markdown="1">
<summary>Solution</summary>

The countable rational-interval basis injects the open family into
$\mathcal P(\omega)$, already known to have continuum cardinality.
Conversely, send a real $x$ to the open set
$\mathbb R\setminus\{x\}$. If two such complements agreed, their
relative complements would give equal singletons and hence equal
points. Cantor–Bernstein proves the open-family equality.

For any topology, the relative complement of an open set is closed,
and the relative complement of a closed set is open. Taking the
relative complement twice recovers the original carrier subset.
Thus complementation is an internal bijection between these two
families, proving the closed-family assertion as well.

</details>
-/

/-- **Source:** Jech, Chapter 4, Exercise 4.6, p.45.
**Statement:** The family of open real sets has continuum cardinality.
**Proof:** Use basis codes for the upper bound and distinct singleton
complements for the lower bound.
**Formalization:** Both comparisons are actual graphs between internal carriers. -/
theorem exercise_4_6 : EquinumerousSets (realTopology : V) realSet := by
  classical
  apply cantor_bernstein
  · exact (secondCountable_topology_cardinalLE_power_omega real_secondCountable).trans
      real_equinumerous_power_omega.symm.cardinalLE
  · refine ⟨graph realSet (fun x => diff realSet (sing x)), graph_isInjectionFrom ?_ ?_⟩
    · intro x hx
      exact (real_singleton_closed hx).2
    · intro x y hx _ he
      apply Classical.byContradiction
      intro hxy
      have hm : x ∈ˢ diff (realSet : V) (sing y) :=
        mem_diff.mpr ⟨hx, fun h => hxy (mem_sing.mp h)⟩
      have hn := (mem_diff.mp (he.symm ▸ hm)).2
      exact hn (mem_sing.mpr rfl)

/-- **Source:** Jech, Chapter 4, open/closed cardinality correspondence,
p.40. **Statement:** The open and closed families of a topology are equinumerous.
**Proof:** Relative complementation is an involution between the two families.
**Formalization:** The result includes the empty underlying space. -/
theorem open_equinumerous_closed {T X : V} (hT : IsTopologyOn T X) :
    EquinumerousSets T (closedSets T X) := by
  apply equinumerous_of_inverse (diff X) (diff X)
  · intro U hU
    exact mem_closedSets.mpr (hT.closed_complement hU)
  · intro C hC
    exact (mem_closedSets.mp hC).2
  · intro U hU
    exact relativeComplement_involution (hT.open_subset hU)
  · intro C hC
    exact relativeComplement_involution (mem_closedSets.mp hC).1

/-- **Source:** Jech, Chapter 4, cardinality of closed real sets, p.40,
and Exercise 4.6, p.45. **Statement:** The family of closed real sets has continuum cardinality.
**Proof:** Compose the complement bijection with the open-family cardinality theorem.
**Formalization:** Counts the actual bounded family of closed real subsets. -/
theorem real_closed_sets_equinumerous_reals :
    EquinumerousSets (closedSets (realTopology : V) realSet) realSet :=
  (open_equinumerous_closed real_topology).symm.trans exercise_4_6

end Jech.Chapter04
