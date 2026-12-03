import Jech.Chapter06.HierarchyCardinals
import Jech.Chapter05.StrongLimits

/-!
# Hierarchy stages at inaccessible cardinals

## Exercise 6.3: the size of an inaccessible stage

**Statement.** If $\kappa$ is inaccessible, then

$$|V_\kappa|=\kappa.$$

Here inaccessible retains the Chapter 5 meaning: an uncountable regular
strong-limit cardinal. The argument assumes such a cardinal; it does
not infer its existence from the stronger universe machinery present
in the foundational interface. Choice remains explicit in the
cardinality and inaccessible predicates used here.

The key induction proves a stronger preliminary assertion:

$$\alpha<\kappa\quad\Longrightarrow\quad |V_\alpha|<\kappa.$$

The two features of inaccessibility do different jobs. Strong-limit
closure controls a power-set successor. Regularity controls the union
at a smaller limit index, where both the number of stages and each
stage's size are below $\kappa$.

<details class="proof" markdown="1">
<summary>Solution</summary>

At zero the stage is empty. At a successor below $\kappa$, the
preceding stage has size below $\kappa$ by induction, and the
strong-limit property keeps its power set below $\kappa$. At a
limit $\lambda<\kappa$, the earlier-stage family has size at most
$|\lambda|\leq\lambda<\kappa$. Every member of the family is
smaller than $\kappa$ by induction. The regular-cardinal small-union
theorem therefore keeps their union smaller than $\kappa$.

Finally, $V_\kappa$ is the union of the $\kappa$ earlier stages.
The family has size at most $\kappa$, and every member has size
below $\kappa$, so the infinite-cardinal union bound gives
$|V_\kappa|\leq\kappa$. The hierarchy always contains its index
as a subset, $\kappa\subseteq V_\kappa$, giving the reverse
injection. Cantor–Bernstein yields equality.

</details>
-/

namespace Jech.Chapter06

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private theorem ordinal_le_lt {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hab
  · exact he.symm ▸ hbc
  · exact hc.transitive b a hbc hab

/-- **Source:** Jech, Chapter 6, inductive bound for Exercise 6.3,
p. 70. **Statement:** Every stage indexed below an inaccessible cardinal
has cardinality strictly below that cardinal.
**Proof:** Transfinite induction uses the empty base, strong-limit
power-set closure at successors, and regular small-union closure at limits.
**Formalization:** The family of earlier stages is an actual Replacement
image, and its size is bounded explicitly by its ordinal index. -/
theorem cumulativeHierarchy_cardinality_below_inaccessible
    (hAC : AxiomOfChoice V) {k : V} (hk : IsInaccessibleCardinal hAC k)
    {a : V} (ha : IsOrdinal a) (hak : a ∈ˢ k) :
    cardinality hAC (cumulativeHierarchy a) ∈ˢ k := by
  have hkOrd := hk.1.1.ordinal
  have hall : ∀ b, IsOrdinal b → b ∈ˢ k →
      cardinality hAC (cumulativeHierarchy b) ∈ˢ k := by
    apply transfinite_induction
    · intro hzero
      rw [cumulativeHierarchy_zero, cardinality_empty]
      exact hzero
    · intro b hb ih hsucc
      rw [cumulativeHierarchy_succ hb]
      apply hk.2.2.powerSet_closed hAC
      exact ih (hkOrd.transitive (vsucc b) b hsucc (self_mem_vsucc b))
    · intro b hb _ ih hbk
      rw [cumulativeHierarchy_limit hb]
      apply regular_smallUnion_closed hAC hk.1
      · have hsize := cardinality_image_le hAC b cumulativeHierarchy
        have hcard : cardinality hAC b ⊆ˢ b :=
          cardinalOf_minimal _ hb.1 (EquinumerousSets.refl b)
        exact ordinal_le_lt
          (cardinality_isCardinal hAC (image cumulativeHierarchy b)).ordinal
          hb.1 hkOrd (fun z hz => hcard z (hsize z hz)) hbk
      · intro X hX
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hX
        exact ih c hc (hkOrd.transitive b c hbk hc)
  exact hall a ha hak

/-- **Source:** Jech, Chapter 6, Exercise 6.3, actual-bijection form,
p. 70. **Statement:** V_k is equinumerous with an inaccessible cardinal k.
**Proof:** Its earlier stages are individually smaller than k, their
family has size at most k, and the union theorem gives the upper injection;
the inclusion of k in its hierarchy stage gives the lower injection.
**Formalization:** Every injection and the resulting Cantor–Bernstein
bijection are internal graphs, with the inaccessible premise explicit. -/
theorem cumulativeHierarchy_inaccessible_equinumerous
    (hAC : AxiomOfChoice V) {k : V} (hk : IsInaccessibleCardinal hAC k) :
    EquinumerousSets (cumulativeHierarchy k) k := by
  have hkOrd := hk.1.1.ordinal
  have hlim : IsLimitOrdinal k := infinite_cardinal_isLimit hk.1.1
    ((ordinal_infinite_iff_omega_subset hkOrd).mpr hk.1.2.1)
  have hupper : CardinalLE (cumulativeHierarchy k) k := by
    rw [cumulativeHierarchy_limit hlim]
    apply union_cardinalLE_infinite hAC hk.1.1 hk.1.2.1
      ((cardinality_le_iff hAC).mp (cardinality_image_le hAC k cumulativeHierarchy))
    intro X hX
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hX
    have hsmall := cumulativeHierarchy_cardinality_below_inaccessible hAC hk (hkOrd.mem ha) ha
    exact (cardinality_equinumerous hAC _).cardinalLE.trans
      (cardinalLE_of_subset (hkOrd.subset_of_mem hsmall))
  exact cantor_bernstein hupper (cardinalLE_of_subset (ordinal_subset_cumulativeHierarchy hkOrd))

/-- **Source:** Jech, Chapter 6, Exercise 6.3, p. 70.
**Statement:** The cardinality of V_k is k at every inaccessible k.
**Proof:** Normalize the actual bijection with the cardinal k.
**Formalization:** The theorem assumes inaccessibility; it introduces no
large-cardinal existence axiom and uses no universe-chain shortcut. -/
theorem cardinality_cumulativeHierarchy_inaccessible
    (hAC : AxiomOfChoice V) {k : V} (hk : IsInaccessibleCardinal hAC k) :
    cardinality hAC (cumulativeHierarchy k) = k :=
  cardinality_eq_of_cardinal hAC hk.1.1
    (cumulativeHierarchy_inaccessible_equinumerous hAC hk)

end Jech.Chapter06
