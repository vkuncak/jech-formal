import Jech.Chapter09.GeneralizedDeltaLemma

/-!
# The uncountable finite-set delta lemma

## Theorem 9.18: the delta lemma

**Statement.** Every uncountable family of finite sets contains
an uncountable delta system.

The conclusion is much stronger than finding many pairs with
small intersections. It finds one finite set $R$ such that
every distinct pair in the retained family intersects in
exactly $R$.

### The source's finite-size induction

The source gives a separate induction on the common finite size.
Its two cases explain why a recurring point belongs to the root,
while the absence of such points leads to disjoint members.

<details class="proof" markdown="1">
<summary>Source proof by finite-size induction</summary>

The book first passes to uncountably many sets of one finite
size. This is possible because a countable union of countable
families is countable under Choice. It then inducts on that
common size. The zero-size case cannot be uncountable; for
singletons, distinct members are already disjoint.

At the successor step, suppose one point $a$ belongs to
uncountably many family members. Delete $a$ from each of
those members. Deletion is injective on this selected family,
because adjoining $a$ recovers the original set. Apply the
inductive hypothesis to the smaller sets and put $a$ back
into their common root.

In the other case every point occurs in at most countably
many members. Choose disjoint members successively for
$\omega_1$ stages. At a countable stage the previous members
contain only countably many points, and the members meeting
one of those points form a countable union of countable
families. They cannot exhaust the uncountable original
family, so a disjoint new member remains. This produces an
uncountable delta system with empty root.

</details>

### The checked pressing-down route

The formal proof below uses the alternative requested in
Exercise 9.10. The preceding generalized construction already
proves its stationary thinning steps. At $\kappa=\omega$,
smaller sets are exactly finite sets, and
$\omega^{<\omega}=\omega$. First retain a subfamily of
size $\aleph_1$, then specialize that construction. The
resulting root is finite and the output family has exactly
size $\aleph_1$, so it is uncountable.

<details class="proof" markdown="1">
<summary>Proof used by the formalization</summary>

Well-order the uncountable family and take the image of an
injection of $\omega_1$ into it. The injection exists because
its cardinal representative cannot inject into $\omega$;
Hartogs minimality puts $\omega_1$ below that representative.
This gives an actual subfamily of size $\aleph_1$.

Apply the generalized delta lemma with $\kappa=\omega$.
The finite-member hypotheses are exactly strict cardinality
bounds below $\omega$, and the bounded self-power equality
was proved from finite cardinal powers. The output root is
therefore finite. If the output family were at most countable,
its size witness would inject the Hartogs ordinal of
$\omega$ into $\omega$, contradicting its definition.

The formal dependency is the Fodor-based argument; the
finite-size induction above explains the complementary proof
given in the source, rather than being labelled as the
kernel proof used here.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, reducing an uncountable family to size aleph one in Theorem 9.18 and Exercise 9.10, pp.118,123.
**Statement:** Under AC every uncountable set has an actual subset equinumerous with omega one.
**Proof:** Hartogs minimality puts omega one below the uncountable cardinal representative; compose its inclusion with the representative bijection and take the injection's range.
**Formalization:** The subset is the actual range of an internal injection, and the same graph is bijective onto that range. -/
theorem uncountable_has_omegaOne_subfamily (hAC : AxiomOfChoice V) {W : V}
    (hW : UncountableSet W) : ∃ G, G ⊆ˢ W ∧ EquinumerousSets G (hartogs omega) := by
  have hn : ¬ CardinalLE (cardinality hAC W) (omega : V) := by
    intro hle
    exact (uncountable_iff_not_atMostCountable.mp hW)
      (atMostCountable_iff_cardinalLE_omega.mpr ((cardinality_equinumerous hAC W).cardinalLE.trans hle))
  have hbound := hartogs_minimal (cardinality_isCardinal hAC W).ordinal hn
  obtain ⟨e, he⟩ := (cardinalLE_of_subset hbound).trans (cardinality_equinumerous hAC W).symm.cardinalLE
  exact ⟨ran e, he.1.2.2, EquinumerousSets.symm ⟨e, he.toRange⟩⟩

/-- **Source:** Jech, Chapter 9, Theorem 9.18 and the Fodor proof of Exercise 9.10, pp.118,123.
**Statement:** An uncountable family of finite sets has a common-root subfamily of exact size aleph one, with a finite root.
**Proof:** Retain an aleph-one-sized subfamily and specialize the checked generalized delta construction at omega.
**Formalization:** Returns the actual subfamily and finite root with an internal equinumerosity witness; its proof path explicitly uses the stationary argument. -/
theorem finite_delta_subfamily (hAC : AxiomOfChoice V) {W : V}
    (hW : UncountableSet W) (hfin : ∀ X, X ∈ˢ W → FiniteSet X) :
    ∃ Z R, Z ⊆ˢ W ∧ EquinumerousSets Z (hartogs omega) ∧ FiniteSet R ∧ HasDeltaRoot Z R := by
  obtain ⟨G, hGW, hG⟩ := uncountable_has_omegaOne_subfamily hAC hW
  obtain ⟨Z, R, hZG, hZ, hR, hroot⟩ := generalized_delta_family hAC omega_isCardinal
    (Subset.refl omega) (omega_selfPowerBelow hAC) hG
    (fun X hX => cardinalLT_omega_iff_finiteSet.mpr (hfin X (hGW X hX)))
  exact ⟨Z, R, Subset.trans hZG hGW, hZ, cardinalLT_omega_iff_finiteSet.mp hR, hroot⟩

/-- **Source:** Jech, Chapter 9, Theorem 9.18 (Shanin), p.118.
**Statement:** Every uncountable family of finite sets contains an uncountable delta system.
**Proof:** The preceding exact-size construction gives a finite root and a family equinumerous with omega one, which cannot be at most countable by Hartogs.
**Formalization:** Uses the verified Fodor-based proof requested in Exercise 9.10; the source's complementary finite-size induction is explained separately in the reader. -/
theorem theorem_9_18 (hAC : AxiomOfChoice V) {W : V}
    (hW : UncountableSet W) (hfin : ∀ X, X ∈ˢ W → FiniteSet X) :
    ∃ Z, Z ⊆ˢ W ∧ UncountableSet Z ∧ IsDeltaSystem Z := by
  obtain ⟨Z, R, hZW, hZ, hR, hroot⟩ := finite_delta_subfamily hAC hW hfin
  refine ⟨Z, hZW, uncountable_iff_not_atMostCountable.mpr ?_,
    ⟨fun X hX => hfin X (hZW X hX), R, hR, hroot⟩⟩
  intro hc
  exact hartogs_not_cardinalLE (omega : V) (hZ.symm.cardinalLE.trans hc.cardinalLE)

/-!
## Exercise 9.10

**Statement.** Prove the uncountable finite-set delta lemma
using Fodor's theorem.

<details class="proof" markdown="1">
<summary>Solution: constant initial traces</summary>

After selecting $\aleph_1$ family members, inject their union
into $\omega_1$ and enumerate the relabelled sets as
$\langle X_\alpha:\alpha<\omega_1\rangle$. Retain
closure points so that $X_\alpha\subseteq\beta$ whenever
$\alpha<\beta$ are retained indices. This club preparation
provides the separation requirement that the source hint
arranges by a later recursive thinning.

At limit indices, the finite trace $X_\alpha\cap\alpha$
has supremum below $\alpha$. Apply Fodor to its supremum
graph. On the resulting stationary set these traces all lie
in one countable successor ordinal. That ordinal has only
countably many finite subsets, so uncountably many retained
indices have one exact trace $R$.

For two retained indices $\alpha<\beta$, an intersection
point lies in $X_\alpha\subseteq\beta$, hence in
$X_\beta\cap\beta=R$. Both initial traces equal $R$,
so the reverse inclusion also holds. Pull the selected family
and root back along the injection of the original union.
This is precisely the stationary proof verified by the
preceding chain of internal-graph theorems.

</details>
-/

/-- **Source:** Jech, Chapter 9, Exercise 9.10, p.123.
**Statement:** The uncountable delta lemma follows by pressing down the finite initial traces, with the same original-family conclusion.
**Proof:** Apply the checked theorem whose formal proof is the closure-club and Fodor construction, followed by exact trace thinning and pullback.
**Formalization:** This named exercise endpoint shares that proved stationary dependency path and adds no unverified recursive or Choice step. -/
theorem exercise_9_10 (hAC : AxiomOfChoice V) {W : V}
    (hW : UncountableSet W) (hfin : ∀ X, X ∈ˢ W → FiniteSet X) :
    ∃ Z, Z ⊆ˢ W ∧ UncountableSet Z ∧ IsDeltaSystem Z := theorem_9_18 hAC hW hfin

end Jech.Chapter09
