import Jech.Chapter07.CompleteFilterExamples

/-!
# Filters of eventual containment

## Finite requirements on a set

Let $S=[A]^{<\omega}$, the set of finite subsets of $A$.
For $P\in S$, write

$$\widehat P=\{Q\in S:P\subseteq Q\}.$$

The **tail filter** consists of those $X\subseteq S$ containing
some $\widehat P$. Its points are finite sets, and a requirement
is satisfied once a point contains a sufficiently large finite
collection of specified elements. Two requirements $P$ and $Q$
are jointly satisfied above $P\cup Q$.

This is Example 4. On an infinite ground set $A$, the resulting
filter is nonprincipal. No single finite subset can contain
every element of $A$, but the filter eventually requires the
presence of each individual element.

<details class="proof" markdown="1">
<summary>Proof of the tail-filter axioms and nonprincipality</summary>

Each cone $\widehat P$ contains $P$, so no cone is empty.
The whole carrier contains a cone, and containing a cone is
preserved by passing to a larger subset. The intersection of
sets containing $\widehat P$ and $\widehat Q$ contains
$\widehat{P\cup Q}$, proving intersection closure.

If the filter had a nonempty generating core, choose a finite
set $Q$ in that core. Because $A$ is infinite, some $a\in A$
is absent from $Q$. The cone above $\{a\}$ belongs to the
filter and would contain the core, forcing $a\in Q$.
This contradiction proves nonprincipality.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, Example 4 and Exercise 7.16, pp.73,87.
**Definition:** The upper cone of P consists of carrier members containing P.
**Rationale:** Membership records that the requirement P has been met.
**Formalization:** The carrier is itself an actual family of sets. -/
noncomputable def upperCone (S P : V) : V := sep S (fun Q => P ⊆ˢ Q)

/-- **Source:** Jech, Chapter 7, cone membership, pp.73,87.
**Statement:** A cone member belongs to the carrier and contains its generating requirement.
**Proof:** Expand Separation.
**Formalization:** The requirement need not be a carrier member for this identity. -/
theorem mem_upperCone {S P Q : V} : Q ∈ˢ upperCone S P ↔ Q ∈ˢ S ∧ P ⊆ˢ Q := mem_sep

/-- **Source:** Jech, Chapter 7, Example 4 and Exercise 7.16, pp.73,87.
**Definition:** A tail family consists of carrier subsets containing an upper cone.
**Rationale:** A single carrier requirement witnesses eventual containment.
**Formalization:** The witness is an actual member of the internal carrier family. -/
noncomputable def tailFilter (S : V) : V :=
  sep (power S) (fun X => ∃ P, P ∈ˢ S ∧ upperCone S P ⊆ˢ X)

/-- **Source:** Jech, Chapter 7, tail-filter membership, pp.73,87.
**Statement:** Tail membership is the carrier bound and a contained cone witness.
**Proof:** Expand Separation and power-set membership.
**Formalization:** No closure hypothesis is needed for this identity. -/
theorem mem_tailFilter {S X : V} :
    X ∈ˢ tailFilter S ↔ X ⊆ˢ S ∧ ∃ P, P ∈ˢ S ∧ upperCone S P ⊆ˢ X := by
  rw [tailFilter, mem_sep, mem_power_iff_subset]

/-- **Source:** Jech, Chapter 7, cone generators, pp.73,87.
**Statement:** Every cone above a carrier member belongs to the tail family.
**Proof:** The same requirement witnesses its own cone.
**Formalization:** Cone membership is independent of finite or cardinal-size assumptions. -/
theorem upperCone_mem_tailFilter {S P : V} (hP : P ∈ˢ S) : upperCone S P ∈ˢ tailFilter S :=
  mem_tailFilter.mpr ⟨sep_subset, P, hP, Subset.refl _⟩

/-- **Source:** Jech, Chapter 7, common mechanism in Example 4 and Exercise 7.16, pp.73,87.
**Statement:** A nonempty inclusion-directed carrier family has a proper tail filter.
**Proof:** A common upper requirement refines any two cone witnesses, and every cone contains its generator.
**Formalization:** Directedness and nonemptiness are explicit, with no Choice premise. -/
theorem tailFilter_isFilter {S : V} (hne : ∃ P, P ∈ˢ S)
    (hdir : ∀ P, P ∈ˢ S → ∀ Q, Q ∈ˢ S → ∃ R, R ∈ˢ S ∧ P ⊆ˢ R ∧ Q ⊆ˢ R) :
    IsFilterOn (tailFilter S) S := by
  refine ⟨sep_subset, ?_, ?_, ?_, ?_⟩
  · obtain ⟨P, hP⟩ := hne
    exact mem_tailFilter.mpr ⟨Subset.refl S, P, hP, sep_subset⟩
  · intro h
    obtain ⟨P, hP, hp⟩ := (mem_tailFilter.mp h).2
    exact not_mem_empty P (hp P (mem_upperCone.mpr ⟨hP, Subset.refl P⟩))
  · intro X Y hX hY
    obtain ⟨hXS, P, hP, hp⟩ := mem_tailFilter.mp hX
    obtain ⟨_, Q, hQ, hq⟩ := mem_tailFilter.mp hY
    obtain ⟨R, hR, hPR, hQR⟩ := hdir P hP Q hQ
    refine mem_tailFilter.mpr ⟨Subset.trans (inter_subset_left X Y) hXS, R, hR, ?_⟩
    intro A hA
    have ha := mem_upperCone.mp hA
    exact mem_inter.mpr ⟨hp A (mem_upperCone.mpr ⟨ha.1, Subset.trans hPR ha.2⟩),
      hq A (mem_upperCone.mpr ⟨ha.1, Subset.trans hQR ha.2⟩)⟩
  · intro X Y hX hYS hXY
    obtain ⟨P, hP, hp⟩ := (mem_tailFilter.mp hX).2
    exact mem_tailFilter.mpr ⟨hYS, P, hP, Subset.trans hp hXY⟩

/-- **Source:** Jech, Chapter 7, Example 4, p.73.
**Statement:** The finite-subset carrier has a proper tail filter.
**Proof:** The empty requirement supplies nonemptiness and binary union combines finite requirements.
**Formalization:** Properness also holds for finite ground sets; infinitude is needed for nonprincipality. -/
theorem finiteSubsets_tailFilter (A : V) :
    IsFilterOn (tailFilter (finiteSubsets A)) (finiteSubsets A) := by
  apply tailFilter_isFilter ⟨empty, mem_finiteSubsets.mpr ⟨empty_subset A, empty_finiteSet⟩⟩
  intro P hP Q hQ
  have hp := mem_finiteSubsets.mp hP
  have hq := mem_finiteSubsets.mp hQ
  exact ⟨binUnion P Q, mem_finiteSubsets.mpr
    ⟨fun x hx => (mem_binUnion.mp hx).elim (hp.1 x) (hq.1 x), finiteSet_binUnion hp.2 hq.2⟩,
    fun x hx => mem_binUnion.mpr (Or.inl hx), fun x hx => mem_binUnion.mpr (Or.inr hx)⟩

/-- **Source:** Jech, Chapter 7, nonprincipality in Example 4, p.73.
**Statement:** On an infinite ground set, the finite-subset tail filter is nonprincipal.
**Proof:** A member of a proposed core is finite and omits a point whose singleton cone must contain the core.
**Formalization:** Only one witness is chosen, so no AC premise is needed. -/
theorem finiteSubsets_tailFilter_nonprincipal {A : V} (hA : InfiniteSet A) :
    ¬ IsPrincipalFilterOn (tailFilter (finiteSubsets A)) (finiteSubsets A) := by
  classical
  rintro ⟨K, hKS, hne, he⟩
  obtain ⟨Q, hQK⟩ := nonempty_iff_ne_empty.mpr hne
  have hQ := mem_finiteSubsets.mp (hKS Q hQK)
  have hex : ∃ a, a ∈ˢ A ∧ ¬ a ∈ˢ Q := by
    apply Classical.byContradiction
    intro hn
    apply hA
    apply finiteSet_subset hQ.2
    intro a ha
    exact Classical.byContradiction (fun h => hn ⟨a, ha, h⟩)
  obtain ⟨a, ha, hnot⟩ := hex
  have hs : sing a ∈ˢ finiteSubsets A := mem_finiteSubsets.mpr
    ⟨fun _ hx => (mem_sing.mp hx).symm ▸ ha, finiteSet_singleton a⟩
  have hc := he ▸ upperCone_mem_tailFilter hs
  have hQcone := (mem_principalFilter.mp hc).2 Q hQK
  exact hnot ((mem_upperCone.mp hQcone).2 a (mem_sing.mpr rfl))

/-!
## Exercise 7.2: singleton requirements generate every finite requirement

**Statement.** Prove that the filter in Example 4 is generated
by the cones $\widehat{\{a\}}$ for $a\in A$.

The assertion identifies the complete generated filter, rather
than only showing that these particular cones belong to it.

<details class="proof" markdown="1">
<summary>Solution</summary>

Each singleton cone is already a tail-filter member, so the
filter generated by these cones is contained in the tail filter.
Conversely, for a finite $P\subseteq A$,

$$\widehat P=\bigcap_{a\in P}\widehat{\{a\}}.$$

The family on the right is finite. A carrier point belongs to
it exactly when it contains every element of $P$. Thus every
tail-filter member contains a finite intersection of the stated
generators and belongs to their generated filter. If $P$ is
empty, the relative intersection is the whole finite-subset
carrier, as required.

</details>
-/

/-- **Source:** Jech, Chapter 7, Exercise 7.2, p.86.
**Statement:** The finite-subset tail filter is exactly the filter generated by singleton cones.
**Proof:** A cone over a finite set is the finite intersection of its point cones.
**Formalization:** Both the generator family and each finite witnessing family are actual Replacement images. -/
theorem exercise_7_2 (A : V) :
    tailFilter (finiteSubsets A) = generatedFilter (finiteSubsets A)
      (image (fun a => upperCone (finiteSubsets A) (sing a)) A) := by
  let S := finiteSubsets A
  let G := image (fun a => upperCone S (sing a)) A
  have hg : G ⊆ˢ tailFilter S := by
    intro X hX
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hX
    exact upperCone_mem_tailFilter (mem_finiteSubsets.mpr
      ⟨fun _ hx => (mem_sing.mp hx).symm ▸ ha, finiteSet_singleton a⟩)
  apply Subset.antisymm
  · intro X hX
    obtain ⟨hXS, P, hP, hPX⟩ := mem_tailFilter.mp hX
    have hp := mem_finiteSubsets.mp hP
    let H := image (fun a => upperCone S (sing a)) P
    refine mem_generatedFilter.mpr ⟨hXS, H, finiteSet_image hp.2 _, ?_, ?_⟩
    · intro Y hY
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hY
      exact mem_image.mpr ⟨a, hp.1 a ha, rfl⟩
    · intro Q hQ
      have hq := mem_familyInter.mp hQ
      apply hPX Q
      refine mem_upperCone.mpr ⟨hq.1, ?_⟩
      intro a ha
      have hcone := hq.2 (upperCone S (sing a)) (mem_image.mpr ⟨a, ha, rfl⟩)
      exact (mem_upperCone.mp hcone).2 a (mem_sing.mpr rfl)
  · exact generatedFilter_least (finiteSubsets_tailFilter A) hg

/-!
## Exercise 7.16: allowing fewer than kappa requirements

**Statement.** Let $\kappa$ be regular and uncountable, let
$|A|\ge\kappa$, and put $S=\mathcal P_\kappa(A)$. Show that
the family of subsets of $S$ containing some cone $\widehat P$
is a $\kappa$-complete filter on $S$.

The finite-subset example scales up because regularity allows
fewer than $\kappa$ small requirements to be combined into one
small requirement. The proof below also works for $\kappa=\omega$.
It first proves the underlying statement for any complete ideal:
view its members as possible requirements and form their tail filter.

<details class="proof" markdown="1">
<summary>Solution</summary>

For each member $X$ of a family of fewer than $\kappa$ tail-filter
members, choose a requirement $P_X$ whose cone is contained in
$X$. The chosen requirements form a family of at most the same
size. Their union $P$ is still smaller than $\kappa$, by the
regular-cardinal union theorem, and hence belongs to $S$.
The cone above $P$ is contained in every $X$, so it witnesses
that the intersection belongs to the tail filter.

This simultaneous choice of requirements is the only new
selection in the argument and uses the explicit AC premise.
The empty family causes no difficulty: the union of its chosen
requirements is empty, whose cone is the whole carrier.

</details>
-/

/-- **Source:** Jech, Chapter 7, ideal formulation of the tail-filter mechanism, p.87.
**Statement:** The members of any proper ideal have a proper tail filter.
**Proof:** Empty is a requirement and binary union combines two ideal members.
**Formalization:** The tail-filter carrier is the ideal itself, not its underlying ground set. -/
theorem IsIdealOn.tailFilter {I A : V} (hI : IsIdealOn I A) :
    IsFilterOn (tailFilter I) I := by
  apply tailFilter_isFilter ⟨empty, hI.empty_mem⟩
  intro P hP Q hQ
  exact ⟨binUnion P Q, hI.union_mem hP hQ,
    fun x hx => mem_binUnion.mpr (Or.inl hx), fun x hx => mem_binUnion.mpr (Or.inr hx)⟩

/-- **Source:** Jech, Chapter 7, complete-ideal mechanism for Exercise 7.16, p.87.
**Statement:** Under AC, the tail filter on the members of a k-complete ideal is k-complete.
**Proof:** Select one cone witness per requirement, union that small family in the ideal, and use its cone.
**Formalization:** The selection graph and image family are actual internal sets; the empty family is included. -/
theorem IsKappaCompleteIdealOn.tailFilter (hAC : AxiomOfChoice V) {I A k : V}
    (hI : IsKappaCompleteIdealOn I A k) : IsKappaCompleteFilterOn (tailFilter I) I k := by
  refine ⟨hI.toIsIdealOn.tailFilter, ?_⟩
  intro H hH hsmall
  obtain ⟨f, hf, hsel⟩ := hAC.select H I (fun X P => upperCone I P ⊆ˢ X)
    (fun X hX => (mem_tailFilter.mp (hH X hX)).2)
  let K := image (value f) H
  have hK : K ⊆ˢ I := by
    intro P hP
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hP
    exact function_value_mem hf hX
  have hKH : CardinalLE K H :=
    (cardinality_le_iff hAC).mp (cardinality_image_le hAC H (value f))
  have hKsmall : CardinalLT K k := cardinalLT_iff.mpr
    ⟨hKH.trans hsmall.1, fun h => (cardinalLT_iff.mp hsmall).2 (h.trans hKH)⟩
  have hP := hI.small_union_mem hK hKsmall
  refine mem_tailFilter.mpr ⟨familyInter_subset I H, sUnion K, hP, ?_⟩
  intro Q hQ
  have hq := mem_upperCone.mp hQ
  refine mem_familyInter.mpr ⟨hq.1, ?_⟩
  intro X hX
  apply hsel X hX Q
  refine mem_upperCone.mpr ⟨hq.1, ?_⟩
  intro a ha
  exact hq.2 a (mem_sUnion.mpr ⟨value f X, mem_image.mpr ⟨X, hX, rfl⟩, ha⟩)

/-- **Source:** Jech, Chapter 7, Exercise 7.16, p.87.
**Statement:** For regular infinite k and a ground set of size at least k, the tail filter on P_k(A) is k-complete.
**Proof:** Apply the complete-ideal tail theorem to the actual small-subset ideal.
**Formalization:** This proves the source's regular uncountable case and the additional omega boundary.
**Axiom note:** AC appears explicitly in cardinal size and cone-witness selection. -/
theorem exercise_7_16 (hAC : AxiomOfChoice V) {k A : V}
    (hk : IsRegularCardinal k) (hlarge : CardinalLE k A) :
    IsKappaCompleteFilterOn (tailFilter (smallCardinalSubsets hAC A k))
      (smallCardinalSubsets hAC A k) k :=
  (smallCardinalSubsets_kappaComplete hAC hk hlarge).tailFilter hAC

end Jech.Chapter07
