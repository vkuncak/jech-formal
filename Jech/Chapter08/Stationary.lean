import Jech.Chapter08.ClubThreads
import Jech.Chapter05.ChoicePrinciple

/-!
# Stationarity and pressing down

## Large sets that every club encounters

A stationary set meets every club. In particular it is nonempty
and unbounded: a bound would leave a final-segment club disjoint
from it. Supersets remain stationary. More significantly, removing
the complement of one club preserves stationarity. A second club
cannot avoid what remains, because the two clubs have a club
intersection.

These observations distinguish stationarity from unboundedness.
Two unbounded sets may be disjoint; a stationary set must meet
every closed unbounded test set. A nonstationary subset is exactly
a subset that some club avoids. We will use that avoiding club as
positive evidence whenever a stationarity claim fails.
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, consequences of Definition 8.1, p.91.
**Statement:** A stationary subset of a limit ordinal is nonempty.
**Proof:** It meets the whole ambient ordinal, which is club.
**Formalization:** Nonemptiness is witnessed by an actual member. -/
theorem IsStationary.inhabited {k S : V} (hS : IsStationary k S)
    (hk : IsLimitOrdinal k) : ∃ x, x ∈ˢ S := by
  obtain ⟨x, hx, _⟩ := hS.meets k (isClub_whole hk)
  exact ⟨x, hx⟩

/-- **Source:** Jech, Chapter 8, stationarity consequences, pp.91–93.
**Statement:** Every stationary subset of a limit ordinal is unbounded.
**Proof:** Meet the strict final-segment club above each proposed bound.
**Formalization:** Produces the exact existing cofinal-subset predicate. -/
theorem IsStationary.unbounded {k S : V} (hS : IsStationary k S)
    (hk : IsLimitOrdinal k) : IsCofinalSubset S k := by
  apply (cofinalSubset_iff_above hk.1 hS.subset).mpr
  intro a ha
  obtain ⟨x, hxS, hxC⟩ := hS.meets _ (isClub_finalSegment hk ha)
  exact ⟨x, hxS, (mem_finalSegment.mp hxC).2⟩

/-- **Source:** Jech, Chapter 8, stationary supersets, p.93.
**Statement:** A carrier subset containing a stationary subset is stationary.
**Proof:** Every club meeting the smaller set meets the larger one.
**Formalization:** Retains the required ambient subset condition. -/
theorem IsStationary.mono {k S T : V} (hS : IsStationary k S)
    (hST : S ⊆ˢ T) (hT : T ⊆ˢ k) : IsStationary k T := by
  refine ⟨hT, ?_⟩
  intro C hC
  obtain ⟨x, hx, hxC⟩ := hS.meets C hC
  exact ⟨x, hST x hx, hxC⟩

/-- **Source:** Jech, Chapter 8, the nonstationary ideal, p.93.
**Statement:** A subset is nonstationary exactly when a club avoids it.
**Proof:** Negate the universal club-meeting property in both directions.
**Formalization:** Gives an actual club witness, not just a negated predicate. -/
theorem nonstationary_iff_avoidingClub {k S : V} (hS : S ⊆ˢ k) :
    ¬ IsStationary k S ↔ ∃ C, IsClub k C ∧ ∀ x, x ∈ˢ S → ¬ x ∈ˢ C := by
  classical
  constructor
  · intro hn
    apply Classical.byContradiction
    intro hnone
    apply hn
    refine ⟨hS, ?_⟩
    intro C hC
    apply Classical.byContradiction
    intro hne
    exact hnone ⟨C, hC, fun x hx hxC => hne ⟨x, hx, hxC⟩⟩
  · rintro ⟨C, hC, hav⟩ hstat
    obtain ⟨x, hx, hxC⟩ := hstat.meets C hC
    exact hav x hx hxC

/-!
## Exercise 8.3: retaining a club part

**Statement.** If $S$ is stationary in regular uncountable
$\kappa$ and $C$ is club, then $S\cap C$ is stationary.

This lets a stationary argument impose any one club condition
without losing stationarity. Finitely many such conditions may be
combined first, and fewer than $\kappa$ may be combined by
Theorem 8.3.

<details class="proof" markdown="1">
<summary>Solution</summary>

Let $D$ be any club. The intersection $C\cap D$ is club, so
$S$ meets it. The meeting point belongs to both $S\cap C$ and
$D$, as required.

</details>
-/

/-- **Source:** Jech, Chapter 8, Exercise 8.3, p.103.
**Statement:** Intersecting a stationary set with a club preserves stationarity.
**Proof:** Meet the club intersection with each additional test club.
**Formalization:** Uses Lemma 8.2 with its exact regular-uncountable hypotheses. -/
theorem IsStationary.inter_club {k S C : V} (hS : IsStationary k S)
    (hC : IsClub k C) (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k) :
    IsStationary k (inter S C) := by
  refine ⟨Subset.trans (inter_subset_left S C) hS.subset, ?_⟩
  intro D hD
  obtain ⟨x, hxS, hx⟩ := hS.meets _ (hC.inter hD hk hu)
  exact ⟨x, mem_inter.mpr ⟨hxS, (mem_inter.mp hx).1⟩, (mem_inter.mp hx).2⟩

/-!
## Definition 8.6: regressive functions

An ordinal-valued function is **regressive** on its domain when
its value is below every nonzero argument. The exception at zero
is necessary: no ordinal is below zero. The definition therefore
does not force the value at zero to be below the ambient cardinal.
Before applying the pressing-down argument we remove zero by a
final-segment club.

## Theorem 8.7: Fodor's theorem

**Statement.** If $f$ is regressive on a stationary subset $S$
of regular uncountable $\kappa$, there are a stationary
$T\subseteq S$ and $\gamma<\kappa$ such that $f$ is
constantly $\gamma$ on $T$.

The conclusion is much stronger than finding two equal values.
It says that one exact value persists on a set which no club can
avoid. The usual name **pressing down** describes the contrast
between pointwise smaller values and a globally stationary fibre.

<details class="proof" markdown="1">
<summary>Proof</summary>

Suppose every fibre with value $\gamma<\kappa$ is
nonstationary. Choose a club $C_\gamma$ avoiding that fibre.
The clubs' diagonal intersection is club. Meet it with $S$ and
with the strict final segment above zero, obtaining $\alpha>0$.
Regressiveness gives $f(\alpha)<\alpha$. The diagonal test
at the earlier index $f(\alpha)$ then puts $\alpha$ in
$C_{f(\alpha)}$, while that club was chosen to avoid the
fibre containing $\alpha$. This contradiction proves the theorem.

The simultaneous selection of the avoiding clubs is exactly where
this proof uses the Axiom of Choice. The formal theorem takes that
principle as an explicit argument and selects from the bounded
carrier $\mathcal P(\kappa)$.

</details>
-/

/-- **Source:** Jech, Chapter 8, Definition 8.6, p.93.
**Definition:** A regressive graph is an ordinal-valued function on the given domain, taking a strictly smaller value at each nonzero argument.
**Rationale:** Separates being a function, being ordinal-valued, and the exceptional zero boundary.
**Formalization:** No codomain restriction is imposed on the otherwise unconstrained value at zero. -/
def IsRegressiveOn (f S : V) : Prop :=
  IsFunction f ∧ dom f = S ∧ (∀ a, a ∈ˢ S → IsOrdinal (value f a)) ∧
    ∀ a, a ∈ˢ S → a ≠ empty → value f a ∈ˢ a

/-- **Source:** Jech, Chapter 8, fibres in the proof of Theorem 8.7, p.93.
**Definition:** A fibre consists of domain members with the specified function value.
**Rationale:** A stationary fibre is the desired constant set.
**Formalization:** Separation constructs the exact internal subset. -/
noncomputable def stationaryFiber (f S g : V) : V := sep S (fun a => value f a = g)

/-- **Source:** Jech, Chapter 8, fibres in Theorem 8.7, p.93.
**Statement:** Fibre membership is domain membership together with equality of the function value.
**Proof:** Expand Separation.
**Formalization:** Does not evaluate an out-of-domain point as a fibre member. -/
theorem mem_stationaryFiber {f S g a : V} :
    a ∈ˢ stationaryFiber f S g ↔ a ∈ˢ S ∧ value f a = g := mem_sep

/-- **Source:** Jech, Chapter 8, Theorem 8.7 (Fodor), p.93.
**Statement:** A regressive function on a stationary subset of a regular uncountable cardinal has a stationary fibre with value below that cardinal.
**Proof:** Select one avoiding club for each nonstationary fibre, then contradict regressiveness at a positive stationary point in their diagonal intersection.
**Formalization:** Uses an actual choice graph into the power set and treats zero by intersecting a final-segment club.
**Axiom note:** Simultaneous club selection uses exactly the explicit AxiomOfChoice premise. -/
theorem fodor_fibre (hAC : AxiomOfChoice V) {k S f : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k)
    (hS : IsStationary k S) (hf : IsRegressiveOn f S) :
    ∃ g, g ∈ˢ k ∧ IsStationary k (stationaryFiber f S g) := by
  classical
  apply Classical.byContradiction
  intro hnone
  have hfail : ∀ g, g ∈ˢ k → ∃ C, C ∈ˢ power k ∧
      (IsClub k C ∧ ∀ a, a ∈ˢ stationaryFiber f S g → ¬ a ∈ˢ C) := by
    intro g hg
    have hn : ¬ IsStationary k (stationaryFiber f S g) := fun h => hnone ⟨g, hg, h⟩
    obtain ⟨C, hC, hav⟩ := (nonstationary_iff_avoidingClub
      (Subset.trans (sep_subset : stationaryFiber f S g ⊆ˢ S) hS.subset)).mp hn
    exact ⟨C, mem_power.mpr hC.subset, hC, hav⟩
  obtain ⟨F, _, hF⟩ := hAC.select k (power k)
    (fun g C => IsClub k C ∧ ∀ a, a ∈ˢ stationaryFiber f S g → ¬ a ∈ˢ C) hfail
  have hd := isClub_diagonalInter hk hu (fun i hi => (hF i hi).1)
  have hkl := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  have hzero : (empty : V) ∈ˢ k := hk.2.1 empty empty_mem_omega
  have ht := isClub_finalSegment hkl hzero
  obtain ⟨a, haS, haBoth⟩ := hS.meets _ (hd.inter ht hk hu)
  have haD := (mem_inter.mp haBoth).1
  have ha0 := (mem_finalSegment.mp (mem_inter.mp haBoth).2).2
  have hfa := hf.2.2.2 a haS (ne_empty_of_mem ha0)
  have hfak := hk.1.ordinal.transitive _ _ (hS.subset a haS) hfa
  exact (hF (value f a) hfak).2 a (mem_stationaryFiber.mpr ⟨haS, rfl⟩)
    ((mem_diagonalInter.mp haD).2 (value f a) hfa)

/-- **Source:** Jech, Chapter 8, Theorem 8.7 in its stated constant-set form, p.93.
**Statement:** There is a stationary subset of the original domain on which the regressive function is constant with a value below the cardinal.
**Proof:** Take the stationary fibre supplied by the stronger fibre theorem.
**Formalization:** Returns the actual subset, its inclusion, and the pointwise equality. -/
theorem fodor (hAC : AxiomOfChoice V) {k S f : V}
    (hk : IsRegularCardinal k) (hu : (omega : V) ∈ˢ k)
    (hS : IsStationary k S) (hf : IsRegressiveOn f S) :
    ∃ T, T ⊆ˢ S ∧ IsStationary k T ∧ ∃ g, g ∈ˢ k ∧ ∀ a, a ∈ˢ T → value f a = g := by
  obtain ⟨g, hg, hT⟩ := fodor_fibre hAC hk hu hS hf
  exact ⟨stationaryFiber f S g, sep_subset, hT, g, hg,
    fun a ha => (mem_stationaryFiber.mp ha).2⟩

/-!
## Equation (8.4): prescribed cofinalities

For an infinite regular cardinal $\lambda<\kappa$, put

$$E^\kappa_\lambda
  =\{\alpha<\kappa:\operatorname{cf}\alpha=\lambda\}.$$

This set is stationary. To meet a given club, construct a strictly
increasing sequence of its points of length $\lambda$. Its
supremum stays below $\kappa$ and belongs to the club. The
cofinality theorem for increasing sequences identifies the
supremum's cofinality with $\operatorname{cf}\lambda=\lambda$.

Thus stationarity occurs at many different cofinalities, not just
at one especially large ordinal type. Distinct cofinality classes
are disjoint. When both $\omega$ and $\omega_1$ are below
$\kappa$, these classes already provide two disjoint stationary
sets. At $\kappa=\omega_1$, a splitting argument is needed
instead; that argument appears in the subsequent results.

<details class="proof" markdown="1">
<summary>Proof of stationarity</summary>

Use the transfinite club thread with every coordinate equal to
the same test club, with domain $\lambda$. Its regular bound
is $\kappa$, and its positive limit supremum is below that
bound. Closedness of the test club puts the supremum back in it.
Strict increase ensures every term is below the supremum. The
thread is therefore an actual increasing cofinal graph from
$\lambda$ to its supremum, so their cofinalities agree.

</details>
-/

/-- **Source:** Jech, Chapter 8, equation (8.4), p.94.
**Definition:** The cofinality class below k consists of exactly those ordinal positions with cofinality l.
**Rationale:** Organizes stationary examples by the length of their shortest cofinal approach.
**Formalization:** The carrier is an actual separated subset; source hypotheses are supplied by the stationarity theorem. -/
noncomputable def cofinalityClass (k l : V) : V := sep k (fun a => cofinality a = l)

/-- **Source:** Jech, Chapter 8, equation (8.4), p.94.
**Statement:** Cofinality-class membership is the ambient bound and the specified cofinality equality.
**Proof:** Expand Separation.
**Formalization:** Reuses the existing canonical cofinality operation. -/
theorem mem_cofinalityClass {k l a : V} :
    a ∈ˢ cofinalityClass k l ↔ a ∈ˢ k ∧ cofinality a = l := mem_sep

/-- **Source:** Jech, Chapter 8, stationarity immediately after equation (8.4), p.94.
**Statement:** Every infinite regular cofinality below a regular cardinal occurs on a stationary set of positions below it.
**Proof:** Thread any test club by a sequence of that regular length, take its bounded supremum, and apply the cofinality equality for nondecreasing cofinal maps.
**Formalization:** The transfinite thread is an internal graph and no simultaneous Choice premise is required. -/
theorem isStationary_cofinalityClass {k l : V} (hk : IsRegularCardinal k)
    (hl : IsRegularCardinal l) (hlk : l ∈ˢ k) : IsStationary k (cofinalityClass k l) := by
  have hlim := infinite_cardinal_isLimit hl.1
    ((ordinal_infinite_iff_omega_subset hl.1.ordinal).mpr hl.2.1)
  have hln : l ≠ empty := ne_empty_of_mem (hl.2.1 empty empty_mem_omega)
  have hzero : (empty : V) ∈ˢ k := hk.2.1 empty empty_mem_omega
  refine ⟨sep_subset, ?_⟩
  intro C hC
  let F := graph l (fun _ => C)
  have hF : ∀ i, i ∈ˢ l → IsClub k (value F i) := by
    intro i hi
    rw [show value F i = C from value_graph_on l _ hi]
    exact hC
  let T := clubThread k F empty
  let f := graph l T
  let b := sequenceSup f
  have ht := clubThread_limit hk hlk hlim hln hzero hF
  have hfc : IsFunctionFrom f l C := by
    apply graph_isFunctionFrom
    intro i hi
    have h := (clubThread_spec hk hlk hzero hF hi).2.1
    rwa [show value F i = C from value_graph_on l _ hi] at h
  have hbC : b ∈ˢ C := hC.toIsClosedIn.sequenceSup_mem hk.1.ordinal hfc hln ht.2.2.2.1
  have hfb : IsFunctionFrom f l b := graph_isFunctionFrom (fun i hi => ht.2.2.2.2 i hi)
  have hcf : cofinality b = l := by
    have he := cofinality_eq_of_nondecreasing ht.2.1 ht.2.2.1 hlim hln
      (show IsCofinalMap f l b from ⟨hfb, rfl⟩) (by
        intro i hi j hj hij
        rw [show value f i = T i from value_graph_on l _ hi,
          show value f j = T j from value_graph_on l _ hj]
        exact (hk.1.ordinal.mem (clubThread_spec hk hlk hzero hF hj).1).subset_of_mem
          (clubThread_strict hk hlk hzero hF hi hj hij))
    exact he.symm.trans hl.2.2
  exact ⟨b, mem_cofinalityClass.mpr ⟨ht.2.2.2.1, hcf⟩, hbC⟩

/-- **Source:** Jech, Chapter 8, disjoint stationary cofinality examples, p.94.
**Statement:** Distinct prescribed cofinalities give disjoint subsets of the ambient ordinal.
**Proof:** A shared point would identify the two cofinalities.
**Formalization:** The disjointness statement is exact emptiness of the internal intersection. -/
theorem cofinalityClass_disjoint {k l m : V} (hlm : l ≠ m) :
    inter (cofinalityClass k l) (cofinalityClass k m) = empty := by
  apply Subset.antisymm ?_ (empty_subset _)
  intro x hx
  have h := mem_inter.mp hx
  exact (hlm ((mem_cofinalityClass.mp h.1).2.symm.trans (mem_cofinalityClass.mp h.2).2)).elim

/-- **Source:** Jech, Chapter 8, size of stationary subsets, pp.93–94.
**Statement:** Every stationary subset of a regular cardinal has the full cardinality of that cardinal.
**Proof:** Stationarity implies unboundedness, and regular unbounded subsets have full size.
**Formalization:** The result supplies an actual internal bijection through Chapter 3's theorem. -/
theorem IsStationary.equinumerous {k S : V} (hS : IsStationary k S)
    (hk : IsRegularCardinal k) : EquinumerousSets S k := by
  have hlim := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  exact regular_unbounded_equinumerous hk (hS.unbounded hlim)

end Jech.Chapter08
