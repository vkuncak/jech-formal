import Jech.Chapter09.ConfigurationProfiles
import Jech.Chapter09.IncreasingSetClosure
import Jech.Chapter05.CardinalArithmeticSmallSubsets
import Jech.Chapter03.FiniteSequenceOrders
import Jech.Chapter05.ContinuumFunction

/-!
# Counting the patterns that must be reflected

The closure step in Erdős–Rado is governed by two cardinal estimates.
Fix an infinite cardinal $\lambda$ and put $\mu=2^\lambda$.
On a set $A$ of size $\mu$, there are at most $\mu$ subsets $C$
with $|C|\le\lambda$. For each such $C$, there are at most $\mu$
color profiles on its fixed finite configurations, provided the
color carrier has size at most $\lambda$.

A **realized profile** on $C$ is the actual graph recording the colors
of $X\cup\{u\}$ for all $X\in[C]^n$, where $u$ is one source point
outside $C$. Only profiles actually realized by such a point need a
witness. They form a Replacement image of the source difference.
Their number is bounded by the complete function space on $[C]^n$.

The support family also records containment in the original coloring
source. This condition ensures that every displayed original coloring
value is in its stated domain, including when the witness rule is
formally evaluated on an arbitrary set during recursion.

<details class="proof" markdown="1">
<summary>The two bounds by the binary power</summary>

An injection $C\to\lambda$ induces an injection from its finite
configurations into the finite subsets of $\lambda$. The latter
carrier has cardinality $\lambda$. Therefore a profile function space
injects into $\lambda^\lambda$, whose cardinality is $2^\lambda$.
This estimate permits empty supports and a zero configuration arity.

For the support family, use the proved count of subsets of size
below a cardinal successor. On a set of size $2^\lambda$, that count
is $(2^\lambda)^\lambda=2^\lambda$. The successor index
$\lambda^+$ is no larger than $2^\lambda$ by Cantor's theorem, so
all hypotheses of the subset-counting result hold. Restricting to
supports inside the original coloring source only decreases the size.

The binary-power identities, finite-subset coding, and subset-counting
bijections are existing internal graph theorems. The explicit AC
premise is retained where their cardinal normalizations and simultaneous
subset enumerations require it.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, reflected supports in the closure claim of Theorem 9.6 and its generalization in Exercise 9.2, pp.111,121.
**Definition:** The eligible supports are subsets of A that lie in the original source k and inject into the size bound l.
**Rationale:** These are exactly the small domains whose realized color patterns need witnesses in the next stage.
**Formalization:** Separation from the actual power set bounds the family; its size comparison is expressed by internal injections. -/
noncomputable def reflectionSupports (k l A : V) : V :=
  sep (power A) (fun C => C ⊆ˢ k ∧ CardinalLE C l)

/-- **Source:** Jech, Chapter 9, support membership in the reflected-pattern construction of Theorem 9.6.
**Statement:** A support belongs to the reflection family exactly when it lies in the current set and the original source and has the prescribed cardinal bound.
**Proof:** Expand Separation and Power Set membership.
**Formalization:** This exposes all domain conditions before any coloring profile is evaluated. -/
theorem mem_reflectionSupports {k l A C : V} :
    C ∈ˢ reflectionSupports k l A ↔ C ⊆ˢ A ∧ C ⊆ˢ k ∧ CardinalLE C l := by
  constructor
  · intro h
    exact ⟨mem_power.mp (mem_sep.mp h).1, (mem_sep.mp h).2⟩
  · rintro ⟨hCA, hCk, hCl⟩
    exact mem_sep.mpr ⟨mem_power.mpr hCA, hCk, hCl⟩

/-- **Source:** Jech, Chapter 9, realized color patterns in the closure claim of Theorem 9.6.
**Definition:** Collect the configuration profiles realized by source points outside the support.
**Rationale:** One witness for each realized profile suffices to match every possible external endpoint on that support.
**Formalization:** This is a Replacement image of an actual internal difference set. -/
noncomputable def realizedConfigurationProfiles (k n f C : V) : V :=
  image (configurationProfile f n C) (diff k C)

/-- **Source:** Jech, Chapter 9, realization witnesses in the proof of Theorem 9.6.
**Statement:** A realized profile has an actual source endpoint outside its support, whose configuration-profile graph equals it.
**Proof:** Unpack Replacement and difference membership.
**Formalization:** The witness concerns equality of whole internal profile graphs, not just a collection of unspecified pointwise choices. -/
theorem mem_realizedConfigurationProfiles {k n f C p : V} :
    p ∈ˢ realizedConfigurationProfiles k n f C ↔
      ∃ u, u ∈ˢ k ∧ ¬ u ∈ˢ C ∧ p = configurationProfile f n C u := by
  constructor
  · intro h
    obtain ⟨u, hu, he⟩ := mem_image.mp h
    exact ⟨u, (mem_diff.mp hu).1, (mem_diff.mp hu).2, he⟩
  · rintro ⟨u, hu, hnot, he⟩
    exact mem_image.mpr ⟨u, mem_diff.mpr ⟨hu, hnot⟩, he⟩

/-- **Source:** Jech, Chapter 9, valid endpoint profiles in the reflected-pattern construction of Theorem 9.6.
**Statement:** A profile on a source subset with a fresh source endpoint is a function into the original color carrier.
**Proof:** Every configuration lies in the source, and its fresh endpoint raises its natural size by one, so the original coloring is evaluated in its exact domain.
**Formalization:** No ordinal comparison between the support and endpoint is imposed; this is the form required by the source's possibly nonincreasing reflected sequence. -/
theorem configurationProfile_function_fresh {k I f n C u : V}
    (hf : IsColoring f k (vsucc n) I) (hn : n ∈ˢ (omega : V))
    (hC : C ⊆ˢ k) (hu : u ∈ˢ k) (hnot : ¬ u ∈ˢ C) :
    IsFunctionFrom (configurationProfile f n C u) (subsetsOfSize C n) I := by
  apply graph_isFunctionFrom
  intro X hX
  have hX' := mem_subsetsOfSize.mp hX
  apply function_value_mem hf
  refine mem_subsetsOfSize.mpr ⟨?_, hasSize_adjoin hX'.2 hn (fun h => hnot (hX'.1 u h))⟩
  intro x hx
  rcases mem_binUnion.mp hx with hx | hx
  · exact hC x (hX'.1 x hx)
  · exact (mem_sing.mp hx).symm ▸ hu

/-- **Source:** Jech, Chapter 9, finite-configuration count in the proof of Theorem 9.6 and Exercise 9.2.
**Statement:** The fixed finite configurations of any set bounded by an infinite cardinal are also bounded by that cardinal.
**Proof:** Direct image under the supplied injection embeds the configuration family into the finite subsets of that cardinal, whose exact size was proved earlier.
**Formalization:** The family injection is an actual graph, and its injectivity follows from the inverse-on-subsets property of the point injection. -/
theorem subsetsOfSize_cardinalLE_infinite {C l n : V} (hl : IsCardinal l)
    (hω : (omega : V) ⊆ˢ l) (hn : n ∈ˢ (omega : V)) (hCl : CardinalLE C l) :
    CardinalLE (subsetsOfSize C n) l := by
  obtain ⟨e, he⟩ := hCl
  have hmap : ∀ X, X ∈ˢ subsetsOfSize C n → image (value e) X ∈ˢ finiteSubsets l := by
    intro X hX
    have hX' := mem_subsetsOfSize.mp hX
    refine mem_finiteSubsets.mpr ⟨?_, finiteSet_image ⟨n, hn, hX'.2⟩ _⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact function_value_mem he.1 (hX'.1 x hx)
  have hinj : CardinalLE (subsetsOfSize C n) (finiteSubsets l) :=
    ⟨graph (subsetsOfSize C n) (fun X => image (value e) X), graph_isInjectionFrom hmap
      (fun X Y hX hY heq => image_injective_on_subsets he
        (mem_subsetsOfSize.mp hX).1 (mem_subsetsOfSize.mp hY).1 heq)⟩
  exact hinj.trans (finiteSubsets_infinite_cardinal hl hω).cardinalLE

/-- **Source:** Jech, Chapter 9, profile-count estimate in Theorem 9.6 and Exercise 9.2, pp.111,121.
**Statement:** With at most l colors and a support of size at most the infinite cardinal l, the realized finite-configuration profiles have size at most two to l.
**Proof:** Place all realized profiles in their exact internal function space, embed its domain and codomain into l, and use the proved binary-power sandwich for l to l functions.
**Formalization:** Empty supports and zero finite arity are included, and the resulting cardinal bound refers to the actual Replacement image of realized graphs. -/
theorem realizedConfigurationProfiles_cardinalLE (hAC : AxiomOfChoice V)
    {k l I f n C : V} (hl : IsCardinal l) (hω : (omega : V) ⊆ˢ l)
    (hf : IsColoring f k (vsucc n) I) (hn : n ∈ˢ (omega : V))
    (hI : CardinalLE I l) (hCk : C ⊆ˢ k) (hCl : CardinalLE C l) :
    CardinalLE (realizedConfigurationProfiles k n f C) (continuum hAC l) := by
  have hsub : realizedConfigurationProfiles k n f C ⊆ˢ functionSet (subsetsOfSize C n) I := by
    intro p hp
    obtain ⟨u, hu, hnot, rfl⟩ := mem_realizedConfigurationProfiles.mp hp
    exact mem_functionSet.mpr (configurationProfile_function_fresh hf hn hCk hu hnot)
  have hdom := subsetsOfSize_cardinalLE_infinite hl hω hn hCl
  have h2 : CardinalLE (vsucc (vsucc empty) : V) l :=
    cardinalLE_of_subset (Subset.trans (ordinal_omega.subset_of_mem (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega))) hω)
  have hbinary := power_equinumerous_binary_of_bounds hl hω h2 (cardinal_lt_binary_power l).1
  have hexp : CardinalLE (functionSet (subsetsOfSize C n) l) (functionSet l l) :=
    cardinalPower_mono_exponent_nonempty_base (ne_empty_of_mem (hω _ empty_mem_omega)) hdom
  exact (cardinalLE_of_subset hsub).trans ((cardinalPower_mono_base hI).trans
    (hexp.trans (hbinary.cardinalLE.trans
      (cardinality_equinumerous hAC (cardinalPowerCarrier (vsucc (vsucc empty)) l)).cardinalLE)))

/-- **Source:** Jech, Chapter 9, support-count estimate in Theorem 9.6 and Exercise 9.2, pp.111,121.
**Statement:** On a set of size two to an infinite cardinal l, the eligible supports of size at most l also have size at most two to l.
**Proof:** Bound them by all subsets of size below l-successor, apply the exact subset-counting theorem, and collapse the power of two to l raised to l back to two to l.
**Formalization:** Every support family is internal; explicit AC is retained for the subset-enumeration cardinal theorem. -/
theorem reflectionSupports_cardinalLE (hAC : AxiomOfChoice V) {k l A : V}
    (hl : IsCardinal l) (hω : (omega : V) ⊆ˢ l)
    (hA : EquinumerousSets A (continuum hAC l)) :
    CardinalLE (reflectionSupports k l A) (continuum hAC l) := by
  have hm := continuum_isCardinal hAC l
  have hlm := cardinal_lt_continuum hAC hl
  have hls : l ⊆ˢ cardinalSuccessor l :=
    (cardinalSuccessor_isCardinal l).ordinal.subset_of_mem (cardinalSuccessor_gt hl.ordinal)
  have hsA : CardinalLE (cardinalSuccessor l) A :=
    (cardinalLE_of_subset (cardinalSuccessor_minimal hm hlm)).trans hA.symm.cardinalLE
  have h2A : CardinalLE (vsucc (vsucc empty) : V) A :=
    (cardinalLE_of_subset (Subset.trans (ordinal_omega.subset_of_mem (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega)))
      (Subset.trans hω (hm.ordinal.subset_of_mem hlm)))).trans hA.symm.cardinalLE
  have hApow : CardinalLE A (cardinalPowerCarrier (vsucc (vsucc empty)) l) :=
    hA.cardinalLE.trans (cardinality_equinumerous hAC (cardinalPowerCarrier (vsucc (vsucc empty)) l)).symm.cardinalLE
  have hAn : A ≠ empty := by
    obtain ⟨e, he⟩ := hA.symm
    have hz := function_value_mem he.1 (hm.ordinal.transitive _ _ hlm (hω _ empty_mem_omega))
    exact ne_empty_of_mem hz
  have hcount := cardinality_smallCardinalSubsets hAC (cardinalSuccessor_isCardinal l)
    (Subset.trans hω hls) hsA
  rw [cardinalPowBelow_successor hAC hAn hl,
    cardinalPow_eq_binary_of_bounds hAC hl hω h2A hApow] at hcount
  have hsupport : reflectionSupports k l A ⊆ˢ smallCardinalSubsets hAC A (cardinalSuccessor l) := by
    intro C hC
    have h := mem_reflectionSupports.mp hC
    apply (mem_smallCardinalSubsets hAC).mpr
    refine ⟨h.1, ?_⟩
    exact mem_hartogs_iff.mpr ⟨(cardinality_isCardinal hAC C).ordinal,
      (cardinality_equinumerous hAC C).symm.cardinalLE.trans h.2.2⟩
  have he := cardinality_equinumerous hAC (smallCardinalSubsets hAC A (cardinalSuccessor l))
  rw [hcount] at he
  exact (cardinalLE_of_subset hsupport).trans he.cardinalLE

end Jech.Chapter09
