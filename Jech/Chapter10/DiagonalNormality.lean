import Jech.Chapter10.NormalMeasureConstruction

/-!
# The diagonal function characterizes normality

## Exercise 10.5

**Statement.** A cardinal measure $U$ on an uncountable
cardinal $\kappa$ is normal if and only if the diagonal function
$d(\alpha)=\alpha$ is the least function, modulo $U$, among
those above every constant modulo $U$.

Here “least” concerns equivalence classes of functions. Two
different function graphs can agree on a large set and hence
represent the same least class. We first prove the comparison
form of the assertion, and then state the exercise with the
actual family of unbounded classes and the Chapter 2 leastness
predicate.

The exercise explains when the normalization construction of
Theorem 10.20 can leave the measure in its original position.
For a normal measure the identity graph already has the
minimality needed in that construction, and pushing forward
along the identity gives the original measure.

<details class="proof" markdown="1">
<summary>Solution of Exercise 10.5</summary>

Suppose first that $U$ is normal and $g<_U d$. The set
$A=\{\alpha:g(\alpha)<\alpha\}$ is large. Restrict $g$ to
this actual set. It is regressive there, so normality gives
a large constant fibre. The same fibre is contained in a
constant fibre of the original function, making that fibre
large as well. A function constant on a large set cannot also
be above that constant on a large set. Thus no unbounded
function is below $d$. Trichotomy modulo $U$ makes $d$
least among all unbounded functions.

Conversely, suppose $d$ is least among unbounded functions.
Every $g<_U d$ fails to be unbounded; otherwise leastness and
the strict order laws would contradict that comparison.
The bounded-function lemma therefore gives a large constant
fibre for every such $g$. Apply the proved normality argument
of Theorem 10.20 with normalizing function $d$. Its pushforward
is normal, and the exact inverse-image calculation for the
identity graph identifies that pushforward with $U$.

Finally, image membership and the established representative
bridges identify this comparison statement with literal
leastness of the diagonal class in the actual family of
unbounded classes. No new choice of representatives is used.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, incompatible constant and unbounded behaviour in Exercise 10.5, p.137.
**Statement:** A carrier function with a large constant fibre cannot dominate all constants modulo a proper filter.
**Proof:** Intersect that fibre with the event above the same constant and contradict ordinal irreflexivity.
**Formalization:** The fibre value is explicitly a member of the ordinal carrier. -/
theorem large_constant_fibre_not_dominating {U k f c : V} (hk : IsOrdinal k)
    (hU : IsFilterOn U k) (hc : c ∈ˢ k) (hlarge : stationaryFiber f k c ∈ˢ U) :
    ¬ MeasureDominatesConstants U k f := by
  intro hd
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr
    (hU.member_ne_empty (hU.inter_mem hlarge (hd c hc)))
  have he := (mem_stationaryFiber.mp (mem_inter.mp ha).1).2
  have hlt := (mem_sep.mp (mem_inter.mp ha).2).2
  rw [he] at hlt
  exact (hk.mem hc).not_mem_self hlt

/-- **Source:** Jech, Chapter 10, normality implies diagonal minimality in Exercise 10.5, p.137.
**Statement:** Every carrier function below the diagonal modulo a normal measure has a large constant fibre.
**Proof:** Its strict-diagonal event is large; the value graph restricted to that event is regressive, so normality supplies a large fibre.
**Formalization:** Constructs the restricted regressive graph and transfers its actual fibre to the original full-domain graph. -/
theorem IsNormalMeasure.predecessor_diagonal_constant {U k f : V}
    (hU : IsNormalMeasure U k) (hk : IsOrdinal k) (hf : IsFunctionFrom f k k)
    (hlt : MeasureFunctionLT U k f (graph k (fun a => a))) :
    ∃ c, c ∈ˢ k ∧ stationaryFiber f k c ∈ˢ U := by
  let A := measureLTSet k f (graph k (fun a => a))
  let G := graph A (value f)
  have hA : A ∈ˢ U := hlt
  have hG : IsRegressiveOn G A := by
    refine ⟨graph_isFunction _ _, dom_graph _ _, ?_, ?_⟩
    · intro a ha
      rw [show value G a = value f a from value_graph_on A _ ha]
      exact hk.mem (function_value_mem hf (mem_sep.mp ha).1)
    · intro a ha _
      rw [show value G a = value f a from value_graph_on A _ ha]
      have hd := mem_sep.mp ha
      rw [value_graph_on k (fun a => a) hd.1] at hd
      exact hd.2
  obtain ⟨c, hc⟩ := hU.regressive_fibre hk hA hG
  have hlarge : stationaryFiber f k c ∈ˢ U := by
    apply hU.upwards hc sep_subset
    intro a ha
    have hv := mem_stationaryFiber.mp ha
    have he := hv.2
    rw [show value G a = value f a from value_graph_on A _ hv.1] at he
    exact mem_stationaryFiber.mpr ⟨(mem_sep.mp hv.1).1, he⟩
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr (hU.member_ne_empty hlarge)
  have hd := mem_stationaryFiber.mp ha
  exact ⟨c, hd.2 ▸ function_value_mem hf hd.1, hlarge⟩

/-- **Source:** Jech, Chapter 10, identity pushforward in Exercise 10.5, p.137.
**Statement:** Pushing a filter forward along the actual identity graph gives exactly the original filter.
**Proof:** For every carrier subset, its inverse image under the identity graph is itself.
**Formalization:** The equality compares actual internal filter families, not isomorphic presentations. -/
theorem pushforward_identity_filter {U k : V} (hU : IsFilterOn U k) :
    pushforwardFilter (graph k (fun a => a)) U k = U := by
  have hf : IsFunctionFrom (graph k (fun a => a)) k k :=
    graph_isFunctionFrom (fun _ ha => ha)
  have hpre : ∀ A, A ⊆ˢ k → inverseImage (graph k (fun a => a)) A = A := by
    intro A hA
    apply ext
    intro a
    constructor
    · intro ha
      have h := (preimage_mem_iff hf).mp ha
      rw [value_graph_on k (fun a => a) h.1] at h
      exact h.2
    · intro ha
      apply (preimage_mem_iff hf).mpr
      exact ⟨hA a ha, (value_graph_on k (fun a => a) (hA a ha)).symm ▸ ha⟩
  apply ext
  intro A
  constructor
  · intro h
    have hd := mem_pushforwardFilter.mp h
    rw [hpre A hd.1] at hd
    exact hd.2
  · intro h
    apply mem_pushforwardFilter.mpr
    refine ⟨hU.mem_subset h, ?_⟩
    rw [hpre A (hU.mem_subset h)]
    exact h

/-- **Source:** Jech, Chapter 10, comparison form of Exercise 10.5, p.137.
**Statement:** A cardinal measure on an infinite cardinal is normal exactly when the diagonal dominates all constants and is below or equivalent to every dominating function.
**Proof:** Use regressive fibres in one direction; in the other, minimality excludes unbounded predecessors, whose large constant fibres make the identity pushforward normal.
**Formalization:** Strict comparisons and equivalence are the previously proved representative relations.
**Axiom note:** No additional Choice is required for this characterization. -/
theorem normalMeasure_iff_diagonal_least {U k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hU : IsCardinalMeasure U k) :
    IsNormalMeasure U k ↔
      MeasureDominatesConstants U k (graph k (fun a => a)) ∧
      ∀ f, IsFunctionFrom f k k → MeasureDominatesConstants U k f →
        MeasureFunctionEq U k (graph k (fun a => a)) f ∨
        MeasureFunctionLT U k (graph k (fun a => a)) f := by
  have hd : IsFunctionFrom (graph k (fun a => a)) k k := graph_isFunctionFrom (fun _ ha => ha)
  constructor
  · intro hn
    refine ⟨diagonal_dominates_constants hk hω hU, ?_⟩
    intro f hf hdom
    rcases measureFunction_trichotomy hk.ordinal hU.toIsUltrafilterOn hd hf with h | h | h
    · exact Or.inr h
    · exact Or.inl h
    · obtain ⟨c, hc, hlarge⟩ := hn.predecessor_diagonal_constant hk.ordinal hf h
      exact (large_constant_fibre_not_dominating hk.ordinal hU.toIsFilterOn hc hlarge hdom).elim
  · rintro ⟨hdom, hleast⟩
    have hmin : ∀ g, IsFunctionFrom g k k →
        MeasureFunctionLT U k g (graph k (fun a => a)) →
        ∃ c, c ∈ˢ k ∧ stationaryFiber g k c ∈ˢ U := by
      intro g hg hgd
      rcases cardinalMeasure_constant_or_unbounded hk hω hU hg with h | h
      · exact h
      · rcases hleast g hg h with he | hlt
        · have hdd := (measureFunctionLT_congr hU.toIsFilterOn
            (measureFunctionEq_symm he) (measureFunctionEq_refl hU.toIsFilterOn _)).mp hgd
          exact (measureFunctionLT_irrefl hk.ordinal hU.toIsFilterOn hd hdd).elim
        · exact (measureFunctionLT_irrefl hk.ordinal hU.toIsFilterOn hd
            (measureFunctionLT_trans hk.ordinal hU.toIsFilterOn hd hlt hgd)).elim
    have hn := normalMeasure_of_minimal_dominating hk (hω empty empty_mem_omega) hU hd hdom hmin
    rw [pushforward_identity_filter hU.toIsFilterOn] at hn
    exact hn

/-- **Source:** Jech, Chapter 10, the least-class family in Exercise 10.5, p.137.
**Definition:** The actual family of equivalence classes represented by functions above every constant.
**Rationale:** Supplies the exact set in which the diagonal class is asserted to be least.
**Formalization:** Uses the Replacement image of the actual separated function family. -/
noncomputable def unboundedMeasureClasses (U k : V) : V :=
  image (measureFunctionClass U k) (unboundedMeasureFunctions U k)

/-- **Source:** Jech, Chapter 10, Exercise 10.5, p.137.
**Statement:** A cardinal measure on an uncountable cardinal is normal exactly when the actual diagonal class is the least member of the actual family of unbounded classes.
**Proof:** Convert the proved representative comparison characterization through the class-equality and class-order bridges.
**Formalization:** Uses Chapter 2's literal least-member predicate on an internal set of classes.
**Axiom note:** No additional Choice or least-class witness is assumed. -/
theorem exercise_10_5 {U k : V} (hk : IsCardinal k) (hω : (omega : V) ∈ˢ k)
    (hU : IsCardinalMeasure U k) :
    IsNormalMeasure U k ↔ IsLeastIn (MeasureClassLT U k) (unboundedMeasureClasses U k)
      (measureFunctionClass U k (graph k (fun a => a))) := by
  have hd : IsFunctionFrom (graph k (fun a => a)) k k := graph_isFunctionFrom (fun _ ha => ha)
  have hωs := hk.ordinal.subset_of_mem hω
  constructor
  · intro hn
    have h := (normalMeasure_iff_diagonal_least hk hωs hU).mp hn
    refine ⟨mem_image.mpr ⟨graph k (fun a => a),
      mem_sep.mpr ⟨mem_functionSet.mpr hd, h.1⟩, rfl⟩, ?_⟩
    intro X hX
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hX
    have hfd := mem_sep.mp hf
    have hff := mem_functionSet.mp hfd.1
    rcases h.2 f hff hfd.2 with he | hlt
    · exact Or.inl ((measureFunctionClass_eq_iff hU.toIsFilterOn hd hff).mpr he).symm
    · exact Or.inr ((measureClassLT_iff hU.toIsFilterOn hd hff).mpr hlt)
  · intro hleast
    apply (normalMeasure_iff_diagonal_least hk hωs hU).mpr
    refine ⟨diagonal_dominates_constants hk hωs hU, ?_⟩
    intro f hf hdom
    have hX : measureFunctionClass U k f ∈ˢ unboundedMeasureClasses U k :=
      mem_image.mpr ⟨f, mem_sep.mpr ⟨mem_functionSet.mpr hf, hdom⟩, rfl⟩
    rcases hleast.2 _ hX with he | hlt
    · exact Or.inl ((measureFunctionClass_eq_iff hU.toIsFilterOn hd hf).mp he.symm)
    · exact Or.inr ((measureClassLT_iff hU.toIsFilterOn hd hf).mp hlt)

end Jech.Chapter10

