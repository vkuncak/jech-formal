import Jech.Chapter04.BaireSpace
import Jech.Chapter04.BaireCategory

/-!
# Baire category for sequence space

## Meeting countably many dense open requirements

The Baire Category theorem holds for Baire space itself: the
intersection of an internal omega sequence of dense open subsets
is dense. In particular, it meets every prescribed finite-prefix
cylinder. The mechanism is especially transparent for sequences.
Starting from a finite prefix, extend it to a longer prefix whose
whole cylinder lies in the first dense open set. Repeat for the next
requirement, preserving all previously assigned entries. The union
of these compatible finite prefixes is an infinite sequence meeting
every requirement.

Density guarantees that the current cylinder meets the next open
set, and openness gives a smaller cylinder around a point of that
intersection. The prefix can be lengthened further, so every step
assigns at least one new coordinate. This ensures that the union
has domain exactly omega.

There are only countably many finite natural sequences. Fix one
enumeration of them and at each step take the least index naming
a successful extension. The recursion therefore has a uniquely
specified next stage. The proof does not infer countable choice
from the existence of unrelated witnesses at the separate stages.

<details class="proof" markdown="1">
<summary>Proof by increasing finite prefixes</summary>

Given a prefix $s$ and a dense open set $U$, choose a point of
$O(s)\cap U$ only to prove that a successful extension exists.
Openness supplies one of that point's prefix cylinders inside $U$.
Lengthen the prefix to include both $s$ and one position beyond
the length of $s$. A fixed enumeration of all finite sequences now
has a least index for an extension with these properties.

Recursion on omega, carrying a stage counter together with the
current prefix, forms a sequence of increasing finite graphs. At
stage $n$ its domain has length at least $n$. Their union is a
function because any two of its ordered pairs occur together in
a later finite graph. Its domain is omega, and its values are
natural. It extends every stage, so membership in the cylinder
chosen at stage $n+1$ places it in the $n$-th dense open set.
Starting inside an arbitrary nonempty open set proves density of
the intersection.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, Baire Category theorem for Baire space, p.42.
**Definition:** A successful cylinder refinement is a finite extension
whose domain grows by at least one and whose whole cylinder lies in
the required open set.
**Rationale:** The two conditions ensure totality of the final union
and satisfaction of the current requirement.
**Formalization:** All sequences, domains, and cylinders are actual internal sets. -/
def IsCylinderRefinement (U s t : V) : Prop :=
  t ∈ˢ finiteSequences (omega : V) ∧ s ⊆ˢ t ∧
    vsucc (dom s) ⊆ˢ dom t ∧ baireCylinder t ⊆ˢ U

private theorem prefix_mono (f : V) {m n : V} (h : m ⊆ˢ n) :
    bairePrefix f m ⊆ˢ bairePrefix f n := by
  intro p hp
  have hp' := mem_sep.mp hp
  apply mem_sep.mpr
  refine ⟨hp'.1, ?_⟩
  obtain ⟨x, y, he, hx⟩ := hp'.2
  exact ⟨x, y, he, h x hx⟩

/-- **Source:** Jech, Chapter 4, extension step in the Baire-space category proof, p.42.
**Statement:** A finite prefix has a successful refinement for every
dense open requirement.
**Proof:** Meet the current cylinder, take a prefix neighborhood in
the required open set, and lengthen it beyond the old domain.
**Formalization:** This existential result justifies subsequent least-index selection. -/
theorem cylinder_refinement_exists {U s : V}
    (hU : U ∈ˢ (baireTopology : V))
    (hdense : IsTopologicallyDense baireTopology baireSpace U)
    (hs : s ∈ˢ finiteSequences (omega : V)) :
    ∃ t, IsCylinderRefinement U s t := by
  have hne := nonempty_iff_ne_empty.mp (baireCylinder_inhabited hs)
  obtain ⟨f, hfC, hfU⟩ := hdense.2 _ (baireCylinder_open hs) hne
  have hf := (mem_baireCylinder.mp hfC).1
  have hsf := (mem_baireCylinder.mp hfC).2
  obtain ⟨k, hk, hCU⟩ := baire_open_prefix hU hfU
  obtain ⟨m, hm, hsm⟩ := mem_finiteSequences.mp hs
  let N := ordinalMax k (vsucc m)
  have hN : N ∈ˢ (omega : V) :=
    (ordinalMax_mem_iff (ordinal_natural hk) (ordinal_natural (vsucc_mem_omega hm))
      ordinal_omega).mpr ⟨hk, vsucc_mem_omega hm⟩
  have hkN : k ⊆ˢ N := fun _ hi => mem_binUnion.mpr (Or.inl hi)
  have hmN : vsucc m ⊆ˢ N := fun _ hi => mem_binUnion.mpr (Or.inr hi)
  have ht := bairePrefix_function hf hN
  refine ⟨bairePrefix f N, bairePrefix_mem hf hN, ?_, ?_, ?_⟩
  · apply (function_subset_iff hsm.1 ht.1).mpr
    refine ⟨?_, ?_⟩
    · rw [hsm.2.1, ht.2.1]
      exact fun i hi => hmN i (mem_vsucc.mpr (Or.inl hi))
    · intro i hi
      have hiN := hmN i (mem_vsucc.mpr (Or.inl (hsm.2.1 ▸ hi)))
      rw [bairePrefix_value hf hN hiN]
      exact ((function_subset_iff hsm.1 (mem_baireSpace.mp hf).1).mp hsf).2 i hi
  · rw [hsm.2.1, ht.2.1]
    exact hmN
  · exact Subset.trans (baireCylinder_antitone (prefix_mono f hkN)) hCU

/-- **Source:** Jech, Chapter 4, canonical selections for Baire category, p.42.
**Definition:** The next prefix is the first successfully refining
finite sequence in the fixed omega enumeration.
**Rationale:** The rule is determined by the current prefix and open requirement.
**Formalization:** Ordinal least selection is evaluated only after existence is established. -/
noncomputable def baireCylinderChoice (U e s : V) : V :=
  value e (ordinalLeast omega (fun n => IsCylinderRefinement U s (value e n)))

/-- **Source:** Jech, Chapter 4, least successful prefix selection, p.42.
**Statement:** The selected prefix is a successful refinement when the
enumeration reaches all finite natural sequences.
**Proof:** The refinement existence theorem supplies a sequence and
surjectivity supplies a successful code; leastness preserves its property.
**Formalization:** A single supplied enumeration replaces an arbitrary family of choices. -/
theorem baireCylinderChoice_spec {U e s : V}
    (hU : U ∈ˢ (baireTopology : V))
    (hdense : IsTopologicallyDense baireTopology baireSpace U)
    (he : IsFunctionOnto e omega (finiteSequences (omega : V)))
    (hs : s ∈ˢ finiteSequences (omega : V)) :
    IsCylinderRefinement U s (baireCylinderChoice U e s) := by
  obtain ⟨t, ht⟩ := cylinder_refinement_exists hU hdense hs
  obtain ⟨n, hn, hnt⟩ := surjection_value_surjective he ht.1
  exact (ordinalLeast_spec ordinal_omega
    (fun i => IsCylinderRefinement U s (value e i)) ⟨n, hn, hnt.symm ▸ ht⟩).2.1

/-- **Source:** Jech, Chapter 4, finite-prefix recursion for Baire category, p.42.
**Definition:** A transition advances the counter and selects the next
prefix for the open set named at that counter.
**Rationale:** One paired state records the stage and the finite approximation.
**Formalization:** Both the requirement sequence and finite-sequence enumeration are internal graphs. -/
noncomputable def baireCylinderStep (F e z : V) : V :=
  kpair (vsucc (pairFirst z))
    (baireCylinderChoice (value F (pairFirst z)) e (pairSecond z))

/-- **Source:** Jech, Chapter 4, omega recursion in the Baire-space category proof, p.42.
**Definition:** The state sequence iterates the canonical transition
from counter zero and the given initial prefix.
**Rationale:** Collects all finite approximations in one internal set.
**Formalization:** Uses the proved omega recursion theorem. -/
noncomputable def baireCylinderStates (F e s : V) : V :=
  omegaIteration (baireCylinderStep F e) (kpair empty s)

/-- **Source:** Jech, Chapter 4, recursion bookkeeping for Baire category, p.42.
**Statement:** The first component of the stage-n state is n.
**Proof:** Apply the zero and successor equations by natural induction.
**Formalization:** The stage is an internal natural ordinal. -/
theorem baireCylinderStates_counter (F e s : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    pairFirst (value (baireCylinderStates F e s) n) = n := by
  apply natural_induction (fun n => pairFirst (value (baireCylinderStates F e s) n) = n) _ _ hn
  · rw [baireCylinderStates, omegaIteration_zero, pairFirst_kpair]
  · intro n hn ih
    change pairFirst (value (omegaIteration _ _) (vsucc n)) = _
    rw [omegaIteration_succ _ _ hn]
    change pairFirst (kpair (vsucc (pairFirst (value (baireCylinderStates F e s) n))) _) = _
    rw [pairFirst_kpair, ih]

/-- **Source:** Jech, Chapter 4, finite approximations in Baire category, p.42.
**Definition:** The selected prefix at a stage is the second state component.
**Rationale:** The counter serves only to identify the next requirement.
**Formalization:** Evaluation is used on the internal omega domain. -/
noncomputable def baireCylinderAt (F e s n : V) : V :=
  pairSecond (value (baireCylinderStates F e s) n)

/-- **Source:** Jech, Chapter 4, initial cylinder for Baire category, p.42.
**Statement:** Stage zero has the prescribed initial prefix.
**Proof:** Evaluate the initial state.
**Formalization:** Retains the initial test neighborhood explicitly. -/
theorem baireCylinderAt_zero (F e s : V) : baireCylinderAt F e s empty = s := by
  rw [baireCylinderAt, baireCylinderStates, omegaIteration_zero, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, successive cylinder choices, p.42.
**Statement:** Each next stage is the canonical refinement for the current dense open set.
**Proof:** Evaluate the transition and its already identified stage counter.
**Formalization:** The equality gives the exact recursive choice rule. -/
theorem baireCylinderAt_succ (F e s : V) {n : V} (hn : n ∈ˢ (omega : V)) :
    baireCylinderAt F e s (vsucc n) =
      baireCylinderChoice (value F n) e (baireCylinderAt F e s n) := by
  change pairSecond (value (omegaIteration _ _) (vsucc n)) = _
  rw [omegaIteration_succ _ _ hn]
  change pairSecond (kpair _ (baireCylinderChoice
    (value F (pairFirst (value (baireCylinderStates F e s) n))) e
    (baireCylinderAt F e s n))) = _
  rw [pairSecond_kpair, baireCylinderStates_counter F e s hn]

section CategoryConstruction

variable {F e s : V}
variable (hF : IsFunctionFrom F omega baireTopology)
variable (hdense : ∀ n, n ∈ˢ (omega : V) →
  IsTopologicallyDense baireTopology baireSpace (value F n))
variable (he : IsFunctionOnto e omega (finiteSequences (omega : V)))
variable (hs : s ∈ˢ finiteSequences (omega : V))
include hF hdense he hs

/-- **Source:** Jech, Chapter 4, finite-prefix invariant for Baire category, p.42.
**Statement:** Every selected stage is a finite natural sequence.
**Proof:** The initial sequence is finite, and each successful refinement is finite.
**Formalization:** The iteration stays in the fixed internal finite-sequence carrier. -/
theorem baireCylinderAt_finite {n : V} (hn : n ∈ˢ (omega : V)) :
    baireCylinderAt F e s n ∈ˢ finiteSequences (omega : V) := by
  apply natural_induction (fun n => baireCylinderAt F e s n ∈ˢ finiteSequences omega) _ _ hn
  · rwa [baireCylinderAt_zero]
  · intro n hn ih
    rw [baireCylinderAt_succ F e s hn]
    exact (baireCylinderChoice_spec (function_value_mem hF hn) (hdense n hn) he ih).1

/-- **Source:** Jech, Chapter 4, refinement invariant for Baire category, p.42.
**Statement:** Each successor stage extends the current stage, grows
its domain, and has its cylinder inside the current required open set.
**Proof:** Apply the least-choice specification to the current finite stage.
**Formalization:** Gives the inclusion and length invariants used by the union proof. -/
theorem baireCylinderAt_refines {n : V} (hn : n ∈ˢ (omega : V)) :
    IsCylinderRefinement (value F n) (baireCylinderAt F e s n)
      (baireCylinderAt F e s (vsucc n)) := by
  rw [baireCylinderAt_succ F e s hn]
  exact baireCylinderChoice_spec (function_value_mem hF hn) (hdense n hn) he
    (baireCylinderAt_finite hF hdense he hs hn)

/-- **Source:** Jech, Chapter 4, compatible finite approximations, p.42.
**Statement:** An earlier selected prefix is a subgraph of every later prefix.
**Proof:** Iterate the successor-extension inclusion by ordinary natural induction.
**Formalization:** The numeral bridge faithfully names the internal natural stages. -/
theorem baireCylinderAt_mono {m n : Nat} (hmn : m ≤ n) :
    baireCylinderAt F e s (vnat m) ⊆ˢ baireCylinderAt F e s (vnat n) := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hmn
    exact Subset.refl _
  | succ n ih =>
    rcases Nat.le_or_eq_of_le_succ hmn with h | h
    · exact Subset.trans (ih h)
        (baireCylinderAt_refines hF hdense he hs (vnat_mem_omega n)).2.1
    · subst m
      exact Subset.refl _

/-- **Source:** Jech, Chapter 4, exhaustion of coordinates in Baire category, p.42.
**Statement:** The stage-n prefix has domain length at least n.
**Proof:** Each successful refinement includes the successor of the preceding domain.
**Formalization:** The lower bound ensures exact omega domain for the final union. -/
theorem baireCylinderAt_domain_long (n : Nat) :
    vnat n ⊆ˢ dom (baireCylinderAt F e s (vnat n)) := by
  induction n with
  | zero => exact empty_subset _
  | succ n ih =>
    have hn := vnat_mem_omega (V := V) n
    have hstage := baireCylinderAt_finite hF hdense he hs hn
    have hnext := (baireCylinderAt_refines hF hdense he hs hn).2.2.1
    change vsucc (vnat n) ⊆ˢ dom (baireCylinderAt F e s (vsucc (vnat n)))
    apply Subset.trans ?_ hnext
    intro i hi
    rcases mem_vsucc.mp hi with hi | rfl
    · exact mem_vsucc.mpr (Or.inl (ih i hi))
    · obtain ⟨m, hm, hsm⟩ := mem_finiteSequences.mp hstage
      have hsub : vnat n ⊆ˢ m := hsm.2.1 ▸ ih
      rcases ((ordinal_natural hn).subset_iff (ordinal_natural hm)).mp hsub with h | h
      · rw [hsm.2.1, h]
        exact self_mem_vsucc _
      · exact mem_vsucc.mpr (Or.inl (hsm.2.1.symm ▸ h))

end CategoryConstruction

/-- **Source:** Jech, Chapter 4, common point in the Baire-space category proof, p.42.
**Definition:** The category point is the union of the canonically chosen finite prefixes.
**Rationale:** Compatible finite information specifies an infinite sequence.
**Formalization:** Replacement on omega followed by Union forms the actual graph. -/
noncomputable def baireCategoryPoint (F e s : V) : V :=
  sUnion (image (baireCylinderAt F e s) omega)

private theorem mem_categoryPoint {F e s p : V} : p ∈ˢ baireCategoryPoint F e s ↔
    ∃ n, n ∈ˢ (omega : V) ∧ p ∈ˢ baireCylinderAt F e s n := by
  constructor
  · intro hp
    obtain ⟨a, ha, hp⟩ := mem_sUnion.mp hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ha
    exact ⟨n, hn, hp⟩
  · rintro ⟨n, hn, hp⟩
    exact mem_sUnion.mpr ⟨_, mem_image.mpr ⟨n, hn, rfl⟩, hp⟩

/-- **Source:** Jech, Chapter 4, infinite sequence in the Baire-space category proof, p.42.
**Statement:** The union of the chosen prefixes is a Baire point.
**Proof:** A later stage contains any two proposed graph values,
growing domains exhaust omega, and each stage has natural values.
**Formalization:** Verifies functionality, exact domain, and range containment. -/
theorem baireCategoryPoint_mem {F e s : V}
    (hF : IsFunctionFrom F omega baireTopology)
    (hdense : ∀ n, n ∈ˢ (omega : V) →
      IsTopologicallyDense baireTopology baireSpace (value F n))
    (he : IsFunctionOnto e omega (finiteSequences (omega : V)))
    (hs : s ∈ˢ finiteSequences (omega : V)) :
    baireCategoryPoint F e s ∈ˢ (baireSpace : V) := by
  have hstage : ∀ n, n ∈ˢ (omega : V) →
      IsFunctionFrom (baireCylinderAt F e s n) (dom (baireCylinderAt F e s n)) omega := by
    intro n hn
    obtain ⟨_, _, ht⟩ := mem_finiteSequences.mp (baireCylinderAt_finite hF hdense he hs hn)
    exact ⟨ht.1, rfl, ht.2.2⟩
  apply mem_baireSpace.mpr
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨n, hn, hp⟩ := mem_categoryPoint.mp hp
    exact (hstage n hn).1.1 p hp
  · intro i y z hy hz
    obtain ⟨n, hn, hy⟩ := mem_categoryPoint.mp hy
    obtain ⟨m, hm, hz⟩ := mem_categoryPoint.mp hz
    obtain ⟨n, rfl⟩ := mem_omega_iff.mp hn
    obtain ⟨m, rfl⟩ := mem_omega_iff.mp hm
    rcases Nat.le_total n m with h | h
    · exact (hstage _ (vnat_mem_omega m)).1.2 i y z
        (baireCylinderAt_mono hF hdense he hs h _ hy) hz
    · exact (hstage _ (vnat_mem_omega n)).1.2 i y z hy
        (baireCylinderAt_mono hF hdense he hs h _ hz)
  · apply ext
    intro i
    constructor
    · intro hi
      obtain ⟨y, hy⟩ := mem_dom.mp hi
      obtain ⟨n, hn, hy⟩ := mem_categoryPoint.mp hy
      obtain ⟨m, hm, ht⟩ :=
        mem_finiteSequences.mp (baireCylinderAt_finite hF hdense he hs hn)
      exact ordinal_omega.transitive _ _ hm (ht.2.1 ▸ mem_dom.mpr ⟨y, hy⟩)
    · intro hi
      obtain ⟨n, rfl⟩ := mem_omega_iff.mp hi
      have hdom := baireCylinderAt_domain_long hF hdense he hs (n + 1)
        _ (self_mem_vsucc (vnat n))
      exact mem_dom.mpr ⟨_, mem_categoryPoint.mpr ⟨vnat (n + 1), vnat_mem_omega _,
        pair_value_mem (hstage _ (vnat_mem_omega (n + 1))).1 hdom⟩⟩
  · intro y hy
    obtain ⟨i, hi⟩ := mem_ran.mp hy
    obtain ⟨n, hn, hi⟩ := mem_categoryPoint.mp hi
    exact (hstage n hn).2.2 y (mem_ran.mpr ⟨i, hi⟩)

/-- **Source:** Jech, Chapter 4, simultaneous dense open requirements, p.42.
**Statement:** The constructed point lies in the starting cylinder and
in every dense open set in the given omega sequence.
**Proof:** The union extends stage zero and every successor stage;
each successor cylinder was chosen inside its corresponding requirement.
**Formalization:** Returns properties of the specified internal union graph. -/
theorem baireCategoryPoint_spec {F e s : V}
    (hF : IsFunctionFrom F omega baireTopology)
    (hdense : ∀ n, n ∈ˢ (omega : V) →
      IsTopologicallyDense baireTopology baireSpace (value F n))
    (he : IsFunctionOnto e omega (finiteSequences (omega : V)))
    (hs : s ∈ˢ finiteSequences (omega : V)) :
    baireCategoryPoint F e s ∈ˢ baireCylinder s ∧
      ∀ n, n ∈ˢ (omega : V) → baireCategoryPoint F e s ∈ˢ value F n := by
  have hp := baireCategoryPoint_mem hF hdense he hs
  have hsub : ∀ n, n ∈ˢ (omega : V) →
      baireCylinderAt F e s n ⊆ˢ baireCategoryPoint F e s :=
    fun n hn _ hz => mem_categoryPoint.mpr ⟨n, hn, hz⟩
  refine ⟨mem_baireCylinder.mpr ⟨hp, ?_⟩, ?_⟩
  · have h := hsub empty empty_mem_omega
    rwa [baireCylinderAt_zero] at h
  · intro n hn
    exact (baireCylinderAt_refines hF hdense he hs hn).2.2.2 _
      (mem_baireCylinder.mpr ⟨hp, hsub (vsucc n) (vsucc_mem_omega hn)⟩)

/-- **Source:** Jech, Chapter 4, Baire Category theorem for Baire space, p.42.
**Statement:** An internal omega intersection of dense open Baire subsets is dense.
**Proof:** Fix an enumeration of finite sequences and construct the
canonical category point inside an arbitrary prefix neighborhood.
**Formalization:** The intersection is the carrier-relative intersection
of the range of the actual given sequence graph.
**Axiom note:** Least natural codes avoid any set-level countable Choice premise. -/
theorem baire_space_category {F : V}
    (hF : IsFunctionFrom F omega baireTopology)
    (hdense : ∀ n, n ∈ˢ (omega : V) →
      IsTopologicallyDense baireTopology baireSpace (value F n)) :
    IsTopologicallyDense baireTopology baireSpace (familyInter baireSpace (ran F)) := by
  obtain ⟨e, he⟩ := EquinumerousSets.symm (finiteSequences_omega_countable (V := V))
  have heonto : IsFunctionOnto e omega (finiteSequences (omega : V)) := ⟨he.1, he.2.2⟩
  refine ⟨familyInter_subset _ _, ?_⟩
  intro U hU hUne
  obtain ⟨f, hf⟩ := nonempty_iff_ne_empty.mpr hUne
  have hfB := baire_isTopology.open_subset hU f hf
  obtain ⟨n, hn, hCU⟩ := baire_open_prefix hU hf
  have hs := bairePrefix_mem hfB hn
  have hp := baireCategoryPoint_spec hF hdense heonto hs
  refine ⟨baireCategoryPoint F e (bairePrefix f n), hCU _ hp.1,
    mem_familyInter.mpr ⟨(mem_baireCylinder.mp hp.1).1, ?_⟩⟩
  intro W hW
  obtain ⟨i, hiW⟩ := mem_ran.mp hW
  have hi : i ∈ˢ (omega : V) := hF.2.1 ▸ mem_dom.mpr ⟨W, hiW⟩
  exact value_eq_of_pair hF.1 hiW ▸ hp.2 i hi

/-!
## Baire space is not of first category

A nowhere dense set has closure with empty interior. The complement
of that closure is dense and open. If countably many nowhere dense
sets covered Baire space, their dense open complements would have
empty intersection. The category theorem produces a point in that
intersection, giving a contradiction. Thus the entire nonempty
Baire space is not a countable union of nowhere dense subsets.

<details class="proof" markdown="1">
<summary>Proof of the category consequence</summary>

Transform the alleged internal covering sequence term by term into
the complements of its closures. The resulting graph is an internal
omega sequence of dense open sets. Its intersection is dense and
therefore meets the nonempty whole carrier. Such a point avoids
every covering set, contradicting the claimed union equality.

</details>
-/

/-- **Source:** Jech, Chapter 4, Baire-category consequence on sequence space, p.42.
**Statement:** Baire space is not of first category in its cylinder topology.
**Proof:** A point in the intersection of the dense open complements
of the covering closures avoids every proposed nowhere dense covering set.
**Formalization:** Uses the exact internal covering sequence in the first-category definition. -/
theorem baire_not_firstCategory :
    ¬ IsFirstCategory (baireTopology : V) baireSpace baireSpace := by
  rintro ⟨F, hF, hnowhere, hcover⟩
  let C := fun n => diff baireSpace (topologicalClosure baireTopology baireSpace (value F n))
  let G := graph omega C
  have hGD : ∀ n, n ∈ˢ (omega : V) → C n ∈ˢ baireTopology ∧
      IsTopologicallyDense baireTopology baireSpace (C n) :=
    fun n hn => (hnowhere n hn).open_dense_complement_closure baire_isTopology
  have hG : IsFunctionFrom G omega baireTopology :=
    graph_isFunctionFrom (fun n hn => (hGD n hn).1)
  have hden := baire_space_category hG (fun n hn =>
    (value_graph_on omega C hn).symm ▸ (hGD n hn).2)
  have hne : (baireSpace : V) ≠ empty :=
    ne_empty_of_mem (baireExtend_mem empty_mem_finiteSequences_omega empty_mem_omega)
  obtain ⟨x, hxB, hx⟩ := hden.2 baireSpace baire_isTopology.whole_mem hne
  obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp (hcover ▸ hxB)
  obtain ⟨n, hnA⟩ := mem_ran.mp hA
  have hn : n ∈ˢ (omega : V) := hF.2.1 ▸ mem_dom.mpr ⟨A, hnA⟩
  have hv : value F n = A := value_eq_of_pair hF.1 hnA
  have hxC := (mem_familyInter.mp hx).2 (C n)
    (mem_ran.mpr ⟨n, kpair_mem_graph.mpr ⟨hn, rfl⟩⟩)
  apply (mem_diff.mp hxC).2
  exact subset_topologicalClosure baire_isTopology
    (mem_power.mp (function_value_mem hF hn)) x (hv.symm ▸ hxA)

end Jech.Chapter04
