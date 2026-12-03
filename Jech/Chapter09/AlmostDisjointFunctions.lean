import Jech.Chapter09.AlmostDisjoint
import Jech.Chapter08.SilverFamilies

/-!
# Almost disjoint functions and eventual disagreement

## Definition 9.22

For functions $f$ and $g$ on a regular cardinal $\kappa$, consider
their **agreement set**

$$E(f,g)=\{\xi<\kappa:f(\xi)=g(\xi)\}.$$

The functions are **almost disjoint** when $|E(f,g)|<\kappa$.
An almost disjoint function family has this property for every pair
of distinct members. The common domain is part of the specification;
there is no requirement that all values be ordinal unless a later
construction supplies such a codomain.

Chapter 8 used eventual disagreement: from some ordinal bound onward,
the two functions always differ. On a regular cardinal these notions
agree. Regularity is needed in the direction from a small agreement
set to a bounded one. Eventual disagreement itself implies small
agreement on every cardinal, since a bounded subset injects into an
ordinal below that cardinal.

<details class="proof" markdown="1">
<summary>Comparison with Chapter 8</summary>

Suppose $f$ and $g$ disagree at every coordinate from $a<\kappa$
onward. Every agreement coordinate lies below $a$, so its set has
cardinality strictly below $\kappa$.

Conversely, suppose $\kappa$ is regular and the agreement set has
size below $\kappa=\operatorname{cf}(\kappa)$. The small-subset
boundedness theorem makes its ordinal supremum some $a<\kappa$.
Every agreement coordinate is at most $a$, so the functions disagree
at all coordinates at least $a+1$. The infinite cardinal $\kappa$
is a limit ordinal, and this threshold is still below $\kappa$.

</details>

## From functions to their graphs

A function with domain $\kappa$ has a graph of size $\kappa$.
The common graph pairs of two functions are in bijection with their
agreement coordinates, by sending $\xi$ to $(\xi,f(\xi))$.
Thus an almost disjoint family of functions $\kappa\to\kappa$
is already an almost disjoint family of subsets of
$\kappa\times\kappa$. The earlier cardinal-square bijection can
then transport it to subsets of $\kappa$.

<details class="proof" markdown="1">
<summary>Graph-intersection bijection</summary>

At an agreement coordinate, the evaluation pair belongs to both
graphs. Conversely, a pair in both graphs has the same first
coordinate and witnesses equality of their values there. Distinct
coordinates give distinct ordered pairs, so this correspondence is
an actual internal bijection. No representatives or simultaneous
choices are introduced.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, Definition 9.22, p.118.
**Definition:** The agreement set contains exactly the common-domain coordinates where two function values agree.
**Rationale:** Its cardinality measures the overlap of the two function graphs.
**Formalization:** Separation constructs an actual subset of the given domain bound. -/
noncomputable def functionAgreement (k f g : V) : V :=
  sep k (fun i => value f i = value g i)

/-- **Source:** Jech, Chapter 9, the agreement set in Definition 9.22, p.118.
**Statement:** Agreement-set membership is domain membership together with equality of function values.
**Proof:** Expand Separation.
**Formalization:** The law is valid for totalized evaluations before functionality is assumed. -/
theorem mem_functionAgreement {k f g i : V} :
    i ∈ˢ functionAgreement k f g ↔ i ∈ˢ k ∧ value f i = value g i := mem_sep

/-- **Source:** Jech, Chapter 9, Definition 9.22, p.118.
**Definition:** Two functions are almost disjoint on k when both have exact domain k and their agreement set has size strictly below k.
**Rationale:** The common-domain conditions distinguish this notion from arbitrary totalized value comparisons.
**Formalization:** Functionality, graph domains, and strict cardinal comparison are all internal-set assertions. -/
def AreAlmostDisjointFunctionsOn (k f g : V) : Prop :=
  IsFunctionOn f k ∧ IsFunctionOn g k ∧ CardinalLT (functionAgreement k f g) k

/-- **Source:** Jech, Chapter 9, function families in Definition 9.22 and Lemma 9.23, pp.118–119.
**Definition:** An almost disjoint function family consists of functions on the same domain with small agreement sets for distinct members.
**Rationale:** Codomain bounds can be supplied separately by membership in a particular function space.
**Formalization:** The family itself is an actual set, and every member has an exact internal graph domain. -/
def IsAlmostDisjointFunctionFamily (k F : V) : Prop :=
  (∀ f, f ∈ˢ F → IsFunctionOn f k) ∧
    ∀ f, f ∈ˢ F → ∀ g, g ∈ˢ F → f ≠ g → CardinalLT (functionAgreement k f g) k

/-- **Source:** Jech, Chapter 9, symmetry of Definition 9.22, p.118.
**Statement:** The agreement set is unchanged when the two functions are exchanged.
**Proof:** Equality of the two values is symmetric at every coordinate.
**Formalization:** Gives exact equality of the two separated internal sets. -/
theorem functionAgreement_comm (k f g : V) : functionAgreement k f g = functionAgreement k g f := by
  apply ext
  intro i
  simp only [mem_functionAgreement]
  exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩

/-- **Source:** Jech, Chapter 9, Definition 9.22; Chapter 8's eventual-disagreement convention, pp.97,118.
**Statement:** Eventually different evaluations on a cardinal have an agreement set of strictly smaller cardinality.
**Proof:** Every agreement coordinate lies below the eventual-disagreement threshold, hence injects into that smaller ordinal.
**Formalization:** This implication does not require regularity or Choice. -/
theorem eventuallyDifferent_small_agreement {k f g : V} (hk : IsCardinal k)
    (hd : IsEventuallyDifferentOn k f g) : CardinalLT (functionAgreement k f g) k := by
  obtain ⟨a, ha, hdiff⟩ := hd
  apply cardinalLT_of_ordinal_bound hk ha
  apply cardinalLE_of_subset
  intro i hi
  have hi' := mem_functionAgreement.mp hi
  rcases (hk.ordinal.mem hi'.1).trichotomy (hk.ordinal.mem ha) with hia | he | hai
  · exact hia
  · exact (hdiff i hi'.1 (he ▸ Subset.refl i) hi'.2).elim
  · exact (hdiff i hi'.1 ((hk.ordinal.mem hi'.1).subset_of_mem hai) hi'.2).elim

/-- **Source:** Jech, Chapter 9, regular-cardinal setting in Definition 9.22, p.118; Chapter 8, p.97.
**Statement:** On a regular cardinal, small agreement is equivalent to eventual disagreement.
**Proof:** Regular small-subset boundedness yields a successor bound for all agreement coordinates; the converse uses that bound directly.
**Formalization:** Reuses the exact Chapter 8 predicate and keeps the regularity hypothesis in the direction that needs it. -/
theorem regular_small_agreement_iff_eventuallyDifferent {k f g : V} (hk : IsRegularCardinal k) :
    CardinalLT (functionAgreement k f g) k ↔ IsEventuallyDifferentOn k f g := by
  constructor
  · intro hsmall
    have hl := infinite_cardinal_isLimit hk.1 ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
    have hn : k ≠ empty := ne_empty_of_mem (hk.2.1 empty empty_mem_omega)
    have hs : CardinalLT (functionAgreement k f g) (cofinality k) := by
      rwa [hk.2.2]
    have hb := small_subset_bounded hl hn (sep_subset (a := k)) hs
    refine ⟨vsucc (sUnion (functionAgreement k f g)), hl.succ_mem hb.2, ?_⟩
    intro i hik hthreshold he
    have hi : i ∈ˢ functionAgreement k f g := mem_functionAgreement.mpr ⟨hik, he⟩
    have hai := hthreshold _ (self_mem_vsucc _)
    exact (hk.1.ordinal.mem hb.2).not_mem_self ((subset_union_of_mem hi) _ hai)
  · exact eventuallyDifferent_small_agreement hk.1

/-- **Source:** Jech, Chapter 9, Definition 9.22 and graph interpretation before Lemma 9.23, pp.118–119.
**Statement:** The agreement-coordinate set is equinumerous with the intersection of two function graphs on the same exact domain.
**Proof:** Map each agreeing coordinate to its evaluation pair; every common graph pair arises this way, and first-coordinate injectivity proves uniqueness.
**Formalization:** The correspondence itself is an actual internal bijection graph. -/
theorem functionAgreement_equinumerous_inter {k f g : V}
    (hf : IsFunctionOn f k) (hg : IsFunctionOn g k) :
    EquinumerousSets (functionAgreement k f g) (inter f g) := by
  refine ⟨graph (functionAgreement k f g) (fun i => kpair i (value f i)),
    graph_isBijectionFrom ?_ ?_ ?_⟩
  · intro i hi
    have hi' := mem_functionAgreement.mp hi
    refine mem_inter.mpr ⟨pair_value_mem hf.1 (hf.2.symm ▸ hi'.1), ?_⟩
    rw [hi'.2]
    exact pair_value_mem hg.1 (hg.2.symm ▸ hi'.1)
  · intro i j _ _ he
    exact (kpair_inj he).1
  · intro p hp
    have hpf := (mem_inter.mp hp).1
    have hpg := (mem_inter.mp hp).2
    obtain ⟨i, y, rfl⟩ := hf.1.1 p hpf
    have hfi := value_eq_of_pair hf.1 hpf
    have hgi := value_eq_of_pair hg.1 hpg
    refine ⟨i, mem_functionAgreement.mpr ⟨hf.2 ▸ mem_dom.mpr ⟨y, hpf⟩,
      hfi.trans hgi.symm⟩, ?_⟩
    rw [hfi]

/-- **Source:** Jech, Chapter 9, passage from function families to sets after Lemma 9.21, pp.118–119.
**Statement:** An almost disjoint family of functions from k to k is already an almost disjoint family of k-sized subsets of the square of k.
**Proof:** Function graphs have the domain's size, and their pairwise intersections are equinumerous with the small agreement sets.
**Formalization:** The family remains the same actual set of graphs; only its verified interpretation changes. -/
theorem almostDisjointFunctionFamily_graphs {k F : V} (hF : F ⊆ˢ functionSet k k)
    (hd : IsAlmostDisjointFunctionFamily k F) : IsAlmostDisjointFamilyOn k (prod k k) F := by
  refine ⟨fun f hf => mem_power.mpr (function_subset_prod (mem_functionSet.mp (hF f hf))),
    fun f hf => functionGraph_equinumerous_domain (mem_functionSet.mp (hF f hf)), ?_⟩
  intro f hf g hg hne
  have he := functionAgreement_equinumerous_inter (hd.1 f hf) (hd.1 g hg)
  have hs := hd.2 f hf g hg hne
  exact ⟨he.symm.cardinalLE.trans hs.1, fun heq => hs.2 (he.trans heq)⟩

end Jech.Chapter09
