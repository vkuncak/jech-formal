import Jech.Chapter09.ReflectionPatterns

/-!
# The reflected-pattern set in Erdős–Rado

## Reflecting every small support

Fix an infinite cardinal $\lambda$, write $\mu=2^\lambda$, and let
$f$ color $(n+1)$-element subsets of an ordinal source using at most
$\lambda$ colors. Suppose the source contains $\mu$.
There is a subset $A$ of the source of size exactly $\mu$ with this
property: whenever $C\subseteq A$ has size at most $\lambda$ and
$u$ is a source point outside $C$, there is a point $v\in A\setminus C$
such that

$$f(X\cup\{v\})=f(X\cup\{u\})\qquad\text{for every }X\in[C]^n.$$

The statement is first proved as equality of the whole internal
profile graphs. The displayed individual color equations then follow
by graph evaluation.

Start with the ordinal $\mu$ as the seed. At each successor step,
for every eligible support and every profile actually realized outside
that support, adjoin its least realizing source point. Take unions at
positive limits, and continue for $\lambda^+$ stages. Leastness is
available because the source is an ordinal; there is no separate
simultaneous choice of realizing points.

<details class="proof" markdown="1">
<summary>Exact size and the reflection property</summary>

Every stage stays in the original source. Each contains the seed, so
once its upper size bound $\mu$ is proved it has size exactly $\mu$.
There are at most $\mu$ eligible supports and at most $\mu$ realized
profiles for each. Replacement does not increase these cardinal bounds,
and the infinite union estimate keeps each witness-adjoining step at
size at most $\mu$.

Cantor's theorem gives $\lambda^+\le\mu$, so the checked transfinite
stage estimate applies through the final stage. Its size is exactly
$\mu$, and its positive-limit equation identifies it with the union of
all earlier stages.

Now let $C$ be a subset of that final set with size at most $\lambda$.
Regularity of $\lambda^+$ and the least-entry-index argument place all
of $C$ in one earlier stage. The profile of any proposed external
endpoint is one of the realized profiles on $C$. Its least realizer
was therefore adjoined at the next stage and belongs to the final set.
It is outside $C$ and has exactly the required profile.

This is the closure claim in the source's proof, including its general
cardinal version. The explicit AC premise is used for cardinal counting
and regularity of the successor cardinal. Every retained witness is
nevertheless selected by a unique least-ordinal formula inside the
specified source.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, realizing points in the closure claim of Theorem 9.6, p.111.
**Definition:** The profile realizer is the least source point outside the support whose full configuration profile is the given graph.
**Rationale:** Canonical ordinal leastness replaces an arbitrary simultaneous choice of witnesses.
**Formalization:** The operation is totalized by ordinalLeast, and its required behavior is proved only for actually realized profiles. -/
noncomputable def configurationProfileRealizer (k n f C p : V) : V :=
  ordinalLeast k (fun u => ¬ u ∈ˢ C ∧ configurationProfile f n C u = p)

/-- **Source:** Jech, Chapter 9, canonical realization in the closure construction of Theorem 9.6.
**Statement:** The least realizer of a realized profile lies in the original source, is outside the support, and realizes the entire stated profile graph.
**Proof:** The actual image witness supplies existence, and ordinal leastness supplies all three defining properties.
**Formalization:** No independent Choice hypothesis is used to select the realizer. -/
theorem configurationProfileRealizer_spec {k n f C p : V} (hk : IsOrdinal k)
    (hp : p ∈ˢ realizedConfigurationProfiles k n f C) :
    configurationProfileRealizer k n f C p ∈ˢ k ∧
      ¬ configurationProfileRealizer k n f C p ∈ˢ C ∧
      configurationProfile f n C (configurationProfileRealizer k n f C p) = p := by
  obtain ⟨u, hu, hnot, he⟩ := mem_realizedConfigurationProfiles.mp hp
  have hs := ordinalLeast_spec hk (fun u => ¬ u ∈ˢ C ∧ configurationProfile f n C u = p)
    ⟨u, hu, hnot, he.symm⟩
  exact ⟨hs.1, hs.2.1⟩

/-- **Source:** Jech, Chapter 9, the new witnesses at a closure stage in Theorem 9.6.
**Definition:** Collect the least realizers of every realized profile on every eligible support of the current set.
**Rationale:** One stage adds exactly the witnesses needed for all currently available small supports.
**Formalization:** Two Replacement images and one Union form an actual internal witness set. -/
noncomputable def reflectionWitnesses (k l n f A : V) : V :=
  sUnion (image (fun C => image (configurationProfileRealizer k n f C)
    (realizedConfigurationProfiles k n f C)) (reflectionSupports k l A))

/-- **Source:** Jech, Chapter 9, boundedness of the reflected witnesses in Theorem 9.6.
**Statement:** Every reflected witness belongs to the original ordinal source.
**Proof:** Decode its support and realized profile from the two Replacement images, then use the least-realizer specification.
**Formalization:** This bound holds for every current set, before imposing its stage-size invariant. -/
theorem reflectionWitnesses_subset {k l n f A : V} (hk : IsOrdinal k) :
    reflectionWitnesses k l n f A ⊆ˢ k := by
  intro v hv
  obtain ⟨B, hB, hvB⟩ := mem_sUnion.mp hv
  obtain ⟨C, _, rfl⟩ := mem_image.mp hB
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hvB
  exact (configurationProfileRealizer_spec hk hp).1

/-- **Source:** Jech, Chapter 9, successor step in the closure claim of Theorem 9.6.
**Definition:** Preserve the current set and adjoin all of its reflected witnesses.
**Rationale:** The resulting inflationary rule has precisely the source's witness-adjoining behavior.
**Formalization:** Both the current set and the witness collection are internal, and binary union gives the next carrier. -/
noncomputable def reflectionStep (k l n f A : V) : V :=
  binUnion A (reflectionWitnesses k l n f A)

/-- **Source:** Jech, Chapter 9, inclusion of successive reflected-pattern stages in Theorem 9.6.
**Statement:** The reflection step contains its input set.
**Proof:** Use the left binary-union inclusion.
**Formalization:** This global inflationary property gives the exact successor equation for the stage recursion. -/
theorem reflectionStep_inflationary (k l n f A : V) : A ⊆ˢ reflectionStep k l n f A :=
  subset_binUnion_left _ _

/-- **Source:** Jech, Chapter 9, the source bound on each closure step of Theorem 9.6.
**Statement:** Starting inside the original ordinal source, a reflection step stays inside it.
**Proof:** The old points satisfy the supplied inclusion and the new witnesses satisfy the proved source bound.
**Formalization:** The rule is suitable for the actual carrier-preservation theorem for transfinite stages. -/
theorem reflectionStep_subset {k l n f A : V} (hk : IsOrdinal k) (hA : A ⊆ˢ k) :
    reflectionStep k l n f A ⊆ˢ k := by
  intro v hv
  rcases mem_binUnion.mp hv with hv | hv
  · exact hA v hv
  · exact reflectionWitnesses_subset hk v hv

/-- **Source:** Jech, Chapter 9, the successor-stage reflection property in Theorem 9.6.
**Statement:** Every external endpoint's profile on an eligible support has an equally profiled fresh endpoint in the next reflection step.
**Proof:** Its actual profile is realized by that endpoint, and the corresponding least realizer belongs to the witness image adjoined at this step.
**Formalization:** The conclusion is equality of entire internal profile graphs, with both freshness and carrier membership proved. -/
theorem reflectionStep_reflects {k l n f A C u : V} (hk : IsOrdinal k)
    (hC : C ∈ˢ reflectionSupports k l A) (hu : u ∈ˢ k) (hun : ¬ u ∈ˢ C) :
    ∃ v, v ∈ˢ reflectionStep k l n f A ∧ ¬ v ∈ˢ C ∧
      configurationProfile f n C v = configurationProfile f n C u := by
  let p := configurationProfile f n C u
  have hp : p ∈ˢ realizedConfigurationProfiles k n f C :=
    mem_realizedConfigurationProfiles.mpr ⟨u, hu, hun, rfl⟩
  have hs := configurationProfileRealizer_spec hk hp
  refine ⟨configurationProfileRealizer k n f C p, ?_, hs.2⟩
  exact mem_binUnion.mpr (Or.inr (mem_sUnion.mpr
    ⟨image (configurationProfileRealizer k n f C) (realizedConfigurationProfiles k n f C),
      mem_image.mpr ⟨C, hC, rfl⟩, mem_image.mpr ⟨p, hp, rfl⟩⟩))

/-- **Source:** Jech, Chapter 9, the successor-stage size estimate in Theorem 9.6 and Exercise 9.2.
**Statement:** A reflection step on a set of size two to an infinite cardinal l still has size at most two to l, when the color carrier is bounded by l.
**Proof:** There are at most two to l eligible supports, each contributes at most that many least-realizer images, and the infinite union and binary-union bounds absorb them together with the original set.
**Formalization:** Actual profile carriers, witness images, and the complete family union are counted under explicit AC. -/
theorem reflectionStep_cardinalLE (hAC : AxiomOfChoice V) {k l n f I A : V}
    (hl : IsCardinal l) (hω : (omega : V) ⊆ˢ l)
    (hf : IsColoring f k (vsucc n) I) (hn : n ∈ˢ (omega : V))
    (hI : CardinalLE I l) (hA : EquinumerousSets A (continuum hAC l)) :
    CardinalLE (reflectionStep k l n f A) (continuum hAC l) := by
  have hm := continuum_isCardinal hAC l
  have hωm := Subset.trans hω (hm.ordinal.subset_of_mem (cardinal_lt_continuum hAC hl))
  apply cardinalLE_binUnion_infinite hm hωm hA.cardinalLE
  apply union_cardinalLE_infinite hAC hm hωm
  · exact ((cardinality_le_iff hAC).mp (cardinality_image_le hAC (reflectionSupports k l A)
      (fun C => image (configurationProfileRealizer k n f C) (realizedConfigurationProfiles k n f C)))).trans
      (reflectionSupports_cardinalLE hAC hl hω hA)
  · intro B hB
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hB
    have hC' := mem_reflectionSupports.mp hC
    exact ((cardinality_le_iff hAC).mp (cardinality_image_le hAC
      (realizedConfigurationProfiles k n f C) (configurationProfileRealizer k n f C))).trans
      (realizedConfigurationProfiles_cardinalLE hAC hl hω hf hn hI hC'.2.1 hC'.2.2)

/-- **Source:** Jech, Chapter 9, the closure claim in the proof of Theorem 9.6, p.111.
**Definition:** A reflection set is a source subset that realizes inside itself every external endpoint profile on each of its supports bounded in size by l.
**Rationale:** This is exactly the property used to construct the subsequent long sequence of matching endpoints.
**Formalization:** Supports, endpoints, and equal profile graphs are internal sets; the defining quantifiers range over these bounded mathematical objects. -/
def IsReflectionSet (k l n f A : V) : Prop :=
  A ⊆ˢ k ∧ ∀ C, C ⊆ˢ A → CardinalLE C l → ∀ u, u ∈ˢ k → ¬ u ∈ˢ C →
    ∃ v, v ∈ˢ A ∧ ¬ v ∈ˢ C ∧ configurationProfile f n C v = configurationProfile f n C u

/-- **Source:** Jech, Chapter 9, the full reflected-pattern closure claim in Theorem 9.6 and Exercise 9.2, pp.111,121.
**Statement:** For a finite successor-arity coloring with at most l colors, any ordinal source containing two to the infinite cardinal l has a reflection set of exactly that binary-power size.
**Proof:** Iterate the actual witness-adjoining rule from the binary-power seed through l-successor stages. Stage bounds give exact final size, and regular small-subset absorption places each support at an earlier stage whose next witnesses realize the desired profile.
**Formalization:** This proves the source's closure claim itself, including the general cardinal case; all stage graphs, witnesses, and profile equalities are internal and AC is explicit. -/
theorem reflection_set_exists (hAC : AxiomOfChoice V) {k l n f I : V}
    (hk : IsOrdinal k) (hl : IsCardinal l) (hω : (omega : V) ⊆ˢ l)
    (hmk : continuum hAC l ⊆ˢ k) (hf : IsColoring f k (vsucc n) I)
    (hn : n ∈ˢ (omega : V)) (hI : CardinalLE I l) :
    ∃ A, EquinumerousSets A (continuum hAC l) ∧ IsReflectionSet k l n f A := by
  let m := continuum hAC l
  let t := cardinalSuccessor l
  let G := reflectionStep k l n f
  let A := increasingSetStage m G t
  have hm : IsCardinal m := continuum_isCardinal hAC l
  have hlm : l ∈ˢ m := cardinal_lt_continuum hAC hl
  have hωm : (omega : V) ⊆ˢ m := Subset.trans hω (hm.ordinal.subset_of_mem hlm)
  have ht : IsRegularCardinal t := cardinalSuccessor_regular hAC hl hω
  have htm : t ⊆ˢ m := cardinalSuccessor_minimal hm hlm
  have hAc : CardinalLE A m := increasingSetStage_cardinalLE hAC G hm hωm (CardinalLE.refl m)
    (fun B hseed hsize => reflectionStep_cardinalLE hAC hl hω hf hn hI
      (cantor_bernstein hsize (cardinalLE_of_subset hseed))) ht.1.ordinal htm
  have hseed : m ⊆ˢ A := increasingSetStage_seed m G ht.1.ordinal
  have hsize : EquinumerousSets A m := cantor_bernstein hAc (cardinalLE_of_subset hseed)
  have hstage : ∀ a, IsOrdinal a → increasingSetStage m G a ⊆ˢ k :=
    fun a ha => increasingSetStage_subset G hmk (fun _ hB => reflectionStep_subset hk hB) ha
  have hAk : A ⊆ˢ k := hstage t ht.1.ordinal
  refine ⟨A, hsize, hAk, ?_⟩
  intro C hCA hCl u hu hun
  let F := graph t (increasingSetStage m G)
  have hF : IsFunctionFrom F t (power k) :=
    graph_isFunctionFrom (fun a ha => mem_power.mpr (hstage a (ht.1.ordinal.mem ha)))
  have hmono : ∀ i, i ∈ˢ t → ∀ j, j ∈ˢ t → i ⊆ˢ j → value F i ⊆ˢ value F j := by
    intro i hi j hj hij
    rw [show value F i = increasingSetStage m G i from value_graph_on _ _ hi,
      show value F j = increasingSetStage m G j from value_graph_on _ _ hj]
    exact increasingSetStage_mono m G (ht.1.ordinal.mem hi) (ht.1.ordinal.mem hj) hij
  have hlt : l ∈ˢ t := cardinalSuccessor_gt hl.ordinal
  have hCt : CardinalLT C t := cardinalLT_iff.mpr
    ⟨hCl.trans (cardinalLE_of_subset (ht.1.ordinal.subset_of_mem hlt)),
      fun hback => ht.1.not_cardinalLE_smaller hlt (hback.trans hCl)⟩
  have htlim := infinite_cardinal_isLimit ht.1
    ((ordinal_infinite_iff_omega_subset ht.1.ordinal).mpr ht.2.1)
  have hAU : A = sUnion (ran F) := by
    change increasingSetStage m G t = sUnion (ran (graph t (increasingSetStage m G)))
    rw [ran_graph_eq_image]
    exact increasingSetStage_limit m G htlim (ne_empty_of_mem (ht.2.1 _ empty_mem_omega))
  obtain ⟨a, ha, hCa⟩ := small_subset_increasing_union_stage hAC ht hF hmono hCt (hAU ▸ hCA)
  have hCa' : C ⊆ˢ increasingSetStage m G a := by
    simpa only [F, value_graph_on _ _ ha] using hCa
  obtain ⟨v, hv, hvnot, hvprof⟩ := reflectionStep_reflects hk
    (mem_reflectionSupports.mpr ⟨hCa', Subset.trans hCA hAk, hCl⟩) hu hun
  exact ⟨v, increasingSetStage_rule_subset m G ht.1.ordinal ha v hv, hvnot, hvprof⟩

end Jech.Chapter09
