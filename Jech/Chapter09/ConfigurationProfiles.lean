import Jech.Chapter09.LocallyBoundedColorings

/-!
# Encoding finite-configuration profiles as pair colors

Suppose $f:[\kappa]^{n+1}\to I$ colors successor-sized finite
configurations. For $\beta<\alpha<\kappa$, record how the endpoint
$\alpha$ colors all $n$-configurations at or below $\beta$:

$$p_{\beta,\alpha}(X)=f(X\cup\{\alpha\}),\qquad X\in[\beta+1]^n.$$

This profile is an actual function graph. For fixed $\beta$, all
such graphs lie in $I^{[\beta+1]^n}$. If $\kappa$ is inaccessible and
$|I|<\kappa$, this function space is smaller than $\kappa$.
The configuration family is contained in $\mathcal P(\beta+1)$,
which is already smaller by the strong-limit property.

Use $p_{\beta,\alpha}$ as the color of the unordered pair
$\{\beta,\alpha\}$. Its larger common color carrier can be bounded
by the single internal set $\mathcal P(\mathcal P(\kappa)\times I)$.
The locally bounded pair-coloring theorem therefore applies.

On the resulting end-homogeneous set of labels, a fixed earlier
label $\beta$ makes the full profile independent of the later
endpoint. In particular, for each $X\in[\beta+1]^n$, all those later
endpoints give the same original color to $X\cup\{\alpha\}$.
Including the earlier label itself is useful: when it is the largest point of $X$, the whole configuration lies in the profile domain. This is the agreement needed to lower the original arity by one.

<details class="proof" markdown="1">
<summary>Typing the profiles and bounding each local color set</summary>

Every member of $X\subseteq\beta+1$ is below $\alpha$, so $\alpha$
is not already in $X$. The proved adjoining-point theorem makes
$X\cup\{\alpha\}$ have size $n+1$, and it remains a subset of
$\kappa$. Thus the original coloring supplies its value in $I$.

For an unordered pair of ordinals, its least member is the smaller
ordinal, and its union is the larger ordinal. These two canonical
set operations define the profile color without choosing an
orientation. Their evaluation laws recover the displayed profile.

For the bound, first place $[\beta+1]^n$ inside the smaller power set
of $\beta+1$. Strong-limit closure of function spaces makes
$I^{[\beta]^n}$ smaller. Every later profile is in this exact
function space, so the actual later-color image is smaller too.

Finally, equality of profile graphs implies equality of their
values at every configuration in their exact common domain.
All profile comparisons are therefore comparisons of the original
internal coloring values.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private theorem profile_small_iff (hAC : AxiomOfChoice V) {X k : V} (hk : IsCardinal k) :
    CardinalLT X k ↔ cardinality hAC X ∈ˢ k := by
  rw [← cardinality_lt_iff hAC, cardinality_of_cardinal hAC hk]

private theorem profile_small_subset {A B k : V} (hAB : A ⊆ˢ B) (hB : CardinalLT B k) :
    CardinalLT A k := by
  have hle := cardinalLE_of_subset hAB
  exact cardinalLT_iff.mpr ⟨hle.trans hB.1,
    fun hback => (cardinalLT_iff.mp hB).2 (hback.trans hle)⟩

private theorem profile_pair_least {k b a : V} (hk : IsOrdinal k)
    (hb : b ∈ˢ k) (hba : b ∈ˢ a) :
    ordinalLeast k (fun x => x ∈ˢ upair b a) = b := by
  have hs := ordinalLeast_spec hk (fun x => x ∈ˢ upair b a)
    ⟨b, hb, mem_upair.mpr (Or.inl rfl)⟩
  rcases mem_upair.mp hs.2.1 with he | he
  · exact he
  · have hle := ordinalLeast_subset hk (fun x => x ∈ˢ upair b a) hb
      (mem_upair.mpr (Or.inl rfl))
    have hab : a ⊆ˢ b := he ▸ hle
    exact ((hk.mem hb).not_mem_self (hab b hba)).elim

private theorem profile_pair_union {a b : V} (ha : IsOrdinal a) (hba : b ∈ˢ a) :
    sUnion (upair b a) = a := by
  apply Subset.antisymm
  · apply union_subset_iff.mpr
    intro c hc
    rcases mem_upair.mp hc with rfl | rfl
    · exact ha.subset_of_mem hba
    · exact Subset.refl _
  · intro x hx
    exact mem_sUnion.mpr ⟨a, mem_upair.mpr (Or.inr rfl), hx⟩

/-- **Source:** Jech, Chapter 9, profile construction for the finite-arity strengthening after Lemma 9.26, p.121.
**Definition:** On the n-configurations below a bound, record the colors obtained by adjoining one fixed later endpoint.
**Rationale:** A single pair color can encode every earlier configuration color at once.
**Formalization:** This profile is an actual graph on the internal subsetsOfSize carrier. -/
noncomputable def configurationProfile (f n b a : V) : V :=
  graph (subsetsOfSize b n) (fun X => value f (binUnion X (sing a)))

/-- **Source:** Jech, Chapter 9, profile evaluation in the finite-arity consequence after Lemma 9.26.
**Statement:** A profile's value at an earlier n-configuration is the original color after adjoining its fixed endpoint.
**Proof:** Evaluate the defining internal graph on its exact domain.
**Formalization:** The equation is valid before imposing the original coloring's typing hypotheses. -/
theorem configurationProfile_value {f n b a X : V} (hX : X ∈ˢ subsetsOfSize b n) :
    value (configurationProfile f n b a) X = value f (binUnion X (sing a)) :=
  value_graph_on _ _ hX

/-- **Source:** Jech, Chapter 9, legitimate profiles in the finite-arity consequence after Lemma 9.26.
**Statement:** A profile whose bound is at most its endpoint is a function into the original color carrier.
**Proof:** The endpoint is absent from each earlier configuration, so adjoining it gives an actual successor-sized configuration in the original source.
**Formalization:** Naturalness of the finite arity, source ordinalhood, and the endpoint bound are explicit; no Choice is required. -/
theorem configurationProfile_function {k I f n b a : V} (hk : IsOrdinal k)
    (hf : IsColoring f k (vsucc n) I) (hn : n ∈ˢ (omega : V))
    (ha : a ∈ˢ k) (hba : b ⊆ˢ a) :
    IsFunctionFrom (configurationProfile f n b a) (subsetsOfSize b n) I := by
  apply graph_isFunctionFrom
  intro X hX
  have hX' := mem_subsetsOfSize.mp hX
  have hnot : ¬ a ∈ˢ X :=
    fun h => (hk.mem ha).not_mem_self (hba _ (hX'.1 _ h))
  apply function_value_mem hf
  refine mem_subsetsOfSize.mpr ⟨?_, hasSize_adjoin hX'.2 hn hnot⟩
  intro x hx
  rcases mem_binUnion.mp hx with hx | hx
  · exact hk.transitive _ _ ha (hba _ (hX'.1 _ hx))
  · exact (mem_sing.mp hx).symm ▸ ha

/-- **Source:** Jech, Chapter 9, bounded profile carrier in the finite-arity strengthening after Lemma 9.26.
**Definition:** The common carrier contains every graph of a partial assignment from subsets of k into I.
**Rationale:** It gives one actual set containing all locally bounded profile colors.
**Formalization:** Power Set and the actual Cartesian product supply the bound, without an assertion that this whole carrier is small. -/
noncomputable def configurationProfileCarrier (k I : V) : V :=
  power (prod (power k) I)

/-- **Source:** Jech, Chapter 9, the internal profile carrier used after Lemma 9.26.
**Statement:** Every legitimate earlier-configuration profile belongs to the common bounded graph carrier.
**Proof:** Its graph lies in its configuration-domain product with I, and each earlier configuration is a subset of k.
**Formalization:** This proves membership in an actual power-set carrier rather than an external collection of profile functions. -/
theorem configurationProfile_mem_carrier {k I f n b a : V} (hk : IsOrdinal k)
    (hf : IsColoring f k (vsucc n) I) (hn : n ∈ˢ (omega : V))
    (ha : a ∈ˢ k) (hba : b ⊆ˢ a) :
    configurationProfile f n b a ∈ˢ configurationProfileCarrier k I := by
  have hp := configurationProfile_function hk hf hn ha hba
  apply mem_power.mpr
  intro p hpair
  obtain ⟨X, hX, y, hy, rfl⟩ := mem_prod.mp (function_subset_prod hp p hpair)
  exact kpair_mem_prod.mpr ⟨mem_power.mpr
    (Subset.trans (mem_subsetsOfSize.mp hX).1 (Subset.trans hba (hk.subset_of_mem ha))), hy⟩

/-- **Source:** Jech, Chapter 9, the pair-of-labels profile coloring for the finite-arity consequence after Lemma 9.26.
**Definition:** Color an unordered ordinal pair by the profile at or below its least member, with endpoint its largest member.
**Rationale:** Ordinal leastness and the union of the pair choose the two roles canonically.
**Formalization:** The coloring is an actual graph on the internal two-subset family. -/
noncomputable def pairProfileColoring (k n f : V) : V :=
  graph (subsetsOfSize k (vsucc (vsucc empty))) (fun X =>
    configurationProfile f n (vsucc (ordinalLeast k (fun b => b ∈ˢ X))) (sUnion X))

/-- **Source:** Jech, Chapter 9, the pair-profile equation used in the finite-arity strengthening after Lemma 9.26.
**Statement:** On a displayed increasing pair, the profile coloring is exactly the successor-of-the-smaller-bound, larger-endpoint configuration profile.
**Proof:** Evaluate the graph, identify the least member, and compute the union of two comparable ordinals.
**Formalization:** The strict comparison guarantees that the pair has two distinct elements and lies in the exact coloring domain. -/
theorem pairProfileColoring_value {k n f b a : V} (hk : IsOrdinal k)
    (hb : b ∈ˢ k) (ha : a ∈ˢ k) (hba : b ∈ˢ a) :
    value (pairProfileColoring k n f) (upair b a) = configurationProfile f n (vsucc b) a := by
  have hne : b ≠ a := by
    intro he
    subst b
    exact (hk.mem ha).not_mem_self hba
  unfold pairProfileColoring
  rw [value_graph_on _ _ (mem_subsetsOfSize_two.mpr ⟨b, hb, a, ha, hne, rfl⟩),
    profile_pair_least hk hb hba, profile_pair_union (hk.mem ha) hba]

/-- **Source:** Jech, Chapter 9, typing of the profile pair coloring after Lemma 9.26.
**Statement:** A finite successor-arity coloring gives an actual pair coloring into the common profile carrier.
**Proof:** Orient each two-element ordinal subset by comparison, then apply the legitimate-profile graph bound in that orientation.
**Formalization:** The shared profile carrier is internal but may have cardinality at least the source cardinal. -/
theorem pairProfileColoring_isColoring {k I f n : V} (hk : IsOrdinal k)
    (hf : IsColoring f k (vsucc n) I) (hn : n ∈ˢ (omega : V)) :
    IsColoring (pairProfileColoring k n f) k (vsucc (vsucc empty)) (configurationProfileCarrier k I) := by
  have hordered : ∀ b, b ∈ˢ k → ∀ a, a ∈ˢ k → b ∈ˢ a →
      configurationProfile f n (vsucc (ordinalLeast k (fun x => x ∈ˢ upair b a))) (sUnion (upair b a))
        ∈ˢ configurationProfileCarrier k I := by
    intro b hb a ha hba
    rw [profile_pair_least hk hb hba, profile_pair_union (hk.mem ha) hba]
    exact configurationProfile_mem_carrier hk hf hn ha ((hk.mem ha).succ_subset_iff.mpr hba)
  apply graph_isFunctionFrom
  intro X hX
  obtain ⟨b, hb, a, ha, hne, rfl⟩ := mem_subsetsOfSize_two.mp hX
  rcases (hk.mem hb).trichotomy (hk.mem ha) with hba | he | hab
  · exact hordered b hb a ha hba
  · exact (hne he).elim
  · rw [upair_comm b a]
    exact hordered a ha b hb hab

/-- **Source:** Jech, Chapter 9, local configuration bounds in the finite-arity strengthening after Lemma 9.26.
**Statement:** Every fixed-size configuration family below a smaller ordinal has size below a strong limit cardinal.
**Proof:** It is a subset of that ordinal's smaller power set.
**Formalization:** This bound works for arbitrary size parameters; naturalness is only needed when adjoining a point to a finite configuration. -/
theorem subsetsOfSize_small_below_strongLimit (hAC : AxiomOfChoice V) {k b : V} (n : V)
    (hk : IsStrongLimitCardinal hAC k) (hb : b ∈ˢ k) :
    CardinalLT (subsetsOfSize b n) k := by
  have hp : CardinalLT (power b) k := (profile_small_iff hAC hk.1).mpr
    (hk.powerSet_closed hAC (cardinality_ordinal_lt hAC hk.1.ordinal hb))
  exact profile_small_subset (subsetsOfSize_subset_power b n) hp

/-- **Source:** Jech, Chapter 9, the smaller local profile range used after Lemma 9.26.
**Statement:** At an inaccessible cardinal with fewer colors, every fixed-label later-color set of the pair-profile coloring is smaller.
**Proof:** All later profiles at the label are functions on its smaller configuration family into the smaller original color carrier; strong-limit function-space closure gives the bound.
**Formalization:** The conclusion concerns the exact internal pairLaterColors image required by the locally bounded coloring-tree theorem. -/
theorem pairProfileColoring_later_small (hAC : AxiomOfChoice V) {k I f n : V}
    (hk : IsInaccessibleCardinal hAC k) (hf : IsColoring f k (vsucc n) I)
    (hn : n ∈ˢ (omega : V)) (hI : CardinalLT I k) :
    ∀ b, b ∈ˢ k → CardinalLT (pairLaterColors k (pairProfileColoring k n f) b) k := by
  intro b hb
  have hsmall := strongLimit_functionSet_small hAC hk.2.2
    (subsetsOfSize_small_below_strongLimit hAC n hk.2.2
      ((infinite_cardinal_isLimit hk.1.1
        ((ordinal_infinite_iff_omega_subset hk.1.1.ordinal).mpr hk.1.2.1)).succ_mem hb)) hI
  apply profile_small_subset (B := functionSet (subsetsOfSize (vsucc b) n) I) ?_ hsmall
  intro c hc
  obtain ⟨a, ha, hba, rfl⟩ := mem_pairLaterColors.mp hc
  rw [pairProfileColoring_value hk.1.1.ordinal hb ha hba]
  exact mem_functionSet.mpr
    (configurationProfile_function hk.1.1.ordinal hf hn ha ((hk.1.1.ordinal.mem ha).succ_subset_iff.mpr hba))

/-- **Source:** Jech, Chapter 9, agreement of configuration profiles in the finite-arity consequence after Lemma 9.26.
**Statement:** On an end-homogeneous profile label set, configurations at or below a fixed earlier label have the same original color after adjoining any of two later labels.
**Proof:** The profile pair colors agree, hence their actual function graphs agree; evaluate the equality at the given configuration.
**Formalization:** The same earlier configuration domain is verified on both sides, and the conclusion concerns the original internal coloring values. -/
theorem pairProfile_agreement {k f n H b a c X : V} (hk : IsOrdinal k) (hH : H ⊆ˢ k)
    (hend : IsEndHomogeneousPairOn (pairProfileColoring k n f) H)
    (hb : b ∈ˢ H) (ha : a ∈ˢ H) (hc : c ∈ˢ H) (hba : b ∈ˢ a) (hbc : b ∈ˢ c)
    (hX : X ∈ˢ subsetsOfSize (vsucc b) n) :
    value f (binUnion X (sing a)) = value f (binUnion X (sing c)) := by
  have he := hend b hb a ha c hc hba hbc
  rw [pairProfileColoring_value hk (hH b hb) (hH a ha) hba,
    pairProfileColoring_value hk (hH b hb) (hH c hc) hbc] at he
  have hv := congrArg (fun q => value q X) he
  rwa [configurationProfile_value hX, configurationProfile_value hX] at hv

end Jech.Chapter09

