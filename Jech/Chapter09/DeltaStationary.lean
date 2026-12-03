import Jech.Chapter09.DeltaClosure

/-!
# Pressing down the initial traces

The central construction works with a sequence
$\langle X_\alpha:\alpha<\kappa^+\rangle$ of subsets of
$\kappa^+$, each having size below $\kappa$, under the
assumption $\kappa^{<\kappa}=\kappa$. We will retain
$\kappa^+$ many indices whose initial traces all equal one
root, and whose value sets form a common-root family.

The bounded-power hypothesis makes $\kappa$ regular. The
indices of cofinality $\kappa$ form a stationary subset of
$\kappa^+$. Intersect it with the small-set closure club.
At a retained index $\alpha$, the set
$X_\alpha\cap\alpha$ has size below
$\kappa=\operatorname{cf}(\alpha)$, so its supremum is
strictly below $\alpha$. The supremum assignment is therefore
regressive. Fodor's theorem makes that bound a fixed ordinal
$\beta$ on a stationary set.

All corresponding initial traces now lie in $\beta+1$.
There are at most $\kappa$ possible subsets of that bounded
interval of size below $\kappa$. A stationary set in the
regular successor has size $\kappa^+$, so the successor-sized
pigeonhole principle retains $\kappa^+$ indices with the
same exact trace $R$. The closure-club property then proves
that any two distinct value sets intersect in exactly $R$.

<details class="proof" markdown="1">
<summary>The actual stationary thinning</summary>

All domains used in the construction are bounded internal sets:
the cofinality class, the closure club, their intersection, the
stationary fibre of the supremum graph, and finally the fibre
of the exact trace graph. The first fibre is stationary by
Fodor. The second need only have full successor cardinality;
it is not incorrectly claimed to remain stationary.

If $\bigcup(X_\alpha\cap\alpha)=\beta$, every member of
that trace is at most $\beta$, so it belongs to $\beta+1$.
The successor is necessary because the supremum can itself
belong to the finite or successor-bounded trace. The trace
graph consequently takes values in the proved small-subset
carrier of $\beta+1$, whose cardinality is at most
$\kappa$.

For retained $\alpha<\gamma$, closure gives
$X_\alpha\subseteq\gamma$. Hence their intersection is
contained in $X_\gamma\cap\gamma=R$, while both trace
equalities give the reverse inclusion. The graph may repeat
values before thinning; distinct output sets still have
distinct indices, which suffices for the common-root assertion.
An injective enumeration will later ensure that the output
family itself has the full successor size.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

private theorem small_of_subset {A B k : V} (hAB : A ⊆ˢ B) (hB : CardinalLT B k) :
    CardinalLT A k := by
  apply cardinalLT_iff.mpr
  exact ⟨(cardinalLE_of_subset hAB).trans hB.1,
    fun hr => (cardinalLT_iff.mp hB).2 (hr.trans (cardinalLE_of_subset hAB))⟩

/-- **Source:** Jech, Chapter 9, stationary proof of the generalized delta lemma and Exercise 9.10, pp.118,123.
**Statement:** A successor-length sequence of smaller subsets of that successor admits a successor-sized set of indices with one exact initial trace and a common intersection root, under the bounded self-power hypothesis.
**Proof:** Intersect the prescribed-cofinality stationary set with the closure club, press down the trace suprema, and thin the exact trace graph using the small-subset bound and successor-sized pigeonhole principle.
**Formalization:** Returns actual index and root sets, an internal full-size bijection, the root's strict cardinal bound, exact trace equalities, and the actual image-family root property.
**Axiom note:** All applications of regularity, Fodor, and the union bound use the explicit AC premise; no hidden sequence of selections is introduced. -/
theorem stationary_delta_thinning (hAC : AxiomOfChoice V) {k f : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (hpow : cardinalPowBelow hAC k k = k)
    (hf : IsFunctionFrom f (cardinalSuccessor k) (power (cardinalSuccessor k)))
    (hsmall : ∀ a, a ∈ˢ cardinalSuccessor k → CardinalLT (value f a) k) :
    ∃ I R, I ⊆ˢ cardinalSuccessor k ∧ EquinumerousSets I (cardinalSuccessor k) ∧
      CardinalLT R k ∧ (∀ a, a ∈ˢ I → inter (value f a) a = R) ∧
      HasDeltaRoot (image (value f) I) R := by
  let l := cardinalSuccessor k
  have hkreg := selfPowerBelow_eq_implies_regular hAC hk hω hpow
  have hlreg : IsRegularCardinal l := cardinalSuccessor_regular hAC hk hω
  have hlord : IsOrdinal l := (cardinalSuccessor_isCardinal k).ordinal
  have hlu : (omega : V) ∈ˢ l :=
    cardinalSuccessor_mono hω omega (cardinalSuccessor_gt ordinal_omega)
  have hllim : IsLimitOrdinal l := infinite_cardinal_isLimit hlreg.1
    ((ordinal_infinite_iff_omega_subset hlord).mpr hlreg.2.1)
  have hsmallL : ∀ a, a ∈ˢ l → CardinalLT (value f a) l := by
    intro a ha
    exact cardinalLT_of_ordinal_bound hlreg.1 (cardinalSuccessor_gt hk.ordinal) (hsmall a ha).1
  have hC : IsClub l (smallSetClosureClub l f) := smallSetClosureClub_isClub hlreg hlu hf hsmallL
  let S := inter (cofinalityClass l k) (smallSetClosureClub l f)
  have hS : IsStationary l S :=
    (isStationary_cofinalityClass hlreg hkreg (cardinalSuccessor_gt hk.ordinal)).inter_club hC hlreg hlu
  have hcf : ∀ a, a ∈ˢ S → cofinality a = k :=
    fun _ ha => (mem_cofinalityClass.mp (mem_inter.mp ha).1).2
  have hpoint : ∀ a, a ∈ˢ S → IsLimitOrdinal a ∧ a ≠ empty := by
    intro a ha
    apply positive_limit_of_cofinality_ne_empty (hlord.mem (hS.subset a ha))
    intro hz
    exact ne_empty_of_mem (hω empty empty_mem_omega) ((hcf a ha).symm.trans hz)
  have htraceSmall : ∀ a, a ∈ˢ S → CardinalLT (inter (value f a) a) k :=
    fun a ha => small_of_subset (inter_subset_left _ _) (hsmall a (hS.subset a ha))
  have hsup : ∀ a, a ∈ˢ S → sUnion (inter (value f a) a) ∈ˢ a := by
    intro a ha
    have hs : CardinalLT (inter (value f a) a) (cofinality a) :=
      (hcf a ha).symm ▸ htraceSmall a ha
    exact (small_subset_bounded (hpoint a ha).1 (hpoint a ha).2 (inter_subset_right _ _) hs).2
  let b := graph S (fun a => sUnion (inter (value f a) a))
  have hb : IsRegressiveOn b S := by
    refine ⟨graph_isFunction _ _, dom_graph _ _, ?_, ?_⟩
    · intro a ha
      rw [value_graph_on S _ ha]
      exact (hlord.mem (hS.subset a ha)).mem (hsup a ha)
    · intro a ha _
      rw [value_graph_on S _ ha]
      exact hsup a ha
  obtain ⟨β, hβ, hT⟩ := fodor_fibre hAC hlreg hlu hS hb
  let T := stationaryFiber b S β
  have hTS : T ⊆ˢ S := sep_subset
  have hvalue : ∀ a, a ∈ˢ T → sUnion (inter (value f a) a) = β := by
    intro a ha
    exact (value_graph_on S (fun j => sUnion (inter (value f j) j)) (hTS a ha)).symm.trans
      (mem_stationaryFiber.mp ha).2
  have hnext : vsucc β ∈ˢ l := hllim.succ_mem hβ
  have htraceCarrier : ∀ a, a ∈ˢ T → inter (value f a) a ∈ˢ smallCardinalSubsets hAC (vsucc β) k := by
    intro a ha
    refine (mem_smallCardinalSubsets hAC).mpr ⟨?_, ?_⟩
    · intro x hx
      have hxOrd := (hlord.mem (hT.subset a ha)).mem (mem_inter.mp hx).2
      have hsub : x ⊆ˢ β := hvalue a ha ▸ subset_union_of_mem hx
      rcases (hxOrd.subset_iff (hlord.mem hβ)).mp hsub with he | hm
      · exact mem_vsucc.mpr (Or.inr he)
      · exact mem_vsucc.mpr (Or.inl hm)
    · have hs := (cardinality_lt_iff hAC).mpr (htraceSmall a (hTS a ha))
      rwa [cardinality_of_cardinal hAC hk] at hs
  let q := graph T (fun a => inter (value f a) a)
  have hq : IsFunctionFrom q T (smallCardinalSubsets hAC (vsucc β) k) :=
    graph_isFunctionFrom htraceCarrier
  obtain ⟨R, hR, hIsize⟩ := successor_function_large_fiber hAC hk hω
    (hT.equinumerous hlreg) hq (initialSmallSubsets_cardinalLE hAC hk hω hpow hnext)
  let I := stationaryFiber q T R
  have hIT : I ⊆ˢ T := sep_subset
  have hIl : I ⊆ˢ l := Subset.trans hIT hT.subset
  have htrace : ∀ a, a ∈ˢ I → inter (value f a) a = R := by
    intro a ha
    exact (value_graph_on T (fun j => inter (value f j) j) (hIT a ha)).symm.trans
      (mem_stationaryFiber.mp ha).2
  have hRsmall : CardinalLT R k := by
    apply (cardinality_lt_iff hAC).mp
    rw [cardinality_of_cardinal hAC hk]
    exact ((mem_smallCardinalSubsets hAC).mp hR).2
  refine ⟨I, R, hIl, hIsize, hRsmall, htrace,
    deltaRoot_of_equal_initial_traces hlord hIl htrace ?_⟩
  intro a _ c hc hac
  exact smallSetClosureClub_earlier hlord hf (mem_inter.mp (hTS c (hIT c hc))).2 hac

end Jech.Chapter09
