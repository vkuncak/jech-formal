import Jech.Chapter09.AlmostDisjoint
import Jech.Chapter04.CantorSpace
import Jech.Chapter05.ContinuumLimits
import Jech.Chapter05.UnionBounds

/-!
# Large almost disjoint families from binary histories

## Lemma 9.21

**Statement.** There is an almost disjoint family of $2^{\aleph_0}$
infinite subsets of $\omega$.

Let $S$ be the countable set of all finite binary sequences. For an
infinite binary sequence $f$, collect all of its finite initial
segments:

$$A_f=\{f\mathbin{\upharpoonright}n:n\in\omega\}.$$

Different lengths give different graphs because their domains differ,
so $A_f$ is countably infinite. If $f$ and $g$ differ at coordinate
$d$, a common initial segment can have length at most $d$. Thus
$A_f\cap A_g$ is finite. The family of these prefix sets has exactly
as many members as the set of infinite binary sequences: distinct
infinite sequences have different prefix sets.

Finally, use one internal injection from $S$ into $\omega$. Taking
images preserves each member's size, every intersection size, and the
number of distinct members. This yields the stated family on the
actual carrier $\omega$.

<details class="proof" markdown="1">
<summary>Proof and its cardinal generalization</summary>

Work first with binary functions on an ordinal $\kappa$. The set of
all binary sequences of shorter length is the internal union

$$S_\kappa=\bigcup_{\alpha<\kappa}{}^\alpha 2.$$

For $f:\kappa\to 2$, put
$A_f=\{f\mathbin{\upharpoonright}\alpha:\alpha<\kappa\}$.
The exact restriction-domain law gives a bijection between
$\kappa$ and $A_f$. For unequal functions choose one differing
coordinate $d$. If
$f\mathbin{\upharpoonright}\alpha
=g\mathbin{\upharpoonright}\beta$, equality of domains gives
$\alpha=\beta$. If $d<\alpha$, evaluation at $d$ contradicts
the chosen difference. Therefore every common prefix belongs to
the image of $d+1$ under the prefix assignment.

For an infinite cardinal $\kappa$, the ordinal $d+1$ is still below
$\kappa$. The common-prefix set consequently has cardinality below
$\kappa$. At a limit domain, the prefix set recovers every coordinate
by looking at a prefix of successor length, which proves that the
map $f\mapsto A_f$ is injective. Its actual graph is a bijection
onto the family of prefix sets.

The natural-number construction uses the already verified internal
injection of finite binary sequences into $\omega$ and needs no AC.
AC appears only when expressing its size by the canonical continuum
cardinal, or when obtaining the general short-sequence bound below.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, the prefix carrier in Lemma 9.21 and Exercise 9.11, pp.118,122.
**Definition:** The short binary sequence carrier is the union of all binary function spaces with domain in the length bound.
**Rationale:** Prefixes of every full binary function lie in one common internal set.
**Formalization:** Replacement, Union, and the actual functionSet construction provide that carrier. -/
noncomputable def binaryShortSequences (a : V) : V :=
  sUnion (image (fun b => functionSet b (vsucc (vsucc empty))) a)

/-- **Source:** Jech, Chapter 9, short-sequence membership in Lemma 9.21, p.118.
**Statement:** A short binary sequence is precisely an internal binary function whose domain belongs to the length bound.
**Proof:** Unpack the union, image, and function-space membership laws.
**Formalization:** The domain witness is an actual internal set. -/
theorem mem_binaryShortSequences {a s : V} :
    s ∈ˢ binaryShortSequences a ↔ ∃ b, b ∈ˢ a ∧ IsFunctionFrom s b (vsucc (vsucc empty)) := by
  constructor
  · intro hs
    obtain ⟨F, hF, hsF⟩ := mem_sUnion.mp hs
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hF
    exact ⟨b, hb, mem_functionSet.mp hsF⟩
  · rintro ⟨b, hb, hs⟩
    exact mem_sUnion.mpr ⟨functionSet b (vsucc (vsucc empty)), mem_image.mpr ⟨b, hb, rfl⟩,
      mem_functionSet.mpr hs⟩

/-- **Source:** Jech, Chapter 9, the set A_f in Lemma 9.21, p.118.
**Definition:** The prefix set of a function contains its restrictions to all lengths in the specified bound.
**Rationale:** One long function supplies a large set of mutually coherent shorter histories.
**Formalization:** Prefixes are the existing actual restriction graphs, collected by Replacement. -/
noncomputable def prefixSet (a f : V) : V := image (restrict f) a

/-- **Source:** Jech, Chapter 9, the family in Lemma 9.21, p.118.
**Definition:** The binary prefix family is the image of all full binary functions under the prefix-set assignment.
**Rationale:** Distinct full functions will give distinct almost disjoint family members.
**Formalization:** This is an actual family of internal sets. -/
noncomputable def binaryPrefixFamily (a : V) : V :=
  image (prefixSet a) (functionSet a (vsucc (vsucc empty)))

private theorem prefix_domain {a f b : V} (ha : IsOrdinal a) (hfa : a ⊆ˢ dom f) (hb : b ∈ˢ a) :
    dom (restrict f b) = b := dom_restrict_eq_of_subset (Subset.trans (ha.subset_of_mem hb) hfa)

/-- **Source:** Jech, Chapter 9, size of A_f in Lemma 9.21, p.118.
**Statement:** A prefix set is equinumerous with its ordinal length bound whenever that bound is contained in the original graph's domain.
**Proof:** Different prefix lengths have different exact domains, making the prefix assignment an injection onto its image.
**Formalization:** The witness is an actual graph on the length ordinal. -/
theorem prefixSet_equinumerous {a f : V} (ha : IsOrdinal a) (hfa : a ⊆ˢ dom f) :
    EquinumerousSets (prefixSet a f) a := by
  apply EquinumerousSets.symm
  refine ⟨graph a (restrict f), graph_isBijectionFrom
    (fun b hb => mem_image.mpr ⟨b, hb, rfl⟩) ?_ ?_⟩
  · intro b c hb hc he
    have hd := congrArg dom he
    rwa [prefix_domain ha hfa hb, prefix_domain ha hfa hc] at hd
  · intro s hs
    obtain ⟨b, hb, he⟩ := mem_image.mp hs
    exact ⟨b, hb, he.symm⟩

/-- **Source:** Jech, Chapter 9, prefix membership in Lemma 9.21, p.118.
**Statement:** The prefix set of a binary function lies in the short binary sequence carrier.
**Proof:** Restriction has the exact shorter domain and retains its binary output bound.
**Formalization:** Each member is an actual function graph of the asserted length. -/
theorem prefixSet_subset_binaryShortSequences {a f : V} (ha : IsOrdinal a)
    (hf : IsFunctionFrom f a (vsucc (vsucc empty))) : prefixSet a f ⊆ˢ binaryShortSequences a := by
  intro s hs
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hs
  refine mem_binaryShortSequences.mpr ⟨b, hb, restrict_isFunction hf.1 b,
    prefix_domain ha (hf.2.1.symm ▸ Subset.refl a) hb, ?_⟩
  exact Subset.trans (ran_mono (restrict_subset f b)) hf.2.2

/-- **Source:** Jech, Chapter 9, common-prefix bound in Lemma 9.21, p.118.
**Statement:** For unequal functions on an ordinal, all common proper prefixes have lengths at most one fixed differing coordinate.
**Proof:** Equal prefix graphs have equal domains; a longer common prefix would agree at the chosen differing coordinate.
**Formalization:** The small bound is the actual prefix image of a successor ordinal. -/
theorem prefixSet_common_bound {a f g X Y : V} (ha : IsOrdinal a)
    (hf : IsFunctionFrom f a X) (hg : IsFunctionFrom g a Y) (hne : f ≠ g) :
    ∃ d, d ∈ˢ a ∧ inter (prefixSet a f) (prefixSet a g) ⊆ˢ prefixSet (vsucc d) f := by
  classical
  have hex : ∃ d, d ∈ˢ a ∧ value f d ≠ value g d := by
    apply Classical.byContradiction
    intro hn
    apply hne
    apply function_ext hf.1 hg.1 (hf.2.1.trans hg.2.1.symm)
    intro d hd
    apply Classical.byContradiction
    intro hneq
    exact hn ⟨d, hf.2.1 ▸ hd, hneq⟩
  obtain ⟨d, hd, hdiff⟩ := hex
  refine ⟨d, hd, ?_⟩
  intro s hs
  obtain ⟨b, hb, hsb⟩ := mem_image.mp (mem_inter.mp hs).1
  obtain ⟨c, hc, hsc⟩ := mem_image.mp (mem_inter.mp hs).2
  have hprefix : restrict f b = restrict g c := hsb.symm.trans hsc
  have hbc : b = c := by
    have h := congrArg dom hprefix
    rwa [prefix_domain ha (hf.2.1.symm ▸ Subset.refl a) hb,
      prefix_domain ha (hg.2.1.symm ▸ Subset.refl a) hc] at h
  subst c
  have hnot : ¬ d ∈ˢ b := by
    intro hdb
    have h := congrArg (fun q => value q d) hprefix
    rw [value_restrict hf.1 (hf.2.1.symm ▸ hd) hdb,
      value_restrict hg.1 (hg.2.1.symm ▸ hd) hdb] at h
    exact hdiff h
  have hbd : b ∈ˢ vsucc d := by
    rcases (ha.mem hb).trichotomy (ha.mem hd) with hbd | hbd | hdb
    · exact mem_vsucc.mpr (Or.inl hbd)
    · exact mem_vsucc.mpr (Or.inr hbd)
    · exact (hnot hdb).elim
  exact mem_image.mpr ⟨b, hbd, hsb⟩

/-- **Source:** Jech, Chapter 9, distinctness of family members in Lemma 9.21, p.118.
**Statement:** On a limit ordinal domain, equality of prefix sets implies equality of the original functions.
**Proof:** The prefix of successor length retains any requested coordinate; matching prefix graphs have equal domains and hence equal retained values.
**Formalization:** The limit-domain hypothesis ensures that every successor prefix is included. -/
theorem prefixSet_injective {a f g X Y : V} (ha : IsLimitOrdinal a)
    (hf : IsFunctionFrom f a X) (hg : IsFunctionFrom g a Y)
    (he : prefixSet a f = prefixSet a g) : f = g := by
  apply function_ext hf.1 hg.1 (hf.2.1.trans hg.2.1.symm)
  intro d hd
  have hda : d ∈ˢ a := hf.2.1 ▸ hd
  have hdnext := ha.succ_mem hda
  have hp : restrict f (vsucc d) ∈ˢ prefixSet a g := he ▸ mem_image.mpr ⟨vsucc d, hdnext, rfl⟩
  obtain ⟨b, hb, hp⟩ := mem_image.mp hp
  have hbnext : vsucc d = b := by
    have h := congrArg dom hp
    rwa [prefix_domain ha.1 (hf.2.1.symm ▸ Subset.refl a) hdnext,
      prefix_domain ha.1 (hg.2.1.symm ▸ Subset.refl a) hb] at h
  have h := congrArg (fun q => value q d) hp
  rw [value_restrict hf.1 hd (self_mem_vsucc d),
    value_restrict hg.1 (hg.2.1.symm ▸ hda) (hbnext ▸ self_mem_vsucc d)] at h
  exact h

/-- **Source:** Jech, Chapter 9, family cardinality in Lemma 9.21, p.118.
**Statement:** At a limit length, the binary prefix family is equinumerous with the full binary function space.
**Proof:** The prefix-set assignment is injective and is onto its actual image by construction.
**Formalization:** The bijection is the actual graph of that assignment. -/
theorem binaryPrefixFamily_equinumerous {a : V} (ha : IsLimitOrdinal a) :
    EquinumerousSets (binaryPrefixFamily a) (functionSet a (vsucc (vsucc empty))) := by
  apply EquinumerousSets.symm
  refine ⟨graph (functionSet a (vsucc (vsucc empty))) (prefixSet a), graph_isBijectionFrom
    (fun f hf => mem_image.mpr ⟨f, hf, rfl⟩) ?_ ?_⟩
  · intro f g hf hg he
    exact prefixSet_injective ha (mem_functionSet.mp hf) (mem_functionSet.mp hg) he
  · intro X hX
    obtain ⟨f, hf, he⟩ := mem_image.mp hX
    exact ⟨f, hf, he.symm⟩

/-- **Source:** Jech, Chapter 9, prefix construction in Lemma 9.21 and Exercise 9.11, pp.118,122.
**Statement:** For every infinite cardinal k, the binary prefix family is almost disjoint on the short-sequence carrier, with members of size k and intersections smaller than k.
**Proof:** Prefix lengths give the member bijections, and a differing coordinate bounds each common-prefix set by a successor ordinal below k.
**Formalization:** This construction needs no regularity or Choice; only the later carrier-size bound may require additional hypotheses. -/
theorem binaryPrefixFamily_almostDisjoint {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) :
    IsAlmostDisjointFamilyOn k (binaryShortSequences k) (binaryPrefixFamily k) := by
  have hl := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hω)
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hX
    exact mem_power.mpr (prefixSet_subset_binaryShortSequences hk.ordinal (mem_functionSet.mp hf))
  · intro X hX
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hX
    exact prefixSet_equinumerous hk.ordinal ((mem_functionSet.mp hf).2.1.symm ▸ Subset.refl k)
  · intro X hX Y hY hne
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hX
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hY
    have hf' := mem_functionSet.mp hf
    have hg' := mem_functionSet.mp hg
    obtain ⟨d, hd, hbound⟩ := prefixSet_common_bound hk.ordinal hf' hg'
      (fun he => hne (congrArg (prefixSet k) he))
    have hsucc := hl.succ_mem hd
    apply cardinalLT_of_ordinal_bound hk hsucc
    exact (cardinalLE_of_subset hbound).trans
      (prefixSet_equinumerous (hk.ordinal.mem hsucc)
        (hf'.2.1.symm ▸ hk.ordinal.subset_of_mem hsucc)).cardinalLE

/-- **Source:** Jech, Chapter 9, final carrier conversion in Lemma 9.21 and Exercise 9.11, pp.118,122.
**Statement:** If short binary sequences inject into an infinite cardinal k, there is a k-almost-disjoint family of subsets of k equinumerous with all full binary functions on k.
**Proof:** Transport the actual prefix family through the supplied carrier injection; the family-level image bijection retains its exact size.
**Formalization:** All witnesses are internal sets and graphs, and the carrier injection is an explicit hypothesis. -/
theorem almostDisjoint_from_short_sequences {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hshort : CardinalLE (binaryShortSequences k) k) :
    ∃ F, IsAlmostDisjointFamilyOn k k F ∧ EquinumerousSets F (functionSet k (vsucc (vsucc empty))) := by
  obtain ⟨e, he⟩ := hshort
  have hfamily := binaryPrefixFamily_almostDisjoint hk hω
  refine ⟨image (fun X => image (value e) X) (binaryPrefixFamily k),
    almostDisjointFamily_image he hfamily, ?_⟩
  exact (subsetFamily_image_equinumerous he hfamily.1).symm.trans
    (binaryPrefixFamily_equinumerous
      (infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hω)))

/-- **Source:** Jech, Chapter 9, Lemma 9.21, p.118, Choice-free carrier form.
**Statement:** There is an actual almost disjoint family of infinite subsets of omega equinumerous with the full binary omega-function space.
**Proof:** Finite binary sequences inject into omega; apply the prefix construction and the exact omega-definition bridge.
**Formalization:** Neither the family construction nor its internal size witness requires AC. -/
theorem almostDisjoint_binary_omega :
    ∃ F : V, IsAlmostDisjointFamily F ∧ EquinumerousSets F (functionSet omega (vsucc (vsucc empty))) := by
  have hshort : CardinalLE (binaryShortSequences (omega : V)) omega :=
    binarySequences_atMostCountable.cardinalLE
  obtain ⟨F, hF, he⟩ := almostDisjoint_from_short_sequences omega_isCardinal (Subset.refl omega) hshort
  exact ⟨F, almostDisjointFamily_iff_omega.mpr hF, he⟩

/-- **Source:** Jech, Chapter 9, Lemma 9.21, p.118, cardinal notation.
**Statement:** Under explicit AC for cardinal normalization, there is an almost disjoint family of infinite subsets of omega whose cardinality is exactly the continuum.
**Proof:** Normalize the previously constructed actual bijection with binary omega-functions.
**Formalization:** The mathematical family construction is Choice-free; the parameter enters only the canonical cardinality notation. -/
theorem lemma_9_21 (hAC : AxiomOfChoice V) :
    ∃ F : V, IsAlmostDisjointFamily F ∧ cardinality hAC F = continuum hAC omega := by
  obtain ⟨F, hF, he⟩ := almostDisjoint_binary_omega (V := V)
  exact ⟨F, hF, cardinality_congr hAC he⟩

/-!
## Exercise 9.11

**Statement.** Suppose $\kappa$ is an infinite cardinal and
$2^{<\kappa}=\kappa$. Then there is an almost disjoint family of
$2^\kappa$ subsets of $\kappa$, each of size $\kappa$.

The remaining issue is the size of the common prefix carrier. For
each $\alpha<\kappa$, replace $\alpha$ by its cardinality when
counting ${}^\alpha 2$. This cardinal is below $\kappa$, so the
bounded-power hypothesis gives $|{}^\alpha 2|\leq\kappa$. There
are at most $\kappa$ such function spaces. The proved union bound,
using explicit AC to select their injections, gives
$|S_\kappa|\leq\kappa$. Prefixes of one constant binary function
give the reverse injection, hence $|S_\kappa|=\kappa$.

<details class="proof" markdown="1">
<summary>Solution</summary>

Construct the prefix family on $S_\kappa$ as above. It has exactly
$2^\kappa$ members, each of size $\kappa$, and each intersection
of distinct members injects into a successor ordinal below
$\kappa$. Transport the whole family through the internal injection
$S_\kappa\to\kappa$ obtained from the union bound. The image
construction preserves all three cardinality assertions.

This proof does not use regularity of $\kappa$: the differing
coordinate supplies a bounded intersection directly. The infinitude
assumption remains explicit, as required by the surrounding
infinite-cardinal context of the source.

</details>
-/

/-- **Source:** Jech, Chapter 9, the short-sequence carrier in Exercise 9.11, p.122.
**Statement:** Every ordinal injects into its carrier of shorter binary sequences.
**Proof:** Take all prefixes of one constant-zero binary function; different lengths have different domains.
**Formalization:** The injection factors through one actual prefix set and uses no Choice. -/
theorem cardinalLE_binaryShortSequences {k : V} (hk : IsOrdinal k) :
    CardinalLE k (binaryShortSequences k) := by
  let f := graph k (fun _ => (empty : V))
  have hf : IsFunctionFrom f k (vsucc (vsucc empty)) :=
    graph_isFunctionFrom (fun _ _ => mem_two_iff.mpr (Or.inl rfl))
  exact (prefixSet_equinumerous hk (hf.2.1.symm ▸ Subset.refl k)).symm.cardinalLE.trans
    (cardinalLE_of_subset (prefixSet_subset_binaryShortSequences hk hf))

/-- **Source:** Jech, Chapter 9, carrier-size bound in Exercise 9.11, p.122.
**Statement:** If k is infinite and its bounded binary power is k, all binary sequences of lengths below k together inject into k.
**Proof:** Each individual function space has size at most the bounded power; the index family has size at most k, and the explicit-AC infinite union bound applies.
**Formalization:** The varying ordinal domains are normalized by their proved internal cardinalities, and the union is the actual short-sequence carrier.
**Axiom note:** The uniform family of fibre injections is selected by the existing union-bound theorem with the supplied AC parameter. -/
theorem binaryShortSequences_cardinalLE (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) (hbound : continuumBelow hAC k = k) :
    CardinalLE (binaryShortSequences k) k := by
  apply union_cardinalLE_infinite hAC hk hω
    ((cardinality_le_iff hAC).mp (cardinality_image_le hAC k (fun b => functionSet b (vsucc (vsucc empty)))))
  intro X hX
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hX
  have hsmall : cardinality hAC b ∈ˢ k := by
    have h := (cardinality_lt_iff hAC).mpr
      (cardinalLT_of_ordinal_bound hk hb (CardinalLE.refl b))
    rwa [cardinality_of_cardinal hAC hk] at h
  have hp := cardinalPow_le_below (k := (vsucc (vsucc empty))) hAC (cardinality_isCardinal hAC b) hsmall
  rw [cardinalPow_cardinality_exponent] at hp
  change cardinalPow hAC (vsucc (vsucc empty)) b ⊆ˢ continuumBelow hAC k at hp
  rw [hbound] at hp
  apply (cardinality_le_iff hAC).mp
  rw [cardinality_of_cardinal hAC hk]
  exact hp

/-- **Source:** Jech, Chapter 9, the exact short-sequence size in the hint to Exercise 9.11, p.122.
**Statement:** Under the bounded-power hypothesis, the carrier of all shorter binary sequences is equinumerous with the infinite cardinal k.
**Proof:** Combine the union-bound injection with the injection supplied by constant-function prefixes and apply Cantor–Bernstein.
**Formalization:** The resulting equivalence has an actual internal bijection witness. -/
theorem binaryShortSequences_equinumerous (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) (hbound : continuumBelow hAC k = k) :
    EquinumerousSets (binaryShortSequences k) k :=
  cantor_bernstein (binaryShortSequences_cardinalLE hAC hk hω hbound)
    (cardinalLE_binaryShortSequences hk.ordinal)

/-- **Source:** Jech, Chapter 9, Exercise 9.11, p.122.
**Statement:** For every infinite cardinal k with bounded binary power equal to k, an almost disjoint family of k-sized subsets of k has exactly continuum(k) members, under explicit AC.
**Proof:** Bound the actual short-sequence carrier, transport the prefix family into k, and normalize the family bijection with the binary function space.
**Formalization:** Member size, small pairwise intersections, and the exact number of members are all internal cardinal assertions; regularity is unnecessary for this stronger form. -/
theorem exercise_9_11 (hAC : AxiomOfChoice V) {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hbound : continuumBelow hAC k = k) :
    ∃ F, IsAlmostDisjointFamilyOn k k F ∧ cardinality hAC F = continuum hAC k := by
  obtain ⟨F, hF, he⟩ := almostDisjoint_from_short_sequences hk hω
    (binaryShortSequences_cardinalLE hAC hk hω hbound)
  exact ⟨F, hF, cardinality_congr hAC he⟩

end Jech.Chapter09
