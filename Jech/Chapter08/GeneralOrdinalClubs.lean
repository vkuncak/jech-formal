import Jech.Chapter08.NormalCofinalSequences
import Jech.Chapter08.NormalFilters

/-!
# Clubs in ordinals of uncountable cofinality

## The ambient ordinal need not be a cardinal

Let $\alpha$ be a limit ordinal with
$\operatorname{cf}\alpha>\omega$. Closedness, unboundedness,
and stationarity have exactly their previous meanings, now
inside $\alpha$. The reason the club arguments continue to
work is precise: every countable sequence below $\alpha$ has
supremum below $\alpha$. Regularity of $\alpha$ itself is
unnecessary.

In particular two clubs still have club intersection. The same
least-point alternation as in Lemma 8.2 produces a common limit
above any prescribed starting point. Its supremum stays below
$\alpha$ because its domain is $\omega$, shorter than
$\operatorname{cf}\alpha$.

We then compare $\alpha$ with its cofinality by an actual
normal cofinal sequence. A closed cofinal image preserves
clubs, and the inverse image of a club is club. Consequently
stationarity is equivalent to stationarity of the inverse image
under **every** such sequence. Existence of one such sequence
was proved by the continuous-envelope construction.

<details class="proof" markdown="1">
<summary>What changes in the intersection proof</summary>

The upward recursion and its intermediate witnesses are
unchanged. Only the bound on its final supremum changes: use
$\omega<\operatorname{cf}\alpha$ in the small-domain
boundedness theorem, rather than rewriting cofinality as the
ambient cardinal. All limit-point and closedness arguments are
already ordinal arguments.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private theorem ordinal_le_lt_mem {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive b a hbc hm

/-- **Source:** Jech, Chapter 8, generalization of Lemma 8.2 to ordinals of uncountable cofinality, p.99.
**Statement:** A strictly upward internal omega-iteration below such an ordinal has a positive limit below that ordinal and above every term.
**Proof:** Natural induction keeps the values in the target, successive terms lie below the range supremum, and the omega domain is shorter than the target's cofinality.
**Formalization:** Generalizes only the cofinality bound; the same actual omega-recursion graph is used. -/
theorem omegaIteration_bounded_ordinal {a x : V} (ha : IsLimitOrdinal a) (han : a ≠ empty)
    (hu : (omega : V) ∈ˢ cofinality a) (hx : x ∈ˢ a) (H : V → V)
    (hH : ∀ y, y ∈ˢ a → H y ∈ˢ a ∧ y ∈ˢ H y) :
    IsFunctionFrom (omegaIteration H x) omega a ∧
      IsLimitPoint (ran (omegaIteration H x)) (sequenceSup (omegaIteration H x)) ∧
      sequenceSup (omegaIteration H x) ∈ˢ a ∧
      ∀ n, n ∈ˢ (omega : V) → value (omegaIteration H x) n ∈ˢ sequenceSup (omegaIteration H x) := by
  let s := omegaIteration H x
  have hs := omegaIteration_sequence H x
  have hval : ∀ n, n ∈ˢ (omega : V) → value s n ∈ˢ a := by
    apply natural_induction
    · rw [omegaIteration_zero]
      exact hx
    · intro n hn ih
      rw [omegaIteration_succ H x hn]
      exact (hH _ ih).1
  have hf : IsFunctionFrom s omega a := ⟨hs.2.1, hs.2.2, by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := (sequence_enumerates_range hs).mp hy
    exact hval n hn⟩
  have hbelow : ∀ n, n ∈ˢ (omega : V) → value s n ∈ˢ sequenceSup s := by
    intro n hn
    apply (mem_sequenceSup hs.2.1).mpr
    refine ⟨vsucc n, hs.2.2.symm ▸ vsucc_mem_omega hn, ?_⟩
    rw [omegaIteration_succ H x hn]
    exact (hH _ (hval n hn)).2
  have hlim : IsLimitOrdinal (sequenceSup s) := sequenceSup_limit_of_terms_below hs.2.1
    (fun n hn => ha.1.mem (hval n (hs.2.2 ▸ hn)))
    (fun n hn => hbelow n (hs.2.2 ▸ hn))
  have hne := ne_empty_of_mem (hbelow empty empty_mem_omega)
  refine ⟨hf, (isLimitPoint_iff_above hlim hne).mpr ?_,
    (small_domain_bounded ha han hu hf).2, hbelow⟩
  intro y hy
  obtain ⟨n, hn, hyn⟩ := (mem_sequenceSup hs.2.1).mp hy
  have hnω := hs.2.2 ▸ hn
  exact ⟨value s n, (sequence_enumerates_range hs).mpr ⟨n, hnω, rfl⟩, hbelow n hnω, hyn⟩

/-- **Source:** Jech, Chapter 8, general-ordinal limit argument for clubs, p.99.
**Statement:** If every step of an upward iteration passes through a point of a prescribed subset, the iteration supremum is a limit point of that subset.
**Proof:** Move above any predecessor to one term and then to the intermediate subset witness, which is still below the next term's bound.
**Formalization:** Uses uncountable cofinality of the target, with no regular-cardinal assumption. -/
theorem omegaIteration_ordinal_limitPoint_of_between {a x C : V}
    (ha : IsLimitOrdinal a) (han : a ≠ empty) (hu : (omega : V) ∈ˢ cofinality a)
    (hx : x ∈ˢ a) (H : V → V) (hH : ∀ y, y ∈ˢ a → H y ∈ˢ a ∧ y ∈ˢ H y)
    (hC : C ⊆ˢ a)
    (hbetween : ∀ y, y ∈ˢ a → ∃ z, z ∈ˢ C ∧ y ∈ˢ z ∧ z ⊆ˢ H y) :
    IsLimitPoint C (sequenceSup (omegaIteration H x)) := by
  have hs := omegaIteration_sequence H x
  have hi := omegaIteration_bounded_ordinal ha han hu hx H hH
  apply (isLimitPoint_iff_above hi.2.1.1 hi.2.1.2.1).mpr
  intro y hy
  obtain ⟨n, hn, hyn⟩ := (mem_sequenceSup hs.2.1).mp hy
  have hnω := hs.2.2 ▸ hn
  have hna := function_value_mem hi.1 hnω
  obtain ⟨z, hzC, hnz, hzH⟩ := hbetween _ hna
  have hzO := ha.1.mem (hC z hzC)
  have hnext : H (value (omegaIteration H x) n) ∈ˢ sequenceSup (omegaIteration H x) := by
    have h := hi.2.2.2 (vsucc n) (vsucc_mem_omega hnω)
    rwa [omegaIteration_succ H x hnω] at h
  exact ⟨z, hzC,
    ordinal_le_lt_mem hzO (ha.1.mem (hH _ hna).1) hi.2.1.1.1 hzH hnext,
    hzO.transitive _ _ hnz hyn⟩

/-- **Source:** Jech, Chapter 8, Lemma 8.2 for ordinals of uncountable cofinality, p.99.
**Statement:** Two clubs in a limit ordinal of uncountable cofinality have club intersection.
**Proof:** Alternate least higher points of the two clubs and use the bounded omega supremum as their common limit point.
**Formalization:** Retains the original ordinal club predicate and supplies the exact cofinality hypothesis needed by the construction. -/
theorem IsClub.inter_ordinal {a C D : V} (hC : IsClub a C) (hD : IsClub a D)
    (ha : IsLimitOrdinal a) (han : a ≠ empty) (hu : (omega : V) ∈ˢ cofinality a) :
    IsClub a (Jech.Chapter01.inter C D) := by
  refine ⟨hC.toIsClosedIn.inter hD.toIsClosedIn, ?_⟩
  apply (cofinalSubset_iff_above ha.1 (Subset.trans (inter_subset_left C D) hC.subset)).mpr
  intro x hx
  let H := fun y => nextIn a D (nextIn a C y)
  have hc := fun y hy => nextIn_spec ha.1 hC.unbounded (a := y) hy
  have hd := fun y hy => nextIn_spec ha.1 hD.unbounded (hc y hy).1
  have hH : ∀ y, y ∈ˢ a → H y ∈ˢ a ∧ y ∈ˢ H y := by
    intro y hy
    exact ⟨(hd y hy).1, (ha.1.mem (hd y hy).1).transitive _ _ (hd y hy).2.2 (hc y hy).2.2⟩
  have hi := omegaIteration_bounded_ordinal ha han hu hx H hH
  have hpC := omegaIteration_ordinal_limitPoint_of_between ha han hu hx H hH hC.subset (by
    intro y hy
    exact ⟨nextIn a C y, (hc y hy).2.1, (hc y hy).2.2,
      (ha.1.mem (hd y hy).1).subset_of_mem (hd y hy).2.2⟩)
  have hpD := omegaIteration_ordinal_limitPoint_of_between ha han hu hx H hH hD.subset (by
    intro y hy
    exact ⟨H y, (hd y hy).2.1, (hH y hy).2, Subset.refl _⟩)
  refine ⟨sequenceSup (omegaIteration H x),
    mem_inter.mpr ⟨hC.mem_of_limitPoint _ hi.2.2.1 hpC, hD.mem_of_limitPoint _ hi.2.2.1 hpD⟩, ?_⟩
  have h := hi.2.2.2 empty empty_mem_omega
  rwa [omegaIteration_zero] at h

/-- **Source:** Jech, Chapter 8, general-ordinal limit-point clubs used by the trace argument, pp.99–100.
**Statement:** The limit points of an unbounded subset of an ordinal of uncountable cofinality form a club.
**Proof:** Closedness is the limit-of-limit-points argument; iterate the least higher point of the set to obtain unboundedly many limit points.
**Formalization:** The cofinality condition replaces regularity of the ambient ordinal. -/
theorem limitPoints_isClub_ordinal {a C : V} (ha : IsLimitOrdinal a) (han : a ≠ empty)
    (hu : (omega : V) ∈ˢ cofinality a) (hC : IsCofinalSubset C a) :
    IsClub a (limitPoints a C) := by
  refine ⟨limitPoints_closed a C, ?_⟩
  apply (cofinalSubset_iff_above ha.1 sep_subset).mpr
  intro x hx
  let H := nextIn a C
  have hs := fun y hy => nextIn_spec ha.1 hC (a := y) hy
  have hH : ∀ y, y ∈ˢ a → H y ∈ˢ a ∧ y ∈ˢ H y := fun y hy => ⟨(hs y hy).1, (hs y hy).2.2⟩
  have hi := omegaIteration_bounded_ordinal ha han hu hx H hH
  have hp := omegaIteration_ordinal_limitPoint_of_between ha han hu hx H hH hC.1 (by
    intro y hy
    exact ⟨H y, (hs y hy).2.1, (hH y hy).2, Subset.refl _⟩)
  refine ⟨sequenceSup (omegaIteration H x), mem_limitPoints.mpr ⟨hi.2.2.1, hp⟩, ?_⟩
  have h := hi.2.2.2 empty empty_mem_omega
  rwa [omegaIteration_zero] at h

/-!
## Images and inverse images under a normal cofinal map

The normal map need not fill the target ordinal. Its range is
a club, which is enough for comparing stationary sets. To see
why closed images are closed, let $x$ be a limit point of an
image. Choose the least index whose value is at least $x$.
All earlier values lie below $x$, and the image points below
$x$ are cofinal there. Their indices make the least index a
positive limit point of the original closed set. Continuity
therefore identifies its value with $x$.

For inverse images, a limit point of the preimage gives
cofinally many earlier values in the target closed set.
Their supremum is the current value by normality, so closedness
puts that value in the target set. Unboundedness of a club
preimage follows by intersecting the target club with the
normal map's club range.
-/

/-- **Source:** Jech, Chapter 8, normal cofinal maps in the stationarity criterion, p.99.
**Statement:** Strict order comparison of values of a normal cofinal sequence is equivalent to comparison of their domain indices.
**Proof:** Strict increase gives one direction; ordinal trichotomy rules out equal and reversed indices in the other.
**Formalization:** The source and target may be different ordinals. -/
theorem IsNormalCofinalSequence.lt_iff {f b a i j : V} (hf : IsNormalCofinalSequence f b a)
    (ha : IsOrdinal a) (hi : i ∈ˢ b) (hj : j ∈ˢ b) :
    i ∈ˢ j ↔ value f i ∈ˢ value f j := by
  refine ⟨hf.cofinal.2.2.2 i hi j hj, ?_⟩
  intro h
  rcases (hf.cofinal.2.1.1.mem hi).trichotomy (hf.cofinal.2.1.1.mem hj) with hij | he | hji
  · exact hij
  · exact ((ha.mem (function_value_mem hf.cofinal.1.1 hj)).not_mem_self (he ▸ h)).elim
  · exact ((ha.mem (function_value_mem hf.cofinal.1.1 hi)).mem_asymm
      (hf.cofinal.2.2.2 j hj i hi hji) h).elim

/-- **Source:** Jech, Chapter 8, closed images under normal cofinal maps, p.99.
**Statement:** The image of a closed subset of the domain under a normal cofinal sequence is closed in its target ordinal.
**Proof:** The least coordinate reaching an image limit point is itself a positive limit point of the source closed set; continuity recovers the target point.
**Formalization:** The image is an actual Replacement set and no surjectivity onto the whole target is assumed. -/
theorem IsNormalCofinalSequence.closed_image {f b a C : V}
    (hf : IsNormalCofinalSequence f b a) (ha : IsOrdinal a) (hC : IsClosedIn b C) :
    IsClosedIn a (image (value f) C) := by
  have hsub : image (value f) C ⊆ˢ a := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact function_value_mem hf.cofinal.1.1 (hC.subset i hi)
  refine ⟨hsub, ?_⟩
  intro x hxa hp
  obtain ⟨q, hq, hxq⟩ := (cofinalMap_iff_above ha hf.cofinal.1.1).mp hf.cofinal.1 x hxa
  let j := ordinalLeast b (fun i => x ⊆ˢ value f i)
  have hj := ordinalLeast_spec hf.cofinal.2.1.1 (fun i => x ⊆ˢ value f i)
    ⟨q, hq, (ha.mem (function_value_mem hf.cofinal.1.1 hq)).subset_of_mem hxq⟩
  have hjo := hf.cofinal.2.1.1.mem hj.1
  have hxo := ha.mem hxa
  have hprior : ∀ i, i ∈ˢ j → value f i ∈ˢ x := by
    intro i hij
    have hib := hf.cofinal.2.1.1.transitive j i hj.1 hij
    have hfi := ha.mem (function_value_mem hf.cofinal.1.1 hib)
    rcases hfi.trichotomy hxo with h | he | h
    · exact h
    · rcases hj.2.2 i hib (he.symm ▸ Subset.refl x) with heq | hji
      · have hbad := hij
        rw [heq] at hbad
        exact (hjo.not_mem_self hbad).elim
      · exact (hjo.mem_asymm hij hji).elim
    · rcases hj.2.2 i hib (hfi.subset_of_mem h) with heq | hji
      · have hbad := hij
        rw [heq] at hbad
        exact (hjo.not_mem_self hbad).elim
      · exact (hjo.mem_asymm hij hji).elim
  have habove : ∀ y, y ∈ˢ x → ∃ i, i ∈ˢ C ∧ i ∈ˢ j ∧ y ∈ˢ value f i := by
    intro y hy
    obtain ⟨z, hz, hzx, hyz⟩ := (isLimitPoint_iff_above hp.1 hp.2.1).mp hp y hy
    obtain ⟨i, hiC, rfl⟩ := mem_image.mp hz
    have hi := hC.subset i hiC
    exact ⟨i, hiC, (hf.lt_iff ha hi hj.1).mpr (hj.2.1 _ hzx), hyz⟩
  have hjn : j ≠ empty := by
    obtain ⟨i, _, hi, _⟩ := habove empty (hxo.zero_mem_iff.mpr hp.2.1)
    exact ne_empty_of_mem hi
  have hjl : IsLimitOrdinal j := hjo.limit_iff_succ_closed.mpr (by
    intro i hi
    obtain ⟨t, htC, ht, hit⟩ := habove (value f i) (hprior i hi)
    have hib := hf.cofinal.2.1.1.transitive j i hj.1 hi
    have hit' := (hf.lt_iff ha hib (hC.subset t htC)).mpr hit
    exact ordinal_le_lt_mem (hjo.mem hi).succ (hjo.mem ht) hjo
      ((hjo.mem ht).succ_subset_iff.mpr hit') ht)
  have hjp : IsLimitPoint C j := (isLimitPoint_iff_above hjl hjn).mpr (by
    intro i hi
    obtain ⟨t, htC, ht, hit⟩ := habove (value f i) (hprior i hi)
    have hib := hf.cofinal.2.1.1.transitive j i hj.1 hi
    exact ⟨t, htC, ht, (hf.lt_iff ha hib (hC.subset t htC)).mpr hit⟩)
  have hjC := hC.mem_of_limitPoint j hj.1 hjp
  have he : sequenceSup (graph j (value f)) = x := by
    rw [sequenceSup_graph]
    apply Subset.antisymm
    · apply union_subset_iff.mpr
      intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      exact hxo.subset_of_mem (hprior i hi)
    · intro y hy
      obtain ⟨i, _, hi, hyi⟩ := habove y hy
      exact mem_sUnion.mpr ⟨value f i, mem_image.mpr ⟨i, hi, rfl⟩, hyi⟩
  exact mem_image.mpr ⟨j, hjC, ((hf.continuous j hj.1 hjl hjn).trans he).symm⟩

/-- **Source:** Jech, Chapter 8, club images under normal cofinal maps, p.99.
**Statement:** A normal cofinal sequence sends every club in its domain to a club in its target ordinal.
**Proof:** Closedness was proved by continuity; cofinality of the image follows by moving first to a high sequence value and then to a higher source club point.
**Formalization:** The actual image set supplies the club witness. -/
theorem IsNormalCofinalSequence.club_image {f b a C : V}
    (hf : IsNormalCofinalSequence f b a) (ha : IsOrdinal a) (hC : IsClub b C) :
    IsClub a (image (value f) C) := by
  have hclosed := hf.closed_image ha hC.toIsClosedIn
  refine ⟨hclosed, (cofinalSubset_iff_above ha hclosed.subset).mpr ?_⟩
  intro x hx
  obtain ⟨i, hi, hxi⟩ := (cofinalMap_iff_above ha hf.cofinal.1.1).mp hf.cofinal.1 x hx
  obtain ⟨j, hj, hij⟩ := (cofinalSubset_iff_above hf.cofinal.2.1.1 hC.subset).mp hC.unbounded i hi
  exact ⟨value f j, mem_image.mpr ⟨j, hj, rfl⟩,
    (ha.mem (function_value_mem hf.cofinal.1.1 (hC.subset j hj))).transitive _ _
      (hf.cofinal.2.2.2 i hi j (hC.subset j hj) hij) hxi⟩

/-- **Source:** Jech, Chapter 8, closed inverse images under normal cofinal maps, p.99.
**Statement:** The inverse image of a closed target subset under a normal cofinal sequence is closed in the domain.
**Proof:** At a preimage limit point, the corresponding earlier target values in the closed set have supremum equal to the current value by continuity.
**Formalization:** Uses the Chapter 1 inverse image of the actual graph and a nonempty prefix subfamily. -/
theorem IsNormalCofinalSequence.closed_preimage {f b a C : V}
    (hf : IsNormalCofinalSequence f b a) (ha : IsOrdinal a) (hC : IsClosedIn a C) :
    IsClosedIn b (inverseImage f C) := by
  have hsub : inverseImage f C ⊆ˢ b := fun i hi => (preimage_mem_iff hf.cofinal.1.1).mp hi |>.1
  refine ⟨hsub, ?_⟩
  intro j hj hp
  let I := inter (inverseImage f C) j
  let q := graph I (value f)
  have hq : IsFunctionFrom q I C := graph_isFunctionFrom (by
    intro i hi
    exact ((preimage_mem_iff hf.cofinal.1.1).mp (mem_inter.mp hi).1).2)
  have hI : I ≠ empty := by
    obtain ⟨i, hi, hij, _⟩ := (isLimitPoint_iff_above hp.1 hp.2.1).mp hp
      empty (hp.1.1.zero_mem_iff.mpr hp.2.1)
    exact ne_empty_of_mem (mem_inter.mpr ⟨hi, hij⟩ : i ∈ˢ I)
  have he : sequenceSup q = value f j := by
    rw [hf.continuous j hj hp.1 hp.2.1]
    rw [sequenceSup_graph, sequenceSup_graph]
    apply Subset.antisymm
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_sUnion.mp hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      exact mem_sUnion.mpr ⟨value f i, mem_image.mpr ⟨i, (mem_inter.mp hi).2, rfl⟩, hxy⟩
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_sUnion.mp hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      obtain ⟨t, ht, htj, hit⟩ := (isLimitPoint_iff_above hp.1 hp.2.1).mp hp i hi
      have hib := hf.cofinal.2.1.1.transitive j i hj hi
      have htb := hsub t ht
      exact mem_sUnion.mpr ⟨value f t, mem_image.mpr ⟨t, mem_inter.mpr ⟨ht, htj⟩, rfl⟩,
        (ha.mem (function_value_mem hf.cofinal.1.1 htb)).transitive _ _
          (hf.cofinal.2.2.2 i hib t htb hit) hxy⟩
  have hs := hC.sequenceSup_mem ha hq hI (he.symm ▸ function_value_mem hf.cofinal.1.1 hj)
  exact (preimage_mem_iff hf.cofinal.1.1).mpr ⟨hj, he ▸ hs⟩

/-- **Source:** Jech, Chapter 8, club inverse images under normal cofinal maps, p.99.
**Statement:** When the target has uncountable cofinality, the inverse image of every club under a normal cofinal sequence is club.
**Proof:** The target club meets the normal map's club range unboundedly; strict comparison reflects those witnesses back to indices above any prescribed index.
**Formalization:** Requires no assumption that the normal map is onto the whole target. -/
theorem IsNormalCofinalSequence.club_preimage {f b a C : V}
    (hf : IsNormalCofinalSequence f b a) (ha : IsLimitOrdinal a) (han : a ≠ empty)
    (hu : (omega : V) ∈ˢ cofinality a) (hC : IsClub a C) : IsClub b (inverseImage f C) := by
  have hclosed := hf.closed_preimage ha.1 hC.toIsClosedIn
  have hR := hf.club_image ha.1 (isClub_whole hf.cofinal.2.1)
  have hRC := hR.inter_ordinal hC ha han hu
  refine ⟨hclosed, (cofinalSubset_iff_above hf.cofinal.2.1.1 hclosed.subset).mpr ?_⟩
  intro i hi
  obtain ⟨x, hx, hix⟩ := (cofinalSubset_iff_above ha.1 hRC.subset).mp hRC.unbounded
    (value f i) (function_value_mem hf.cofinal.1.1 hi)
  obtain ⟨j, hj, he⟩ := mem_image.mp (mem_inter.mp hx).1
  have hjC := (mem_inter.mp hx).2
  rw [he] at hjC hix
  exact ⟨j, (preimage_mem_iff hf.cofinal.1.1).mpr ⟨hj, hjC⟩, (hf.lt_iff ha.1 hi hj).mpr hix⟩

/-!
## The stationarity criterion and completeness of the filter

Let $f:\operatorname{cf}\alpha\to\alpha$ be any normal
cofinal map. If $S$ meets every club in $\alpha$, then its
inverse image meets every source club: the image of that club
is a target club. Conversely, if the inverse image is
stationary, the inverse image of any target club meets it, and
the common value belongs to both target sets. This proves the
“some, equivalently any” assertion in the source.

The club filter is $\operatorname{cf}\alpha$-complete.
Pull a small family of its members back to the regular cardinal
$\operatorname{cf}\alpha$. The resulting family is no larger
than the original one, so its intersection contains a club by
the established completeness theorem there. The image of that
club is a club in $\alpha$ contained in every original member.
This argument includes the empty family, whose relative
intersection is the whole ambient ordinal.
-/

/-- **Source:** Jech, Chapter 8, stationarity under normal cofinal maps, p.99.
**Statement:** A target subset is stationary exactly when its inverse image under a normal cofinal sequence is stationary.
**Proof:** Test source clubs using their club images and target clubs using their club inverse images.
**Formalization:** Both directions use actual internal image/preimage sets, and the target's uncountable cofinality is explicit. -/
theorem IsNormalCofinalSequence.stationary_preimage_iff {f b a S : V}
    (hf : IsNormalCofinalSequence f b a) (ha : IsLimitOrdinal a) (han : a ≠ empty)
    (hu : (omega : V) ∈ˢ cofinality a) (hS : S ⊆ˢ a) :
    IsStationary b (inverseImage f S) ↔ IsStationary a S := by
  constructor
  · intro hs
    refine ⟨hS, ?_⟩
    intro C hC
    obtain ⟨i, hiS, hiC⟩ := hs.meets _ (hf.club_preimage ha han hu hC)
    exact ⟨value f i, ((preimage_mem_iff hf.cofinal.1.1).mp hiS).2,
      ((preimage_mem_iff hf.cofinal.1.1).mp hiC).2⟩
  · intro hs
    refine ⟨fun i hi => ((preimage_mem_iff hf.cofinal.1.1).mp hi).1, ?_⟩
    intro D hD
    obtain ⟨x, hxS, hxD⟩ := hs.meets _ (hf.club_image ha.1 hD)
    obtain ⟨i, hi, he⟩ := mem_image.mp hxD
    exact ⟨i, (preimage_mem_iff hf.cofinal.1.1).mpr ⟨hD.subset i hi, he ▸ hxS⟩, hi⟩

/-- **Source:** Jech, Chapter 8, the some-normal-map stationarity criterion, p.99.
**Statement:** Stationarity in an ordinal of uncountable cofinality is equivalent to stationary inverse image under some normal map from its cofinality.
**Proof:** Construct a normal cofinal sequence and apply the exact transport equivalence.
**Formalization:** Existence of the map is proved, rather than included as an extra assumption. -/
theorem stationary_iff_some_normal_preimage {a S : V} (ha : IsLimitOrdinal a)
    (han : a ≠ empty) (hu : (omega : V) ∈ˢ cofinality a) (hS : S ⊆ˢ a) :
    IsStationary a S ↔ ∃ f, IsNormalCofinalSequence f (cofinality a) a ∧
      IsStationary (cofinality a) (inverseImage f S) := by
  constructor
  · intro hs
    obtain ⟨f, hf⟩ := normal_cofinal_sequence_exists ha han
    exact ⟨f, hf, (hf.stationary_preimage_iff ha han hu hS).mpr hs⟩
  · rintro ⟨f, hf, hs⟩
    exact (hf.stationary_preimage_iff ha han hu hS).mp hs

/-- **Source:** Jech, Chapter 8, the any-normal-map stationarity criterion, p.99.
**Statement:** Stationarity is equivalent to stationary inverse image under every normal cofinal map from the cofinality.
**Proof:** Every map satisfies the transport equivalence, and at least one such map exists.
**Formalization:** Separates the universal statement from a potentially vacuous universal quantification by using the proved existence theorem. -/
theorem stationary_iff_every_normal_preimage {a S : V} (ha : IsLimitOrdinal a)
    (han : a ≠ empty) (hu : (omega : V) ∈ˢ cofinality a) (hS : S ⊆ˢ a) :
    IsStationary a S ↔ ∀ f, IsNormalCofinalSequence f (cofinality a) a →
      IsStationary (cofinality a) (inverseImage f S) := by
  constructor
  · intro hs f hf
    exact (hf.stationary_preimage_iff ha han hu hS).mpr hs
  · intro hs
    obtain ⟨f, hf⟩ := normal_cofinal_sequence_exists ha han
    exact (hf.stationary_preimage_iff ha han hu hS).mp (hs f hf)

/-- **Source:** Jech, Chapter 8, stationary sets and clubs in general ordinals, p.99.
**Statement:** Intersecting a stationary subset with a club preserves stationarity when the ambient limit ordinal has uncountable cofinality.
**Proof:** Intersect the given club with each test club before applying stationarity.
**Formalization:** Uses the proved general-ordinal club intersection theorem. -/
theorem IsStationary.inter_club_ordinal {a S C : V} (hS : IsStationary a S)
    (hC : IsClub a C) (ha : IsLimitOrdinal a) (han : a ≠ empty)
    (hu : (omega : V) ∈ˢ cofinality a) : IsStationary a (inter S C) := by
  refine ⟨Subset.trans (inter_subset_left S C) hS.subset, ?_⟩
  intro D hD
  obtain ⟨x, hxS, hx⟩ := hS.meets _ (hC.inter_ordinal hD ha han hu)
  exact ⟨x, mem_inter.mpr ⟨hxS, (mem_inter.mp hx).1⟩, (mem_inter.mp hx).2⟩

/-- **Source:** Jech, Chapter 8, club filter on a general ordinal, p.99.
**Statement:** Clubs generate a proper filter on every limit ordinal of uncountable cofinality.
**Proof:** The whole ordinal is club, binary intersections are club, clubs are inhabited, and upward closure is built into the carrier.
**Formalization:** Reuses the existing clubFilter carrier and Chapter 7 filter structure. -/
theorem clubFilter_isFilter_ordinal {a : V} (ha : IsLimitOrdinal a) (han : a ≠ empty)
    (hu : (omega : V) ∈ˢ cofinality a) : IsFilterOn (clubFilter a) a := by
  refine ⟨sep_subset, ?_, ?_, ?_, ?_⟩
  · exact mem_clubFilter.mpr ⟨Subset.refl a, a, isClub_whole ha, Subset.refl a⟩
  · intro h
    obtain ⟨_, C, hC, hCe⟩ := mem_clubFilter.mp h
    obtain ⟨x, hx, _⟩ := (cofinalSubset_iff_above ha.1 hC.subset).mp hC.unbounded
      empty (ha.1.zero_mem_iff.mpr han)
    exact not_mem_empty x (hCe x hx)
  · intro X Y hX hY
    obtain ⟨hXa, C, hC, hCX⟩ := mem_clubFilter.mp hX
    obtain ⟨_, D, hD, hDY⟩ := mem_clubFilter.mp hY
    refine mem_clubFilter.mpr ⟨Subset.trans (inter_subset_left X Y) hXa,
      inter C D, hC.inter_ordinal hD ha han hu, ?_⟩
    intro x hx
    exact mem_inter.mpr ⟨hCX x (mem_inter.mp hx).1, hDY x (mem_inter.mp hx).2⟩
  · intro X Y hX hYa hXY
    obtain ⟨_, C, hC, hCX⟩ := mem_clubFilter.mp hX
    exact mem_clubFilter.mpr ⟨hYa, C, hC, Subset.trans hCX hXY⟩

/-- **Source:** Jech, Chapter 8, club-filter transport to cofinality, p.99.
**Statement:** A target subset contains a club exactly when its inverse image under a normal cofinal sequence contains a club.
**Proof:** Pull a witnessing target club back, or push a witnessing source club forward.
**Formalization:** Provides the exact membership equivalence for the actual club-filter carriers. -/
theorem IsNormalCofinalSequence.clubFilter_preimage_iff {f b a X : V}
    (hf : IsNormalCofinalSequence f b a) (ha : IsLimitOrdinal a) (han : a ≠ empty)
    (hu : (omega : V) ∈ˢ cofinality a) (hX : X ⊆ˢ a) :
    inverseImage f X ∈ˢ clubFilter b ↔ X ∈ˢ clubFilter a := by
  constructor
  · intro h
    obtain ⟨_, D, hD, hDX⟩ := mem_clubFilter.mp h
    refine mem_clubFilter.mpr ⟨hX, image (value f) D, hf.club_image ha.1 hD, ?_⟩
    intro x hx
    obtain ⟨i, hi, he⟩ := mem_image.mp hx
    exact he.symm ▸ ((preimage_mem_iff hf.cofinal.1.1).mp (hDX i hi)).2
  · intro h
    obtain ⟨_, C, hC, hCX⟩ := mem_clubFilter.mp h
    refine mem_clubFilter.mpr ⟨fun i hi => ((preimage_mem_iff hf.cofinal.1.1).mp hi).1,
      inverseImage f C, hf.club_preimage ha han hu hC, ?_⟩
    intro i hi
    have hd := (preimage_mem_iff hf.cofinal.1.1).mp hi
    exact (preimage_mem_iff hf.cofinal.1.1).mpr ⟨hd.1, hCX _ hd.2⟩

/-- **Source:** Jech, Chapter 8, cofinality-completeness of the club filter, p.99.
**Statement:** The club filter on a limit ordinal of uncountable cofinality is complete for families of size less than that cofinality.
**Proof:** Pull the family back along a normal cofinal map, use the regular cofinality's club-filter completeness, and map a witnessing club forward into the original intersection.
**Formalization:** The family image has an explicitly proved cardinal bound and the relative intersection includes the empty-family case.
**Axiom note:** Choice is explicit through the previously proved small-family completeness theorem. -/
theorem clubFilter_cofinalityComplete (hAC : AxiomOfChoice V) {a : V}
    (ha : IsLimitOrdinal a) (han : a ≠ empty) (hu : (omega : V) ∈ˢ cofinality a) :
    IsKappaCompleteFilterOn (clubFilter a) a (cofinality a) := by
  refine ⟨clubFilter_isFilter_ordinal ha han hu, ?_⟩
  intro H hH hsize
  obtain ⟨f, hf⟩ := normal_cofinal_sequence_exists ha han
  let P := image (inverseImage f) H
  have hP : P ⊆ˢ clubFilter (cofinality a) := by
    intro Y hY
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hY
    have hXa := (mem_clubFilter.mp (hH X hX)).1
    exact (hf.clubFilter_preimage_iff ha han hu hXa).mpr (hH X hX)
  have hPH : CardinalLE P H := (cardinality_le_iff hAC).mp (cardinality_image_le hAC H (inverseImage f))
  have hsmall : CardinalLT P (cofinality a) := cardinalLT_iff.mpr
    ⟨hPH.trans hsize.1, fun hback => (cardinalLT_iff.mp hsize).2 (hback.trans hPH)⟩
  have hinter := (clubFilter_kappaComplete hAC (cofinality_regular ha han) hu).small_inter_mem hP hsmall
  obtain ⟨_, D, hD, hDI⟩ := mem_clubFilter.mp hinter
  refine mem_clubFilter.mpr ⟨fun x hx => (mem_familyInter.mp hx).1,
    image (value f) D, hf.club_image ha.1 hD, ?_⟩
  intro x hx
  obtain ⟨i, hi, he⟩ := mem_image.mp hx
  refine mem_familyInter.mpr ⟨he.symm ▸ function_value_mem hf.cofinal.1.1 (hD.subset i hi), ?_⟩
  intro X hX
  have hpre := (mem_familyInter.mp (hDI i hi)).2 _ (mem_image.mpr ⟨X, hX, rfl⟩)
  exact he.symm ▸ ((preimage_mem_iff hf.cofinal.1.1).mp hpre).2

/-- **Source:** Jech, Chapter 8, dual nonstationary ideal on general ordinals, p.99.
**Statement:** The nonstationary ideal on an ordinal of uncountable cofinality is complete below its cofinality.
**Proof:** Use the exact complement duality of nonstationarity and the just-proved complete club filter.
**Formalization:** The ideal is the original separated carrier, not a second convention for nonstationarity. -/
theorem nonstationaryIdeal_cofinalityComplete (hAC : AxiomOfChoice V) {a : V}
    (ha : IsLimitOrdinal a) (han : a ≠ empty) (hu : (omega : V) ∈ˢ cofinality a) :
    IsKappaCompleteIdealOn (nonstationaryIdeal a) a (cofinality a) := by
  rw [nonstationaryIdeal_eq_dual]
  exact (clubFilter_cofinalityComplete hAC ha han hu).dual

end Jech.Chapter08
