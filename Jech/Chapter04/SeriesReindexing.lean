import Jech.Chapter04.NonnegativeSeries

/-!
# Rearranging nonnegative series

A countable collection of countable covers must be turned into one
countable cover. Its cost must agree with the iterated sum of the
original costs. This requires a theorem about sums, in addition to the
set-theoretic fact that pairs of natural numbers can be enumerated.

The first step is comparison along an injection. Indices whose source
value is zero may be ignored. Every remaining source term is matched
to a different target term of at least that size. Such a matching
cannot increase the sum. There is no assumption of finite total, and
no choice of a new enumeration is hidden in this assertion: the
matching is a specified map, and all sequences remain internal graphs.

<details class="proof" markdown="1">
<summary>Proof of comparison along an injective matching</summary>

Induct on the length of a source partial sum. If the last term is zero,
discard it. Otherwise delete its matched target term, apply the
induction hypothesis to the earlier source terms, and then add the
last comparison. Injectivity ensures that deleting this target term
does not affect any earlier nonzero match. The exact one-term
decomposition of the target series gives the required bound. Taking
the supremum of all source partial sums proves the result.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, rearrangement prerequisite for countable
measure covers, pp. 42, 44. **Statement:** An injective matching of
supported terms to larger target terms bounds the source series by
the target series; unsupported source terms must be zero.
**Proof:** Induct on source partial sums, deleting the matched target
term at each nonzero step, then take the supremum.
**Formalization:** All series are internal omega-sequences; the supplied
matching need only be injective on its specified support. -/
theorem ennSum_injection_bound {f g : V} (hf : IsFunctionFrom f omega ennrealSet)
    (hg : IsFunctionFrom g omega ennrealSet) (P : V → Prop) (p : V → V)
    (hzero : ∀ n, n ∈ˢ (omega : V) → ¬ P n → value f n = realZero)
    (hp : ∀ n, n ∈ˢ (omega : V) → P n → p n ∈ˢ (omega : V))
    (hinj : ∀ i, i ∈ˢ (omega : V) → P i → ∀ j, j ∈ˢ (omega : V) → P j →
      p i = p j → i = j)
    (hvalue : ∀ n, n ∈ˢ (omega : V) → P n → value f n ⊆ˢ value g (p n)) :
    ennSum f ⊆ˢ ennSum g := by
  classical
  have hpartial : ∀ n, n ∈ˢ (omega : V) → ∀ k, IsFunctionFrom k omega ennrealSet →
      (∀ i, i ∈ˢ n → P i → value f i ⊆ˢ value k (p i)) → ennPartialSum f n ⊆ˢ ennSum k := by
    intro n hn
    apply natural_induction (fun n => ∀ k, IsFunctionFrom k omega ennrealSet →
      (∀ i, i ∈ˢ n → P i → value f i ⊆ˢ value k (p i)) → ennPartialSum f n ⊆ˢ ennSum k) _ _ hn
    · intro k hk _
      rw [ennPartialSum_zero]
      exact enn_nonnegative (ennSum_mem hk)
    · intro m hm ih k hk hcomp
      by_cases hPm : P m
      · have hpm := hp m hm hPm
        have hk0 := ennErase_function hk (p m)
        have hprev : ennPartialSum f m ⊆ˢ ennSum (ennErase k (p m)) := by
          apply ih _ hk0
          intro i hi hPi
          have hiω' : i ∈ˢ (omega : V) := (ordinal_omega (V := V)).subset_of_mem hm i hi
          have hne : p i ≠ p m := by
            intro he
            have him := hinj i hiω' hPi m hm hPm he
            exact (ordinal_natural hm).not_mem_self (him ▸ hi)
          have hv : value (ennErase k (p m)) (p i) =
              (if p i = p m then realZero else value k (p i)) :=
            value_graph_on _ _ (hp i hiω' hPi)
          rw [hv, ite_eq_right hne]
          exact hcomp i (mem_vsucc.mpr (Or.inl hi)) hPi
        rw [ennPartialSum_succ f hm, ennSum_erase hk hpm]
        exact ennAdd_mono hprev (hcomp m (mem_vsucc.mpr (Or.inr rfl)) hPm)
      · rw [ennPartialSum_succ f hm, hzero m hm hPm,
          ennAdd_zero (ennPartialSum_mem hf hm)]
        exact ih k hk (fun i hi hPi => hcomp i (mem_vsucc.mpr (Or.inl hi)) hPi)
  apply (ennSum_subset_iff (ennSum_mem hg)).mpr
  intro n hn
  exact hpartial n hn g hg (fun i hi hPi =>
    hvalue i ((ordinal_omega (V := V)).subset_of_mem hn i hi) hPi)

/-- **Source:** Jech, Chapter 4, comparison of nonnegative subseries,
pp. 42, 44. **Statement:** Reindexing along an injection and replacing
target terms by smaller source terms cannot increase a series.
**Proof:** Apply supported comparison with every natural index supported.
**Formalization:** The injection is an actual internal omega-to-omega graph. -/
theorem ennSum_le_of_injection {f g p : V} (hf : IsFunctionFrom f omega ennrealSet)
    (hg : IsFunctionFrom g omega ennrealSet) (hp : IsInjectionFrom p omega omega)
    (hvalue : ∀ n, n ∈ˢ (omega : V) → value f n ⊆ˢ value g (value p n)) :
    ennSum f ⊆ˢ ennSum g := by
  apply ennSum_injection_bound hf hg (fun _ => True) (value p)
  · intro _ _ h
    exact False.elim (h trivial)
  · intro n hn _
    exact function_value_mem hp.1 hn
  · intro i hi _ j hj _ he
    exact hp.value_injective hi hj he
  · intro n hn _
    exact hvalue n hn

/-- **Source:** Jech, Chapter 4, invariance of nonnegative sums under
enumeration, pp. 42, 44. **Statement:** A bijection of omega preserves
the sum of a nonnegative sequence reindexed along that bijection.
**Proof:** Apply injection comparison to the bijection and its inverse.
**Formalization:** The reindexed sequence is an actual graph on omega. -/
theorem ennSum_reindex_bijection {f p : V}
    (hf : IsFunctionFrom f omega ennrealSet) (hp : IsBijectionFrom p omega omega) :
    ennSum (graph omega (fun n => value f (value p n))) = ennSum f := by
  have hg : IsFunctionFrom (graph omega (fun n => value f (value p n))) omega ennrealSet :=
    graph_isFunctionFrom (fun _ hn => function_value_mem hf (function_value_mem hp.1 hn))
  apply Subset.antisymm
  · apply ennSum_le_of_injection hg hf ⟨hp.1, hp.2.1⟩
    intro n hn
    rw [value_graph_on _ _ hn]
    exact Subset.refl _
  · have hi := inverse_isBijectionFrom hp
    apply ennSum_le_of_injection hf hg ⟨hi.1, hi.2.1⟩
    intro n hn
    rw [value_graph_on _ _ (function_value_mem hi.1 hn), bijection_value_inverse hp hn]
    exact Subset.refl _

/-!
## Increasing limits commute with nonnegative summation

Suppose each term is approximated from below by an increasing sequence
of values. The sum of the pointwise suprema equals the supremum of the
approximating sums. This is the monotone convergence principle for
series, proved here before any measure or integration theory.

For finite sums, different approximation stages can be replaced by
their larger common stage. Addition therefore commutes with this
directed supremum. Induction gives the assertion for every finite
partial sum; taking the remaining supremum gives the series theorem.

<details class="proof" markdown="1">
<summary>Proof of monotone convergence for series</summary>

First consider two increasing families. Adding their suprema is the
supremum of all mixed pairs of terms, because addition preserves each
nonempty supremum. Every mixed pair is bounded by a diagonal pair at
a common later stage. Thus the sum of the suprema equals the supremum
of the diagonal sums. Apply this argument inductively to finite
partial sums. Each finite partial sum of the pointwise limit is now
bounded by the supremum of the approximating full sums. This proves
one inequality for totals. For the other, every approximating
sequence is pointwise below the limit sequence.

</details>
-/

/-- **Source:** Jech, Chapter 4, directed nonnegative sum limits,
pp. 42, 44. **Statement:** Addition commutes with a nonempty directed
supremum when every mixed pair is bounded by a common diagonal pair.
**Proof:** Distribute addition over the two nonempty suprema and use
the supplied common upper index for every mixed sum.
**Formalization:** The value families are actual Replacement images. -/
theorem ennAdd_sup_directed {A : V} (F G : V → V)
    (hF : ∀ i, i ∈ˢ A → F i ∈ˢ (ennrealSet : V))
    (hG : ∀ i, i ∈ˢ A → G i ∈ˢ (ennrealSet : V))
    (hne : ∃ i, i ∈ˢ A)
    (hdir : ∀ i, i ∈ˢ A → ∀ j, j ∈ˢ A →
      ∃ k, k ∈ˢ A ∧ F i ⊆ˢ F k ∧ G j ⊆ˢ G k) :
    ennAdd (ennSup (image F A)) (ennSup (image G A)) =
      ennSup (image (fun i => ennAdd (F i) (G i)) A) := by
  have hSF : image F A ⊆ˢ (ennrealSet : V) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    exact hF i hi
  have hSG : image G A ⊆ˢ (ennrealSet : V) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    exact hG i hi
  obtain ⟨i0, hi0⟩ := hne
  have hneF : ∃ a, a ∈ˢ image F A := ⟨F i0, mem_image.mpr ⟨i0, hi0, rfl⟩⟩
  have hneG : ∃ a, a ∈ˢ image G A := ⟨G i0, mem_image.mpr ⟨i0, hi0, rfl⟩⟩
  have hB := ennSup_image_mem (fun i hi => ennAdd_mem (hF i hi) (hG i hi))
  apply Subset.antisymm
  · rw [ennAdd_sup hSF hneF (ennSup_mem hSG)]
    apply (ennSup_image_subset_iff _ hB).mpr
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    rw [ennAdd_comm, ennAdd_sup hSG hneG (hF i hi)]
    apply (ennSup_image_subset_iff _ hB).mpr
    intro b hb
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    rw [ennAdd_comm]
    obtain ⟨k, hk, hFk, hGk⟩ := hdir i hi j hj
    exact Subset.trans (ennAdd_mono hFk hGk) (subset_ennSup_image (fun i => ennAdd (F i) (G i)) hk)
  · apply (ennSup_image_subset_iff _ (ennAdd_mem (ennSup_mem hSF) (ennSup_mem hSG))).mpr
    intro i hi
    exact ennAdd_mono (subset_ennSup_image F hi) (subset_ennSup_image G hi)

/-- **Source:** Jech, Chapter 4, pointwise limits of internal measure
sequences, pp. 42, 44. **Definition:** The supremum sequence takes at
each natural position the supremum of the family of values there.
**Rationale:** Supplies the actual sequence used in monotone convergence.
**Formalization:** Both the value family and the resulting omega graph
are internal sets formed by Replacement. -/
noncomputable def ennSupSequence (F : V → V) : V :=
  graph omega (fun i => ennSup (image (fun n => value (F n) i) omega))

/-- **Source:** Jech, Chapter 4, validity of pointwise series limits,
pp. 42, 44. **Statement:** A family of valid nonnegative sequences has
a valid pointwise-supremum sequence.
**Proof:** The value family at each index lies in the extended carrier.
**Formalization:** The exact sequence domain is omega. -/
theorem ennSupSequence_function {F : V → V}
    (hF : ∀ n, n ∈ˢ (omega : V) → IsFunctionFrom (F n) omega ennrealSet) :
    IsFunctionFrom (ennSupSequence F) omega ennrealSet := by
  apply graph_isFunctionFrom
  intro i hi
  exact ennSup_image_mem (fun n hn => function_value_mem (hF n hn) hi)

/-- **Source:** Jech, Chapter 4, finite sums of increasing limits,
pp. 42, 44. **Statement:** A finite partial sum of pointwise increasing
limits is the supremum of the corresponding finite partial sums.
**Proof:** Natural induction applies directed-supremum additivity;
the larger of two stages supplies a common upper approximation.
**Formalization:** Monotonicity is required only at actual natural stages
and term positions. -/
theorem ennPartialSum_supSequence {F : V → V}
    (hF : ∀ n, n ∈ˢ (omega : V) → IsFunctionFrom (F n) omega ennrealSet)
    (hmono : ∀ n, n ∈ˢ (omega : V) → ∀ m, m ∈ˢ (omega : V) → n ⊆ˢ m →
      ∀ i, i ∈ˢ (omega : V) → value (F n) i ⊆ˢ value (F m) i)
    {k : V} (hk : k ∈ˢ (omega : V)) :
    ennPartialSum (ennSupSequence F) k = ennSup (image (fun n => ennPartialSum (F n) k) omega) := by
  apply natural_induction (fun k => ennPartialSum (ennSupSequence F) k =
    ennSup (image (fun n => ennPartialSum (F n) k) omega)) _ _ hk
  · rw [ennPartialSum_zero]
    apply Subset.antisymm
    · exact enn_nonnegative (ennSup_image_mem (fun n hn =>
        ennPartialSum_mem (hF n hn) empty_mem_omega))
    · apply (ennSup_image_subset_iff _ realZero_mem_ennrealSet).mpr
      intro n _
      rw [ennPartialSum_zero]
      exact Subset.refl _
  · intro k hk ih
    rw [ennPartialSum_succ _ hk, ih]
    have hv : value (ennSupSequence F) k = ennSup (image (fun n => value (F n) k) omega) :=
      value_graph_on _ _ hk
    rw [hv]
    have he := ennAdd_sup_directed (fun n => ennPartialSum (F n) k) (fun n => value (F n) k)
      (fun n hn => ennPartialSum_mem (hF n hn) hk)
      (fun n hn => function_value_mem (hF n hn) hk) ⟨empty, empty_mem_omega⟩
      (by
        intro n hn m hm
        rcases (ordinal_natural hn).subset_total (ordinal_natural hm) with hnm | hmn
        · exact ⟨m, hm, ennPartialSum_mono_values (hmono n hn m hm hnm) hk, Subset.refl _⟩
        · exact ⟨n, hn, Subset.refl _, hmono m hm n hn hmn k hk⟩)
    rw [he]
    apply congrArg ennSup
    apply ext
    intro y
    constructor
    · intro hy
      obtain ⟨n, hn, hy⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨n, hn, hy.trans (ennPartialSum_succ (F n) hk).symm⟩
    · intro hy
      obtain ⟨n, hn, hy⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨n, hn, hy.trans (ennPartialSum_succ (F n) hk)⟩

/-- **Source:** Jech, Chapter 4, monotone convergence for nonnegative
series used in measure construction, pp. 42, 44.
**Statement:** Summing the pointwise supremum of an increasing family
equals the supremum of the family sums.
**Proof:** Commute each finite partial sum with the directed supremum
and then compare both complete suprema by their universal properties.
**Formalization:** Includes infinite limits and totals, with no Choice premise. -/
theorem ennSum_supSequence {F : V → V}
    (hF : ∀ n, n ∈ˢ (omega : V) → IsFunctionFrom (F n) omega ennrealSet)
    (hmono : ∀ n, n ∈ˢ (omega : V) → ∀ m, m ∈ˢ (omega : V) → n ⊆ˢ m →
      ∀ i, i ∈ˢ (omega : V) → value (F n) i ⊆ˢ value (F m) i) :
    ennSum (ennSupSequence F) = ennSup (image (fun n => ennSum (F n)) omega) := by
  have hlim := ennSupSequence_function hF
  have hsup := ennSup_image_mem (fun n hn => ennSum_mem (hF n hn))
  apply Subset.antisymm
  · apply (ennSum_subset_iff hsup).mpr
    intro k hk
    rw [ennPartialSum_supSequence hF hmono hk]
    apply (ennSup_image_subset_iff _ hsup).mpr
    intro n hn
    exact Subset.trans (ennPartialSum_subset_sum hk) (subset_ennSup_image (fun n => ennSum (F n)) hn)
  · apply (ennSup_image_subset_iff _ (ennSum_mem hlim)).mpr
    intro n hn
    apply ennSum_mono hlim
    intro i hi
    have hv : value (ennSupSequence F) i = ennSup (image (fun m => value (F m) i) omega) :=
      value_graph_on _ _ hi
    rw [hv]
    exact subset_ennSup_image (fun m => value (F m) i) hn

/-!
## Partitioning a series into countably many rows

Give every term a natural-number row label. The original series equals
the series of row totals. Terms in an individual row retain their
original positions, with zero inserted outside that row. Thus the
statement does not presuppose a simultaneous selection of row
enumerations.

The first finitely many rows form an increasing approximation to the
whole sequence. Finite additivity identifies their total with the
corresponding partial sum of row totals. Monotone convergence then
identifies the two full sums. An actual bijection between omega and
its Cartesian square will turn this partition law into the usual
double-series theorem.
-/

/-- **Source:** Jech, Chapter 4, restricting nonnegative series to a
subfamily, pp. 42, 44. **Definition:** Keep the terms satisfying P and
replace all other terms by zero.
**Rationale:** Preserves the common omega domain while selecting a row.
**Formalization:** The selected sequence is an actual internal graph. -/
noncomputable def ennMask (f : V) (P : V → Prop) : V := by
  classical
  exact graph omega (fun n => if P n then value f n else realZero)

/-- **Source:** Jech, Chapter 4, valid selected nonnegative series,
pp. 42, 44. **Statement:** Masking a nonnegative sequence preserves
its internal omega domain and extended-value codomain.
**Proof:** Every retained value is valid, and every other value is zero.
**Formalization:** No decidability or enumeration assumption on the predicate
is part of the mathematical result. -/
theorem ennMask_function {f : V} (hf : IsFunctionFrom f omega ennrealSet) (P : V → Prop) :
    IsFunctionFrom (ennMask f P) omega ennrealSet := by
  classical
  apply graph_isFunctionFrom
  intro n hn
  by_cases hP : P n
  · rw [ite_eq_left hP]
    exact function_value_mem hf hn
  · rw [ite_eq_right hP]
    exact realZero_mem_ennrealSet

/-- **Source:** Jech, Chapter 4, countable grouping of nonnegative
measure costs, pp. 42, 44. **Statement:** Partitioning a sequence by
specified natural row labels preserves its sum: the original total
equals the sum of the totals of all labelled rows.
**Proof:** Finite initial collections of rows add by termwise addition;
their increasing pointwise supremum is the original sequence.
**Formalization:** Row sequences and the sequence of row totals are actual
internal omega graphs, with no selected row enumerations. -/
theorem ennSum_partition {f : V} (hf : IsFunctionFrom f omega ennrealSet)
    (r : V → V) (hr : ∀ n, n ∈ˢ (omega : V) → r n ∈ˢ (omega : V)) :
    ennSum (graph omega (fun i => ennSum (ennMask f (fun n => r n = i)))) = ennSum f := by
  classical
  let F : V → V := fun k => ennMask f (fun n => r n ∈ˢ k)
  let R : V → V := fun i => ennMask f (fun n => r n = i)
  let g : V := graph omega (fun i => ennSum (R i))
  have hF : ∀ k, k ∈ˢ (omega : V) → IsFunctionFrom (F k) omega ennrealSet :=
    fun _ _ => ennMask_function hf _
  have hR : ∀ i, IsFunctionFrom (R i) omega ennrealSet := fun _ => ennMask_function hf _
  have hg : IsFunctionFrom g omega ennrealSet :=
    graph_isFunctionFrom (fun i _ => ennSum_mem (hR i))
  have hpartial : ∀ k, k ∈ˢ (omega : V) → ennPartialSum g k = ennSum (F k) := by
    intro k hk
    apply natural_induction (fun k => ennPartialSum g k = ennSum (F k)) _ _ hk
    · rw [ennPartialSum_zero]
      symm
      apply (ennSum_eq_zero_iff (hF empty empty_mem_omega)).mpr
      intro n hn
      have hv : value (F empty) n = (if r n ∈ˢ empty then value f n else realZero) :=
        value_graph_on _ _ hn
      rw [hv, ite_eq_right (not_mem_empty _)]
    · intro k hk ih
      have hstep : ennSum (F (vsucc k)) = ennAdd (ennSum (F k)) (ennSum (R k)) := by
        rw [← ennSum_add (hF k hk) (hR k)]
        apply ennSum_congr (hF _ (vsucc_mem_omega hk)) (ennSequenceAdd_function (hF k hk) (hR k))
        intro n hn
        have hv : value (F (vsucc k)) n =
            (if r n ∈ˢ vsucc k then value f n else realZero) := value_graph_on _ _ hn
        have ha : value (ennSequenceAdd (F k) (R k)) n =
            ennAdd (value (F k) n) (value (R k) n) := value_graph_on _ _ hn
        have hvF : value (F k) n = (if r n ∈ˢ k then value f n else realZero) := value_graph_on _ _ hn
        have hvR : value (R k) n = (if r n = k then value f n else realZero) := value_graph_on _ _ hn
        rw [hv, ha, hvF, hvR]
        by_cases hlt : r n ∈ˢ k
        · have hne : r n ≠ k := by
            intro he
            exact (ordinal_natural hk).not_mem_self (he ▸ hlt)
          rw [ite_eq_left (mem_vsucc.mpr (Or.inl hlt)), ite_eq_left hlt, ite_eq_right hne,
            ennAdd_zero (function_value_mem hf hn)]
        · by_cases he : r n = k
          · rw [ite_eq_left (mem_vsucc.mpr (Or.inr he)), ite_eq_right hlt, ite_eq_left he,
              ennZero_add (function_value_mem hf hn)]
          · have hnot : ¬ r n ∈ˢ vsucc k := by
              intro h
              exact (mem_vsucc.mp h).elim hlt he
            rw [ite_eq_right hnot, ite_eq_right hlt, ite_eq_right he,
              ennAdd_zero realZero_mem_ennrealSet]
      rw [ennPartialSum_succ g hk, ih, hstep]
      have hv : value g k = ennSum (R k) := value_graph_on _ _ hk
      rw [hv]
  have hmono : ∀ n, n ∈ˢ (omega : V) → ∀ m, m ∈ˢ (omega : V) → n ⊆ˢ m →
      ∀ i, i ∈ˢ (omega : V) → value (F n) i ⊆ˢ value (F m) i := by
    intro n _ m _ hnm i hi
    have hvn : value (F n) i = (if r i ∈ˢ n then value f i else realZero) := value_graph_on _ _ hi
    have hvm : value (F m) i = (if r i ∈ˢ m then value f i else realZero) := value_graph_on _ _ hi
    by_cases hri : r i ∈ˢ n
    · rw [hvn, hvm, ite_eq_left hri, ite_eq_left (hnm _ hri)]
      exact Subset.refl _
    · rw [hvn, ite_eq_right hri]
      exact enn_nonnegative (function_value_mem (ennMask_function hf _) hi)
  have hlimit : ennSum (ennSupSequence F) = ennSum f := by
    apply ennSum_congr (ennSupSequence_function hF) hf
    intro i hi
    have hv : value (ennSupSequence F) i = ennSup (image (fun n => value (F n) i) omega) :=
      value_graph_on _ _ hi
    rw [hv]
    apply Subset.antisymm
    · apply (ennSup_image_subset_iff _ (function_value_mem hf hi)).mpr
      intro n _
      have hvn : value (F n) i = (if r i ∈ˢ n then value f i else realZero) := value_graph_on _ _ hi
      rw [hvn]
      split
      · exact Subset.refl _
      · exact enn_nonnegative (function_value_mem hf hi)
    · have h := subset_ennSup_image (fun n => value (F n) i) (vsucc_mem_omega (hr i hi))
      have hvn : value (F (vsucc (r i))) i =
          (if r i ∈ˢ vsucc (r i) then value f i else realZero) := value_graph_on _ _ hi
      rw [hvn, ite_eq_left (mem_vsucc.mpr (Or.inr rfl))] at h
      exact h
  change ennSum g = ennSum f
  rw [← hlimit, ennSum_supSequence hF hmono]
  change ennSup (image (ennPartialSum g) omega) = ennSup (image (fun n => ennSum (F n)) omega)
  apply congrArg ennSup
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨n, hn, hy⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨n, hn, hy.trans (hpartial n hn)⟩
  · intro hy
    obtain ⟨n, hn, hy⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨n, hn, hy.trans (hpartial n hn).symm⟩

/-- **Source:** Jech, Chapter 4, rows of countable measure-cost arrays,
pp. 42, 44. **Definition:** Row i evaluates the array at pairs (i,j),
with j ranging over internal omega.
**Rationale:** Extracts each cover's cost sequence from a double family.
**Formalization:** Both the array and the resulting row are internal graphs. -/
noncomputable def ennRow (a i : V) : V :=
  graph omega (fun j => value a (kpair i j))

/-- **Source:** Jech, Chapter 4, flattening countable measure covers,
pp. 42, 44. **Definition:** Enumerate the array through a supplied
omega-to-pairs map.
**Rationale:** Produces the single sequence used for the flattened cover.
**Formalization:** The pairing enumeration remains explicit data. -/
noncomputable def ennFlatten (a p : V) : V :=
  graph omega (fun n => value a (value p n))

/-- **Source:** Jech, Chapter 4, validity of a cost-array row,
pp. 42, 44. **Statement:** A natural row of an extended nonnegative
array is a valid internal nonnegative sequence.
**Proof:** Every pair of natural coordinates belongs to the array domain.
**Formalization:** The array's exact domain is the Cartesian omega square. -/
theorem ennRow_function {a i : V}
    (ha : IsFunctionFrom a (prod omega omega) ennrealSet) (hi : i ∈ˢ (omega : V)) :
    IsFunctionFrom (ennRow a i) omega ennrealSet :=
  graph_isFunctionFrom (fun _ hj => function_value_mem ha (kpair_mem_prod.mpr ⟨hi, hj⟩))

/-- **Source:** Jech, Chapter 4, validity of a flattened cost sequence,
pp. 42, 44. **Statement:** Evaluating an array along an internal map
from omega to its pair domain gives a valid nonnegative sequence.
**Proof:** Compose the two codomain membership assertions.
**Formalization:** Bijection is needed only for the later equality of totals. -/
theorem ennFlatten_function {a p : V}
    (ha : IsFunctionFrom a (prod omega omega) ennrealSet)
    (hp : IsFunctionFrom p omega (prod omega omega)) :
    IsFunctionFrom (ennFlatten a p) omega ennrealSet :=
  graph_isFunctionFrom (fun _ hn => function_value_mem ha (function_value_mem hp hn))

/-- **Source:** Jech, Chapter 4, row comparison inside a flattened
nonnegative array, pp. 42, 44. **Statement:** A row total equals the
total of the flattened sequence masked to that row's first coordinate.
**Proof:** Use the inverse pairing enumeration to inject the row into
the mask, and the second-coordinate decoder to inject its support back.
**Formalization:** The two checked matching inequalities establish equality
without assuming invariance under arbitrary rearrangements. -/
theorem ennSum_row_eq_mask {a p i : V}
    (ha : IsFunctionFrom a (prod omega omega) ennrealSet)
    (hp : IsBijectionFrom p omega (prod omega omega)) (hi : i ∈ˢ (omega : V)) :
    ennSum (ennRow a i) =
      ennSum (ennMask (ennFlatten a p) (fun n => pairFirst (value p n) = i)) := by
  classical
  have hrow := ennRow_function ha hi
  have hflat := ennFlatten_function ha hp.1
  have hmask := ennMask_function hflat (fun n => pairFirst (value p n) = i)
  have hinv := inverse_isBijectionFrom hp
  have hinvInj : IsInjectionFrom (inverse p) (prod omega omega) omega := ⟨hinv.1, hinv.2.1⟩
  have hpInj : IsInjectionFrom p omega (prod omega omega) := ⟨hp.1, hp.2.1⟩
  have hcoord : ∀ n, n ∈ˢ (omega : V) →
      pairSecond (value p n) ∈ˢ (omega : V) := by
    intro n hn
    obtain ⟨x, _, y, hy, he⟩ := mem_prod.mp (function_value_mem hp.1 hn)
    rw [he, pairSecond_kpair]
    exact hy
  apply Subset.antisymm
  · apply ennSum_injection_bound hrow hmask (fun _ => True)
      (fun j => value (inverse p) (kpair i j))
    · intro _ _ h
      exact False.elim (h trivial)
    · intro j hj _
      exact function_value_mem hinv.1 (kpair_mem_prod.mpr ⟨hi, hj⟩)
    · intro j hj _ k hk _ he
      exact (kpair_inj (hinvInj.value_injective (kpair_mem_prod.mpr ⟨hi, hj⟩)
        (kpair_mem_prod.mpr ⟨hi, hk⟩) he)).2
    · intro j hj _
      have hpair := kpair_mem_prod.mpr ⟨hi, hj⟩
      have hidx := function_value_mem hinv.1 hpair
      have hback := bijection_value_inverse hp hpair
      have hvm : value (ennMask (ennFlatten a p) (fun n => pairFirst (value p n) = i))
          (value (inverse p) (kpair i j)) =
          (if pairFirst (value p (value (inverse p) (kpair i j))) = i
            then value (ennFlatten a p) (value (inverse p) (kpair i j)) else realZero) :=
        value_graph_on _ _ hidx
      rw [hvm, hback, pairFirst_kpair, ite_eq_left rfl]
      have hvr : value (ennRow a i) j = value a (kpair i j) := value_graph_on _ _ hj
      have hvf : value (ennFlatten a p) (value (inverse p) (kpair i j)) =
          value a (value p (value (inverse p) (kpair i j))) := value_graph_on _ _ hidx
      rw [hvr, hvf, hback]
      exact Subset.refl _
  · apply ennSum_injection_bound hmask hrow (fun n => pairFirst (value p n) = i)
      (fun n => pairSecond (value p n))
    · intro n hn hnot
      have hv : value (ennMask (ennFlatten a p) (fun n => pairFirst (value p n) = i)) n =
          (if pairFirst (value p n) = i then value (ennFlatten a p) n else realZero) :=
        value_graph_on _ _ hn
      rw [hv, ite_eq_right hnot]
    · intro n hn _
      exact hcoord n hn
    · intro n hn hnrow m hm hmrow he
      apply hpInj.value_injective hn hm
      have hnrec := (ordinalPair_of_mem_square ordinal_omega (function_value_mem hp.1 hn)).2.2
      have hmrec := (ordinalPair_of_mem_square ordinal_omega (function_value_mem hp.1 hm)).2.2
      calc
        value p n = kpair i (pairSecond (value p n)) := by
          exact hnrec.trans (congrArg (fun z => kpair z (pairSecond (value p n))) hnrow)
        _ = kpair i (pairSecond (value p m)) := congrArg (kpair i) he
        _ = value p m := by
          exact (hmrec.trans (congrArg (fun z => kpair z (pairSecond (value p m))) hmrow)).symm
    · intro n hn hnrow
      have hvm : value (ennMask (ennFlatten a p) (fun n => pairFirst (value p n) = i)) n =
          (if pairFirst (value p n) = i then value (ennFlatten a p) n else realZero) :=
        value_graph_on _ _ hn
      have hvr : value (ennRow a i) (pairSecond (value p n)) =
          value a (kpair i (pairSecond (value p n))) := value_graph_on _ _ (hcoord n hn)
      have hvf : value (ennFlatten a p) n = value a (value p n) := value_graph_on _ _ hn
      have hrec := (ordinalPair_of_mem_square ordinal_omega (function_value_mem hp.1 hn)).2.2
      have hpair : kpair i (pairSecond (value p n)) = value p n :=
        (hrec.trans (congrArg (fun z => kpair z (pairSecond (value p n))) hnrow)).symm
      rw [hvm, ite_eq_left hnrow, hvf, hvr, hpair]
      exact Subset.refl _

/-!
## The double-series identity

An internal bijection between omega and its square turns an array of
costs into one sequence. The sequence of row totals has exactly the
same total as this flattened sequence. The statement includes every
nonnegative array, even when some rows or the final total are infinite.

To see why, partition the flattened terms by their first coordinate.
Within one row, the inverse pairing map and the second-coordinate
map are inverse matchings of the supported terms, so the previous
injection comparison identifies that row's sum with its ordinary
omega-indexed sum. The partition theorem then completes the argument.
No convergence hypothesis, subtraction, or countable selection of
enumerations is used.
-/

/-- **Source:** Jech, Chapter 4, flattening sums in countable
subadditivity and product probability, pp. 42, 44.
**Statement:** The sum of all row totals of an internal nonnegative
array equals its total under any supplied bijective enumeration of pairs.
**Proof:** Identify each row with the corresponding mask of the flattened
sequence and apply the countable partition theorem.
**Formalization:** Both sides are totals of actual internal omega graphs;
the pairing bijection is explicit, and infinite totals are included. -/
theorem ennSum_double {a p : V}
    (ha : IsFunctionFrom a (prod omega omega) ennrealSet)
    (hp : IsBijectionFrom p omega (prod omega omega)) :
    ennSum (graph omega (fun i => ennSum (ennRow a i))) = ennSum (ennFlatten a p) := by
  have hflat := ennFlatten_function ha hp.1
  have hR : IsFunctionFrom (graph omega (fun i => ennSum (ennRow a i))) omega ennrealSet :=
    graph_isFunctionFrom (fun i hi => ennSum_mem (ennRow_function ha hi))
  have hM : IsFunctionFrom (graph omega (fun i =>
      ennSum (ennMask (ennFlatten a p) (fun n => pairFirst (value p n) = i)))) omega ennrealSet :=
    graph_isFunctionFrom (fun _ _ => ennSum_mem (ennMask_function hflat _))
  have he := ennSum_congr hR hM (by
    intro i hi
    rw [value_graph_on _ _ hi, value_graph_on _ _ hi]
    exact ennSum_row_eq_mask ha hp hi)
  rw [he]
  apply ennSum_partition hflat (fun n => pairFirst (value p n))
  intro n hn
  obtain ⟨x, hx, y, _, hpair⟩ := mem_prod.mp (function_value_mem hp.1 hn)
  rw [hpair, pairFirst_kpair]
  exact hx

end Jech.Chapter04
