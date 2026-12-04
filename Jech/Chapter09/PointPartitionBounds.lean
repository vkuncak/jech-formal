import Jech.Chapter09.PointColorings
import Jech.Chapter09.ArityMonotonicity
import Jech.Chapter05.UnionBounds

/-!
# The elementary boundaries of arrow notation

The source's cardinal-arrow discussion concerns infinite source and
target cardinals. A nonempty color carrier makes a target larger than
the source impossible: even the constant coloring would require a
subset with that larger size. At positive finite arity, allowing at
least as many colors as source points also prevents any infinite
homogeneous target.

The last obstruction is already visible at arity one. Color each
source point by its distinct injection label in the color carrier.
A homogeneous subset can contain at most one point. The proved arity
monotonicity transfers this obstruction to every positive finite arity.
Zero arity is separate, since there is only one empty configuration.

## Exactly when the one-point relation holds

**Statement.** Let $\kappa,\lambda$ be infinite cardinals with
$\lambda\le\kappa$, and let $m<\kappa$ be a cardinal. Then

$$\kappa\longrightarrow(\lambda)^1_m
\quad\Longleftrightarrow\quad
\lambda<\kappa\ \text{or}\
\bigl(\lambda=\kappa\ \text{and}\ m<\operatorname{cf}\kappa\bigr).$$

Thus only cofinality governs the case where the homogeneous subset
must have the full source cardinality. A smaller requested infinite
cardinal is always available under the stated color bound.

<details class="proof" markdown="1">
<summary>Fibers, small covers, and the cofinality threshold</summary>

Suppose first that $\lambda<\kappa$. If every color fiber were smaller
than $\lambda$, all fibers would have size at most $\lambda$. Their
family has size at most $m$, and their union is the source. The
infinite-cardinal union bound would then give source size at most
$\max(m,\lambda)<\kappa$, a contradiction. A fiber containing a copy
of $\lambda$ supplies the homogeneous subset.

For the full target $\kappa$, if every fiber is smaller, the fibers
form an actual small cover indexed by $m$. The proved minimum length
of a small cover is $\operatorname{cf}\kappa$, so such a cover is
impossible when $m<\operatorname{cf}\kappa$.

Conversely, a cofinality-indexed small cover exists. Assign each point
its least covering index. Each fiber of this canonical graph is
contained in its corresponding small covering set. If the color
carrier contains the cofinality, this function is a coloring with no
full-sized fiber. This proves necessity of the cofinality bound.

The full-target equivalence and the injective-label obstruction need
no additional Choice. The strictly smaller-target direction uses the
explicit Choice premise of the arbitrary-family cardinal union bound.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private theorem point_fibre_cover {A m f : V} (hf : IsFunctionFrom f A m) :
    sUnion (image (fun i => sep A (fun x => value f x = i)) m) = A := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨F, hF, hxF⟩ := mem_sUnion.mp hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hF
    exact (mem_sep.mp hxF).1
  · intro hx
    exact mem_sUnion.mpr ⟨sep A (fun y => value f y = value f x),
      mem_image.mpr ⟨value f x, function_value_mem hf hx, rfl⟩,
      mem_sep.mpr ⟨hx, rfl⟩⟩

/-- **Source:** Jech, Chapter 9, the necessary source-size condition following equation (9.3), p.109.
**Statement:** With a nonempty color carrier, a partition relation requires the target to inject into the source.
**Proof:** Apply the relation to the actual constant coloring, then compose the target-size bijection with inclusion of its homogeneous subset.
**Formalization:** This holds for every arity; the nonempty-color hypothesis excludes vacuous empty-codomain cases. -/
theorem partitionRelation_target_cardinalLE {A B n I : V}
    (h : PartitionRelation A B n I) (hI : ∃ i, i ∈ˢ I) : CardinalLE B A := by
  obtain ⟨i, hi⟩ := hI
  obtain ⟨H, hH, hsize, _⟩ := h (graph (subsetsOfSize A n) (fun _ => i))
    (graph_isFunctionFrom (fun _ _ => hi))
  exact hsize.symm.cardinalLE.trans (cardinalLE_of_subset hH)

/-- **Source:** Jech, Chapter 9, the failure when the color carrier is at least as large as the source, p.109.
**Statement:** For a positive finite arity and an infinite cardinal target, an ordinal source that injects into the colors cannot satisfy the partition relation.
**Proof:** Arity monotonicity would give the singleton relation, but the given injective point labeling has fibers with at most one point and hence no copy of the infinite target.
**Formalization:** The obstruction uses actual injection and coloring graphs; the positive-arity and infinite-target boundaries are explicit, with no Choice assumption. -/
theorem no_partition_of_source_injects_colors {A k n I : V} (hA : IsOrdinal A)
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (hn : n ∈ˢ (omega : V)) (hn0 : n ≠ empty) (hAI : CardinalLE A I) :
    ¬ PartitionRelation A k n I := by
  intro hpart
  have hnO := ordinal_omega.mem hn
  have h1n : (vsucc empty : V) ⊆ˢ n := hnO.succ_subset_iff.mpr (hnO.zero_mem_iff.mpr hn0)
  have hp := hpart.mono_arity hA hk hω (vsucc_mem_omega empty_mem_omega) hn h1n
  obtain ⟨e, he⟩ := hAI
  have h0k := hω empty empty_mem_omega
  have h1k := hω (vsucc empty) (vsucc_mem_omega empty_mem_omega)
  obtain ⟨i, _, j, hj⟩ := (partitionRelation_one_iff_fibre ⟨empty, h0k⟩).mp hp e he.1
  have hx := mem_sep.mp (function_value_mem hj.1 h0k)
  have hy := mem_sep.mp (function_value_mem hj.1 h1k)
  have hxy := he.value_injective hx.1 hy.1 (hx.2.trans hy.2.symm)
  have heq := hj.value_injective h0k h1k hxy
  have hm : (empty : V) ∈ˢ (vsucc empty) := self_mem_vsucc empty
  rw [← heq] at hm
  exact not_mem_empty _ hm

/-- **Source:** Jech, Chapter 9, the sufficient cofinality bound for the one-point relation, p.109.
**Statement:** A function on an infinite cardinal into an ordinal below its cofinality has a fiber containing a copy of the whole cardinal.
**Proof:** Otherwise its actual fiber graph is a small cover with index length below the proved minimum cofinality, a contradiction.
**Formalization:** The cover is an internal graph into the source power set; the theorem uses no additional Choice. -/
theorem point_function_full_fibre_of_lt_cofinality {k m f : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hm : IsOrdinal m) (hmcf : m ∈ˢ cofinality k)
    (hf : IsFunctionFrom f k m) :
    ∃ i, i ∈ˢ m ∧ CardinalLE k (sep k (fun x => value f x = i)) := by
  apply Classical.byContradiction
  intro hnone
  let F := graph m (fun i => sep k (fun x => value f x = i))
  have hF : IsSmallCover F m k := by
    refine ⟨graph_isFunctionFrom (fun _ _ => mem_power.mpr sep_subset), ?_, ?_⟩
    · change sUnion (ran (graph m (fun i => sep k (fun x => value f x = i)))) = k
      rw [ran_graph_eq_image]
      exact point_fibre_cover hf
    · intro i hi
      change CardinalLT (value (graph m _) i) k
      rw [value_graph_on _ _ hi]
      exact cardinalLT_iff.mpr ⟨cardinalLE_of_subset sep_subset, fun h => hnone ⟨i, hi, h⟩⟩
  have hle := cofinality_le_small_cover hk hω hm hF
  exact hm.not_mem_self (hle m hmcf)

/-- **Source:** Jech, Chapter 9, the necessary cofinality bound for the full one-point target, p.109.
**Statement:** If an infinite cardinal has its full-sized singleton partition relation into an ordinal color carrier, that carrier is below the cardinal's cofinality.
**Proof:** A cofinality-indexed small cover gives the actual least-covering-index point map. If all its indices are available colors, any full-sized fiber would inject the cardinal into one of the smaller covering sets.
**Formalization:** Every assignment is canonical inside an actual ordinal, and this necessity argument needs no additional Choice. -/
theorem partitionRelation_one_colors_lt_cofinality {k m : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hm : IsOrdinal m)
    (hpart : PartitionRelation k k (vsucc empty) m) : m ∈ˢ cofinality k := by
  have hlim := infinite_cardinal_isLimit hk ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hω)
  have hkn := ne_empty_of_mem (hω _ empty_mem_omega)
  have hcf := (cofinality_isLimit hlim hkn).1.1
  have hcfm : cofinality k ⊆ˢ m → False := by
    intro hcm
    obtain ⟨F, hF⟩ := cofinality_small_cover hk hω
    let J := fun x => ordinalLeast (cofinality k) (fun i => x ∈ˢ value F i)
    have hJ (x : V) (hx : x ∈ˢ k) : J x ∈ˢ cofinality k ∧ x ∈ˢ value F (J x) := by
      have hu : x ∈ˢ sUnion (ran F) := hF.2.1.symm ▸ hx
      obtain ⟨i, hi, hxi⟩ := (mem_sequenceSup hF.1.1).mp hu
      exact (ordinalLeast_spec hcf _ ⟨i, hF.1.2.1 ▸ hi, hxi⟩).imp_right And.left
    let g := graph k J
    have hg : IsFunctionFrom g k m := graph_isFunctionFrom (fun x hx => hcm _ (hJ x hx).1)
    have h0 := hω empty empty_mem_omega
    obtain ⟨i, _, e, he⟩ := (partitionRelation_one_iff_fibre ⟨empty, h0⟩).mp hpart g hg
    have hx := mem_sep.mp (function_value_mem he.1 h0)
    have hiJ : J (value e empty) = i := (value_graph_on _ _ hx.1).symm.trans hx.2
    have hi : i ∈ˢ cofinality k := hiJ ▸ (hJ _ hx.1).1
    have hsub : sep k (fun x => value g x = i) ⊆ˢ value F i := by
      intro y hy
      have hy' := mem_sep.mp hy
      have heq : J y = i := (value_graph_on _ _ hy'.1).symm.trans hy'.2
      exact heq ▸ (hJ y hy'.1).2
    exact (cardinalLT_iff.mp (hF.2.2 i hi)).2
      ((show CardinalLE k (sep k (fun x => value g x = i)) from ⟨e, he⟩).trans
        (cardinalLE_of_subset hsub))
  rcases hm.trichotomy hcf with h | h | h
  · exact h
  · exact (hcfm (h ▸ Subset.refl _)).elim
  · exact (hcfm (hm.subset_of_mem h)).elim

/-- **Source:** Jech, Chapter 9, full-target arity-one characterization following equation (9.3), p.109.
**Statement:** An infinite cardinal arrows itself in arity one into an ordinal color carrier exactly when the colors lie below its cofinality.
**Proof:** Combine the small-cover obstruction with the full-fiber theorem below cofinality and the exact point-coloring equivalence.
**Formalization:** This equivalence is valid without an additional Choice premise and includes the empty color carrier. -/
theorem partitionRelation_one_self_iff {k m : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hm : IsOrdinal m) :
    PartitionRelation k k (vsucc empty) m ↔ m ∈ˢ cofinality k := by
  constructor
  · exact partitionRelation_one_colors_lt_cofinality hk hω hm
  · intro hmc
    apply (partitionRelation_one_iff_fibre ⟨empty, hω _ empty_mem_omega⟩).mpr
    exact fun _ hf => point_function_full_fibre_of_lt_cofinality hk hω hm hmc hf

/-- **Source:** Jech, Chapter 9, the smaller-target case of the one-point relation, p.109.
**Statement:** A function on an infinite cardinal, into fewer colors, has a fiber containing a copy of every prescribed smaller infinite cardinal.
**Proof:** If every fiber is smaller than the requested cardinal, total cardinal comparison bounds all fibers by it. The family and its members are bounded by the larger of the color and target cardinals, whose union is too small to cover the source.
**Formalization:** Explicit AC supplies total cardinal comparison and the actual arbitrary-family union injection; the fiber itself is an internal separated set. -/
theorem point_function_fibre_of_larger_source (hAC : AxiomOfChoice V) {k l m f : V}
    (hk : IsCardinal k) (hl : IsCardinal l) (hm : IsCardinal m)
    (hωl : (omega : V) ⊆ˢ l) (hlk : l ∈ˢ k) (hmk : m ∈ˢ k)
    (hf : IsFunctionFrom f k m) :
    ∃ i, i ∈ˢ m ∧ CardinalLE l (sep k (fun x => value f x = i)) := by
  apply Classical.byContradiction
  intro hnone
  let F := fun i => sep k (fun x => value f x = i)
  have hb : ∀ i, i ∈ˢ m → CardinalLE (F i) l := by
    intro i hi
    rcases cardinalLE_total hAC (F i) l with h | h
    · exact h
    · exact (hnone ⟨i, hi, h⟩).elim
  have hM : ∃ M, IsCardinal M ∧ (omega : V) ⊆ˢ M ∧ M ∈ˢ k ∧
      CardinalLE m M ∧ CardinalLE l M := by
    rcases hm.ordinal.subset_total hl.ordinal with hml | hlm
    · exact ⟨l, hl, hωl, hlk, cardinalLE_of_subset hml, CardinalLE.refl l⟩
    · exact ⟨m, hm, Subset.trans hωl hlm, hmk, CardinalLE.refl m, cardinalLE_of_subset hlm⟩
  obtain ⟨M, hMC, hMω, hMk, hmM, hlM⟩ := hM
  have hfamily : CardinalLE (image F m) M :=
    ((cardinality_le_iff hAC).mp (cardinality_image_le hAC m F)).trans hmM
  have hbound : ∀ X, X ∈ˢ image F m → CardinalLE X M := by
    intro X hX
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hX
    exact (hb i hi).trans hlM
  have hu := union_cardinalLE_infinite hAC hMC hMω hfamily hbound
  have he : sUnion (image F m) = k := point_fibre_cover hf
  rw [he] at hu
  exact hk.not_cardinalLE_smaller hMk hu

/-- **Source:** Jech, Chapter 9, exact arity-one characterization following equation (9.3), p.109.
**Statement:** For infinite cardinals with target at most source and fewer cardinal colors than source, the singleton arrow holds exactly when the target is strictly smaller or equals the source with colors below its cofinality.
**Proof:** The strictly smaller-target case follows from the cardinal union bound; the equal-target case is exactly the proved cofinality equivalence. Initial-ordinal comparison exhausts the two target possibilities.
**Formalization:** The source's infinite-cardinal context and color/source bound are explicit; the color carrier itself may be empty or finite. -/
theorem partitionRelation_one_iff_cardinal (hAC : AxiomOfChoice V) {k l m : V}
    (hk : IsCardinal k) (hl : IsCardinal l) (hm : IsCardinal m)
    (hωk : (omega : V) ⊆ˢ k) (hωl : (omega : V) ⊆ˢ l)
    (hlk : l ⊆ˢ k) (hmk : m ∈ˢ k) :
    PartitionRelation k l (vsucc empty) m ↔ l ∈ˢ k ∨ (l = k ∧ m ∈ˢ cofinality k) := by
  constructor
  · intro hpart
    rcases (hl.ordinal.subset_iff hk.ordinal).mp hlk with he | hlt
    · subst l
      exact Or.inr ⟨rfl, (partitionRelation_one_self_iff hk hωk hm.ordinal).mp hpart⟩
    · exact Or.inl hlt
  · intro h
    rcases h with hlt | ⟨rfl, hmc⟩
    · apply (partitionRelation_one_iff_fibre ⟨empty, hωl _ empty_mem_omega⟩).mpr
      exact fun _ hf => point_function_fibre_of_larger_source hAC hk hl hm hωl hlt hmk hf
    · exact (partitionRelation_one_self_iff hk hωk hm.ordinal).mpr hmc

end Jech.Chapter09
