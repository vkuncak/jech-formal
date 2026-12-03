import Jech.Chapter09.SingularRegularScales

/-!
# A cofinal subsequence past all earlier bounds

The uniformly thinned blocks have bound labels $a_i<\lambda$.
They need not satisfy any monotonicity condition. Before combining
the blocks, choose increasing indices $j_\nu<\lambda$ such that

$$\eta<\nu\quad\Longrightarrow\quad
  j_\eta<j_\nu\ \text{ and }\ a_{j_\eta}<j_\nu.$$

Here $\lambda=\operatorname{cf}\kappa$ is regular. The same
construction works at every infinite regular cardinal, including
$\lambda=\omega$. It will also make $j_\nu\geq\nu$, ensuring
that no cofinal part of the original sequence is lost.

<details class="proof" markdown="1">
<summary>The recursion and its boundedness</summary>

At stage $\nu$, form the supremum of

$$\max(j_\eta,a_{j_\eta})+1\qquad(\eta<\nu).$$

Each displayed ordinal is below $\lambda$. There are fewer than
$\lambda$ of them, so regularity keeps their supremum below
$\lambda$. Define $j_\nu$ to be the maximum of that supremum
and $\nu$. Every earlier index and its bound label belong to the
supremum and therefore lie strictly below $j_\nu$.

The recursion uses the actual graph of the preceding values, its
domain, and a Replacement union. The definition specifies a unique
next ordinal whenever the invariant holds; no choice function is
needed. The inequality $\nu\leq j_\nu$ then proves cofinality
by considering a successor stage beyond any prescribed index.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def separationHistoryBound (b h : V) : V :=
  sUnion (image (fun i => vsucc (ordinalMax (value h i) (value b (value h i)))) (dom h))

private noncomputable def separatedIndexValue (b : V) : V → V :=
  ordinalRecursion (fun h => ordinalMax (dom h) (separationHistoryBound b h))

private theorem separatedIndexValue_equation (b : V) {a : V} (ha : IsOrdinal a) :
    separatedIndexValue b a = ordinalMax a
      (sUnion (image (fun i => vsucc (ordinalMax (separatedIndexValue b i)
        (value b (separatedIndexValue b i)))) a)) := by
  rw [separatedIndexValue, ordinalRecursion_equation _ ha]
  rw [dom_graph]
  congr 1
  unfold separationHistoryBound
  rw [dom_graph]
  apply congrArg sUnion
  apply image_congr
  intro i hi
  rw [value_graph_on _ _ hi]

private theorem index_subset_successor {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hab : a ⊆ˢ b) : a ∈ˢ vsucc b := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ self_mem_vsucc b
  · exact mem_vsucc.mpr (Or.inl hm)

/-- **Source:** Jech, Chapter 9, the indices xi-nu in the singular case of Theorem 9.7, p.113.
**Definition:** The separated index graph records the recursive values obtained by taking the maximum of the current stage and the supremum of the successors of all earlier indices and bound labels.
**Rationale:** One next index must dominate both kinds of earlier data.
**Formalization:** The graph is internal; the totalized ordinal recursion is verified on its entire stated regular-cardinal domain below. -/
noncomputable def separatedCofinalIndices (l b : V) : V :=
  graph l (separatedIndexValue b)

/-- **Source:** Jech, Chapter 9, boundedness and separation of the recursive indices in Theorem 9.7.
**Statement:** Each recursive index stays below the regular cardinal, contains its stage, and strictly exceeds every earlier index and that index's bound label.
**Proof:** Regularity bounds the earlier successor-maxima graph; the defining maximum preserves the bound and contains each earlier item and the current stage.
**Formalization:** The induction explicitly types every evaluation of the bound graph; there is no hidden countable or transfinite choice. -/
theorem separatedCofinalIndices_values {l b : V} (hl : IsRegularCardinal l)
    (hb : IsFunctionFrom b l l) :
    ∀ a, a ∈ˢ l → value (separatedCofinalIndices l b) a ∈ˢ l ∧
      a ⊆ˢ value (separatedCofinalIndices l b) a ∧
      ∀ i, i ∈ˢ a → value (separatedCofinalIndices l b) i ∈ˢ
          value (separatedCofinalIndices l b) a ∧
        value b (value (separatedCofinalIndices l b) i) ∈ˢ
          value (separatedCofinalIndices l b) a := by
  let J := separatedIndexValue b
  have hlim := infinite_cardinal_isLimit hl.1
    ((ordinal_infinite_iff_omega_subset hl.1.ordinal).mpr hl.2.1)
  have hn := ne_empty_of_mem (hl.2.1 _ empty_mem_omega)
  have hall : ∀ a, IsOrdinal a → a ∈ˢ l → J a ∈ˢ l ∧ a ⊆ˢ J a ∧
      ∀ i, i ∈ˢ a → J i ∈ˢ J a ∧ value b (J i) ∈ˢ J a := by
    apply ordinal_induction
    intro a ha ih hal
    have hprev : ∀ i, i ∈ˢ a → J i ∈ˢ l :=
      fun i hi => (ih i hi (hl.1.ordinal.transitive _ _ hal hi)).1
    let F := fun i => vsucc (ordinalMax (J i) (value b (J i)))
    have hF : IsFunctionFrom (graph a F) a l := by
      apply graph_isFunctionFrom
      intro i hi
      exact hlim.succ_mem ((ordinalMax_mem_iff (hl.1.ordinal.mem (hprev i hi))
        (hl.1.ordinal.mem (function_value_mem hb (hprev i hi))) hl.1.ordinal).mpr
        ⟨hprev i hi, function_value_mem hb (hprev i hi)⟩)
    have hbound : sUnion (image F a) ∈ˢ l := by
      have hcfa : a ∈ˢ cofinality l := hl.2.2.symm ▸ hal
      have h := (small_domain_bounded hlim hn hcfa hF).2
      rwa [ran_graph_eq_image] at h
    have heq : J a = ordinalMax a (sUnion (image F a)) := separatedIndexValue_equation b ha
    have hsupO : IsOrdinal (sUnion (image F a)) := hl.1.ordinal.mem hbound
    refine ⟨heq.symm ▸ (ordinalMax_mem_iff ha hsupO hl.1.ordinal).mpr ⟨hal, hbound⟩,
      ?_, ?_⟩
    · rw [heq]
      exact fun _ hx => mem_binUnion.mpr (Or.inl hx)
    · intro i hi
      have hiO := hl.1.ordinal.mem (hprev i hi)
      have hbiO := hl.1.ordinal.mem (function_value_mem hb (hprev i hi))
      have hmO := ordinal_max hiO hbiO
      have him : J i ∈ˢ F i := index_subset_successor hiO hmO
        (fun _ hx => mem_binUnion.mpr (Or.inl hx))
      have hbm : value b (J i) ∈ˢ F i := index_subset_successor hbiO hmO
        (fun _ hx => mem_binUnion.mpr (Or.inr hx))
      rw [heq]
      exact ⟨mem_binUnion.mpr (Or.inr (mem_sUnion.mpr ⟨F i, mem_image.mpr ⟨i, hi, rfl⟩, him⟩)),
        mem_binUnion.mpr (Or.inr (mem_sUnion.mpr ⟨F i, mem_image.mpr ⟨i, hi, rfl⟩, hbm⟩))⟩
  intro a ha
  have hs := hall a (hl.1.ordinal.mem ha) ha
  rw [show value (separatedCofinalIndices l b) a = J a from value_graph_on l _ ha]
  refine ⟨hs.1, hs.2.1, ?_⟩
  intro i hi
  rw [show value (separatedCofinalIndices l b) i = J i from
    value_graph_on l _ (hl.1.ordinal.transitive _ _ ha hi)]
  exact hs.2.2 i hi

/-- **Source:** Jech, Chapter 9, existence of the increasing separated subsequence in Theorem 9.7, p.113.
**Statement:** Every bound graph on an infinite regular cardinal admits an actual increasing cofinal self-sequence whose later indices exceed all earlier evaluated bound labels.
**Proof:** Use the verified recursive indices. Their stage-domination proves cofinality, and their two earlier-value inequalities give strict increase and the bound separation.
**Formalization:** Includes the countable regular cardinal and requires no additional Axiom of Choice. -/
theorem separatedCofinalIndices_spec {l b : V} (hl : IsRegularCardinal l)
    (hb : IsFunctionFrom b l l) :
    IsIncreasingCofinalSequence (separatedCofinalIndices l b) l l ∧
      ∀ i, i ∈ˢ l → ∀ j, j ∈ˢ l → i ∈ˢ j →
        value b (value (separatedCofinalIndices l b) i) ∈ˢ
          value (separatedCofinalIndices l b) j := by
  have hv := separatedCofinalIndices_values hl hb
  have hf : IsFunctionFrom (separatedCofinalIndices l b) l l := by
    apply graph_isFunctionFrom
    intro i hi
    have h := (hv i hi).1
    rwa [show value (separatedCofinalIndices l b) i = separatedIndexValue b i from
      value_graph_on l _ hi] at h
  have hlim := infinite_cardinal_isLimit hl.1
    ((ordinal_infinite_iff_omega_subset hl.1.ordinal).mpr hl.2.1)
  refine ⟨⟨(cofinalMap_iff_above hl.1.ordinal hf).mpr ?_, hlim,
    ne_empty_of_mem (hl.2.1 _ empty_mem_omega), ?_⟩, ?_⟩
  · intro i hi
    exact ⟨vsucc i, hlim.succ_mem hi,
      (hv (vsucc i) (hlim.succ_mem hi)).2.1 i (self_mem_vsucc i)⟩
  · intro i _ j hj hij
    exact ((hv j hj).2.2 i hij).1
  · intro i _ j hj hij
    exact ((hv j hj).2.2 i hij).2

end Jech.Chapter09
