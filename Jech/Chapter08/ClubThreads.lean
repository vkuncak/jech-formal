import Jech.Chapter08.ClubIntersections

/-!
# Transfinite approximation through clubs

## Equation (8.2): one point at each ordinal stage

The proof of Theorem 8.3 in the book uses a decreasing sequence
of clubs of limit length $\gamma<\kappa$. It chooses a point
$\beta_\xi$ in the $\xi$-th club strictly above the supremum
of all previous points. The supremum of this sequence is then in
every club: after any fixed index, the entire remaining sequence
lies in that earlier club.

Here we construct precisely that transfinite sequence. At stage
$\xi$ take the least point of the current club above both a
prescribed starting bound and the supremum of the preceding
graph. Transfinite recursion forms the graph; regularity proves
that each intermediate supremum remains below $\kappa$.

<details class="proof" markdown="1">
<summary>Verification of the transfinite construction</summary>

Assume that the values before $\xi$ belong to $\kappa$.
They form a graph with domain $\xi<\kappa$, so regularity
bounds their supremum below $\kappa$. The maximum of that
supremum and the starting bound is still below $\kappa$.
Unboundedness of the current club supplies a higher point, and
leastness specifies it without a new choice principle.

Each previous value is at most the preceding supremum, so the
new value is strictly above every previous value. At a positive
limit length every term has a later term. Thus all terms are
strictly below the final supremum, which is a positive limit
ordinal below $\kappa$. When the clubs decrease, each fixed
club contains a cofinal tail of the graph and therefore contains
that supremum.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, equation (8.2), p.92.
**Definition:** The transfinite club thread selects the least current-club point above the starting bound and the supremum of its previous graph.
**Rationale:** Makes the source's recursive choices unique ordinal selections.
**Formalization:** Uses the existing ordinalRecursion in the same universe; the prior history is its full transfinite graph. -/
noncomputable def clubThread (k F a i : V) : V :=
  ordinalRecursion
    (fun s => nextIn k (value F (dom s)) (ordinalMax a (sequenceSup s))) i

/-- **Source:** Jech, Chapter 8, recursive clause in equation (8.2), p.92.
**Statement:** At an ordinal index the thread is obtained by applying the prescribed next-point rule to its actual earlier graph.
**Proof:** Apply the proved transfinite recursion equation and evaluate the graph domain.
**Formalization:** The prior domain is exactly the ordinal index. -/
theorem clubThread_equation (k F a : V) {i : V} (hi : IsOrdinal i) :
    clubThread k F a i = nextIn k (value F i)
      (ordinalMax a (sequenceSup (graph i (clubThread k F a)))) := by
  unfold clubThread
  rw [ordinalRecursion_equation _ hi, dom_graph]

private theorem ordinal_le_lt_mem {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | h
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc h

/-- **Source:** Jech, Chapter 8, construction of equation (8.2), p.92.
**Statement:** Every thread value is below the ambient regular cardinal, belongs to its designated club, and exceeds both the starting bound and the supremum of its predecessors.
**Proof:** Ordinal induction bounds the earlier graph by regularity and applies the least-next-point specification.
**Formalization:** No uncountability premise is needed for this single short transfinite thread. -/
theorem clubThread_spec {k g F a i : V} (hk : IsRegularCardinal k)
    (hg : g ∈ˢ k) (ha : a ∈ˢ k)
    (hF : ∀ j, j ∈ˢ g → IsClub k (value F j)) (hi : i ∈ˢ g) :
    clubThread k F a i ∈ˢ k ∧ clubThread k F a i ∈ˢ value F i ∧
      a ∈ˢ clubThread k F a i ∧
      sequenceSup (graph i (clubThread k F a)) ∈ˢ clubThread k F a i := by
  have hkl := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  have hn : k ≠ empty := ne_empty_of_mem ha
  have hgo := hk.1.ordinal.mem hg
  have main : ∀ i, IsOrdinal i → i ∈ˢ g →
      clubThread k F a i ∈ˢ k ∧ clubThread k F a i ∈ˢ value F i ∧
        a ∈ˢ clubThread k F a i ∧
        sequenceSup (graph i (clubThread k F a)) ∈ˢ clubThread k F a i := by
    apply ordinal_induction
    intro i hio ih hig
    have hik := hk.1.ordinal.transitive _ _ hg hig
    have hmap : IsFunctionFrom (graph i (clubThread k F a)) i k := by
      apply graph_isFunctionFrom
      intro j hj
      exact (ih j hj (hgo.transitive _ _ hig hj)).1
    have hb := (small_domain_bounded hkl hn (hk.2.2.symm ▸ hik) hmap).2
    have haO := hk.1.ordinal.mem ha
    have hbO := hk.1.ordinal.mem hb
    have hm := ordinal_max haO hbO
    have hmk := (ordinalMax_mem_iff haO hbO hk.1.ordinal).mpr ⟨ha, hb⟩
    have hc := nextIn_spec hk.1.ordinal (hF i hig).unbounded hmk
    rw [clubThread_equation k F a hio]
    exact ⟨hc.1, hc.2.1,
      ordinal_le_lt_mem haO hm (hk.1.ordinal.mem hc.1)
        (subset_binUnion_left _ _) hc.2.2,
      ordinal_le_lt_mem hbO hm (hk.1.ordinal.mem hc.1)
        (subset_binUnion_right _ _) hc.2.2⟩
  exact main i (hgo.mem hi) hi

/-- **Source:** Jech, Chapter 8, increasingness in equation (8.2), p.92.
**Statement:** The transfinite club thread is strictly increasing on its short ordinal domain.
**Proof:** An earlier value is contained in the supremum of the later value's predecessors, which the later value strictly exceeds.
**Formalization:** Graph evaluation identifies the predecessor value exactly. -/
theorem clubThread_strict {k g F a i j : V} (hk : IsRegularCardinal k)
    (hg : g ∈ˢ k) (ha : a ∈ˢ k)
    (hF : ∀ j, j ∈ˢ g → IsClub k (value F j))
    (hi : i ∈ˢ g) (hj : j ∈ˢ g) (hij : i ∈ˢ j) :
    clubThread k F a i ∈ˢ clubThread k F a j := by
  have hsi := clubThread_spec hk hg ha hF hi
  have hsj := clubThread_spec hk hg ha hF hj
  have hh := value_subset_sequenceSup (graph_isFunction j (clubThread k F a))
    ((dom_graph j (clubThread k F a)).symm ▸ hij)
  rw [value_graph_on j _ hij] at hh
  exact ordinal_le_lt_mem (hk.1.ordinal.mem hsi.1)
    ((hk.1.ordinal.mem hsj.1).mem hsj.2.2.2)
    (hk.1.ordinal.mem hsj.1) hh hsj.2.2.2

/-- **Source:** Jech, Chapter 8, bounded supremum in equation (8.2), p.92.
**Statement:** At a nonzero limit length the thread graph has a positive limit supremum below the ambient regular cardinal, strictly above every term.
**Proof:** Regularity bounds the whole graph; strict increase and the successor closure of the index ensure every term is below the supremum.
**Formalization:** Packages the internal graph and the exact bounds used in the source's limiting argument. -/
theorem clubThread_limit {k g F a : V} (hk : IsRegularCardinal k)
    (hgk : g ∈ˢ k) (hg : IsLimitOrdinal g) (hgn : g ≠ empty) (ha : a ∈ˢ k)
    (hF : ∀ j, j ∈ˢ g → IsClub k (value F j)) :
    IsFunctionFrom (graph g (clubThread k F a)) g k ∧
      IsLimitOrdinal (sequenceSup (graph g (clubThread k F a))) ∧
      sequenceSup (graph g (clubThread k F a)) ≠ empty ∧
      sequenceSup (graph g (clubThread k F a)) ∈ˢ k ∧
      ∀ i, i ∈ˢ g → clubThread k F a i ∈ˢ sequenceSup (graph g (clubThread k F a)) := by
  have hf : IsFunctionFrom (graph g (clubThread k F a)) g k :=
    graph_isFunctionFrom (fun i hi => (clubThread_spec hk hgk ha hF hi).1)
  have hbelow : ∀ i, i ∈ˢ g → clubThread k F a i ∈ˢ sequenceSup (graph g (clubThread k F a)) := by
    intro i hi
    apply (mem_sequenceSup hf.1).mpr
    refine ⟨vsucc i, hf.2.1.symm ▸ hg.succ_mem hi, ?_⟩
    rw [value_graph_on g _ (hg.succ_mem hi)]
    exact clubThread_strict hk hgk ha hF hi (hg.succ_mem hi) (self_mem_vsucc i)
  have hlim := sequenceSup_limit_of_terms_below hf.1
    (fun i hi => hk.1.ordinal.mem (function_value_mem hf (hf.2.1 ▸ hi))) (by
      intro i hi
      have hi' := hf.2.1 ▸ hi
      rw [value_graph_on g _ hi']
      exact hbelow i hi')
  have hkl := infinite_cardinal_isLimit hk.1
    ((ordinal_infinite_iff_omega_subset hk.1.ordinal).mpr hk.2.1)
  exact ⟨hf, hlim, ne_empty_of_mem (hbelow empty (hg.1.zero_mem_iff.mpr hgn)),
    (small_domain_bounded hkl (ne_empty_of_mem ha) (hk.2.2.symm ▸ hgk) hf).2, hbelow⟩

/-- **Source:** Jech, Chapter 8, final limit argument following equation (8.2), p.92.
**Statement:** For a decreasing club family of positive limit length, the thread supremum lies in the whole intersection and exceeds the prescribed starting point.
**Proof:** Above any point of the supremum and any fixed coordinate, choose a later thread index. Decreasingness puts its value in the fixed club, proving the common limit-point condition.
**Formalization:** Completes the exact source construction rather than merely appealing to the already proved intersection theorem. -/
theorem clubThread_decreasing_limit {k g F a : V} (hk : IsRegularCardinal k)
    (hgk : g ∈ˢ k) (hg : IsLimitOrdinal g) (hgn : g ≠ empty) (ha : a ∈ˢ k)
    (hF : ∀ j, j ∈ˢ g → IsClub k (value F j))
    (hdec : ∀ i, i ∈ˢ g → ∀ j, j ∈ˢ g → i ∈ˢ j → value F j ⊆ˢ value F i) :
    sequenceSup (graph g (clubThread k F a)) ∈ˢ indexedInter k g F ∧
      a ∈ˢ sequenceSup (graph g (clubThread k F a)) := by
  have hl := clubThread_limit hk hgk hg hgn ha hF
  let b := sequenceSup (graph g (clubThread k F a))
  refine ⟨mem_indexedInter.mpr ⟨hl.2.2.2.1, ?_⟩, ?_⟩
  · intro i hi
    apply (hF i hi).mem_of_limitPoint b hl.2.2.2.1
    apply (isLimitPoint_iff_above hl.2.1 hl.2.2.1).mpr
    intro x hx
    obtain ⟨n, hn, hxn⟩ := (mem_sequenceSup hl.1.1).mp hx
    have hng := hl.1.2.1 ▸ hn
    rw [value_graph_on g _ hng] at hxn
    let m := ordinalMax i n
    have hiO := hg.1.mem hi
    have hnO := hg.1.mem hng
    have hm := ordinal_max hiO hnO
    have hmg := (ordinalMax_mem_iff hiO hnO hg.1).mpr ⟨hi, hng⟩
    have him : i ∈ˢ vsucc m := by
      rcases (hiO.subset_iff hm).mp (subset_binUnion_left i n) with he | h
      · exact mem_vsucc.mpr (Or.inr he)
      · exact mem_vsucc.mpr (Or.inl h)
    have hnm : n ∈ˢ vsucc m := by
      rcases (hnO.subset_iff hm).mp (subset_binUnion_right i n) with he | h
      · exact mem_vsucc.mpr (Or.inr he)
      · exact mem_vsucc.mpr (Or.inl h)
    have hjg := hg.succ_mem hmg
    have hj := clubThread_spec hk hgk ha hF hjg
    exact ⟨clubThread k F a (vsucc m), hdec i hi (vsucc m) hjg him _ hj.2.1,
      hl.2.2.2.2 _ hjg,
      (hk.1.ordinal.mem hj.1).transitive _ _ (clubThread_strict hk hgk ha hF hng hjg hnm) hxn⟩
  · have hz := hg.1.zero_mem_iff.mpr hgn
    have ht := clubThread_spec hk hgk ha hF hz
    exact hl.2.1.1.transitive _ _ (hl.2.2.2.2 empty hz) ht.2.2.1

end Jech.Chapter08
