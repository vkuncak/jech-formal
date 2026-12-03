import Jech.Chapter09.ColoringPartitions
import Jech.Chapter03.OrdinalSelections

/-!
# Ramsey's theorem

## Theorem 9.1: finite colors and finite configurations

**Statement.** Let $n,k\in\omega$. Every coloring
$f:[\omega]^n\to k$ has an infinite homogeneous subset. In arrow notation,

$$\aleph_0\longrightarrow(\aleph_0)^n_k.\tag{9.4}$$

We prove the stronger form in which the starting carrier is any infinite
subset $A$ of $\omega$. This strengthened induction hypothesis allows
the proof to continue inside a successively thinned reservoir of points.
The zero case concerns the unique empty subset; the one-point case is
the infinite pigeonhole principle proved above.

The induction step from $n$ to $n+1$ has two stages. First construct
points $a_0<a_1<\cdots$ such that, for each fixed $a_i$, all configurations
consisting of $a_i$ followed by $n$ later chosen points have one common
color $c_i$. Then use pigeonhole once more to obtain infinitely many
chosen points with the same $c_i$. An $(n+1)$-subset of those points has
a least point, so its color is determined by that point and equals the
common selected color.

<details class="proof" markdown="1">
<summary>Proof by induction on the arity</summary>

Suppose the result holds at arity $n$. For each infinite reservoir
$S\subseteq A$, take its least point $a$. The tail $S\setminus(a+1)$
is still infinite because only finitely many natural numbers have been
removed. Color its $n$-subsets by

$$X\longmapsto f(X\cup\{a\}).$$

The induction hypothesis gives an infinite homogeneous subset $H_S$
of that tail. Apply bounded Choice to the family of possible $H_S$;
all reservoirs and all outputs lie in the actual set $\mathcal P(A)$.
This is the explicit selection step used in this proof. No assertion
that the theorem requires full Choice is intended.

Starting with $S_0=A$, recursively let $S_{i+1}=H_{S_i}$ and let
$a_i$ be the least point of $S_i$. The recursion is an internal
omega-sequence. The reservoirs decrease, and $S_{i+1}$ lies above
$a_i$, so the $a_i$ strictly increase. Every later $a_j$ belongs to
$S_{i+1}$. Let $c_i$ be the least common color for the configurations
$X\cup\{a_i\}$ with $X\in[S_{i+1}]^n$.

The increasing point map is an internal bijection between $\omega$
and its range. Transfer $i\mapsto c_i$ to that range and apply the
finite pigeonhole principle. The resulting infinite fiber $H$ has one
color $c$. For any $X\in[H]^{n+1}$, write $a_i=\min X$. Every other
point of $X$ has a larger index and lies in $S_{i+1}$; its deletion
leaves an $n$-element subset. Therefore $f(X)=c_i=c$.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def reservoirMinimum (S : V) : V :=
  ordinalLeast omega (fun a => a ∈ˢ S)

private theorem reservoirMinimum_spec {S : V} (hS : S ⊆ˢ (omega : V))
    (hinf : InfiniteSet S) :
    reservoirMinimum S ∈ˢ S ∧ reservoirMinimum S ∈ˢ (omega : V) := by
  have hne : ∃ a, a ∈ˢ S := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    exact hinf (he.symm ▸ empty_finiteSet)
  obtain ⟨a, ha⟩ := hne
  have h := ordinalLeast_spec ordinal_omega (fun x => x ∈ˢ S) ⟨a, hS a ha, ha⟩
  exact ⟨h.2.1, h.1⟩

private noncomputable def reservoirTail (S : V) : V :=
  diff S (vsucc (reservoirMinimum S))

private theorem reservoirTail_subset (S : V) : reservoirTail S ⊆ˢ S :=
  fun _ h => (mem_diff.mp h).1

private theorem reservoirTail_infinite {S : V} (hS : S ⊆ˢ (omega : V))
    (hinf : InfiniteSet S) : InfiniteSet (reservoirTail S) :=
  infinite_diff_finite hinf
    (natural_finiteSet (vsucc_mem_omega (reservoirMinimum_spec hS hinf).2))

private theorem reservoirTail_above {S x : V} (hS : S ⊆ˢ (omega : V))
    (hinf : InfiniteSet S) (hx : x ∈ˢ reservoirTail S) : reservoirMinimum S ∈ˢ x := by
  have hm := reservoirMinimum_spec hS hinf
  have hxS := (mem_diff.mp hx).1
  have hxω := hS x hxS
  rcases (ordinal_natural hxω).trichotomy (ordinal_natural hm.2) with hxm | he | hmx
  · exact ((mem_diff.mp hx).2 (mem_vsucc.mpr (Or.inl hxm))).elim
  · exact ((mem_diff.mp hx).2 (mem_vsucc.mpr (Or.inr he))).elim
  · exact hmx

private theorem ramsey_successor_step (hAC : AxiomOfChoice V) {n k : V}
    (hn : n ∈ˢ (omega : V)) (hk : k ∈ˢ (omega : V))
    (ih : ∀ A f, A ⊆ˢ (omega : V) → InfiniteSet A → IsColoring f A n k →
      ∃ H, H ⊆ˢ A ∧ InfiniteSet H ∧ IsHomogeneousOn f H n)
    (A f : V) (hAω : A ⊆ˢ (omega : V)) (hA : InfiniteSet A)
    (hf : IsColoring f A (vsucc n) k) :
    ∃ H, H ⊆ˢ A ∧ InfiniteSet H ∧ IsHomogeneousOn f H (vsucc n) := by
  let states := sep (power A) InfiniteSet
  let property : V → V → Prop := fun S H =>
    H ⊆ˢ reservoirTail S ∧ InfiniteSet H ∧
      ∃ c, c ∈ˢ k ∧ ∀ X, X ∈ˢ subsetsOfSize H n →
        value f (binUnion X (sing (reservoirMinimum S))) = c
  have hpossible : ∀ S, S ∈ˢ states → ∃ H, H ∈ˢ power A ∧ property S H := by
    intro S hS
    obtain ⟨hSAp, hSinf⟩ := mem_sep.mp hS
    have hSA := mem_power.mp hSAp
    have hSω : S ⊆ˢ omega := fun x hx => hAω x (hSA x hx)
    have hm := reservoirMinimum_spec hSω hSinf
    let g := graph (subsetsOfSize (reservoirTail S) n)
      (fun X => value f (binUnion X (sing (reservoirMinimum S))))
    have hg : IsColoring g (reservoirTail S) n k := by
      apply graph_isFunctionFrom
      intro X hX
      obtain ⟨hXT, hsize⟩ := mem_subsetsOfSize.mp hX
      apply function_value_mem hf
      refine mem_subsetsOfSize.mpr ⟨?_, hasSize_adjoin hsize hn ?_⟩
      · intro x hx
        rcases mem_binUnion.mp hx with hx | hx
        · exact hSA x (reservoirTail_subset S x (hXT x hx))
        · exact (mem_sing.mp hx).symm ▸ hSA (reservoirMinimum S) hm.1
      · intro haX
        exact (mem_diff.mp (hXT _ haX)).2 (self_mem_vsucc _)
    obtain ⟨H, hHT, hHinf, hHom⟩ := ih (reservoirTail S) g
      (fun x hx => hSω x (reservoirTail_subset S x hx))
      (reservoirTail_infinite hSω hSinf) hg
    obtain ⟨c, hck, hc⟩ := (homogeneous_iff_monochromatic hg hHT
      (subsetsOfSize_nonempty_of_infinite hHinf hn)).mp hHom
    refine ⟨H, mem_power.mpr (fun x hx => hSA x (reservoirTail_subset S x (hHT x hx))),
      hHT, hHinf, c, hck, ?_⟩
    intro X hX
    have hv : value g X = value f (binUnion X (sing (reservoirMinimum S))) :=
      value_graph_on _ _ (subsetsOfSize_mono hHT X hX)
    exact hv.symm.trans (hc X hX)
  obtain ⟨choice, _, hchoice⟩ := hAC.select states (power A) property hpossible
  let iter := omegaIteration (value choice) A
  let S : V → V := value iter
  have hzero : S empty = A := omegaIteration_zero (value choice) A
  have hsucc : ∀ i, i ∈ˢ (omega : V) → S (vsucc i) = value choice (S i) :=
    fun _ hi => omegaIteration_succ (value choice) A hi
  have hstates : ∀ i, i ∈ˢ (omega : V) → S i ∈ˢ states := by
    intro i hi
    apply natural_induction (fun i => S i ∈ˢ states) ?_ ?_ hi
    · rw [hzero]
      exact mem_sep.mpr ⟨mem_power.mpr (Subset.refl _), hA⟩
    · intro j hj hjS
      rw [hsucc j hj]
      have hp := hchoice (S j) hjS
      have hSA := mem_power.mp (mem_sep.mp hjS).1
      exact mem_sep.mpr ⟨mem_power.mpr
        (fun x hx => hSA x (reservoirTail_subset (S j) x (hp.1 x hx))), hp.2.1⟩
  have hSsub : ∀ i, i ∈ˢ (omega : V) → S i ⊆ˢ A :=
    fun i hi => mem_power.mp (mem_sep.mp (hstates i hi)).1
  have hSinf : ∀ i, i ∈ˢ (omega : V) → InfiniteSet (S i) :=
    fun i hi => (mem_sep.mp (hstates i hi)).2
  have hSω : ∀ i, i ∈ˢ (omega : V) → S i ⊆ˢ (omega : V) :=
    fun i hi x hx => hAω x (hSsub i hi x hx)
  have hstep : ∀ i, i ∈ˢ (omega : V) → property (S i) (S (vsucc i)) := by
    intro i hi
    rw [hsucc i hi]
    exact hchoice (S i) (hstates i hi)
  have hdecrease : ∀ i, i ∈ˢ (omega : V) → S (vsucc i) ⊆ˢ S i :=
    fun i hi x hx => reservoirTail_subset (S i) x ((hstep i hi).1 x hx)
  have hdescNat : ∀ j i : Nat, i ≤ j → S (vnat j) ⊆ˢ S (vnat i) := by
    intro j
    induction j with
    | zero =>
      intro i hi
      have he : i = 0 := Nat.eq_zero_of_le_zero hi
      rw [he]
      exact Subset.refl _
    | succ j ihj =>
      intro i hij
      rcases Nat.eq_or_lt_of_le hij with he | hlt
      · rw [he]
        exact Subset.refl _
      · have hle : i ≤ j := Nat.lt_succ_iff.mp hlt
        intro x hx
        exact ihj i hle x (hdecrease (vnat j) (vnat_mem_omega j) x hx)
  have hdesc : ∀ i, i ∈ˢ (omega : V) → ∀ j, j ∈ˢ (omega : V) →
      i ⊆ˢ j → S j ⊆ˢ S i := by
    intro i hi j hj hij
    obtain ⟨a, rfl⟩ := mem_omega_iff.mp hi
    obtain ⟨b, rfl⟩ := mem_omega_iff.mp hj
    have hab : a ≤ b := vnat_cardinalLE_iff.mp (cardinalLE_of_subset hij)
    exact hdescNat b a hab
  let point : V → V := fun i => reservoirMinimum (S i)
  have hpoint : ∀ i, i ∈ˢ (omega : V) → point i ∈ˢ S i :=
    fun i hi => (reservoirMinimum_spec (hSω i hi) (hSinf i hi)).1
  have hpointω : ∀ i, i ∈ˢ (omega : V) → point i ∈ˢ (omega : V) :=
    fun i hi => hSω i hi _ (hpoint i hi)
  have hlater : ∀ i, i ∈ˢ (omega : V) → ∀ j, j ∈ˢ (omega : V) →
      i ∈ˢ j → point j ∈ˢ S (vsucc i) := by
    intro i hi j hj hij
    exact hdesc (vsucc i) (vsucc_mem_omega hi) j hj
      ((ordinal_natural hj).succ_subset_iff.mpr hij) _ (hpoint j hj)
  have hstrict : ∀ i, i ∈ˢ (omega : V) → ∀ j, j ∈ˢ (omega : V) →
      i ∈ˢ j → point i ∈ˢ point j := by
    intro i hi j hj hij
    exact reservoirTail_above (hSω i hi) (hSinf i hi)
      ((hstep i hi).1 _ (hlater i hi j hj hij))
  have hreflect : ∀ i, i ∈ˢ (omega : V) → ∀ j, j ∈ˢ (omega : V) →
      point i ∈ˢ point j → i ∈ˢ j := by
    intro i hi j hj hp
    rcases (ordinal_natural hi).trichotomy (ordinal_natural hj) with hij | he | hji
    · exact hij
    · exact ((ordinal_natural (hpointω j hj)).not_mem_self (he ▸ hp)).elim
    · exact ((ordinal_natural (hpointω j hj)).mem_asymm
        hp (hstrict j hj i hi hji)).elim
  have hinj : ∀ i, i ∈ˢ (omega : V) → ∀ j, j ∈ˢ (omega : V) →
      point i = point j → i = j := by
    intro i hi j hj he
    rcases (ordinal_natural hi).trichotomy (ordinal_natural hj) with hij | heq | hji
    · exact ((ordinal_natural (hpointω j hj)).not_mem_self
        (he ▸ hstrict i hi j hj hij)).elim
    · exact heq
    · exact ((ordinal_natural (hpointω i hi)).not_mem_self
        (he.symm ▸ hstrict j hj i hi hji)).elim
  let D := image point omega
  let points := graph omega point
  have hpoints : IsBijectionFrom points omega D := by
    apply graph_isBijectionFrom
    · intro i hi
      exact mem_image.mpr ⟨i, hi, rfl⟩
    · intro i j hi hj he
      exact hinj i hi j hj he
    · intro x hx
      obtain ⟨i, hi, he⟩ := mem_image.mp hx
      exact ⟨i, hi, he.symm⟩
  have hDinf : InfiniteSet D :=
    (show CountableSet D from EquinumerousSets.symm ⟨points, hpoints⟩).infinite
  have hDA : D ⊆ˢ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hSsub i hi _ (hpoint i hi)
  let color : V → V := fun i => ordinalLeast k (fun c =>
    ∀ X, X ∈ˢ subsetsOfSize (S (vsucc i)) n →
      value f (binUnion X (sing (point i))) = c)
  have hcolor : ∀ i, i ∈ˢ (omega : V) → color i ∈ˢ k ∧
      ∀ X, X ∈ˢ subsetsOfSize (S (vsucc i)) n →
        value f (binUnion X (sing (point i))) = color i := by
    intro i hi
    have hex := (hstep i hi).2.2
    have hs := ordinalLeast_spec (ordinal_natural hk) _ hex
    exact ⟨hs.1, hs.2.1⟩
  let g := graph D (fun x => color (value (Jech.Chapter01.inverse points) x))
  have hg : IsFunctionFrom g D k := by
    apply graph_isFunctionFrom
    intro x hx
    exact (hcolor _ (function_value_mem (inverse_isBijectionFrom hpoints).1 hx)).1
  have hgpoint : ∀ i, i ∈ˢ (omega : V) → value g (point i) = color i := by
    intro i hi
    have hpD : point i ∈ˢ D := mem_image.mpr ⟨i, hi, rfl⟩
    change value (graph D (fun x => color (value (Jech.Chapter01.inverse points) x))) (point i) = _
    rw [value_graph_on _ _ hpD]
    have hv : value points i = point i := value_graph_on _ _ hi
    rw [← hv, bijection_inverse_value hpoints hi]
  obtain ⟨c, _, hHinf⟩ := infinite_pigeonhole hg hDinf (natural_finiteSet hk)
  let H := sep D (fun x => value g x = c)
  have hHA : H ⊆ˢ A := fun x hx => hDA x (mem_sep.mp hx).1
  have hhom : IsMonochromaticOn f H (vsucc n) c := by
    intro X hX
    obtain ⟨a, haX, hsize, hminimal⟩ := successor_subset_minimum
      (fun x hx => hAω x (hHA x hx)) hn hX
    have haH := (mem_subsetsOfSize.mp hX).1 a haX
    have haD := (mem_sep.mp haH).1
    obtain ⟨i, hi, ha⟩ := mem_image.mp haD
    have hY : diff X (sing a) ⊆ˢ S (vsucc i) := by
      intro y hy
      have hyH := (mem_subsetsOfSize.mp hX).1 y (mem_diff.mp hy).1
      obtain ⟨j, hj, hyj⟩ := mem_image.mp (mem_sep.mp hyH).1
      have hij : i ∈ˢ j := hreflect i hi j hj (ha ▸ hyj ▸ hminimal y hy)
      exact hyj.symm ▸ hlater i hi j hj hij
    have he : binUnion (diff X (sing a)) (sing a) = X := by
      apply ext
      intro x
      constructor
      · intro hx
        rcases mem_binUnion.mp hx with hx | hx
        · exact (mem_diff.mp hx).1
        · exact (mem_sing.mp hx).symm ▸ haX
      · intro hx
        classical
        by_cases hxa : x = a
        · exact mem_binUnion.mpr (Or.inr (mem_sing.mpr hxa))
        · exact mem_binUnion.mpr (Or.inl (mem_diff.mpr ⟨hx, fun hh => hxa (mem_sing.mp hh)⟩))
    have hv := (hcolor i hi).2 (diff X (sing a)) (mem_subsetsOfSize.mpr ⟨hY, hsize⟩)
    rw [← ha, he] at hv
    have hac : value g a = c := (mem_sep.mp haH).2
    rw [ha, hgpoint i hi] at hac
    exact hv.trans hac
  exact ⟨H, hHA, hHinf, hhom.homogeneous⟩

/-- **Source:** Jech, Chapter 9, Theorem 9.1, strengthened induction form, pp.107–108.
**Statement:** A finite coloring of n-subsets of any infinite subset of omega has an infinite homogeneous subset.
**Proof:** Induct on arity; the successor step recursively thins infinite reservoirs, then applies finite pigeonhole to their least points' colors.
**Formalization:** All reservoirs and the recursive sequence are internal sets; the uniform thinning map is selected inside the single bound power A.
**Axiom note:** This proof consumes the explicit AC argument for bounded homogeneous-reservoir selection; no optimal weak-choice claim is made. -/
theorem ramsey_subset (hAC : AxiomOfChoice V) {n k A f : V}
    (hn : n ∈ˢ (omega : V)) (hk : k ∈ˢ (omega : V))
    (hAω : A ⊆ˢ (omega : V)) (hA : InfiniteSet A) (hf : IsColoring f A n k) :
    ∃ H, H ⊆ˢ A ∧ InfiniteSet H ∧ IsHomogeneousOn f H n := by
  have hall : ∀ n, n ∈ˢ (omega : V) → ∀ A f,
      A ⊆ˢ (omega : V) → InfiniteSet A → IsColoring f A n k →
      ∃ H, H ⊆ˢ A ∧ InfiniteSet H ∧ IsHomogeneousOn f H n := by
    intro m hm
    apply natural_induction (fun n => ∀ A f,
      A ⊆ˢ (omega : V) → InfiniteSet A → IsColoring f A n k →
      ∃ H, H ⊆ˢ A ∧ InfiniteSet H ∧ IsHomogeneousOn f H n) ?_ ?_ hm
    · intro B g _ hB _
      exact ⟨B, Subset.refl _, hB, homogeneous_zero g B⟩
    · intro j hj ih
      exact ramsey_successor_step hAC hj hk ih
  exact hall n hn A f hAω hA hf

/-- **Source:** Jech, Chapter 9, Theorem 9.1 and equation (9.4), pp.107–109.
**Statement:** Omega arrows itself for every finite arity and finite number of colors.
**Proof:** Apply the infinite-subset theorem at omega and use that every infinite subset of omega is countable.
**Formalization:** The target cardinality is witnessed by an actual internal bijection with omega; arity and colors include zero. -/
theorem ramsey (hAC : AxiomOfChoice V) {n k : V}
    (hn : n ∈ˢ (omega : V)) (hk : k ∈ˢ (omega : V)) :
    PartitionRelation (omega : V) omega n k := by
  intro f hf
  obtain ⟨H, hHω, hH, hhom⟩ := ramsey_subset hAC hn hk (Subset.refl _) omega_infiniteSet hf
  have hc : CountableSet H := countable_iff_atMostCountable_and_infinite.mpr
    ⟨atMostCountable_subset (Or.inr omega_countable) hHω, hH⟩
  exact ⟨H, hHω, hc, hhom⟩

/-- **Source:** Jech, Chapter 9, finite partitions in Theorem 9.1, p.107.
**Statement:** Ramsey's theorem holds with any finite internal color carrier, independently of its chosen labels.
**Proof:** A finite counting bijection injects the color carrier into a natural ordinal, and color monotonicity transports the theorem back.
**Formalization:** The counting witness is an actual graph supplied by the finite-set hypothesis. -/
theorem ramsey_finite_colors (hAC : AxiomOfChoice V) {n I : V}
    (hn : n ∈ˢ (omega : V)) (hI : FiniteSet I) :
    PartitionRelation (omega : V) omega n I := by
  obtain ⟨k, hk, hsize⟩ := hI
  exact (ramsey hAC hn hk).mono_colors (EquinumerousSets.symm hsize).cardinalLE

/-- **Source:** Jech, Chapter 9, original partition-family statement of Theorem 9.1, p.107.
**Statement:** Every finite partition of the n-subsets of omega has one part containing all n-subsets of an infinite set.
**Proof:** Color each configuration by its unique partition part, apply Ramsey with that finite color family, and identify its common color with the containing part.
**Formalization:** The proof explicitly connects the family-of-parts and graph-coloring formulations, including the zero-arity case. -/
theorem ramsey_partition (hAC : AxiomOfChoice V) {n P : V}
    (hn : n ∈ˢ (omega : V)) (hP : IsPartition P (subsetsOfSize omega n))
    (hfinite : FiniteSet P) :
    ∃ H, H ⊆ˢ (omega : V) ∧ InfiniteSet H ∧
      ∃ C, C ∈ˢ P ∧ subsetsOfSize H n ⊆ˢ C := by
  let f := partitionColoring P (subsetsOfSize omega n)
  have hf : IsColoring f omega n P := partitionColoring_function hP
  obtain ⟨H, hHω, hHC, hhom⟩ := ramsey_finite_colors hAC hn hfinite f hf
  have hHinf : InfiniteSet H := (show CountableSet H from hHC).infinite
  obtain ⟨C, hC, hmono⟩ := (homogeneous_iff_monochromatic hf hHω
    (subsetsOfSize_nonempty_of_infinite hHinf hn)).mp hhom
  refine ⟨H, hHω, hHinf, C, hC, ?_⟩
  intro X hX
  exact (partitionColoring_value_eq_iff hP hC (subsetsOfSize_mono hHω X hX)).mp (hmono X hX)

end Jech.Chapter09
