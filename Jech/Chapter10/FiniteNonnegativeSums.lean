import Jech.Chapter04.ExtendedOrdinalNonnegativeBridge
import Jech.Chapter03.FiniteCardinals
import Jech.Chapter02.BoundedGraphs

/-!
# Summing over a finite internal set

## Finite subsums before arbitrary sums

Equation (10.10) defines a nonnegative sum over an arbitrary set
by taking the supremum of its finite subsums. We first make the
finite subsum precise. If $r$ is a function on an index set and
$E$ is a finite subset, then

$$\sum_{i\in E}r(i)$$

counts each index exactly once. Construct a graph on the power set
of $E$. The graph assigns zero to the empty subset. Adjoining an index
to a subset adds the corresponding value. The finite sum is the graph's
value at the whole of $E$.

<details class="proof" markdown="1">
<summary>Proof of existence and uniqueness of the finite-sum graph</summary>

When adjoining an index $a$ to the domain of the construction, keep the
old values on subsets omitting $a$. On subsets containing $a$, drop $a$,
read the old value and add the term at $a$. Associativity and commutativity
verify the addition rule for every other index. Finite induction on
subsets proves agreement of any two graphs satisfying these equations.
The same equations prove closure and comparison by finite induction.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04
open scoped Classical

universe u
variable {V : Type u} [SetTheory V]

private theorem finiteSum_adjoin_eq {A a : V} (ha : a ∈ˢ A) :
    binUnion A (sing a) = A := by
  apply ext
  intro x
  rw [mem_binUnion, mem_sing]
  exact ⟨fun h => h.elim id (fun e => e.symm ▸ ha), Or.inl⟩

/-- **Source:** Jech, Chapter 10, adding one term to a finite subsum, p.129.
**Statement:** A property of finite index sets follows from its empty case and its preservation when adjoining a fresh index.
**Proof:** Apply finite-set induction and discard the redundant insertion of an existing member.
**Formalization:** The step is stated with freshness so that the finite sum's addition equation applies. -/
theorem finiteIndexSet_induction (P : V → Prop) (hzero : P empty)
    (hstep : ∀ A a, FiniteSet A → (¬ a ∈ˢ A) → P A → P (binUnion A (sing a)))
    {A : V} (hA : FiniteSet A) : P A := by
  classical
  refine finiteSet_induction P hzero ?_ hA
  intro X a hX ih
  by_cases ha : a ∈ˢ X
  · rw [finiteSum_adjoin_eq ha]
    exact ih
  · exact hstep X a hX ha ih

private theorem finiteSum_subset_old {A B a : V} (hB : B ⊆ˢ binUnion A (sing a))
    (ha : ¬ a ∈ˢ B) : B ⊆ˢ A := by
  intro x hx
  rcases mem_binUnion.mp (hB x hx) with h | h
  · exact h
  · exact (ha (mem_sing.mp h ▸ hx)).elim

private theorem finiteSum_remove_adjoin {B a : V} (ha : ¬ a ∈ˢ B) :
    diff (binUnion B (sing a)) (sing a) = B := by
  apply ext
  intro x
  simp only [mem_diff, mem_binUnion, mem_sing]
  constructor
  · exact fun ⟨h, hn⟩ => h.elim id (fun e => (hn e).elim)
  · exact fun hx => ⟨Or.inl hx, fun e => ha (e ▸ hx)⟩

private theorem finiteSum_adjoin_removed {B a : V} (ha : a ∈ˢ B) :
    binUnion (diff B (sing a)) (sing a) = B := by
  classical
  apply ext
  intro x
  simp only [mem_binUnion, mem_diff, mem_sing]
  constructor
  · exact fun h => h.elim And.left (fun e => e.symm ▸ ha)
  · intro hx
    by_cases he : x = a
    · exact Or.inr he
    · exact Or.inl ⟨hx, he⟩

private theorem finiteSum_remove_other {B a b : V} (hne : b ≠ a) :
    diff (binUnion B (sing b)) (sing a) = binUnion (diff B (sing a)) (sing b) := by
  apply ext
  intro x
  simp only [mem_diff, mem_binUnion, mem_sing]
  constructor
  · exact fun ⟨h, hn⟩ => h.elim (fun hx => Or.inl ⟨hx, hn⟩) Or.inr
  · exact fun h => h.elim (fun ⟨hx, hn⟩ => ⟨Or.inl hx, hn⟩)
      (fun h => ⟨Or.inr h, fun e => hne (h.symm.trans e)⟩)

-- The larger codomain of all subsets of the rationals also covers the
-- totalized operation on graphs that do not take nonnegative values.
private def IsFiniteSumGraph (f A g : V) : Prop :=
  IsFunctionFrom g (power A) (power rationalOrdinalSet) ∧
  value g empty = realOrdinalZero ∧
  ∀ B a, B ⊆ˢ A → a ∈ˢ A → ¬ a ∈ˢ B →
    value g (binUnion B (sing a)) = ennOrdinalAdd (value f a) (value g B)

private theorem finiteSumGraph_exists (f : V) {A : V} (hA : FiniteSet A) :
    ∃ g, IsFiniteSumGraph f A g := by
  classical
  refine finiteIndexSet_induction (fun A => ∃ g, IsFiniteSumGraph f A g) ?_ ?_ hA
  · have hz : (realOrdinalZero : V) ∈ˢ power rationalOrdinalSet :=
      mem_power.mpr (mem_dedekindCuts.mp realOrdinalZero_mem).subset
    refine ⟨boundedGraph (power empty) (power rationalOrdinalSet) (fun _ => realOrdinalZero),
      boundedGraph_isFunctionFrom (fun _ _ => hz),
      value_boundedGraph (mem_power.mpr (empty_subset _)) hz, ?_⟩
    intro _ a _ ha _
    exact (not_mem_empty a ha).elim
  · rintro A a _ _ ⟨g, hg⟩
    let C := binUnion A (sing a)
    let H := fun B => if a ∈ˢ B then ennOrdinalAdd (value f a) (value g (diff B (sing a))) else value g B
    have hH (B : V) (hB : B ∈ˢ power C) : H B ∈ˢ power rationalOrdinalSet := by
      by_cases h : a ∈ˢ B
      · simp only [H, ite_eq_left h]
        exact mem_power.mpr (show ennOrdinalAdd (value f a) (value g (diff B (sing a))) ⊆ˢ rationalOrdinalSet from sep_subset)
      · simp only [H, ite_eq_right h]
        exact function_value_mem hg.1 (mem_power.mpr (finiteSum_subset_old (mem_power.mp hB) h))
    let G := boundedGraph (power C) (power rationalOrdinalSet) H
    have hv (B : V) (hB : B ⊆ˢ C) : value G B = H B :=
      value_boundedGraph (mem_power.mpr hB) (hH B (mem_power.mpr hB))
    refine ⟨G, boundedGraph_isFunctionFrom hH, ?_, ?_⟩
    · rw [hv empty (empty_subset _)]
      simpa only [H, ite_eq_right (not_mem_empty _)] using hg.2.1
    intro B b hB hb hnb
    have hBb : binUnion B (sing b) ⊆ˢ C := by
      intro x hx
      rcases mem_binUnion.mp hx with hx | hx
      · exact hB x hx
      · exact (mem_sing.mp hx).symm ▸ hb
    rw [hv _ hBb, hv _ hB]
    by_cases hab : b = a
    · subst b
      have haB : a ∈ˢ binUnion B (sing a) := mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
      simp only [H, ite_eq_left haB, ite_eq_right hnb, finiteSum_remove_adjoin hnb]
    have hbA : b ∈ˢ A := (mem_binUnion.mp hb).elim id (fun h => (hab (mem_sing.mp h)).elim)
    by_cases haB : a ∈ˢ B
    · have haBb : a ∈ˢ binUnion B (sing b) := mem_binUnion.mpr (Or.inl haB)
      have hdBA : diff B (sing a) ⊆ˢ A := by
        apply finiteSum_subset_old (fun x hx => hB x (mem_diff.mp hx).1)
        exact fun h => (mem_diff.mp h).2 (mem_sing.mpr rfl)
      have hnbd : ¬ b ∈ˢ diff B (sing a) := fun h => hnb (mem_diff.mp h).1
      simp only [H, ite_eq_left haBb, ite_eq_left haB, finiteSum_remove_other hab]
      rw [hg.2.2 _ _ hdBA hbA hnbd, ← ennOrdinalAdd_assoc, ennOrdinalAdd_comm (value f a) (value f b), ennOrdinalAdd_assoc]
    · have haBb : ¬ a ∈ˢ binUnion B (sing b) := by
        intro h
        exact (mem_binUnion.mp h).elim haB (fun e => hab (mem_sing.mp e).symm)
      simpa only [H, ite_eq_right haBb, ite_eq_right haB] using
        hg.2.2 B b (finiteSum_subset_old hB haB) hbA hnb

private theorem finiteSumGraph_agree {f A B g G S : V}
    (hg : IsFiniteSumGraph f A g) (hG : IsFiniteSumGraph f B G) (hS : FiniteSet S)
    (hSA : S ⊆ˢ A) (hSB : S ⊆ˢ B) : value g S = value G S := by
  classical
  refine finiteIndexSet_induction
    (fun S => S ⊆ˢ A → S ⊆ˢ B → value g S = value G S) ?_ ?_ hS hSA hSB
  · intro _ _
    rw [hg.2.1, hG.2.1]
  · intro X a _ h ih hXA hXB
    have hsA : X ⊆ˢ A := fun x hx => hXA x (mem_binUnion.mpr (Or.inl hx))
    have hsB : X ⊆ˢ B := fun x hx => hXB x (mem_binUnion.mpr (Or.inl hx))
    have ha : a ∈ˢ binUnion X (sing a) := mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
    rw [hg.2.2 _ _ hsA (hXA _ ha) h, hG.2.2 _ _ hsB (hXB _ ha) h, ih hsA hsB]

private noncomputable def finiteSumGraph (f A : V) : V :=
  sUnion (sep (functionSet (power A) (power rationalOrdinalSet)) (IsFiniteSumGraph f A))

private theorem finiteSumGraph_spec {f A g : V} (hA : FiniteSet A) (hg : IsFiniteSumGraph f A g) :
    finiteSumGraph f A = g := by
  apply ext
  intro p
  constructor
  · intro hp
    obtain ⟨G, hG, hpG⟩ := mem_sUnion.mp hp
    have hG' : IsFiniteSumGraph f A G := (mem_sep.mp hG).2
    have he : G = g := by
      apply function_ext hG'.1.1 hg.1.1 (hG'.1.2.1.trans hg.1.2.1.symm)
      intro S hS
      have hSA := mem_power.mp (hG'.1.2.1 ▸ hS)
      exact finiteSumGraph_agree hG' hg (finiteSet_subset hA hSA) hSA hSA
    exact he ▸ hpG
  · intro hp
    exact mem_sUnion.mpr ⟨g, mem_sep.mpr ⟨mem_functionSet.mpr hg.1, hg⟩, hp⟩

/-- **Source:** Jech, Chapter 10, finite subsums in equation (10.10), p.129.
**Definition:** The finite subsum takes the value at the full index set of the graph obtained by adjoining terms to its subsets.
**Rationale:** Commutativity and associativity give the same sums for every order of adjoining terms.
**Formalization:** Separation and Union recover the unique graph on the power set of the indices. The default is zero outside finite sets. -/
noncomputable def ennFiniteSum (f A : V) : V := by
  classical
  exact if FiniteSet A then value (finiteSumGraph f A) A else realOrdinalZero

private theorem ennFiniteSum_eval {f A g : V} (hA : FiniteSet A) (hg : IsFiniteSumGraph f A g) :
    ennFiniteSum f A = value g A := by
  rw [ennFiniteSum, ite_eq_left hA, finiteSumGraph_spec hA hg]

/-- **Source:** Jech, Chapter 10, empty finite subsum in (10.10), p.129.
**Statement:** The finite sum over the empty internal set is zero.
**Proof:** The sum graph has value zero at the empty subset.
**Formalization:** Fixes the convention needed for empty arbitrary sums. -/
theorem ennFiniteSum_ordinal_empty (f : V) : ennFiniteSum f empty = (realOrdinalZero : V) := by
  obtain ⟨g, hg⟩ := finiteSumGraph_exists f empty_finiteSet
  rw [ennFiniteSum_eval empty_finiteSet hg, hg.2.1]

/-- **Source:** Jech, Chapter 10, adding one term to a finite subsum, p.129.
**Statement:** Adjoining a new index adds exactly its value to the previous finite sum.
**Proof:** Apply the adjoin equation in the sum graph on the larger set and compare the two graphs at the old set.
**Formalization:** The absence of the new index is explicit, preventing double counting. -/
theorem ennFiniteSum_ordinal_adjoin {f A a : V} (hA : FiniteSet A) (ha : ¬ a ∈ˢ A) :
    ennFiniteSum f (binUnion A (sing a)) = ennOrdinalAdd (value f a) (ennFiniteSum f A) := by
  have hB := finiteSet_adjoin hA a
  obtain ⟨g, hg⟩ := finiteSumGraph_exists f hA
  obtain ⟨G, hG⟩ := finiteSumGraph_exists f hB
  have hs : A ⊆ˢ binUnion A (sing a) := fun x hx => mem_binUnion.mpr (Or.inl hx)
  have h : a ∈ˢ binUnion A (sing a) := mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
  rw [ennFiniteSum_eval hB hG, ennFiniteSum_eval hA hg, hG.2.2 _ _ hs h ha,
    finiteSumGraph_agree hG hg hA hs (Subset.refl _)]


/-- **Source:** Jech, Chapter 10, empty finite subsum in (10.10), p.129.
**Statement:** The empty sum agrees with the original real zero.
**Proof:** Compare the two real zero cuts.
**Formalization:** This preserves the previous notation for the additive identity. -/
theorem ennFiniteSum_empty (f : V) : ennFiniteSum f empty = (realZero : V) :=
  (ennFiniteSum_ordinal_empty f).trans realOrdinalZero_eq

/-- **Source:** Jech, Chapter 10, adding one term to a finite subsum, p.129.
**Statement:** Adjoining a fresh index gives the original nonnegative addition formula.
**Proof:** The ordinal finite sum obeys the adjoin rule, and the two additions agree.
**Formalization:** This is the comparison equation for existing callers. -/
theorem ennFiniteSum_adjoin {f A a : V} (hA : FiniteSet A) (ha : ¬ a ∈ˢ A) :
    ennFiniteSum f (binUnion A (sing a)) = ennAdd (value f a) (ennFiniteSum f A) :=
  (ennFiniteSum_ordinal_adjoin hA ha).trans (ennOrdinalAdd_eq _ _)

/-- **Source:** Jech, Chapter 10, enumeration independence of finite subsums, p.129.
**Statement:** Every duplicate-free finite enumeration of an internal set computes the same finite subsum.
**Proof:** Induct on the supplied list, using the internal empty and adjoin equations.
**Formalization:** The equality is a comparison from the native sum to an external list fold. -/
theorem ennFiniteSum_eq_list {f A : V} {l : List V} (hl : l.Nodup)
    (he : ∀ x, x ∈ˢ A ↔ x ∈ l) :
    ennFiniteSum f A = l.foldr (fun x s => ennAdd (value f x) s) realZero := by
  induction l generalizing A with
  | nil =>
    have hA : A = empty := eq_empty (fun x hx => List.not_mem_nil ((he x).mp hx))
    rw [hA, ennFiniteSum_empty]
    rfl
  | cons a l ih =>
    obtain ⟨hna, hl⟩ := List.nodup_cons.mp hl
    let B := diff A (sing a)
    have hB (x : V) : x ∈ˢ B ↔ x ∈ l := by
      simp only [B, mem_diff, mem_sing, he x, List.mem_cons]
      exact ⟨fun ⟨h, hn⟩ => h.resolve_left hn,
        fun h => ⟨Or.inr h, fun e => hna (e ▸ h)⟩⟩
    have ha : a ∈ˢ A := (he a).mpr List.mem_cons_self
    rw [← finiteSum_adjoin_removed ha, ennFiniteSum_adjoin
      (finiteSet_iff_finite_list.mpr ⟨l, hl, hB⟩) (fun h => hna ((hB a).mp h)), ih hl hB]
    rfl

/-- **Source:** Jech, Chapter 10, validity of finite subsums in (10.10), p.129.
**Statement:** A finite sum of extended nonnegative values is an extended nonnegative value.
**Proof:** Induct on the finite set and use closure under zero and addition.
**Formalization:** Only values at actual index-set members need to belong to the codomain. -/
theorem ennFiniteSum_ordinal_mem {f A : V} (hA : FiniteSet A)
    (hv : ∀ x, x ∈ˢ A → value f x ∈ˢ (ennOrdinalSet : V)) :
    ennFiniteSum f A ∈ˢ (ennOrdinalSet : V) := by
  refine finiteIndexSet_induction
    (fun A => (∀ x, x ∈ˢ A → value f x ∈ˢ (ennOrdinalSet : V)) → ennFiniteSum f A ∈ˢ ennOrdinalSet)
    ?_ ?_ hA hv
  · intro _
    rw [ennFiniteSum_ordinal_empty]
    exact realOrdinalZero_mem_ennOrdinalSet
  · intro A a hA ha ih h
    rw [ennFiniteSum_ordinal_adjoin hA ha]
    exact ennOrdinalAdd_mem (h a (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))))
      (ih (fun x hx => h x (mem_binUnion.mpr (Or.inl hx))))

/-- **Source:** Jech, Chapter 10, monotonicity of finite subsums in (10.10), p.129.
**Statement:** A subset of a finite nonnegative index family has no larger sum.
**Proof:** Induct on the larger set. A new index occurs in both sums or contributes only to the larger sum.
**Formalization:** Every smaller index set is internally finite by inclusion. -/
theorem ennFiniteSum_ordinal_mono {f A B : V} (hB : FiniteSet B) (hAB : A ⊆ˢ B)
    (hv : ∀ x, x ∈ˢ B → value f x ∈ˢ (ennOrdinalSet : V)) :
    ennFiniteSum f A ⊆ˢ ennFiniteSum f B := by
  classical
  refine finiteIndexSet_induction
    (fun B => ∀ A, A ⊆ˢ B → (∀ x, x ∈ˢ B → value f x ∈ˢ (ennOrdinalSet : V)) →
      ennFiniteSum f A ⊆ˢ ennFiniteSum f B) ?_ ?_ hB A hAB hv
  · intro A hA _
    rw [eq_empty (fun x hx => not_mem_empty x (hA x hx))]
    exact Subset.refl _
  · intro B b hB hb ih A hA hv
    have hvB : ∀ x, x ∈ˢ B → value f x ∈ˢ (ennOrdinalSet : V) :=
      fun x hx => hv x (mem_binUnion.mpr (Or.inl hx))
    rw [ennFiniteSum_ordinal_adjoin hB hb]
    by_cases hbA : b ∈ˢ A
    · let C := diff A (sing b)
      have hbC : ¬ b ∈ˢ C := fun h => (mem_diff.mp h).2 (mem_sing.mpr rfl)
      have hCB : C ⊆ˢ B := finiteSum_subset_old (fun x hx => hA x (mem_diff.mp hx).1) hbC
      calc
        ennFiniteSum f A = ennFiniteSum f (binUnion C (sing b)) :=
          congrArg (ennFiniteSum f) (finiteSum_adjoin_removed hbA).symm
        _ = ennOrdinalAdd (value f b) (ennFiniteSum f C) :=
          ennFiniteSum_ordinal_adjoin (finiteSet_subset hB hCB) hbC
        _ ⊆ˢ _ := ennOrdinalAdd_mono (Subset.refl _) (ih C hCB hvB)
    · exact Subset.trans (ih A (finiteSum_subset_old hA hbA) hvB)
        (subset_ennOrdinalAdd_right (hv b (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))))
          (ennFiniteSum_ordinal_mem hB hvB))

/-- **Source:** Jech, Chapter 10, valuewise comparison of finite subsums, p.129.
**Statement:** Increasing every value on a finite index set increases its finite sum.
**Proof:** Apply monotonicity of addition at each step of internal finite-set induction.
**Formalization:** No finiteness of the individual values is required for the inclusion comparison. -/
theorem ennFiniteSum_pointwise_mono {f g A : V} (hA : FiniteSet A)
    (hfg : ∀ x, x ∈ˢ A → value f x ⊆ˢ value g x) :
    ennFiniteSum f A ⊆ˢ ennFiniteSum g A := by
  refine finiteIndexSet_induction
    (fun A => (∀ x, x ∈ˢ A → value f x ⊆ˢ value g x) → ennFiniteSum f A ⊆ˢ ennFiniteSum g A)
    ?_ ?_ hA hfg
  · intro _
    rw [ennFiniteSum_ordinal_empty, ennFiniteSum_ordinal_empty]
    exact Subset.refl _
  · intro A a hA ha ih h
    rw [ennFiniteSum_ordinal_adjoin hA ha, ennFiniteSum_ordinal_adjoin hA ha]
    exact ennOrdinalAdd_mono (h a (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))))
      (ih (fun x hx => h x (mem_binUnion.mpr (Or.inl hx))))

/-- **Source:** Jech, Chapter 10, equality of finite subsums in (10.10), p.129.
**Statement:** Equal values on a finite index set give equal finite sums.
**Proof:** Pointwise equality gives monotonicity in both directions.
**Formalization:** Values outside the specified finite set are irrelevant. -/
theorem ennFiniteSum_congr {f g A : V} (hA : FiniteSet A)
    (hfg : ∀ x, x ∈ˢ A → value f x = value g x) : ennFiniteSum f A = ennFiniteSum g A :=
  Subset.antisymm (ennFiniteSum_pointwise_mono hA (fun x hx => (hfg x hx) ▸ Subset.refl _))
    (ennFiniteSum_pointwise_mono hA (fun x hx => (hfg x hx).symm ▸ Subset.refl _))

/-- **Source:** Jech, Chapter 10, zero finite subsums in (10.10), p.129.
**Statement:** A finite family of zero values has finite sum zero.
**Proof:** Induct on the finite set using zero plus zero.
**Formalization:** Includes the empty index set and requires equality only at actual indices. -/
theorem ennFiniteSum_ordinal_zero {f A : V} (hA : FiniteSet A)
    (hz : ∀ x, x ∈ˢ A → value f x = realOrdinalZero) : ennFiniteSum f A = (realOrdinalZero : V) := by
  refine finiteIndexSet_induction
    (fun A => (∀ x, x ∈ˢ A → value f x = realOrdinalZero) → ennFiniteSum f A = (realOrdinalZero : V))
    ?_ ?_ hA hz
  · intro _
    exact ennFiniteSum_ordinal_empty f
  · intro A a hA ha ih h
    rw [ennFiniteSum_ordinal_adjoin hA ha, h a (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))),
      ih (fun x hx => h x (mem_binUnion.mpr (Or.inl hx))), ennOrdinalAdd_zero realOrdinalZero_mem_ennOrdinalSet]

/-- **Source:** Jech, Chapter 10, singleton finite subsums in (10.10), p.129.
**Statement:** The finite sum over one index is its nonnegative value.
**Proof:** Adjoin the index to the empty set and apply the additive zero law.
**Formalization:** The value codomain justifies removal of the trailing zero. -/
theorem ennFiniteSum_ordinal_singleton {f a : V} (ha : value f a ∈ˢ (ennOrdinalSet : V)) :
    ennFiniteSum f (sing a) = value f a := by
  have hsing : binUnion (empty : V) (sing a) = sing a := by
    apply ext
    intro x
    rw [mem_binUnion]
    exact ⟨fun h => h.resolve_left (not_mem_empty _), Or.inr⟩
  rw [← hsing, ennFiniteSum_ordinal_adjoin empty_finiteSet (not_mem_empty _), ennFiniteSum_ordinal_empty,
    ennOrdinalAdd_zero ha]

/-- **Source:** Jech, Chapter 10, validity of finite subsums in (10.10), p.129.
**Statement:** A finite sum of extended nonnegative values is an extended nonnegative value.
**Proof:** Apply the corresponding ordinal finite-sum theorem, comparing the scalar carriers and constants where needed.
**Formalization:** Only values at actual index-set members need to belong to the codomain. -/
theorem ennFiniteSum_mem {f A : V} (hA : FiniteSet A)
    (hv : ∀ x, x ∈ˢ A → value f x ∈ˢ (ennrealSet : V)) :
    ennFiniteSum f A ∈ˢ (ennrealSet : V) := by
  rw [← ennOrdinalSet_eq] at hv ⊢
  exact ennFiniteSum_ordinal_mem hA hv

/-- **Source:** Jech, Chapter 10, monotonicity of finite subsums in (10.10), p.129.
**Statement:** A subset of a finite nonnegative index family has no larger sum.
**Proof:** Apply the corresponding ordinal finite-sum theorem, comparing the scalar carriers and constants where needed.
**Formalization:** Every smaller index set is internally finite by inclusion. -/
theorem ennFiniteSum_mono {f A B : V} (hB : FiniteSet B) (hAB : A ⊆ˢ B)
    (hv : ∀ x, x ∈ˢ B → value f x ∈ˢ (ennrealSet : V)) :
    ennFiniteSum f A ⊆ˢ ennFiniteSum f B := by
  rw [← ennOrdinalSet_eq] at hv
  exact ennFiniteSum_ordinal_mono hB hAB hv

/-- **Source:** Jech, Chapter 10, zero finite subsums in (10.10), p.129.
**Statement:** A finite family of zero values has finite sum zero.
**Proof:** Apply the corresponding ordinal finite-sum theorem, comparing the scalar carriers and constants where needed.
**Formalization:** Includes the empty index set and requires equality only at actual indices. -/
theorem ennFiniteSum_zero {f A : V} (hA : FiniteSet A)
    (hz : ∀ x, x ∈ˢ A → value f x = realZero) : ennFiniteSum f A = (realZero : V) := by
  rw [← realOrdinalZero_eq] at hz ⊢
  exact ennFiniteSum_ordinal_zero hA hz

/-- **Source:** Jech, Chapter 10, singleton finite subsums in (10.10), p.129.
**Statement:** The finite sum over one index is its nonnegative value.
**Proof:** Apply the corresponding ordinal finite-sum theorem, comparing the scalar carriers and constants where needed.
**Formalization:** The value codomain justifies removal of the trailing zero. -/
theorem ennFiniteSum_singleton {f a : V} (ha : value f a ∈ˢ (ennrealSet : V)) :
    ennFiniteSum f (sing a) = value f a := by
  rw [← ennOrdinalSet_eq] at ha
  exact ennFiniteSum_ordinal_singleton ha

end Jech.Chapter10
