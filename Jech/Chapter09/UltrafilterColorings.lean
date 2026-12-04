import Jech.Chapter09.PairFibres
import Jech.Chapter07.SelectiveUltrafilters

/-!
# Homogeneous sets that remain in an ultrafilter

## The partition property in Lemma 9.2

Ordinary Ramsey theory finds an infinite homogeneous subset. For a fixed
nonprincipal ultrafilter $D$ on $\omega$, the stronger requirement is to
find a homogeneous set that belongs to $D$ itself. Such a set is
automatically infinite, but it must also satisfy the ultrafilter's
notion of largeness.

**Statement.** The partition property considered in Lemma 9.2 says that
for every pair of natural numbers $n,k$ and every coloring
$f:[\omega]^n\to k$, there is a homogeneous $H\in D$.

We first record the elementary selection fact needed repeatedly in the
proof: a function with finitely many possible values is constant on some
large subset of any large domain. Its fibres form a finite family whose
union is that domain, and an ultrafilter must choose one of them.

<details class="proof" markdown="1">
<summary>The easy implication of Lemma 9.2</summary>

Suppose the stated partition property holds. Apply its pair case to the
same-fibre coloring of an arbitrary function $g:\omega\to\omega$.
On a large homogeneous set, $g$ is constant or one-to-one. This is exactly
the selective-function characterization of a Ramsey ultrafilter proved
in Exercise 7.9. That characterization includes the completion from a
partial transversal to one meeting every partition piece exactly once,
so the source's original Ramsey definition is recovered in full.

Only the pair case with two colors is needed for this implication. The
converse, including the diagonal thinning step, is developed next.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, partition formulation of Lemma 9.2, p.108.
**Definition:** Every coloring of a fixed finite arity into finitely many colors has a homogeneous member of D.
**Rationale:** The homogeneous set must remain large in the chosen ultrafilter, strengthening mere infinitude.
**Formalization:** Both finite parameters are actual natural ordinals and every coloring is an internal graph. -/
def HasUltrafilterPartitionProperty (D : V) : Prop :=
  ∀ n, n ∈ˢ (omega : V) → ∀ k, k ∈ˢ (omega : V) →
    ∀ f, IsColoring f omega n k → ∃ H, H ∈ˢ D ∧ IsHomogeneousOn f H n

/-- **Source:** Jech, Chapter 9, selection of a common color in Lemma 9.2, p.109.
**Statement:** A function with a finite value carrier on a large domain has a large fibre.
**Proof:** Its fibres over the finite carrier form a finite family of subsets whose union is the large domain; finite-union primeness selects one.
**Formalization:** The selected fibre is bounded Separation and the entire finite family is an actual Replacement image. -/
theorem ultrafilter_finite_fibre {D S A I f : V} (hD : IsUltrafilterOn D S)
    (hA : A ∈ˢ D) (hf : IsFunctionFrom f A I) (hI : FiniteSet I) :
    ∃ i, i ∈ˢ I ∧ sep A (fun x => value f x = i) ∈ˢ D := by
  let B : V → V := fun i => sep A (fun x => value f x = i)
  have hfamily : image B I ⊆ˢ power S := by
    intro C hC
    obtain ⟨i, _, rfl⟩ := mem_image.mp hC
    exact mem_power.mpr (Subset.trans sep_subset (hD.mem_subset hA))
  have hcover : sUnion (image B I) = A := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hC
      exact (mem_sep.mp hxC).1
    · intro hx
      exact mem_sUnion.mpr ⟨B (value f x),
        mem_image.mpr ⟨value f x, function_value_mem hf hx, rfl⟩,
        mem_sep.mpr ⟨hx, rfl⟩⟩
  obtain ⟨C, hC, hCD⟩ := hD.finite_union_mem (finiteSet_image hI B) hfamily (hcover.symm ▸ hA)
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hC
  exact ⟨i, hi, hCD⟩

/-- **Source:** Jech, Chapter 9, reverse implication of Lemma 9.2, pp.108–109.
**Statement:** A nonprincipal ultrafilter with homogeneous large sets for binary pair colorings is Ramsey in the exact partition-selector sense.
**Proof:** Same-fibre colorings give the selective-function property; the proved Exercise 7.9 equivalence gives exact transversals.
**Formalization:** No countable Choice is hidden in completing partial transversals; that completion uses the least points of omega-partition pieces. -/
theorem ramsey_of_homogeneous_pairs {D : V} (hD : IsUltrafilterOn D omega)
    (hnon : ¬ IsPrincipalFilterOn D omega)
    (hpairs : ∀ f, IsColoring f omega (vsucc (vsucc empty)) (vsucc (vsucc empty)) →
      ∃ H, H ∈ˢ D ∧ IsHomogeneousOn f H (vsucc (vsucc empty))) :
    IsRamseyUltrafilterOn D omega := by
  apply ramsey_of_selective_functions hD hnon
  intro f _hf
  obtain ⟨H, hH, hhom⟩ := hpairs (sameFibreColoring omega f) (sameFibreColoring_isColoring omega f)
  refine ⟨H, hH, ?_⟩
  rcases (sameFibreColoring_homogeneous_iff (hD.mem_subset hH)).mp hhom with hc | hi
  · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr (hD.member_ne_empty hH)
    exact Or.inl ⟨value f x, fun y hy => hc y hy x hx⟩
  · exact Or.inr hi

/-- **Source:** Jech, Chapter 9, one direction of Lemma 9.2, p.108.
**Statement:** The full finite-color, finite-arity ultrafilter partition property implies the Chapter 7 Ramsey-ultrafilter property.
**Proof:** Specialize to two colors and pairs and apply the exact selector converse.
**Formalization:** Nonprincipality is explicit, as in the source statement. -/
theorem ultrafilter_partition_implies_ramsey {D : V} (hD : IsUltrafilterOn D omega)
    (hnon : ¬ IsPrincipalFilterOn D omega) (hp : HasUltrafilterPartitionProperty D) :
    IsRamseyUltrafilterOn D omega :=
  ramsey_of_homogeneous_pairs hD hnon (hp (vsucc (vsucc empty)) (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega)) (vsucc (vsucc empty)) (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega)))

end Jech.Chapter09
