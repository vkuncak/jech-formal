import Jech.Chapter07.IndependentPatterns
import Jech.Chapter04.Topology
import Jech.Chapter03.Projections

/-!
# Independent families of size two to the kappa

## Every finite yes-or-no prescription leaves a large set

A family $\mathcal A$ of subsets of an infinite carrier $S$ is
**independent** when every finite, consistent prescription of membership
and nonmembership is realized on a set of size $|S|$. More precisely,
if $U,W$ are disjoint finite subfamilies, the cell

$$\{x\in S:(\forall A\in U)\ x\in A\text{ and }
(\forall B\in W)\ x\notin B\}$$

must be equinumerous with $S$. This is equation **(7.4)**. Empty
subfamilies are allowed, so no artificial nonempty-list restriction is
needed. Disjointness of the lists is essential: requiring both membership
and nonmembership in the same set would give an empty cell.

**Lemma 7.7.** Every infinite cardinal $\kappa$ has an independent family
of subsets of size $2^\kappa$.

<details class="proof" markdown="1">
<summary>From finite tests to the independent family on kappa</summary>

The preceding construction gives $X_u$ for every $u\subseteq\kappa$.
Singleton tests prove that the map $u\mapsto X_u$ is injective, so its image
family has size $|\mathcal P(\kappa)|$. For any finite positive and negative
subfamilies, invert that map to recover their finite parameter families.
The finite-code cell theorem then gives exactly $\kappa$ realizations.

Finally choose the already proved bijection between $\kappa$ and the code
carrier. Pull every $X_u$ back along it. Inverse image preserves membership
and nonmembership point by point, preserves distinct subsets for a
surjection, and carries each cell bijectively onto its former cell. Thus
both independence and the size of the family survive the relabeling.

Every bijection here comes with an internal graph. Recovering parameters
uses the inverse of an injective map, and the finite-code construction
uses least ordinal witnesses. The complete lemma therefore needs no
additional set-theoretic Choice assumption.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, equation (7.4), p.75.
**Definition:** The cell contains carrier points in every positive member and in no negative member.
**Rationale:** It expresses the finite Boolean pattern without depending on list ordering or repetition.
**Formalization:** Both subfamilies and the cell are actual internal sets. -/
noncomputable def independentCell (S U W : V) : V :=
  sep S (fun x => (∀ A, A ∈ˢ U → x ∈ˢ A) ∧ (∀ B, B ∈ˢ W → ¬ x ∈ˢ B))

/-- **Source:** Jech, Chapter 7, independent families preceding Lemma 7.7, p.75.
**Definition:** Every disjoint finite positive/negative subfamily determines a cell equinumerous with the carrier.
**Rationale:** Independence retains the full carrier size in every consistent finite pattern.
**Formalization:** Empty subfamilies are included; all size comparisons supply bijection graphs. -/
def IsIndependentFamily (A S : V) : Prop :=
  A ⊆ˢ power S ∧ ∀ U W, FiniteSet U → FiniteSet W →
    U ⊆ˢ A → W ⊆ˢ A → inter U W = empty → EquinumerousSets (independentCell S U W) S

private theorem image_disjoint {J U W : V} {T : V → V}
    (hU : U ⊆ˢ J) (hW : W ⊆ˢ J)
    (hinj : ∀ u v, u ∈ˢ J → v ∈ˢ J → T u = T v → u = v)
    (hd : inter U W = empty) : inter (image T U) (image T W) = empty := by
  apply eq_empty
  intro x hx
  obtain ⟨u,hu,he⟩ := mem_image.mp (mem_inter.mp hx).1
  obtain ⟨v,hv,hf⟩ := mem_image.mp (mem_inter.mp hx).2
  have huv := hinj u v (hU u hu) (hW v hv) (he.symm.trans hf)
  exact not_mem_empty u (hd ▸ mem_inter.mpr ⟨hu,huv.symm ▸ hv⟩)

private theorem finite_image_parameters {J H : V} {T : V → V}
    (hinj : ∀ u v, u ∈ˢ J → v ∈ˢ J → T u = T v → u = v)
    (hH : FiniteSet H) (hHJ : H ⊆ˢ image T J) :
    ∃ U, FiniteSet U ∧ U ⊆ˢ J ∧ image T U = H := by
  let g := graph J T
  have hg : IsBijectionFrom g J (image T J) := graph_isBijectionFrom
    (fun u hu => mem_image.mpr ⟨u,hu,rfl⟩) hinj
    (fun _ h => by obtain ⟨u,hu,he⟩ := mem_image.mp h; exact ⟨u,hu,he.symm⟩)
  let U := image (value (inverse g)) H
  have hUJ : U ⊆ˢ J := by
    intro u hu
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hu
    exact function_value_mem (inverse_isBijectionFrom hg).1 (hHJ A hA)
  refine ⟨U,finiteSet_image hH _,hUJ,?_⟩
  apply ext
  intro A
  constructor
  · intro hA
    obtain ⟨u,hu,he⟩ := mem_image.mp hA
    obtain ⟨B,hB,huB⟩ := mem_image.mp hu
    have hv : T u = B := by
      rw [← value_graph_on J T (hUJ u hu),huB]
      exact bijection_value_inverse hg (hHJ B hB)
    exact (he.trans hv).symm ▸ hB
  · intro hA
    have hu := function_value_mem (inverse_isBijectionFrom hg).1 (hHJ A hA)
    refine mem_image.mpr ⟨value (inverse g) A,mem_image.mpr ⟨A,hA,rfl⟩,?_⟩
    rw [← value_graph_on J T hu]
    exact (bijection_value_inverse hg (hHJ A hA)).symm

private theorem independent_of_parameter_cells {J S : V} {T : V → V}
    (hsub : ∀ u, u ∈ˢ J → T u ⊆ˢ S)
    (hinj : ∀ u v, u ∈ˢ J → v ∈ˢ J → T u = T v → u = v)
    (hcells : ∀ U W, FiniteSet U → FiniteSet W → U ⊆ˢ J → W ⊆ˢ J →
      inter U W = empty →
      EquinumerousSets (independentCell S (image T U) (image T W)) S) :
    IsIndependentFamily (image T J) S := by
  refine ⟨?_,?_⟩
  · intro A hA
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hA
    exact mem_power.mpr (hsub u hu)
  · intro H K hH hK hHJ hKJ hd
    obtain ⟨U,hU,hUJ,hUH⟩ := finite_image_parameters hinj hH hHJ
    obtain ⟨W,hW,hWJ,hWK⟩ := finite_image_parameters hinj hK hKJ
    have hdisj : inter U W = empty := by
      apply eq_empty
      intro u hu
      have ha : T u ∈ˢ H := hUH ▸ mem_image.mpr ⟨u,(mem_inter.mp hu).1,rfl⟩
      have hb : T u ∈ˢ K := hWK ▸ mem_image.mpr ⟨u,(mem_inter.mp hu).2,rfl⟩
      exact not_mem_empty _ (hd ▸ mem_inter.mpr ⟨ha,hb⟩)
    have h := hcells U W hU hW hUJ hWJ hdisj
    rwa [hUH,hWK] at h

private theorem code_cell_image (k U W : V) :
    independentCell (independentCodeCarrier k)
      (image (independentCodeTest k) U) (image (independentCodeTest k) W) =
      independentCodeCell k U W := by
  apply ext
  intro p
  constructor
  · intro hp
    have hh := mem_sep.mp hp
    apply mem_sep.mpr
    refine ⟨hh.1,?_,?_⟩
    · intro u hu
      exact (mem_sep.mp (hh.2.1 _ (mem_image.mpr ⟨u,hu,rfl⟩))).2
    · intro v hv hbad
      exact hh.2.2 _ (mem_image.mpr ⟨v,hv,rfl⟩) (mem_sep.mpr ⟨hh.1,hbad⟩)
  · intro hp
    have hh := mem_sep.mp hp
    apply mem_sep.mpr
    refine ⟨hh.1,?_,?_⟩
    · intro A hA
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hA
      exact mem_sep.mpr ⟨hh.1,hh.2.1 u hu⟩
    · intro B hB hbad
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hB
      exact hh.2.2 v hv (mem_sep.mp hbad).2

/-- **Source:** Jech, Chapter 7, auxiliary independent family in Lemma 7.7, pp.75–76.
**Statement:** All finite-test subsets form an independent family on the code carrier.
**Proof:** Recover finite parameter sets by the inverse of the injective parameter map, then apply the full-size code-cell theorem.
**Formalization:** The carrier is the exact one used in the book; no additional Choice is assumed. -/
theorem independent_code_family {k : V} (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) :
    IsIndependentFamily (image (independentCodeTest k) (power k)) (independentCodeCarrier k) := by
  apply independent_of_parameter_cells
    (fun _ _ => sep_subset)
    (fun _ _ hu hv => independentCodeTest_injective (mem_power.mp hu) (mem_power.mp hv))
  intro U W hU hW hUk hWk hd
  change EquinumerousSets (independentCell (independentCodeCarrier k)
    (image (independentCodeTest k) U) (image (independentCodeTest k) W)) (independentCodeCarrier k)
  rw [code_cell_image]
  exact (independentCodeCell_equinumerous hk hω hU hW hUk hWk hd).trans
    (independentCodeCarrier_equinumerous hk hω).symm

/-- **Source:** Jech, Chapter 7, family-size computation in Lemma 7.7, p.75.
**Statement:** The family of finite-test subsets is equinumerous with the power set of k.
**Proof:** The subset-valued map is injective and onto its image by construction.
**Formalization:** The witnessing map is an actual graph on the internal power set. -/
theorem independent_code_family_size (k : V) :
    EquinumerousSets (image (independentCodeTest k) (power k)) (power k) := by
  apply EquinumerousSets.symm
  refine ⟨graph (power k) (independentCodeTest k),graph_isBijectionFrom
    (fun u hu => mem_image.mpr ⟨u,hu,rfl⟩) ?_ ?_⟩
  · intro u v hu hv
    exact independentCodeTest_injective (mem_power.mp hu) (mem_power.mp hv)
  · intro A hA
    obtain ⟨u,hu,he⟩ := mem_image.mp hA
    exact ⟨u,hu,he.symm⟩

private theorem preimage_injective {f S T A B : V} (hf : IsBijectionFrom f S T)
    (hA : A ⊆ˢ T) (hB : B ⊆ˢ T) (he : inverseImage f A = inverseImage f B) : A = B := by
  have hi := inverseImage_power_injection (show IsFunctionOnto f S T from ⟨hf.1,hf.2.2⟩)
  apply hi.value_injective (mem_power.mpr hA) (mem_power.mpr hB)
  rwa [value_graph_on _ _ (mem_power.mpr hA),value_graph_on _ _ (mem_power.mpr hB)]

private theorem preimage_equinumerous {f S T A : V} (hf : IsBijectionFrom f S T)
    (hA : A ⊆ˢ T) : EquinumerousSets (inverseImage f A) A := by
  refine ⟨graph (inverseImage f A) (value f),graph_isBijectionFrom
    (fun _ hx => ((preimage_mem_iff hf.1).mp hx).2) ?_ ?_⟩
  · intro x y hx hy he
    exact bijection_value_injective hf ((preimage_mem_iff hf.1).mp hx).1
      ((preimage_mem_iff hf.1).mp hy).1 he
  · intro a ha
    obtain ⟨x,hx,he⟩ := surjection_value_surjective ⟨hf.1,hf.2.2⟩ (hA a ha)
    exact ⟨x,(preimage_mem_iff hf.1).mpr ⟨hx,he.symm ▸ ha⟩,he⟩

private theorem cell_preimage {f S T U W : V} (hf : IsFunctionFrom f S T) :
    independentCell S (image (inverseImage f) U) (image (inverseImage f) W) =
      inverseImage f (independentCell T U W) := by
  apply ext
  intro x
  constructor
  · intro hx
    have hh := mem_sep.mp hx
    apply (preimage_mem_iff hf).mpr
    refine ⟨hh.1,mem_sep.mpr ⟨function_value_mem hf hh.1,?_,?_⟩⟩
    · intro A hA
      exact ((preimage_mem_iff hf).mp (hh.2.1 _ (mem_image.mpr ⟨A,hA,rfl⟩))).2
    · intro B hB hbad
      exact hh.2.2 _ (mem_image.mpr ⟨B,hB,rfl⟩)
        ((preimage_mem_iff hf).mpr ⟨hh.1,hbad⟩)
  · intro hx
    have hh := (preimage_mem_iff hf).mp hx
    have hv := mem_sep.mp hh.2
    apply mem_sep.mpr
    refine ⟨hh.1,?_,?_⟩
    · intro A hA
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
      exact (preimage_mem_iff hf).mpr ⟨hh.1,hv.2.1 B hB⟩
    · intro A hA hbad
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
      exact hv.2.2 B hB ((preimage_mem_iff hf).mp hbad).2

/-- **Source:** Jech, Chapter 7, relabeling the carrier in Lemma 7.7, p.75.
**Statement:** Pulling back an independent family along a bijection preserves independence.
**Proof:** Recover finite parameter families and identify each new cell with the bijective inverse image of the old cell.
**Formalization:** Actual inverse-image sets and graphs implement the transport. -/
theorem IsIndependentFamily.preimage {A S T f : V} (hA : IsIndependentFamily A T)
    (hf : IsBijectionFrom f S T) :
    IsIndependentFamily (image (inverseImage f) A) S := by
  apply independent_of_parameter_cells (fun _ _ => preimage_subset hf.1 _)
    (fun _ _ hu hv => preimage_injective hf (mem_power.mp (hA.1 _ hu)) (mem_power.mp (hA.1 _ hv)))
  intro U W hU hW hUA hWA hd
  rw [cell_preimage hf.1]
  exact (preimage_equinumerous hf sep_subset).trans
    ((hA.2 U W hU hW hUA hWA hd).trans (show EquinumerousSets S T from ⟨f,hf⟩).symm)

/-- **Source:** Jech, Chapter 7, size preservation in Lemma 7.7, p.75.
**Statement:** A bijection preserves the size of any family of carrier subsets under inverse image.
**Proof:** The inverse-image map is injective on carrier subsets and onto its image family.
**Formalization:** This is a bijection between actual internal families. -/
theorem preimage_family_equinumerous {A S T f : V} (hf : IsBijectionFrom f S T)
    (hA : A ⊆ˢ power T) : EquinumerousSets (image (inverseImage f) A) A := by
  apply EquinumerousSets.symm
  refine ⟨graph A (inverseImage f),graph_isBijectionFrom
    (fun B hB => mem_image.mpr ⟨B,hB,rfl⟩) ?_ ?_⟩
  · intro B C hB hC
    exact preimage_injective hf (mem_power.mp (hA B hB)) (mem_power.mp (hA C hC))
  · intro B hB
    obtain ⟨C,hC,he⟩ := mem_image.mp hB
    exact ⟨C,hC,he.symm⟩

/-- **Source:** Jech, Chapter 7, Lemma 7.7, pp.75–76.
**Statement:** Every infinite cardinal k has an independent family of subsets equinumerous with its power set.
**Proof:** Construct the finite-test family and pull it back along the internal code-carrier bijection.
**Formalization:** This is the full existence and cardinality conclusion, with all finite pattern cells proved large.
**Axiom note:** No additional set-theoretic Choice hypothesis is required. -/
theorem independent_family_exists {k : V} (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) :
    ∃ A, IsIndependentFamily A k ∧ EquinumerousSets A (power k) := by
  obtain ⟨f,hf⟩ := (independentCodeCarrier_equinumerous hk hω).symm
  have hA := independent_code_family hk hω
  exact ⟨image (inverseImage f) (image (independentCodeTest k) (power k)),
    hA.preimage hf,(preimage_family_equinumerous hf hA.1).trans (independent_code_family_size k)⟩

end Jech.Chapter07
