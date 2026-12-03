import Jech.Chapter09.OrdinalPairTargets
import Jech.Chapter08.FiniteSupportExtensions

/-!
# Lowering the finite arity

## The remaining elementary monotonicity of arrows

The source observes that $\kappa\longrightarrow(\lambda)^n_I$
remains true when the finite arity $n$ is made smaller. As in that
discussion, the target cardinal $\lambda$ is infinite.

Given a coloring of $m$-element subsets with $m\leq n$, color an
$n$-element set by the color of its first $m$ members. A large
homogeneous set for this new coloring should then be homogeneous
for the original coloring. There is a small order issue to resolve:
an arbitrary infinite ordinal subset may have a greatest point,
so not every finite subset can be extended by higher points inside
that subset.

First retain an increasing copy of the infinite target cardinal.
Its range has the same size and has no greatest element, since
an infinite cardinal is a limit ordinal. Inside this range, every
finite set can be padded by later points to any larger finite size.
The verified Chapter 8 support-extension theorem ensures that the
original set is exactly the prescribed initial part of the padded
set. This is the missing link in the elementary reduction.

<details class="proof" markdown="1">
<summary>Proof with exact finite prefixes</summary>

The canonical order-type map enumerates a finite $n$-element ordinal
subset by $n$. Restrict its inverse to the first $m$ indices. Its
image is exactly the set of points with order-type labels below $m$,
and its injectivity proves that this prefix has exactly $m$ members.
Thus the lifted coloring is correctly typed on every $n$-element
configuration.

Apply the assumed $n$-arity arrow relation, and retain an increasing
copy of the target cardinal inside its homogeneous set. For two
$m$-element subsets of this copy, extend each to an $n$-element
subset by adding only larger points. Their lifted colors agree.
Since their first $m$ points are exactly the original two subsets,
the original colors agree as well.

The zero-arity case is included: its only configuration is the
empty set, and the prefix argument remains valid. Every retained
carrier, extension, prefix, and lifted coloring is an actual set
or function graph. No additional Choice assumption is introduced.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, arity monotonicity after equation (9.3), p.109.
**Statement:** The canonical m-prefix of an n-element ordinal subset has exactly m elements whenever m is at most n.
**Proof:** The inverse canonical order-type map sends m injectively onto precisely those points with labels below m.
**Formalization:** The image proof supplies the actual internal finite-size bijection, including m equal to zero. -/
theorem finiteSupportPrefix_hasSize {A X m n : V} (hA : IsOrdinal A)
    (_hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) (hmn : m ⊆ˢ n)
    (hX : X ∈ˢ subsetsOfSize A n) : HasSize (finiteSupportPrefix X m) m := by
  have hX' := mem_subsetsOfSize.mp hX
  have hW := hA.wellOrder.mono hX'.1
  have hmap := orderTypeMap_isomorphism hW
  rw [finite_orderType_eq_size hW hn hX'.2] at hmap
  let F := value (inverse (orderTypeMap Mem X))
  have he : image F m = finiteSupportPrefix X m := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      refine mem_finiteSupportPrefix.mpr
        ⟨function_value_mem hmap.inverse.1.1 (hmn i hi), ?_⟩
      change value (orderTypeMap Mem X) (value (inverse (orderTypeMap Mem X)) i) ∈ˢ m
      rw [bijection_value_inverse hmap.1 (hmn i hi)]
      exact hi
    · intro hx
      obtain ⟨hxX, hxlabel⟩ := mem_finiteSupportPrefix.mp hx
      exact mem_image.mpr ⟨value (orderTypeMap Mem X) x, hxlabel,
        (bijection_inverse_value hmap.1 hxX).symm⟩
  have hs := hasSize_image_injective (EquinumerousSets.refl m)
    (F := F) (fun x hx y hy hxy =>
      bijection_value_injective hmap.inverse.1 (hmn x hx) (hmn y hy) hxy)
  exact he ▸ hs

/-- **Source:** Jech, Chapter 9, the prefix coloring used in arity monotonicity, p.109.
**Statement:** The first m points of an n-element configuration form a valid m-element configuration in the same ordinal carrier.
**Proof:** Combine the exact prefix size with its separated-subset inclusion.
**Formalization:** This is the domain check needed before evaluating an m-arity coloring. -/
theorem finiteSupportPrefix_mem_subsetsOfSize {A X m n : V} (hA : IsOrdinal A)
    (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V)) (hmn : m ⊆ˢ n)
    (hX : X ∈ˢ subsetsOfSize A n) : finiteSupportPrefix X m ∈ˢ subsetsOfSize A m :=
  mem_subsetsOfSize.mpr ⟨Subset.trans sep_subset (mem_subsetsOfSize.mp hX).1,
    finiteSupportPrefix_hasSize hA hm hn hmn hX⟩

/-- **Source:** Jech, Chapter 9, infinite-target thinning in the arity-monotonicity argument.
**Statement:** An ordinal subset equinumerous with an infinite cardinal contains an equinumerous nonempty subset with no greatest point.
**Proof:** Take the increasing cardinal-length embedding supplied by its well-order and use its actual image; every index has a successor below the infinite cardinal.
**Formalization:** The image's cardinality is witnessed by an internal injection graph and its proved range bijection. -/
theorem infinite_cardinal_suborder_noMaximum {A H k : V} (hA : IsOrdinal A)
    (hH : H ⊆ˢ A) (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k)
    (hequi : EquinumerousSets H k) :
    ∃ K, K ⊆ˢ H ∧ EquinumerousSets K k ∧ (∃ x, x ∈ˢ K) ∧
      ∀ x, x ∈ˢ K → ∃ y, y ∈ˢ K ∧ x ∈ˢ y := by
  obtain ⟨e, he⟩ := wellOrder_cardinal_embedding (hA.wellOrder.mono hH) hk hequi
  have hinj : ∀ x y, x ∈ˢ k → y ∈ˢ k → value e x = value e y → x = y := by
    intro x y hx hy hxy
    rcases (hk.ordinal.mem hx).trichotomy (hk.ordinal.mem hy) with h | h | h
    · have hlt := he.2 x hx y hy h
      rw [hxy] at hlt
      exact ((hA.mem (hH _ (function_value_mem he.1 hy))).not_mem_self hlt).elim
    · exact h
    · have hlt := he.2 y hy x hx h
      rw [hxy] at hlt
      exact ((hA.mem (hH _ (function_value_mem he.1 hy))).not_mem_self hlt).elim
  have hg := graph_isInjectionFrom (fun x hx => function_value_mem he.1 hx) hinj
  have hbij := hg.toRange
  rw [ran_graph_eq_image] at hbij
  have hlim := infinite_cardinal_isLimit hk
    ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hω)
  refine ⟨image (value e) k, ?_, (show EquinumerousSets k (image (value e) k) from
    ⟨graph k (value e), hbij⟩).symm,
    ⟨value e empty, mem_image.mpr ⟨empty, hω empty empty_mem_omega, rfl⟩⟩, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact function_value_mem he.1 hi
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact ⟨value e (vsucc i), mem_image.mpr ⟨vsucc i, hlim.succ_mem hi, rfl⟩,
      he.2 i hi (vsucc i) (hlim.succ_mem hi) (self_mem_vsucc i)⟩

/-- **Source:** Jech, Chapter 9, arity monotonicity following equation (9.3), p.109.
**Statement:** For an infinite cardinal target, an arrow relation on an ordinal source remains true when its natural arity is decreased.
**Proof:** Color each larger configuration by its initial smaller prefix, retain a homogeneous cardinal-length suborder with no maximum, and extend every smaller configuration by higher points while preserving that prefix.
**Formalization:** The lifted graph, exact finite-prefix sizes, full-sized retained carrier, and both padding witnesses are internal; no additional Choice is required. -/
theorem PartitionRelation.mono_arity {A k m n I : V}
    (h : PartitionRelation A k n I) (hA : IsOrdinal A) (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hm : m ∈ˢ (omega : V)) (hn : n ∈ˢ (omega : V))
    (hmn : m ⊆ˢ n) : PartitionRelation A k m I := by
  intro f hf
  let g := graph (subsetsOfSize A n) (fun X => value f (finiteSupportPrefix X m))
  have hg : IsColoring g A n I := graph_isFunctionFrom (fun X hX =>
    function_value_mem hf (finiteSupportPrefix_mem_subsetsOfSize hA hm hn hmn hX))
  obtain ⟨H, hHA, hHsize, hhom⟩ := h g hg
  obtain ⟨K, hKH, hKsize, hne, hnext⟩ :=
    infinite_cardinal_suborder_noMaximum hA hHA hk hω hHsize
  have hKA : K ⊆ˢ A := Subset.trans hKH hHA
  refine ⟨K, hKA, hKsize, ?_⟩
  intro X hX Y hY
  have hX' := mem_subsetsOfSize.mp hX
  have hY' := mem_subsetsOfSize.mp hY
  obtain ⟨D, hDK, hDn, _, hDX⟩ := finiteSupport_extension_prefix hA hKA hne hnext
    hX'.1 hm hX'.2 hn hmn
  obtain ⟨E, hEK, hEn, _, hEY⟩ := finiteSupport_extension_prefix hA hKA hne hnext
    hY'.1 hm hY'.2 hn hmn
  have hDH : D ∈ˢ subsetsOfSize H n :=
    mem_subsetsOfSize.mpr ⟨Subset.trans hDK hKH, hDn⟩
  have hEH : E ∈ˢ subsetsOfSize H n :=
    mem_subsetsOfSize.mpr ⟨Subset.trans hEK hKH, hEn⟩
  have hv := hhom D hDH E hEH
  change value (graph (subsetsOfSize A n) _) D = value (graph (subsetsOfSize A n) _) E at hv
  rwa [value_graph_on _ _ (subsetsOfSize_mono hHA D hDH),
    value_graph_on _ _ (subsetsOfSize_mono hHA E hEH), hDX, hEY] at hv

end Jech.Chapter09
