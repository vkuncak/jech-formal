import Jech.Chapter03.FiniteCardinals
import Jech.Chapter02.OrderTypes

/-!
# Extending a finite support without changing its beginning

Kueker's one-operation construction encodes both an output index
and a finite support length into the size of a larger finite set.
The larger set must begin with exactly the original support.
Merely adjoining arbitrary extra points would change that beginning.

For a finite subset of an ordinal, its increasing enumeration
is already canonically supplied by the inverse order-type map.
Its first $m$ points are the elements whose order-type labels
are below $m$. If a subset $x$ of an ordinal has no greatest
member, every finite support in $x$ can be extended to any
larger finite size by adjoining points above all previous points.
The original support is then exactly the prescribed initial part.

<details class="proof" markdown="1">
<summary>Finite bounds, extension, and initial-part recovery</summary>

Repeatedly compare two ordinal points to find one later point
above both. Finite induction therefore gives a strict upper
bound in $x$ for every finite subset of $x$. Adjoin such a
point once for each increase in the desired finite size.
Every new point lies above all old ones.

To recover the initial part, if the extension is proper, take
its least point outside the original support. The original
support is exactly the initial segment below this point. Its
finite order type equals its finite cardinality $m$, so the
point's canonical order-type label is $m$. Order preservation
then says that precisely the original support has labels below
$m$. If no points were added, the same conclusion follows from
the whole support's order type being $m$.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 8, first finite coordinates in Theorem 8.28, p.103.
**Definition:** The first m points of a support are those whose canonical membership-order labels belong to m.
**Rationale:** Selects the first m elements without an arbitrary ordering of the support.
**Formalization:** Separation makes an actual subset of the support, with the existing order-type map as its label graph. -/
noncomputable def finiteSupportPrefix (e m : V) : V :=
  sep e (fun x => value (orderTypeMap (fun a b : V => a ∈ˢ b) e) x ∈ˢ m)

/-- **Source:** Jech, Chapter 8, first-support membership, p.103.
**Statement:** Prefix membership is membership in the support together with a canonical order label below m.
**Proof:** Expand Separation.
**Formalization:** No ordering or finite-size assumption is silently inserted into the membership rule. -/
theorem mem_finiteSupportPrefix {e m x : V} : x ∈ˢ finiteSupportPrefix e m ↔
    x ∈ˢ e ∧ value (orderTypeMap (fun a b : V => a ∈ˢ b) e) x ∈ˢ m := mem_sep

/-- **Source:** Jech, Chapter 8, finite support well-definedness in Theorem 8.28, p.103.
**Statement:** A prefix of a finite support is a finite subset of the same ambient set.
**Proof:** It is a subset of the original finite set.
**Formalization:** Applies even when the requested prefix length exceeds the support length. -/
theorem finiteSupportPrefix_mem {A e m : V} (he : e ∈ˢ finiteSubsets A) :
    finiteSupportPrefix e m ∈ˢ finiteSubsets A := by
  have he' := mem_finiteSubsets.mp he
  exact mem_finiteSubsets.mpr ⟨Subset.trans sep_subset he'.1, finiteSet_subset he'.2 sep_subset⟩

/-- **Source:** Jech, Chapter 8, finite order labels in Theorem 8.28, p.103.
**Statement:** A finite well-order has order type equal to its natural counting size.
**Proof:** Its order type is an equinumerous finite ordinal; uniqueness of natural cardinality identifies the two natural ordinals.
**Formalization:** Connects the actual order-type graph with the original internal counting-bijection predicate. -/
theorem finiteSupport_orderType_eq_size {r : V → V → Prop} {e m : V}
    (he : IsWellOrderOn r e) (hm : m ∈ˢ (omega : V)) (hsize : HasSize e m) : orderType r e = m := by
  have ht := orderType_isOrdinal he
  have hiso := orderTypeMap_isomorphism he
  have hcount : EquinumerousSets (orderType r e) m :=
    (show EquinumerousSets e (orderType r e) from ⟨_, hiso.1⟩).symm.trans (show EquinumerousSets m e from hsize).symm
  have hfinite : FiniteSet (orderType r e) := ⟨m, hm, hcount.symm⟩
  exact (naturals_equinumerous_iff_eq ((finite_ordinal_iff_mem_omega ht).mp hfinite) hm).mp hcount

private theorem support_le_lt {a b c : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hc : IsOrdinal c) (hab : a ⊆ˢ b) (hbc : b ∈ˢ c) : a ∈ˢ c := by
  rcases (ha.subset_iff hb).mp hab with he | hm
  · exact he.symm ▸ hbc
  · exact hc.transitive _ _ hbc hm

/-- **Source:** Jech, Chapter 8, adding higher finite coordinates in Theorem 8.28, p.103.
**Statement:** In a nonempty ordinal subset with no greatest element, every finite subset has a strict upper bound belonging to the same subset.
**Proof:** Finite induction combines the previous bound and the newly adjoined point, then takes a later point using the no-maximum hypothesis.
**Formalization:** The conclusion bounds all actual members of the finite support. -/
theorem finiteSupport_strict_upper {A X e : V} (hA : IsOrdinal A) (hX : X ⊆ˢ A)
    (hne : ∃ x, x ∈ˢ X) (hnext : ∀ x, x ∈ˢ X → ∃ y, y ∈ˢ X ∧ x ∈ˢ y)
    (he : FiniteSet e) (heX : e ⊆ˢ X) : ∃ y, y ∈ˢ X ∧ ∀ x, x ∈ˢ e → x ∈ˢ y := by
  apply finiteSet_induction
    (fun e => e ⊆ˢ X → ∃ y, y ∈ˢ X ∧ ∀ x, x ∈ˢ e → x ∈ˢ y) ?_ ?_ he heX
  · intro _
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, fun z hz => (not_mem_empty z hz).elim⟩
  · intro d a _ ih hdx
    have hdX : d ⊆ˢ X := fun z hz => hdx z (mem_binUnion.mpr (Or.inl hz))
    have haX := hdx a (mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl)))
    obtain ⟨b, hbX, hdb⟩ := ih hdX
    have hab : ∃ c, c ∈ˢ X ∧ a ∈ˢ c ∧ b ∈ˢ c := by
      rcases (hA.mem (hX a haX)).subset_total (hA.mem (hX b hbX)) with hab | hba
      · obtain ⟨c, hc, hbc⟩ := hnext b hbX
        exact ⟨c, hc, support_le_lt (hA.mem (hX a haX)) (hA.mem (hX b hbX))
          (hA.mem (hX c hc)) hab hbc, hbc⟩
      · obtain ⟨c, hc, hac⟩ := hnext a haX
        exact ⟨c, hc, hac, support_le_lt (hA.mem (hX b hbX)) (hA.mem (hX a haX))
          (hA.mem (hX c hc)) hba hac⟩
    obtain ⟨c, hc, hac, hbc⟩ := hab
    refine ⟨c, hc, ?_⟩
    intro z hz
    rcases mem_binUnion.mp hz with hzd | hza
    · exact (hA.mem (hX c hc)).transitive _ _ hbc (hdb z hzd)
    · exact (mem_sing.mp hza) ▸ hac

/-- **Source:** Jech, Chapter 8, padding finite supports in Theorem 8.28, p.103.
**Statement:** A finite support in a nonempty ordinal subset without a maximum can be extended to any larger natural size, with all new points above all original points.
**Proof:** Induct on the target natural size and adjoin a strict upper bound of the current finite extension.
**Formalization:** Returns an actual finite set, an internal counting bijection, and the separation condition preserving the original beginning. -/
theorem finiteSupport_extend_above {A X e m n : V} (hA : IsOrdinal A) (hX : X ⊆ˢ A)
    (hne : ∃ x, x ∈ˢ X) (hnext : ∀ x, x ∈ˢ X → ∃ y, y ∈ˢ X ∧ x ∈ˢ y)
    (heX : e ⊆ˢ X) (hm : m ∈ˢ (omega : V)) (heSize : HasSize e m)
    (hn : n ∈ˢ (omega : V)) (hmn : m ⊆ˢ n) :
    ∃ d, d ⊆ˢ X ∧ HasSize d n ∧ e ⊆ˢ d ∧
      ∀ x, x ∈ˢ e → ∀ y, y ∈ˢ d → ¬ y ∈ˢ e → x ∈ˢ y := by
  classical
  have hsame : ∀ q, m = q → ∃ d, d ⊆ˢ X ∧ HasSize d q ∧ e ⊆ˢ d ∧
      ∀ x, x ∈ˢ e → ∀ y, y ∈ˢ d → ¬ y ∈ˢ e → x ∈ˢ y := by
    intro q heq
    exact ⟨e, heX, heq ▸ heSize, Subset.refl _, fun _ _ _ hy hny => (hny hy).elim⟩
  have hall : ∀ q, q ∈ˢ (omega : V) → m ⊆ˢ q → ∃ d, d ⊆ˢ X ∧ HasSize d q ∧ e ⊆ˢ d ∧
      ∀ x, x ∈ˢ e → ∀ y, y ∈ˢ d → ¬ y ∈ˢ e → x ∈ˢ y := by
    apply natural_induction
    · intro hm0
      exact hsame empty (Subset.antisymm hm0 (empty_subset _))
    · intro q hq ih hmq
      by_cases heq : m = vsucc q
      · exact hsame _ heq
      have hmp : m ⊆ˢ q := by
        have hmm := (ordinal_natural hm).mem_of_subset_of_ne (ordinal_natural (vsucc_mem_omega hq)) hmq heq
        rcases mem_vsucc.mp hmm with hm0 | he
        · exact (ordinal_natural hq).subset_of_mem hm0
        · exact he.symm ▸ Subset.refl q
      obtain ⟨d, hdX, hdSize, hed, hsep⟩ := ih hmp
      obtain ⟨a, haX, hda⟩ := finiteSupport_strict_upper hA hX hne hnext ⟨q, hq, hdSize⟩ hdX
      have han : ¬ a ∈ˢ d := fun had => (hA.mem (hX a haX)).not_mem_self (hda a had)
      refine ⟨binUnion d (sing a), ?_, hasSize_adjoin hdSize hq han,
        Subset.trans hed (subset_binUnion_left _ _), ?_⟩
      · intro z hz
        rcases mem_binUnion.mp hz with hz | hz
        · exact hdX z hz
        · exact (mem_sing.mp hz) ▸ haX
      · intro x hx y hy hye
        rcases mem_binUnion.mp hy with hyd | hya
        · exact hsep x hx y hyd hye
        · exact (mem_sing.mp hya) ▸ hda x (hed x hx)
  exact hall n hn hmn

/-- **Source:** Jech, Chapter 8, recovery of the original support in Theorem 8.28, p.103.
**Statement:** An m-element subset lying wholly before every added point is exactly the first m points of the enlarged ordinal subset.
**Proof:** If points were added, the least new point has the old support as its initial segment and therefore has canonical label m; otherwise the whole support has order type m.
**Formalization:** Proves exact equality of the canonical prefix carrier with the original finite set. -/
theorem finiteSupportPrefix_eq_of_initial {A e d m : V} (hA : IsOrdinal A) (hd : d ⊆ˢ A)
    (hm : m ∈ˢ (omega : V)) (heSize : HasSize e m) (hed : e ⊆ˢ d)
    (hsep : ∀ x, x ∈ˢ e → ∀ y, y ∈ˢ d → ¬ y ∈ˢ e → x ∈ˢ y) :
    finiteSupportPrefix d m = e := by
  classical
  have hWe := hA.wellOrder.mono (Subset.trans hed hd)
  have hWd := hA.wellOrder.mono hd
  have htype := finiteSupport_orderType_eq_size hWe hm heSize
  have hmap := orderTypeMap_isomorphism hWd
  by_cases heq : e = d
  · subst d
    apply ext
    intro x
    constructor
    · exact fun hx => (mem_finiteSupportPrefix.mp hx).1
    · intro hx
      refine mem_finiteSupportPrefix.mpr ⟨hx, ?_⟩
      have hv := function_value_mem hmap.1.1 hx
      rwa [htype] at hv
  have hnon : ∃ z, z ∈ˢ diff d e := by
    apply Classical.byContradiction
    intro hn
    apply heq
    apply Subset.antisymm hed
    intro z hz
    apply Classical.byContradiction
    intro hze
    exact hn ⟨z, mem_diff.mpr ⟨hz, hze⟩⟩
  obtain ⟨z, hz, hleast⟩ := hA.wellOrder.least (diff d e)
    (Subset.trans sep_subset hd) hnon
  have hz' := mem_diff.mp hz
  have hseg : initialSegment (fun a b : V => a ∈ˢ b) d z = e := by
    apply ext
    intro x
    constructor
    · intro hx
      have hx' := mem_initialSegment.mp hx
      apply Classical.byContradiction
      intro hxe
      rcases hleast x (mem_diff.mpr ⟨hx'.1, hxe⟩) with he | hzx
      · exact (hA.mem (hd z hz'.1)).not_mem_self (he ▸ hx'.2)
      · exact (hA.mem (hd z hz'.1)).not_mem_self
          ((hA.mem (hd z hz'.1)).transitive _ _ hx'.2 hzx)
    · intro hx
      exact mem_initialSegment.mpr ⟨hed x hx, hsep x hx z hz'.1 hz'.2⟩
  have hzlabel : value (orderTypeMap (fun a b : V => a ∈ˢ b) d) z = m := by
    rw [value_orderTypeMap hz'.1, hseg, htype]
  apply ext
  intro x
  constructor
  · intro hx
    have hx' := mem_finiteSupportPrefix.mp hx
    have hiff := hmap.2 x hx'.1 z hz'.1
    rw [hzlabel] at hiff
    exact hseg ▸ mem_initialSegment.mpr ⟨hx'.1, hiff.mpr hx'.2⟩
  · intro hx
    refine mem_finiteSupportPrefix.mpr ⟨hed x hx, ?_⟩
    have h := (hmap.2 x (hed x hx) z hz'.1).mp (hsep x hx z hz'.1 hz'.2)
    rwa [hzlabel] at h

/-- **Source:** Jech, Chapter 8, prescribed-size extension in Theorem 8.28, p.103.
**Statement:** Every finite support in a nonempty ordinal subset without a maximum has an extension of each larger natural size whose canonical prefix is exactly the original support.
**Proof:** Pad by higher points and apply the initial-part recovery theorem.
**Formalization:** Supplies the precise support and arity agreement needed by the one-operation encoding. -/
theorem finiteSupport_extension_prefix {A X e m n : V} (hA : IsOrdinal A) (hX : X ⊆ˢ A)
    (hne : ∃ x, x ∈ˢ X) (hnext : ∀ x, x ∈ˢ X → ∃ y, y ∈ˢ X ∧ x ∈ˢ y)
    (heX : e ⊆ˢ X) (hm : m ∈ˢ (omega : V)) (heSize : HasSize e m)
    (hn : n ∈ˢ (omega : V)) (hmn : m ⊆ˢ n) :
    ∃ d, d ⊆ˢ X ∧ HasSize d n ∧ e ⊆ˢ d ∧ finiteSupportPrefix d m = e := by
  obtain ⟨d, hd, hdSize, hed, hsep⟩ := finiteSupport_extend_above hA hX hne hnext heX hm heSize hn hmn
  exact ⟨d, hd, hdSize, hed, finiteSupportPrefix_eq_of_initial hA (Subset.trans hd hX) hm heSize hed hsep⟩

/-- **Source:** Jech, Chapter 8, preservation of finite initial coordinates in Theorem 8.28, p.103.
**Statement:** If every new point lies after the original support, the canonical order labels of all original points are unchanged.
**Proof:** The original and enlarged initial segments below each original point are equal; evaluate both order-type maps.
**Formalization:** Gives exact equality of the internal label values, not only an order-isomorphism assertion. -/
theorem finiteSupport_orderLabels_agree {A e d : V} (hA : IsOrdinal A) (hd : d ⊆ˢ A)
    (hed : e ⊆ˢ d) (hsep : ∀ x, x ∈ˢ e → ∀ y, y ∈ˢ d → ¬ y ∈ˢ e → x ∈ˢ y)
    {x : V} (hx : x ∈ˢ e) :
    value (orderTypeMap (fun a b : V => a ∈ˢ b) d) x =
      value (orderTypeMap (fun a b : V => a ∈ˢ b) e) x := by
  classical
  have hseg : initialSegment (fun a b : V => a ∈ˢ b) d x =
      initialSegment (fun a b : V => a ∈ˢ b) e x := by
    apply ext
    intro y
    constructor
    · intro hy
      have hy' := mem_initialSegment.mp hy
      refine mem_initialSegment.mpr ⟨?_, hy'.2⟩
      apply Classical.byContradiction
      intro hye
      have hxy := hsep x hx y hy'.1 hye
      exact (hA.mem (hd x (hed x hx))).not_mem_self
        ((hA.mem (hd x (hed x hx))).transitive _ _ hy'.2 hxy)
    · intro hy
      have hy' := mem_initialSegment.mp hy
      exact mem_initialSegment.mpr ⟨hed y hy'.1, hy'.2⟩
  rw [value_orderTypeMap (hed x hx), value_orderTypeMap hx, hseg]

/-- **Source:** Jech, Chapter 8, initial enumeration agreement in Theorem 8.28, p.103.
**Statement:** Restricting the enlarged support's canonical increasing enumeration to the old finite length gives the original enumeration exactly.
**Proof:** Unchanged order labels put each old index in the enlarged order type, and the two inverse evaluation identities recover the same point at every old index.
**Formalization:** Equality is equality of the actual restricted inverse graphs and is reusable for finite-arity arguments. -/
theorem finiteSupport_enumeration_restrict {A e d m : V} (hA : IsOrdinal A) (hd : d ⊆ˢ A)
    (hm : m ∈ˢ (omega : V)) (heSize : HasSize e m) (hed : e ⊆ˢ d)
    (hsep : ∀ x, x ∈ˢ e → ∀ y, y ∈ˢ d → ¬ y ∈ˢ e → x ∈ˢ y) :
    restrict (Jech.Chapter01.inverse (orderTypeMap (fun a b : V => a ∈ˢ b) d)) m =
      Jech.Chapter01.inverse (orderTypeMap (fun a b : V => a ∈ˢ b) e) := by
  have hWe := hA.wellOrder.mono (Subset.trans hed hd)
  have hWd := hA.wellOrder.mono hd
  have htype := finiteSupport_orderType_eq_size hWe hm heSize
  have hme := orderTypeMap_isomorphism hWe
  rw [htype] at hme
  have hmd := orderTypeMap_isomorphism hWd
  have hie := hme.inverse
  have hid := hmd.inverse
  have hlabel : ∀ i, i ∈ˢ m → value (orderTypeMap (fun a b : V => a ∈ˢ b) d)
      (value (Jech.Chapter01.inverse (orderTypeMap (fun a b : V => a ∈ˢ b) e)) i) = i := by
    intro i hi
    rw [finiteSupport_orderLabels_agree hA hd hed hsep (function_value_mem hie.1.1 hi),
      bijection_value_inverse hme.1 hi]
  have hmtype : m ⊆ˢ orderType (fun a b : V => a ∈ˢ b) d := by
    intro i hi
    have hx := function_value_mem hie.1.1 hi
    have hv := function_value_mem hmd.1.1 (hed _ hx)
    rwa [hlabel i hi] at hv
  have hmdom : m ⊆ˢ dom (Jech.Chapter01.inverse (orderTypeMap (fun a b : V => a ∈ˢ b) d)) := by
    intro i hi
    exact hid.1.1.2.1.symm ▸ hmtype i hi
  have hrdom := dom_restrict_eq_of_subset hmdom
  apply function_ext (restrict_isFunction hid.1.1.1 m) hie.1.1.1
  · rw [hrdom, hie.1.1.2.1]
  · intro i hi
    have him : i ∈ˢ m := hrdom ▸ hi
    rw [value_restrict hid.1.1.1 (hmdom i him) him]
    have hx := function_value_mem hie.1.1 him
    have hinv := bijection_inverse_value hmd.1 (hed _ hx)
    rwa [hlabel i him] at hinv

end Jech.Chapter08
