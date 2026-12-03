import Jech.Chapter09.RamseySparse
import Jech.Chapter07.Pseudointersections

/-!
# Diagonal sequences in a Ramsey ultrafilter

## The diagonal thinning property

**Statement.** If $D$ is Ramsey and
$X_0\supseteq X_1\supseteq\cdots$ are members of $D$, there is an
increasing sequence $a_0<a_1<\cdots$ such that

$$\{a_n:n\in\omega\}\in D,\qquad
  a_0\in X_0,\qquad a_{n+1}\in X_{a_n}\quad(n\in\omega).
  \tag{9.2}$$

We prove a slightly stronger subset statement: there is $H\in D$ with
$H\subseteq X_0$ such that $x<y$ in $H$ implies $y\in X_x$.
This version works even when the original sequence is not decreasing.
Its increasing enumeration supplies the displayed source statement.

<details class="proof" markdown="1">
<summary>Proof</summary>

A Ramsey ultrafilter is a p-point. The sequence pseudointersection
theorem therefore gives $Y\in D$ such that every $Y\setminus X_n$ is
finite. Let $b(n)$ be the least natural bound containing that finite
exception set. Apply the sparse-set result to $b$: there is $Z\in D$
such that $x<y$ in $Z$ implies $b(x)<y$.

Set $H=Z\cap Y\cap X_0$, still a member of $D$. If $x<y$ are in $H$
but $y\notin X_x$, then $y\in Y\setminus X_x\subseteq b(x)$, contrary
to $b(x)<y$. This proves the pairwise diagonal property and also the
first-term requirement through the intersection with $X_0$.

Every infinite subset of $\omega$ has order type exactly $\omega$:
its inherited order type is at most $\omega$, and a smaller type would
give it a finite internal bijection. Invert its canonical order-type
map to obtain the required increasing enumeration. Its range is exactly
$H$, so the range remains in the ultrafilter.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def exceptionBound (Y X : V) : V :=
  ordinalLeast omega (fun b => diff Y X ⊆ˢ b)

private theorem exceptionBound_spec {Y X : V} (hY : Y ⊆ˢ (omega : V))
    (hfin : AlmostSubset Y X) : exceptionBound Y X ∈ˢ (omega : V) ∧
      diff Y X ⊆ˢ exceptionBound Y X := by
  have hsub : diff Y X ⊆ˢ (omega : V) := fun x hx => hY x (mem_diff.mp hx).1
  obtain ⟨b, hb, hbound⟩ := finite_naturals_bounded hfin hsub
  exact (ordinalLeast_spec ordinal_omega _ ⟨b, hb, hbound⟩).imp_right And.left

/-- **Source:** Jech, Chapter 9, diagonal thinning in the proof of (9.2), pp.108–109.
**Statement:** Every sequence of members of a Ramsey ultrafilter has a large subset of its zeroth member such that every later point meets the earlier point's indexed requirement.
**Proof:** Take a large pseudointersection, bound its finite exceptions canonically, and intersect it and the zeroth requirement with a sufficiently sparse large set.
**Formalization:** This stronger result does not require the input sequence to decrease; all sequences, exception sets, and output subsets are internal.
**Axiom note:** Only the supplied Ramsey property and canonical least natural bounds are used; no additional Choice principle is assumed. -/
theorem ramsey_diagonal_subset {D f : V} (hD : IsRamseyUltrafilterOn D omega)
    (hf : IsFunctionFrom f omega D) :
    ∃ H, H ∈ˢ D ∧ H ⊆ˢ value f empty ∧
      ∀ x, x ∈ˢ H → ∀ y, y ∈ˢ H → x ∈ˢ y → y ∈ˢ value f x := by
  obtain ⟨Y, hY, hYalmost⟩ := hD.toIsPPointOn.sequence_pseudointersection hf
  let G : V → V := fun n => exceptionBound Y (value f n)
  have hG (n : V) (hn : n ∈ˢ (omega : V)) :
      G n ∈ˢ (omega : V) ∧ diff Y (value f n) ⊆ˢ G n :=
    exceptionBound_spec (hD.mem_subset hY) (hYalmost n hn)
  obtain ⟨Z, hZ, hsparse⟩ := ramsey_sparse_set hD G (fun n hn => (hG n hn).1)
  let H := inter Z (inter Y (value f empty))
  have hH : H ∈ˢ D := hD.inter_mem hZ (hD.inter_mem hY (function_value_mem hf empty_mem_omega))
  refine ⟨H, hH, fun _ hx => (mem_inter.mp (mem_inter.mp hx).2).2, ?_⟩
  intro x hx y hy hxy
  have hxZ := (mem_inter.mp hx).1
  have hyZ := (mem_inter.mp hy).1
  have hyY := (mem_inter.mp (mem_inter.mp hy).2).1
  have hxω := hD.mem_subset hZ x hxZ
  have hyω := hD.mem_subset hY y hyY
  apply Classical.byContradiction
  intro hbad
  have hyG := (hG x hxω).2 y (mem_diff.mpr ⟨hyY, hbad⟩)
  exact (ordinal_natural hyω).mem_asymm (hsparse x hxZ y hyZ hxy) hyG

/-- **Source:** Jech, Chapter 9, the increasing enumeration used in (9.2), p.108.
**Statement:** The canonical increasing enumeration of an infinite subset of omega is an order isomorphism with exact domain omega and exact range that subset.
**Proof:** Its inherited order type is at most omega; a strictly smaller type would be a finite-size witness, so the type equals omega.
**Formalization:** Uses the same actual inverse order-type graph as the finite increasing-enumeration bridge. -/
theorem increasingEnumeration_infinite {H : V} (hH : H ⊆ˢ (omega : V))
    (hinf : InfiniteSet H) :
    IsOrderIsomorphism Mem Mem omega H (increasingEnumeration H) := by
  have hW := ordinal_omega.wellOrder.mono hH
  have hi := (orderTypeMap_isomorphism hW).inverse
  have ht : orderType Mem H = (omega : V) := by
    apply Classical.byContradiction
    intro hne
    have hm := (orderType_isOrdinal hW).mem_of_subset_of_ne ordinal_omega
      (orderType_subset_ordinal_le ordinal_omega hH) hne
    exact hinf ⟨orderType Mem H, hm, ⟨inverse (orderTypeMap Mem H), hi.1⟩⟩
  rw [ht] at hi
  exact hi

/-- **Source:** Jech, Chapter 9, equation (9.2), p.108.
**Statement:** A sequence of Ramsey-ultrafilter members admits an increasing natural sequence with large range, its first term in the zeroth requirement, and each successor term in the requirement indexed by the previous term.
**Proof:** Increasingly enumerate the large pairwise diagonal subset and use its exact range and the consecutive-index comparison.
**Formalization:** The result is an actual omega-domain function graph; the source's decreasing-sequence case follows immediately from this stronger theorem. -/
theorem ramsey_diagonal_sequence {D f : V} (hD : IsRamseyUltrafilterOn D omega)
    (hf : IsFunctionFrom f omega D) :
    ∃ a, OrderPreserving Mem Mem omega omega a ∧ ran a ∈ˢ D ∧
      value a empty ∈ˢ value f empty ∧
      ∀ n, n ∈ˢ (omega : V) → value a (vsucc n) ∈ˢ value f (value a n) := by
  obtain ⟨H, hH, hH0, hdiag⟩ := ramsey_diagonal_subset hD hf
  have hinf := (hD.toIsUltrafilterOn.nonprincipal_iff_infinite_members.mp hD.nonprincipal) H hH
  have he := increasingEnumeration_infinite (hD.mem_subset hH) hinf
  refine ⟨increasingEnumeration H,
    ⟨⟨he.1.1.1, he.1.1.2.1, Subset.trans he.1.1.2.2 (hD.mem_subset hH)⟩,
      he.orderPreserving.2⟩, he.1.2.2.symm ▸ hH,
    hH0 _ (function_value_mem he.1.1 empty_mem_omega), ?_⟩
  intro n hn
  exact hdiag _ (function_value_mem he.1.1 hn) _
    (function_value_mem he.1.1 (vsucc_mem_omega hn))
    (he.orderPreserving.2 n hn (vsucc n) (vsucc_mem_omega hn) (self_mem_vsucc n))

end Jech.Chapter09
