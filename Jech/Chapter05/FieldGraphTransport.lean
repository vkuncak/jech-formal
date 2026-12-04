import Jech.Chapter02.BoundedGraphs
import Jech.Chapter05.FieldGraphEmbeddings

/-!
# Relabeling a field by an internal bijection

To relabel a field, send its zero and one to their new names. To apply
one of its operations, read the old names of the arguments using the
inverse graph, perform the operation there, and send the result back.
Each resulting graph is separated from a product of the new carrier.

The original bijection becomes an isomorphism of the two field codes.
No choice of a typed representative of either field is needed.
-/

namespace Jech.Chapter05.FieldGraph

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private noncomputable def renameUnary (f g x : V) : V :=
  value f (value g (value (inverse f) x))

private noncomputable def renameBinary (f g x y : V) : V :=
  value f (value g (kpair (value (inverse f) x) (value (inverse f) y)))

private noncomputable def renamedUnaryGraph (A f g : V) : V :=
  boundedGraph A A (renameUnary f g)

private noncomputable def renamedBinaryGraph (A f g : V) : V :=
  boundedGraph (prod A A) A (fun p => renameBinary f g (pairFirst p) (pairSecond p))

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Definition:** Relabel the constants and each operation graph of a field onto the given set.
**Rationale:** Apply the original operations to the old names, then relabel the results.
**Formalization:** The inverse of the given internal graph retrieves the old names. -/
noncomputable def transport (F A f : V) : V :=
  encode A (value f (zero F)) (value f (one F))
    (renamedBinaryGraph A f (addGraph F)) (renamedBinaryGraph A f (mulGraph F))
    (renamedUnaryGraph A f (negGraph F)) (renamedUnaryGraph A f (invGraph F))

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** The relabeled code has the given carrier.
**Proof:** Read the carrier coordinate of the transported tuple.
**Formalization:** The field code contains this exact set as a coordinate. -/
@[simp] theorem transport_carrier (F A f : V) : carrier (transport F A f) = A := by
  simp [transport]

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** The relabeled zero is the image of the original zero.
**Proof:** Read the zero coordinate of the transported tuple.
**Formalization:** The image point is found by evaluating the graph. -/
@[simp] theorem transport_zero (F A f : V) : zero (transport F A f) = value f (zero F) := by
  simp [transport]

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** The relabeled one is the image of the original one.
**Proof:** Read the one coordinate of the transported tuple.
**Formalization:** The image point is found by evaluating the graph. -/
@[simp] theorem transport_one (F A f : V) : one (transport F A f) = value f (one F) := by
  simp [transport]

private theorem renameUnary_mem {K A f g x : V} (hf : IsBijectionFrom f K A)
    (hg : IsFunctionFrom g K K) (hx : x ∈ˢ A) : renameUnary f g x ∈ˢ A :=
  function_value_mem hf.1 (function_value_mem hg (function_value_mem (inverse_isBijectionFrom hf).1 hx))

private theorem renameBinary_mem {K A f g x y : V} (hf : IsBijectionFrom f K A)
    (hg : IsFunctionFrom g (prod K K) K) (hx : x ∈ˢ A) (hy : y ∈ˢ A) :
    renameBinary f g x y ∈ˢ A :=
  function_value_mem hf.1 (function_value_mem hg (kpair_mem_prod.mpr
    ⟨function_value_mem (inverse_isBijectionFrom hf).1 hx,
      function_value_mem (inverse_isBijectionFrom hf).1 hy⟩))

private theorem renamedUnaryGraph_isFunctionFrom {K A f g : V} (hf : IsBijectionFrom f K A)
    (hg : IsFunctionFrom g K K) : IsFunctionFrom (renamedUnaryGraph A f g) A A :=
  boundedGraph_isFunctionFrom (fun _ => renameUnary_mem hf hg)

private theorem renamedBinaryGraph_isFunctionFrom {K A f g : V} (hf : IsBijectionFrom f K A)
    (hg : IsFunctionFrom g (prod K K) K) :
    IsFunctionFrom (renamedBinaryGraph A f g) (prod A A) A := by
  apply boundedGraph_isFunctionFrom
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
  rw [pairFirst_kpair, pairSecond_kpair]
  exact renameBinary_mem hf hg hx hy

private theorem renamedUnaryGraph_value {K A f g x : V} (hf : IsBijectionFrom f K A)
    (hg : IsFunctionFrom g K K) (hx : x ∈ˢ A) :
    value (renamedUnaryGraph A f g) x = renameUnary f g x :=
  value_boundedGraph hx (renameUnary_mem hf hg hx)

private theorem renamedBinaryGraph_value {K A f g x y : V} (hf : IsBijectionFrom f K A)
    (hg : IsFunctionFrom g (prod K K) K) (hx : x ∈ˢ A) (hy : y ∈ˢ A) :
    value (renamedBinaryGraph A f g) (kpair x y) = renameBinary f g x y := by
  have hmem : renameBinary f g (pairFirst (kpair x y)) (pairSecond (kpair x y)) ∈ˢ A := by
    rw [pairFirst_kpair, pairSecond_kpair]
    exact renameBinary_mem hf hg hx hy
  rw [renamedBinaryGraph, value_boundedGraph (kpair_mem_prod.mpr ⟨hx, hy⟩) hmem,
    pairFirst_kpair, pairSecond_kpair]

private theorem renameUnary_map {K A f g x : V} (hf : IsBijectionFrom f K A)
    (hx : x ∈ˢ K) : renameUnary f g (value f x) = value f (value g x) := by
  rw [renameUnary, bijection_inverse_value hf hx]

private theorem renameBinary_map {K A f g x y : V} (hf : IsBijectionFrom f K A)
    (hx : x ∈ˢ K) (hy : y ∈ˢ K) :
    renameBinary f g (value f x) (value f y) = value f (value g (kpair x y)) := by
  rw [renameBinary, bijection_inverse_value hf hx, bijection_inverse_value hf hy]

private theorem exists_preimage {K A f y : V} (hf : IsBijectionFrom f K A)
    (hy : y ∈ˢ A) : ∃ x, x ∈ˢ K ∧ value f x = y := by
  obtain ⟨x, hx⟩ := mem_ran.mp (hf.2.2.symm ▸ hy)
  exact ⟨x, hf.1.2.1 ▸ mem_dom.mpr ⟨y, hx⟩, value_eq_of_pair hf.1.1 hx⟩

private theorem renamedFieldLaws {F A f : V} (hF : IsFieldGraph F)
    (hf : IsBijectionFrom f (carrier F) A) :
    IsFieldOn A (value f (zero F)) (value f (one F))
      (renameBinary f (addGraph F)) (renameBinary f (mulGraph F))
      (renameUnary f (negGraph F)) (renameUnary f (invGraph F)) where
  zero_mem := function_value_mem hf.1 hF.zero_mem
  one_mem := function_value_mem hf.1 hF.one_mem
  zero_ne_one he := hF.zero_ne_one (bijection_value_injective hf hF.zero_mem hF.one_mem he)
  add_closed := renameBinary_mem hf hF.add_isFunction
  mul_closed := renameBinary_mem hf hF.mul_isFunction
  neg_closed := renameUnary_mem hf hF.neg_isFunction
  inv_closed := renameUnary_mem hf hF.inv_isFunction
  add_comm hxTarget hyTarget := by
    obtain ⟨x, hx, rfl⟩ := exists_preimage hf hxTarget
    obtain ⟨y, hy, rfl⟩ := exists_preimage hf hyTarget
    rw [renameBinary_map hf hx hy, renameBinary_map hf hy hx]
    exact congrArg (value f) (hF.add_comm hx hy)
  add_assoc hxTarget hyTarget hzTarget := by
    obtain ⟨x, hx, rfl⟩ := exists_preimage hf hxTarget
    obtain ⟨y, hy, rfl⟩ := exists_preimage hf hyTarget
    obtain ⟨z, hz, rfl⟩ := exists_preimage hf hzTarget
    rw [renameBinary_map hf hx hy, renameBinary_map hf hy hz]
    change renameBinary f (addGraph F) (value f (add F x y)) (value f z) =
      renameBinary f (addGraph F) (value f x) (value f (add F y z))
    rw [renameBinary_map hf (hF.add_closed hx hy) hz, renameBinary_map hf hx (hF.add_closed hy hz)]
    exact congrArg (value f) (hF.add_assoc hx hy hz)
  add_zero hxTarget := by
    obtain ⟨x, hx, rfl⟩ := exists_preimage hf hxTarget
    rw [renameBinary_map hf hx hF.zero_mem]
    exact congrArg (value f) (hF.add_zero hx)
  zero_add hxTarget := by
    obtain ⟨x, hx, rfl⟩ := exists_preimage hf hxTarget
    rw [renameBinary_map hf hF.zero_mem hx]
    exact congrArg (value f) (hF.zero_add hx)
  add_neg hxTarget := by
    obtain ⟨x, hx, rfl⟩ := exists_preimage hf hxTarget
    rw [renameUnary_map hf hx]
    change renameBinary f (addGraph F) (value f x) (value f (neg F x)) = _
    rw [renameBinary_map hf hx (hF.neg_closed hx)]
    exact congrArg (value f) (hF.add_neg hx)
  mul_comm hxTarget hyTarget := by
    obtain ⟨x, hx, rfl⟩ := exists_preimage hf hxTarget
    obtain ⟨y, hy, rfl⟩ := exists_preimage hf hyTarget
    rw [renameBinary_map hf hx hy, renameBinary_map hf hy hx]
    exact congrArg (value f) (hF.mul_comm hx hy)
  mul_assoc hxTarget hyTarget hzTarget := by
    obtain ⟨x, hx, rfl⟩ := exists_preimage hf hxTarget
    obtain ⟨y, hy, rfl⟩ := exists_preimage hf hyTarget
    obtain ⟨z, hz, rfl⟩ := exists_preimage hf hzTarget
    rw [renameBinary_map hf hx hy, renameBinary_map hf hy hz]
    change renameBinary f (mulGraph F) (value f (mul F x y)) (value f z) =
      renameBinary f (mulGraph F) (value f x) (value f (mul F y z))
    rw [renameBinary_map hf (hF.mul_closed hx hy) hz, renameBinary_map hf hx (hF.mul_closed hy hz)]
    exact congrArg (value f) (hF.mul_assoc hx hy hz)
  mul_one hxTarget := by
    obtain ⟨x, hx, rfl⟩ := exists_preimage hf hxTarget
    rw [renameBinary_map hf hx hF.one_mem]
    exact congrArg (value f) (hF.mul_one hx)
  one_mul hxTarget := by
    obtain ⟨x, hx, rfl⟩ := exists_preimage hf hxTarget
    rw [renameBinary_map hf hF.one_mem hx]
    exact congrArg (value f) (hF.one_mul hx)
  mul_zero hxTarget := by
    obtain ⟨x, hx, rfl⟩ := exists_preimage hf hxTarget
    rw [renameBinary_map hf hx hF.zero_mem]
    exact congrArg (value f) (hF.mul_zero hx)
  zero_mul hxTarget := by
    obtain ⟨x, hx, rfl⟩ := exists_preimage hf hxTarget
    rw [renameBinary_map hf hF.zero_mem hx]
    exact congrArg (value f) (hF.zero_mul hx)
  mul_add hxTarget hyTarget hzTarget := by
    obtain ⟨x, hx, rfl⟩ := exists_preimage hf hxTarget
    obtain ⟨y, hy, rfl⟩ := exists_preimage hf hyTarget
    obtain ⟨z, hz, rfl⟩ := exists_preimage hf hzTarget
    rw [renameBinary_map hf hy hz, renameBinary_map hf hx hy, renameBinary_map hf hx hz]
    change renameBinary f (mulGraph F) (value f x) (value f (add F y z)) =
      renameBinary f (addGraph F) (value f (mul F x y)) (value f (mul F x z))
    rw [renameBinary_map hf hx (hF.add_closed hy hz),
      renameBinary_map hf (hF.mul_closed hx hy) (hF.mul_closed hx hz)]
    exact congrArg (value f) (hF.mul_add hx hy hz)
  add_mul hxTarget hyTarget hzTarget := by
    obtain ⟨x, hx, rfl⟩ := exists_preimage hf hxTarget
    obtain ⟨y, hy, rfl⟩ := exists_preimage hf hyTarget
    obtain ⟨z, hz, rfl⟩ := exists_preimage hf hzTarget
    rw [renameBinary_map hf hx hy, renameBinary_map hf hx hz, renameBinary_map hf hy hz]
    change renameBinary f (mulGraph F) (value f (add F x y)) (value f z) =
      renameBinary f (addGraph F) (value f (mul F x z)) (value f (mul F y z))
    rw [renameBinary_map hf (hF.add_closed hx hy) hz,
      renameBinary_map hf (hF.mul_closed hx hz) (hF.mul_closed hy hz)]
    exact congrArg (value f) (hF.add_mul hx hy hz)
  inv_zero := by
    rw [renameUnary_map hf hF.zero_mem]
    exact congrArg (value f) hF.inv_zero
  mul_inv_cancel hxTarget hn := by
    obtain ⟨x, hx, rfl⟩ := exists_preimage hf hxTarget
    rw [renameUnary_map hf hx]
    change renameBinary f (mulGraph F) (value f x) (value f (inv F x)) = _
    rw [renameBinary_map hf hx (hF.inv_closed hx)]
    exact congrArg (value f) (hF.mul_inv_cancel hx (fun he => hn (congrArg (value f) he)))

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** Relabeling a valid field code through an internal bijection gives a valid field code.
**Proof:** The new operation graphs are total, and every new point is the name of an old point.
Transfer the field laws along the bijection.
**Formalization:** The proof concerns only the supplied graph and bounded sets of pairs. -/
theorem transport_isFieldGraph {F A f : V} (hF : IsFieldGraph F)
    (hf : IsBijectionFrom f (carrier F) A) : IsFieldGraph (transport F A f) := by
  have ha := renamedBinaryGraph_isFunctionFrom hf hF.add_isFunction
  have hm := renamedBinaryGraph_isFunctionFrom hf hF.mul_isFunction
  have hn := renamedUnaryGraph_isFunctionFrom hf hF.neg_isFunction
  have hi := renamedUnaryGraph_isFunctionFrom hf hF.inv_isFunction
  apply isFieldGraph_encode ?_ ha hm hn hi
  have heq (g x y : V) (hg : IsFunctionFrom g (prod (carrier F) (carrier F)) (carrier F))
      (hx : x ∈ˢ A) (hy : y ∈ˢ A) :
      value (renamedBinaryGraph A f g) (kpair x y) = renameBinary f g x y :=
    renamedBinaryGraph_value hf hg hx hy
  -- Transport the equations to graph evaluation at carrier members.
  have L := renamedFieldLaws hF hf
  refine {
    zero_mem := L.zero_mem
    one_mem := L.one_mem
    zero_ne_one := L.zero_ne_one
    add_closed := fun hx hy => (heq _ _ _ hF.add_isFunction hx hy).symm ▸ L.add_closed hx hy
    mul_closed := fun hx hy => (heq _ _ _ hF.mul_isFunction hx hy).symm ▸ L.mul_closed hx hy
    neg_closed := fun hx => (renamedUnaryGraph_value hf hF.neg_isFunction hx).symm ▸ L.neg_closed hx
    inv_closed := fun hx => (renamedUnaryGraph_value hf hF.inv_isFunction hx).symm ▸ L.inv_closed hx
    add_comm := ?_, add_assoc := ?_, add_zero := ?_, zero_add := ?_, add_neg := ?_,
    mul_comm := ?_, mul_assoc := ?_, mul_one := ?_, one_mul := ?_,
    mul_zero := ?_, zero_mul := ?_, mul_add := ?_, add_mul := ?_, inv_zero := ?_, mul_inv_cancel := ?_ }
  · intro x y hx hy
    rw [heq _ _ _ hF.add_isFunction hx hy, heq _ _ _ hF.add_isFunction hy hx]
    exact L.add_comm hx hy
  · intro x y z hx hy hz
    rw [heq _ _ _ hF.add_isFunction hx hy, heq _ _ _ hF.add_isFunction hy hz,
      heq _ _ _ hF.add_isFunction (L.add_closed hx hy) hz,
      heq _ _ _ hF.add_isFunction hx (L.add_closed hy hz)]
    exact L.add_assoc hx hy hz
  · intro x hx
    rw [heq _ _ _ hF.add_isFunction hx L.zero_mem]
    exact L.add_zero hx
  · intro x hx
    rw [heq _ _ _ hF.add_isFunction L.zero_mem hx]
    exact L.zero_add hx
  · intro x hx
    rw [renamedUnaryGraph_value hf hF.neg_isFunction hx,
      heq _ _ _ hF.add_isFunction hx (L.neg_closed hx)]
    exact L.add_neg hx
  · intro x y hx hy
    rw [heq _ _ _ hF.mul_isFunction hx hy, heq _ _ _ hF.mul_isFunction hy hx]
    exact L.mul_comm hx hy
  · intro x y z hx hy hz
    rw [heq _ _ _ hF.mul_isFunction hx hy, heq _ _ _ hF.mul_isFunction hy hz,
      heq _ _ _ hF.mul_isFunction (L.mul_closed hx hy) hz,
      heq _ _ _ hF.mul_isFunction hx (L.mul_closed hy hz)]
    exact L.mul_assoc hx hy hz
  · intro x hx
    rw [heq _ _ _ hF.mul_isFunction hx L.one_mem]
    exact L.mul_one hx
  · intro x hx
    rw [heq _ _ _ hF.mul_isFunction L.one_mem hx]
    exact L.one_mul hx
  · intro x hx
    rw [heq _ _ _ hF.mul_isFunction hx L.zero_mem]
    exact L.mul_zero hx
  · intro x hx
    rw [heq _ _ _ hF.mul_isFunction L.zero_mem hx]
    exact L.zero_mul hx
  · intro x y z hx hy hz
    rw [heq _ _ _ hF.add_isFunction hy hz, heq _ _ _ hF.mul_isFunction hx (L.add_closed hy hz),
      heq _ _ _ hF.mul_isFunction hx hy, heq _ _ _ hF.mul_isFunction hx hz,
      heq _ _ _ hF.add_isFunction (L.mul_closed hx hy) (L.mul_closed hx hz)]
    exact L.mul_add hx hy hz
  · intro x y z hx hy hz
    rw [heq _ _ _ hF.add_isFunction hx hy, heq _ _ _ hF.mul_isFunction (L.add_closed hx hy) hz,
      heq _ _ _ hF.mul_isFunction hx hz, heq _ _ _ hF.mul_isFunction hy hz,
      heq _ _ _ hF.add_isFunction (L.mul_closed hx hz) (L.mul_closed hy hz)]
    exact L.add_mul hx hy hz
  · rw [renamedUnaryGraph_value hf hF.inv_isFunction L.zero_mem]
    exact L.inv_zero
  · intro x hx hnz
    rw [renamedUnaryGraph_value hf hF.inv_isFunction hx,
      heq _ _ _ hF.mul_isFunction hx (L.inv_closed hx)]
    exact L.mul_inv_cancel hx hnz

/-- **Source:** Jech, Chapter 5, algebraic-closure application of Zorn, p. 50.
**Statement:** The relabeling bijection becomes a field isomorphism.
**Proof:** At an image point the inverse graph recovers the original argument,
so each transported operation agrees with applying the bijection to its old result.
**Formalization:** The isomorphism is the original internal bijection graph. -/
theorem transport_isomorphism {F A f : V} (hF : IsFieldGraph F)
    (hf : IsBijectionFrom f (carrier F) A) : IsFieldGraphIsomorphism F (transport F A f) f := by
  have hinj : IsInjectionFrom f (carrier F) (carrier (transport F A f)) := by
    rw [transport_carrier]
    exact ⟨hf.1, hf.2.1⟩
  refine ⟨IsFieldGraphEmbedding.of_preserves hF hinj (transport_zero F A f).symm
    (transport_one F A f).symm ?_ ?_ ?_ ?_, ?_⟩
  · intro x y hx hy
    simp only [add, transport, addGraph_encode]
    rw [renamedBinaryGraph_value hf hF.add_isFunction (function_value_mem hf.1 hx)
      (function_value_mem hf.1 hy), renameBinary_map hf hx hy]
  · intro x y hx hy
    simp only [mul, transport, mulGraph_encode]
    rw [renamedBinaryGraph_value hf hF.mul_isFunction (function_value_mem hf.1 hx)
      (function_value_mem hf.1 hy), renameBinary_map hf hx hy]
  · intro x hx
    simp only [neg, transport, negGraph_encode]
    rw [renamedUnaryGraph_value hf hF.neg_isFunction (function_value_mem hf.1 hx), renameUnary_map hf hx]
  · intro x hx
    simp only [inv, transport, invGraph_encode]
    rw [renamedUnaryGraph_value hf hF.inv_isFunction (function_value_mem hf.1 hx), renameUnary_map hf hx]
  · rw [transport_carrier]
    exact hf.2.2

end Jech.Chapter05.FieldGraph
