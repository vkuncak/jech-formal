import Jech.Chapter04.DenseOrders
import Jech.Chapter04.OrderedFieldGraphs

/-!
# Morphisms of internal ordered fields

The same internal graph witnesses the order embedding and preserves each
of the field operations. An isomorphism has the full target as its range.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 OrderedFieldGraph

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, the rational subfield of the reals, pp. 37–39.
**Definition:** An ordered field embedding is an internal order embedding preserving constants and arithmetic.
**Rationale:** The same graph identifies the source field with its ordered image.
**Formalization:** Every operation value is read from the corresponding field code. -/
structure IsOrderedFieldGraphEmbedding (F G f : V) : Prop where
  order : IsOrderEmbeddingFrom (lt F) (lt G) (carrier F) (carrier G) f
  map_zero : value f (zero F) = zero G
  map_one : value f (one F) = one G
  map_add : ∀ {x y}, x ∈ˢ carrier F → y ∈ˢ carrier F → value f (add F x y) = add G (value f x) (value f y)
  map_mul : ∀ {x y}, x ∈ˢ carrier F → y ∈ˢ carrier F → value f (mul F x y) = mul G (value f x) (value f y)
  map_neg : ∀ {x}, x ∈ˢ carrier F → value f (neg F x) = neg G (value f x)
  map_inv : ∀ {x}, x ∈ˢ carrier F → value f (inv F x) = inv G (value f x)

/-- **Source:** Jech, Chapter 4, uniqueness of complete ordered fields, p. 37.
**Definition:** An isomorphism of ordered field codes is an ordered field embedding onto its target carrier.
**Rationale:** Surjectivity makes the order and arithmetic agreements an identification of the two fields.
**Formalization:** The same internal graph gives the order bijection and preserves the encoded operations. -/
structure IsOrderedFieldGraphIsomorphism (F G f : V) : Prop extends IsOrderedFieldGraphEmbedding F G f where
  ran_eq : ran f = carrier G

end Jech.Chapter04
