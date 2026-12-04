import Jech.Chapter04.Rationals

/-!
# Ordered fields as sets

One set records the carrier, constants, four operation graphs, and strict
order relation. Field operations are evaluated on their graph domains, and
an inequality is an ordered pair in the strict order relation. The bridge
from operations on a carrier proves that these presentations agree.
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

namespace OrderedFieldGraph

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Definition:** Encode a carrier, its constants and operation graphs, and its strict order relation.
**Rationale:** One internal set records all the data of the ordered field.
**Formalization:** The last coordinate of the outer pair is the strict order relation. -/
noncomputable def encode (K z o a m n i r : V) : V :=
  kpair (kpair K (kpair z (kpair o (kpair a (kpair m (kpair n i)))))) r

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Definition:** The carrier coordinate of an ordered field code.
**Rationale:** It bounds the operation and relation domains.
**Formalization:** This is the leading coordinate of the operation tuple. -/
noncomputable def carrier (F : V) : V := pairFirst (pairFirst F)

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Definition:** The zero coordinate of an ordered field code.
**Rationale:** It specifies the additive identity.
**Formalization:** The constant is an internal carrier member for a valid code. -/
noncomputable def zero (F : V) : V := pairFirst (pairSecond (pairFirst F))

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Definition:** The unit coordinate of an ordered field code.
**Rationale:** It specifies the multiplicative identity.
**Formalization:** The constant is an internal carrier member for a valid code. -/
noncomputable def one (F : V) : V := pairFirst (pairSecond (pairSecond (pairFirst F)))

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Definition:** The addition graph of an ordered field code.
**Rationale:** Its values give sums of carrier members.
**Formalization:** The domain is the internal carrier square for a valid code. -/
noncomputable def addGraph (F : V) : V := pairFirst (pairSecond (pairSecond (pairSecond (pairFirst F))))

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Definition:** The multiplication graph of an ordered field code.
**Rationale:** Its values give products of carrier members.
**Formalization:** The domain is the internal carrier square for a valid code. -/
noncomputable def mulGraph (F : V) : V :=
  pairFirst (pairSecond (pairSecond (pairSecond (pairSecond (pairFirst F)))))

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Definition:** The negation graph of an ordered field code.
**Rationale:** Its values give the additive inverses.
**Formalization:** Its domain is the internal carrier for a valid code. -/
noncomputable def negGraph (F : V) : V :=
  pairFirst (pairSecond (pairSecond (pairSecond (pairSecond (pairSecond (pairFirst F))))))

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Definition:** The reciprocal graph of an ordered field code.
**Rationale:** Its values give the multiplicative inverses at nonzero inputs.
**Formalization:** It is defined on the whole carrier and sends zero to zero. -/
noncomputable def invGraph (F : V) : V :=
  pairSecond (pairSecond (pairSecond (pairSecond (pairSecond (pairSecond (pairFirst F))))))

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Definition:** The strict order graph of an ordered field code.
**Rationale:** It determines comparisons of carrier members.
**Formalization:** This is the second projection of the outer pair. -/
noncomputable def orderGraph (F : V) : V := pairSecond F

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Definition:** Add by evaluating the addition graph on the ordered pair of inputs.
**Rationale:** This reads the internal sum.
**Formalization:** Validity supplies a graph pair for every in-domain argument. -/
noncomputable def add (F x y : V) : V := value (addGraph F) (kpair x y)

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Definition:** Multiply by evaluating the multiplication graph on the ordered pair of inputs.
**Rationale:** This reads the internal product.
**Formalization:** Validity supplies a graph pair for every in-domain argument. -/
noncomputable def mul (F x y : V) : V := value (mulGraph F) (kpair x y)

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Definition:** Negate by evaluating the negation graph at the input.
**Rationale:** This reads the internal additive inverse.
**Formalization:** The input and output belong to the same carrier. -/
noncomputable def neg (F x : V) : V := value (negGraph F) x

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Definition:** Take a reciprocal by evaluating the reciprocal graph at the input.
**Rationale:** This reads the internal multiplicative inverse for nonzero inputs.
**Formalization:** The operation has the same domain as negation. -/
noncomputable def inv (F x : V) : V := value (invGraph F) x

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Definition:** Strict comparison holds when the ordered pair belongs to the order relation.
**Rationale:** Comparison reads the actual set-coded order on the carrier.
**Formalization:** The order graph is a relation, so one input may have several successors. -/
def lt (F x y : V) : Prop := RelationHolds (orderGraph F) x y

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Statement:** Reading the carrier of an encoded tuple recovers the indicated set.
**Proof:** Evaluate the pair projections.
**Formalization:** The equality is on the original internal carrier. -/
@[simp] theorem carrier_encode (K z o a m n i r : V) : carrier (encode K z o a m n i r) = K := by
  simp [carrier, encode, pairFirst_kpair]

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Statement:** Reading zero of an encoded tuple recovers the indicated constant.
**Proof:** Evaluate the pair projections.
**Formalization:** The equality is on internal sets. -/
@[simp] theorem zero_encode (K z o a m n i r : V) : zero (encode K z o a m n i r) = z := by
  simp [zero, encode, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Statement:** Reading one of an encoded tuple recovers the indicated constant.
**Proof:** Evaluate the pair projections.
**Formalization:** The equality is on internal sets. -/
@[simp] theorem one_encode (K z o a m n i r : V) : one (encode K z o a m n i r) = o := by
  simp [one, encode, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Statement:** Reading addition of an encoded tuple recovers the indicated graph.
**Proof:** Evaluate the pair projections.
**Formalization:** The equality is of the entire graph. -/
@[simp] theorem addGraph_encode (K z o a m n i r : V) : addGraph (encode K z o a m n i r) = a := by
  simp [addGraph, encode, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Statement:** Reading multiplication of an encoded tuple recovers the indicated graph.
**Proof:** Evaluate the pair projections.
**Formalization:** The equality is of the entire graph. -/
@[simp] theorem mulGraph_encode (K z o a m n i r : V) : mulGraph (encode K z o a m n i r) = m := by
  simp [mulGraph, encode, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Statement:** Reading negation of an encoded tuple recovers the indicated graph.
**Proof:** Evaluate the pair projections.
**Formalization:** The equality is of the entire graph. -/
@[simp] theorem negGraph_encode (K z o a m n i r : V) : negGraph (encode K z o a m n i r) = n := by
  simp [negGraph, encode, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Statement:** Reading reciprocal of an encoded tuple recovers the indicated graph.
**Proof:** Evaluate the pair projections.
**Formalization:** The equality is of the entire graph. -/
@[simp] theorem invGraph_encode (K z o a m n i r : V) : invGraph (encode K z o a m n i r) = i := by
  simp [invGraph, encode, pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Statement:** Reading order of an encoded tuple recovers the indicated relation.
**Proof:** Use the second pair projection.
**Formalization:** The equality is of the entire strict order relation. -/
@[simp] theorem orderGraph_encode (K z o a m n i r : V) : orderGraph (encode K z o a m n i r) = r := by
  simp [orderGraph, encode, pairSecond_kpair]

end OrderedFieldGraph

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Definition:** A valid code is exactly its encoded tuple, with total operation graphs,
a bounded strict order relation, and the ordered-field laws on their values.
**Rationale:** The code can be used without choosing any other operations or an order predicate.
**Formalization:** The structure contains only proofs about the given internal set. -/
structure IsOrderedFieldGraph (F : V) : Prop extends
    IsOrderedFieldOn (OrderedFieldGraph.lt F) (OrderedFieldGraph.carrier F)
      (OrderedFieldGraph.zero F) (OrderedFieldGraph.one F) (OrderedFieldGraph.add F)
      (OrderedFieldGraph.mul F) (OrderedFieldGraph.neg F) (OrderedFieldGraph.inv F) where
  exactCode : OrderedFieldGraph.encode (OrderedFieldGraph.carrier F) (OrderedFieldGraph.zero F)
    (OrderedFieldGraph.one F) (OrderedFieldGraph.addGraph F) (OrderedFieldGraph.mulGraph F)
    (OrderedFieldGraph.negGraph F) (OrderedFieldGraph.invGraph F) (OrderedFieldGraph.orderGraph F) = F
  add_isFunction : IsFunctionFrom (OrderedFieldGraph.addGraph F)
    (prod (OrderedFieldGraph.carrier F) (OrderedFieldGraph.carrier F)) (OrderedFieldGraph.carrier F)
  mul_isFunction : IsFunctionFrom (OrderedFieldGraph.mulGraph F)
    (prod (OrderedFieldGraph.carrier F) (OrderedFieldGraph.carrier F)) (OrderedFieldGraph.carrier F)
  neg_isFunction : IsFunctionFrom (OrderedFieldGraph.negGraph F) (OrderedFieldGraph.carrier F)
    (OrderedFieldGraph.carrier F)
  inv_isFunction : IsFunctionFrom (OrderedFieldGraph.invGraph F) (OrderedFieldGraph.carrier F)
    (OrderedFieldGraph.carrier F)
  order_isRelation : IsRelationOn (OrderedFieldGraph.orderGraph F) (OrderedFieldGraph.carrier F)

namespace OrderedFieldGraph

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Statement:** Total operation graphs and a bounded relation with the ordered-field laws form a valid code.
**Proof:** Read each coordinate of the encoded tuple.
**Formalization:** The supplied graph and relation sets are the exact encoded coordinates. -/
theorem isOrderedFieldGraph_encode {K z o a m n i r : V}
    (ha : IsFunctionFrom a (prod K K) K) (hm : IsFunctionFrom m (prod K K) K)
    (hn : IsFunctionFrom n K K) (hi : IsFunctionFrom i K K) (hr : IsRelationOn r K)
    (h : IsOrderedFieldOn (RelationHolds r) K z o (fun x y => value a (kpair x y))
      (fun x y => value m (kpair x y)) (value n) (value i)) :
    IsOrderedFieldGraph (encode K z o a m n i r) where
  exactCode := by simp
  add_isFunction := by simpa using ha
  mul_isFunction := by simpa using hm
  neg_isFunction := by simpa using hn
  inv_isFunction := by simpa using hi
  order_isRelation := by simpa using hr
  toIsOrderedFieldOn := by
    change IsOrderedFieldOn (fun x y => lt (encode K z o a m n i r) x y)
      (carrier _) (zero _) (one _) (fun x y => add (encode K z o a m n i r) x y)
      (fun x y => mul (encode K z o a m n i r) x y)
      (fun x => neg (encode K z o a m n i r) x) (fun x => inv (encode K z o a m n i r) x)
    simpa [lt, add, mul, neg, inv] using h

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Definition:** Encode existing ordered-field operations on their exact domains.
**Rationale:** This supplies a code presenting the original operation values and order.
**Formalization:** The operation graphs are bounded to the carrier and its square.
The order graph is formed by Separation from that square. -/
noncomputable def ofOperations (K z o : V) (a m : V → V → V) (n i : V → V)
    (r : V → V → Prop) : V :=
  encode K z o (graph (prod K K) (fun p => a (pairFirst p) (pairSecond p)))
    (graph (prod K K) (fun p => m (pairFirst p) (pairSecond p)))
    (graph K n) (graph K i) (relationGraph r K)

section Operations

variable {K z o x y : V} {a m : V → V → V} {n i : V → V} {r : V → V → Prop}
local notation "F" => ofOperations K z o a m n i r

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Statement:** Coded addition agrees with the original addition on carrier members.
**Proof:** Evaluate the graph at their pair and read both coordinates.
**Formalization:** The domain witness is membership in the carrier square. -/
theorem add_ofOperations (hx : x ∈ˢ K) (hy : y ∈ˢ K) : add F x y = a x y := by
  simp only [ofOperations, add, addGraph_encode, value_graph_on _ _ (kpair_mem_prod.mpr ⟨hx, hy⟩),
    pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Statement:** Coded multiplication agrees with the original multiplication on carrier members.
**Proof:** Evaluate the graph at their pair and read both coordinates.
**Formalization:** The domain witness is membership in the carrier square. -/
theorem mul_ofOperations (hx : x ∈ˢ K) (hy : y ∈ˢ K) : mul F x y = m x y := by
  simp only [ofOperations, mul, mulGraph_encode, value_graph_on _ _ (kpair_mem_prod.mpr ⟨hx, hy⟩),
    pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Statement:** Coded negation agrees with the original negation on the carrier.
**Proof:** Evaluate the graph at a carrier member.
**Formalization:** Both outputs are internal sets. -/
theorem neg_ofOperations (hx : x ∈ˢ K) : neg F x = n x := by
  simp only [ofOperations, neg, negGraph_encode, value_graph_on _ _ hx]

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Statement:** Coded reciprocal agrees with the original reciprocal on the carrier.
**Proof:** Evaluate the graph at a carrier member.
**Formalization:** Both outputs are internal sets. -/
theorem inv_ofOperations (hx : x ∈ˢ K) : inv F x = i x := by
  simp only [ofOperations, inv, invGraph_encode, value_graph_on _ _ hx]

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Statement:** Coded strict comparison is precisely the original comparison within the carrier.
**Proof:** Apply the membership characterization of the bounded relation graph.
**Formalization:** The characterization also accounts for inputs outside the carrier. -/
theorem lt_ofOperations : lt F x y ↔ x ∈ˢ K ∧ y ∈ˢ K ∧ r x y := by
  simpa only [ofOperations, lt, orderGraph_encode] using
    (relationHolds_graph (r := r) (A := K) (x := x) (y := y))

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Statement:** An ordered field with operations on an internal set gives a valid graph code.
**Proof:** Closure gives the graph codomains, and the value and order equations
transfer each ordered-field law.
**Formalization:** This proof concerns the one set formed by `ofOperations`. -/
theorem isOrderedFieldGraph_ofOperations (h : IsOrderedFieldOn r K z o a m n i) :
    IsOrderedFieldGraph F := by
  have ha {b c : V} (hb : b ∈ˢ K) (hc : c ∈ˢ K) : add F b c = a b c := add_ofOperations hb hc
  have hm {b c : V} (hb : b ∈ˢ K) (hc : c ∈ˢ K) : mul F b c = m b c := mul_ofOperations hb hc
  have hn {b : V} (hb : b ∈ˢ K) : neg F b = n b := neg_ofOperations hb
  have hi {b : V} (hb : b ∈ˢ K) : inv F b = i b := inv_ofOperations hb
  have hr {b c : V} (hb : b ∈ˢ K) (hc : c ∈ˢ K) : lt F b c ↔ r b c :=
    lt_ofOperations.trans (and_iff_right_of_imp (fun _ => hb) |>.trans
      (and_iff_right_of_imp (fun _ => hc)))
  have hl : IsOrderedFieldOn (fun x y => lt F x y) K z o (fun x y => add F x y)
      (fun x y => mul F x y) (fun x => neg F x) (fun x => inv F x) := {
    irrefl hb := fun hbb => h.irrefl hb ((hr hb hb).mp hbb)
    trans hb hc hd hbc hcd := (hr hb hd).mpr (h.trans hb hc hd ((hr hb hc).mp hbc) ((hr hc hd).mp hcd))
    trichotomy hb hc := (h.trichotomy hb hc).imp (hr hb hc).mpr
      (Or.imp id (hr hc hb).mpr)
    zero_mem := h.zero_mem
    one_mem := h.one_mem
    add_closed hb hc := ha hb hc ▸ h.add_closed hb hc
    mul_closed hb hc := hm hb hc ▸ h.mul_closed hb hc
    neg_closed hb := hn hb ▸ h.neg_closed hb
    inv_closed hb := hi hb ▸ h.inv_closed hb
    add_assoc hb hc hd := by
      rw [ha hb hc, ha hc hd, ha (h.add_closed hb hc) hd, ha hb (h.add_closed hc hd)]
      exact h.add_assoc hb hc hd
    add_comm hb hc := by rw [ha hb hc, ha hc hb, h.add_comm hb hc]
    add_zero hb := by rw [ha hb h.zero_mem, h.add_zero hb]
    neg_add_cancel hb := by rw [hn hb, ha (h.neg_closed hb) hb, h.neg_add_cancel hb]
    mul_assoc hb hc hd := by
      rw [hm hb hc, hm hc hd, hm (h.mul_closed hb hc) hd, hm hb (h.mul_closed hc hd)]
      exact h.mul_assoc hb hc hd
    mul_comm hb hc := by rw [hm hb hc, hm hc hb, h.mul_comm hb hc]
    mul_one hb := by rw [hm hb h.one_mem, h.mul_one hb]
    mul_add hb hc hd := by
      rw [ha hc hd, hm hb (h.add_closed hc hd), hm hb hc, hm hb hd,
        ha (h.mul_closed hb hc) (h.mul_closed hb hd), h.mul_add hb hc hd]
    inv_zero := (hi h.zero_mem).trans h.inv_zero
    mul_inv_cancel hb hb₀ := by rw [hi hb, hm hb (h.inv_closed hb), h.mul_inv_cancel hb hb₀]
    zero_lt_one := (hr h.zero_mem h.one_mem).mpr h.zero_lt_one
    add_lt_add_left hb hc hd hbc := by
      rw [ha hd hb, ha hd hc, hr (h.add_closed hd hb) (h.add_closed hd hc)]
      exact h.add_lt_add_left hb hc hd ((hr hb hc).mp hbc)
    mul_pos hb hc hzb hzc := by
      rw [hm hb hc, hr h.zero_mem (h.mul_closed hb hc)]
      exact h.mul_pos hb hc ((hr h.zero_mem hb).mp hzb) ((hr h.zero_mem hc).mp hzc) }
  apply isOrderedFieldGraph_encode
  · apply graph_isFunctionFrom
    rintro p hp
    obtain ⟨b, hb, c, hc, rfl⟩ := mem_prod.mp hp
    simpa only [pairFirst_kpair, pairSecond_kpair] using h.add_closed hb hc
  · apply graph_isFunctionFrom
    rintro p hp
    obtain ⟨b, hb, c, hc, rfl⟩ := mem_prod.mp hp
    simpa only [pairFirst_kpair, pairSecond_kpair] using h.mul_closed hb hc
  · exact graph_isFunctionFrom (fun _ hb => h.neg_closed hb)
  · exact graph_isFunctionFrom (fun _ hb => h.inv_closed hb)
  · exact relationGraph_isRelationOn r K
  · simpa only [ofOperations, lt, add, mul, neg, inv, addGraph_encode, mulGraph_encode,
      negGraph_encode, invGraph_encode, orderGraph_encode] using hl

end Operations

private theorem graph_recovers_function {D E f : V} (hf : IsFunctionFrom f D E) : graph D (value f) = f := by
  have hdom := dom_graph D (value f)
  apply function_ext (graph_isFunction D (value f)) hf.1 (hdom.trans hf.2.1.symm)
  intro x hx
  exact value_graph_on D (value f) (hdom ▸ hx)

private theorem graph_recovers_binary {K f : V} (hf : IsFunctionFrom f (prod K K) K) :
    graph (prod K K) (fun p => value f (kpair (pairFirst p) (pairSecond p))) = f := by
  let a := fun p : V => value f (kpair (pairFirst p) (pairSecond p))
  have hdom := dom_graph (prod K K) a
  apply function_ext (graph_isFunction _ a) hf.1 (hdom.trans hf.2.1.symm)
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp (hdom ▸ hp)
  rw [value_graph_on _ a (kpair_mem_prod.mpr ⟨hx, hy⟩)]
  simp only [a, pairFirst_kpair, pairSecond_kpair]

private theorem graph_recovers_relation {K r : V} (hr : IsRelationOn r K) :
    relationGraph (RelationHolds r) K = r := by
  apply ext
  intro p
  constructor
  · intro hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp (relationGraph_isRelationOn (RelationHolds r) K p hp)
    exact (relationHolds_graph.mp hp).2.2
  · intro hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp (hr p hp)
    exact relationHolds_graph.mpr ⟨hx, hy, hp⟩

/-- **Source:** Jech, Chapter 4, ordered-field characterization, pp. 37–38.
**Statement:** Reading a valid code's operations and order and encoding them again recovers the same set.
**Proof:** The operation graphs have the prescribed domains and values, and the order
relation is already contained in the carrier square.
**Formalization:** Recovery is exact equality of the entire tuple. -/
theorem ofOperations_recovers {F : V} (hF : IsOrderedFieldGraph F) :
    ofOperations (carrier F) (zero F) (one F) (add F) (mul F) (neg F) (inv F) (lt F) = F := by
  unfold ofOperations add mul neg inv lt
  rw [graph_recovers_binary hF.add_isFunction, graph_recovers_binary hF.mul_isFunction,
    graph_recovers_function hF.neg_isFunction, graph_recovers_function hF.inv_isFunction,
    graph_recovers_relation hF.order_isRelation]
  exact hF.exactCode

end OrderedFieldGraph
end Jech.Chapter04
