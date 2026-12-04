import Jech.Chapter02.BoundedGraphs
import Jech.Chapter05.FieldGraphs
import Jech.Chapter05.PolynomialGraphShift

/-!
# Normalizing and adding coefficient graphs

Every finite coefficient graph determines a polynomial, including graphs
with trailing zeroes. The successors of the nonzero indices have a union.
This union is the shortest initial domain that contains those indices.
Restricting to it gives the normalized graph.

For addition, pad both input graphs by zero on their common finite domain,
apply the field addition graph at each index, and normalize the resulting
finite graph. Negation uses the same construction on the original domain.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u

variable {V : Type u} [SetTheory V]

attribute [local instance] Classical.propDecidable

private noncomputable def supportCut (z p : V) : V :=
  sep (vsucc (dom p)) (fun d => ∃ i, i ∈ˢ dom p ∧ value p i ≠ z ∧ d = vsucc i)

private noncomputable def supportLength (z p : V) : V := sUnion (supportCut z p)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** Normalize a finite coefficient graph by restricting it to
the union of successors of its nonzero indices.
**Rationale:** The restriction retains precisely the initial segment needed
to represent the same polynomial.
**Formalization:** The bound on the successors is the successor of the old
domain. Separation, Union, and graph restriction give an internal set. -/
noncomputable def polynomialGraphNormalize (z p : V) : V :=
  restrict p (supportLength z p)

private theorem finiteGraph_domain {K p : V} (hp : p ∈ˢ finiteSequences K) :
    dom p ∈ˢ (omega : V) ∧ IsFunctionFrom p (dom p) K := by
  obtain ⟨n, hn, hf⟩ := mem_finiteSequences.mp hp
  rw [hf.2.1]
  exact ⟨hn, hf⟩

private theorem supportLength_le {z p : V} (hp : IsOrdinal (dom p)) :
    supportLength z p ⊆ˢ dom p := by
  apply union_subset_iff.mpr
  intro d hd
  obtain ⟨i, hi, _, rfl⟩ := (mem_sep.mp hd).2
  exact hp.succ_subset_iff.mpr hi

private theorem supportLength_natural {z p : V} (hp : dom p ∈ˢ (omega : V)) :
    supportLength z p ∈ˢ (omega : V) := by
  have ho := ordinal_natural hp
  have hord : IsOrdinal (supportLength z p) :=
    ordinal_union (fun d hd => ho.succ.mem ((mem_sep.mp hd).1))
  rcases (hord.subset_iff ho).mp (supportLength_le ho) with h | h
  · exact h.symm ▸ hp
  · exact omega_transitive (dom p) _ hp h

private theorem mem_supportLength_of_ne_zero {z p i : V} (ho : IsOrdinal (dom p))
    (hi : i ∈ˢ dom p) (hne : value p i ≠ z) : i ∈ˢ supportLength z p := by
  have hle : vsucc i ⊆ˢ dom p := ho.succ_subset_iff.mpr hi
  have hs : vsucc i ∈ˢ vsucc (dom p) := by
    rcases (((ho.mem hi).succ.subset_iff ho).mp hle) with h | h
    · exact mem_vsucc.mpr (Or.inr h)
    · exact mem_vsucc.mpr (Or.inl h)
  exact mem_sUnion.mpr ⟨vsucc i, mem_sep.mpr ⟨hs, ⟨i, hi, hne, rfl⟩⟩, self_mem_vsucc i⟩

private theorem normalize_domain {z p : V} (hp : IsOrdinal (dom p)) :
    dom (polynomialGraphNormalize z p) = supportLength z p := by
  apply ext
  intro i
  rw [polynomialGraphNormalize, mem_dom_restrict]
  exact ⟨And.right, fun hi => ⟨supportLength_le hp i hi, hi⟩⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Normalizing a finite coefficient graph gives a polynomial code.
**Proof:** Its domain is still natural. If that domain is a successor, its
last index arises from a nonzero coefficient of the original graph.
**Formalization:** The normalized graph inherits functionality and range
containment by restriction. -/
theorem polynomialGraphNormalize_isPolynomialCode {K z p : V}
    (hp : p ∈ˢ finiteSequences K) : IsPolynomialCode K z (polynomialGraphNormalize z p) := by
  obtain ⟨hn, hf⟩ := finiteGraph_domain hp
  have ho := ordinal_natural hn
  have hd : dom (polynomialGraphNormalize z p) = supportLength z p := normalize_domain ho
  refine ⟨mem_finiteSequences.mpr ⟨supportLength z p, supportLength_natural hn,
    restrict_isFunction hf.1 _, hd, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨i, hi⟩ := mem_ran.mp ha
    exact hf.2.2 _ (mem_ran.mpr ⟨i, restrict_subset p _ _ hi⟩)
  · intro m hm hlast
    have hlen : supportLength z p = vsucc m := hd.symm.trans hlast
    have hmi : m ∈ˢ supportLength z p := hlen.symm ▸ self_mem_vsucc m
    obtain ⟨a, ha, hma⟩ := mem_sUnion.mp hmi
    obtain ⟨i, hi, hine, rfl⟩ := (mem_sep.mp ha).2
    have hiL := mem_supportLength_of_ne_zero ho hi hine
    have him : i ∈ˢ vsucc m := hlen ▸ hiL
    have he : i = m := by
      rcases mem_vsucc.mp him with h | h
      · rcases mem_vsucc.mp hma with h' | rfl
        · exact ((ho.mem hi).mem_asymm h' h).elim
        · exact ((ordinal_natural hm).not_mem_self h).elim
      · exact h
    subst i
    rw [polynomialGraphNormalize, value_restrict hf.1 hi hmi]
    exact hine

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Normalization preserves every padded coefficient.
**Proof:** Indices retained by the restriction keep their values, and all
discarded coefficients were zero.
**Formalization:** The equation holds also outside the original domain,
where both lookups return the specified zero. -/
theorem polynomialGraphCoefficient_normalize {K z p : V}
    (hp : p ∈ˢ finiteSequences K) (i : V) :
    polynomialGraphCoefficient z (polynomialGraphNormalize z p) i =
      polynomialGraphCoefficient z p i := by
  classical
  obtain ⟨hn, hf⟩ := finiteGraph_domain hp
  have ho := ordinal_natural hn
  have hd : dom (polynomialGraphNormalize z p) = supportLength z p := normalize_domain ho
  unfold polynomialGraphCoefficient
  by_cases hi : i ∈ˢ supportLength z p
  · rw [hd, ite_eq_left hi, ite_eq_left (supportLength_le ho i hi)]
    exact value_restrict hf.1 (supportLength_le ho i hi) hi
  · rw [hd, ite_eq_right hi]
    by_cases hj : i ∈ˢ dom p
    · rw [ite_eq_left hj]
      exact Classical.byContradiction (fun h => hi (mem_supportLength_of_ne_zero ho hj (Ne.symm h)))
    · rw [ite_eq_right hj]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** A polynomial code is unchanged by normalization.
**Proof:** Its coefficients agree with those of its normalization.
**Formalization:** Extensionality is applied on the internal set omega. -/
theorem polynomialGraphNormalize_eq_self {K z p : V} (hp : IsPolynomialCode K z p) :
    polynomialGraphNormalize z p = p :=
  polynomialGraph_ext (polynomialGraphNormalize_isPolynomialCode hp.1) hp
    (fun i _ => polynomialGraphCoefficient_normalize hp.1 i)


private noncomputable def normalizedCoefficients (K z n : V) (a : V → V) : V :=
  polynomialGraphNormalize z (boundedGraph n K a)

private theorem normalizedCoefficients_isPolynomialCode {K z n : V} {a : V → V}
    (hn : n ∈ˢ (omega : V)) (ha : ∀ i, i ∈ˢ n → a i ∈ˢ K) :
    IsPolynomialCode K z (normalizedCoefficients K z n a) :=
  polynomialGraphNormalize_isPolynomialCode
    (mem_finiteSequences.mpr ⟨n, hn, boundedGraph_isFunctionFrom ha⟩)

private theorem polynomialGraphCoefficient_normalizedCoefficients {K z n : V} {a : V → V}
    (hn : n ∈ˢ (omega : V)) (ha : ∀ i, i ∈ˢ n → a i ∈ˢ K) (i : V) :
    polynomialGraphCoefficient z (normalizedCoefficients K z n a) i =
      if i ∈ˢ n then a i else z := by
  classical
  have hf := boundedGraph_isFunctionFrom ha
  rw [normalizedCoefficients, polynomialGraphCoefficient_normalize (mem_finiteSequences.mpr ⟨n, hn, hf⟩),
    polynomialGraphCoefficient, hf.2.1]
  by_cases hi : i ∈ˢ n
  · rw [ite_eq_left hi, ite_eq_left hi]
    exact value_boundedGraph hi (ha i hi)
  · rw [ite_eq_right hi, ite_eq_right hi]

private theorem empty_graph_domain : dom (empty : V) = empty := by
  apply ext
  intro i
  exact ⟨fun hi => by
    obtain ⟨c, hc⟩ := mem_dom.mp hi
    exact (not_mem_empty _ hc).elim, fun hi => (not_mem_empty i hi).elim⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The empty graph is a normalized polynomial code over every carrier.
**Proof:** Its empty domain and range meet the requirements vacuously.
**Formalization:** This is the actual empty set, which has no last coefficient. -/
theorem polynomialGraphZero_isPolynomialCode (K z : V) : IsPolynomialCode K z empty := by
  refine ⟨mem_finiteSequences.mpr ⟨empty, empty_mem_omega,
    ⟨?_, empty_graph_domain, ?_⟩⟩, ?_⟩
  · exact ⟨fun t ht => (not_mem_empty t ht).elim,
      fun _ _ _ h _ => (not_mem_empty _ h).elim⟩
  · intro c hc
    obtain ⟨i, hi⟩ := mem_ran.mp hc
    exact (not_mem_empty (kpair i c) hi).elim
  · intro i _ h
    rw [empty_graph_domain] at h
    exact (vsucc_ne_empty i h.symm).elim

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Each coefficient of the zero polynomial is zero.
**Proof:** Every index lies outside the empty domain.
**Formalization:** The empty graph represents zero and uses padded lookup. -/
theorem polynomialGraphCoefficient_zero (z i : V) :
    polynomialGraphCoefficient z empty i = z := by
  classical
  rw [polynomialGraphCoefficient, empty_graph_domain, ite_eq_right (not_mem_empty i)]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** The constant polynomial puts the given coefficient at zero
and normalizes the resulting graph.
**Rationale:** The coefficient zero yields the canonical empty graph.
**Formalization:** The raw graph is a bounded Separation on the single
index given by the successor of the empty ordinal. -/
noncomputable def polynomialGraphConstant (K z a : V) : V :=
  normalizedCoefficients K z (vsucc empty) (fun _ => a)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** A carrier member gives a constant polynomial code.
**Proof:** Its single stored coefficient belongs to the carrier.
**Formalization:** Normalization keeps the resulting graph in the polynomial carrier. -/
theorem polynomialGraphConstant_isPolynomialCode {K z a : V} (ha : a ∈ˢ K) :
    IsPolynomialCode K z (polynomialGraphConstant K z a) :=
  normalizedCoefficients_isPolynomialCode (vsucc_mem_omega empty_mem_omega) (fun _ _ => ha)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** A constant polynomial has the given coefficient at zero and
has zero coefficients elsewhere.
**Proof:** The raw graph's only allowed index is the empty ordinal.
**Formalization:** The formula uses padded lookup, so it also applies to the
normalized constant-zero polynomial. -/
theorem polynomialGraphCoefficient_constant {K z a : V} (ha : a ∈ˢ K) (i : V) :
    polynomialGraphCoefficient z (polynomialGraphConstant K z a) i =
      if i = empty then a else z := by
  classical
  rw [polynomialGraphConstant,
    polynomialGraphCoefficient_normalizedCoefficients (vsucc_mem_omega empty_mem_omega)
      (fun _ _ => ha), mem_vsucc]
  simp only [not_mem_empty, false_or]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The zero constant equals the empty polynomial graph.
**Proof:** All of its padded coefficients are zero.
**Formalization:** Extensionality uses the normalized graph carrier. -/
theorem polynomialGraphConstant_zero {K z : V} (hz : z ∈ˢ K) :
    polynomialGraphConstant K z z = empty := by
  classical
  apply polynomialGraph_ext (polynomialGraphConstant_isPolynomialCode hz) (polynomialGraphZero_isPolynomialCode K z)
  intro i _
  rw [polynomialGraphCoefficient_constant hz, polynomialGraphCoefficient_zero, ite_self]

private theorem union_eq_left_of_subset {a b : V} (h : b ⊆ˢ a) : binUnion a b = a :=
  ext fun i => mem_binUnion.trans ⟨fun hi => hi.elim id (h i), Or.inl⟩

private theorem union_eq_right_of_subset {a b : V} (h : a ⊆ˢ b) : binUnion a b = b :=
  ext fun i => mem_binUnion.trans ⟨fun hi => hi.elim (h i) id, Or.inr⟩

private theorem union_naturals {a b : V} (ha : a ∈ˢ (omega : V)) (hb : b ∈ˢ (omega : V)) :
    binUnion a b ∈ˢ (omega : V) := by
  have hao := ordinal_natural ha
  have hbo := ordinal_natural hb
  rcases hao.trichotomy hbo with h | rfl | h
  · rw [union_eq_right_of_subset (hbo.subset_of_mem h)]
    exact hb
  · rw [union_eq_left_of_subset (Subset.refl a)]
    exact ha
  · rw [union_eq_left_of_subset (hao.subset_of_mem h)]
    exact ha

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** Add two polynomial codes coefficientwise, then normalize.
**Rationale:** Padding allows the two finite graphs to have different lengths.
**Formalization:** The operation uses an internal addition graph and selects
the result from the product of the union of the domains with the carrier. -/
noncomputable def polynomialGraphAdd (K z add p q : V) : V :=
  normalizedCoefficients K z (binUnion (dom p) (dom q)) fun i =>
    value add (kpair (polynomialGraphCoefficient z p i) (polynomialGraphCoefficient z q i))

private theorem sumCoefficient_mem {K z add p q : V} (hz : z ∈ˢ K)
    (ha : IsFunctionFrom add (prod K K) K) (hp : IsPolynomialCode K z p)
    (hq : IsPolynomialCode K z q) (i : V) :
    value add (kpair (polynomialGraphCoefficient z p i) (polynomialGraphCoefficient z q i)) ∈ˢ K := by
  apply ha.2.2 _ (value_mem_ran ha.1 _)
  rw [ha.2.1]
  exact kpair_mem_prod.mpr ⟨polynomialGraphCoefficient_mem hz hp i, polynomialGraphCoefficient_mem hz hq i⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Coefficientwise addition yields a normalized polynomial code.
**Proof:** The two finite domains lie in a common natural ordinal and the
addition graph returns a carrier element at every index in that ordinal.
**Formalization:** The codomain and domain of the internal addition graph
supply closure on the normalized polynomial carrier. -/
theorem polynomialGraphAdd_isPolynomialCode {K z add p q : V} (hz : z ∈ˢ K)
    (ha : IsFunctionFrom add (prod K K) K) (hp : IsPolynomialCode K z p)
    (hq : IsPolynomialCode K z q) : IsPolynomialCode K z (polynomialGraphAdd K z add p q) :=
  normalizedCoefficients_isPolynomialCode (union_naturals hp.domain.1 hq.domain.1)
    (fun i _ => sumCoefficient_mem hz ha hp hq i)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The coefficient of a sum is the sum of corresponding coefficients.
**Proof:** This is the construction inside the domain bound. Outside it,
both summands return zero and the addition graph sends the zero pair to zero.
**Formalization:** The identity holds for padded lookup at any set index. -/
theorem polynomialGraphCoefficient_add {K z add p q : V} (hz : z ∈ˢ K)
    (ha : IsFunctionFrom add (prod K K) K) (hzero : value add (kpair z z) = z)
    (hp : IsPolynomialCode K z p) (hq : IsPolynomialCode K z q) (i : V) :
    polynomialGraphCoefficient z (polynomialGraphAdd K z add p q) i =
      value add (kpair (polynomialGraphCoefficient z p i) (polynomialGraphCoefficient z q i)) := by
  classical
  rw [polynomialGraphAdd,
    polynomialGraphCoefficient_normalizedCoefficients (union_naturals hp.domain.1 hq.domain.1)
      (fun j _ => sumCoefficient_mem hz ha hp hq j)]
  by_cases hi : i ∈ˢ binUnion (dom p) (dom q)
  · rw [ite_eq_left hi]
  · have hip : ¬ i ∈ˢ dom p := fun h => hi (mem_binUnion.mpr (Or.inl h))
    have hiq : ¬ i ∈ˢ dom q := fun h => hi (mem_binUnion.mpr (Or.inr h))
    rw [ite_eq_right hi, polynomialGraphCoefficient, ite_eq_right hip,
      polynomialGraphCoefficient, ite_eq_right hiq, hzero]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** Negate every coefficient and normalize the resulting graph.
**Rationale:** Coefficientwise inverse gives the additive inverse polynomial.
**Formalization:** The internal negation graph is read at each stored coefficient. -/
noncomputable def polynomialGraphNeg (K z neg p : V) : V :=
  normalizedCoefficients K z (dom p) fun i => value neg (polynomialGraphCoefficient z p i)

private theorem negativeCoefficient_mem {K z neg p : V} (hz : z ∈ˢ K)
    (hn : IsFunctionFrom neg K K) (hp : IsPolynomialCode K z p) (i : V) :
    value neg (polynomialGraphCoefficient z p i) ∈ˢ K := by
  apply hn.2.2 _ (value_mem_ran hn.1 _)
  rw [hn.2.1]
  exact polynomialGraphCoefficient_mem hz hp i

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Negation yields a normalized polynomial code.
**Proof:** The negation graph takes carrier values into the carrier.
**Formalization:** The finite graph is selected over the input domain and normalized. -/
theorem polynomialGraphNeg_isPolynomialCode {K z neg p : V} (hz : z ∈ˢ K)
    (hn : IsFunctionFrom neg K K) (hp : IsPolynomialCode K z p) :
    IsPolynomialCode K z (polynomialGraphNeg K z neg p) :=
  normalizedCoefficients_isPolynomialCode hp.domain.1
    (fun i _ => negativeCoefficient_mem hz hn hp i)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** A coefficient of the negative polynomial is the negative
of the corresponding original coefficient.
**Proof:** Apply the construction over the stored domain and preservation
of zero outside it.
**Formalization:** Both sides use the same unary operation graph
and padded coefficient lookup. -/
theorem polynomialGraphCoefficient_neg {K z neg p : V} (hz : z ∈ˢ K)
    (hn : IsFunctionFrom neg K K) (hzero : value neg z = z)
    (hp : IsPolynomialCode K z p) (i : V) :
    polynomialGraphCoefficient z (polynomialGraphNeg K z neg p) i =
      value neg (polynomialGraphCoefficient z p i) := by
  classical
  rw [polynomialGraphNeg, polynomialGraphCoefficient_normalizedCoefficients hp.domain.1
    (fun j _ => negativeCoefficient_mem hz hn hp j)]
  by_cases hi : i ∈ˢ dom p
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi, polynomialGraphCoefficient, ite_eq_right hi, hzero]


namespace FieldGraph

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** The polynomial unit of a field code is the constant at its unit.
**Rationale:** A coefficient with no variable factor provides the ring unit.
**Formalization:** Uses the specified field zero for normalization. -/
noncomputable def polynomialOne (F : V) : V :=
  polynomialGraphConstant (carrier F) (zero F) (one F)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** Add polynomial graphs over the given field code.
**Rationale:** The field code supplies the coefficient carrier and addition graph.
**Formalization:** Specializes the normalized construction to those inputs. -/
noncomputable def polynomialAdd (F p q : V) : V :=
  polynomialGraphAdd (carrier F) (zero F) (addGraph F) p q

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** Negate a polynomial graph over the given field code.
**Rationale:** The field code supplies the coefficient carrier and inverse graph.
**Formalization:** Closure of the normalized coefficient graph follows from
the general negation construction. -/
noncomputable def polynomialNeg (F p : V) : V :=
  polynomialGraphNeg (carrier F) (zero F) (negGraph F) p

variable {F p q r : V} (hF : IsFieldGraph F)

local notation "K" => carrier F
local notation "z" => zero F
local notation "coef" => polynomialGraphCoefficient (zero F)
local notation "Code" => IsPolynomialCode (carrier F) (zero F)
include hF

private theorem neg_zero : neg F z = z := by
  have h := hF.add_neg hF.zero_mem
  rw [hF.zero_add (hF.neg_closed hF.zero_mem)] at h
  exact h

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The constant one is a polynomial code.
**Proof:** The coefficient field's one belongs to its carrier.
**Formalization:** The polynomial unit is the normalized constant at this element. -/
theorem polynomialOne_isPolynomialCode : Code (polynomialOne F) :=
  polynomialGraphConstant_isPolynomialCode hF.one_mem

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The polynomial unit has coefficient one at zero and zero
coefficients at all other indices.
**Proof:** This is the constant-coefficient characterization at the field unit.
**Formalization:** Lookup is padded and therefore valid at every set index. -/
theorem coefficient_polynomialOne (i : V) :
    coef (polynomialOne F) i = if i = empty then one F else z :=
  polynomialGraphCoefficient_constant hF.one_mem i

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The sum over a field code remains a polynomial code.
**Proof:** Its addition graph satisfies the bounded operation requirements.
**Formalization:** Closure holds on the actual internal polynomial carrier. -/
theorem polynomialAdd_isPolynomialCode (hp : Code p) (hq : Code q) :
    Code (polynomialAdd F p q) :=
  polynomialGraphAdd_isPolynomialCode hF.zero_mem hF.add_isFunction hp hq

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The negative over a field code remains a polynomial code.
**Proof:** Its unary negation graph has values in the field carrier.
**Formalization:** The result has been normalized. -/
theorem polynomialNeg_isPolynomialCode (hp : Code p) : Code (polynomialNeg F p) :=
  polynomialGraphNeg_isPolynomialCode hF.zero_mem hF.neg_isFunction hp

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Polynomial addition adds the field coefficients at each index.
**Proof:** The general coefficient law applies to the additive operation of the code.
**Formalization:** Both coefficient values include zero padding. -/
theorem coefficient_polynomialAdd (hp : Code p) (hq : Code q) (i : V) :
    coef (polynomialAdd F p q) i = add F (coef p i) (coef q i) :=
  polynomialGraphCoefficient_add hF.zero_mem hF.add_isFunction
    (hF.add_zero hF.zero_mem) hp hq i

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Polynomial negation negates the field coefficient at each index.
**Proof:** Negation of field zero is zero, so padding agrees with the unary operation.
**Formalization:** The equation compares values of internal graphs. -/
theorem coefficient_polynomialNeg (hp : Code p) (i : V) :
    coef (polynomialNeg F p) i = neg F (coef p i) :=
  polynomialGraphCoefficient_neg hF.zero_mem hF.neg_isFunction (neg_zero hF) hp i

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Polynomial addition is commutative.
**Proof:** The corresponding field coefficients commute.
**Formalization:** Equality of normalized codes follows from padded coefficient equality. -/
theorem polynomialAdd_comm (hp : Code p) (hq : Code q) :
    polynomialAdd F p q = polynomialAdd F q p := by
  apply polynomialGraph_ext (polynomialAdd_isPolynomialCode hF hp hq)
    (polynomialAdd_isPolynomialCode hF hq hp)
  intro i _
  rw [coefficient_polynomialAdd hF hp hq, coefficient_polynomialAdd hF hq hp]
  exact hF.add_comm (polynomialGraphCoefficient_mem hF.zero_mem hp i)
    (polynomialGraphCoefficient_mem hF.zero_mem hq i)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Polynomial addition is associative.
**Proof:** Apply field associativity at each padded coefficient.
**Formalization:** Both iterated sums belong to the normalized polynomial carrier. -/
theorem polynomialAdd_assoc (hp : Code p) (hq : Code q) (hr : Code r) :
    polynomialAdd F (polynomialAdd F p q) r = polynomialAdd F p (polynomialAdd F q r) := by
  have hpq := polynomialAdd_isPolynomialCode hF hp hq
  have hqr := polynomialAdd_isPolynomialCode hF hq hr
  apply polynomialGraph_ext (polynomialAdd_isPolynomialCode hF hpq hr)
    (polynomialAdd_isPolynomialCode hF hp hqr)
  intro i _
  rw [coefficient_polynomialAdd hF hpq hr, coefficient_polynomialAdd hF hp hqr,
    coefficient_polynomialAdd hF hp hq, coefficient_polynomialAdd hF hq hr]
  exact hF.add_assoc (polynomialGraphCoefficient_mem hF.zero_mem hp i)
    (polynomialGraphCoefficient_mem hF.zero_mem hq i) (polynomialGraphCoefficient_mem hF.zero_mem hr i)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** The empty polynomial is a right identity for addition.
**Proof:** The empty polynomial contributes the field zero at each coefficient.
**Formalization:** Extensionality applies even when the other graph is empty. -/
theorem polynomialAdd_zero (hp : Code p) : polynomialAdd F p empty = p := by
  have h0 : Code (empty : V) := polynomialGraphZero_isPolynomialCode K z
  apply polynomialGraph_ext (polynomialAdd_isPolynomialCode hF hp h0) hp
  intro i _
  rw [coefficient_polynomialAdd hF hp h0, polynomialGraphCoefficient_zero]
  exact hF.add_zero (polynomialGraphCoefficient_mem hF.zero_mem hp i)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Adding a polynomial to its negative yields the empty polynomial.
**Proof:** Every coefficient sum is zero by the field inverse axiom.
**Formalization:** Extensionality identifies the result with the canonical zero code. -/
theorem polynomialAdd_neg (hp : Code p) : polynomialAdd F p (polynomialNeg F p) = empty := by
  have hn := polynomialNeg_isPolynomialCode hF hp
  apply polynomialGraph_ext (polynomialAdd_isPolynomialCode hF hp hn)
    (polynomialGraphZero_isPolynomialCode K z)
  intro i _
  rw [coefficient_polynomialAdd hF hp hn, coefficient_polynomialNeg hF hp,
    polynomialGraphCoefficient_zero]
  exact hF.add_neg (polynomialGraphCoefficient_mem hF.zero_mem hp i)

end FieldGraph

end Jech.Chapter05
