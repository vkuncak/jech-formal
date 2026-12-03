import Jech.Chapter08.CountableSubsetClubs
import Jech.Chapter08.FiniteSupportExtensions
import Jech.Chapter08.KuekerArity

/-!
# Combining countably many outputs into one operation

## Uniformly enumerating the countable values

Suppose that each finite support $e$ has been assigned a countably
infinite set $f(e)$. We first choose an actual enumeration of each
$f(e)$ by the natural numbers. This is a simultaneous choice from
a set of nonempty families of graphs, so the Axiom of Choice is an
explicit hypothesis. Every graph is bounded by the function space
from $\omega$ into the ambient set; the selection produces another
internal graph recording the whole family of enumerations.

## A single operation on finite subsets of a cardinal

Work first in an infinite cardinal $\lambda$, whose ordinal order
lets us speak of the first $m$ points of a finite support. Reserve
singletons for the rule

$$F(\{\alpha\})=\alpha+1.$$

For a support of assigned arity $n(k,m)$, read its first $m$
points and output the $k$-th member of their assigned countable
set. Any unused arity receives the output zero. The preceding
arity construction makes the two rules disjoint and ensures that
there are enough positions for the requested prefix.

The singleton rule has a precise purpose: a nonempty set closed
under $F$ has no greatest element. Consequently every finite
support inside it can be padded by larger points to every needed
assigned arity. Padding leaves the original prefix unchanged, so
closure under this one operation recovers every value of every
countable enumeration.

<details class="proof" markdown="1">
<summary>Recovering the entire countable-valued operation</summary>

Let $e\subseteq x$ be finite and let $z\in f(e)$. Choose its
enumeration index $k$, and let $m$ be the finite cardinality of
$e$. The support extension theorem supplies $d\subseteq x$ of
size $n(k,m)$ whose first $m$ points are exactly $e$. Therefore
$F(d)=z$. If $x$ is closed under $F$, then $z\in x$. Since $z$
was arbitrary, $f(e)\subseteq x$ for every finite $e\subseteq x$.

The proof uses internal finite cardinalities, actual order-type
labels, and the actual inverse graph of the arity injection. Each
interface needed for decoding is checked before the closure
argument uses it.

</details>
-/

namespace Jech.Chapter08

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07

universe u
variable {V : Type u} [SetTheory V]

private theorem operation_cardinality_of_size (hAC : AxiomOfChoice V) {e m : V}
    (hm : m ∈ˢ (omega : V)) (he : HasSize e m) : cardinality hAC e = m :=
  cardinality_eq_of_cardinal hAC (natural_isCardinal hm)
    (show EquinumerousSets m e from he).symm

private theorem operation_singleton_size (a : V) : HasSize (sing a) (vnat 1) := by
  change EquinumerousSets (vnat 1) (sing a)
  rw [vnat_one]
  exact singletons_equinumerous empty a

private theorem operation_cardinality_one (hAC : AxiomOfChoice V) {e : V}
    (he : cardinality hAC e = (vnat 1 : V)) : ∃ a, e = sing a := by
  have hs : HasSize e (vnat 1) := by
    have h := (cardinality_equinumerous hAC e).symm
    rw [he] at h
    exact h
  obtain ⟨F, hm, _, hs⟩ := hasSize_iff_equinumerous.mp hs
  refine ⟨F empty, ext fun x => ?_⟩
  rw [mem_sing]
  constructor
  · intro hx
    obtain ⟨i, hi, he⟩ := hs x hx
    rw [vnat_one] at hi
    exact he.symm.trans (congrArg F (mem_sing.mp hi))
  · intro he
    exact he.symm ▸ hm empty (self_mem_vsucc empty)

/-- **Source:** Jech, Chapter 8, the enumerations f_k(e) in Theorem 8.28, p.103.
**Statement:** A family of countably infinite subsets has a single internal graph assigning a natural enumeration to each value.
**Proof:** Invert each counting bijection and use AC to choose among the possible enumeration graphs, all bounded by one function space.
**Formalization:** Both the enumerations and their indexing family are actual set-coded functions.
**Axiom note:** The simultaneous choice of enumerations uses precisely the displayed Axiom of Choice premise. -/
theorem countableValue_enumerations (hAC : AxiomOfChoice V) {I A f : V}
    (hf : IsFunctionFrom f I (countableSubsets A)) :
    ∃ E, IsFunctionFrom E I (functionSet omega A) ∧
      ∀ i, i ∈ˢ I → IsBijectionFrom (value E i) omega (value f i) := by
  apply hAC.select I (functionSet omega A) (fun i g => IsBijectionFrom g omega (value f i))
  intro i hi
  have hfi := mem_countableSubsets.mp (function_value_mem hf hi)
  obtain ⟨g, hg⟩ := hfi.2.symm
  refine ⟨g, mem_functionSet.mpr ⟨hg.1.1, hg.1.2.1, Subset.trans hg.1.2.2 hfi.1⟩, hg⟩

/-- **Source:** Jech, Chapter 8, the single finite-support operation in Theorem 8.28, p.103.
**Definition:** Use the successor of the unique point at arity one; at an assigned arity decode the output index and prefix length and evaluate the corresponding enumeration; otherwise output zero.
**Rationale:** Singleton closure supplies larger padding points, while the assigned arities recover every enumerated output.
**Formalization:** The inverse arity graph and canonical finite prefixes determine the output without further choices. -/
noncomputable def kuekerOperationValue (hAC : AxiomOfChoice V) (E e : V) : V := by
  classical
  exact if cardinality hAC e = vnat 1 then vsucc (sUnion e)
    else if cardinality hAC e ∈ˢ ran (kuekerArityMap : V) then
      let p := value (Jech.Chapter01.inverse (kuekerArityMap : V)) (cardinality hAC e)
      value (value E (finiteSupportPrefix e (pairSecond p))) (pairFirst p)
    else empty

/-- **Source:** Jech, Chapter 8, the actual operation graph in Theorem 8.28, p.103.
**Definition:** The Kueker operation graph assigns the encoded output to each finite subset of the ambient set.
**Rationale:** The source requires a function whose domain is the entire finite-subset carrier.
**Formalization:** Replacement forms the internal graph before any closure or range claim is made. -/
noncomputable def kuekerOperation (hAC : AxiomOfChoice V) (A E : V) : V :=
  graph (finiteSubsets A) (kuekerOperationValue hAC E)

/-- **Source:** Jech, Chapter 8, the singleton rule in Theorem 8.28, p.103.
**Statement:** The encoded output on a singleton is its point's ordinal successor.
**Proof:** A singleton has cardinality one, and its union is its unique point.
**Formalization:** The rule holds for every set point; ordinal closure is checked separately for cardinal carriers. -/
theorem kuekerOperationValue_singleton (hAC : AxiomOfChoice V) (E a : V) :
    kuekerOperationValue hAC E (sing a) = vsucc a := by
  have hc := operation_cardinality_of_size hAC (vnat_mem_omega 1) (operation_singleton_size a)
  simp only [kuekerOperationValue, hc, ite_eq_left, sUnion_sing]

/-- **Source:** Jech, Chapter 8, the scheduled-arity rule in Theorem 8.28, p.103.
**Statement:** A support of assigned size n(k,m) outputs the k-th enumerated value of its first m points.
**Proof:** Its cardinality is that finite size, which is not one; the inverse arity graph then recovers the exact ordered pair (k,m).
**Formalization:** Proves the evaluation formula for all actual supports of the stated size. -/
theorem kuekerOperationValue_assigned (hAC : AxiomOfChoice V) {E e k m : V}
    (hk : k ∈ˢ (omega : V)) (hm : m ∈ˢ (omega : V)) (he : HasSize e (kuekerArity k m)) :
    kuekerOperationValue hAC E e = value (value E (finiteSupportPrefix e m)) k := by
  have hc := operation_cardinality_of_size hAC (kuekerArity_mem_omega hk hm) he
  simp only [kuekerOperationValue, hc, kuekerArity_ne_one hk hm, ite_false,
    kuekerArity_mem_range hk hm, ite_eq_left, kuekerArity_decode hk hm,
    pairFirst_kpair, pairSecond_kpair]

/-- **Source:** Jech, Chapter 8, well-definedness of the single operation, p.103.
**Statement:** On an infinite cardinal carrier, the encoded operation is an actual function from its finite subsets into the carrier.
**Proof:** Singleton successors remain below the infinite cardinal; every decoded enumeration value belongs to the carrier; the default zero does too.
**Formalization:** All branches are checked, including unused arities and the empty support. -/
theorem kuekerOperation_isFunctionFrom (hAC : AxiomOfChoice V) {A E : V}
    (hA : IsCardinal A) (hω : (omega : V) ⊆ˢ A)
    (hE : IsFunctionFrom E (finiteSubsets A) (functionSet omega A)) :
    IsFunctionFrom (kuekerOperation hAC A E) (finiteSubsets A) A := by
  classical
  apply graph_isFunctionFrom
  intro e he
  have heA := (mem_finiteSubsets.mp he).1
  unfold kuekerOperationValue
  split
  · rename_i hsize
    obtain ⟨a, rfl⟩ := operation_cardinality_one hAC hsize
    rw [sUnion_sing]
    exact (infinite_cardinal_isLimit hA ((ordinal_infinite_iff_omega_subset hA.ordinal).mpr hω)).succ_mem
      (heA a (mem_sing.mpr rfl))
  · split
    · rename_i hused
      have hmap := kuekerArityMap_isInjection (V := V)
      have hinv : IsFunctionFrom (Jech.Chapter01.inverse (kuekerArityMap : V))
          (ran kuekerArityMap) (prod omega omega) :=
        (inverse_isBijectionFrom ⟨⟨hmap.1.1, hmap.1.2.1, Subset.refl _⟩, hmap.2, rfl⟩).1
      have hp := function_value_mem hinv hused
      obtain ⟨k, hk, m, _, hp⟩ := mem_prod.mp hp
      simp only [hp, pairFirst_kpair, pairSecond_kpair]
      exact function_value_mem (mem_functionSet.mp (function_value_mem hE (finiteSupportPrefix_mem he))) hk
    · exact hω empty empty_mem_omega

/-- **Source:** Jech, Chapter 8, recovery argument in Theorem 8.28, p.103.
**Statement:** A nonempty ordinal subset closed under the encoded operation contains every value of the original countable-valued operation on its finite subsets.
**Proof:** Singleton closure gives no greatest point; pad each m-point support to the assigned arity n(k,m), then use the decoding identity to recover its k-th enumerated output.
**Formalization:** The padding theorem supplies an actual enlarged finite support whose canonical prefix is literally the original support. -/
theorem kuekerOperation_closed_implies (hAC : AxiomOfChoice V) {A E f x : V}
    (hA : IsOrdinal A) (hxA : x ⊆ˢ A) (hne : ∃ a, a ∈ˢ x)
    (hE : ∀ e, e ∈ˢ finiteSubsets A → IsBijectionFrom (value E e) omega (value f e))
    (hclosed : ∀ e, e ∈ˢ finiteSubsets x → value (kuekerOperation hAC A E) e ∈ˢ x) :
    ∀ e, e ∈ˢ finiteSubsets x → value f e ⊆ˢ x := by
  have hsupport : ∀ e, e ∈ˢ finiteSubsets x → e ∈ˢ finiteSubsets A := by
    intro e he
    have he' := mem_finiteSubsets.mp he
    exact mem_finiteSubsets.mpr ⟨Subset.trans he'.1 hxA, he'.2⟩
  have hnext : ∀ a, a ∈ˢ x → ∃ b, b ∈ˢ x ∧ a ∈ˢ b := by
    intro a ha
    have he : sing a ∈ˢ finiteSubsets x := mem_finiteSubsets.mpr
      ⟨fun z hz => (mem_sing.mp hz) ▸ ha, finiteSet_singleton a⟩
    have hv := hclosed _ he
    rw [kuekerOperation, value_graph_on _ _ (hsupport _ he), kuekerOperationValue_singleton] at hv
    exact ⟨vsucc a, hv, self_mem_vsucc a⟩
  intro e he z hz
  have he' := mem_finiteSubsets.mp he
  let m := cardinality hAC e
  have hm : m ∈ˢ (omega : V) := (finiteSet_iff_cardinality_mem_omega hAC).mp he'.2
  have hsize : HasSize e m := (cardinality_equinumerous hAC e).symm
  have hen := hE e (hsupport e he)
  obtain ⟨k, hk, hkz⟩ := surjection_value_surjective ⟨hen.1, hen.2.2⟩ hz
  obtain ⟨d, hdx, hdsize, _, hprefix⟩ := finiteSupport_extension_prefix hA hxA hne hnext
    he'.1 hm hsize (kuekerArity_mem_omega hk hm) (kuekerArity_ge_support hk hm)
  have hd : d ∈ˢ finiteSubsets x := mem_finiteSubsets.mpr
    ⟨hdx, ⟨kuekerArity k m, kuekerArity_mem_omega hk hm, hdsize⟩⟩
  have hv := hclosed d hd
  rw [kuekerOperation, value_graph_on _ _ (hsupport d hd),
    kuekerOperationValue_assigned hAC hk hm hdsize, hprefix, hkz] at hv
  exact hv

end Jech.Chapter08
