import Jech.Chapter03.Countability

/-!
# Finite sequences of arbitrary ordinals

## Exercise 3.6: one class order for all infinite cardinals

**Statement.** Construct a well-ordering of the class of all
finite sequences of ordinals such that, for every initial infinite
ordinal $\omega_\alpha$, the set of all finite sequences in
$\omega_\alpha$ is an initial segment of order type $\omega_\alpha$.

A different order for each cardinal would not establish the statement.
We need one comparison of all finite ordinal sequences, compatible with
every infinite initial-ordinal bound simultaneously.

The recursive code from Exercise 3.4 works beyond the natural numbers.
Code the empty sequence by zero, and code a sequence with first entry
$x$ and remaining code $c$ by $\Gamma(x,c)+1$. Every code is an
ordinal. The successor marker distinguishes a nonempty sequence from
the empty one, and injectivity of $\Gamma$ recovers the first entry
and the rest. Thus equal codes give equal sequences, including their
lengths.

The decisive property is stronger than injectivity. For every infinite
cardinal $\kappa$,

$$C(s)<\kappa\quad\Longleftrightarrow\quad
\text{every entry of }s\text{ is below }\kappa.$$

Order sequences by membership comparison of their codes. The displayed
equivalence immediately makes the sequences in each $\kappa$ a segment
of this one class order. The proofs below keep each sequence as its
internal function graph; the finite list of entries is only a proved
faithful auxiliary description for the recursion.

<details class="proof" markdown="1">
<summary>Solution, part 1: detecting the cardinal bound</summary>

The canonical pairing map satisfies
$\Gamma(x,c)<\kappa$ exactly when both $x<\kappa$ and $c<\kappa$.
Indeed its restriction maps $\kappa\times\kappa$ bijectively onto
$\kappa$, and global injectivity rules out any extra preimage outside
that square. Since an infinite cardinal is a limit ordinal, taking one
ordinal successor preserves being below it. Induction on the finite
sequence now proves the displayed equivalence. The empty sequence has
code zero, which belongs to every infinite cardinal.

</details>
-/

namespace Jech.Chapter03

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p.34, sequence class.
**Definition:** A finite ordinal sequence is a finite internal function
whose range consists of ordinals.
**Rationale:** No set of all ordinal-valued sequences is formed.
**Formalization:** A predicate describes the class; finite domain and
ordinal range are explicit. -/
def IsFiniteOrdinalSequence (f : V) : Prop :=
  IsFiniteSequence f ∧ ∀ x, x ∈ˢ ran f → IsOrdinal x

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p.34, finite-graph bridge.
**Statement:** An entry occurs in a finite sequence's auxiliary list exactly
when it belongs to the range of the original graph.
**Proof:** List entries are domain values; conversely every range value
has a finite domain position, which occurs in the bounded value list.
**Formalization:** Establishes both directions of the representation bridge. -/
theorem mem_finiteSequenceList_iff {f x : V} (hf : IsFiniteSequence f) :
    x ∈ finiteSequenceList f ↔ x ∈ˢ ran f := by
  obtain ⟨n, hn, hfn⟩ := hf
  have hfr : f ∈ˢ finiteSequences (ran f) :=
    mem_finiteSequences.mpr ⟨n, hn, hfn.2.1, hfn.2.2, Subset.refl _⟩
  constructor
  · exact finiteSequenceList_mem hfr
  · intro hx
    obtain ⟨j, hj⟩ := mem_ran.mp hx
    have hjn : j ∈ˢ n := hfn.2.2 ▸ mem_dom.mpr ⟨x, hj⟩
    obtain ⟨N, rfl⟩ := mem_omega_iff.mp hn
    obtain ⟨i, hi, rfl⟩ := mem_finiteOrdinal_iff.mp hjn
    rw [finiteSequenceList_of_domain hfn.2.2]
    apply List.mem_ofFn.mpr
    exact ⟨⟨i, hi⟩, value_eq_of_pair hfn.2.1 hj⟩

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p.34, bounded sequence carrier.
**Statement:** A finite sequence belongs to the sequences in a set exactly
when all entries of its auxiliary list belong to that set.
**Proof:** Range membership is exactly list occurrence.
**Formalization:** The carrier remains the previously constructed internal
union of finite-domain function spaces. -/
theorem finiteSequence_mem_iff_list {f X : V} (hf : IsFiniteSequence f) :
    f ∈ˢ finiteSequences X ↔ ∀ x, x ∈ finiteSequenceList f → x ∈ˢ X := by
  constructor
  · exact fun h x hx => finiteSequenceList_mem h hx
  · intro h
    obtain ⟨n, hn, hfn⟩ := hf
    refine mem_finiteSequences.mpr ⟨n, hn, hfn.2.1, hfn.2.2, ?_⟩
    intro x hx
    exact h x ((mem_finiteSequenceList_iff ⟨n, hn, hfn⟩).mpr hx)

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p.34.
**Statement:** A finite sequence in an ordinal is a finite ordinal sequence.
**Proof:** Its finite domain is already part of carrier membership, and
all its range members belong to the ordinal and hence are ordinals.
**Formalization:** Connects bounded set carriers to the global class predicate. -/
theorem finiteOrdinalSequence_of_mem {A f : V} (hA : IsOrdinal A)
    (hf : f ∈ˢ finiteSequences A) : IsFiniteOrdinalSequence f := by
  obtain ⟨n, hn, hfn⟩ := mem_finiteSequences.mp hf
  exact ⟨⟨n, hn, ordinal_natural hn, hfn.1, hfn.2.1⟩,
    fun x hx => hA.mem (hfn.2.2 x hx)⟩

private theorem ordinalListCode_ordinal {l : List V}
    (hl : ∀ x, x ∈ l → IsOrdinal x) : IsOrdinal (naturalListCode l) := by
  induction l with
  | nil => exact ordinal_empty
  | cons x l ih =>
    exact (canonicalGamma_ordinal (isOrdinalPair_kpair
      (hl x (List.mem_cons.mpr (Or.inl rfl)))
      (ih (fun y hy => hl y (List.mem_cons.mpr (Or.inr hy)))))).succ

private theorem ordinalListCode_injective {l k : List V}
    (hl : ∀ x, x ∈ l → IsOrdinal x) (hk : ∀ x, x ∈ k → IsOrdinal x)
    (he : naturalListCode l = naturalListCode k) : l = k := by
  induction l generalizing k with
  | nil =>
    cases k with
    | nil => rfl
    | cons y k => exact (vsucc_ne_empty _ he.symm).elim
  | cons x l ih =>
    cases k with
    | nil => exact (vsucc_ne_empty _ he).elim
    | cons y k =>
      have hx := hl x (List.mem_cons.mpr (Or.inl rfl))
      have hy := hk y (List.mem_cons.mpr (Or.inl rfl))
      have hl' : ∀ z, z ∈ l → IsOrdinal z :=
        fun z hz => hl z (List.mem_cons.mpr (Or.inr hz))
      have hk' : ∀ z, z ∈ k → IsOrdinal z :=
        fun z hz => hk z (List.mem_cons.mpr (Or.inr hz))
      have hp := isOrdinalPair_kpair hx (ordinalListCode_ordinal hl')
      have hq := isOrdinalPair_kpair hy (ordinalListCode_ordinal hk')
      have hu := congrArg sUnion he
      change sUnion (vsucc (canonicalGamma (kpair x (naturalListCode l)))) =
        sUnion (vsucc (canonicalGamma (kpair y (naturalListCode k)))) at hu
      rw [(canonicalGamma_ordinal hp).union_succ,
        (canonicalGamma_ordinal hq).union_succ] at hu
      obtain ⟨hxy, hcodes⟩ := kpair_inj (canonicalGamma_injective hp hq hu)
      have htails := ih hl' hk' hcodes
      rw [hxy, htails]

private theorem gamma_mem_cardinal_iff {k p : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hp : IsOrdinalPair p) :
    canonicalGamma p ∈ˢ k ↔ p ∈ˢ prod k k := by
  constructor
  · intro h
    have h' : canonicalGamma p ∈ˢ canonicalSquareType k := by
      rw [canonicalSquareType_infinite_cardinal hk hω]
      exact h
    obtain ⟨q, hq, he⟩ := canonicalGamma_surjective_on_square hk.ordinal h'
    exact canonicalGamma_injective (ordinalPair_of_mem_square hk.ordinal hq) hp he ▸ hq
  · intro hp
    have h := canonicalGamma_mem_squareType hk.ordinal hp
    rwa [canonicalSquareType_infinite_cardinal hk hω] at h

private theorem ordinalListCode_mem_cardinal_iff {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) {l : List V} (hl : ∀ x, x ∈ l → IsOrdinal x) :
    naturalListCode l ∈ˢ k ↔ ∀ x, x ∈ l → x ∈ˢ k := by
  have hlim := infinite_cardinal_isLimit hk
    ((ordinal_infinite_iff_omega_subset hk.ordinal).mpr hω)
  induction l with
  | nil =>
    constructor
    · intro _ x hx
      exact False.elim (List.not_mem_nil hx)
    · intro _
      exact hω _ empty_mem_omega
  | cons x l ih =>
    have hxO := hl x (List.mem_cons.mpr (Or.inl rfl))
    have hl' : ∀ y, y ∈ l → IsOrdinal y :=
      fun y hy => hl y (List.mem_cons.mpr (Or.inr hy))
    have hp := isOrdinalPair_kpair hxO (ordinalListCode_ordinal hl')
    constructor
    · intro hc y hy
      have hg : canonicalGamma (kpair x (naturalListCode l)) ∈ˢ k :=
        hk.ordinal.transitive _ _ hc (self_mem_vsucc _)
      have hpair := kpair_mem_prod.mp ((gamma_mem_cardinal_iff hk hω hp).mp hg)
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hpair.1
      · exact (ih hl').mp hpair.2 y hy
    · intro h
      apply hlim.succ_mem
      apply (gamma_mem_cardinal_iff hk hω hp).mpr
      exact kpair_mem_prod.mpr ⟨h x (List.mem_cons.mpr (Or.inl rfl)),
        (ih hl').mpr (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))⟩

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p.34.
**Definition:** A finite ordinal sequence is coded by the recursive
canonical-pairing code of its finite value list.
**Rationale:** The code gives one comparison valid across all ordinal
alphabets. **Formalization:** Uses the already faithful finite graph/list
bridge; the actual sequence remains the internal graph. -/
noncomputable def finiteOrdinalSequenceCode (f : V) : V :=
  naturalListCode (finiteSequenceList f)

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p.34.
**Statement:** The code of every finite ordinal sequence is an ordinal.
**Proof:** Its list entries are range ordinals, and recursive canonical
pairing followed by successor preserves ordinalhood.
**Formalization:** No ambient external ordinal type is used. -/
theorem finiteOrdinalSequenceCode_ordinal {f : V} (hf : IsFiniteOrdinalSequence f) :
    IsOrdinal (finiteOrdinalSequenceCode f) :=
  ordinalListCode_ordinal (fun x hx => hf.2 x ((mem_finiteSequenceList_iff hf.1).mp hx))

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p.34.
**Statement:** Equal codes of finite ordinal sequences imply equal graphs.
**Proof:** Recursive pair injectivity recovers the finite value lists, whose
faithfulness recovers the original internal functions.
**Formalization:** The equality includes domains as well as values. -/
theorem finiteOrdinalSequenceCode_injective {f g : V} (hf : IsFiniteOrdinalSequence f)
    (hg : IsFiniteOrdinalSequence g) (he : finiteOrdinalSequenceCode f = finiteOrdinalSequenceCode g) :
    f = g :=
  finiteSequenceList_injective hf.1 hg.1 (ordinalListCode_injective
    (fun x hx => hf.2 x ((mem_finiteSequenceList_iff hf.1).mp hx))
    (fun x hx => hg.2 x ((mem_finiteSequenceList_iff hg.1).mp hx)) he)

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p.34.
**Statement:** A finite ordinal sequence has code below an infinite cardinal
exactly when every entry belongs to that cardinal.
**Proof:** The recursive code detects the cardinal bound on each list
entry, and list membership records the graph's range exactly.
**Formalization:** The right side is membership in the actual finite-sequence set. -/
theorem finiteOrdinalSequenceCode_mem_iff {k f : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hf : IsFiniteOrdinalSequence f) :
    finiteOrdinalSequenceCode f ∈ˢ k ↔ f ∈ˢ finiteSequences k := by
  rw [finiteSequence_mem_iff_list hf.1]
  exact ordinalListCode_mem_cardinal_iff hk hω
    (fun x hx => hf.2 x ((mem_finiteSequenceList_iff hf.1).mp hx))

/-!
## The global order and its bounded restrictions

Compare two finite ordinal sequences by their ordinal codes. Ordinal
trichotomy and code injectivity make this a strict linear order. Every
nonempty class of such sequences has a least code and therefore a least
sequence. Each predecessor collection is a set as well: choose an aleph
above the proposed sequence's code. Every earlier sequence has code below
that aleph and hence belongs to its bounded finite-sequence carrier.

<details class="proof" markdown="1">
<summary>Solution, part 2: the class well-order</summary>

A nonempty predicate on finite ordinal sequences determines a nonempty
class of ordinal codes. Ordinal class leastness supplies a least code;
choose its originating sequence. Equality of codes is equality of
sequences, while a strict code inequality is exactly the defined
comparison. This proves leastness without forming a set of all codes.

For a fixed sequence $s$, take $\kappa=\aleph_{C(s)+1}$. Extensivity
of alephs gives $C(s)<\kappa$. An earlier code is also below $\kappa$,
so the exact bound-detection theorem places every predecessor in
`finiteSequences κ`. Separation within that set forms the complete
predecessor set. Restrictions to any set of finite ordinal sequences
therefore satisfy the ordinary internal well-order definition.

</details>
-/

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p.34.
**Definition:** Finite ordinal sequences compare by membership of their
ordinal codes. **Rationale:** A single class comparison then respects all
infinite cardinal bounds. **Formalization:** Laws are proved on the
explicit finite-ordinal-sequence class. -/
def FiniteOrdinalSequenceOrder (f g : V) : Prop :=
  finiteOrdinalSequenceCode f ∈ˢ finiteOrdinalSequenceCode g

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p.34.
**Statement:** Every inhabited class of finite ordinal sequences has a
least member in the code order. **Proof:** Take the least ordinal code
and use code injectivity to transfer equality back to sequences.
**Formalization:** Classes are predicates, not asserted to be sets. -/
theorem finiteOrdinalSequenceOrder_class_least (C : V → Prop)
    (hC : ∀ f, C f → IsFiniteOrdinalSequence f) (hne : ∃ f, C f) :
    ∃ f, C f ∧ ∀ g, C g → g = f ∨ FiniteOrdinalSequenceOrder f g := by
  have hne' : ∃ a, ∃ f, C f ∧ a = finiteOrdinalSequenceCode f := by
    obtain ⟨f, hf⟩ := hne
    exact ⟨_, f, hf, rfl⟩
  obtain ⟨a, ⟨f, hf, rfl⟩, hmin⟩ := ordinal_class_least
    (fun a => ∃ f, C f ∧ a = finiteOrdinalSequenceCode f)
    (fun _ h => by obtain ⟨f, hf, rfl⟩ := h; exact finiteOrdinalSequenceCode_ordinal (hC f hf)) hne'
  refine ⟨f, hf, ?_⟩
  intro g hg
  rcases hmin (finiteOrdinalSequenceCode g) ⟨g, hg, rfl⟩ with he | hlt
  · exact Or.inl (finiteOrdinalSequenceCode_injective (hC g hg) (hC f hf) he)
  · exact Or.inr hlt

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p.34.
**Statement:** The code comparison well-orders every set consisting of
finite ordinal sequences. **Proof:** Ordinal order gives irreflexivity,
transitivity, and trichotomy; class leastness gives least members of every
nonempty subset. **Formalization:** An internal carrier is supplied explicitly. -/
theorem finiteOrdinalSequenceOrder_wellOrder {A : V}
    (hA : ∀ f, f ∈ˢ A → IsFiniteOrdinalSequence f) :
    IsWellOrderOn FiniteOrdinalSequenceOrder A := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro f hf
    exact (finiteOrdinalSequenceCode_ordinal (hA f hf)).not_mem_self
  · intro f g h _ _ hh hfg hgh
    exact (finiteOrdinalSequenceCode_ordinal (hA h hh)).transitive _ _ hgh hfg
  · intro f g hf hg
    rcases (finiteOrdinalSequenceCode_ordinal (hA f hf)).trichotomy
      (finiteOrdinalSequenceCode_ordinal (hA g hg)) with h | he | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (finiteOrdinalSequenceCode_injective (hA f hf) (hA g hg) he))
    · exact Or.inr (Or.inr h)
  · intro B hBA hne
    exact finiteOrdinalSequenceOrder_class_least (fun f => f ∈ˢ B)
      (fun f hf => hA f (hBA f hf)) hne

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p.34, set-sized predecessors.
**Definition:** The predecessors of a finite ordinal sequence are separated
inside the finite sequences of an aleph above its code.
**Rationale:** This bounds the predecessor class by an actual set.
**Formalization:** The bound is indexed by the successor of the ordinal code. -/
noncomputable def finiteSequencePredecessors (f : V) : V :=
  initialSegment FiniteOrdinalSequenceOrder
    (finiteSequences (aleph (vsucc (finiteOrdinalSequenceCode f)))) f

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p.34, set-sized predecessors.
**Statement:** The bounded predecessor construction contains exactly all
finite ordinal sequences earlier than the supplied sequence.
**Proof:** Its bound lies above the supplied code; every smaller ordinal
code lies below the same bound and hence belongs to its sequence carrier.
**Formalization:** Proves that the complete predecessor class is a set. -/
theorem mem_finiteSequencePredecessors {f g : V} (hf : IsFiniteOrdinalSequence f) :
    g ∈ˢ finiteSequencePredecessors f ↔
      IsFiniteOrdinalSequence g ∧ FiniteOrdinalSequenceOrder g f := by
  have hc := finiteOrdinalSequenceCode_ordinal hf
  have hk := aleph_cardinal hc.succ
  have hω := omega_subset_aleph hc.succ
  have hck : finiteOrdinalSequenceCode f ∈ˢ aleph (vsucc (finiteOrdinalSequenceCode f)) :=
    aleph_extensive hc.succ _ (self_mem_vsucc _)
  rw [finiteSequencePredecessors, mem_initialSegment]
  constructor
  · rintro ⟨hg, hgf⟩
    exact ⟨finiteOrdinalSequence_of_mem hk.ordinal hg, hgf⟩
  · rintro ⟨hg, hgf⟩
    exact ⟨(finiteOrdinalSequenceCode_mem_iff hk hω hg).mp
      (hk.ordinal.transitive _ _ hck hgf), hgf⟩

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p.34.
**Statement:** Finite sequences in any ordinal are well-ordered by the
single global code comparison.
**Proof:** Each member belongs to the finite-ordinal-sequence class.
**Formalization:** No different comparison is chosen for different alphabets. -/
theorem finiteSequences_wellOrder {A : V} (hA : IsOrdinal A) :
    IsWellOrderOn FiniteOrdinalSequenceOrder (finiteSequences A) :=
  finiteOrdinalSequenceOrder_wellOrder (fun _ h => finiteOrdinalSequence_of_mem hA h)

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p.34.
**Statement:** The finite sequences of an infinite cardinal are downward
closed in the global finite-ordinal-sequence order.
**Proof:** Earlier codes remain below the cardinal, which exactly detects
the bounded sequence carrier.
**Formalization:** Earlier sequences need only belong to the global class. -/
theorem finiteSequences_downward_closed {k f g : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hf : f ∈ˢ finiteSequences k)
    (hg : IsFiniteOrdinalSequence g) (hgf : FiniteOrdinalSequenceOrder g f) :
    g ∈ˢ finiteSequences k :=
  (finiteOrdinalSequenceCode_mem_iff hk hω hg).mp
    (hk.ordinal.transitive _ _
      ((finiteOrdinalSequenceCode_mem_iff hk hω (finiteOrdinalSequence_of_mem hk.ordinal hf)).mpr hf) hgf)

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p.34, initial segment claim.
**Statement:** The finite sequences of an infinite cardinal are exactly
the predecessors of some finite ordinal sequence in the global order.
**Proof:** There is an excluded one-entry sequence whose entry is the
cardinal itself. The least excluded sequence cuts out exactly the bounded
carrier, by downward closure and ordinal comparison of codes.
**Formalization:** Gives a genuine class cut, stronger than bounded restriction alone. -/
theorem finiteSequences_initialSegment {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) :
    ∃ f, IsFiniteOrdinalSequence f ∧ finiteSequencePredecessors f = finiteSequences k := by
  classical
  let t := graph (vnat 1) (fun _ : V => k)
  have ht : IsFiniteOrdinalSequence t := by
    apply finiteOrdinalSequence_of_mem hk.ordinal.succ
    exact mem_finiteSequences.mpr ⟨vnat 1, vnat_mem_omega 1,
      graph_isFunctionFrom (fun _ _ => self_mem_vsucc k)⟩
  have htn : ¬ t ∈ˢ finiteSequences k := by
    intro h
    obtain ⟨n, _, hfn⟩ := mem_finiteSequences.mp h
    have hkr : k ∈ˢ ran t := mem_ran.mpr ⟨empty,
      kpair_mem_graph.mpr ⟨self_mem_vsucc empty, rfl⟩⟩
    exact hk.ordinal.not_mem_self (hfn.2.2 k hkr)
  obtain ⟨f, ⟨hf, hfn⟩, hmin⟩ := finiteOrdinalSequenceOrder_class_least
    (fun f => IsFiniteOrdinalSequence f ∧ ¬ f ∈ˢ finiteSequences k)
    (fun _ h => h.1) ⟨t, ht, htn⟩
  have hcf := finiteOrdinalSequenceCode_ordinal hf
  have hkn : ¬ finiteOrdinalSequenceCode f ∈ˢ k :=
    fun h => hfn ((finiteOrdinalSequenceCode_mem_iff hk hω hf).mp h)
  have hkcf : k ⊆ˢ finiteOrdinalSequenceCode f := by
    rcases hk.ordinal.trichotomy hcf with h | he | h
    · exact hcf.subset_of_mem h
    · exact he ▸ Subset.refl k
    · exact False.elim (hkn h)
  refine ⟨f, hf, ?_⟩
  apply ext
  intro g
  rw [mem_finiteSequencePredecessors hf]
  constructor
  · rintro ⟨hg, hgf⟩
    apply Classical.byContradiction
    intro hgn
    rcases hmin g ⟨hg, hgn⟩ with he | hfg
    · subst g
      exact hcf.not_mem_self hgf
    · exact hcf.not_mem_self (hcf.transitive _ _ hgf hfg)
  · intro hg
    have hgO := finiteOrdinalSequence_of_mem hk.ordinal hg
    exact ⟨hgO, hkcf _ ((finiteOrdinalSequenceCode_mem_iff hk hω hgO).mpr hg)⟩

/-!
## The bounded order type is the cardinal itself

An injection into $\kappa$ is already supplied by the code graph, and
one-entry sequences inject $\kappa$ back. Thus the finite sequences in
$\kappa$ have cardinality $\kappa$. To identify the **order type** as
well, use the increasing code map: it bounds that order type by
$\kappa$. A strictly smaller ordinal of the same cardinality would
contradict the initiality of $\kappa$. Therefore the type is exactly
$\kappa$, as required by Exercise 3.6.

<details class="proof" markdown="1">
<summary>Solution, part 3: the exact order type</summary>

The code assignment is injective and maps the bounded carrier into
$\kappa$, so Replacement makes an internal injection. The assignment
$x\mapsto\langle x\rangle$ gives an injection in the reverse direction.
Cantor–Bernstein yields an internal bijection.

Let $\tau$ be the order type of the bounded carrier under the global
comparison. The increasing-code comparison theorem gives
$\tau\leq\kappa$. The order-type isomorphism and the cardinality
bijection make $\tau$ equinumerous with $\kappa$. If
$\tau<\kappa$, this would inject the cardinal $\kappa$ into a smaller
ordinal. Thus $\tau=\kappa$.

</details>
-/

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p.34, cardinality consequence.
**Statement:** The finite sequences of an infinite cardinal are equinumerous
with that cardinal. **Proof:** The ordinal-code graph injects into the
cardinal, one-entry graphs inject back, and Cantor–Bernstein applies.
**Formalization:** Both injections act on the internal sequence carrier. -/
theorem finiteSequences_infinite_cardinal {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) : EquinumerousSets (finiteSequences k) k := by
  apply cantor_bernstein _ (cardinalLE_finiteSequences k)
  refine ⟨graph (finiteSequences k) finiteOrdinalSequenceCode, graph_isInjectionFrom ?_ ?_⟩
  · intro f hf
    exact (finiteOrdinalSequenceCode_mem_iff hk hω (finiteOrdinalSequence_of_mem hk.ordinal hf)).mpr hf
  · intro f g hf hg he
    exact finiteOrdinalSequenceCode_injective
      (finiteOrdinalSequence_of_mem hk.ordinal hf) (finiteOrdinalSequence_of_mem hk.ordinal hg) he

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p.34, exact order-type claim.
**Statement:** The global code order on the finite sequences of an infinite
cardinal has order type exactly that cardinal.
**Proof:** The increasing code bounds the type above, while equal cardinality
and initiality rule out a smaller type.
**Formalization:** Identifies the ordinal order type, not only the size. -/
theorem finiteSequences_orderType {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) :
    orderType FiniteOrdinalSequenceOrder (finiteSequences k) = k := by
  have hW := finiteSequences_wellOrder hk.ordinal
  have hT := orderType_isOrdinal hW
  have hsub : orderType FiniteOrdinalSequenceOrder (finiteSequences k) ⊆ˢ k := by
    apply orderType_le_of_increasing_assignment hW hk.ordinal finiteOrdinalSequenceCode
    · intro f hf
      exact (finiteOrdinalSequenceCode_mem_iff hk hω (finiteOrdinalSequence_of_mem hk.ordinal hf)).mpr hf
    · exact fun _ _ _ _ h => h
  rcases (hT.subset_iff hk.ordinal).mp hsub with he | hlt
  · exact he
  · have hrep : EquinumerousSets (finiteSequences k)
        (orderType FiniteOrdinalSequenceOrder (finiteSequences k)) :=
      ⟨orderTypeMap FiniteOrdinalSequenceOrder (finiteSequences k),
        (orderTypeMap_isomorphism hW).1⟩
    exact False.elim (hk.not_cardinalLE_smaller hlt
      ((finiteSequences_infinite_cardinal hk hω).symm.trans hrep).cardinalLE)

/-- **Source:** Jech, Chapter 3, Exercise 3.6, p.34, indexed source form.
**Statement:** For every aleph, its finite sequences form a genuine initial
segment of the single class well-order and have exactly that aleph as
order type. **Proof:** Alephs are infinite cardinals, so apply the bounded
well-order, exact-type, and class-cut theorems.
**Formalization:** The same relation appears for every ordinal index. -/
theorem aleph_finiteSequences_initialSegment {a : V} (ha : IsOrdinal a) :
    IsWellOrderOn FiniteOrdinalSequenceOrder (finiteSequences (aleph a)) ∧
      orderType FiniteOrdinalSequenceOrder (finiteSequences (aleph a)) = aleph a ∧
      ∃ f, IsFiniteOrdinalSequence f ∧
        finiteSequencePredecessors f = finiteSequences (aleph a) :=
  ⟨finiteSequences_wellOrder (aleph_ordinal ha),
    finiteSequences_orderType (aleph_cardinal ha) (omega_subset_aleph ha),
    finiteSequences_initialSegment (aleph_cardinal ha) (omega_subset_aleph ha)⟩

/-!
## Exercise 3.8: finite subsets of an aleph

**Statement.** Show that the set of finite subsets of
$\aleph_\alpha$ has cardinality $\aleph_\alpha$.

A finite sequence records an ordering and may contain repetitions; its
range forgets both pieces of information. Every finite subset occurs as
such a range because a finite counting bijection enumerates it. This gives
a surjection from finite sequences onto finite subsets. The well-orderable
source lets us turn this into an injection back by least ordinal
preimages. Singletons give the opposite injection.

<details class="proof" markdown="1">
<summary>Solution</summary>

Exercise 3.6 identifies the finite-sequence set with the aleph. Compose
that bijection with the map taking a sequence to its range, obtaining a
surjection from the initial ordinal onto its finite-subset set. Choose
the least ordinal preimage of each finite subset; this is an explicitly
ordered selection, with an internal graph, and gives the upper cardinal
bound. The singleton map gives the lower bound. Cantor–Bernstein yields
the required bijection. No family of arbitrary enumerations of finite
subsets is chosen.

</details>
-/

/-- **Source:** Jech, Chapter 3, Exercise 3.8, p.34.
**Statement:** The finite subsets of an infinite cardinal are equinumerous
with that cardinal. **Proof:** The range projection from finite sequences
gives the upper bound by least ordinal preimages; singleton inclusion
gives the reverse bound.
**Formalization:** Reuses the explicit projection theorem and internal
finite-subset carrier from the countability development. -/
theorem finiteSubsets_infinite_cardinal {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) : EquinumerousSets (finiteSubsets k) k :=
  finiteSubsets_equinumerous_of_sequences hk.ordinal (EquinumerousSets.refl k)
    (finiteSequences_infinite_cardinal hk hω)

/-- **Source:** Jech, Chapter 3, Exercise 3.8 in aleph notation, p.34.
**Statement:** The finite subsets of each aleph have that aleph's cardinality.
**Proof:** Aleph values are infinite cardinal ordinals; specialize the
finite-subset theorem. **Formalization:** Matches the exact source formulation. -/
theorem aleph_finiteSubsets {a : V} (ha : IsOrdinal a) :
    EquinumerousSets (finiteSubsets (aleph a)) (aleph a) :=
  finiteSubsets_infinite_cardinal (aleph_cardinal ha) (omega_subset_aleph ha)

end Jech.Chapter03
