import Jech.Chapter02.CantorNormalForm

/-!
# Cantor normal form as internal finite sequences

## Returning from finite lists to set-coded sequences

The preceding proof produced a unique finite list of exponent/coefficient
pairs. The book writes two finite sequences with the same length. We now
construct those sequences as actual sets of ordered pairs, and prove
that the two representations contain exactly the same information.

The final theorem quantifies over an internal finite ordinal $n>0$ and
two function graphs $B,K$ with domain $n$. Their values are the exponents
and coefficients. A third internal function graph records the partial
sums. Its zero value is zero and its successor rule is

$$s(i+1)=s(i)+\omega^{B(i)}\cdot K(i)\qquad(i<n).$$

The final value $s(n)$ is the represented ordinal. This makes the
finite-sum equation explicit using internal sequences; existence of a
list expansion is a theorem used to construct the witnesses, not a
premise placed in the internal specification.

Our positions begin at zero, so $B(0)$ is the exponent denoted by
$\beta_1$ in the book. There are still exactly $n$ terms, with the last
term at position $n-1$ when $n>0$.
-/

namespace Jech.Chapter02

open ConLeche ConLeche.SetTheory Jech.Chapter01

universe u
variable {V : Type u} [SetTheory V]

/-!
### Finite positions have unique internal names

For a Lean natural number $m$, `vnat m` is the corresponding internal
von Neumann ordinal. Every member of the internal $\omega$ has such a
name. The name is unique, and membership between names agrees with the
usual strict comparison of natural numbers.

<details class="proof" markdown="1">
<summary>Proof of the finite-index correspondence</summary>

The construction of finite ordinals already shows that $m<n$ implies
$m\in n$ internally. If two distinct natural numbers named the same
ordinal, one would be smaller than the other and the common ordinal
would belong to itself. Ordinal irreflexivity excludes this. Likewise,
internal membership cannot correspond to equality or to the reverse
natural-number comparison. This proves both injectivity and the order
correspondence without an appeal to global Regularity.

We use the unique name to extend a natural-number assignment to the
internal finite domain, then apply the graph construction from Chapter 1.
Values outside that domain do not affect the graph.

</details>
-/

/-- **Source:** Jech, Chapters 1–2, finite ordinal positions and Theorem 2.26,
pp. 12, 20, 24. **Statement:** Internal names of natural numbers are equal
exactly when the natural numbers are equal.
**Proof:** A strict comparison of distinct names would force ordinal
self-membership. **Formalization:** Uses the proved ordinal irreflexivity
of finite ordinals, avoiding the upstream Regularity-based injectivity proof. -/
theorem finiteOrdinal_eq_iff {m n : Nat} : (vnat m : V) = vnat n ↔ m = n := by
  constructor
  · intro he
    rcases Nat.lt_trichotomy m n with hlt | heq | hgt
    · have hm := vnat_mem_vnat_of_lt (V := V) hlt
      rw [he] at hm
      exact ((ordinal_natural (vnat_mem_omega n)).not_mem_self hm).elim
    · exact heq
    · have hn := vnat_mem_vnat_of_lt (V := V) hgt
      rw [he] at hn
      exact ((ordinal_natural (vnat_mem_omega n)).not_mem_self hn).elim
  · exact fun he => congrArg vnat he

/-- **Source:** Jech, Chapters 1–2, finite ordinal ordering and Theorem 2.26,
pp. 12, 20, 24. **Statement:** Membership between internal finite ordinal
names is exactly strict comparison of the corresponding natural numbers.
**Proof:** Exclude equality and reverse comparison by ordinal irreflexivity
and asymmetry. **Formalization:** Preserves the order on sequence positions. -/
theorem finiteOrdinal_mem_iff {m n : Nat} : (vnat m : V) ∈ˢ vnat n ↔ m < n := by
  constructor
  · intro hm
    rcases Nat.lt_trichotomy m n with hlt | rfl | hgt
    · exact hlt
    · exact ((ordinal_natural (vnat_mem_omega m)).not_mem_self hm).elim
    · exact ((ordinal_natural (vnat_mem_omega n)).mem_asymm hm
        (vnat_mem_vnat_of_lt hgt)).elim
  · exact vnat_mem_vnat_of_lt

/-- **Source:** Jech, Chapter 2, positions in finite sequences, pp. 21, 24.
**Statement:** Every member of an internal finite ordinal is the name
of a uniquely bounded natural-number position.
**Proof:** It is a member of omega, hence has a natural name; the order
correspondence gives the bound. **Formalization:** This existence form is
used to cover every internal input of the constructed graphs. -/
theorem mem_finiteOrdinal_iff {x : V} {n : Nat} :
    x ∈ˢ (vnat n : V) ↔ ∃ m : Nat, m < n ∧ x = vnat m := by
  constructor
  · intro hx
    have hxO := omega_transitive (vnat n) x (vnat_mem_omega n) hx
    obtain ⟨m, rfl⟩ := mem_omega_iff.mp hxO
    exact ⟨m, finiteOrdinal_mem_iff.mp hx, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact finiteOrdinal_mem_iff.mpr hm

private noncomputable def finiteIndex (x : V) : Nat := by
  classical
  exact if h : ∃ n : Nat, x = vnat n then Classical.choose h else 0

private theorem finiteIndex_vnat (n : Nat) : finiteIndex (vnat n : V) = n := by
  classical
  have he : ∃ m : Nat, (vnat n : V) = vnat m := ⟨n, rfl⟩
  rw [finiteIndex, dite_eq_left he]
  exact (finiteOrdinal_eq_iff.mp (Classical.choose_spec he)).symm

/-- **Source:** Jech, Chapter 2, finite-sequence representation for
Theorem 2.26, pp. 21, 24. **Definition:** The internal graph of a finite
natural-number assignment has the corresponding finite ordinal as domain.
**Rationale:** Only the first `n` values are retained in this graph.
**Formalization:** The auxiliary index conversion is uniquely determined
on the domain, and Replacement constructs the actual set of pairs. -/
noncomputable def codeFiniteFunction (n : Nat) (F : Nat → V) : V :=
  graph (vnat n) (fun x => F (finiteIndex x))

/-- **Source:** Jech, Chapter 2, finite sequences in Theorem 2.26, pp. 21, 24.
**Statement:** The finite-assignment code is a sequence of the exact
internal finite length. **Proof:** Apply the graph domain and functionality
theorems and ordinalhood of finite ordinals.
**Formalization:** This is an internal function graph, not a Lean list. -/
theorem codeFiniteFunction_sequence (n : Nat) (F : Nat → V) :
    IsSequence (codeFiniteFunction n F) (vnat n) :=
  ⟨ordinal_natural (vnat_mem_omega n), graph_isFunction _ _, dom_graph _ _⟩

/-- **Source:** Jech, Chapter 2, finite-sequence representation for
Theorem 2.26, p. 24. **Statement:** At each valid position the internal
code evaluates to the original assigned value.
**Proof:** Evaluate the graph and use uniqueness of the finite ordinal name.
**Formalization:** This proves pointwise preservation by the representation. -/
theorem codeFiniteFunction_value (n : Nat) (F : Nat → V) {i : Nat} (hi : i < n) :
    value (codeFiniteFunction n F) (vnat i) = F i := by
  unfold codeFiniteFunction
  rw [value_graph_on _ _ (vnat_mem_vnat_of_lt hi), finiteIndex_vnat]

/-- **Source:** Jech, Chapter 2, uniqueness of finite sequences in
Theorem 2.26, pp. 21, 24. **Statement:** Two internal sequences of the
same finite length are equal if they agree at all named positions.
**Proof:** Every domain member has a bounded natural name; apply function
extensionality. **Formalization:** Establishes equality of the entire graphs. -/
theorem finiteSequence_ext {n : Nat} {f g : V}
    (hf : IsSequence f (vnat n)) (hg : IsSequence g (vnat n))
    (he : ∀ i, i < n → value f (vnat i) = value g (vnat i)) : f = g := by
  apply function_ext hf.2.1 hg.2.1 (hf.2.2.trans hg.2.2.symm)
  intro x hx
  have hxN : x ∈ˢ (vnat n : V) := hf.2.2 ▸ hx
  obtain ⟨i, hi, rfl⟩ := mem_finiteOrdinal_iff.mp hxN
  exact he i hi

/-- **Source:** Jech, Chapter 2, finite-sequence representation for
Theorem 2.26, p. 24. **Statement:** Coding the values of an existing
finite sequence recovers that exact sequence.
**Proof:** Both graphs have the same domain and agree at every position.
**Formalization:** This is the reverse direction of the representation map. -/
theorem codeFiniteFunction_recover {n : Nat} {f : V}
    (hf : IsSequence f (vnat n)) :
    codeFiniteFunction n (fun i => value f (vnat i)) = f :=
  finiteSequence_ext (codeFiniteFunction_sequence n _) hf
    (fun _ hi => codeFiniteFunction_value n _ hi)

/-!
### Order and finite sums survive the conversion

Normalization has a position-based formulation: every entry has the
required exponent and coefficient, and the exponent at a later position
is strictly below the exponent at an earlier position. This is equivalent
to the tail formulation used in the list proof.

An initial part of a normalized expansion is normalized. Its value is
a partial sum, and appending the next term adds that term on the right.
The following elementary list facts justify the finite partial-sum graph
used in the internal statement.

<details class="proof" markdown="1">
<summary>Proof of the position and partial-sum facts</summary>

For normalization, the leading entry has the required properties and
precedes every later exponent; repeat the same argument in the tail.
Conversely, the conditions at every position give these leading and
tail conditions by induction on the length. Restricting to an initial
part preserves all the comparisons and all the entry properties.

For the sum law, induct on the first list. The empty-list case uses
$0+\alpha=\alpha$. At a nonempty list, the induction hypothesis
identifies the tail sum, and associativity of ordinal addition moves
the parentheses. Taking the first $i+1$ entries is taking the first
$i$ entries and appending the entry at position $i$, so this law is
exactly the successor rule for partial sums.

</details>
-/

/-- **Source:** Jech, Chapter 2, decreasing exponent requirement in
Theorem 2.26, p. 24. **Statement:** Exponents of a normalized list decrease
between every earlier and later term.
**Proof:** The head precedes every tail exponent, and induction handles
pairs within the tail. **Formalization:** Uses the standard finite-list
pairwise relation to connect to indexed comparisons. -/
theorem cantorTerms_pairwise {ts : List (V × V)} (ht : IsCantorTerms ts) :
    List.Pairwise (fun t s : V × V => s.1 ∈ˢ t.1) ts := by
  induction ts with
  | nil => exact List.Pairwise.nil
  | cons t ts ih =>
    obtain ⟨b, k⟩ := t
    exact List.pairwise_cons.mpr ⟨ht.2.2.2.2, ih ht.2.2.2.1⟩

/-- **Source:** Jech, Chapter 2, normalization requirements in
Theorem 2.26, p. 24. **Statement:** Valid individual terms and pairwise
decreasing exponents imply the recursive normalization predicate.
**Proof:** Separate the leading entry and induct on the tail.
**Formalization:** Supplies the converse needed to decode internal sequences. -/
theorem cantorTerms_of_members_pairwise {ts : List (V × V)}
    (hm : ∀ t, t ∈ ts → IsOrdinal t.1 ∧ t.2 ∈ˢ omega ∧ t.2 ≠ empty)
    (hp : List.Pairwise (fun t s : V × V => s.1 ∈ˢ t.1) ts) : IsCantorTerms ts := by
  induction ts with
  | nil => exact True.intro
  | cons t ts ih =>
    obtain ⟨b, k⟩ := t
    have hhead := hm (b, k) List.mem_cons_self
    obtain ⟨hbound, htail⟩ := List.pairwise_cons.mp hp
    exact ⟨hhead.1, hhead.2.1, hhead.2.2,
      ih (fun s hs => hm s (List.mem_cons_of_mem _ hs)) htail, hbound⟩

/-- **Source:** Jech, Chapter 2, partial expansions in Theorem 2.26, p. 24.
**Statement:** Every finite initial part of a normalized expansion is
normalized. **Proof:** Induct on the requested prefix length and the list.
**Formalization:** The prefix may be the whole list or the empty list. -/
theorem cantorTerms_take {ts : List (V × V)} (ht : IsCantorTerms ts) (n : Nat) :
    IsCantorTerms (ts.take n) := by
  induction n generalizing ts with
  | zero => exact True.intro
  | succ n ih =>
    cases ts with
    | nil => exact True.intro
    | cons t ts =>
      obtain ⟨b, k⟩ := t
      exact ⟨ht.1, ht.2.1, ht.2.2.1, ih ht.2.2.2.1,
        fun s hs => ht.2.2.2.2 s (List.mem_of_mem_take hs)⟩

/-- **Source:** Jech, Chapter 2, finite ordinal sums in Theorem 2.26,
p. 24. **Statement:** The value of concatenated normalized lists is the
sum of their values in that order.
**Proof:** Induct on the first list and use associativity of ordinal addition.
**Formalization:** The concatenated list need not itself be normalized;
the equality concerns its arithmetic value. -/
theorem cantorValue_append {ts us : List (V × V)} (ht : IsCantorTerms ts)
    (hu : IsCantorTerms us) :
    cantorValue (ts ++ us) = ordinalAdd (cantorValue ts) (cantorValue us) := by
  induction ts with
  | nil => exact (ordinalAdd_zero_left (cantorValue_ordinal hu)).symm
  | cons t ts ih =>
    obtain ⟨b, k⟩ := t
    change ordinalAdd (ordinalMul (ordinalPower omega b) k) (cantorValue (ts ++ us)) =
      ordinalAdd (ordinalAdd (ordinalMul (ordinalPower omega b) k) (cantorValue ts))
        (cantorValue us)
    rw [ih ht.2.2.2.1]
    exact ordinalAdd_assoc
      (ordinal_mul (ordinal_power ordinal_omega ht.1) (ordinal_natural ht.2.1))
      (cantorValue_ordinal ht.2.2.2.1) (cantorValue_ordinal hu)

/-- **Source:** Jech, Chapter 2, partial sums in Theorem 2.26, p. 24.
**Statement:** The next prefix value adds the next omega-power term to
the preceding prefix value.
**Proof:** Express the longer prefix as a concatenation with one term and
apply the finite-sum concatenation law.
**Formalization:** This is the recurrence later witnessed by an internal graph. -/
theorem cantorValue_take_succ {ts : List (V × V)} (ht : IsCantorTerms ts)
    {i : Nat} (hi : i < ts.length) :
    cantorValue (ts.take (i + 1)) = ordinalAdd (cantorValue (ts.take i))
      (ordinalMul (ordinalPower omega ts[i].1) ts[i].2) := by
  have hm := cantorTerms_member ht (List.getElem_mem hi)
  have hs : IsCantorTerms [ts[i]] :=
    ⟨hm.1, hm.2.1, hm.2.2, True.intro, fun _ h => (List.not_mem_nil h).elim⟩
  rw [List.take_succ_eq_append_getElem hi, cantorValue_append (cantorTerms_take ht i) hs]
  change ordinalAdd _ (ordinalAdd _ empty) = _
  rw [ordinalAdd_zero]
  rfl

/-!
## The two coefficient graphs and their partial sums

For a finite term list, form one graph containing its exponents and
another containing its coefficients. Both have the internal finite
ordinal equal to the list length as domain. At each position their
values are exactly the corresponding entry of the list.

The partial-sum graph has one more position. At position $i$ it records
the value of the first $i$ terms, so it begins at zero and ends at the
value of the whole expansion. The prefix-sum law proved above verifies
its successor equation.

Conversely, read the entries of any two internal sequences of the same
finite length into a list. Re-encoding that list recovers both original
graphs, by function extensionality. This rules out losing information
when passing between the representations.
-/

/-- **Source:** Jech, Chapter 2, exponent sequence in Theorem 2.26, p. 24.
**Definition:** The exponent graph lists the first coordinates of the
finite expansion on its internal finite domain.
**Rationale:** It represents the book's sequence of exponents.
**Formalization:** The fallback entry is used only outside the domain. -/
noncomputable def cantorExponentSequence (ts : List (V × V)) : V :=
  codeFiniteFunction ts.length (fun i => (ts.getD i (empty, empty)).1)

/-- **Source:** Jech, Chapter 2, coefficient sequence in Theorem 2.26, p. 24.
**Definition:** The coefficient graph lists the second coordinates of the
expansion on the same internal finite domain as its exponents.
**Rationale:** Matching domains preserve the pairing of each term.
**Formalization:** This is a set-coded function in the original universe. -/
noncomputable def cantorCoefficientSequence (ts : List (V × V)) : V :=
  codeFiniteFunction ts.length (fun i => (ts.getD i (empty, empty)).2)

/-- **Source:** Jech, Chapter 2, finite exponent sequence in Theorem 2.26,
p. 24. **Statement:** The exponent graph has exactly the finite list length
as its internal domain. **Proof:** Use the finite-assignment graph theorem.
**Formalization:** Includes functionality and ordinalhood of the domain. -/
theorem cantorExponentSequence_sequence (ts : List (V × V)) :
    IsSequence (cantorExponentSequence ts) (vnat ts.length) :=
  codeFiniteFunction_sequence _ _

/-- **Source:** Jech, Chapter 2, finite coefficient sequence in Theorem 2.26,
p. 24. **Statement:** The coefficient graph has the same exact internal
finite length as the expansion. **Proof:** Use the finite-assignment graph
theorem. **Formalization:** Exponent and coefficient positions coincide. -/
theorem cantorCoefficientSequence_sequence (ts : List (V × V)) :
    IsSequence (cantorCoefficientSequence ts) (vnat ts.length) :=
  codeFiniteFunction_sequence _ _

/-- **Source:** Jech, Chapter 2, exponent positions in Theorem 2.26, p. 24.
**Statement:** The exponent graph evaluates to the list entry's exponent
at every valid position. **Proof:** Evaluate the finite graph and the
in-bounds list lookup. **Formalization:** The natural position is explicitly
converted to its internal finite ordinal. -/
theorem cantorExponentSequence_value {ts : List (V × V)} {i : Nat}
    (hi : i < ts.length) :
    value (cantorExponentSequence ts) (vnat i) = ts[i].1 := by
  unfold cantorExponentSequence
  rw [codeFiniteFunction_value _ _ hi]
  exact congrArg Prod.fst (List.getElem_eq_getD (h := hi) (empty, empty)).symm

/-- **Source:** Jech, Chapter 2, coefficient positions in Theorem 2.26,
p. 24. **Statement:** The coefficient graph evaluates to the corresponding
list coefficient at every valid position.
**Proof:** Evaluate the finite graph and its in-bounds list lookup.
**Formalization:** Proves exact preservation of each internal coefficient. -/
theorem cantorCoefficientSequence_value {ts : List (V × V)} {i : Nat}
    (hi : i < ts.length) :
    value (cantorCoefficientSequence ts) (vnat i) = ts[i].2 := by
  unfold cantorCoefficientSequence
  rw [codeFiniteFunction_value _ _ hi]
  exact congrArg Prod.snd (List.getElem_eq_getD (h := hi) (empty, empty)).symm

/-- **Source:** Jech, Chapter 2, finite-sequence representation of
Theorem 2.26, p. 24. **Definition:** Decode two equal-length internal
sequences into the finite list of their paired values.
**Rationale:** This supplies the reverse map to the two graph constructors.
**Formalization:** Every position is read through internal function evaluation. -/
noncomputable def decodeCantorTerms (n : Nat) (B K : V) : List (V × V) :=
  List.ofFn (fun i : Fin n => (value B (vnat i.val), value K (vnat i.val)))

/-- **Source:** Jech, Chapter 2, finite length in Theorem 2.26, p. 24.
**Statement:** Decoding reads exactly the given number of positions.
**Proof:** The list of values of a function on `Fin n` has length `n`.
**Formalization:** Connects the proof-level finite length to the internal domain. -/
theorem decodeCantorTerms_length (n : Nat) (B K : V) :
    (decodeCantorTerms n B K).length = n := List.length_ofFn

/-- **Source:** Jech, Chapter 2, finite positions in Theorem 2.26, p. 24.
**Statement:** Each decoded entry is the pair of original sequence values
at that position. **Proof:** Evaluate the list made from a finite function.
**Formalization:** This states exact decoding, including both coordinates. -/
theorem decodeCantorTerms_get (n : Nat) (B K : V) {i : Nat} (hi : i < n) :
    (decodeCantorTerms n B K)[i]'(by rw [decodeCantorTerms_length]; exact hi) =
      (value B (vnat i), value K (vnat i)) := by
  unfold decodeCantorTerms
  rw [List.getElem_ofFn]

/-- **Source:** Jech, Chapter 2, representation agreement for Theorem 2.26,
p. 24. **Statement:** Decoding the exponent and coefficient graphs of a
list recovers that same list. **Proof:** Compare lengths and each indexed
entry using the graph evaluation identities.
**Formalization:** This proves one round trip of the representation bridge. -/
theorem decodeCantorTerms_encode (ts : List (V × V)) :
    decodeCantorTerms ts.length (cantorExponentSequence ts) (cantorCoefficientSequence ts) = ts := by
  apply List.ext_getElem (decodeCantorTerms_length _ _ _)
  intro i _ hi
  rw [decodeCantorTerms_get _ _ _ hi, cantorExponentSequence_value hi,
    cantorCoefficientSequence_value hi]

/-- **Source:** Jech, Chapter 2, representation agreement for Theorem 2.26,
p. 24. **Statement:** Re-encoding the exponents read from an internal
finite sequence recovers its exact graph.
**Proof:** Use the decoded entry formula and finite-sequence extensionality.
**Formalization:** Functionality and the exact domain are explicit premises. -/
theorem decodeCantorTerms_exponents {n : Nat} {B K : V}
    (hB : IsSequence B (vnat n)) :
    cantorExponentSequence (decodeCantorTerms n B K) = B := by
  have hs : IsSequence (cantorExponentSequence (decodeCantorTerms n B K)) (vnat n) := by
    simpa only [decodeCantorTerms_length] using
      cantorExponentSequence_sequence (decodeCantorTerms n B K)
  apply finiteSequence_ext hs hB
  intro i hi
  have hil : i < (decodeCantorTerms n B K).length := by
    rw [decodeCantorTerms_length]
    exact hi
  rw [cantorExponentSequence_value hil, decodeCantorTerms_get n B K hi]

/-- **Source:** Jech, Chapter 2, representation agreement for Theorem 2.26,
p. 24. **Statement:** Re-encoding the coefficients read from an internal
finite sequence recovers its exact graph.
**Proof:** Use the decoded entry formula and finite-sequence extensionality.
**Formalization:** No values outside the finite domain are compared. -/
theorem decodeCantorTerms_coefficients {n : Nat} {B K : V}
    (hK : IsSequence K (vnat n)) :
    cantorCoefficientSequence (decodeCantorTerms n B K) = K := by
  have hs : IsSequence (cantorCoefficientSequence (decodeCantorTerms n B K)) (vnat n) := by
    simpa only [decodeCantorTerms_length] using
      cantorCoefficientSequence_sequence (decodeCantorTerms n B K)
  apply finiteSequence_ext hs hK
  intro i hi
  have hil : i < (decodeCantorTerms n B K).length := by
    rw [decodeCantorTerms_length]
    exact hi
  rw [cantorCoefficientSequence_value hil, decodeCantorTerms_get n B K hi]

/-- **Source:** Jech, Chapter 2, finite sum in Theorem 2.26, p. 24.
**Definition:** An internal finite sum is witnessed by a partial-sum
function on the successor of the length, beginning at zero, adding the
specified term at each successor, and ending at the stated value.
**Rationale:** This expresses the displayed expansion wholly through
internal sets and functions. **Formalization:** No external list occurs
in this predicate. -/
def IsFiniteCantorSum (a n B K : V) : Prop :=
  ∃ s : V, IsSequence s (vsucc n) ∧ value s empty = empty ∧
    (∀ i, i ∈ˢ n → value s (vsucc i) =
      ordinalAdd (value s i) (ordinalMul (ordinalPower omega (value B i)) (value K i))) ∧
    value s n = a

/-- **Source:** Jech, Chapter 2, finite partial sums in Theorem 2.26, p. 24.
**Definition:** The partial-sum graph records the value of each prefix,
including the empty prefix and the whole list.
**Rationale:** Its length is one more than the number of terms.
**Formalization:** Replacement forms one actual function graph. -/
noncomputable def cantorPartialSums (ts : List (V × V)) : V :=
  codeFiniteFunction (ts.length + 1) (fun i => cantorValue (ts.take i))

/-- **Source:** Jech, Chapter 2, finite partial sums in Theorem 2.26, p. 24.
**Statement:** The partial-sum graph has domain the successor of the
term-sequence length. **Proof:** Use the finite graph's exact-domain theorem.
**Formalization:** Includes the initial zero and final value positions. -/
theorem cantorPartialSums_sequence (ts : List (V × V)) :
    IsSequence (cantorPartialSums ts) (vsucc (vnat ts.length)) :=
  codeFiniteFunction_sequence _ _

/-- **Source:** Jech, Chapter 2, finite partial sums in Theorem 2.26, p. 24.
**Statement:** A partial-sum value is the value of precisely that prefix.
**Proof:** Evaluate the finite graph at the named position.
**Formalization:** The final position is allowed, unlike a term position. -/
theorem cantorPartialSums_value (ts : List (V × V)) {i : Nat} (hi : i ≤ ts.length) :
    value (cantorPartialSums ts) (vnat i) = cantorValue (ts.take i) :=
  codeFiniteFunction_value _ _ (Nat.lt_succ_of_le hi)

/-- **Source:** Jech, Chapter 2, finite-sum equation in Theorem 2.26, p. 24.
**Statement:** The value of a normalized list is the internal finite sum
of its encoded exponent and coefficient sequences.
**Proof:** The prefix-value graph satisfies the initial, successor, and
final equations. **Formalization:** Constructs the internal partial-sum
witness required by the list-free sum predicate. -/
theorem cantorSequence_sum {ts : List (V × V)} (ht : IsCantorTerms ts) :
    IsFiniteCantorSum (cantorValue ts) (vnat ts.length)
      (cantorExponentSequence ts) (cantorCoefficientSequence ts) := by
  refine ⟨cantorPartialSums ts, cantorPartialSums_sequence ts, ?_, ?_, ?_⟩
  · change value (cantorPartialSums ts) (vnat 0) = empty
    rw [cantorPartialSums_value ts (Nat.zero_le _)]
    rfl
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_finiteOrdinal_iff.mp hx
    change value (cantorPartialSums ts) (vnat (i + 1)) = _
    rw [cantorPartialSums_value ts (Nat.succ_le_iff.mpr hi),
      cantorPartialSums_value ts (Nat.le_of_lt hi), cantorExponentSequence_value hi,
      cantorCoefficientSequence_value hi]
    exact cantorValue_take_succ ht hi
  · rw [cantorPartialSums_value ts (Nat.le_refl _), List.take_length]

/-- **Source:** Jech, Chapter 2, value of a finite expansion in
Theorem 2.26, p. 24. **Statement:** The internal partial-sum recurrence
determines a unique final value for fixed finite exponent and coefficient
sequences. **Proof:** Finite induction equates every partial sum, hence
the final ones. **Formalization:** The result is independent of the chosen
partial-sum witness and assumes no list representation. -/
theorem finiteCantorSum_unique {a b n B K : V} (hn : n ∈ˢ omega)
    (ha : IsFiniteCantorSum a n B K) (hb : IsFiniteCantorSum b n B K) : a = b := by
  obtain ⟨N, rfl⟩ := mem_omega_iff.mp hn
  obtain ⟨s, _, hs0, hsstep, hsN⟩ := ha
  obtain ⟨t, _, ht0, htstep, htN⟩ := hb
  have he : ∀ i : Nat, i ≤ N → value s (vnat i) = value t (vnat i) := by
    intro i
    induction i with
    | zero => exact fun _ => hs0.trans ht0.symm
    | succ i ih =>
      intro hi
      have hilt : i < N := Nat.lt_of_succ_le hi
      change value s (vsucc (vnat i)) = value t (vsucc (vnat i))
      rw [hsstep _ (vnat_mem_vnat_of_lt hilt), htstep _ (vnat_mem_vnat_of_lt hilt),
        ih (Nat.le_of_lt hilt)]
  exact hsN.symm.trans ((he N (Nat.le_refl N)).trans htN)

/-!
## The internal normal-form specification

An internal normal form for $\alpha$ consists of a positive finite
ordinal $n$, two sequences $B,K$ with domain $n$, and the following
conditions:

* Every $B(i)$ is an ordinal.
* Every $K(i)$ is a nonzero member of $\omega$.
* If $i<j<n$, then $B(j)<B(i)$.
* An internal partial-sum sequence satisfies the displayed recurrence
  and has final value $\alpha$.

These are direct conditions on the textbook objects. In particular, the
definition does not say that a list expansion already exists. We prove
that it is equivalent to encoding a normalized list of the stated value.

<details class="proof" markdown="1">
<summary>Proof of the equivalence of representations</summary>

Starting with a nonempty normalized list, its two graph codes have the
same positive finite domain. Evaluation preserves every entry, and the
position-order correspondence transfers the decreasing-exponent
condition. The prefix-value graph witnesses the internal sum equation.

Conversely, let $n,B,K$ satisfy the internal specification. Write the
finite ordinal $n$ as the unique natural name of its length, and decode
the two sequences at all positions. Their entry conditions and their
strict comparisons make the resulting list normalized. Its two graph
codes recover $B$ and $K$ exactly. Its prefix-value graph and the
given partial-sum graph obey the same finite recurrence, so uniqueness
of the final sum identifies its list value with $\alpha$. Positive
length makes the decoded list nonempty.

</details>
-/

/-- **Source:** Jech, Chapter 2, Theorem 2.26, p. 24.
**Definition:** An internal Cantor normal form has positive finite length,
ordinal exponents, positive finite coefficients, decreasing exponents, and
the stated internal finite-sum value.
**Rationale:** These are exactly the textbook expansion requirements.
**Formalization:** Every parameter is an internal set; the definition
contains no lists and no assumption of a preexisting expansion. -/
structure IsSetCantorNormalForm (a n B K : V) : Prop where
  /-- The common sequence domain is a finite ordinal. -/
  finite : n ∈ˢ omega
  /-- There is at least one term. -/
  positive : n ≠ empty
  /-- The exponent graph has precisely that domain. -/
  exponents : IsSequence B n
  /-- The coefficient graph has precisely the same domain. -/
  coefficients : IsSequence K n
  /-- Each term has an ordinal exponent and a positive finite coefficient. -/
  terms : ∀ i, i ∈ˢ n → IsOrdinal (value B i) ∧
    value K i ∈ˢ omega ∧ value K i ≠ empty
  /-- Every later exponent is strictly smaller than every earlier exponent. -/
  decreasing : ∀ i, i ∈ˢ n → ∀ j, j ∈ˢ n → i ∈ˢ j → value B j ∈ˢ value B i
  /-- An actual internal partial-sum graph witnesses the expansion equation. -/
  sum : IsFiniteCantorSum a n B K

/-- **Source:** Jech, Chapter 2, set-coded form of Theorem 2.26, p. 24.
**Statement:** Encoding a nonempty normalized expansion gives an internal
normal form with exactly the same value.
**Proof:** Transfer its term properties and pairwise order to all internal
positions, and use the constructed partial-sum witness.
**Formalization:** Constructs the actual finite sequence graphs required
by the internal specification. -/
theorem cantorSequence_normalForm {a : V} {ts : List (V × V)}
    (ht : IsCantorNormalForm a ts) (hne : ts ≠ []) :
    IsSetCantorNormalForm a (vnat ts.length)
      (cantorExponentSequence ts) (cantorCoefficientSequence ts) := by
  refine ⟨vnat_mem_omega _, ?_, cantorExponentSequence_sequence ts,
    cantorCoefficientSequence_sequence ts, ?_, ?_, ?_⟩
  · exact ne_empty_of_mem (vnat_mem_vnat_of_lt (V := V)
      (List.length_pos_iff.mpr hne))
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_finiteOrdinal_iff.mp hx
    rw [cantorExponentSequence_value hi, cantorCoefficientSequence_value hi]
    exact cantorTerms_member ht.1 (List.getElem_mem hi)
  · intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_finiteOrdinal_iff.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_finiteOrdinal_iff.mp hy
    rw [cantorExponentSequence_value hi, cantorExponentSequence_value hj]
    exact List.pairwise_iff_getElem.mp (cantorTerms_pairwise ht.1)
      i j hi hj (finiteOrdinal_mem_iff.mp hxy)
  · rw [← ht.2]
    exact cantorSequence_sum ht.1

/-- **Source:** Jech, Chapter 2, representation bridge for Theorem 2.26,
p. 24. **Statement:** Decoding an internal normal form gives a normalized
finite term list. **Proof:** Its terms satisfy the required entry
conditions and every pair of indexed exponents decreases.
**Formalization:** No list normalization is assumed of the internal input. -/
theorem IsSetCantorNormalForm.decode_terms {a B K : V} {n : Nat}
    (h : IsSetCantorNormalForm a (vnat n) B K) :
    IsCantorTerms (decodeCantorTerms n B K) := by
  apply cantorTerms_of_members_pairwise
  · intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact h.terms (vnat i.val) (vnat_mem_vnat_of_lt i.isLt)
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have hiN : i < n := by simpa only [decodeCantorTerms_length] using hi
    have hjN : j < n := by simpa only [decodeCantorTerms_length] using hj
    rw [decodeCantorTerms_get n B K hiN, decodeCantorTerms_get n B K hjN]
    exact h.decreasing (vnat i) (vnat_mem_vnat_of_lt hiN)
      (vnat j) (vnat_mem_vnat_of_lt hjN) (vnat_mem_vnat_of_lt hij)

/-- **Source:** Jech, Chapter 2, representation bridge for Theorem 2.26,
p. 24. **Statement:** The decoded list has the value specified by the
internal normal form. **Proof:** Its encoded sequences recover the
original graphs, so both sum witnesses obey the same finite recurrence.
**Formalization:** Uses the internal sum equation to prove the value
identity; it is not included as a decoding assumption. -/
theorem IsSetCantorNormalForm.decode_value {a B K : V} {n : Nat}
    (h : IsSetCantorNormalForm a (vnat n) B K) :
    cantorValue (decodeCantorTerms n B K) = a := by
  have hs := cantorSequence_sum h.decode_terms
  rw [decodeCantorTerms_length, decodeCantorTerms_exponents h.exponents,
    decodeCantorTerms_coefficients h.coefficients] at hs
  exact (finiteCantorSum_unique h.finite h.sum hs).symm

/-- **Source:** Jech, Chapter 2, precise finite-sequence/list bridge for
Theorem 2.26, p. 24. **Statement:** The internal normal-form specification
is equivalent to being the exact graph encoding of a nonempty normalized
list with the specified value.
**Proof:** Encode in one direction; decode, reconstruct both graphs, and
identify partial sums in the other. **Formalization:** Establishes full
equivalence, including length and both entire function graphs. -/
theorem setCantorNormalForm_iff {a n B K : V} :
    IsSetCantorNormalForm a n B K ↔
      ∃ ts : List (V × V), IsCantorNormalForm a ts ∧ ts ≠ [] ∧
        n = vnat ts.length ∧ B = cantorExponentSequence ts ∧
        K = cantorCoefficientSequence ts := by
  constructor
  · intro h
    obtain ⟨N, rfl⟩ := mem_omega_iff.mp h.finite
    have hne : decodeCantorTerms N B K ≠ [] := by
      intro he
      have hN0 : N = 0 := by
        rw [← decodeCantorTerms_length N B K, he]
        rfl
      apply h.positive
      rw [hN0]
      rfl
    refine ⟨decodeCantorTerms N B K, ⟨h.decode_terms, h.decode_value⟩, hne, ?_,
      (decodeCantorTerms_exponents h.exponents).symm,
      (decodeCantorTerms_coefficients h.coefficients).symm⟩
    rw [decodeCantorTerms_length]
  · rintro ⟨ts, ht, hne, rfl, rfl, rfl⟩
    exact cantorSequence_normalForm ht hne

/-!
## Theorem 2.26 with internal sequences

**Theorem.** For every nonzero ordinal $\alpha$, there are a unique
positive finite length $n$ and unique exponent and coefficient sequences
$B,K$ with domain $n$ satisfying the internal normal-form specification.
The leading exponent also satisfies $B(0)\leq\alpha$.

Uniqueness means equality of the length and of both complete function
graphs. It therefore includes equality of every exponent and coefficient.
The partial-sum witness supplies the ordinary left-associated finite
sum, while the concatenation law identifies it with the ordered finite
sum used in the list proof.

<details class="proof" markdown="1">
<summary>Proof of the internal theorem</summary>

The preceding module gives a nonempty normalized list for $\alpha$.
Encode its two coordinates and its partial sums to obtain an internal
normal form. The leading-power lower bound and
$\beta\leq\omega^\beta$ prove that its first exponent is at most
$\alpha$.

For uniqueness, decode any two proposed internal forms. Both decoded
lists are normalized and have value $\alpha$, so the list uniqueness
theorem identifies them. Their equal lengths give equal internal domains,
and re-encoding the equal lists identifies the two exponent graphs and
the two coefficient graphs. This proves uniqueness directly for the
set-coded textbook objects.

</details>
-/

/-- **Source:** Jech, Chapter 2, uniqueness in Theorem 2.26, p. 24.
**Statement:** Two internal Cantor normal forms for the same ordinal have
equal lengths, equal exponent graphs, and equal coefficient graphs.
**Proof:** Decode both to normalized lists, apply list uniqueness, and
use the exact reconstruction identities.
**Formalization:** This is uniqueness of the internal textbook objects. -/
theorem IsSetCantorNormalForm.unique {a n B K m C L : V}
    (h : IsSetCantorNormalForm a n B K) (g : IsSetCantorNormalForm a m C L) :
    n = m ∧ B = C ∧ K = L := by
  obtain ⟨ts, ht, _, hn, hB, hK⟩ := setCantorNormalForm_iff.mp h
  obtain ⟨us, hu, _, hm, hC, hL⟩ := setCantorNormalForm_iff.mp g
  have he := cantor_expansion_unique ht.1 hu.1 (ht.2.trans hu.2.symm)
  subst us
  exact ⟨hn.trans hm.symm, hB.trans hC.symm, hK.trans hL.symm⟩

/-- **Source:** Jech, Chapter 2, leading-exponent bound in Theorem 2.26,
p. 24. **Statement:** The first exponent of an internal normal form is
at most the ordinal represented.
**Proof:** Decode the first term, use its leading-power lower bound, and
apply extensivity of omega exponentiation.
**Formalization:** The first internal position is zero, corresponding to
the book's subscript one. -/
theorem IsSetCantorNormalForm.leading_exponent_le {a n B K : V}
    (h : IsSetCantorNormalForm a n B K) : value B empty ⊆ˢ a := by
  obtain ⟨ts, ht, hne, _, hB, _⟩ := setCantorNormalForm_iff.mp h
  cases ts with
  | nil => exact (hne rfl).elim
  | cons t ts =>
    obtain ⟨b, k⟩ := t
    rw [hB]
    change value (cantorExponentSequence ((b, k) :: ts)) (vnat 0) ⊆ˢ a
    rw [cantorExponentSequence_value (Nat.zero_lt_succ ts.length)]
    change b ⊆ˢ a
    have hbase := cantorValue_leading_power ht.1
    rw [ht.2] at hbase
    exact fun z hz => hbase z (omegaPower_extensive ht.1.1 z hz)

/-- **Source:** Jech, Chapter 2, Theorem 2.26, p. 24.
**Statement:** Every nonzero ordinal has a unique internal finite Cantor
normal form, and its leading exponent is at most the ordinal.
**Proof:** Encode the proved nonempty expansion, then apply the internal
leading-exponent and uniqueness theorems.
**Formalization:** The witnesses are a positive finite ordinal and two
actual function graphs; an internal partial-sum graph witnesses their sum.
No list or prior-expansion hypothesis appears in this theorem. -/
theorem cantor_normal_form_set {a : V} (ha : IsOrdinal a) (hne : a ≠ empty) :
    ∃ n B K : V, IsSetCantorNormalForm a n B K ∧ value B empty ⊆ˢ a ∧
      ∀ m C L, IsSetCantorNormalForm a m C L → m = n ∧ C = B ∧ L = K := by
  obtain ⟨b, k, ts, ht, _, _⟩ := cantor_normal_form ha hne
  have hlist : (b, k) :: ts ≠ [] := fun he => nomatch he
  have h := cantorSequence_normalForm ht hlist
  exact ⟨vnat (((b, k) :: ts).length), cantorExponentSequence ((b, k) :: ts),
    cantorCoefficientSequence ((b, k) :: ts), h, h.leading_exponent_le,
    fun _ _ _ h' => h'.unique h⟩

end Jech.Chapter02
