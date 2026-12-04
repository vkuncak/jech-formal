import Jech.Chapter04.BaireUnaryCoding

/-!
# Unary images of finite cylinders

## A finite natural prefix has one exact binary image prefix

Encode a finite natural sequence by the same zero-run rule, stopping
immediately after the separator for its last entry. The resulting
binary graph has length equal to the sum of those entries plus the
number of entries. The empty prefix encodes as the empty binary
prefix, with length zero.

The precise cylinder identity is

$$u[O(s)]=Y\cap C(u(s)),$$

where $u$ is the unary bijection, $Y$ is its infinitely-many-ones
range, and $C(u(s))$ is the binary cylinder fixed by the encoded
finite prefix. The intersection with $Y$ matters: a binary cylinder
also contains eventually-zero points, which cannot encode an
infinite natural sequence by completed unary blocks.

<details class="proof" markdown="1">
<summary>From arithmetic prefix agreement to actual cylinder equality</summary>

Graph inclusion for finite sequences gives equality of their values
at every position of the finite domain. The internal offset histories
give the same separator positions on the encoded prefix. Binary values
are determined by those separator positions, giving the cylinder
correspondence.

For the reverse image inclusion, decode a binary point in $Y$.
Re-encoding recovers the point, and the same prefix equivalence
places its decoder in the prescribed Baire cylinder. This also
identifies the good-carrier preimage of a Baire cylinder under the
total decoder, as needed for the probability transfer.

</details>
-/

namespace Jech.Chapter04

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 4, exponent in the cylinder probability (4.10), p.44.
**Definition:** The unary length is the sum of digit-plus-one contributions over the exact finite graph domain length.
**Rationale:** Every encoded entry contributes its zeros and one separator.
**Formalization:** Numeral decoding is applied to the actual domain; subsequent cylinder theorems assume a genuine finite natural graph. -/
noncomputable def unaryLength (s : V) : Nat :=
  unaryOffset (unaryDigits s) (naturalValue (dom s))

/-- **Source:** Jech, Chapter 4, exponent in the cylinder probability (4.10), p.44.
**Definition:** The internal unary length folds the digit-plus-one contributions over the finite domain, using zero if the domain is outside omega.
**Rationale:** The whole encoded prefix includes exactly one separator per retained digit.
**Formalization:** The state and final cutoff are natural ordinals. -/
noncomputable def unaryOrdinalLength (s : V) : V := by
  classical
  exact if dom s ∈ˢ (omega : V) then ordinalUnaryOffset (unaryOrdinalDigit s) (dom s) else empty

/-- **Source:** Jech, Chapter 4, finite prefix lengths for equation (4.10), p.44.
**Statement:** For a graph with natural domain, the unary cutoff is its offset at that domain.
**Proof:** The actual domain passes the natural range test.
**Formalization:** This identifies the internal cutoff without converting its index. -/
theorem unaryOrdinalLength_eq {s n : V} (hn : n ∈ˢ (omega : V)) (hd : dom s = n) :
    unaryOrdinalLength s = ordinalUnaryOffset (unaryOrdinalDigit s) n := by
  classical
  rw [unaryOrdinalLength, hd, ite_eq_left hn]

/-- **Source:** Jech, Chapter 4, finite prefix lengths for equation (4.10), p.44.
**Statement:** The internal unary cutoff is a member of omega.
**Proof:** An offset at a natural index and the fallback zero are both natural ordinals.
**Formalization:** This makes the encoded finite domain available to the restriction operation. -/
theorem unaryOrdinalLength_mem (s : V) : unaryOrdinalLength s ∈ˢ (omega : V) := by
  classical
  unfold unaryOrdinalLength
  split
  · next h => exact ordinalUnaryOffset_mem (fun i _ => unaryOrdinalDigit_mem s i) h
  · exact empty_mem_omega

/-- **Source:** Jech, Chapter 4, numerical cylinder lengths for equation (4.10), p.44.
**Statement:** The internal cutoff equals the numeral of the former numerical length.
**Proof:** Apply the offset comparison at a natural domain, or compare the two zero fallbacks.
**Formalization:** Keeps the numerical exponent formula available for probability consumers. -/
theorem unaryOrdinalLength_numeral (s : V) : unaryOrdinalLength s = vnat (unaryLength s) := by
  classical
  by_cases h : dom s ∈ˢ (omega : V)
  · rw [unaryOrdinalLength_eq h rfl, unaryLength]
    exact (congrArg (ordinalUnaryOffset (unaryOrdinalDigit s)) (vnat_naturalValue h).symm).trans
      (unaryOrdinalOffset_numeral s (naturalValue (dom s)))
  · rw [unaryOrdinalLength, ite_eq_right h, unaryLength, naturalValue,
      dite_eq_right (fun ⟨n, hn⟩ => h (hn.symm ▸ vnat_mem_omega n))]
    rfl

/-- **Source:** Jech, Chapter 4, finite code supporting equation (4.10), p.44.
**Definition:** The finite unary code is the restriction of the encoded binary graph to its cumulative unary length.
**Rationale:** This cuts the code exactly after the last complete separator.
**Formalization:** The result is an actual finite graph, with its exact domain proved below. -/
noncomputable def unaryFinite (s : V) : V :=
  bairePrefix (baireUnary s) (unaryOrdinalLength s)

/-- **Source:** Jech, Chapter 4, finite unary code for equation (4.10), p.44.
**Statement:** The finite unary graph has its internal cutoff as domain and takes only binary values.
**Proof:** Restrict the binary encoding to the natural cutoff.
**Formalization:** This provides both the exact graph domain and the binary range bound. -/
theorem unaryFinite_function_ordinal (s : V) :
    IsFunctionFrom (unaryFinite s) (unaryOrdinalLength s) (vnat 2) :=
  cantorPrefix_function (baireUnary_mem_cantor s) (unaryOrdinalLength_mem s)

/-- **Source:** Jech, Chapter 4, finite unary code carrier, p.44.
**Statement:** The finite unary code is a function from its specified finite domain into the two-element set.
**Proof:** Restrict the binary encoding graph to its prescribed natural length.
**Formalization:** Proves the domain and codomain of the actual finite graph. -/
theorem unaryFinite_function (s : V) :
    IsFunctionFrom (unaryFinite s) (vnat (unaryLength s)) (vnat 2) :=
  unaryOrdinalLength_numeral s ▸ unaryFinite_function_ordinal s

/-- **Source:** Jech, Chapter 4, finite binary prefix in the cylinder coding, p.44.
**Statement:** Every finite unary code belongs to the internal carrier of finite binary sequences.
**Proof:** Package its finite-domain binary functionality.
**Formalization:** The statement is total, with natural-prefix hypotheses supplied where its intended interpretation is used. -/
theorem unaryFinite_mem (s : V) : unaryFinite s ∈ˢ finiteSequences (vnat 2 : V) :=
  mem_finiteSequences.mpr ⟨unaryOrdinalLength s, unaryOrdinalLength_mem s, unaryFinite_function_ordinal s⟩

/-- **Source:** Jech, Chapter 4, unary graph length in equation (4.10), p.44.
**Statement:** The exact domain of the finite binary code is the numeral of its unary length.
**Proof:** Use the proved function-domain identity.
**Formalization:** Identifies a numerical length with an actual internal domain set. -/
theorem unaryFinite_domain (s : V) : dom (unaryFinite s) = vnat (unaryLength s) :=
  (unaryFinite_function s).2.1

/-- **Source:** Jech, Chapter 4, precise separator contribution in equation (4.10), p.44.
**Statement:** The numerical domain length of the unary code is the finite sum of its input digits plus one each.
**Proof:** Decode the exact domain numeral and apply the finite-sum identity for cumulative offsets.
**Formalization:** The sum is explicitly over all numerical positions below the original graph's domain length. -/
theorem unaryFinite_length_sum (s : V) :
    naturalValue (dom (unaryFinite s)) =
      (List.range (naturalValue (dom s))).foldl
        (fun z i => z + naturalValue (value s (vnat i)) + 1) 0 := by
  rw [unaryFinite_domain, naturalValue_vnat]
  exact unaryOffset_finiteSum (unaryDigits s) _

/-- **Source:** Jech, Chapter 4, empty-prefix boundary of equation (4.10), p.44.
**Statement:** The empty natural prefix has unary length zero.
**Proof:** Its domain is empty and the cumulative length at zero is zero.
**Formalization:** Records the empty-product boundary used for total probability one. -/
theorem unaryLength_empty : unaryLength (empty : V) = 0 := by
  have hd : dom (empty : V) = empty := by
    apply eq_empty
    intro x hx
    obtain ⟨y, hy⟩ := mem_dom.mp hx
    exact not_mem_empty _ hy
  rw [unaryLength, hd]
  change unaryOffset (unaryDigits (empty : V)) (naturalValue (vnat 0 : V)) = 0
  rw [naturalValue_vnat]
  rfl

/-- **Source:** Jech, Chapter 4, empty unary cylinder, p.44.
**Statement:** The unary encoding of the empty finite prefix is the empty graph.
**Proof:** Its domain is empty, and the empty-domain function space contains only the empty graph.
**Formalization:** Makes the code's zero-length boundary an actual set equality. -/
theorem unaryFinite_empty : unaryFinite (empty : V) = empty := by
  have hd : dom (empty : V) = empty := by
    apply eq_empty
    intro x hx
    obtain ⟨y, hy⟩ := mem_dom.mp hx
    exact not_mem_empty _ hy
  have hcut : unaryOrdinalLength (empty : V) = empty :=
    (unaryOrdinalLength_eq empty_mem_omega hd).trans (ordinalUnaryOffset_zero _)
  have h := mem_functionSet.mpr (unaryFinite_function_ordinal (empty : V))
  rw [hcut, functionSet_empty_domain] at h
  exact mem_sing.mp h

/-- **Source:** Jech, Chapter 4, finite unary coordinates for equation (4.10), p.44.
**Statement:** A position below the internal cutoff is read unchanged from the full encoding.
**Proof:** The restriction retains every coordinate in its domain.
**Formalization:** The cutoff and the position are both internal ordinals. -/
theorem unaryFinite_value_ordinal (s : V) {i : V} (hi : i ∈ˢ unaryOrdinalLength s) :
    value (unaryFinite s) i = value (baireUnary s) i :=
  bairePrefix_value (cantor_subset_baire _ (baireUnary_mem_cantor s))
    (unaryOrdinalLength_mem s) hi

/-- **Source:** Jech, Chapter 4, finite code coordinates, p.44.
**Statement:** A retained position of the finite code has the same binary value as the full encoding.
**Proof:** Restriction preserves every value in its retained domain.
**Formalization:** The bound is the actual cumulative unary length. -/
theorem unaryFinite_value (s : V) {i : Nat} (hi : i < unaryLength s) :
    value (unaryFinite s) (vnat i) = value (baireUnary s) (vnat i) :=
  unaryFinite_value_ordinal s ((unaryOrdinalLength_numeral s).symm ▸ finiteOrdinal_mem_iff.mpr hi)

/-- **Source:** Jech, Chapter 4, finite natural-cylinder coordinates, pp.42,44.
**Statement:** A Baire point extends a finite natural graph exactly when its decoded digits agree on that graph's length.
**Proof:** Translate the graph-extension criterion through the faithful natural-value bridge.
**Formalization:** Both the original finite graph and the infinite point have their intended internal carriers. -/
theorem baireCylinder_iff_unaryDigits {s f : V} (hs : s ∈ˢ finiteSequences (omega : V))
    (hf : f ∈ˢ (baireSpace : V)) :
    f ∈ˢ baireCylinder s ↔ ∀ i, i < naturalValue (dom s) → unaryDigits s i = unaryDigits f i := by
  obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp hs
  obtain ⟨n, rfl⟩ := mem_omega_iff.mp hn
  rw [hsn.2.1, naturalValue_vnat, mem_baireCylinder_iff_values hsn (vnat_mem_omega n)]
  constructor
  · rintro ⟨_, h⟩ i hi
    exact congrArg naturalValue (h (vnat i) (finiteOrdinal_mem_iff.mpr hi)).symm
  · intro h
    refine ⟨hf, ?_⟩
    intro i hi
    obtain ⟨i, hiN, rfl⟩ := mem_finiteOrdinal_iff.mp hi
    exact (naturalValue_injective
      (function_value_mem hsn (finiteOrdinal_mem_iff.mpr hiN))
      (function_value_mem (mem_baireSpace.mp hf) (vnat_mem_omega i)) (h i hiN)).symm

/-- **Source:** Jech, Chapter 4, finite binary-cylinder coordinates for the unary code, p.44.
**Statement:** Inclusion of the finite unary graph in an encoded point is equivalent to agreement of separator predicates throughout its length.
**Proof:** Translate graph inclusion into binary value equality and apply the separator characterization.
**Formalization:** Every position of the finite internal domain is covered by its bounded numeral representation. -/
theorem unaryFinite_subset_iff (s f : V) :
    unaryFinite s ⊆ˢ baireUnary f ↔
      ∀ i, i < unaryLength s →
        (UnaryPosition (unaryDigits s) i ↔ UnaryPosition (unaryDigits f) i) := by
  have hs := unaryFinite_function s
  have hf := mem_cantorSpace.mp (baireUnary_mem_cantor f)
  constructor
  · intro h i hi
    have hv := ((function_subset_iff hs.1 hf.1).mp h).2 (vnat i)
      (hs.2.1.symm ▸ finiteOrdinal_mem_iff.mpr hi)
    rw [unaryFinite_value s hi] at hv
    exact (baireUnary_value_eq_iff s f i).mp hv
  · intro h
    apply (function_subset_iff hs.1 hf.1).mpr
    refine ⟨?_, ?_⟩
    · rw [hs.2.1, hf.2.1]
      exact ordinal_omega.subset_of_mem (vnat_mem_omega _)
    · intro i hi
      obtain ⟨i, hiN, rfl⟩ := mem_finiteOrdinal_iff.mp (hs.2.1 ▸ hi)
      rw [unaryFinite_value s hiN]
      exact (baireUnary_value_eq_iff s f i).mpr (h i hiN)

/-- **Source:** Jech, Chapter 4, finite binary-cylinder coordinates for equation (4.10), p.44.
**Statement:** The finite encoding is a subgraph of another encoding exactly when they have the same separators throughout the finite domain.
**Proof:** Graph inclusion is coordinate agreement, and binary values agree exactly when the separator conditions agree.
**Formalization:** The comparison is bounded by the actual finite domain. -/
theorem unaryFinite_subset_iff_ordinal (s f : V) :
    unaryFinite s ⊆ˢ baireUnary f ↔ ∀ i, i ∈ˢ unaryOrdinalLength s →
      (OrdinalUnaryPosition (unaryOrdinalDigit s) i ↔ OrdinalUnaryPosition (unaryOrdinalDigit f) i) := by
  have hs := unaryFinite_function_ordinal s
  have hf := mem_cantorSpace.mp (baireUnary_mem_cantor f)
  constructor
  · intro h i hi
    have hiω := omega_transitive _ i (unaryOrdinalLength_mem s) hi
    have hv := ((function_subset_iff hs.1 hf.1).mp h).2 i (hs.2.1.symm ▸ hi)
    rw [unaryFinite_value_ordinal s hi] at hv
    exact (baireUnary_value_eq_iff_ordinal s f hiω).mp hv
  · intro h
    apply (function_subset_iff hs.1 hf.1).mpr
    refine ⟨?_, ?_⟩
    · rw [hs.2.1, hf.2.1]
      exact ordinal_omega.subset_of_mem (unaryOrdinalLength_mem s)
    · intro i hi
      have hil := hs.2.1 ▸ hi
      have hiω := omega_transitive _ i (unaryOrdinalLength_mem s) hil
      rw [unaryFinite_value_ordinal s hil]
      exact (baireUnary_value_eq_iff_ordinal s f hiω).mpr (h i hil)

/-- **Source:** Jech, Chapter 4, exact cylinder law behind equation (4.10), p.44.
**Statement:** The unary encoding of a Baire point extends the encoded finite prefix exactly when the Baire point extends the original prefix.
**Proof:** Combine the two graph-prefix translations with the arithmetic completed-block prefix equivalence.
**Formalization:** Includes the empty prefix and every zero-valued entry without a separate convention. -/
theorem unaryFinite_cylinder_iff {s f : V} (hs : s ∈ˢ finiteSequences (omega : V))
    (hf : f ∈ˢ (baireSpace : V)) :
    baireUnary f ∈ˢ cantorCylinder (unaryFinite s) ↔ f ∈ˢ baireCylinder s := by
  obtain ⟨n, hn, hsn⟩ := mem_finiteSequences.mp hs
  rw [mem_cantorCylinder, and_iff_right (baireUnary_mem_cantor f), unaryFinite_subset_iff_ordinal,
    unaryOrdinalLength_eq hn hsn.2.1, ← ordinalUnaryPrefix_iff
      (fun i _ => unaryOrdinalDigit_mem s i) (fun i _ => unaryOrdinalDigit_mem f i) hn,
    mem_baireCylinder_iff_values hsn hn, and_iff_right hf]
  have he (i : V) (hi : i ∈ˢ n) : (unaryOrdinalDigit s i = unaryOrdinalDigit f i) ↔ value f i = value s i := by
    rw [unaryOrdinalDigit_eq (function_value_mem hsn hi),
      unaryOrdinalDigit_eq (function_value_mem (mem_baireSpace.mp hf) (omega_transitive n i hn hi)), eq_comm]
  exact ⟨fun h i hi => (he i hi).mp (h i hi), fun h i hi => (he i hi).mpr (h i hi)⟩

/-- **Source:** Jech, Chapter 4, direct image of Baire cylinders in the unary model, p.44.
**Statement:** The unary image of a Baire cylinder is exactly the encoded binary cylinder intersected with the infinitely-many-ones carrier.
**Proof:** Apply the prefix equivalence forwards; backwards decode the binary point and use reconstruction.
**Formalization:** This is equality of actual Replacement images and Separation subsets, with the exceptional complement explicitly excluded. -/
theorem baireUnary_image_cylinder {s : V} (hs : s ∈ˢ finiteSequences (omega : V)) :
    image baireUnary (baireCylinder s) =
      inter cantorInfinitelyManyOnes (cantorCylinder (unaryFinite s)) := by
  apply ext
  intro g
  constructor
  · intro hg
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
    exact mem_inter.mpr ⟨baireUnary_mem f,
      (unaryFinite_cylinder_iff hs (mem_baireCylinder.mp hf).1).mpr hf⟩
  · intro hg
    have h := mem_inter.mp hg
    refine mem_image.mpr ⟨cantorUnaryDecode g, ?_, (baireUnary_decode h.1).symm⟩
    apply (unaryFinite_cylinder_iff hs (cantorUnaryDecode_mem g)).mp
    rw [baireUnary_decode h.1]
    exact h.2

/-- **Source:** Jech, Chapter 4, decoder preimages for equation (4.10), p.44.
**Statement:** On the infinitely-many-ones carrier, the total decoder belongs to a Baire cylinder exactly when the binary point belongs to its encoded cylinder.
**Proof:** Rewrite the forward cylinder equivalence using the decoder reconstruction equation.
**Formalization:** Isolates the exact good-carrier preimage required by complete-measure transport. -/
theorem cantorUnaryDecode_cylinder_iff {s g : V} (hs : s ∈ˢ finiteSequences (omega : V))
    (hg : g ∈ˢ (cantorInfinitelyManyOnes : V)) :
    cantorUnaryDecode g ∈ˢ baireCylinder s ↔ g ∈ˢ cantorCylinder (unaryFinite s) := by
  have h := unaryFinite_cylinder_iff hs (cantorUnaryDecode_mem g)
  rw [baireUnary_decode hg] at h
  exact h.symm

/-- **Source:** Jech, Chapter 4, unary prefixes for equation (4.10), p.44.
**Statement:** The internal unary cutoff of a reduced input is the offset at that prefix's finite domain.
**Proof:** Restriction preserves each retained digit, so it preserves the finite offset.
**Formalization:** The length index is the actual prefix domain. -/
theorem unaryOrdinalLength_prefix {f n : V} (hf : f ∈ˢ (baireSpace : V)) (hn : n ∈ˢ omega) :
    unaryOrdinalLength (bairePrefix f n) = ordinalUnaryOffset (unaryOrdinalDigit f) n := by
  rw [unaryOrdinalLength_eq hn (bairePrefix_function hf hn).2.1]
  apply ordinalUnaryOffset_congr (fun i _ => unaryOrdinalDigit_mem _ i) (fun i _ => unaryOrdinalDigit_mem _ i) hn
  intro i hi
  have h := bairePrefix_value hf hn hi
  rw [unaryOrdinalDigit_eq (h.symm ▸ function_value_mem (mem_baireSpace.mp hf)
    (omega_transitive n i hn hi)), unaryOrdinalDigit_eq
      (function_value_mem (mem_baireSpace.mp hf) (omega_transitive n i hn hi)), h]

/-- **Source:** Jech, Chapter 4, unary prefixes for equation (4.10), p.44.
**Statement:** Encoding a finite input prefix gives the prefix of the full encoding at the corresponding internal offset.
**Proof:** The cylinder equivalence gives inclusion in the full encoding, while the offset equation identifies its domain.
**Formalization:** The two finite graphs agree as actual sets. -/
theorem unaryFinite_prefix_ordinal {f n : V} (hf : f ∈ˢ (baireSpace : V)) (hn : n ∈ˢ omega) :
    unaryFinite (bairePrefix f n) = bairePrefix (baireUnary f) (ordinalUnaryOffset (unaryOrdinalDigit f) n) := by
  let s := bairePrefix f n
  have hs := unaryFinite_function_ordinal s
  have hmem := (unaryFinite_cylinder_iff (bairePrefix_mem hf hn) hf).mpr (bairePrefix_self_mem hf)
  have he := bairePrefix_eq_of_subset
    (show IsFunctionFrom (unaryFinite s) (unaryOrdinalLength s) omega from
      ⟨hs.1, hs.2.1, Subset.trans hs.2.2 two_subset_omega⟩)
    (cantor_subset_baire _ (baireUnary_mem_cantor f)) (unaryOrdinalLength_mem s)
    (mem_cantorCylinder.mp hmem).2
  change bairePrefix (baireUnary f) (unaryOrdinalLength (bairePrefix f n)) = _ at he
  rw [unaryOrdinalLength_prefix hf hn] at he
  exact he.symm

/-- **Source:** Jech, Chapter 4, unary length of an actual Baire prefix, p.44.
**Statement:** Encoding the prefix of length n uses exactly the first n digits' cumulative unary length.
**Proof:** Its internal domain is the numeral n, and its retained coordinate values equal the original point's values.
**Formalization:** This connects variable output-prefix lengths to the finite observations used in continuity. -/
theorem unaryLength_prefix {f : V} (hf : f ∈ˢ (baireSpace : V)) (n : Nat) :
    unaryLength (bairePrefix f (vnat n)) = unaryOffset (unaryDigits f) n := by
  apply (finiteOrdinal_eq_iff (V := V)).mp
  calc
    vnat (unaryLength (bairePrefix f (vnat n))) = unaryOrdinalLength (bairePrefix f (vnat n)) :=
      (unaryOrdinalLength_numeral _).symm
    _ = ordinalUnaryOffset (unaryOrdinalDigit f) (vnat n) :=
      unaryOrdinalLength_prefix hf (vnat_mem_omega n)
    _ = vnat (unaryOffset (unaryDigits f) n) := unaryOrdinalOffset_numeral f n

/-- **Source:** Jech, Chapter 4, exact output prefix corresponding to an input prefix, p.44.
**Statement:** Encoding a Baire prefix gives the restriction of the full encoding to its cumulative block length.
**Proof:** Apply the internal prefix theorem and the numerical offset comparison.
**Formalization:** The equality compares actual finite subgraphs at numeral lengths. -/
theorem unaryFinite_prefix {f : V} (hf : f ∈ˢ (baireSpace : V)) (n : Nat) :
    unaryFinite (bairePrefix f (vnat n)) =
      bairePrefix (baireUnary f) (vnat (unaryOffset (unaryDigits f) n)) := by
  rw [unaryFinite_prefix_ordinal hf (vnat_mem_omega n), unaryOrdinalOffset_numeral]

end Jech.Chapter04
