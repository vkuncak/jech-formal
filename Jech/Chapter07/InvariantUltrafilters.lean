import Jech.Chapter07.RudinKeislerBasics
import Jech.Chapter07.NaturalOrbitParity
import Jech.Chapter07.NaturalOrdinalOrbitParity

/-!
# A map preserving an ultrafilter fixes a large set

## Exercise 7.10 — The fixed-point lemma

**Statement.** If $D$ is an ultrafilter on $\omega$, $f:\omega\to\omega$,
and $D=f_*(D)$, prove that
$$\{n\in\omega:f(n)=n\}\in D.$$

Invariance is a strong restriction: a set is large exactly when its
inverse image is large. Consequently, a set containing no point together
with its image cannot be large. Otherwise that set and its inverse image
would be disjoint large sets.

This observation also excludes a set that can be split into two such
pieces. The orbit analysis gives these two-color splittings for each of
the three possible kinds of nonfixed point: a downward-moving point,
an upward-moving point whose increasing run eventually stops, and a
point whose orbit increases forever.

<details class="proof" markdown="1">
<summary>Solution of Exercise 7.10</summary>

For a downward-moving point, take the first exit from its descending
run. Such an exit exists because natural numbers cannot decrease
indefinitely. Label the point by the parity of its exit distance.
Moving one step changes that distance by one, so each parity class
contains no point together with its image.

For an upward-moving point with a finite increasing run, the same first
exit and parity argument applies. For an orbit increasing forever, use
the common least orbit representative and the meeting-index parity
proved in the preceding module. Again the point and its image have
opposite labels. Thus none of the three classes can be large.

If the fixed-point set were not large, its complement would be large.
Intersect it with the three large complements just obtained. Every
member of this intersection would be a nonfixed natural belonging to
none of the three exhaustive cases, which is impossible. Properness
of the ultrafilter gives the contradiction.

All sets in this argument are bounded subsets of the internal omega.
The orbit sequences, their indices, and parity values are internal.
Representatives and exit indices are least natural witnesses, so the
argument needs no additional Choice hypothesis.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, invariant-ultrafilter obstruction in Exercise 7.10, pp.86–87.
**Statement:** An invariant ultrafilter cannot contain a set disjoint from its own inverse image.
**Proof:** Invariance makes both sets large, while their intersection is empty.
**Formalization:** The independence condition is stated pointwise for the actual internal function graph. -/
theorem invariant_independent_not_mem {D S f A : V} (hD : IsUltrafilterOn D S)
    (hf : IsFunctionFrom f S S) (he : D = pushforwardFilter f D S)
    (hsep : ∀ x, x ∈ˢ A → ¬ value f x ∈ˢ A) : ¬ A ∈ˢ D := by
  intro hA
  have hpre : inverseImage f A ∈ˢ D := (mem_pushforwardFilter.mp (he ▸ hA)).2
  have hi := hD.inter_mem hA hpre
  have hempty : inter A (inverseImage f A) = empty := by
    apply eq_empty
    intro x hx
    have hh := mem_inter.mp hx
    exact hsep x hh.1 ((preimage_mem_iff hf).mp hh.2).2
  exact hD.empty_not_mem (hempty ▸ hi)

/-- **Source:** Jech, Chapter 7, the two parity pieces in Exercise 7.10, pp.86–87.
**Statement:** A set with a two-color labeling separating every point from its image is not large in an invariant ultrafilter.
**Proof:** Neither color class can be large; the ultrafilter decision and intersection with the original set would otherwise make the other class large.
**Formalization:** Colors are auxiliary finite labels, while both classes and every filter operation are internal sets. -/
theorem invariant_two_color_not_mem {D S f A : V} (hD : IsUltrafilterOn D S)
    (hf : IsFunctionFrom f S S) (he : D = pushforwardFilter f D S)
    (hAS : A ⊆ˢ S) (c : V → Nat) (hc : ∀ x, x ∈ˢ A → c x < 2)
    (hedge : ∀ x, x ∈ˢ A → c (value f x) ≠ c x) : ¬ A ∈ˢ D := by
  have hsmall : ∀ i : Nat, ¬ sep A (fun x => c x = i) ∈ˢ D := by
    intro i
    apply invariant_independent_not_mem hD hf he
    intro x hx hnext
    exact hedge x (mem_sep.mp hx).1 ((mem_sep.mp hnext).2.trans (mem_sep.mp hx).2.symm)
  intro hA
  let B := sep A (fun x => c x = 0)
  have hBS : B ⊆ˢ S := Subset.trans sep_subset hAS
  have hBc : diff S B ∈ˢ D := (hD.not_mem_iff_complement hBS).mp (hsmall 0)
  apply hsmall 1
  apply hD.upwards (hD.inter_mem hA hBc) (Subset.trans sep_subset hAS)
  intro x hx
  have hh := mem_inter.mp hx
  have hn : ¬ c x = 0 := fun heq => (mem_diff.mp hh.2).2 (mem_sep.mpr ⟨hh.1,heq⟩)
  have hr := hc x hh.1
  exact mem_sep.mpr ⟨hh.1,by omega⟩

/-- **Source:** Jech, Chapter 7, natural coding of the map in Exercise 7.10, pp.86–87.
**Definition:** Read the value of an internal natural map at a numeral as a numerical natural.
**Rationale:** This permits finite orbit arithmetic using the proved numeral correspondence.
**Formalization:** The next theorem proves exact recovery of the internal evaluation under the function hypothesis. -/
noncomputable def naturalMapValue (f : V) (n : Nat) : Nat := naturalValue (value f (vnat n))

/-- **Source:** Jech, Chapter 7, fidelity of the natural-map reading, pp.86–87.
**Statement:** Encoding the numerical map value recovers the actual internal function value.
**Proof:** The function's codomain is omega, so the natural decoding/encoding identity applies.
**Formalization:** This prevents the auxiliary arithmetic from changing the function under study. -/
theorem naturalMapValue_code {f : V} (hf : IsFunctionFrom f omega omega) (n : Nat) :
    (vnat (naturalMapValue f n) : V) = value f (vnat n) :=
  vnat_naturalValue (function_value_mem hf (vnat_mem_omega n))

/-- **Source:** Jech, Chapter 7, finite iteration in Exercise 7.10, pp.86–87.
**Statement:** The ordinal iterate agrees with the numerical iterate at every numeral stage and numeral starting point.
**Proof:** Induct on the numerical stage and use the exact graph value comparison at each successor.
**Formalization:** This identifies the native orbit graph values with the earlier numerical API at internal numeral codes. -/
theorem naturalOrdinalIterate_vnat {f : V} (hf : IsFunctionFrom f omega omega) (k n : Nat) :
    naturalOrdinalIterate f (vnat k) (vnat n) = vnat (naturalIterate (naturalMapValue f) k n) := by
  induction k with
  | zero => exact naturalOrdinalIterate_zero f (vnat n)
  | succ k ih =>
    change naturalOrdinalIterate f (vsucc (vnat k)) (vnat n) =
      vnat (naturalMapValue f (naturalIterate (naturalMapValue f) k n))
    rw [naturalOrdinalIterate_succ _ _ (vnat_mem_omega k), ih]
    exact (naturalMapValue_code hf _).symm

/-- **Source:** Jech, Chapter 7, bounded orbit classes in Exercise 7.10, pp.86–87.
**Definition:** A predicate on numerical natural readings determines its corresponding internal natural subset by Separation.
**Rationale:** Orbit and parity classes must be actual sets on the ultrafilter's carrier.
**Formalization:** The natural carrier bound excludes all off-domain decoding values. -/
noncomputable def naturalSubsetOf (P : Nat → Prop) : V :=
  sep omega (fun x => P (naturalValue x))

/-- **Source:** Jech, Chapter 7, membership in the coded orbit classes, pp.86–87.
**Statement:** A numeral belongs to the internal predicate subset exactly when its numerical index satisfies the predicate.
**Proof:** Unpack Separation and the natural decoding identity.
**Formalization:** This is the exact bridge used in the exhaustive fixed-point case split. -/
theorem vnat_mem_naturalSubsetOf {P : Nat → Prop} {n : Nat} :
    (vnat n : V) ∈ˢ naturalSubsetOf P ↔ P n := by
  constructor
  · intro h
    simpa only [naturalValue_vnat] using (mem_sep.mp h).2
  · intro h
    exact mem_sep.mpr ⟨vnat_mem_omega n,by simpa only [naturalValue_vnat] using h⟩

/-- **Source:** Jech, Chapter 7, transfer of parity obstructions to internal subsets, pp.86–87.
**Statement:** A numerical two-color separation of an orbit class excludes its internal set from an invariant ultrafilter.
**Proof:** Decode each internal natural, apply the numerical coloring, and use exact recovery of the graph value.
**Formalization:** The resulting nonmembership concerns the actual internal ultrafilter family. -/
theorem invariant_natural_coloring_not_mem {D f : V} (hD : IsUltrafilterOn D omega)
    (hf : IsFunctionFrom f omega omega) (he : D = pushforwardFilter f D omega)
    (P : Nat → Prop) (c : Nat → Nat) (hc : ∀ n, P n → c n < 2)
    (hedge : ∀ n, P n → c (naturalMapValue f n) ≠ c n) :
    ¬ (naturalSubsetOf P : V) ∈ˢ D := by
  apply invariant_two_color_not_mem hD hf he sep_subset (fun x => c (naturalValue x))
  · intro x hx
    obtain ⟨n,rfl⟩ := mem_omega_iff.mp (mem_sep.mp hx).1
    rw [naturalValue_vnat]
    exact hc n (vnat_mem_naturalSubsetOf.mp hx)
  · intro x hx
    obtain ⟨n,rfl⟩ := mem_omega_iff.mp (mem_sep.mp hx).1
    rw [naturalValue_vnat]
    exact hedge n (vnat_mem_naturalSubsetOf.mp hx)

/-- **Source:** Jech, Chapter 7, the two parity pieces in Exercise 7.10, pp.86–87.
**Statement:** A coloring by the two internal ordinal colors that separates each point from its image rules out ultrafilter membership.
**Proof:** Each color class is independent. If the whole set were large, the complement of the first color would force the second color to be large.
**Formalization:** The labels are internal ordinals and the color classes are formed by Separation. -/
theorem invariant_ordinal_two_color_not_mem {D S f A : V} (hD : IsUltrafilterOn D S)
    (hf : IsFunctionFrom f S S) (he : D = pushforwardFilter f D S)
    (hAS : A ⊆ˢ S) (c : V → V) (hc : ∀ x, x ∈ˢ A → c x ∈ˢ vsucc (vsucc empty))
    (hedge : ∀ x, x ∈ˢ A → c (value f x) ≠ c x) : ¬ A ∈ˢ D := by
  have hsmall (i : V) : ¬ sep A (fun x => c x = i) ∈ˢ D := by
    apply invariant_independent_not_mem hD hf he
    intro x hx hnext
    exact hedge x (mem_sep.mp hx).1 ((mem_sep.mp hnext).2.trans (mem_sep.mp hx).2.symm)
  intro hA
  let B := sep A (fun x => c x = empty)
  have hBc : diff S B ∈ˢ D := (hD.not_mem_iff_complement (Subset.trans sep_subset hAS)).mp (hsmall empty)
  apply hsmall (vsucc empty)
  apply hD.upwards (hD.inter_mem hA hBc) (Subset.trans sep_subset hAS)
  intro x hx
  obtain ⟨hxA, hxd⟩ := mem_inter.mp hx
  have hne : c x ≠ empty := fun e => (mem_diff.mp hxd).2 (mem_sep.mpr ⟨hxA, e⟩)
  rcases mem_vsucc.mp (hc x hxA) with h | h
  · rcases mem_vsucc.mp h with h | h
    · exact (not_mem_empty _ h).elim
    · exact (hne h).elim
  · exact mem_sep.mpr ⟨hxA, h⟩

/-- **Source:** Jech, Chapter 7, Exercise 7.10, pp.86–87.
**Statement:** An ultrafilter fixed by pushforward under a natural map contains that map's fixed-point set.
**Proof:** Exclude the two finite-run classes and the infinite increasing-run class by internal parity. Their large complements leave only fixed points.
**Formalization:** The map, orbit stages, parity values and all subsets are internal. No additional Choice assumption is required. -/
theorem exercise_7_10 {D f : V} (hD : IsUltrafilterOn D omega)
    (hf : IsFunctionFrom f omega omega) (he : D = pushforwardFilter f D omega) :
    sep omega (fun n => value f n = n) ∈ˢ D := by
  classical
  let Pdec := fun n => value f n ∈ˢ n
  let Pup := fun n => n ∈ˢ value f n
  let Pfin := fun n => Pup n ∧ ¬ HasIncreasingOrdinalOrbit f n
  let Pinf := HasIncreasingOrdinalOrbit f
  let A := sep omega Pdec
  let B := sep omega Pfin
  let C := sep omega Pinf
  have hdec : ¬ A ∈ˢ D := by
    apply invariant_ordinal_two_color_not_mem hD hf he sep_subset
      (fun n => value omegaParity (naturalOrdinalExit f Pdec n))
    · intro n hn
      exact function_value_mem omegaParity_isFunctionFrom
        (naturalOrdinalExit_spec (naturalOrdinal_decreasing_stops hf (mem_sep.mp hn).1)).1
    · intro n hn
      obtain ⟨hnω, hd⟩ := mem_sep.mp hn
      obtain ⟨hsω, hs⟩ := naturalOrdinalExit_step (P := Pdec) hd (naturalOrdinal_decreasing_stops hf hnω)
      intro h
      exact omegaParity_succ_ne hsω ((congrArg (value omegaParity) hs.symm).trans h.symm)
  have finiteStops (n : V) (h : Pfin n) :
      ∃ k, k ∈ˢ (omega : V) ∧ ¬ Pup (naturalOrdinalIterate f k n) := by
    apply Classical.byContradiction
    intro hnone
    apply h.2
    intro k hk
    apply Classical.byContradiction
    exact fun hk' => hnone ⟨k, hk, hk'⟩
  have hfin : ¬ B ∈ˢ D := by
    apply invariant_ordinal_two_color_not_mem hD hf he sep_subset
      (fun n => value omegaParity (naturalOrdinalExit f Pup n))
    · intro n hn
      exact function_value_mem omegaParity_isFunctionFrom (naturalOrdinalExit_spec (finiteStops n (mem_sep.mp hn).2)).1
    · intro n hn
      have hP := (mem_sep.mp hn).2
      obtain ⟨hsω, hs⟩ := naturalOrdinalExit_step (P := Pup) hP.1 (finiteStops n hP)
      intro h
      exact omegaParity_succ_ne hsω ((congrArg (value omegaParity) hs.symm).trans h.symm)
  have hinf : ¬ C ∈ˢ D := by
    apply invariant_ordinal_two_color_not_mem hD hf he sep_subset (naturalOrdinalIncreasingParity f)
    · intro n hn
      exact naturalOrdinalIncreasingParity_mem (mem_sep.mp hn).1 (mem_sep.mp hn).2
    · intro n hn
      exact naturalOrdinalIncreasingParity_step hf (mem_sep.mp hn).1 (mem_sep.mp hn).2
  let G := sep omega (fun n => value f n = n)
  apply Classical.byContradiction
  intro hG
  have hg := (hD.not_mem_iff_complement (show G ⊆ˢ omega from sep_subset)).mp hG
  have hd := (hD.not_mem_iff_complement (show A ⊆ˢ omega from sep_subset)).mp hdec
  have hc := (hD.not_mem_iff_complement (show B ⊆ˢ omega from sep_subset)).mp hfin
  have hi := (hD.not_mem_iff_complement (show C ⊆ˢ omega from sep_subset)).mp hinf
  have hlarge := hD.inter_mem (hD.inter_mem (hD.inter_mem hg hd) hc) hi
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr (hD.member_ne_empty hlarge)
  have hxi := mem_diff.mp (mem_inter.mp hx).2
  have hxc := mem_diff.mp (mem_inter.mp (mem_inter.mp hx).1).2
  have hxd := mem_diff.mp (mem_inter.mp (mem_inter.mp (mem_inter.mp hx).1).1).2
  have hxg := mem_diff.mp (mem_inter.mp (mem_inter.mp (mem_inter.mp hx).1).1).1
  have hxω : x ∈ˢ (omega : V) := hxg.1
  have hfxω := function_value_mem hf hxω
  rcases (ordinal_natural hfxω).trichotomy (ordinal_natural hxω) with hdown | hfix | hup
  · exact hxd.2 (mem_sep.mpr ⟨hxω, hdown⟩)
  · exact hxg.2 (mem_sep.mpr ⟨hxω, hfix⟩)
  · have hnotinf : ¬ HasIncreasingOrdinalOrbit f x := fun hx' => hxi.2 (mem_sep.mpr ⟨hxω, hx'⟩)
    exact hxc.2 (mem_sep.mpr ⟨hxω, hup, hnotinf⟩)

end Jech.Chapter07
