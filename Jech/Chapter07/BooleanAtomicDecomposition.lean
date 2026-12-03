import Jech.Chapter07.RelativeBooleanAtoms
import Jech.Chapter07.BooleanIndexedBounds
import Jech.Chapter07.BooleanCornerPasting

/-!
# Separating the atomic and atomless parts

## Making the finite factors in Exercise 7.32 explicit

The stable-partition hint leaves a mixture of two-element factors
and infinite factors. To account for that mixture, group all atoms
into one part. In a complete algebra their sum $a$ exists. The
relative algebra below $a$ is atomic, while the relative algebra
below $-a$ is atomless. Either part may be zero; its relative
carrier is then the singleton consisting of zero.

This grouping corresponds to collecting the two-element atomic
coordinates of the hint into one power-set factor. It leaves one
atomic factor and one atomless factor, rather than suppressing the
finite-factor boundary in the final cardinal calculation.

Every element is determined by its two components,
$a\cdot x$ and $(-a)\cdot x$. Conversely their join reconstructs
the element. The resulting actual bijection identifies the whole
carrier with the Cartesian product of the two relative carriers,
including when one of them is the singleton zero part.

<details class="proof" markdown="1">
<summary>The two types of relative part</summary>

If $0<x\le a$, distribute $x\cdot a=x$ over the sum of all
atoms. Since the resulting sum is nonzero, one meet with an atom
is nonzero. An atom's nonzero meet equals that atom, giving an
atom below $x$. Thus the part below $a$ is atomic.

A relative atom below $-a$ would also be an ambient atom. It
would lie below the sum $a$ of all atoms and below $-a$, hence
would be zero. This contradiction proves atomlessness of the
positive complementary part.

For the product bijection, send $x$ to the ordered pair of its
two meets, and send a pair $(u,v)$ with $u\le a$, $v\le-a$
to $u+v$. Finite distributivity and incompatibility show that
these assignments are inverse. The argument works unchanged
for $a=0$ and $a=1$.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]
variable {B zero one : V} {join meet : V → V → V} {neg : V → V}
variable {hB : IsBooleanAlgebraOn B zero one join meet neg}

/-- **Source:** Jech, Chapter 7, grouping atomic factors in Exercise 7.32, p.88.
**Definition:** The supremum of the actual family of all atoms.
**Rationale:** This is the part exhausted by atomic coordinates; its complement carries no atom.
**Formalization:** Uses the existing total sum assignment, whose specification below is justified by completeness. -/
noncomputable def booleanAtomicPart
    (hB : IsBooleanAlgebraOn B zero one join meet neg) : V :=
  booleanSum hB (booleanAtoms hB)

/-- **Source:** Jech, Chapter 7, the atomic-factor sum in Exercise 7.32, p.88.
**Statement:** In a complete algebra the atomic part is the supremum of all atoms.
**Proof:** Completeness supplies a bound for the actual atom family.
**Formalization:** Includes the atomless case, where the family is empty and the sum is zero. -/
theorem booleanAtomicPart_spec (hc : IsCompleteBooleanAlgebra hB) :
    IsBooleanSupremum hB (booleanAtoms hB) (booleanAtomicPart hB) :=
  booleanSum_spec (hc _ sep_subset).1

/-- **Source:** Jech, Chapter 7, grouping the atomic factors in Exercise 7.32, p.88.
**Statement:** If the atomic part is positive, its relative algebra is atomic.
**Proof:** Distribute a positive element's meet through the sum of all atoms and extract a nonzero summand.
**Formalization:** Both the atom and its relative membership are proved from the actual supremum, with no Choice. -/
theorem booleanAtomicPart_isAtomic (hc : IsCompleteBooleanAlgebra hB)
    (hne : booleanAtomicPart hB ≠ zero) :
    IsAtomicBooleanAlgebra
      (relativeBooleanAlgebra_isBoolean (hB := hB) (booleanAtomicPart_spec hc).2.1 hne) := by
  let a := booleanAtomicPart hB
  have hs := booleanAtomicPart_spec hc
  intro x hx hxn
  have hxB := mem_relativeBooleanAlgebra.mp hx
  have hxs := hs.meet_left hxB.1
  rw [(hB.le_iff_meet_eq hxB.1 hs.2.1).mp hxB.2] at hxs
  obtain ⟨z, hz, hzn⟩ := hxs.exists_ne_zero hxn
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
  have hpa := mem_booleanAtoms.mp hp
  have hmeet : meet x p = p := hpa.2.2 _ (hB.meet_closed hxB.1 hpa.1) hzn
    (hB.meet_le_right hxB.1 hpa.1)
  have hpx : BooleanLE zero meet neg p x := by
    apply (hB.le_iff_meet_eq hpa.1 hxB.1).mpr
    rw [hB.meet_comm hpa.1 hxB.1, hmeet]
  have hpA : p ∈ˢ relativeBooleanAlgebra hB a :=
    mem_relativeBooleanAlgebra.mpr ⟨hpa.1, hs.2.2.1 p hp⟩
  exact ⟨p, (relativeBooleanAlgebra_atom_iff hs.2.1 hne hpA).mpr hpa,
    (relativeBooleanAlgebra_le_iff hs.2.1 hne hpA hx).mpr hpx⟩

/-- **Source:** Jech, Chapter 7, the complementary factor in Exercise 7.32, p.88.
**Statement:** If the complement of the atomic part is positive, its relative algebra is atomless.
**Proof:** A relative atom would be an ambient atom below both the sum of all atoms and its complement.
**Formalization:** The contradiction uses the proved relative-atom equivalence and the actual atom-supremum bound. -/
theorem booleanAtomicPart_complement_atomless (hc : IsCompleteBooleanAlgebra hB)
    (hne : neg (booleanAtomicPart hB) ≠ zero) :
    IsAtomlessBooleanAlgebra (relativeBooleanAlgebra_isBoolean (hB := hB)
      (hB.neg_closed (booleanAtomicPart_spec hc).2.1) hne) := by
  have hs := booleanAtomicPart_spec hc
  have hn := hB.neg_closed hs.2.1
  intro p hp hpAtom
  have hpa := (relativeBooleanAlgebra_atom_iff hn hne hp).mp hpAtom
  have hpaLE := hs.2.2.1 p (mem_booleanAtoms.mpr hpa)
  have hpnLE := (mem_relativeBooleanAlgebra.mp hp).2
  have hh := hB.le_meet hpa.1 hs.2.1 hn hpaLE hpnLE
  rw [hB.meet_neg hs.2.1] at hh
  exact hpa.2.1 ((hB.le_zero_iff hpa.1).mp hh)

/-- **Source:** Jech, Chapter 7, regrouping relative factors for Exercise 7.32, p.88.
**Statement:** Splitting by any element gives an actual bijection from the carrier to the product of its two complementary relative carriers.
**Proof:** The forward assignment takes the two meets; the inverse joins the two components, and complementary projection identities prove both inverse equations.
**Formalization:** Includes zero and unit splitting elements without treating their singleton relative carriers as nontrivial algebras. -/
theorem booleanComplementaryParts_equinumerous {a : V} (ha : a ∈ˢ B) :
    EquinumerousSets B (prod (relativeBooleanAlgebra hB a) (relativeBooleanAlgebra hB (neg a))) := by
  let F := fun x => kpair (meet a x) (meet (neg a) x)
  let G := fun p => join (pairFirst p) (pairSecond p)
  have hn := hB.neg_closed ha
  apply equinumerous_of_inverse F G
  · intro x hx
    exact kpair_mem_prod.mpr
      ⟨mem_relativeBooleanAlgebra.mpr ⟨hB.meet_closed ha hx, hB.meet_le_left ha hx⟩,
        mem_relativeBooleanAlgebra.mpr ⟨hB.meet_closed hn hx, hB.meet_le_left hn hx⟩⟩
  · intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    simpa only [G, pairFirst_kpair, pairSecond_kpair] using
      hB.join_closed (mem_relativeBooleanAlgebra.mp hx).1 (mem_relativeBooleanAlgebra.mp hy).1
  · intro x hx
    change join (pairFirst (kpair _ _)) (pairSecond (kpair _ _)) = x
    rw [pairFirst_kpair, pairSecond_kpair]
    exact hB.split_left ha hx
  · intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    have hxB := mem_relativeBooleanAlgebra.mp hx
    have hyB := mem_relativeBooleanAlgebra.mp hy
    have hh := hB.complementary_join_parts ha hxB.1 hyB.1 hxB.2 hyB.2
    change kpair (meet a (join (pairFirst (kpair x y)) (pairSecond (kpair x y))))
      (meet (neg a) (join (pairFirst (kpair x y)) (pairSecond (kpair x y)))) = kpair x y
    rw [pairFirst_kpair, pairSecond_kpair, hh.1, hh.2]

end Jech.Chapter07
