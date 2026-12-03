import Jech.Chapter05.Cardinality
import Jech.Chapter03.CanonicalPairing

/-!
# Avoiding the points chosen at earlier stages

The construction in Exercise 5.1 runs for continuum many stages.
At stage $\alpha$, it must choose new real points while avoiding
all points selected earlier. The relevant estimate is finite
multiplication of a smaller cardinal, not a regularity assumption
about the continuum.

If $\alpha<\kappa$ and $\kappa$ is an uncountable cardinal, two
images of $\alpha$, together with one additional point, still have
size less than $\kappa$. To see this uniformly for finite and infinite
$\alpha$, bound all three pieces by the infinite cardinal
$\max(|\alpha|,\aleph_0)$. This cardinal is still below $\kappa$.
An infinite cardinal absorbs the union of two sets no larger than
it, so it also absorbs this finite collection.

Consequently, a set of size at least $\kappa$ cannot be exhausted
by these earlier choices. The difference is nonempty, and a choice
function on nonempty subsets can supply the next point.

<details class="proof" markdown="1">
<summary>Proof of the earlier-stage size estimate</summary>

Because $\kappa$ is an initial ordinal, every $\alpha<\kappa$
has smaller cardinality. Set $\mu=\max(|\alpha|,\aleph_0)$.
Both constituents are below $\kappa$, so $\mu<\kappa$.
Each image of $\alpha$ has size at most $|\alpha|\le\mu$,
and a singleton injects into $\omega\subseteq\mu$.

The ordinary union injects into the tagged disjoint sum by choosing
the left tag on an overlap. The infinite-cardinal sum theorem bounds
that sum by $\mu$. Applying this twice gives the claimed bound
on the two images and the additional point. If a $\kappa$-sized
set were contained in the forbidden set, the resulting injection
from $\kappa$ into $\mu$ would contradict initiality.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

private theorem union_cardinalLE_sum (A B : V) :
    CardinalLE (binUnion A B) (cardinalSumCarrier A B) := by
  classical
  let F : V → V := fun x => if x ∈ˢ A then sumLeft x else sumRight x
  have hvalue : ∀ x, pairSecond (F x) = x := by
    intro x
    by_cases hx : x ∈ˢ A <;> simp [F, hx, sumLeft, sumRight, pairSecond_kpair]
  refine ⟨graph (binUnion A B) F, graph_isInjectionFrom ?_ ?_⟩
  · intro x hx
    by_cases hxA : x ∈ˢ A
    · simpa only [F, ite_eq_left hxA] using sumLeft_mem (B := B) hxA
    · simpa only [F, ite_eq_right hxA] using
        sumRight_mem (A := A) ((mem_binUnion.mp hx).resolve_left hxA)
  · intro x y _ _ he
    have h := congrArg pairSecond he
    rwa [hvalue x, hvalue y] at h

private theorem union_cardinalLE_infinite_bound {A B m : V}
    (hm : IsCardinal m) (hω : (omega : V) ⊆ˢ m)
    (hA : CardinalLE A m) (hB : CardinalLE B m) :
    CardinalLE (binUnion A B) m :=
  (union_cardinalLE_sum A B).trans (cardinalSum_le_infinite_cardinal hm hω hA hB)

private theorem singleton_cardinalLE_omega (z : V) :
    CardinalLE (sing z) (omega : V) := by
  refine ⟨graph (sing z) (fun _ => empty), graph_isInjectionFrom
    (fun _ _ => empty_mem_omega) ?_⟩
  intro x y hx hy _
  exact (mem_sing.mp hx).trans (mem_sing.mp hy).symm

/-- **Source:** Jech, Chapter 5, stage-size estimate in Exercise 5.1, p.59.
**Statement:** Below an uncountable cardinal, the union of two images
of an earlier ordinal and one additional point has smaller cardinality.
**Proof:** Bound every piece by the smaller infinite cardinal
max(cardinality(a), omega), then use infinite-cardinal addition.
**Formalization:** Images and the singleton are actual internal sets;
the argument does not assume regularity of the bounding cardinal. -/
theorem cardinalLT_two_images_adjoin (hAC : AxiomOfChoice V)
    {k a : V} (hk : IsCardinal k) (hω : (omega : V) ∈ˢ k) (ha : a ∈ˢ k)
    (F G : V → V) (z : V) :
    CardinalLT (binUnion (binUnion (image F a) (image G a)) (sing z)) k := by
  have hca := cardinality_isCardinal hAC a
  have hac : CardinalLT a k :=
    ⟨cardinalLE_of_subset (hk.1.subset_of_mem ha), fun he => hk.2 a ha he.symm⟩
  have hcak : cardinality hAC a ∈ˢ k := by
    have h := (cardinality_lt_iff hAC).mpr hac
    rwa [cardinality_of_cardinal hAC hk] at h
  let m := ordinalMax (cardinality hAC a) (omega : V)
  have hm : IsCardinal m := by
    change IsCardinal (ordinalMax (cardinality hAC a) (omega : V))
    rcases ordinalMax_eq_either hca.1 ordinal_omega with he | he
    · exact he.symm ▸ hca
    · exact he.symm ▸ omega_isCardinal
  have hmk : m ∈ˢ k := (ordinalMax_mem_iff hca.1 ordinal_omega hk.1).mpr ⟨hcak, hω⟩
  have hcam : cardinality hAC a ⊆ˢ m := fun _ hx => mem_binUnion.mpr (Or.inl hx)
  have hωm : (omega : V) ⊆ˢ m := fun _ hx => mem_binUnion.mpr (Or.inr hx)
  have himage : ∀ H : V → V, CardinalLE (image H a) m := by
    intro H
    exact ((cardinality_le_iff hAC).mp (cardinality_image_le hAC a H)).trans
      ((cardinality_equinumerous hAC a).cardinalLE.trans (cardinalLE_of_subset hcam))
  have hsum : CardinalLE
      (binUnion (binUnion (image F a) (image G a)) (sing z)) m :=
    union_cardinalLE_infinite_bound hm hωm
      (union_cardinalLE_infinite_bound hm hωm (himage F) (himage G))
      ((singleton_cardinalLE_omega z).trans (cardinalLE_of_subset hωm))
  apply cardinalLT_iff.mpr
  exact ⟨hsum.trans (cardinalLE_of_subset (hk.1.subset_of_mem hmk)),
    fun h => hk.not_cardinalLE_smaller hmk (h.trans hsum)⟩

/-- **Source:** Jech, Chapter 5, fresh-point step in Exercise 5.1, p.59.
**Statement:** Removing a set of size less than k from a set into which
k injects leaves a nonempty set.
**Proof:** An empty difference would make the larger set a subset of
the smaller one and produce the forbidden reverse injection.
**Formalization:** No representative or regularity premise is required here. -/
theorem large_set_diff_nonempty {P S k : V}
    (hP : CardinalLE k P) (hS : CardinalLT S k) : diff P S ≠ empty := by
  classical
  intro he
  have hPS : P ⊆ˢ S := by
    intro x hx
    apply Classical.byContradiction
    intro hnot
    have h := mem_diff.mpr ⟨hx, hnot⟩
    rw [he] at h
    exact not_mem_empty x h
  exact (cardinalLT_iff.mp hS).2 (hP.trans (cardinalLE_of_subset hPS))

end Jech.Chapter05
