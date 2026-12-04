import Jech.Chapter09.OrdinalPairTargets
import Jech.Chapter02.NormalFunctions

/-!
# The large-neighborhood case of Dushnik–Miller

## Keeping a large reservoir

For a pair coloring $f$, let the forward color-one neighbors of
$x$ in a carrier $X$ be

$$B_x\cap X=\{y\in X:x<y\text{ and }f(\{x,y\})=1\}.$$

The first case of Theorem 9.7 assumes that every subset of the
ambient cardinal having full size contains a point with a full-sized
forward neighborhood inside that subset. Start with the whole
cardinal as a reservoir. Choose such a point, replace the reservoir
by its forward neighborhood, and repeat.

The reservoirs remain full-sized and decrease. Every subsequently
chosen point is therefore above every earlier chosen point and
has color one with it. Their actual increasing omega-sequence has
a color-one range of exact order type $\omega$.

<details class="proof" markdown="1">
<summary>Construction and coherence of the reservoirs</summary>

At each stage take the least ordinal point with the required large
neighborhood. This makes the rule canonical once the large-neighborhood
case is assumed. The previously proved omega-iteration theorem
constructs the whole reservoir graph. Natural induction proves
that every reservoir stays in the ambient carrier and has full size.

The next reservoir is a subset of the current one. A second induction
shows that every later reservoir is contained in the reservoir
immediately after any specified earlier stage. Membership in that
earlier forward neighborhood gives both the strict order comparison
and the color equation. The increasing range graph is a bijection
with $\omega$, so the conclusion has the exact required order type.
No arbitrary countable sequence of choices is used in this case.

</details>
-/

namespace Jech.Chapter09

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 9, Theorem 9.7, the sets B_x, p.112.
**Definition:** Forward color-one neighbors are the later carrier points whose unordered pair with the given point has color one.
**Rationale:** Restricting the carrier incorporates the source's intersection with the current reservoir.
**Formalization:** Separation makes every neighborhood an actual subset of the stated carrier. -/
noncomputable def forwardOneNeighbours (A f x : V) : V :=
  sep A (fun y => x ∈ˢ y ∧ value f (upair x y) = vsucc empty)

/-- **Source:** Jech, Chapter 9, Theorem 9.7, forward-neighborhood membership, p.112.
**Statement:** A neighbor belongs to the carrier, lies strictly later, and has the prescribed pair color.
**Proof:** Expand bounded Separation.
**Formalization:** No coloring or ordinal hypothesis is hidden in the membership equation. -/
theorem mem_forwardOneNeighbours {A f x y : V} :
    y ∈ˢ forwardOneNeighbours A f x ↔
      y ∈ˢ A ∧ x ∈ˢ y ∧ value f (upair x y) = vsucc empty := mem_sep

/-- **Source:** Jech, Chapter 9, equation (9.7), p.112.
**Statement:** Restricting a forward neighborhood to a smaller carrier equals the neighborhood defined directly in that carrier.
**Proof:** Both sets impose the same order and color conditions on members of the smaller carrier.
**Formalization:** This identifies the internal construction with the printed B_x intersection S notation. -/
theorem forwardOneNeighbours_restrict {A S f x : V} (hS : S ⊆ˢ A) :
    inter (forwardOneNeighbours A f x) S = forwardOneNeighbours S f x := by
  apply ext
  intro y
  constructor
  · intro hy
    obtain ⟨hyB, hyS⟩ := mem_inter.mp hy
    exact mem_forwardOneNeighbours.mpr ⟨hyS, (mem_forwardOneNeighbours.mp hyB).2⟩
  · intro hy
    obtain ⟨hyS, hrest⟩ := mem_forwardOneNeighbours.mp hy
    exact mem_inter.mpr ⟨mem_forwardOneNeighbours.mpr ⟨hS y hyS, hrest⟩, hyS⟩

/-- **Source:** Jech, Chapter 9, first case of Theorem 9.7, p.112.
**Definition:** Every full-sized subset has a point with a full-sized forward color-one neighborhood inside that subset.
**Rationale:** This is exactly the assumption permitting the nested-reservoir construction.
**Formalization:** Every size statement is witnessed by an internal bijection. -/
def HasLargeForwardPoint (k f : V) : Prop :=
  ∀ X, X ⊆ˢ k → EquinumerousSets X k →
    ∃ x, x ∈ˢ X ∧ EquinumerousSets (forwardOneNeighbours X f x) k

/-- **Source:** Jech, Chapter 9, first-case recursive choices in Theorem 9.7, p.112.
**Definition:** Choose the least ambient ordinal point whose neighborhood is full-sized in the current reservoir.
**Rationale:** Ordinal leastness makes each choice unique.
**Formalization:** The next theorem restricts the totalized assignment to reservoirs satisfying the case hypothesis. -/
noncomputable def largeForwardPoint (k f X : V) : V :=
  ordinalLeast k (fun x => x ∈ˢ X ∧ EquinumerousSets (forwardOneNeighbours X f x) k)

/-- **Source:** Jech, Chapter 9, the reservoir step in Theorem 9.7.
**Statement:** In a full-sized reservoir, the chosen point belongs to that reservoir and its forward neighborhood remains full-sized.
**Proof:** Apply ordinal leastness to the nonempty set of good points supplied by the case hypothesis.
**Formalization:** No set-theoretic Choice premise is needed for the unique least selection. -/
theorem largeForwardPoint_spec {k f X : V} (hk : IsOrdinal k)
    (hlarge : HasLargeForwardPoint k f) (hX : X ⊆ˢ k) (hsize : EquinumerousSets X k) :
    largeForwardPoint k f X ∈ˢ X ∧
      EquinumerousSets (forwardOneNeighbours X f (largeForwardPoint k f X)) k := by
  obtain ⟨x, hx, hgood⟩ := hlarge X hX hsize
  exact (ordinalLeast_spec hk
    (fun x => x ∈ˢ X ∧ EquinumerousSets (forwardOneNeighbours X f x) k)
    ⟨x, hX x hx, hx, hgood⟩).2.1

/-- **Source:** Jech, Chapter 9, the nested reservoirs in Theorem 9.7, p.112.
**Definition:** Iterate the operation replacing a reservoir by the forward neighborhood of its least good point.
**Rationale:** The internal omega-sequence records all successive reservoir sets.
**Formalization:** Uses the checked ordinal recursion construction through omegaIteration. -/
noncomputable def forwardReservoirs (k f : V) : V :=
  omegaIteration (fun X => forwardOneNeighbours X f (largeForwardPoint k f X)) k

/-- **Source:** Jech, Chapter 9, preservation of full reservoir size in Theorem 9.7.
**Statement:** Every reservoir in the constructed omega-sequence lies in the ambient carrier and is equinumerous with it.
**Proof:** Natural induction uses the initial whole carrier and the least-good-point specification at each successor step.
**Formalization:** The statement concerns values of the actual internal iteration graph. -/
theorem forwardReservoirs_spec {k f : V} (hk : IsOrdinal k)
    (hlarge : HasLargeForwardPoint k f) :
    ∀ n, n ∈ˢ (omega : V) → value (forwardReservoirs k f) n ⊆ˢ k ∧
      EquinumerousSets (value (forwardReservoirs k f) n) k := by
  apply natural_induction
  · rw [forwardReservoirs, omegaIteration_zero]
    exact ⟨Subset.refl k, EquinumerousSets.refl k⟩
  · intro n hn ih
    simp only [forwardReservoirs, omegaIteration_succ _ _ hn]
    exact ⟨Subset.trans sep_subset ih.1, (largeForwardPoint_spec hk hlarge ih.1 ih.2).2⟩

private theorem contracting_iteration_later (G : V → V) (A : V)
    (hG : ∀ X, G X ⊆ˢ X) :
    ∀ j, j ∈ˢ (omega : V) → ∀ i, i ∈ˢ j →
      value (omegaIteration G A) j ⊆ˢ value (omegaIteration G A) (vsucc i) := by
  apply natural_induction
  · intro i hi
    exact (not_mem_empty i hi).elim
  · intro j hj ih i hi
    rcases mem_vsucc.mp hi with hi | hi
    · rw [omegaIteration_succ G A hj]
      exact Subset.trans (hG _) (ih i hi)
    · subst i
      exact Subset.refl _

private theorem chosen_point_pair {k f i j : V} (hk : IsOrdinal k)
    (hlarge : HasLargeForwardPoint k f) (hi : i ∈ˢ (omega : V))
    (hj : j ∈ˢ (omega : V)) (hij : i ∈ˢ j) :
    largeForwardPoint k f (value (forwardReservoirs k f) i) ∈ˢ
        largeForwardPoint k f (value (forwardReservoirs k f) j) ∧
      value f (upair (largeForwardPoint k f (value (forwardReservoirs k f) i))
        (largeForwardPoint k f (value (forwardReservoirs k f) j))) = vsucc empty := by
  have hjspec := forwardReservoirs_spec hk hlarge j hj
  have hjpoint := (largeForwardPoint_spec hk hlarge hjspec.1 hjspec.2).1
  have hsub := contracting_iteration_later
    (fun X => forwardOneNeighbours X f (largeForwardPoint k f X)) k (fun _ => sep_subset) j hj i hij
  have hmem := hsub _ hjpoint
  rw [omegaIteration_succ _ _ hi] at hmem
  exact (mem_forwardOneNeighbours.mp hmem).2

/-- **Source:** Jech, Chapter 9, the infinite color-one set in the first case of Theorem 9.7.
**Statement:** If every full-sized subset has a full-sized forward neighbor point, there is an actual color-one subset of exact order type omega.
**Proof:** Graph the least good points of the nested reservoirs; later points lie in every earlier forward neighborhood, so the graph is increasing and every pair in its range has color one.
**Formalization:** The proof returns the internal range subset and an exact internal order-isomorphism graph. -/
theorem large_forward_point_omega {k f : V} (hk : IsOrdinal k)
    (hlarge : HasLargeForwardPoint k f) :
    ∃ H, H ⊆ˢ k ∧ OrderIsomorphic Mem Mem H omega ∧
      IsMonochromaticOn f H (vsucc (vsucc empty)) (vsucc empty) := by
  let P : V → V := fun n => largeForwardPoint k f (value (forwardReservoirs k f) n)
  let H := image P omega
  have hPk : ∀ n, n ∈ˢ (omega : V) → P n ∈ˢ k := by
    intro n hn
    have hspec := forwardReservoirs_spec hk hlarge n hn
    exact hspec.1 _ (largeForwardPoint_spec hk hlarge hspec.1 hspec.2).1
  have hHk : H ⊆ˢ k := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    exact hPk n hn
  have hiso := graph_isomorphism_of_increasing_surjective ordinal_omega.wellOrder.toLinearOrderOn
    (hk.wellOrder.toLinearOrderOn.toIsStrictOrderOn.mono hHk) P
    (fun n hn => mem_image.mpr ⟨n, hn, rfl⟩)
    (fun i hi j hj hij => (chosen_point_pair hk hlarge hi hj hij).1)
    (by intro x hx; obtain ⟨n, hn, he⟩ := mem_image.mp hx; exact ⟨n, hn, he.symm⟩)
  refine ⟨H, hHk, ⟨inverse (graph omega P), hiso.inverse⟩, ?_⟩
  apply monochromatic_pairs_iff.mpr
  intro x hx y hy hne
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  rcases (ordinal_natural hi).trichotomy (ordinal_natural hj) with hij | he | hji
  · exact (chosen_point_pair hk hlarge hi hj hij).2
  · exact (hne (congrArg P he)).elim
  · rw [upair_comm]
    exact (chosen_point_pair hk hlarge hj hi hji).2

end Jech.Chapter09
