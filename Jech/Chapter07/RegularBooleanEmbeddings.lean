import Jech.Chapter07.BooleanInfinitaryLaws
import Jech.Chapter07.RegularSubalgebras

/-!
# Regularity and preservation of existing bounds

Regularity was defined by maximal antichains, while a complete
embedding is defined by arbitrary existing suprema and infima.
To extend a regular inclusion to completions, we need the
connection between these two descriptions.

There are two useful reductions. For a Boolean homomorphism,
preserving all suprema equal to one already preserves every
existing supremum. Indeed, if $a=\sup X$, then
$\sup(X\cup\{-a\})=1$. A bound for the image of $X$,
together with the complement of the image of $a$, bounds this
enlarged image. Its supremum-one property forces the original
bound to lie above the image of $a$.

Second, under AC it suffices to preserve partitions. Whenever
$\sup X=1$, the positive elements below members of $X$ form
a dense family. Choose a partition inside this family. A bound
for the image of $X$ also bounds the image of that partition,
so it must be one.

<details class="proof" markdown="1">
<summary>Proof of the partition criterion</summary>

If a positive $b$ met every member of $X$ in zero, each
member of $X$ would lie below $-b$. Their supremum one would
then lie below $-b$, giving $b=0$. Thus some meet
$b\cdot x$ is positive; it is a positive refinement of $b$
below a member of $X$. This proves the required density.

The already verified maximal-antichain construction, with
AC explicit, supplies a partition of one inside this dense
family. Preservation of its supremum proves preservation of
the supremum one of $X$. The preceding enlargement argument
then handles any supremum $a$. Complements turn infima into
suprema and back, so no separate selection is needed for
infima. Every family used here is an internal separated set
or an actual image under a graph.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]
variable {A B b0 b1 C c0 c1 D d0 d1 : V}
variable {bj bm cj cm dj dm : V → V → V} {bn cn dn : V → V}
variable {hB : IsBooleanAlgebraOn B b0 b1 bj bm bn}
variable {hC : IsBooleanAlgebraOn C c0 c1 cj cm cn}
variable {hD : IsBooleanAlgebraOn D d0 d1 dj dm dn}

/-- **Source:** Jech, Chapter 7, composing the maps used in Exercise 7.31, pp.79,88.
**Statement:** The actual composite of Boolean homomorphism graphs is a Boolean homomorphism.
**Proof:** Evaluate graph composition and apply the two operation equations in succession.
**Formalization:** Retains the exact domain and codomain carriers. -/
theorem IsBooleanHomomorphism.compose {f g : V}
    (hg : IsBooleanHomomorphism hC hD g) (hf : IsBooleanHomomorphism hB hC f) :
    IsBooleanHomomorphism hB hD (Jech.Chapter01.compose g f) := by
  refine ⟨compose_isFunctionFrom hg.function hf.function, ?_, ?_, ?_, ?_, ?_⟩
  · rw [value_compose_from hg.function hf.function hB.zero_mem, hf.map_zero, hg.map_zero]
  · rw [value_compose_from hg.function hf.function hB.one_mem, hf.map_one, hg.map_one]
  · intro x y hx hy
    rw [value_compose_from hg.function hf.function (hB.join_closed hx hy),
      hf.map_join hx hy, hg.map_join (function_value_mem hf.function hx) (function_value_mem hf.function hy),
      value_compose_from hg.function hf.function hx, value_compose_from hg.function hf.function hy]
  · intro x y hx hy
    rw [value_compose_from hg.function hf.function (hB.meet_closed hx hy),
      hf.map_meet hx hy, hg.map_meet (function_value_mem hf.function hx) (function_value_mem hf.function hy),
      value_compose_from hg.function hf.function hx, value_compose_from hg.function hf.function hy]
  · intro x hx
    rw [value_compose_from hg.function hf.function (hB.neg_closed hx), hf.map_neg hx,
      hg.map_neg (function_value_mem hf.function hx), value_compose_from hg.function hf.function hx]

/-- **Source:** Jech, Chapter 7, complete homomorphisms (7.26) and Exercise 7.31, pp.83,88.
**Statement:** A Boolean homomorphism preserving all existing suprema also preserves all existing infima.
**Proof:** Complement the source infimum, preserve its supremum, then complement back and identify the double complement image.
**Formalization:** Proves completeness from the supremum universal property without assuming either algebra complete. -/
theorem IsBooleanHomomorphism.complete_of_suprema {f : V}
    (hf : IsBooleanHomomorphism hB hC f)
    (hsup : ∀ {F a : V}, IsBooleanSupremum hB F a →
      IsBooleanSupremum hC (image (value f) F) (value f a)) :
    IsCompleteBooleanHomomorphism hB hC f := by
  refine ⟨hf, hsup, ?_⟩
  intro F a ha
  have hh := (hsup ha.complement_supremum).complement_image_infimum
  have him : image cn (image (value f) (image bn F)) = image (value f) F := by
    apply ext
    intro z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨t, ht, by rw [hf.map_neg (ha.1 t ht), hC.neg_neg (function_value_mem hf.function (ha.1 t ht))]⟩
    · intro hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      refine mem_image.mpr ⟨value f (bn x), mem_image.mpr ⟨bn x, mem_image.mpr ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      rw [hf.map_neg (ha.1 x hx), hC.neg_neg (function_value_mem hf.function (ha.1 x hx))]
  rw [him, hf.map_neg ha.2.1, hC.neg_neg (function_value_mem hf.function ha.2.1)] at hh
  exact hh

/-- **Source:** Jech, Chapter 7, the partition reduction in Exercise 7.31, pp.84,88.
**Statement:** Positive refinements of a family with supremum one form a dense subset.
**Proof:** A positive element disjoint from the whole family would have a complement bounding its supremum one, a contradiction.
**Formalization:** Uses the existing actual downward-family carrier and needs no Choice. -/
theorem IsBooleanSupremum.downward_dense {F : V} (hF : IsBooleanSupremum hB F b1) :
    IsDenseBooleanSubset hB (booleanFamilyDownward hB F) := by
  refine ⟨fun x hx => (mem_booleanPositive.mp (mem_sep.mp hx).1).1, ?_⟩
  intro b hb hbne
  have hex : ∃ x, x ∈ˢ F ∧ bm b x ≠ b0 := by
    apply Classical.byContradiction
    intro hn
    have hu : BooleanLE b0 bm bn b1 (bn b) := hF.2.2.2 _ (hB.neg_closed hb) (by
      intro x hx
      apply (hB.disjoint_iff_le_neg (hF.1 x hx) hb).mp
      rw [hB.meet_comm (hF.1 x hx) hb]
      exact Classical.byContradiction (fun h => hn ⟨x, hx, h⟩))
    have he := congrArg bn ((hB.one_le_iff (hB.neg_closed hb)).mp hu)
    rw [hB.neg_neg hb, hB.neg_one] at he
    exact hbne he
  obtain ⟨x, hx, hne⟩ := hex
  exact ⟨bm b x, mem_sep.mpr ⟨mem_booleanPositive.mpr ⟨hB.meet_closed hb (hF.1 x hx), hne⟩,
    x, hx, hB.meet_le_right hb (hF.1 x hx)⟩, hne, hB.meet_le_left hb (hF.1 x hx)⟩

/-- **Source:** Jech, Chapter 7, reducing complete preservation to unit sums, Exercise 7.31, p.88.
**Statement:** Preserving every existing supremum equal to one makes a Boolean homomorphism complete.
**Proof:** Adjoin the complement of a general supremum, apply unit preservation, and use the Boolean meet/join order equivalence; infima follow by complementation.
**Formalization:** Includes empty families and imposes no algebra-completeness or Choice hypothesis. -/
theorem IsBooleanHomomorphism.complete_of_unit_suprema {f : V}
    (hf : IsBooleanHomomorphism hB hC f)
    (hunit : ∀ {F : V}, IsBooleanSupremum hB F b1 →
      IsBooleanSupremum hC (image (value f) F) c1) :
    IsCompleteBooleanHomomorphism hB hC f := by
  apply hf.complete_of_suprema
  intro F a ha
  have hva := function_value_mem hf.function ha.2.1
  refine ⟨?_, hva, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact function_value_mem hf.function (ha.1 x hx)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact hf.monotone (ha.1 x hx) ha.2.1 (ha.2.2.1 x hx)
  · intro t ht hbound
    have hs : IsBooleanSupremum hB (binUnion F (sing (bn a))) b1 := by
      have hh := ha.union (hB.singleton_supremum (hB.neg_closed ha.2.1))
      rwa [hB.join_neg ha.2.1] at hh
    have hh := hunit hs
    have hu : BooleanLE c0 cm cn c1 (cj (cn (value f a)) t) := hh.2.2.2 _
      (hC.join_closed (hC.neg_closed hva) ht) (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        rcases mem_binUnion.mp hx with hx | hx
        · exact hC.le_trans (function_value_mem hf.function (ha.1 x hx)) ht
            (hC.join_closed (hC.neg_closed hva) ht)
            (hbound _ (mem_image.mpr ⟨x, hx, rfl⟩)) (hC.le_join_right (hC.neg_closed hva) ht)
        · rw [mem_sing.mp hx, hf.map_neg ha.2.1]
          exact hC.le_join_left (hC.neg_closed hva) ht)
    have hr := (hC.meet_le_iff_le_neg_join hva hC.one_mem ht).mpr hu
    rwa [hC.meet_one hva] at hr

/-- **Source:** Jech, Chapter 7, regularity and Exercise 7.31, pp.84,88.
**Statement:** Under AC a Boolean homomorphism carrying every source partition to a target family with supremum one is complete.
**Proof:** Refine an arbitrary unit-sum family by an actual partition in its dense downward family; preservation of that partition forces every image upper bound to equal one.
**Formalization:** The partition need not be selected uniformly for different families.
**Axiom note:** AC is used only for the existing maximal-antichain construction. -/
theorem IsBooleanHomomorphism.complete_of_partitions {f : V}
    (hf : IsBooleanHomomorphism hB hC f) (hAC : AxiomOfChoice V)
    (hpart : ∀ {W : V}, IsBooleanPartition hB W b1 →
      IsBooleanSupremum hC (image (value f) W) c1) :
    IsCompleteBooleanHomomorphism hB hC f := by
  apply hf.complete_of_unit_suprema
  intro F hF
  obtain ⟨W, hW, hWF⟩ := denseBooleanSubset_contains_partition hAC hF.downward_dense
  refine ⟨?_, hC.one_mem, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact function_value_mem hf.function (hF.1 x hx)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact hC.le_one (function_value_mem hf.function (hF.1 x hx))
  · intro t ht hu
    apply (hpart hW).2.2.2 t ht
    intro y hy
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    obtain ⟨_, x, hx, hwx⟩ := mem_sep.mp (hWF w hw)
    exact hC.le_trans (function_value_mem hf.function (hW.1.subset w hw))
      (function_value_mem hf.function (hF.1 x hx)) ht
      (hf.monotone (hW.1.subset w hw) (hF.1 x hx) hwx)
      (hu _ (mem_image.mpr ⟨x, hx, rfl⟩))

/-!
## Regular inclusions and dense completion maps

A regular subalgebra inclusion preserves partitions by
definition, so the criterion applies to its actual identity
graph. Neither algebra needs to be complete: the conclusion
concerns each bound that already exists in the subalgebra.

Completion embeddings also preserve every old existing bound.
Here density proves the assertion directly, without AC.
An alleged target upper bound below the image of an old
supremum would leave a positive difference. Density places a
positive old element in that difference. It is disjoint from
every original summand, while lying below their supremum,
which is impossible.

<details class="proof" markdown="1">
<summary>Proof of preservation by a completion embedding</summary>

Let $a=\sup X$ and let $t$ bound the embedded image of
$X$. If the image of $a$ did not lie below $t$, obtain an
old positive $b$ whose image lies below that of $a$ and
below $-t$. Every image of a member of $X$ lies below
$t$, so its meet with the image of $b$ is zero. The
embedding reflects zero meets, hence each member of $X$
lies below $-b$. Their supremum gives $a\le-b$, whereas
order reflection gives $b\le a$. Thus $b\le-b$, forcing
$b=0$. This contradiction establishes the least-bound
property. The infimum statement follows by complementation.

</details>
-/

/-- **Source:** Jech, Chapter 7, regular inclusions in Exercise 7.31, pp.84,88.
**Statement:** Under AC the internal inclusion graph of a regular Boolean subalgebra is a complete Boolean embedding.
**Proof:** Regularity preserves partitions, their inclusion images are unchanged, and the partition criterion gives completeness.
**Formalization:** Uses the actual identity graph on the smaller carrier and preserves every bound that exists there. -/
theorem IsRegularBooleanSubalgebra.inclusion_complete
    (hA : IsRegularBooleanSubalgebra hB A) (hAC : AxiomOfChoice V) :
    IsCompleteBooleanEmbedding (hA.subalgebra.booleanAlgebra hB) hB (identityOrderMap A) := by
  have he := hA.subalgebra.inclusion_embedding (hB := hB)
  refine ⟨he.1.complete_of_partitions hAC ?_, he.2⟩
  intro W hW
  rw [booleanInclusion_image hW.1.subset]
  exact (hA.partition_preserving hW).2

/-- **Source:** Jech, Chapter 7, completion embeddings in Lemma 7.12 and Exercise 7.31, pp.82,88.
**Statement:** Every completion embedding is a complete Boolean homomorphism on its original algebra.
**Proof:** A failed target least-bound comparison yields a positive old separator by density; reflecting its disjointness from every summand contradicts the original supremum.
**Formalization:** Proves preservation of existing bounds without any internal AC premise. -/
theorem IsBooleanCompletion.complete_homomorphism {f : V} (hf : IsBooleanCompletion hB hC f) :
    IsCompleteBooleanHomomorphism hB hC f := by
  apply hf.embedding.1.complete_of_suprema
  intro F a ha
  have hva := function_value_mem hf.embedding.1.function ha.2.1
  refine ⟨?_, hva, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact function_value_mem hf.embedding.1.function (ha.1 x hx)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact hf.embedding.1.monotone (ha.1 x hx) ha.2.1 (ha.2.2.1 x hx)
  · intro t ht hu
    apply Classical.byContradiction
    intro hn
    obtain ⟨b, hb, hbne, hba, hbnt⟩ := hf.separate_difference hva ht hn
    have hvb := function_value_mem hf.embedding.1.function hb
    have habn : BooleanLE b0 bm bn a (bn b) := ha.2.2.2 _ (hB.neg_closed hb) (by
      intro x hx
      have hvx := function_value_mem hf.embedding.1.function (ha.1 x hx)
      have hxnt : BooleanLE c0 cm cn (value f b) (cn (value f x)) := by
        exact hC.le_trans hvb (hC.neg_closed ht) (hC.neg_closed hvx) hbnt
          (hC.neg_antitone hvx ht (hu _ (mem_image.mpr ⟨x, hx, rfl⟩)))
      have hdis := (hC.disjoint_iff_le_neg hvb hvx).mpr hxnt
      have hxnb : BooleanLE c0 cm cn (value f x) (cn (value f b)) := by
        apply (hC.disjoint_iff_le_neg hvx hvb).mp
        rwa [hC.meet_comm hvx hvb]
      apply (hf.embedding.order_iff (ha.1 x hx) (hB.neg_closed hb)).mpr
      simpa only [hf.embedding.1.map_neg hb] using hxnb)
    have hbb := hB.le_trans hb ha.2.1 (hB.neg_closed hb)
      ((hf.embedding.order_iff hb ha.2.1).mpr hba) habn
    have hz := (hB.disjoint_iff_le_neg hb hb).mpr hbb
    rw [hB.meet_self hb] at hz
    exact hbne hz

/-- **Source:** Jech, Chapter 7, composite complete maps in Exercise 7.31, p.88.
**Statement:** The actual composite of complete Boolean homomorphisms is complete.
**Proof:** Preserve the two successive suprema and identify their nested image with the composite image; complements supply infima.
**Formalization:** The equality is proved for actual Replacement images and graph evaluations. -/
theorem IsCompleteBooleanHomomorphism.compose {f g : V}
    (hg : IsCompleteBooleanHomomorphism hC hD g) (hf : IsCompleteBooleanHomomorphism hB hC f) :
    IsCompleteBooleanHomomorphism hB hD (Jech.Chapter01.compose g f) := by
  apply (hg.toIsBooleanHomomorphism.compose hf.toIsBooleanHomomorphism).complete_of_suprema
  intro F a ha
  have hh := hg.map_supremum (hf.map_supremum ha)
  have he : image (value g) (image (value f) F) = image (value (Jech.Chapter01.compose g f)) F := by
    apply ext
    intro z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨x, hx, (value_compose_from hg.function hf.function (ha.1 x hx)).symm⟩
    · intro hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨value f x, mem_image.mpr ⟨x, hx, rfl⟩,
        value_compose_from hg.function hf.function (ha.1 x hx)⟩
  rw [he] at hh
  rw [value_compose_from hg.function hf.function ha.2.1]
  exact hh

/-- **Source:** Jech, Chapter 7, composite complete embeddings in Exercise 7.31, p.88.
**Statement:** Complete Boolean embeddings compose as actual internal graphs.
**Proof:** Combine complete homomorphism composition with composition of graph injections.
**Formalization:** Keeps both completeness and injectivity in the stated carriers. -/
theorem IsCompleteBooleanEmbedding.compose {f g : V}
    (hg : IsCompleteBooleanEmbedding hC hD g) (hf : IsCompleteBooleanEmbedding hB hC f) :
    IsCompleteBooleanEmbedding hB hD (Jech.Chapter01.compose g f) :=
  ⟨hg.1.compose hf.1, (IsInjectionFrom.comp
    (show IsInjectionFrom g C D from ⟨hg.1.function, hg.2⟩)
    (show IsInjectionFrom f B C from ⟨hf.1.function, hf.2⟩)).2⟩

/-- **Source:** Jech, Chapter 7, injectivity of extensions in Exercise 7.31, p.88.
**Statement:** A Boolean homomorphism is injective if only zero maps to zero.
**Proof:** Equal images annihilate each directed difference; zero reflection gives both comparisons and hence equality.
**Formalization:** Establishes injectivity of the actual function graph from its carrier-wise zero test. -/
theorem IsBooleanHomomorphism.injective_of_zero_reflecting {f : V}
    (hf : IsBooleanHomomorphism hB hC f)
    (hz : ∀ x, x ∈ˢ B → value f x = c0 → x = b0) : IsInjective f := by
  have hvalue : ∀ x y, x ∈ˢ B → y ∈ˢ B → value f x = value f y → BooleanLE b0 bm bn x y := by
    intro x y hx hy he
    apply hz _ (hB.difference_closed hx hy)
    change value f (bm x (bn y)) = c0
    rw [hf.map_meet hx (hB.neg_closed hy), hf.map_neg hy, he,
      hC.meet_neg (function_value_mem hf.function hy)]
  intro x y z hxz hyz
  have hx : x ∈ˢ B := hf.function.2.1 ▸ mem_dom.mpr ⟨z, hxz⟩
  have hy : y ∈ˢ B := hf.function.2.1 ▸ mem_dom.mpr ⟨z, hyz⟩
  have he := (value_eq_of_pair hf.function.1 hxz).trans (value_eq_of_pair hf.function.1 hyz).symm
  exact hB.le_antisymm hx hy (hvalue x y hx hy he) (hvalue y x hy hx he.symm)

end Jech.Chapter07

