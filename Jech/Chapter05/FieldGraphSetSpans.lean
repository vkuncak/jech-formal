import Jech.Chapter05.FieldGraphSpanDependence

/-!
# Set spans and products of generators

A linear span is the bounded intersection of the sets closed under
addition and multiplication by base-field scalars. For a finite
generator graph, this carrier agrees with the points that its finite
linear combinations reach. Products of points from two spans lie in
the span of the pairwise products of the generators.
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** A carrier subset is linearly closed when it contains zero
and is closed under addition and multiplication by mapped scalars.
**Rationale:** This is the closure needed for spans over a base field.
**Formalization:** The scalars and vectors are members of internal carriers. -/
structure IsFieldGraphLinearClosed (K F e W : V) : Prop where
  subset : W ⊆ˢ FieldGraph.carrier F
  zero_mem : FieldGraph.zero F ∈ˢ W
  add_mem : ∀ {x y}, x ∈ˢ W → y ∈ˢ W → FieldGraph.add F x y ∈ˢ W
  scale_mem : ∀ {a x}, a ∈ˢ FieldGraph.carrier K → x ∈ˢ W →
    FieldGraph.mul F (value e a) x ∈ˢ W

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** The span of a set consists of the points belonging to every
linearly closed set that contains it.
**Rationale:** Intersecting the containing sets gives the smallest one.
**Formalization:** Separate from the target field, with all sets quantified
over the given set universe. -/
noncomputable def fieldGraphSpan (K F e A : V) : V :=
  sep (FieldGraph.carrier F) (fun x =>
    ∀ W, IsFieldGraphLinearClosed K F e W → A ⊆ˢ W → x ∈ˢ W)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** An element of a span is a carrier point in every eligible
linearly closed set.
**Proof:** Expand bounded Separation.
**Formalization:** The target field supplies the explicit carrier bound. -/
theorem mem_fieldGraphSpan {K F e A x : V} :
    x ∈ˢ fieldGraphSpan K F e A ↔ x ∈ˢ FieldGraph.carrier F ∧
      ∀ W, IsFieldGraphLinearClosed K F e W → A ⊆ˢ W → x ∈ˢ W :=
  mem_sep

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** A span is linearly closed.
**Proof:** Its operations preserve the carrier and the conditions of
every containing linearly closed set.
**Formalization:** All operations are evaluated from their field graphs. -/
theorem fieldGraphSpan_linearClosed {K F e : V} (hF : IsFieldGraph F)
    (he : IsFieldGraphEmbedding K F e) (A : V) :
    IsFieldGraphLinearClosed K F e (fieldGraphSpan K F e A) := by
  refine ⟨fun _ h => sep_subset _ h, mem_fieldGraphSpan.mpr ⟨hF.zero_mem, fun _ h _ => h.zero_mem⟩, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨hxF, hx⟩ := mem_fieldGraphSpan.mp hx
    obtain ⟨hyF, hy⟩ := mem_fieldGraphSpan.mp hy
    exact mem_fieldGraphSpan.mpr ⟨hF.add_closed hxF hyF, fun W hW hA => hW.add_mem (hx W hW hA) (hy W hW hA)⟩
  · intro a x ha hx
    obtain ⟨hxF, hx⟩ := mem_fieldGraphSpan.mp hx
    exact mem_fieldGraphSpan.mpr ⟨hF.mul_closed (he.value_mem ha) hxF,
      fun W hW hA => hW.scale_mem ha (hx W hW hA)⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Every carrier-bounded generator belongs to the span.
**Proof:** Every eligible set contains it.
**Formalization:** The claim is a literal inclusion of internal sets. -/
theorem subset_fieldGraphSpan {K F e A : V} (hA : A ⊆ˢ FieldGraph.carrier F) :
    A ⊆ˢ fieldGraphSpan K F e A :=
  fun x hx => mem_fieldGraphSpan.mpr ⟨hA x hx, fun _ _ hW => hW x hx⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Every linearly closed set containing the generators contains the span.
**Proof:** Test the defining membership condition at that set.
**Formalization:** The proof uses internal subset inclusion. -/
theorem fieldGraphSpan_minimal {K F e A W : V} (hW : IsFieldGraphLinearClosed K F e W)
    (hA : A ⊆ˢ W) : fieldGraphSpan K F e A ⊆ˢ W :=
  fun _ hx => (mem_fieldGraphSpan.mp hx).2 W hW hA

private theorem sum_in_closed {K F e W n terms : V} (hF : IsFieldGraph F)
    (hW : IsFieldGraphLinearClosed K F e W) (hn : n ∈ˢ (omega : V))
    (h : ∀ i, i ∈ˢ n → value terms i ∈ˢ W) :
    fieldGraphFiniteSum F terms n ∈ˢ W := by
  revert h
  refine natural_induction (fun n => (∀ i, i ∈ˢ n → value terms i ∈ˢ W) →
    fieldGraphFiniteSum F terms n ∈ˢ W) ?_ ?_ hn
  · intro _
    rw [fieldGraphFiniteSum_zero hF]
    exact hW.zero_mem
  · intro k hk ih h
    rw [fieldGraphFiniteSum_succ hF hk (fun i hi => hW.subset _ (h i hi))]
    exact hW.add_mem (ih (fun i hi => h i (mem_vsucc.mpr (Or.inl hi)))) (h _ (self_mem_vsucc _))

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** A finite combination belongs to the span of the range of
its generator graph.
**Proof:** Each term is a scalar multiple of a generator, and finite
sums stay in any linearly closed set that contains the generators.
**Formalization:** The coefficient graph and generator graph share their
actual domain. -/
theorem InFieldGraphSpan.mem_setSpan {K F e s x : V} (hF : IsFieldGraph F)
    (he : IsFieldGraphEmbedding K F e) (hn : dom s ∈ˢ (omega : V))
    (hs : IsFunctionFrom s (dom s) (FieldGraph.carrier F))
    (hx : InFieldGraphSpan K F e s x) : x ∈ˢ fieldGraphSpan K F e (ran s) := by
  obtain ⟨c, hc, rfl⟩ := hx
  have hmW (W : V) (hW : IsFieldGraphLinearClosed K F e W) (hSW : ran s ⊆ˢ W) :
      fieldGraphLinearCombination F e s c (dom s) ∈ˢ W := by
    apply sum_in_closed hF hW hn
    intro i hi
    have hv := function_value_mem hs hi
    have hw := function_value_mem hc hi
    rw [fieldGraphCombinationTerms_value hF he hi hw hv]
    exact hW.scale_mem hw (hSW _ (value_mem_ran hs.1 hi))
  have hspan := fieldGraphSpan_linearClosed hF he (ran s)
  exact hmW _ hspan (subset_fieldGraphSpan hs.2.2)

private theorem sum_coeff_zero {K F e n s c : V} (hF : IsFieldGraph F)
    (he : IsFieldGraphEmbedding K F e) (hn : n ∈ˢ (omega : V))
    (hs : IsFunctionFrom s n (FieldGraph.carrier F)) (hc : IsFunctionFrom c n (FieldGraph.carrier K))
    (hcz : ∀ i, i ∈ˢ n → value c i = FieldGraph.zero K) :
    fieldGraphLinearCombination F e s c n = FieldGraph.zero F := by
  apply fieldGraphFiniteSum_zero_of_values hF hn
  intro i hi
  have hsi := function_value_mem hs hi
  rw [fieldGraphCombinationTerms_value hF he hi (function_value_mem hc hi) hsi,
    hcz i hi, he.map_zero, hF.zero_mul hsi]

private theorem span_by_combination_linearClosed {K F e s : V} (hK : IsFieldGraph K)
    (hF : IsFieldGraph F) (he : IsFieldGraphEmbedding K F e) (hn : dom s ∈ˢ (omega : V))
    (hs : IsFunctionFrom s (dom s) (FieldGraph.carrier F)) :
    IsFieldGraphLinearClosed K F e (sep (FieldGraph.carrier F) (InFieldGraphSpan K F e s)) := by
  let D := dom s
  let z := boundedGraph D (FieldGraph.carrier K) (fun _ => FieldGraph.zero K)
  have hz : IsFunctionFrom z D (FieldGraph.carrier K) :=
    boundedGraph_isFunctionFrom (fun _ _ => hK.zero_mem)
  have hzv (i : V) (hi : i ∈ˢ D) : value z i = FieldGraph.zero K :=
    value_boundedGraph hi hK.zero_mem
  have zsum := sum_coeff_zero hF he hn hs hz hzv
  refine ⟨sep_subset, mem_sep.mpr ⟨hF.zero_mem, z, hz, zsum⟩, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨hxF, c, hc, ec⟩ := mem_sep.mp hx
    obtain ⟨hyF, d, hd, ed⟩ := mem_sep.mp hy
    let o := FieldGraph.one K
    let b (i : V) := FieldGraph.add K (FieldGraph.mul K o (value d i)) (FieldGraph.mul K o (value c i))
    let B := boundedGraph D (FieldGraph.carrier K) b
    have hB (i : V) (hi : i ∈ˢ D) : b i ∈ˢ FieldGraph.carrier K :=
      hK.add_closed (hK.mul_closed hK.one_mem (function_value_mem hd hi))
        (hK.mul_closed hK.one_mem (function_value_mem hc hi))
    refine mem_sep.mpr ⟨hF.add_closed hxF hyF, B, boundedGraph_isFunctionFrom hB, ?_⟩
    have heq (i : V) (hi : i ∈ˢ D) : value B i = b i := value_boundedGraph hi (hB i hi)
    rw [fieldGraphLinearCombination_mix hK hF he hn hs hc hd (boundedGraph_isFunctionFrom hB)
        hK.one_mem hK.one_mem heq, ec, ed]
    change FieldGraph.add F (FieldGraph.mul F (value e (FieldGraph.one K)) y)
      (FieldGraph.mul F (value e (FieldGraph.one K)) x) = _
    rw [he.map_one, hF.one_mul hyF, hF.one_mul hxF, hF.add_comm hyF hxF]
  · intro a x ha hx
    obtain ⟨hxF, c, hc, ec⟩ := mem_sep.mp hx
    let b (i : V) := FieldGraph.add K (FieldGraph.mul K a (value c i))
      (FieldGraph.mul K (FieldGraph.zero K) (value c i))
    let B := boundedGraph D (FieldGraph.carrier K) b
    have hB (i : V) (hi : i ∈ˢ D) : b i ∈ˢ FieldGraph.carrier K :=
      hK.add_closed (hK.mul_closed ha (function_value_mem hc hi))
        (hK.mul_closed hK.zero_mem (function_value_mem hc hi))
    refine mem_sep.mpr ⟨hF.mul_closed (he.value_mem ha) hxF, B, boundedGraph_isFunctionFrom hB, ?_⟩
    have heq (i : V) (hi : i ∈ˢ D) : value B i = b i := value_boundedGraph hi (hB i hi)
    rw [fieldGraphLinearCombination_mix hK hF he hn hs hc hc (boundedGraph_isFunctionFrom hB)
      ha hK.zero_mem heq, ec, he.map_zero, hF.zero_mul hxF, hF.add_zero (hF.mul_closed (he.value_mem ha) hxF)]

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** A point of the span of a finite generator graph is a finite
linear combination on that graph.
**Proof:** The combination points form a linearly closed set. For each
generator, use the coefficient graph supported at one occurrence.
**Formalization:** Both the support position and the coefficient graph
belong to the set universe. -/
theorem mem_fieldGraphSpan_in_combination {K F e s x : V} (hK : IsFieldGraph K)
    (hF : IsFieldGraph F) (he : IsFieldGraphEmbedding K F e) (hn : dom s ∈ˢ (omega : V))
    (hs : IsFunctionFrom s (dom s) (FieldGraph.carrier F))
    (hx : x ∈ˢ fieldGraphSpan K F e (ran s)) : InFieldGraphSpan K F e s x := by
  classical
  let W := sep (FieldGraph.carrier F) (InFieldGraphSpan K F e s)
  have hW : IsFieldGraphLinearClosed K F e W := span_by_combination_linearClosed hK hF he hn hs
  have hrel : ran s ⊆ˢ W := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_ran.mp hy
    have hjd := mem_dom.mpr ⟨y, hj⟩
    have hjv := value_eq_of_pair hs.1 hj
    let C (i : V) := if i = j then FieldGraph.one K else FieldGraph.zero K
    let c := boundedGraph (dom s) (FieldGraph.carrier K) C
    have hc (i : V) (_ : i ∈ˢ dom s) : C i ∈ˢ FieldGraph.carrier K := by
      by_cases he : i = j
      · simpa [C, he] using hK.one_mem
      · simpa [C, he] using hK.zero_mem
    have hf := boundedGraph_isFunctionFrom hc
    refine mem_sep.mpr ⟨hs.2.2 _ hy, c, hf, ?_⟩
    let terms := fieldGraphCombinationTerms F e s c (dom s)
    have hvalue (i : V) (hi : i ∈ˢ dom s) : value terms i =
        FieldGraph.mul F (value e (C i)) (value s i) := by
      rw [fieldGraphCombinationTerms_value hF he hi (function_value_mem hf hi)
        (function_value_mem hs hi), value_boundedGraph hi (hc i hi)]
    have hvalF (i : V) (hi : i ∈ˢ dom s) : value terms i ∈ˢ FieldGraph.carrier F :=
      (hvalue i hi).symm ▸ hF.mul_closed (he.value_mem (hc i hi)) (function_value_mem hs hi)
    unfold fieldGraphLinearCombination
    rw [fieldGraphFiniteSum_eq_single hF hn hjd hvalF (by
      intro i hi hij
      rw [hvalue i hi, show C i = FieldGraph.zero K from ite_eq_right hij,
        he.map_zero, hF.zero_mul (function_value_mem hs hi)]), hvalue j hjd,
      show C j = FieldGraph.one K from ite_eq_left rfl, he.map_one,
      hF.one_mul (function_value_mem hs hjd), hjv]
  exact (mem_sep.mp (fieldGraphSpan_minimal hW hrel x hx)).2


private theorem mul_preimage_linearClosed {K F e W a : V} (hF : IsFieldGraph F)
    (he : IsFieldGraphEmbedding K F e) (ha : a ∈ˢ FieldGraph.carrier F)
    (hW : IsFieldGraphLinearClosed K F e W) :
    IsFieldGraphLinearClosed K F e
      (sep (FieldGraph.carrier F) (fun x => FieldGraph.mul F a x ∈ˢ W)) := by
  refine ⟨sep_subset, ?_, ?_, ?_⟩
  · refine mem_sep.mpr ⟨hF.zero_mem, ?_⟩
    rw [hF.mul_zero ha]
    exact hW.zero_mem
  · intro x y hx hy
    obtain ⟨hxF, hx⟩ := mem_sep.mp hx
    obtain ⟨hyF, hy⟩ := mem_sep.mp hy
    refine mem_sep.mpr ⟨hF.add_closed hxF hyF, ?_⟩
    rw [hF.mul_add ha hxF hyF]
    exact hW.add_mem hx hy
  · intro c x hc hx
    obtain ⟨hxF, hx⟩ := mem_sep.mp hx
    have hce := he.value_mem hc
    refine mem_sep.mpr ⟨hF.mul_closed hce hxF, ?_⟩
    rw [← hF.mul_assoc ha hce hxF, hF.mul_comm ha hce, hF.mul_assoc hce ha hxF]
    exact hW.scale_mem hc hx

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** If each pair of generators multiplies into a linearly closed
set, so does each pair of points in the corresponding spans.
**Proof:** For any fixed point, the preimage of the closed set under
multiplying by that point is closed. Apply span minimality twice.
**Formalization:** Each preimage is a Separation subset of the carrier. -/
theorem fieldGraphSpan_mul_mem_of_generators {K F e A B W x y : V}
    (hF : IsFieldGraph F) (he : IsFieldGraphEmbedding K F e)
    (hA : A ⊆ˢ FieldGraph.carrier F) (hB : B ⊆ˢ FieldGraph.carrier F)
    (hW : IsFieldGraphLinearClosed K F e W)
    (hprod : ∀ a, a ∈ˢ A → ∀ b, b ∈ˢ B → FieldGraph.mul F a b ∈ˢ W)
    (hx : x ∈ˢ fieldGraphSpan K F e A) (hy : y ∈ˢ fieldGraphSpan K F e B) :
    FieldGraph.mul F x y ∈ˢ W := by
  have hXF := (mem_fieldGraphSpan.mp hx).1
  have mid (b : V) (hb : b ∈ˢ B) : FieldGraph.mul F x b ∈ˢ W := by
    have hBF := hB b hb
    have hsub : A ⊆ˢ sep (FieldGraph.carrier F) (fun a => FieldGraph.mul F b a ∈ˢ W) := by
      intro a ha
      refine mem_sep.mpr ⟨hA a ha, ?_⟩
      rw [hF.mul_comm hBF (hA a ha)]
      exact hprod a ha b hb
    have hm := (mem_sep.mp (fieldGraphSpan_minimal
      (mul_preimage_linearClosed hF he hBF hW) hsub x hx)).2
    rwa [hF.mul_comm hBF hXF] at hm
  have hsub : B ⊆ˢ sep (FieldGraph.carrier F) (fun b => FieldGraph.mul F x b ∈ˢ W) :=
    fun b hb => mem_sep.mpr ⟨hB b hb, mid b hb⟩
  exact (mem_sep.mp (fieldGraphSpan_minimal (mul_preimage_linearClosed hF he hXF hW) hsub y hy)).2

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Definition:** Take all products of one generator from each of two sets.
**Rationale:** Their span controls products of points in the original spans.
**Formalization:** A Replacement image of the internal Cartesian product
forms the generator set. -/
noncomputable def fieldGraphProductGenerators (F A B : V) : V :=
  image (fun p => FieldGraph.mul F (pairFirst p) (pairSecond p)) (prod A B)

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** Members of the product generator set are the required pairwise products.
**Proof:** Expand image and Cartesian-product membership.
**Formalization:** Both witnesses are internal generator points. -/
theorem mem_fieldGraphProductGenerators {F A B x : V} :
    x ∈ˢ fieldGraphProductGenerators F A B ↔
      ∃ a, a ∈ˢ A ∧ ∃ b, b ∈ˢ B ∧ x = FieldGraph.mul F a b := by
  constructor
  · intro hx
    obtain ⟨p, hp, hx⟩ := mem_image.mp hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hp
    exact ⟨a, ha, b, hb, by simpa only [pairFirst_kpair, pairSecond_kpair] using hx⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact mem_image.mpr ⟨kpair a b, kpair_mem_prod.mpr ⟨ha, hb⟩,
      by rw [pairFirst_kpair, pairSecond_kpair]⟩

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** A product of two points in spans belongs to the span of the
pairwise products of their generators.
**Proof:** Each generator product belongs to that span, so extend the
claim to the original spans by bilinearity.
**Formalization:** All spans are bounded subsets of the same carrier. -/
theorem fieldGraphSpan_mul_mem {K F e A B x y : V}
    (hF : IsFieldGraph F) (he : IsFieldGraphEmbedding K F e)
    (hA : A ⊆ˢ FieldGraph.carrier F) (hB : B ⊆ˢ FieldGraph.carrier F)
    (hx : x ∈ˢ fieldGraphSpan K F e A) (hy : y ∈ˢ fieldGraphSpan K F e B) :
    FieldGraph.mul F x y ∈ˢ fieldGraphSpan K F e (fieldGraphProductGenerators F A B) := by
  have hsub : fieldGraphProductGenerators F A B ⊆ˢ FieldGraph.carrier F := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_fieldGraphProductGenerators.mp hz
    exact hF.mul_closed (hA a ha) (hB b hb)
  exact fieldGraphSpan_mul_mem_of_generators hF he hA hB
    (fieldGraphSpan_linearClosed hF he _) (fun a ha b hb => subset_fieldGraphSpan hsub _
      (mem_fieldGraphProductGenerators.mpr ⟨a, ha, b, hb, rfl⟩)) hx hy

/-- **Source:** Jech, Chapter 5, algebraic-closure application, p. 50.
**Statement:** An embedding sends a span into the span of its image over
the correspondingly mapped base field.
**Proof:** Pull back any eligible closed set from the target. Preservation
of operations gives linear closure of the pullback.
**Formalization:** Both the image and the pullback are internal sets. -/
theorem fieldGraphSpan_map {K F G e g A x : V} (hF : IsFieldGraph F)
    (he : IsFieldGraphEmbedding K F e) (hg : IsFieldGraphEmbedding F G g)
    (hA : A ⊆ˢ FieldGraph.carrier F) (hx : x ∈ˢ fieldGraphSpan K F e A) :
    value g x ∈ˢ fieldGraphSpan K G (compose g e) (directImage g A) := by
  refine mem_fieldGraphSpan.mpr ⟨hg.value_mem (mem_fieldGraphSpan.mp hx).1, ?_⟩
  intro W hW hAW
  let T := sep (FieldGraph.carrier F) (fun a => value g a ∈ˢ W)
  have hT : IsFieldGraphLinearClosed K F e T := by
    refine ⟨sep_subset, ?_, ?_, ?_⟩
    · refine mem_sep.mpr ⟨hF.zero_mem, ?_⟩
      rw [hg.map_zero]
      exact hW.zero_mem
    · intro a b ha hb
      obtain ⟨haF, haW⟩ := mem_sep.mp ha
      obtain ⟨hbF, hbW⟩ := mem_sep.mp hb
      refine mem_sep.mpr ⟨hF.add_closed haF hbF, ?_⟩
      rw [hg.map_add haF hbF]
      exact hW.add_mem haW hbW
    · intro c a hc ha
      obtain ⟨haF, haW⟩ := mem_sep.mp ha
      refine mem_sep.mpr ⟨hF.mul_closed (he.value_mem hc) haF, ?_⟩
      rw [hg.map_mul (he.value_mem hc) haF, ← hg.value_comp he hc]
      exact hW.scale_mem hc haW
  have hAT : A ⊆ˢ T := by
    intro a ha
    refine mem_sep.mpr ⟨hA a ha, hAW _ ?_⟩
    exact mem_directImage.mpr ⟨a, ha, hg.pair (hA a ha)⟩
  exact (mem_sep.mp (fieldGraphSpan_minimal hT hAT x hx)).2

end Jech.Chapter05
