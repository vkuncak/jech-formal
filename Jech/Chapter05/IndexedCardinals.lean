import Jech.Chapter05.CardinalArithmetic

/-!
# Infinite sums and products

## Sets indexed by an actual set

An indexed family is represented by an internal graph $F$, whose value
at $i$ is the set $X_i$. The index set $I$ is also internal. The
definitions below use precisely those values at members of $I$.

The ordinary union forgets which set an element came from. For the
**disjoint sum**, retain that information by replacing $x\in X_i$
with the pair $(i,x)$. The resulting tagged fibres are disjoint even
when the original sets overlap. Taking the cardinality of this
tagged union defines the infinite cardinal sum in equation (5.12).

For a **product**, an element must specify one member of every fibre:
it is an actual function graph $f$ with domain exactly $I$ and
$f(i)\in X_i$ for every $i\in I$. All its values belong to the
union of the family, so the product is a Separation subset of an
already constructed internal function set. Taking its cardinality
gives the cardinal product of equation (5.15).

An empty index set has no coordinates to fill: its product contains
the one empty function. An empty fibre at an actual index makes the
product empty. When every fibre is nonempty, the explicit Choice
premise supplies one simultaneous selection, hence a product element.

<details class="proof" markdown="1">
<summary>Set bounds and the product membership criterion</summary>

Replacement forms the family of values and its union. Replacement
also forms each tagged fibre and their union. For the product, separate
the functions on $I$ into the union whose coordinate values satisfy
the required fibre conditions. Conversely, a function with those
conditions has every range member in the union, so it belongs to the
bounding function set. This proves the exact membership criterion.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, union of an indexed family in equation (5.12), p.52.
**Definition:** Take the union of the values of the internal family graph over its stated index set.
**Rationale:** This gives a common bound for all fibre elements.
**Formalization:** Replacement and Union form the actual set. -/
noncomputable def indexedUnion (I F : V) : V := sUnion (image (value F) I)

/-- **Source:** Jech, Chapter 5, indexed-union membership, p.52.
**Statement:** An element belongs to the indexed union exactly when it belongs to a fibre at an actual index.
**Proof:** Expand Union and Replacement membership.
**Formalization:** Does not require irrelevant off-index values to satisfy any condition. -/
theorem mem_indexedUnion {I F x : V} :
    x ∈ˢ indexedUnion I F ↔ ∃ i, i ∈ˢ I ∧ x ∈ˢ value F i := by
  constructor
  · intro h
    obtain ⟨X, hX, hx⟩ := mem_sUnion.mp h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hX
    exact ⟨i, hi, hx⟩
  · rintro ⟨i, hi, hx⟩
    exact mem_sUnion.mpr ⟨value F i, mem_image.mpr ⟨i, hi, rfl⟩, hx⟩

/-- **Source:** Jech, Chapter 5, disjoint sum in equation (5.12), p.52.
**Definition:** The indexed disjoint sum contains every pair of an index and an element of its fibre.
**Rationale:** The tag distinguishes equal elements occurring in different fibres.
**Formalization:** Each fibre image and their indexed union are actual internal sets. -/
noncomputable def indexedSum (I F : V) : V :=
  sUnion (image (fun i => image (kpair i) (value F i)) I)

/-- **Source:** Jech, Chapter 5, indexed disjoint-sum membership, p.52.
**Statement:** A sum element is exactly an index-element pair with the stated fibre membership.
**Proof:** Decode the two Replacement images and their Union.
**Formalization:** Records both components of the actual Kuratowski pair. -/
theorem mem_indexedSum {I F p : V} :
    p ∈ˢ indexedSum I F ↔ ∃ i, i ∈ˢ I ∧ ∃ x, x ∈ˢ value F i ∧ p = kpair i x := by
  constructor
  · intro h
    obtain ⟨X, hX, hp⟩ := mem_sUnion.mp h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hX
    obtain ⟨x, hx, he⟩ := mem_image.mp hp
    exact ⟨i, hi, x, hx, he⟩
  · rintro ⟨i, hi, x, hx, rfl⟩
    exact mem_sUnion.mpr ⟨image (kpair i) (value F i), mem_image.mpr ⟨i, hi, rfl⟩,
      mem_image.mpr ⟨x, hx, rfl⟩⟩

/-- **Source:** Jech, Chapter 5, tagged indexed fibres, p.52.
**Statement:** A specified pair belongs to the sum exactly when its first coordinate is an index and its second belongs to that fibre.
**Proof:** Apply ordered-pair injectivity to the preceding characterization.
**Formalization:** This is the main graph-construction interface for indexed sums. -/
theorem kpair_mem_indexedSum {I F i x : V} :
    kpair i x ∈ˢ indexedSum I F ↔ i ∈ˢ I ∧ x ∈ˢ value F i := by
  constructor
  · intro h
    obtain ⟨j, hj, y, hy, he⟩ := mem_indexedSum.mp h
    have hp := kpair_inj he
    cases hp.1
    cases hp.2
    exact ⟨hj, hy⟩
  · rintro ⟨hi, hx⟩
    exact mem_indexedSum.mpr ⟨i, hi, x, hx, rfl⟩

/-- **Source:** Jech, Chapter 5, equation (5.14), p.53.
**Definition:** The indexed product consists of the internal functions with the prescribed value in each indexed fibre.
**Rationale:** A function into the family union is a bounded candidate for a simultaneous selection.
**Formalization:** Separation from an actual function set gives the actual product carrier. -/
noncomputable def indexedProduct (I F : V) : V :=
  sep (functionSet I (indexedUnion I F)) (fun f => ∀ i, i ∈ˢ I → value f i ∈ˢ value F i)

/-- **Source:** Jech, Chapter 5, equation (5.14), p.53.
**Statement:** Product membership means functionality, exact index domain, and membership in every corresponding fibre.
**Proof:** The coordinate conditions imply the required range bound by the indexed union.
**Formalization:** Gives the source definition with all graph conditions explicit. -/
theorem mem_indexedProduct {I F f : V} :
    f ∈ˢ indexedProduct I F ↔ IsFunction f ∧ dom f = I ∧
      ∀ i, i ∈ˢ I → value f i ∈ˢ value F i := by
  constructor
  · intro h
    have hp := mem_sep.mp h
    have hf := mem_functionSet.mp hp.1
    exact ⟨hf.1, hf.2.1, hp.2⟩
  · rintro ⟨hf, hd, hv⟩
    refine mem_sep.mpr ⟨mem_functionSet.mpr ⟨hf, hd, ?_⟩, hv⟩
    intro x hx
    obtain ⟨i, hi⟩ := mem_ran.mp hx
    have hiI := hd ▸ mem_dom.mpr ⟨x, hi⟩
    have he := value_eq_of_pair hf hi
    exact mem_indexedUnion.mpr ⟨i, hiI, he ▸ hv i hiI⟩

/-- **Source:** Jech, Chapter 5, product elements as functions, p.53.
**Statement:** Every product element is a function from the index set into the family union.
**Proof:** Use the product's bounding function-set membership.
**Formalization:** Exposes a reusable exact-domain function certificate. -/
theorem indexedProduct_function {I F f : V} (hf : f ∈ˢ indexedProduct I F) :
    IsFunctionFrom f I (indexedUnion I F) := mem_functionSet.mp (mem_sep.mp hf).1

/-- **Source:** Jech, Chapter 5, specified simultaneous product values, p.53.
**Statement:** An assignment choosing a member of each fibre gives a product element as an actual graph.
**Proof:** The graph has exact domain and its evaluations satisfy the coordinate conditions.
**Formalization:** This bridge does not assume Choice; the assignment is already supplied. -/
theorem graph_mem_indexedProduct {I F : V} {G : V → V}
    (hG : ∀ i, i ∈ˢ I → G i ∈ˢ value F i) : graph I G ∈ˢ indexedProduct I F := by
  apply mem_indexedProduct.mpr
  refine ⟨graph_isFunction I G, dom_graph I G, ?_⟩
  intro i hi
  rw [value_graph_on I G hi]
  exact hG i hi

/-- **Source:** Jech, Chapter 5, empty index product in equation (5.14), p.53.
**Statement:** The product over the empty index set consists of the one empty function.
**Proof:** Its bounding function set is the singleton empty graph, and the coordinate conditions are vacuous.
**Formalization:** Retains the standard empty-product convention needed by König's theorem. -/
theorem indexedProduct_empty (F : V) : indexedProduct empty F = sing empty := by
  apply ext
  intro f
  constructor
  · intro hf
    have h := (mem_sep.mp hf).1
    rwa [functionSet_empty_domain] at h
  · intro hf
    apply mem_sep.mpr
    refine ⟨?_, fun i hi => (not_mem_empty i hi).elim⟩
    rwa [functionSet_empty_domain]

/-- **Source:** Jech, Chapter 5, products with an empty factor, p.53.
**Statement:** If one indexed fibre is empty, the entire product is empty.
**Proof:** Any putative product function would have a value in the empty fibre.
**Formalization:** The empty fibre occurs at an actual member of the index set. -/
theorem indexedProduct_empty_of_empty_fibre {I F i : V} (hi : i ∈ˢ I)
    (hFi : value F i = empty) : indexedProduct I F = empty := by
  apply ext
  intro f
  constructor
  · intro hf
    have hv := (mem_indexedProduct.mp hf).2.2 i hi
    rw [hFi] at hv
    exact (not_mem_empty _ hv).elim
  · exact fun hf => (not_mem_empty f hf).elim

/-- **Source:** Jech, Chapter 5, nonempty products under AC, p.53.
**Statement:** A product of nonempty indexed fibres is nonempty under the explicit Choice premise.
**Proof:** Apply bounded simultaneous selection inside the family union.
**Formalization:** The selected tuple is a single actual internal function graph.
**Axiom note:** Simultaneous selection is exactly the supplied AC hypothesis. -/
theorem indexedProduct_nonempty (hAC : AxiomOfChoice V) {I F : V}
    (hne : ∀ i, i ∈ˢ I → value F i ≠ empty) : ∃ f, f ∈ˢ indexedProduct I F := by
  obtain ⟨f, hf, hv⟩ := hAC.select I (indexedUnion I F) (fun i x => x ∈ˢ value F i) (by
    intro i hi
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr (hne i hi)
    exact ⟨x, mem_indexedUnion.mpr ⟨i, hi, hx⟩, hx⟩)
  exact ⟨f, mem_indexedProduct.mpr ⟨hf.1, hf.2.1, hv⟩⟩

/-- **Source:** Jech, Chapter 5, equation (5.12), p.52.
**Definition:** The indexed cardinal sum is the cardinality of the tagged sum carrier.
**Rationale:** Tags provide canonical disjoint representatives of every fibre.
**Formalization:** Takes the cardinality of an actual internal set under explicit AC. -/
noncomputable def indexedCardinalSum (hAC : AxiomOfChoice V) (I F : V) : V :=
  cardinality hAC (indexedSum I F)

/-- **Source:** Jech, Chapter 5, equation (5.15), p.53.
**Definition:** The indexed cardinal product is the cardinality of the actual dependent function set.
**Rationale:** It counts all tuples with the stated coordinate restrictions.
**Formalization:** This cardinal representative is distinguished from the underlying product carrier. -/
noncomputable def indexedCardinalProduct (hAC : AxiomOfChoice V) (I F : V) : V :=
  cardinality hAC (indexedProduct I F)

/-!
## Independence of the representatives

The definitions must depend only on the size of each fibre. Suppose
$X_i$ and $Y_i$ are equinumerous for every $i$. The assertion for each
index separately does not yet give a single internal family of
bijections. This is precisely where Choice enters: all possible
fibre bijections lie in one bounded power set, so AC selects an
actual graph of bijections indexed by $I$.

Apply the chosen bijection inside each tagged summand to transport a
sum element. For a product element, apply it separately to every
coordinate, obtaining another actual function graph on $I$.
The fibre inverse maps reverse both constructions.

<details class="proof" markdown="1">
<summary>Bounded selection and coordinatewise transport</summary>

Every graph from $X_i$ to $Y_i$ is a subset of
$(\bigcup_i X_i)\times(\bigcup_i Y_i)$. Thus all candidate
bijections belong to the power set of this one internal product.
The bounded AC selection theorem yields a graph $B$ whose value
$B(i)$ is a bijection $X_i\to Y_i$.

For sums use $(i,x)\mapsto(i,B(i)(x))$. For products send $f$
to the graph $i\mapsto B(i)(f(i))$. The same formulas using the
inverse fibre graphs give two-sided inverse maps. Taking cardinalities
therefore removes all dependence on the fibre representatives.

</details>
-/

/-- **Source:** Jech, Chapter 5, representative independence and Exercises 5.9–5.10, pp.52–53,60.
**Statement:** Pointwise equinumerous fibres admit one internal indexed family of bijections under AC.
**Proof:** Bound every candidate graph by a common product power set and apply bounded simultaneous selection.
**Formalization:** The output is an actual function graph whose values are actual bijection graphs.
**Axiom note:** This is the explicit simultaneous-choice step in representative independence. -/
theorem choose_fibre_bijections (hAC : AxiomOfChoice V) {I F G : V}
    (h : ∀ i, i ∈ˢ I → EquinumerousSets (value F i) (value G i)) :
    ∃ B, IsFunctionFrom B I (power (prod (indexedUnion I F) (indexedUnion I G))) ∧
      ∀ i, i ∈ˢ I → IsBijectionFrom (value B i) (value F i) (value G i) := by
  apply hAC.select I (power (prod (indexedUnion I F) (indexedUnion I G)))
    (fun i b => IsBijectionFrom b (value F i) (value G i))
  intro i hi
  obtain ⟨b, hb⟩ := h i hi
  refine ⟨b, mem_power.mpr ?_, hb⟩
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp (function_subset_prod hb.1 p hp)
  exact kpair_mem_prod.mpr ⟨mem_indexedUnion.mpr ⟨i, hi, hx⟩,
    mem_indexedUnion.mpr ⟨i, hi, hy⟩⟩

/-- **Source:** Jech, Chapter 5, invariance of indexed sums, equation (5.12), p.52.
**Statement:** A supplied internal family of fibre bijections induces an internal bijection of the tagged sums.
**Proof:** Keep each index and apply its fibre bijection; inverse fibre maps reverse the assignment.
**Formalization:** No additional Choice is used once the graph of bijections is supplied. -/
theorem indexedSum_congr_of_bijections {I F G B : V}
    (hB : ∀ i, i ∈ˢ I → IsBijectionFrom (value B i) (value F i) (value G i)) :
    EquinumerousSets (indexedSum I F) (indexedSum I G) := by
  let T := fun p => kpair (pairFirst p) (value (value B (pairFirst p)) (pairSecond p))
  let S := fun p => kpair (pairFirst p) (value (inverse (value B (pairFirst p))) (pairSecond p))
  apply equinumerous_of_inverse T S
  · intro p hp
    obtain ⟨i, hi, x, hx, rfl⟩ := mem_indexedSum.mp hp
    simp only [T, pairFirst_kpair, pairSecond_kpair]
    exact kpair_mem_indexedSum.mpr ⟨hi, function_value_mem (hB i hi).1 hx⟩
  · intro p hp
    obtain ⟨i, hi, y, hy, rfl⟩ := mem_indexedSum.mp hp
    simp only [S, pairFirst_kpair, pairSecond_kpair]
    exact kpair_mem_indexedSum.mpr ⟨hi, function_value_mem (inverse_isBijectionFrom (hB i hi)).1 hy⟩
  · intro p hp
    obtain ⟨i, hi, x, hx, rfl⟩ := mem_indexedSum.mp hp
    simp only [S, T, pairFirst_kpair, pairSecond_kpair, bijection_inverse_value (hB i hi) hx]
  · intro p hp
    obtain ⟨i, hi, y, hy, rfl⟩ := mem_indexedSum.mp hp
    simp only [S, T, pairFirst_kpair, pairSecond_kpair, bijection_value_inverse (hB i hi) hy]

/-- **Source:** Jech, Chapter 5, invariance of indexed products, equation (5.15), p.53.
**Statement:** A supplied indexed family of fibre bijections induces an internal bijection of the products.
**Proof:** Apply the fibre maps coordinatewise and reverse them coordinatewise.
**Formalization:** Each transported tuple is itself an actual omega-free internal graph on the given index set. -/
theorem indexedProduct_congr_of_bijections {I F G B : V}
    (hB : ∀ i, i ∈ˢ I → IsBijectionFrom (value B i) (value F i) (value G i)) :
    EquinumerousSets (indexedProduct I F) (indexedProduct I G) := by
  let T := fun f => graph I (fun i => value (value B i) (value f i))
  let S := fun g => graph I (fun i => value (inverse (value B i)) (value g i))
  have hT : ∀ f, f ∈ˢ indexedProduct I F → T f ∈ˢ indexedProduct I G := by
    intro f hf
    exact graph_mem_indexedProduct (fun i hi => function_value_mem (hB i hi).1
      ((mem_indexedProduct.mp hf).2.2 i hi))
  have hS : ∀ g, g ∈ˢ indexedProduct I G → S g ∈ˢ indexedProduct I F := by
    intro g hg
    exact graph_mem_indexedProduct (fun i hi => function_value_mem (inverse_isBijectionFrom (hB i hi)).1
      ((mem_indexedProduct.mp hg).2.2 i hi))
  apply equinumerous_of_inverse T S hT hS
  · intro f hf
    have hF := indexedProduct_function hf
    have hST := indexedProduct_function (hS _ (hT _ hf))
    apply function_ext hST.1 hF.1 (hST.2.1.trans hF.2.1.symm)
    intro i hi
    have hiI := hST.2.1 ▸ hi
    change value (graph I _) i = value f i
    rw [value_graph_on I _ hiI]
    change value (inverse (value B i)) (value (graph I _) i) = _
    rw [value_graph_on I _ hiI]
    exact bijection_inverse_value (hB i hiI) ((mem_indexedProduct.mp hf).2.2 i hiI)
  · intro g hg
    have hG := indexedProduct_function hg
    have hTS := indexedProduct_function (hT _ (hS _ hg))
    apply function_ext hTS.1 hG.1 (hTS.2.1.trans hG.2.1.symm)
    intro i hi
    have hiI := hTS.2.1 ▸ hi
    change value (graph I _) i = value g i
    rw [value_graph_on I _ hiI]
    change value (value B i) (value (graph I _) i) = _
    rw [value_graph_on I _ hiI]
    exact bijection_value_inverse (hB i hiI) ((mem_indexedProduct.mp hg).2.2 i hiI)

/-- **Source:** Jech, Chapter 5, well-defined indexed sum, p.52.
**Statement:** Pointwise equinumerous fibres have equinumerous tagged sums under AC.
**Proof:** Select an internal family of fibre bijections and apply the sum transport theorem.
**Formalization:** The final equinumerosity still supplies an actual internal bijection graph. -/
theorem indexedSum_congr (hAC : AxiomOfChoice V) {I F G : V}
    (h : ∀ i, i ∈ˢ I → EquinumerousSets (value F i) (value G i)) :
    EquinumerousSets (indexedSum I F) (indexedSum I G) := by
  obtain ⟨B, _, hB⟩ := choose_fibre_bijections hAC h
  exact indexedSum_congr_of_bijections hB

/-- **Source:** Jech, Chapter 5, disjoint-family interpretation of equation (5.12), p.52.
**Statement:** For pairwise disjoint fibres, forgetting the index is a bijection from the tagged sum onto the ordinary union.
**Proof:** Disjointness identifies the index of equal outputs, and union membership supplies every preimage.
**Formalization:** Uses an actual graph of the second-coordinate assignment. -/
theorem indexedSum_disjoint_union {I F : V}
    (hdisj : ∀ i, i ∈ˢ I → ∀ j, j ∈ˢ I → i ≠ j → DisjointSets (value F i) (value F j)) :
    EquinumerousSets (indexedSum I F) (indexedUnion I F) := by
  refine ⟨graph (indexedSum I F) pairSecond, graph_isBijectionFrom ?_ ?_ ?_⟩
  · intro p hp
    obtain ⟨i, hi, x, hx, rfl⟩ := mem_indexedSum.mp hp
    rw [pairSecond_kpair]
    exact mem_indexedUnion.mpr ⟨i, hi, hx⟩
  · intro p q hp hq he
    obtain ⟨i, hi, x, hx, rfl⟩ := mem_indexedSum.mp hp
    obtain ⟨j, hj, y, hy, rfl⟩ := mem_indexedSum.mp hq
    rw [pairSecond_kpair, pairSecond_kpair] at he
    subst y
    have hij : i = j := by
      apply Classical.byContradiction
      intro hne
      exact hdisj i hi j hj hne x hx hy
    rw [hij]
  · intro x hx
    obtain ⟨i, hi, hx⟩ := mem_indexedUnion.mp hx
    exact ⟨kpair i x, kpair_mem_indexedSum.mpr ⟨hi, hx⟩, pairSecond_kpair i x⟩

/-!
## Exercise 5.9: replacing disjoint fibres

**Statement.** Suppose $\{X_i:i\in I\}$ and $\{Y_i:i\in I\}$
are two pairwise disjoint families and $|X_i|=|Y_i|$ for every $i$.
Prove that their unions have equal cardinality.

<details class="proof" markdown="1">
<summary>Solution</summary>

Select all fibre bijections together using AC. Their tagged sum is
a bijection of the two tagged unions. For each disjoint family,
forgetting the tag is itself a bijection onto the ordinary union.
Composing these three bijections proves the claim.

</details>
-/

/-- **Source:** Jech, Chapter 5, Exercise 5.9, p.60.
**Statement:** Pointwise equinumerous disjoint indexed families have equinumerous ordinary unions.
**Proof:** Pass from each ordinary union to its tagged sum and transport the fibres.
**Formalization:** Both disjointness hypotheses and the AC premise are explicit. -/
theorem disjoint_indexedUnions_equinumerous (hAC : AxiomOfChoice V) {I F G : V}
    (hF : ∀ i, i ∈ˢ I → ∀ j, j ∈ˢ I → i ≠ j → DisjointSets (value F i) (value F j))
    (hG : ∀ i, i ∈ˢ I → ∀ j, j ∈ˢ I → i ≠ j → DisjointSets (value G i) (value G j))
    (h : ∀ i, i ∈ˢ I → EquinumerousSets (value F i) (value G i)) :
    EquinumerousSets (indexedUnion I F) (indexedUnion I G) :=
  (indexedSum_disjoint_union hF).symm.trans
    ((indexedSum_congr hAC h).trans (indexedSum_disjoint_union hG))

/-!
## Exercise 5.10: replacing product fibres

**Statement.** If $|X_i|=|Y_i|$ for every $i\in I$, prove that
$|\prod_{i\in I}X_i|=|\prod_{i\in I}Y_i|$.

<details class="proof" markdown="1">
<summary>Solution</summary>

Choose an indexed family of bijections $b_i:X_i\to Y_i$ using AC.
Map a tuple $f$ to the graph $i\mapsto b_i(f(i))$. Applying
$b_i^{-1}$ at each coordinate gives the inverse tuple. Graph
extensionality proves the two inverse identities. Empty fibres and
an empty index set are included in the same proof.

</details>
-/

/-- **Source:** Jech, Chapter 5, Exercise 5.10 and equation (5.15), pp.53,60.
**Statement:** Pointwise equinumerous indexed families have equinumerous products under AC.
**Proof:** Select the family of bijections and apply the coordinatewise transport theorem.
**Formalization:** The result compares actual internal sets of actual internal functions. -/
theorem indexedProduct_congr (hAC : AxiomOfChoice V) {I F G : V}
    (h : ∀ i, i ∈ˢ I → EquinumerousSets (value F i) (value G i)) :
    EquinumerousSets (indexedProduct I F) (indexedProduct I G) := by
  obtain ⟨B, _, hB⟩ := choose_fibre_bijections hAC h
  exact indexedProduct_congr_of_bijections hB

/-!
## Constant families and elementary comparisons

When every fibre is the same set $A$, the tagged sum is literally
$I\times A$, while the product is literally the function set
$A^I$. These identities explain the familiar constant-sum and
constant-product rules in the source. More generally, enlarging
each fibre enlarges the tagged sum and the product.

For an arbitrary family the ordinary union is a surjective image
of the tagged sum, by forgetting the index. Under Choice it therefore
has cardinality at most that of the sum. Equality requires the
disjointness condition proved above.
-/

/-- **Source:** Jech, Chapter 5, constant indexed sums following equation (5.12), p.52.
**Statement:** The tagged sum of the constant A-family is exactly the Cartesian product of its index set with A.
**Proof:** Evaluate the constant family graph in the sum membership criterion.
**Formalization:** This is literal equality of the two actual carriers. -/
theorem indexedSum_constant (I A : V) : indexedSum I (graph I (fun _ => A)) = prod I A := by
  apply ext
  intro p
  constructor
  · intro hp
    obtain ⟨i, hi, x, hx, rfl⟩ := mem_indexedSum.mp hp
    rw [value_graph_on I (fun _ => A) hi] at hx
    exact kpair_mem_prod.mpr ⟨hi, hx⟩
  · intro hp
    obtain ⟨i, hi, x, hx, rfl⟩ := mem_prod.mp hp
    apply kpair_mem_indexedSum.mpr
    exact ⟨hi, (value_graph_on I (fun _ => A) hi).symm ▸ hx⟩

/-- **Source:** Jech, Chapter 5, constant indexed products following equation (5.15), p.53.
**Statement:** The product of the constant A-family is exactly the function set from I into A.
**Proof:** Exact domain and membership in every constant fibre are precisely the function-space conditions.
**Formalization:** Includes the empty index and empty base conventions. -/
theorem indexedProduct_constant (I A : V) :
    indexedProduct I (graph I (fun _ => A)) = functionSet I A := by
  apply ext
  intro f
  constructor
  · intro hf
    have h := mem_indexedProduct.mp hf
    refine mem_functionSet.mpr ⟨h.1, h.2.1, ?_⟩
    intro x hx
    obtain ⟨i, hi⟩ := mem_ran.mp hx
    have hiI := h.2.1 ▸ mem_dom.mpr ⟨x, hi⟩
    have hv := h.2.2 i hiI
    rwa [value_graph_on I (fun _ => A) hiI, value_eq_of_pair h.1 hi] at hv
  · intro hf
    have h := mem_functionSet.mp hf
    refine mem_indexedProduct.mpr ⟨h.1, h.2.1, ?_⟩
    intro i hi
    rw [value_graph_on I (fun _ => A) hi]
    exact function_value_mem h hi

/-- **Source:** Jech, Chapter 5, constant-sum rule, p.52.
**Statement:** A constant indexed cardinal sum is cardinal multiplication by the index size.
**Proof:** Take cardinality of the literal constant-sum identity.
**Formalization:** The index set need not itself already be a cardinal. -/
theorem indexedCardinalSum_constant (hAC : AxiomOfChoice V) (I A : V) :
    indexedCardinalSum hAC I (graph I (fun _ => A)) = cardinalMul hAC I A := by
  unfold indexedCardinalSum cardinalMul
  rw [indexedSum_constant]

/-- **Source:** Jech, Chapter 5, constant-product rule, p.53.
**Statement:** A constant indexed cardinal product is cardinal exponentiation by the index set.
**Proof:** Take cardinality of the literal constant-product identity.
**Formalization:** The actual exponent is the index carrier. -/
theorem indexedCardinalProduct_constant (hAC : AxiomOfChoice V) (I A : V) :
    indexedCardinalProduct hAC I (graph I (fun _ => A)) = cardinalPow hAC A I := by
  unfold indexedCardinalProduct cardinalPow cardinalPowerCarrier
  rw [indexedProduct_constant]

/-- **Source:** Jech, Chapter 5, factorwise monotonicity of infinite sums, pp.52–54.
**Statement:** Enlarging every fibre enlarges its tagged sum.
**Proof:** Keep each tagged element and apply its fibre inclusion.
**Formalization:** This literal carrier inclusion needs no Choice. -/
theorem indexedSum_mono {I F G : V} (h : ∀ i, i ∈ˢ I → value F i ⊆ˢ value G i) :
    indexedSum I F ⊆ˢ indexedSum I G := by
  intro p hp
  obtain ⟨i, hi, x, hx, rfl⟩ := mem_indexedSum.mp hp
  exact kpair_mem_indexedSum.mpr ⟨hi, h i hi x hx⟩

/-- **Source:** Jech, Chapter 5, factorwise monotonicity of infinite products, pp.53–54.
**Statement:** Enlarging every fibre enlarges its product.
**Proof:** Preserve the tuple graph and enlarge each coordinate's membership bound.
**Formalization:** The tuple domains stay exactly the same. -/
theorem indexedProduct_mono {I F G : V} (h : ∀ i, i ∈ˢ I → value F i ⊆ˢ value G i) :
    indexedProduct I F ⊆ˢ indexedProduct I G := by
  intro f hf
  have hp := mem_indexedProduct.mp hf
  exact mem_indexedProduct.mpr ⟨hp.1, hp.2.1, fun i hi => h i hi _ (hp.2.2 i hi)⟩

/-- **Source:** Jech, Chapter 5, unions compared with disjoint sums, pp.52–54.
**Statement:** The ordinary indexed union has cardinality at most that of its tagged sum under AC.
**Proof:** Forgetting tags is an internal surjection, and well-ordering supplies least preimages.
**Formalization:** Does not require disjoint fibres. -/
theorem indexedUnion_cardinalLE_sum (hAC : AxiomOfChoice V) (I F : V) :
    CardinalLE (indexedUnion I F) (indexedSum I F) := by
  apply cardinalLE_of_projectsOnto hAC
  refine ⟨graph (indexedSum I F) pairSecond, graph_isFunctionOnto ?_ ?_⟩
  · intro p hp
    obtain ⟨i, hi, x, hx, rfl⟩ := mem_indexedSum.mp hp
    rw [pairSecond_kpair]
    exact mem_indexedUnion.mpr ⟨i, hi, hx⟩
  · intro x hx
    obtain ⟨i, hi, hx⟩ := mem_indexedUnion.mp hx
    exact ⟨kpair i x, kpair_mem_indexedSum.mpr ⟨hi, hx⟩, pairSecond_kpair i x⟩

/-- **Source:** Jech, Chapter 5, sum of ones in Corollary 5.11, p.54.
**Statement:** A tagged sum of singleton fibres is equinumerous with its index set.
**Proof:** Forget the unique singleton coordinate; pairing with that fixed member is inverse.
**Formalization:** Gives the actual carrier identity needed by the König specialization. -/
theorem indexedSum_singletons (I x : V) :
    EquinumerousSets (indexedSum I (graph I (fun _ => sing x))) I := by
  rw [indexedSum_constant]
  apply equinumerous_of_inverse pairFirst (fun i => kpair i x)
  · intro p hp
    obtain ⟨i, hi, z, _, rfl⟩ := mem_prod.mp hp
    simpa only [pairFirst_kpair] using hi
  · intro i hi
    exact kpair_mem_prod.mpr ⟨hi, mem_sing.mpr rfl⟩
  · intro p hp
    obtain ⟨i, _, z, hz, rfl⟩ := mem_prod.mp hp
    rw [pairFirst_kpair, mem_sing.mp hz]
  · exact fun i _ => pairFirst_kpair i x

end Jech.Chapter05
