import Jech.Chapter03.FiniteSequenceOrders
import Jech.Chapter03.Dedekind

/-!
# Finite tests that realize independent patterns

## Many subsets, each tested by finite information

To construct an independent family of size $2^\kappa$, first replace the
infinite cardinal $\kappa$ by a carrier of the same size:

$$P=\{(F,\mathcal F): F\subseteq\kappa\text{ is finite, and }
\mathcal F\text{ is a finite family of finite subsets of }\kappa\}.$$

For every $u\subseteq\kappa$, let $X_u$ contain the tests
$(F,\mathcal F)$ for which $F\cap u\in\mathcal F$. A test can read only
finitely much of $u$, but all such tests together distinguish any two
subsets. If $a$ belongs to exactly one of $u,v$, the test
$(\{a\},\{\{a\}\})$ distinguishes $X_u$ and $X_v$.

Independence asks for more than distinctness. Given finitely many positive
parameters and finitely many negative parameters, with no parameter in both
lists, there must be $\kappa$ tests accepting all the positives and rejecting
all the negatives. We prove that count with actual internal injections.

<details class="proof" markdown="1">
<summary>Constructing a full-size set of witnesses for each finite pattern</summary>

For every positive $u$ and negative $v$, take their least differing ordinal.
The resulting finite set $F$ separates all positive traces from all negative
traces. Put $\mathcal G=\{F\cap u:u\text{ is positive}\}$. Then
$(F,\mathcal G)$ already realizes the required pattern.

To count witnesses explicitly, keep $F$ fixed. Choose $b\in\kappa\setminus F$.
For each $x\in\kappa$, add the marker $\{b,x\}$ to $\mathcal G$. A marker
cannot equal any trace on $F$, because it contains $b$. Consequently it
cannot alter any acceptance or rejection. Distinct $x$ give distinct markers,
and the extra marker can be recovered as the unique member of the new
family that is not contained in $F$. Thus these witnesses give an injection
of $\kappa$ into the pattern cell.

This is a counting refinement of the book's finite-test construction. The
book varies the finite support; using a recoverable marker in the second
coordinate makes the injection especially direct. The upper bound follows
from $|P|=\kappa$. Least differing ordinals avoid simultaneous arbitrary
selections, so this construction needs no additional Choice hypothesis.

</details>
-/

namespace Jech.Chapter07

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 7, auxiliary carrier in Lemma 7.7, pp.75–76.
**Definition:** A code consists of a finite subset and a finite family of finite subsets of k.
**Rationale:** These are the book's finite membership tests.
**Formalization:** Both coordinates are actual finiteSubsets carriers. -/
noncomputable def independentCodeCarrier (k : V) : V :=
  prod (finiteSubsets k) (finiteSubsets (finiteSubsets k))

/-- **Source:** Jech, Chapter 7, cardinal count in Lemma 7.7, p.75.
**Statement:** The finite-test carrier has cardinality k for every infinite cardinal k.
**Proof:** Apply the finite-subset count twice and the infinite-square bijection.
**Formalization:** All equinumerosities retain their internal bijection graphs. -/
theorem independentCodeCarrier_equinumerous {k : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) : EquinumerousSets (independentCodeCarrier k) k := by
  have hfin := finiteSubsets_infinite_cardinal hk hω
  have htwice := finiteSubsets_equinumerous_of_sequences hk.ordinal hfin
    ((finiteSequences_congr hfin).trans (finiteSequences_infinite_cardinal hk hω))
  exact (cardinalProduct_congr hfin htwice).trans (infinite_cardinal_square hk hω)

/-- **Source:** Jech, Chapter 7, the sets X_u in Lemma 7.7, p.75.
**Definition:** A finite code accepts u when its trace on the first coordinate belongs to the second coordinate.
**Rationale:** The family is indexed by every subset of k.
**Formalization:** This is a separated subset of the actual finite-test carrier. -/
noncomputable def independentCodeTest (k u : V) : V :=
  sep (independentCodeCarrier k)
    (fun p => inter (pairFirst p) u ∈ˢ pairSecond p)

private theorem code_pair_mem {k F G : V} (hF : F ∈ˢ finiteSubsets k)
    (hG : G ∈ˢ finiteSubsets (finiteSubsets k)) :
    kpair F G ∈ˢ independentCodeCarrier k := kpair_mem_prod.mpr ⟨hF,hG⟩

private theorem singleton_trace_eq {a u : V} : inter (sing a) u = sing a ↔ a ∈ˢ u := by
  constructor
  · intro he
    have hh : a ∈ˢ inter (sing a) u := he.symm ▸ mem_sing.mpr rfl
    exact (mem_inter.mp hh).2
  · intro ha
    apply ext
    intro x
    constructor
    · exact fun hx => (mem_inter.mp hx).1
    · intro hx
      exact mem_inter.mpr ⟨hx, (mem_sing.mp hx).symm ▸ ha⟩

private theorem singleton_code_test {k a u : V} (ha : a ∈ˢ k) :
    kpair (sing a) (sing (sing a)) ∈ˢ independentCodeTest k u ↔ a ∈ˢ u := by
  have hF : sing a ∈ˢ finiteSubsets k := mem_finiteSubsets.mpr
    ⟨fun x hx => (mem_sing.mp hx).symm ▸ ha, finiteSet_singleton a⟩
  have hG : sing (sing a) ∈ˢ finiteSubsets (finiteSubsets k) :=
    mem_finiteSubsets.mpr ⟨fun X hX => (mem_sing.mp hX).symm ▸ hF, finiteSet_singleton _⟩
  rw [independentCodeTest, mem_sep, pairFirst_kpair, pairSecond_kpair,
    mem_sing, singleton_trace_eq]
  exact ⟨And.right, fun h => ⟨code_pair_mem hF hG, h⟩⟩

/-- **Source:** Jech, Chapter 7, distinctness of X_u in Lemma 7.7, p.75.
**Statement:** Finite-test subsets distinguish all subsets of k.
**Proof:** Singleton tests recover membership of each point of k.
**Formalization:** This proves injectivity of the actual subset-valued map. -/
theorem independentCodeTest_injective {k u v : V} (hu : u ⊆ˢ k) (hv : v ⊆ˢ k)
    (he : independentCodeTest k u = independentCodeTest k v) : u = v := by
  apply ext
  intro a
  constructor
  · intro ha
    apply (singleton_code_test (hu a ha)).mp
    rw [← he]
    exact (singleton_code_test (hu a ha)).mpr ha
  · intro ha
    apply (singleton_code_test (hv a ha)).mp
    rw [he]
    exact (singleton_code_test (hv a ha)).mpr ha

private theorem difference_point {k u v : V} (hu : u ⊆ˢ k) (hv : v ⊆ˢ k)
    (hne : u ≠ v) : ∃ a, a ∈ˢ k ∧ ¬ (a ∈ˢ u ↔ a ∈ˢ v) := by
  apply Classical.byContradiction
  intro hn
  apply hne
  apply ext
  intro a
  by_cases ha : a ∈ˢ k
  · apply Classical.byContradiction
    intro hd
    exact hn ⟨a,ha,hd⟩
  · exact ⟨fun h => (ha (hu a h)).elim, fun h => (ha (hv a h)).elim⟩

private noncomputable def differencePoint (k u v : V) : V :=
  ordinalLeast k (fun a => ¬ (a ∈ˢ u ↔ a ∈ˢ v))

private theorem differencePoint_spec {k u v : V} (hk : IsOrdinal k)
    (hu : u ⊆ˢ k) (hv : v ⊆ˢ k) (hne : u ≠ v) :
    differencePoint k u v ∈ˢ k ∧
      ¬ (differencePoint k u v ∈ˢ u ↔ differencePoint k u v ∈ˢ v) := by
  have h := ordinalLeast_spec hk _ (difference_point hu hv hne)
  exact ⟨h.1,h.2.1⟩

/-- **Source:** Jech, Chapter 7, finite separation in Lemma 7.7, pp.75–76.
**Statement:** Two disjoint finite families of subsets of an ordinal have a finite support on which every positive trace differs from every negative trace.
**Proof:** Collect the least differing point for each cross pair.
**Formalization:** The support is the Replacement image of the actual finite product. -/
theorem finite_trace_separator {k U W : V} (hk : IsOrdinal k)
    (hU : FiniteSet U) (hW : FiniteSet W)
    (hUk : U ⊆ˢ power k) (hWk : W ⊆ˢ power k) (hd : inter U W = empty) :
    ∃ F, F ∈ˢ finiteSubsets k ∧
      ∀ u, u ∈ˢ U → ∀ v, v ∈ˢ W → inter F u ≠ inter F v := by
  have hne : ∀ u, u ∈ˢ U → ∀ v, v ∈ˢ W → u ≠ v := by
    intro u hu v hv he
    exact not_mem_empty u (hd ▸ mem_inter.mpr ⟨hu, he.symm ▸ hv⟩)
  let D := fun p => differencePoint k (pairFirst p) (pairSecond p)
  let F := image D (prod U W)
  have hFk : F ⊆ˢ k := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_prod.mp hp
    simp only [D,pairFirst_kpair,pairSecond_kpair]
    exact (differencePoint_spec hk (mem_power.mp (hUk u hu))
      (mem_power.mp (hWk v hv)) (hne u hu v hv)).1
  refine ⟨F, mem_finiteSubsets.mpr ⟨hFk,finiteSet_image (finiteSet_prod hU hW) D⟩, ?_⟩
  intro u hu v hv he
  have hspec := differencePoint_spec hk (mem_power.mp (hUk u hu))
    (mem_power.mp (hWk v hv)) (hne u hu v hv)
  have haF : differencePoint k u v ∈ˢ F := by
    exact mem_image.mpr ⟨kpair u v,kpair_mem_prod.mpr ⟨hu,hv⟩,
      by simp only [D,pairFirst_kpair,pairSecond_kpair]⟩
  apply hspec.2
  constructor
  · intro ha
    have hh := he ▸ mem_inter.mpr ⟨haF,ha⟩
    exact (mem_inter.mp hh).2
  · intro ha
    have hh := he.symm ▸ mem_inter.mpr ⟨haF,ha⟩
    exact (mem_inter.mp hh).2

/-- **Source:** Jech, Chapter 7, pattern intersection in Lemma 7.7, pp.75–76.
**Definition:** The code cell accepts every positive parameter and rejects every negative parameter.
**Rationale:** This is the finite intersection in (7.4) before transport to k.
**Formalization:** Both parameter lists are internal sets, so repetitions are immaterial. -/
noncomputable def independentCodeCell (k U W : V) : V :=
  sep (independentCodeCarrier k) (fun p =>
    (∀ u, u ∈ˢ U → inter (pairFirst p) u ∈ˢ pairSecond p) ∧
    (∀ v, v ∈ˢ W → ¬ inter (pairFirst p) v ∈ˢ pairSecond p))

private theorem pair_finite (a b : V) : FiniteSet (upair a b) := by
  have he : upair a b = binUnion (sing a) (sing b) := by
    apply ext
    intro x
    simp only [mem_upair,mem_binUnion,mem_sing]
  rw [he]
  exact finiteSet_binUnion (finiteSet_singleton a) (finiteSet_singleton b)

private theorem fixed_pair_injective {b x y : V} (he : upair b x = upair b y) : x = y := by
  have hx : x ∈ˢ upair b y := he ▸ mem_upair.mpr (Or.inr rfl)
  rcases mem_upair.mp hx with hb | hxy
  · have hy : y ∈ˢ upair b x := he.symm ▸ mem_upair.mpr (Or.inr rfl)
    rcases mem_upair.mp hy with hyb | hyx
    · exact hb.trans hyb.symm
    · exact hyx.symm
  · exact hxy

/-- **Source:** Jech, Chapter 7, full-size finite cells in Lemma 7.7, pp.75–76.
**Statement:** Every disjoint finite pattern of subsets of an infinite cardinal is realized by exactly k finite codes.
**Proof:** Use a finite separating support and recoverable two-point markers for the lower bound; the code carrier gives the upper bound.
**Formalization:** The lower bound is an actual injection graph; no additional Choice is used. -/
theorem independentCodeCell_equinumerous {k U W : V} (hk : IsCardinal k)
    (hω : (omega : V) ⊆ˢ k) (hU : FiniteSet U) (hW : FiniteSet W)
    (hUk : U ⊆ˢ power k) (hWk : W ⊆ˢ power k) (hd : inter U W = empty) :
    EquinumerousSets (independentCodeCell k U W) k := by
  obtain ⟨F,hF,hsep⟩ := finite_trace_separator hk.ordinal hU hW hUk hWk hd
  have hFk := (mem_finiteSubsets.mp hF).1
  have hFfin := (mem_finiteSubsets.mp hF).2
  have hne : ∃ b, b ∈ˢ k ∧ ¬ b ∈ˢ F := by
    apply Classical.byContradiction
    intro hn
    have hkF : k ⊆ˢ F := by
      intro b hb
      apply Classical.byContradiction
      intro hnot
      exact hn ⟨b,hb,hnot⟩
    exact omega_countable.infinite (finiteSet_subset hFfin (Subset.trans hω hkF))
  obtain ⟨b,hbk,hbF⟩ := hne
  let G := image (inter F) U
  have hG : G ∈ˢ finiteSubsets (finiteSubsets k) := by
    apply mem_finiteSubsets.mpr
    refine ⟨?_,finiteSet_image hU (inter F)⟩
    intro A hA
    obtain ⟨u,_hu,rfl⟩ := mem_image.mp hA
    exact mem_finiteSubsets.mpr
      ⟨fun x hx => hFk x (mem_inter.mp hx).1,
        finiteSet_subset hFfin (fun _ hx => (mem_inter.mp hx).1)⟩
  have hGb : ∀ A, A ∈ˢ G → ¬ b ∈ˢ A := by
    intro A hA hb
    obtain ⟨u,_hu,rfl⟩ := mem_image.mp hA
    exact hbF (mem_inter.mp hb).1
  let M := fun x => upair b x
  let Q := fun x => binUnion G (sing (M x))
  have hmark : ∀ x, b ∈ˢ M x := fun _ => mem_upair.mpr (Or.inl rfl)
  have hQ : ∀ x, x ∈ˢ k → Q x ∈ˢ finiteSubsets (finiteSubsets k) := by
    intro x hx
    have hM : M x ∈ˢ finiteSubsets k := by
      apply mem_finiteSubsets.mpr
      refine ⟨?_,pair_finite b x⟩
      intro z hz
      rcases mem_upair.mp hz with he | he
      · exact he.symm ▸ hbk
      · exact he.symm ▸ hx
    apply mem_finiteSubsets.mpr
    refine ⟨?_,finiteSet_binUnion (mem_finiteSubsets.mp hG).2 (finiteSet_singleton _)⟩
    intro A hA
    rcases mem_binUnion.mp hA with hA | hA
    · exact (mem_finiteSubsets.mp hG).1 A hA
    · exact (mem_sing.mp hA).symm ▸ hM
  have hcell : ∀ x, x ∈ˢ k → kpair F (Q x) ∈ˢ independentCodeCell k U W := by
    intro x hx
    apply mem_sep.mpr
    refine ⟨code_pair_mem hF (hQ x hx), ?_⟩
    simp only [pairFirst_kpair,pairSecond_kpair]
    constructor
    · intro u hu
      exact mem_binUnion.mpr (Or.inl (mem_image.mpr ⟨u,hu,rfl⟩))
    · intro v hv hbad
      rcases mem_binUnion.mp hbad with hbad | hbad
      · obtain ⟨u,hu,he⟩ := mem_image.mp hbad
        exact hsep u hu v hv he.symm
      · have hb : b ∈ˢ inter F v := (mem_sing.mp hbad).symm ▸ hmark x
        exact hbF (mem_inter.mp hb).1
  have hinj : ∀ x y, x ∈ˢ k → y ∈ˢ k → kpair F (Q x) = kpair F (Q y) → x = y := by
    intro x y _hx _hy he
    have hQe : Q x = Q y := (kpair_inj he).2
    have hm : M x ∈ˢ Q y := hQe ▸ mem_binUnion.mpr (Or.inr (mem_sing.mpr rfl))
    rcases mem_binUnion.mp hm with hm | hm
    · exact (hGb _ hm (hmark x)).elim
    · exact fixed_pair_injective (mem_sing.mp hm)
  exact cantor_bernstein
    ((cardinalLE_of_subset (sep_subset (a := independentCodeCarrier k))).trans
      (independentCodeCarrier_equinumerous hk hω).cardinalLE)
    ⟨graph k (fun x => kpair F (Q x)), graph_isInjectionFrom hcell hinj⟩

end Jech.Chapter07
