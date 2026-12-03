import Jech.Chapter05.IndexedCardinals

/-!
# König's theorem and strict cardinal inequalities

## Theorem 5.10: a sum is smaller than a coordinatewise larger product

**Statement.** If $\kappa_i<\lambda_i$ for every $i\in I$, then

$$\sum_{i\in I}\kappa_i<\prod_{i\in I}\lambda_i.$$

The sum allows one index and one element of its smaller fibre. The
product requires a value in every larger fibre. Suppose a function
from the sum tried to list every product element. At coordinate $i$,
look only at the values produced by entries from the $i$th summand.
There are too few such values to exhaust that coordinate's larger
fibre. Choose an omitted value at every coordinate. The resulting
tuple differs from every listed tuple at the coordinate of its tag.

This is a diagonal argument with a different size bound at each
coordinate. It also covers the empty index set: the sum is empty,
while the product contains the empty function.

<details class="proof" markdown="1">
<summary>König's diagonal proof</summary>

Let $H$ be a proposed map from the tagged smaller sum into the larger
product. Define

$$S_i=\{H(i,x)(i):x\in X_i\}\subseteq Y_i.$$

The image has size at most $|X_i|<|Y_i|$, so $Y_i\setminus S_i$
is nonempty. Apply AC explicitly to these bounded difference fibres,
obtaining a tuple $d$ with $d(i)\notin S_i$. If $d=H(i,x)$, its
$i$th value would belong to $S_i$, a contradiction. Hence no map
from the sum can be onto the product.

All larger fibres are nonempty, so their product is nonempty by AC.
Total cardinal comparison now yields the strict inequality: an
injection of the product into the sum would give a surjection in
the prohibited direction, while an equinumerosity would itself do so.

</details>
-/

namespace Jech.Chapter05

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 5, diagonal proof of Theorem 5.10, p.54.
**Statement:** Every internal function from the smaller tagged sum into the larger product omits an explicitly constructed product element.
**Proof:** At each coordinate, choose outside the projection of that coordinate's smaller summand.
**Formalization:** The omitted tuple and every projected fibre are actual internal sets.
**Axiom note:** The one simultaneous selection is made using the stated AC premise. -/
theorem konig_diagonal (hAC : AxiomOfChoice V) {I F G H : V}
    (hsmall : ∀ i, i ∈ˢ I → CardinalLT (value F i) (value G i))
    (hH : IsFunctionFrom H (indexedSum I F) (indexedProduct I G)) :
    ∃ d, d ∈ˢ indexedProduct I G ∧ ∀ p, p ∈ˢ indexedSum I F → d ≠ value H p := by
  let S := fun i => image (fun x => value (value H (kpair i x)) i) (value F i)
  have hSsub : ∀ i, i ∈ˢ I → S i ⊆ˢ value G i := by
    intro i hi y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact (mem_indexedProduct.mp (function_value_mem hH (kpair_mem_indexedSum.mpr ⟨hi, hx⟩))).2.2 i hi
  have hSne : ∀ i, i ∈ˢ I → S i ≠ value G i := by
    intro i hi he
    have hle : CardinalLE (S i) (value F i) :=
      (cardinality_le_iff hAC).mp (cardinality_image_le hAC (value F i) _)
    rw [he] at hle
    exact (hsmall i hi).2 (cantor_bernstein (hsmall i hi).1 hle)
  let D := graph I (fun i => diff (value G i) (S i))
  have hD : ∀ i, i ∈ˢ I → value D i ≠ empty := by
    intro i hi
    change value (graph I _) i ≠ empty
    rw [value_graph_on I _ hi]
    intro he
    apply hSne i hi
    apply Subset.antisymm (hSsub i hi)
    intro x hx
    apply Classical.byContradiction
    intro hnot
    have hm := mem_diff.mpr ⟨hx, hnot⟩
    rw [he] at hm
    exact not_mem_empty x hm
  obtain ⟨d, hd⟩ := indexedProduct_nonempty hAC hD
  have hdv : ∀ i, i ∈ˢ I → value d i ∈ˢ value G i ∧ ¬ value d i ∈ˢ S i := by
    intro i hi
    have h := (mem_indexedProduct.mp hd).2.2 i hi
    change value d i ∈ˢ value (graph I _) i at h
    rw [value_graph_on I _ hi] at h
    exact mem_diff.mp h
  refine ⟨d, mem_indexedProduct.mpr ⟨(mem_indexedProduct.mp hd).1,
    (mem_indexedProduct.mp hd).2.1, fun i hi => (hdv i hi).1⟩, ?_⟩
  intro p hp he
  obtain ⟨i, hi, x, hx, rfl⟩ := mem_indexedSum.mp hp
  apply (hdv i hi).2
  exact mem_image.mpr ⟨x, hx, congrArg (fun f => value f i) he⟩

/-- **Source:** Jech, Chapter 5, Theorem 5.10 (König), p.54.
**Statement:** A tagged sum of pointwise smaller fibres has strictly smaller cardinality than the product of the larger fibres.
**Proof:** The diagonal theorem excludes a surjection; total comparison and product nonemptiness give strict comparison.
**Formalization:** This carrier-level theorem applies to arbitrary actual fibres, not only to ordinal representatives. -/
theorem konig (hAC : AxiomOfChoice V) {I F G : V}
    (hsmall : ∀ i, i ∈ˢ I → CardinalLT (value F i) (value G i)) :
    CardinalLT (indexedSum I F) (indexedProduct I G) := by
  have hno : ¬ ProjectsOnto (indexedSum I F) (indexedProduct I G) := by
    rintro ⟨H, hH⟩
    obtain ⟨d, hd, hmiss⟩ := konig_diagonal hAC hsmall hH.1
    obtain ⟨p, hp, he⟩ := surjection_value_surjective hH hd
    exact hmiss p hp he.symm
  have hnonempty : ∃ d, d ∈ˢ indexedProduct I G := by
    apply indexedProduct_nonempty hAC
    intro i hi he
    have hback : CardinalLE (value G i) (value F i) := by
      rw [he]
      exact cardinalLE_of_subset (empty_subset _)
    exact (hsmall i hi).2 (cantor_bernstein (hsmall i hi).1 hback)
  rcases cardinalLE_total hAC (indexedSum I F) (indexedProduct I G) with h | h
  · exact ⟨h, fun he => hno he.projectsOnto⟩
  · exact (hno (projectsOnto_of_cardinalLE h hnonempty)).elim

/-- **Source:** Jech, Chapter 5, cardinal form of Theorem 5.10, p.54.
**Statement:** The canonical indexed cardinal sum belongs to the canonical indexed cardinal product whenever every source fibre is strictly smaller.
**Proof:** Translate König's carrier comparison to initial ordinal membership.
**Formalization:** Gives the source inequality as an actual relation between cardinal representatives. -/
theorem konig_cardinal (hAC : AxiomOfChoice V) {I F G : V}
    (hsmall : ∀ i, i ∈ˢ I → CardinalLT (value F i) (value G i)) :
    indexedCardinalSum hAC I F ∈ˢ indexedCardinalProduct hAC I G :=
  (cardinality_lt_iff hAC).mpr (konig hAC hsmall)

/-!
## Corollary 5.11: Cantor's inequality revisited

**Statement.** For every cardinal $\kappa$, $\kappa<2^\kappa$.

Take $\kappa$ singleton fibres on the sum side and $\kappa$
two-element fibres on the product side. Their sum has size $\kappa$,
and their product is the binary function set on $\kappa$.

<details class="proof" markdown="1">
<summary>Proof from König's theorem</summary>

The coordinate inequality is $1<2$. The constant singleton-sum
bijection and constant product identity transform König's inequality
into the displayed result. This includes $\kappa=0$: the empty
set has size zero and its binary function set has size one.

</details>
-/

/-- **Source:** Jech, Chapter 5, Corollary 5.11, p.54.
**Statement:** Every actual set has strictly smaller cardinality than its binary function set, as a specialization of König's theorem.
**Proof:** Use singleton fibres in the sum and two-element fibres in the product.
**Formalization:** The conclusion is proved through the indexed constructions, independently of the earlier Cantor proof. -/
theorem konig_binary_power (hAC : AxiomOfChoice V) (I : V) :
    CardinalLT I (cardinalPowerCarrier (vnat 2) I) := by
  let F := graph I (fun _ => sing (empty : V))
  let G := graph I (fun _ => (vnat 2 : V))
  have hsmall : ∀ i, i ∈ˢ I → CardinalLT (value F i) (value G i) := by
    intro i hi
    change CardinalLT (value (graph I _) i) (value (graph I _) i)
    rw [value_graph_on I _ hi, value_graph_on I _ hi]
    have h : CardinalLT (vnat 1 : V) (vnat 2) :=
      (cardinalLT_iff_mem_of_cardinals (vnat_isCardinal 1) (vnat_isCardinal 2)).mpr
        (finiteOrdinal_mem_iff.mpr (by decide))
    rwa [vnat_one] at h
  have h := konig hAC hsmall
  change CardinalLT (indexedSum I F) (indexedProduct I (graph I (fun _ => (vnat 2 : V)))) at h
  rw [indexedProduct_constant] at h
  have he : EquinumerousSets (indexedSum I F) I := indexedSum_singletons I empty
  exact ⟨he.symm.cardinalLE.trans h.1, fun hb => h.2 (he.trans hb)⟩

/-- **Source:** Jech, Chapter 5, Corollary 5.11 in cardinal notation, p.54.
**Statement:** Every cardinal is strictly below its binary cardinal power.
**Proof:** Normalize the König binary-power specialization and identify the base cardinal with itself.
**Formalization:** Zero and finite cardinals are included. -/
theorem cardinal_lt_binary_cardinalPow (hAC : AxiomOfChoice V) {k : V} (hk : IsCardinal k) :
    k ∈ˢ cardinalPow hAC (vnat 2) k := by
  have h := (cardinality_lt_iff hAC).mpr (konig_binary_power hAC k)
  rwa [cardinality_of_cardinal hAC hk] at h

private theorem cardinalLT_of_le_of_lt {A B C : V} (hAB : CardinalLE A B)
    (hBC : CardinalLT B C) : CardinalLT A C := by
  refine ⟨hAB.trans hBC.1, ?_⟩
  intro he
  exact hBC.2 (cantor_bernstein hBC.1 (he.symm.cardinalLE.trans hAB))

private theorem cardinalLT_of_lt_of_le {A B C : V} (hAB : CardinalLT A B)
    (hBC : CardinalLE B C) : CardinalLT A C := by
  refine ⟨hAB.1.trans hBC, ?_⟩
  intro he
  exact hAB.2 (cantor_bernstein hAB.1 (hBC.trans he.symm.cardinalLE))

private theorem indexedUnion_of_function {I F A : V} (hF : IsFunctionFrom F I A) :
    indexedUnion I F = sUnion (ran F) := by
  have he : image (value F) I = ran F := by
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact value_mem_ran hF.1 (hF.2.1.symm ▸ hi)
    · intro hx
      obtain ⟨i, hi⟩ := mem_ran.mp hx
      exact mem_image.mpr ⟨i, hF.2.1 ▸ mem_dom.mpr ⟨x, hi⟩,
        (value_eq_of_pair hF.1 hi).symm⟩
  exact congrArg sUnion he

private theorem konig_cofinal_strict (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) :
    CardinalLT k (cardinalPowerCarrier k (cofinality k)) := by
  obtain ⟨F, hF⟩ := cofinality_small_cover hk hω
  have hsmall : ∀ i, i ∈ˢ cofinality k →
      CardinalLT (value F i) (value (graph (cofinality k) (fun _ => k)) i) := by
    intro i hi
    rw [value_graph_on _ _ hi]
    exact hF.2.2 i hi
  have h := konig hAC hsmall
  rw [indexedProduct_constant] at h
  have hle := indexedUnion_cardinalLE_sum hAC (cofinality k) F
  rw [indexedUnion_of_function hF.1, hF.2.1] at hle
  exact cardinalLT_of_le_of_lt hle h

/-!
## Cofinalities of powers

An infinite power cannot be approached by too short a cofinal family.
The reason is the interaction between König's strict inequality and
the exponent identity

$$(\kappa^\lambda)^\lambda=\kappa^{\lambda\cdot\lambda}
=\kappa^\lambda\qquad(\lambda\text{ infinite}).$$

If the cofinality of this power were at most $\lambda$, a cofinal
family of smaller sets, together with König's theorem, would force
the power to become strictly larger when raised to $\lambda$.
The displayed identity says that it stays unchanged. The formal
argument below makes this contradiction explicit.
-/

/-- **Source:** Jech, Chapter 5, exponent identities in the proofs of Corollaries 5.12–5.13, p.55.
**Statement:** Raising a cardinal power again to the same infinite cardinal exponent leaves it unchanged.
**Proof:** Curry and replace the exponent square by the exponent itself.
**Formalization:** No positivity premise on the base is needed for this identity. -/
theorem cardinalPow_repeat_exponent (hAC : AxiomOfChoice V) (A : V) {l : V}
    (hl : IsCardinal l) (hω : (omega : V) ⊆ˢ l) :
    cardinalPow hAC (cardinalPow hAC A l) l = cardinalPow hAC A l := by
  rw [cardinalPow_power]
  have hm : cardinalMul hAC l l = l :=
    cardinality_eq_of_cardinal hAC hl (infinite_cardinal_square hl hω)
  rw [hm]

/-- **Source:** Jech, Chapter 5, common argument of Corollaries 5.12–5.13, p.55.
**Statement:** For an infinite cardinal exponent and a base of size at least two, the cofinality of the power strictly exceeds the exponent.
**Proof:** König makes a power exceed itself if its cofinality is at most the exponent; repeat-exponent absorption contradicts that strictness.
**Formalization:** The base can be any actual set with an explicit injection from two. -/
theorem cofinality_cardinalPow_gt (hAC : AxiomOfChoice V) {A l : V}
    (hl : IsCardinal l) (hω : (omega : V) ⊆ˢ l) (h2 : CardinalLE (vnat 2 : V) A) :
    l ∈ˢ cofinality (cardinalPow hAC A l) := by
  let p := cardinalPow hAC A l
  have hp : IsCardinal p := cardinality_isCardinal hAC _
  have hle : CardinalLE l (cardinalPowerCarrier A l) :=
    (cardinal_lt_binary_power l).1.trans (cardinalPower_mono_base h2)
  have hlp : l ⊆ˢ p := by
    have h := (cardinality_le_iff hAC).mpr hle
    rwa [cardinality_of_cardinal hAC hl] at h
  have hωp : (omega : V) ⊆ˢ p := Subset.trans hω hlp
  have hpinf := (ordinal_infinite_iff_omega_subset hp.ordinal).mpr hωp
  have hpl := infinite_cardinal_isLimit hp hpinf
  have hpne : p ≠ empty := ne_empty_of_mem (hωp _ empty_mem_omega)
  have hcf := cofinality_isCardinal hpl hpne
  apply Classical.byContradiction
  intro hnot
  have hcfl : cofinality p ⊆ˢ l := by
    rcases hl.ordinal.trichotomy hcf.ordinal with h | h | h
    · exact (hnot h).elim
    · exact h ▸ Subset.refl l
    · exact hl.ordinal.subset_of_mem h
  have hstrict := konig_cofinal_strict hAC hp hωp
  have hmono := cardinalPower_mono_exponent (A := p)
    (cofinality_isLimit hpl hpne).2 (cardinalLE_of_subset hcfl)
  have h := (cardinality_lt_iff hAC).mpr (cardinalLT_of_lt_of_le hstrict hmono)
  rw [cardinality_of_cardinal hAC hp] at h
  change p ∈ˢ cardinalPow hAC (cardinalPow hAC A l) l at h
  rw [cardinalPow_repeat_exponent hAC A hl hω] at h
  exact hp.ordinal.not_mem_self h

/-!
## Corollary 5.12: the binary-power cofinality bound

**Statement.** For every ordinal $\alpha$,
$\operatorname{cf}(2^{\aleph_\alpha})>\aleph_\alpha$.

<details class="proof" markdown="1">
<summary>Proof</summary>

Apply the preceding power-cofinality theorem to the two-element base
and the infinite cardinal $\aleph_\alpha$. Its exponent cannot
index a cofinal family of smaller pieces, because König would force
a strict inequality against an unchanged repeated power.

</details>
-/

/-- **Source:** Jech, Chapter 5, Corollary 5.12, pp.54–55.
**Statement:** The cofinality of two to an aleph strictly exceeds that aleph.
**Proof:** Specialize the general power-cofinality bound to the binary base.
**Formalization:** The exponent is the actual internally constructed aleph. -/
theorem cofinality_binary_aleph_gt (hAC : AxiomOfChoice V) {a : V} (ha : IsOrdinal a) :
    aleph a ∈ˢ cofinality (cardinalPow hAC (vnat 2) (aleph a)) :=
  cofinality_cardinalPow_gt hAC (aleph_cardinal ha) (omega_subset_aleph ha) (CardinalLE.refl _)

/-!
## Corollary 5.13: the same bound for aleph bases

**Statement.** For ordinals $\alpha,\beta$,
$\operatorname{cf}(\aleph_\alpha^{\aleph_\beta})>\aleph_\beta$.

<details class="proof" markdown="1">
<summary>Proof</summary>

Every aleph contains two and every aleph exponent is infinite.
The general power-cofinality theorem applies directly. The same
repeat-exponent identity, rather than a special property of base two,
is what drives both corollaries.

</details>
-/

/-- **Source:** Jech, Chapter 5, Corollary 5.13, p.55.
**Statement:** The cofinality of an aleph raised to an aleph exceeds the exponent aleph.
**Proof:** Every aleph base contains two, so apply the general bound.
**Formalization:** Both aleph indices have explicit ordinal hypotheses. -/
theorem cofinality_aleph_power_gt (hAC : AxiomOfChoice V) {a b : V}
    (ha : IsOrdinal a) (hb : IsOrdinal b) :
    aleph b ∈ˢ cofinality (cardinalPow hAC (aleph a) (aleph b)) :=
  cofinality_cardinalPow_gt hAC (aleph_cardinal hb) (omega_subset_aleph hb)
    (cardinalLE_of_subset (Subset.trans
      (ordinal_omega.subset_of_mem (vnat_mem_omega 2)) (omega_subset_aleph ha)))

/-!
## Corollary 5.14: exponentiating by cofinality increases size

**Statement.** For every infinite cardinal $\kappa$,
$\kappa^{\operatorname{cf}\kappa}>\kappa$.

<details class="proof" markdown="1">
<summary>Proof from König's theorem</summary>

Chapter 3 supplied an actual family of smaller subsets of $\kappa$
indexed by $\operatorname{cf}\kappa$ and covering $\kappa$.
Its tagged sum is at least as large as the union. Each smaller fibre
has size below the constant target fibre $\kappa$, so König makes
the tagged sum strictly smaller than the constant product
$\kappa^{\operatorname{cf}\kappa}$. The desired strict inequality
follows. This also explains the cofinality step used in the preceding
two corollaries.

</details>
-/

/-- **Source:** Jech, Chapter 5, Corollary 5.14, p.55.
**Statement:** An infinite cardinal belongs to its cardinal power with exponent equal to its cofinality.
**Proof:** Use a cofinal small cover and König's theorem, then normalize the strict carrier comparison.
**Formalization:** This proof factors through the actual indexed sum and product constructions. -/
theorem konig_cardinalPow_cofinality_gt (hAC : AxiomOfChoice V) {k : V}
    (hk : IsCardinal k) (hω : (omega : V) ⊆ˢ k) :
    k ∈ˢ cardinalPow hAC k (cofinality k) := by
  have h := (cardinality_lt_iff hAC).mpr (konig_cofinal_strict hAC hk hω)
  rwa [cardinality_of_cardinal hAC hk] at h

end Jech.Chapter05
