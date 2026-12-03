import Jech.Chapter06.CumulativeHierarchy
import Jech.Chapter05.Beths
import Jech.Chapter05.UnionBounds

/-!
# Cardinalities of hierarchy stages

## Exercise 6.2: the beth sequence measures the hierarchy

**Statement.** The first infinite stage is countable, and for every
ordinal $\alpha$,

$$|V_\omega|=\aleph_0,\qquad
  |V_{\omega+\alpha}|=\beth_\alpha.$$

The subscript uses ordinal addition. Beginning at $V_\omega$, each
successor stage takes a power set, so its cardinality follows the same
successor rule as beth. At a limit, the stage is the union of the
earlier stages, and its cardinality is their cardinal supremum. The
last step requires a cardinal estimate, not just a substitution of
definitions: a union's size depends on both the sizes of its members
and the size of the indexing family.

We retain the explicit Axiom of Choice parameter used by Chapter 5's
cardinality and beth operations. In this proof it also supplies the
uniform union bound. The hierarchy construction and its rank properties
in the earlier modules do not require this additional premise.

<details class="proof" markdown="1">
<summary>Solution: the initial stage and successor step</summary>

Each finite stage is finite, by induction from the empty set and the
finiteness of power sets. The family of these stages is indexed by
$\omega$, and each member has cardinality at most $\omega$.
The union estimate makes $V_\omega$ at most countable. Since
$\omega\subseteq V_\omega$, the reverse injection is immediate;
Cantor–Bernstein gives the exact cardinality.

At a successor, $\omega+(\alpha+1)=(\omega+\alpha)+1$ and
$V_{\gamma+1}=\mathcal P(V_\gamma)$. The size of a power set
depends only on the size of its underlying set. The induction hypothesis
therefore gives the beth successor equation.

</details>

<details class="proof" markdown="1">
<summary>Solution: the limit cardinal estimate</summary>

For a nonzero limit $\lambda$, continuity of ordinal addition and
the hierarchy gives

$$V_{\omega+\lambda}
  =\bigcup_{\beta<\lambda}V_{\omega+\beta}.$$

Each earlier stage has size $\beth_\beta\leq\beth_\lambda$.
The indexing family has size at most $|\lambda|$, which is at most
$\beth_\lambda$ because normality of beth gives
$\lambda\leq\beth_\lambda$. The infinite-cardinal union bound
therefore gives the upper estimate $|V_{\omega+\lambda}|leq
\beth_\lambda$. Conversely every earlier stage is included in the
limit stage, so its cardinality is an upper bound for all
$\beth_\beta$. Their supremum is $\beth_\lambda$, giving the
reverse estimate.

</details>
-/

namespace Jech.Chapter06

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02
  Jech.Chapter03 Jech.Chapter05

universe u
variable {V : Type u} [SetTheory V]

private theorem image_cardinalLE_domain (hAC : AxiomOfChoice V) (A : V) (F : V → V) :
    CardinalLE (image F A) A :=
  (cardinality_le_iff hAC).mp (cardinality_image_le hAC A F)

/-- **Source:** Jech, Chapter 6, finite stages in Exercise 6.2, p. 70.
**Statement:** Every hierarchy stage with a natural ordinal index is finite.
**Proof:** Natural induction starts with the empty stage and uses finite
power-set closure at successors.
**Formalization:** Finiteness is the existing internal-bijection predicate;
this preliminary fact uses no Choice hypothesis. -/
theorem cumulativeHierarchy_finite_natural {n : V} (hn : n ∈ˢ (omega : V)) :
    FiniteSet (cumulativeHierarchy n) := by
  apply natural_induction (fun n => FiniteSet (cumulativeHierarchy n)) _ _ hn
  · rw [cumulativeHierarchy_zero]
    exact empty_finiteSet
  · intro m hm ih
    rw [cumulativeHierarchy_succ (ordinal_natural hm)]
    exact finiteSet_power ih

/-- **Source:** Jech, Chapter 6, first assertion of Exercise 6.2,
p. 70. **Statement:** V_omega is equinumerous with omega.
**Proof:** Bound its countable family of finite stages by the infinite
union theorem, and use the inclusion of omega for the reverse injection.
**Formalization:** Equinumerosity includes an actual internal bijection;
the proof states its Choice premise explicitly. -/
theorem cumulativeHierarchy_omega_equinumerous (hAC : AxiomOfChoice V) :
    EquinumerousSets (cumulativeHierarchy (omega : V)) omega := by
  have hupper : CardinalLE (cumulativeHierarchy (omega : V)) omega := by
    rw [cumulativeHierarchy_limit limit_omega]
    apply union_cardinalLE_infinite hAC omega_isCardinal (Subset.refl _)
      (image_cardinalLE_domain hAC omega cumulativeHierarchy)
    intro X hX
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hX
    have hfinite := (finiteSet_iff_cardinality_mem_omega hAC).mp
      (cumulativeHierarchy_finite_natural hn)
    exact (cardinality_equinumerous hAC _).cardinalLE.trans
      (cardinalLE_of_subset (ordinal_omega.subset_of_mem hfinite))
  exact cantor_bernstein hupper
    (cardinalLE_of_subset (ordinal_subset_cumulativeHierarchy ordinal_omega))

/-- **Source:** Jech, Chapter 6, first assertion of Exercise 6.2,
p. 70. **Statement:** The cardinality of V_omega is omega, the initial
infinite cardinal aleph_0.
**Proof:** Normalize the proved bijection with the cardinal omega.
**Formalization:** Uses the canonical cardinality operation with explicit AC. -/
theorem cardinality_cumulativeHierarchy_omega (hAC : AxiomOfChoice V) :
    cardinality hAC (cumulativeHierarchy (omega : V)) = omega :=
  cardinality_eq_of_cardinal hAC omega_isCardinal
    (cumulativeHierarchy_omega_equinumerous hAC)

/-- **Source:** Jech, Chapter 6, limit-index computation for Exercise
6.2, p. 70. **Statement:** Shifting the hierarchy index by a fixed
ordinal preserves the union formula at nonzero limits.
**Proof:** Continuity of ordinal addition supplies an earlier shifted
index for each bounding index; hierarchy monotonicity gives the converse.
**Formalization:** The union contains the actual earlier stage sets. -/
theorem cumulativeHierarchy_add_limit {a b : V} (ha : IsOrdinal a)
    (hb : IsLimitOrdinal b) (hne : b ≠ empty) :
    cumulativeHierarchy (ordinalAdd a b) =
      sUnion (image (fun c => cumulativeHierarchy (ordinalAdd a c)) b) := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨d, hd, hxd⟩ := (mem_cumulativeHierarchy (ordinal_add ha hb.1)).mp hx
    rw [ordinalAdd_limit a hb hne, ran_graph_eq_image] at hd
    obtain ⟨c, hc, hdc⟩ := mem_sUnion.mp hd
    obtain ⟨e, he, rfl⟩ := mem_image.mp hc
    have hxe := (mem_cumulativeHierarchy (ordinal_add ha (hb.1.mem he))).mpr ⟨d, hdc, hxd⟩
    exact mem_sUnion.mpr ⟨cumulativeHierarchy (ordinalAdd a e),
      mem_image.mpr ⟨e, he, rfl⟩, hxe⟩
  · intro hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hx
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hC
    exact cumulativeHierarchy_mono (ordinal_add ha (hb.1.mem hc))
      (ordinal_add ha hb.1)
      ((ordinal_add ha hb.1).subset_of_mem (ordinalAdd_strictMono ha hb.1 hc)) x hxC

private theorem cardinality_power_normalized (hAC : AxiomOfChoice V) (X : V) :
    cardinality hAC (power X) = continuum hAC (cardinality hAC X) := by
  rw [← continuum_eq_cardinality_power]
  exact (cardinalPow_cardinality_exponent hAC (vnat 2) X).symm

/-- **Source:** Jech, Chapter 6, second assertion of Exercise 6.2,
p. 70. **Statement:** The cardinality of V_(omega+a) is beth_a for
every ordinal a.
**Proof:** Transfinite induction handles the countable initial stage,
power-set successors, and the two cardinal estimates at nonzero limits.
**Formalization:** The limit union and its family are internal sets;
the uniform cardinal bound uses the explicit Choice premise. -/
theorem cardinality_cumulativeHierarchy_omega_add (hAC : AxiomOfChoice V)
    {a : V} (ha : IsOrdinal a) :
    cardinality hAC (cumulativeHierarchy (ordinalAdd omega a)) = beth hAC a := by
  apply transfinite_induction (fun a =>
    cardinality hAC (cumulativeHierarchy (ordinalAdd omega a)) = beth hAC a) _ _ _ a ha
  · rw [ordinalAdd_zero, beth_zero, cardinality_cumulativeHierarchy_omega hAC]
  · intro b hb ih
    rw [ordinalAdd_succ omega hb, cumulativeHierarchy_succ (ordinal_add ordinal_omega hb),
      cardinality_power_normalized, ih, beth_succ hAC hb]
  · intro b hb hne ih
    let F : V → V := fun c => cumulativeHierarchy (ordinalAdd omega c)
    have hK := beth_cardinal hAC hb.1
    have hupper : CardinalLE (cumulativeHierarchy (ordinalAdd (omega : V) b)) (beth hAC b) := by
      rw [cumulativeHierarchy_add_limit ordinal_omega hb hne]
      apply union_cardinalLE_infinite hAC hK (omega_subset_beth hAC hb.1)
      · exact (image_cardinalLE_domain hAC b F).trans
          (cardinalLE_of_subset (beth_extensive hAC hb.1))
      · intro X hX
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hX
        have hnorm : EquinumerousSets (cumulativeHierarchy (ordinalAdd (omega : V) c))
            (beth hAC c) := by
          rw [← ih c hc]
          exact cardinality_equinumerous hAC _
        exact hnorm.cardinalLE.trans (cardinalLE_of_subset
          (beth_mono hAC (hb.1.mem hc) hb.1 (hb.1.subset_of_mem hc)))
    apply Subset.antisymm
    · have hnorm := (cardinality_le_iff hAC).mpr hupper
      rw [cardinality_of_cardinal hAC hK] at hnorm
      exact hnorm
    · rw [beth_limit hAC hb hne]
      apply union_subset_iff.mpr
      intro C hC
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hC
      have hstage := cumulativeHierarchy_mono
        (ordinal_add ordinal_omega (hb.1.mem hc)) (ordinal_add ordinal_omega hb.1)
        ((ordinal_add ordinal_omega hb.1).subset_of_mem
          (ordinalAdd_strictMono ordinal_omega hb.1 hc))
      have hsize := cardinality_mono hAC hstage
      rw [ih c hc] at hsize
      exact hsize

/-- **Source:** Jech, Chapter 6, Exercise 6.2, actual-bijection form,
p. 70. **Statement:** V_(omega+a) has an internal bijection with beth_a.
**Proof:** Its canonical cardinal representative equals beth_a by the
proved computation. **Formalization:** Exposes the actual set-bijection
content of the cardinality equation. -/
theorem cumulativeHierarchy_omega_add_equinumerous (hAC : AxiomOfChoice V)
    {a : V} (ha : IsOrdinal a) :
    EquinumerousSets (cumulativeHierarchy (ordinalAdd omega a)) (beth hAC a) := by
  rw [← cardinality_cumulativeHierarchy_omega_add hAC ha]
  exact cardinality_equinumerous hAC _

end Jech.Chapter06
