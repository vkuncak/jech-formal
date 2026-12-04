import Jech.Chapter06.Rank
import Jech.Chapter02.Arithmetic

/-!
# Ranks of elementary set constructions

## Exercise 6.4: finitely many extra levels suffice

**Statement.** If $x$ and $y$ have rank at most the ordinal $\alpha$,
then each of the following sets has rank below $\alpha+\omega$:

$$\{x,y\},\qquad (x,y),\qquad x\cup y,\qquad
\bigcup x,\qquad \mathcal P(x),\qquad {}^x y.$$

The ordered pair is the actual Kuratowski pair, and ${}^x y$ is the
internal set of function graphs from $x$ into $y$. Their encodings
therefore matter to the estimates. The conclusion uses **ordinal**
addition, not cardinal addition.

The following more precise bounds explain the common bound:

| Construction | Rank bound when rank(x), rank(y) are at most alpha |
| --- | --- |
| Unordered pair | at most alpha+1 |
| Kuratowski pair | at most alpha+2 |
| Binary union | at most alpha |
| Union of x | at most alpha |
| Power set of x | at most alpha+1 |
| Cartesian product | at most alpha+2 |
| Function set from x to y | at most alpha+3 |

Every finite extension $\alpha+n$ is strictly below $\alpha+\omega$.
Thus no uniform finite bound on the complexity of all possible set
constructions is asserted; this particular list uses at most three
additional rank levels.

<details class="proof" markdown="1">
<summary>Solution and the sharper bounds</summary>

Rank is weakly increasing under inclusion, and the rank of a set is
the least ordinal strictly above all member ranks. These facts bound
an unordered pair by one successor and the pair of sets in a Kuratowski
pair by two. Members of a binary union already occur in one operand,
and members of $\bigcup x$ occur one membership step below a member
of $x$, so both unions retain the old bound.

For a power set, every member is a subset of $x$ and hence has rank
at most $\operatorname{rank}(x)$. This gives an upper bound of its
successor; since $x$ itself belongs to its power set, that bound is
exact. The Cartesian product is a subset of
$\mathcal P(\mathcal P(x\cup y))$, giving two extra levels. The
function set is a subset of the power set of that product, giving
three. The ordinal addition laws then place all these bounds below
$\alpha+\omega$.

</details>
-/

namespace Jech.Chapter06

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

private theorem ordinal_mem_succ_of_subset {a b : V}
    (ha : IsOrdinal a) (hb : IsOrdinal b) (hab : a ⊆ˢ b) : a ∈ˢ vsucc b := by
  rcases (ha.subset_iff hb).mp hab with he | hab
  · exact mem_vsucc.mpr (Or.inr he)
  · exact mem_vsucc.mpr (Or.inl hab)

/-- **Source:** Jech, Chapter 6, Exercise 6.4, p. 70.
**Statement:** A common rank bound for two sets gives its successor as
a bound for their unordered pair.
**Proof:** Each of the pair's members has rank below the successor bound.
**Formalization:** Includes equal operands and zero rank. -/
theorem setRank_upair_le {x y a : V} (ha : IsOrdinal a)
    (hx : setRank x ⊆ˢ a) (hy : setRank y ⊆ˢ a) :
    setRank (upair x y) ⊆ˢ vsucc a := by
  apply (setRank_subset_iff ha.succ).mpr
  intro z hz
  rcases mem_upair.mp hz with he | he
  · subst z
    exact ordinal_mem_succ_of_subset (setRank_ordinal x) ha hx
  · subst z
    exact ordinal_mem_succ_of_subset (setRank_ordinal y) ha hy

/-- **Source:** Jech, Chapter 6, singleton bound underlying Exercise
6.4, p. 70. **Statement:** Singleton formation raises rank by exactly
one successor. **Proof:** The unordered-pair bound gives the upper
inequality, and membership of x in its singleton gives the lower one.
**Formalization:** This is equality of internal ordinal ranks. -/
theorem setRank_singleton (x : V) : setRank (sing x) = vsucc (setRank x) := by
  apply Subset.antisymm
  · exact setRank_upair_le (setRank_ordinal x) (Subset.refl _) (Subset.refl _)
  · exact (setRank_ordinal (sing x)).succ_subset_iff.mpr
      (setRank_mem_of_mem (mem_sing.mpr rfl))

/-- **Source:** Jech, Chapter 6, ordered-pair bound in Exercise 6.4,
p. 70. **Statement:** A common rank bound for two coordinates gives
two successors as a bound for their Kuratowski pair.
**Proof:** Bound its singleton and unordered-pair members, then bound
their pair. **Formalization:** Uses the actual ordered-pair encoding. -/
theorem setRank_kpair_le {x y a : V} (ha : IsOrdinal a)
    (hx : setRank x ⊆ˢ a) (hy : setRank y ⊆ˢ a) :
    setRank (kpair x y) ⊆ˢ vsucc (vsucc a) := by
  apply setRank_upair_le ha.succ
  · exact setRank_upair_le ha hx hx
  · exact setRank_upair_le ha hx hy

/-- **Source:** Jech, Chapter 6, binary-union bound in Exercise 6.4,
p. 70. **Statement:** A common rank bound for two sets also bounds
their binary union.
**Proof:** Each member belongs to one operand, so its rank lies below
that operand's rank and hence below the common bound.
**Formalization:** No extra successor is needed for a union. -/
theorem setRank_binUnion_le {x y a : V} (ha : IsOrdinal a)
    (hx : setRank x ⊆ˢ a) (hy : setRank y ⊆ˢ a) :
    setRank (binUnion x y) ⊆ˢ a := by
  apply (setRank_subset_iff ha).mpr
  intro z hz
  rcases mem_binUnion.mp hz with hz | hz
  · exact hx _ (setRank_mem_of_mem hz)
  · exact hy _ (setRank_mem_of_mem hz)

/-- **Source:** Jech, Chapter 6, union bound in Exercise 6.4, p. 70.
**Statement:** Taking the union of a set does not increase its rank.
**Proof:** A member of the union belongs to some member of the original
set; two strict rank comparisons give the required bound.
**Formalization:** Includes the empty set and empty member families. -/
theorem setRank_sUnion_le (x : V) : setRank (sUnion x) ⊆ˢ setRank x := by
  apply (setRank_subset_iff (setRank_ordinal x)).mpr
  intro z hz
  obtain ⟨y, hy, hzy⟩ := mem_sUnion.mp hz
  exact (setRank_ordinal x).transitive (setRank y) (setRank z)
    (setRank_mem_of_mem hy) (setRank_mem_of_mem hzy)

/-- **Source:** Jech, Chapter 6, power-set bound in Exercise 6.4,
p. 70. **Statement:** Power Set raises rank by exactly one successor.
**Proof:** All subsets have rank at most the original rank, and the
original set is itself one of those subsets.
**Formalization:** Uses the internal Power Set and its full membership law. -/
theorem setRank_power (x : V) : setRank (power x) = vsucc (setRank x) := by
  apply Subset.antisymm
  · apply (setRank_subset_iff (setRank_ordinal x).succ).mpr
    intro y hy
    exact ordinal_mem_succ_of_subset (setRank_ordinal y) (setRank_ordinal x)
      (setRank_mono (mem_power.mp hy))
  · exact (setRank_ordinal (power x)).succ_subset_iff.mpr
      (setRank_mem_of_mem (mem_power.mpr (Subset.refl x)))

/-- **Source:** Jech, Chapter 6, power-set bound in Exercise 6.4,
p. 70. **Statement:** A rank bound for x gives its successor as a
bound for the power set of x.
**Proof:** Every subset of x has rank at most the supplied bound.
**Formalization:** This form is convenient for nested bounded constructions. -/
theorem setRank_power_le {x a : V} (ha : IsOrdinal a) (hx : setRank x ⊆ˢ a) :
    setRank (power x) ⊆ˢ vsucc a := by
  apply (setRank_subset_iff ha.succ).mpr
  intro y hy
  exact ordinal_mem_succ_of_subset (setRank_ordinal y) ha
    (fun z hz => hx z (setRank_mono (mem_power.mp hy) z hz))

/-- **Source:** Jech, Chapter 6, Cartesian-product estimate for Exercise
6.4, p. 70. **Statement:** A common operand rank bound gives two
successors as a bound for their Cartesian product.
**Proof:** The product is separated inside the double power set of the
binary union. **Formalization:** This uses the actual Chapter 1 product bound. -/
theorem setRank_prod_le {x y a : V} (ha : IsOrdinal a)
    (hx : setRank x ⊆ˢ a) (hy : setRank y ⊆ˢ a) :
    setRank (prod x y) ⊆ˢ vsucc (vsucc a) := by
  have hU := setRank_binUnion_le ha hx hy
  have hP := setRank_power_le ha.succ (setRank_power_le ha hU)
  have hprod : prod x y ⊆ˢ power (power (binUnion x y)) := sep_subset
  exact fun z hz => hP z (setRank_mono hprod z hz)

/-- **Source:** Jech, Chapter 6, function-space bound in Exercise 6.4,
p. 70. **Statement:** A common rank bound for domain and codomain gives
three successors as a bound for the full internal function set.
**Proof:** The function set is included in the power set of the Cartesian
product. **Formalization:** The exponent convention is functions from x into y. -/
theorem setRank_functionSet_le {x y a : V} (ha : IsOrdinal a)
    (hx : setRank x ⊆ˢ a) (hy : setRank y ⊆ˢ a) :
    setRank (functionSet x y) ⊆ˢ vsucc (vsucc (vsucc a)) := by
  have hp := setRank_power_le ha.succ.succ (setRank_prod_le ha hx hy)
  exact fun z hz => hp z (setRank_mono (functionSet_subset_power x y) z hz)

/-- **Source:** Jech, Chapter 6, finite-rank overhead in Exercise 6.4,
p. 70. **Statement:** A rank bounded by alpha+n for a finite n is
strictly below alpha+omega.
**Proof:** Ordinal addition is strictly increasing in its right argument;
combine that comparison with the supplied non-strict rank bound.
**Formalization:** The finite overhead is a member of the internal omega. -/
theorem setRank_lt_add_omega_of_le_natural {x a n : V} (ha : IsOrdinal a)
    (hn : n ∈ˢ (omega : V)) (hx : setRank x ⊆ˢ ordinalAdd a n) :
    setRank x ∈ˢ ordinalAdd a omega := by
  have hlt := ordinalAdd_strictMono ha ordinal_omega hn
  rcases ((setRank_ordinal x).subset_iff (ordinal_add ha (ordinal_natural hn))).mp hx with he | hmem
  · exact he.symm ▸ hlt
  · exact (ordinal_add ha ordinal_omega).transitive _ _ hlt hmem

/-- **Source:** Jech, Chapter 6, finite-rank overhead in Exercise 6.4,
p. 70. **Statement:** The bound for a finite overhead also applies
when given a Lean numeral. **Proof:** Its von Neumann ordinal is a
member of omega. **Formalization:** This is the numeral comparison
form of the internal rank theorem. -/
theorem setRank_lt_add_omega_of_le_finite {x a : V} (ha : IsOrdinal a) (n : Nat)
    (hx : setRank x ⊆ˢ ordinalAdd a (vnat n)) : setRank x ∈ˢ ordinalAdd a omega :=
  setRank_lt_add_omega_of_le_natural ha (vnat_mem_omega n) hx

private theorem add_two (a : V) :
    ordinalAdd a (vsucc (vsucc empty)) = vsucc (vsucc a) := by
  rw [ordinalAdd_succ a ordinal_empty.succ, ordinalAdd_succ a ordinal_empty,
    ordinalAdd_zero]

private theorem add_three (a : V) :
    ordinalAdd a (vsucc (vsucc (vsucc empty))) = vsucc (vsucc (vsucc a)) := by
  rw [ordinalAdd_succ a ordinal_empty.succ.succ, ordinalAdd_succ a ordinal_empty.succ,
    ordinalAdd_succ a ordinal_empty, ordinalAdd_zero]

/-- **Source:** Jech, Chapter 6, Exercise 6.4, p. 70.
**Statement:** All six constructions listed in the source have rank below
alpha+omega when both input ranks are at most alpha.
**Proof:** Apply the sharper zero-, one-, two-, or three-successor bounds
and strict monotonicity of ordinal addition at the finite index.
**Formalization:** The conjunction includes every listed construction and
retains the actual internal ordered-pair and function-space encodings. -/
theorem rank_basic_operations_lt_add_omega {x y a : V} (ha : IsOrdinal a)
    (hx : setRank x ⊆ˢ a) (hy : setRank y ⊆ˢ a) :
    setRank (upair x y) ∈ˢ ordinalAdd a omega ∧
      setRank (kpair x y) ∈ˢ ordinalAdd a omega ∧
      setRank (binUnion x y) ∈ˢ ordinalAdd a omega ∧
      setRank (sUnion x) ∈ˢ ordinalAdd a omega ∧
      setRank (power x) ∈ˢ ordinalAdd a omega ∧
      setRank (functionSet x y) ∈ˢ ordinalAdd a omega := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply setRank_lt_add_omega_of_le_natural ha (vsucc_mem_omega empty_mem_omega)
    rw [ordinalAdd_one]
    exact setRank_upair_le ha hx hy
  · apply setRank_lt_add_omega_of_le_natural ha (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega))
    rw [add_two]
    exact setRank_kpair_le ha hx hy
  · apply setRank_lt_add_omega_of_le_natural ha empty_mem_omega
    rw [ordinalAdd_zero]
    exact setRank_binUnion_le ha hx hy
  · apply setRank_lt_add_omega_of_le_natural ha empty_mem_omega
    rw [ordinalAdd_zero]
    exact fun z hz => hx z (setRank_sUnion_le x z hz)
  · apply setRank_lt_add_omega_of_le_natural ha (vsucc_mem_omega empty_mem_omega)
    rw [ordinalAdd_one]
    exact setRank_power_le ha hx
  · apply setRank_lt_add_omega_of_le_natural ha
      (vsucc_mem_omega (vsucc_mem_omega (vsucc_mem_omega empty_mem_omega)))
    rw [add_three]
    exact setRank_functionSet_le ha hx hy

end Jech.Chapter06
