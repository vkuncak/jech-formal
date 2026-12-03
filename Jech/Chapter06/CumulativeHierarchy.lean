import Jech.Chapter06.Regularity
import Jech.Chapter06.OrdinalDescriptions

/-!
# The cumulative hierarchy of sets

## Building the universe in ordinal stages

The cumulative hierarchy starts with no objects, adds every subset of
the preceding stage at a successor, and collects earlier stages at a
limit:

$$V_0=\varnothing,\qquad V_{\alpha+1}=\mathcal P(V_\alpha),
\qquad V_\lambda=\bigcup_{\beta<\lambda}V_\beta
\quad(\lambda\text{ a limit}).$$

The power-set step is what makes this a hierarchy of **all sets**, not
just of ordinals. A subset of an earlier stage need not itself be an
ordinal, but it becomes an object at the next stage. Every stage is a
set. The whole family of stages is a class assignment indexed by the
ordinals, whose bounded histories are sets by Replacement.

For the construction it is convenient to use the equivalent single
recursion rule

$$V_\alpha=\bigcup_{\beta<\alpha}\mathcal P(V_\beta).$$

This returns zero at the empty index, the latest power set at a
successor because the stages increase, and the union of previous stages
at a limit. We prove all three source equations and their uniqueness
below, so this implementation does not change the hierarchy's specification.

<details class="proof" markdown="1">
<summary>Proof of the stage laws and transitivity</summary>

Ordinal recursion supplies the single-rule assignment. Its membership
condition says that $x\in V_\alpha$ exactly when
$x\subseteq V_\beta$ for some $\beta<\alpha$. Enlarging the index
therefore enlarges the stage. At a successor, every earlier stage is
contained in $V_\alpha$, so the largest contributing power set is
$\mathcal P(V_\alpha)$. At a limit, the successor of an earlier
index is still earlier, yielding the union formula.

Induction shows each stage is transitive. If $x\subseteq V_\beta$
and $y\in x$, then $y\in V_\beta$. Transitivity of that earlier
stage gives $y\subseteq V_\beta$, so $y$ also belongs to the
current stage. Another induction gives $\alpha\subseteq V_\alpha$:
for $\beta<\alpha$, the inclusion $\beta\subseteq V_\beta$
places $\beta$ in $V_\alpha$.

</details>
-/

namespace Jech.Chapter06

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 6, cumulative-hierarchy definition,
p. 64. **Definition:** A hierarchy stage is ordinal recursion with the
rule taking the union of the power sets of all earlier values.
**Rationale:** This single rule has the source's zero, successor, and
limit equations, proved below.
**Formalization:** Every stage and bounded history belongs to the original V. -/
noncomputable def cumulativeHierarchy (a : V) : V :=
  ordinalRecursion (fun s => sUnion (image power (ran s))) a

/-- **Source:** Jech, Chapter 6, cumulative-hierarchy recursion,
p. 64. **Statement:** A stage is the union of the power sets of all
earlier stages. **Proof:** Expand the ordinal-recursion equation and
the range of its history graph.
**Formalization:** The family of earlier power sets is a Replacement image. -/
theorem cumulativeHierarchy_equation {a : V} (ha : IsOrdinal a) :
    cumulativeHierarchy a =
      sUnion (image (fun b => power (cumulativeHierarchy b)) a) := by
  unfold cumulativeHierarchy
  rw [ordinalRecursion_equation _ ha, ran_graph_eq_image]
  apply congrArg sUnion
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hz
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hA
    exact mem_image.mpr ⟨b, hb, rfl⟩
  · intro hz
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨_, mem_image.mpr ⟨b, hb, rfl⟩, rfl⟩

/-- **Source:** Jech, Chapter 6, membership in a hierarchy stage,
p. 64. **Statement:** An object lies in a stage exactly when it is a
subset of some earlier stage.
**Proof:** Unpack Union, Replacement image, and Power Set membership.
**Formalization:** The earlier index is an actual member of the ordinal. -/
theorem mem_cumulativeHierarchy {a x : V} (ha : IsOrdinal a) :
    x ∈ˢ cumulativeHierarchy a ↔
      ∃ b, b ∈ˢ a ∧ x ⊆ˢ cumulativeHierarchy b := by
  rw [cumulativeHierarchy_equation ha]
  constructor
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hA
    exact ⟨b, hb, mem_power.mp hxA⟩
  · rintro ⟨b, hb, hx⟩
    exact mem_sUnion.mpr ⟨power (cumulativeHierarchy b),
      mem_image.mpr ⟨b, hb, rfl⟩, mem_power.mpr hx⟩

/-- **Source:** Jech, Chapter 6, hierarchy zero clause, p. 64.
**Statement:** The zeroth hierarchy stage is empty.
**Proof:** The membership formula would require an index in the empty set.
**Formalization:** Zero is the internal empty ordinal. -/
theorem cumulativeHierarchy_zero : cumulativeHierarchy (empty : V) = empty := by
  apply eq_empty
  intro x hx
  obtain ⟨b, hb, _⟩ := (mem_cumulativeHierarchy ordinal_empty).mp hx
  exact not_mem_empty b hb

/-- **Source:** Jech, Chapter 6, hierarchy property (ii), p. 64.
**Statement:** Increasing an ordinal index weakly increases its stage.
**Proof:** Every earlier witness index for the smaller stage also lies
in the larger index. **Formalization:** Non-strict comparison is inclusion. -/
theorem cumulativeHierarchy_mono {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hab : a ⊆ˢ b) : cumulativeHierarchy a ⊆ˢ cumulativeHierarchy b := by
  intro x hx
  obtain ⟨c, hc, hxc⟩ := (mem_cumulativeHierarchy ha).mp hx
  exact (mem_cumulativeHierarchy hb).mpr ⟨c, hab c hc, hxc⟩

/-- **Source:** Jech, Chapter 6, hierarchy successor clause, p. 64.
**Statement:** A successor stage is the power set of its predecessor stage.
**Proof:** Monotonicity bounds every earlier contribution by that power
set, and the predecessor index itself supplies the reverse inclusion.
**Formalization:** This proves the exact source recursion clause. -/
theorem cumulativeHierarchy_succ {a : V} (ha : IsOrdinal a) :
    cumulativeHierarchy (vsucc a) = power (cumulativeHierarchy a) := by
  apply ext
  intro x
  rw [mem_cumulativeHierarchy ha.succ, mem_power]
  constructor
  · rintro ⟨b, hb, hxb⟩
    have hba : b ⊆ˢ a := by
      rcases mem_vsucc.mp hb with hba | he
      · exact ha.subset_of_mem hba
      · exact he ▸ Subset.refl a
    exact fun z hz => cumulativeHierarchy_mono (ha.succ.mem hb) ha hba z (hxb z hz)
  · intro hx
    exact ⟨a, self_mem_vsucc a, hx⟩

/-- **Source:** Jech, Chapter 6, hierarchy limit clause, p. 64.
**Statement:** At a limit index, a stage is the union of the preceding
stages. **Proof:** A subset of an earlier stage enters at its successor,
which remains below a limit; monotonicity gives the converse.
**Formalization:** The formula also holds at zero under the book's limit
convention, though uniqueness needs continuity only at nonzero limits. -/
theorem cumulativeHierarchy_limit {a : V} (ha : IsLimitOrdinal a) :
    cumulativeHierarchy a = sUnion (image cumulativeHierarchy a) := by
  apply ext
  intro x
  constructor
  · intro hx
    obtain ⟨b, hb, hxb⟩ := (mem_cumulativeHierarchy ha.1).mp hx
    have hxs : x ∈ˢ cumulativeHierarchy (vsucc b) :=
      (mem_cumulativeHierarchy (ha.1.mem hb).succ).mpr ⟨b, self_mem_vsucc b, hxb⟩
    exact mem_sUnion.mpr ⟨cumulativeHierarchy (vsucc b),
      mem_image.mpr ⟨vsucc b, ha.succ_mem hb, rfl⟩, hxs⟩
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hA
    exact cumulativeHierarchy_mono (ha.1.mem hb) ha.1 (ha.1.subset_of_mem hb) x hxA

/-- **Source:** Jech, Chapter 6, hierarchy property (i), p. 64.
**Statement:** Every ordinal stage is transitive.
**Proof:** Ordinal induction shows that a member of an object bounded
by an earlier stage is itself bounded by that same earlier stage.
**Formalization:** Transitivity concerns membership in the actual stage set. -/
theorem cumulativeHierarchy_transitive {a : V} (ha : IsOrdinal a) :
    TransitiveSet (cumulativeHierarchy a) := by
  apply ordinal_induction (fun b => TransitiveSet (cumulativeHierarchy b)) _ a ha
  intro b hb ih x y hx hy
  obtain ⟨c, hc, hxc⟩ := (mem_cumulativeHierarchy hb).mp hx
  apply (mem_cumulativeHierarchy hb).mpr
  refine ⟨c, hc, ?_⟩
  intro z hz
  exact ih c hc y z (hxc y hy) hz

/-- **Source:** Jech, Chapter 6, hierarchy property (iii), p. 64.
**Statement:** Each ordinal is a subset of its corresponding hierarchy stage.
**Proof:** Inductively, each smaller ordinal is a subset of its own stage,
so it belongs to the current stage by the membership formula.
**Formalization:** Ordinal objects and hierarchy objects use the same V. -/
theorem ordinal_subset_cumulativeHierarchy {a : V} (ha : IsOrdinal a) :
    a ⊆ˢ cumulativeHierarchy a := by
  apply ordinal_induction (fun b => b ⊆ˢ cumulativeHierarchy b) _ a ha
  intro b hb ih c hc
  exact (mem_cumulativeHierarchy hb).mpr ⟨c, hc, ih c hc⟩

/-- **Source:** Jech, Chapter 6, increasing hierarchy, p. 64.
**Statement:** If a is below b, its entire hierarchy stage is a member
of the later stage. **Proof:** The earlier stage is a subset of itself,
so its own index witnesses the membership formula.
**Formalization:** This strengthens weak stage inclusion to genuine membership. -/
theorem cumulativeHierarchy_mem {a b : V} (hb : IsOrdinal b) (hab : a ∈ˢ b) :
    cumulativeHierarchy a ∈ˢ cumulativeHierarchy b :=
  (mem_cumulativeHierarchy hb).mpr ⟨a, hab, Subset.refl _⟩

/-- **Source:** Jech, Chapter 6, strict growth of the hierarchy,
p. 64. **Statement:** Inclusion between hierarchy stages is equivalent
to inclusion between their ordinal indices.
**Proof:** Monotonicity gives one direction. In the reverse direction,
the opposite ordinal comparison would put a stage inside itself as a member.
**Formalization:** This establishes that distinct ordinal stages do not collapse. -/
theorem cumulativeHierarchy_subset_iff {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    cumulativeHierarchy a ⊆ˢ cumulativeHierarchy b ↔ a ⊆ˢ b := by
  constructor
  · intro hsub
    rcases ha.trichotomy hb with hab | he | hba
    · exact hb.subset_of_mem hab
    · exact he ▸ Subset.refl a
    · exact (membership_irrefl (cumulativeHierarchy b)
        (hsub _ (cumulativeHierarchy_mem ha hba))).elim
  · exact cumulativeHierarchy_mono ha hb

/-- **Source:** Jech, Chapter 6, uniqueness of the hierarchy's recursive
definition, p. 64. **Statement:** Any assignment satisfying the source's
zero, successor, and nonzero-limit clauses agrees with the constructed
hierarchy on ordinals. **Proof:** Transfinite induction compares the
three clauses, using Replacement-image extensionality at limits.
**Formalization:** This proves equivalence with the source's specification. -/
theorem cumulativeHierarchy_unique (F : V → V) (hzero : F empty = empty)
    (hsucc : ∀ a, IsOrdinal a → F (vsucc a) = power (F a))
    (hlimit : ∀ a, IsLimitOrdinal a → a ≠ empty → F a = sUnion (image F a)) :
    ∀ a, IsOrdinal a → F a = cumulativeHierarchy a := by
  apply transfinite_induction
  · rw [hzero, cumulativeHierarchy_zero]
  · intro a ha ih
    rw [hsucc a ha, cumulativeHierarchy_succ ha, ih]
  · intro a ha hne ih
    rw [hlimit a ha hne, cumulativeHierarchy_limit ha]
    exact congrArg sUnion (image_congr ih)

/-!
## Every set appears

**Lemma 6.3.** For every set $x$ there is an ordinal $\alpha$ with
$x\in V_\alpha$. Thus

$$\bigcup_{\alpha\in\mathrm{Ord}}V_\alpha=V.\tag{6.2}$$

The displayed equality is an equality of classes. It does not assert
the existence of a universal set or a set of all hierarchy stages.

<details class="proof" markdown="1">
<summary>Proof, including the Replacement bound</summary>

Use membership induction. Suppose every $z\in x$ occurs in some
stage. Assign to each such $z$ the **least** ordinal $\alpha_z$ with
$z\in V_{\alpha_z}$. These least indices are uniquely determined,
so Replacement collects them into one set of ordinals. Let $\gamma$
be their union. Every $\alpha_z\leq\gamma$, and stage monotonicity
then puts every $z$ in $V_\gamma$. Hence $x\subseteq V_\gamma$,
which means $x\in V_{\gamma+1}$.

This makes explicit the bound obtained by Replacement in the source's
minimal-counterexample proof. Selecting least ordinal witnesses avoids
an unmentioned simultaneous choice of arbitrary witnesses.

</details>
-/

/-- **Source:** Jech, Chapter 6, Lemma 6.3 and equation (6.2), p. 64.
**Statement:** Every set belongs to some ordinal hierarchy stage.
**Proof:** Membership induction collects the uniquely least stage
indices of its members, bounds them by their union, and enters at the
successor of that bound.
**Formalization:** All witness indices, their image, the bound, and the
successor stage are actual V-sets. No Axiom of Choice is used. -/
theorem cumulativeHierarchy_exhausts (x : V) :
    ∃ a, IsOrdinal a ∧ x ∈ˢ cumulativeHierarchy a := by
  apply membership_induction (fun x => ∃ a, IsOrdinal a ∧ x ∈ˢ cumulativeHierarchy a) _ x
  intro y ih
  let F : V → V := fun z => leastOrdinalWith (fun a => z ∈ˢ cumulativeHierarchy a)
  have hF : ∀ z, z ∈ˢ y → IsOrdinal (F z) ∧ z ∈ˢ cumulativeHierarchy (F z) := by
    intro z hz
    have hs := leastOrdinalWith_spec (ih z hz)
    exact ⟨hs.1, hs.2.1⟩
  let a := sUnion (image F y)
  have ha : IsOrdinal a := by
    apply ordinal_union
    intro b hb
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hb
    exact (hF z hz).1
  have hy : y ⊆ˢ cumulativeHierarchy a := by
    intro z hz
    have hza : F z ⊆ˢ a := subset_union_of_mem (mem_image.mpr ⟨z, hz, rfl⟩)
    exact cumulativeHierarchy_mono (hF z hz).1 ha hza z (hF z hz).2
  refine ⟨vsucc a, ha.succ, ?_⟩
  rw [cumulativeHierarchy_succ ha]
  exact mem_power.mpr hy

end Jech.Chapter06
