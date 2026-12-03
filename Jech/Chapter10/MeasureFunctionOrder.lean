import Jech.Chapter10.NormalMeasures

/-!
# Comparing ordinal-valued functions modulo a measure

## The order used to construct a normal measure

Theorem 10.20 begins with an arbitrary cardinal measure $U$
on $\kappa$ and compares the actual functions from $\kappa$
to $\kappa$. Define

$$f\equiv_U g\quad\Longleftrightarrow\quad
\{\alpha<\kappa:f(\alpha)=g(\alpha)\}\in U,$$

and

$$f<_U g\quad\Longleftrightarrow\quad
\{\alpha<\kappa:f(\alpha)<g(\alpha)\}\in U.$$

Both displayed sets are actual Separation subsets of the carrier.
Equality modulo $U$ is an equivalence relation. The strict
comparison is transitive and irreflexive on the function carrier,
and it is unchanged when either function is replaced by an
equivalent one. The ultrafilter law gives exactly one of the
three comparison possibilities: $f<_U g$, $f\equiv_U g$,
or $g<_U f$.

The middle possibility is equality of equivalence classes, not
necessarily equality of the original function graphs. We will
therefore build the quotient carrier explicitly before calling
the induced comparison a linear order. This distinction is also
why a minimal representative need not be a uniquely determined
function graph.

<details class="proof" markdown="1">
<summary>Proof of the equivalence, comparison and congruence laws</summary>

Reflexivity holds on the whole carrier, symmetry is pointwise,
and transitivity holds on the intersection of two large equality
sets. The same intersection argument gives transitivity of
strict comparison, using transitivity of the ordinal values.
Irreflexivity follows by taking a point of a proposed large
self-comparison set and contradicting ordinal irreflexivity.

If neither the forward strict-comparison set nor the equality
set is large, both their complements are large. At every point
of their large intersection, ordinal trichotomy forces the
reverse comparison. Upward closure makes that reverse-comparison
set large.

For congruence, intersect the two large equality sets with the
large strict-comparison set. Rewriting both function values at
each point gives the comparison between the new representatives.
Symmetry of equality supplies the converse implication.

</details>
-/

namespace Jech.Chapter10

open ConLeche ConLeche.SetTheory Jech.Chapter01 Jech.Chapter02 Jech.Chapter03
open Jech.Chapter04 Jech.Chapter05 Jech.Chapter07 Jech.Chapter08

universe u
variable {V : Type u} [SetTheory V]

/-- **Source:** Jech, Chapter 10, equality modulo U in Theorem 10.20, p.135.
**Definition:** The equality event is the actual set of carrier points where the two function values agree.
**Rationale:** Membership of this set in the measure defines equivalence of the functions.
**Formalization:** Separation is bounded by the original cardinal carrier. -/
noncomputable def measureEqSet (k f g : V) : V := sep k (fun a => value f a = value g a)

/-- **Source:** Jech, Chapter 10, strict comparison modulo U in Theorem 10.20, p.135.
**Definition:** The strict comparison event consists of carrier points where the first ordinal value belongs to the second.
**Rationale:** Internal ordinal membership is the established strict ordinal order.
**Formalization:** An actual separated subset, evaluated at valid function inputs in every comparison theorem. -/
noncomputable def measureLTSet (k f g : V) : V := sep k (fun a => value f a ∈ˢ value g a)

/-- **Source:** Jech, Chapter 10, the equivalence relation in Theorem 10.20, p.135.
**Definition:** Two function graphs are equivalent modulo U when their equality event is large.
**Rationale:** The quotient identifies functions equal on a set of measure one.
**Formalization:** Uses the actual internal equality event. -/
def MeasureFunctionEq (U k f g : V) : Prop := measureEqSet k f g ∈ˢ U

/-- **Source:** Jech, Chapter 10, the order in Theorem 10.20, p.135.
**Definition:** One function is smaller modulo U when its strict comparison event is large.
**Rationale:** Supplies the representative-level relation that descends to the quotient order.
**Formalization:** The underlying event is an actual internal set. -/
def MeasureFunctionLT (U k f g : V) : Prop := measureLTSet k f g ∈ˢ U

/-- **Source:** Jech, Chapter 10, reflexivity of equality modulo U, p.135.
**Statement:** Every function is equivalent to itself modulo a proper filter.
**Proof:** Its equality event is the whole carrier.
**Formalization:** No function hypothesis is needed for this identity. -/
theorem measureFunctionEq_refl {U k : V} (hU : IsFilterOn U k) (f : V) :
    MeasureFunctionEq U k f f := by
  have he : measureEqSet k f f = k := by
    apply Subset.antisymm sep_subset
    exact fun a ha => mem_sep.mpr ⟨ha, rfl⟩
  change measureEqSet k f f ∈ˢ U
  rw [he]
  exact hU.whole_mem

/-- **Source:** Jech, Chapter 10, symmetry of equality modulo U, p.135.
**Statement:** Equality modulo U is symmetric.
**Proof:** The two equality events are identical by symmetry of pointwise equality.
**Formalization:** Proves equality of the actual event sets before transporting membership. -/
theorem measureFunctionEq_symm {U k f g : V} (h : MeasureFunctionEq U k f g) :
    MeasureFunctionEq U k g f := by
  have he : measureEqSet k f g = measureEqSet k g f := by
    apply ext
    intro a
    constructor
    · intro ha
      exact mem_sep.mpr ⟨(mem_sep.mp ha).1, (mem_sep.mp ha).2.symm⟩
    · intro ha
      exact mem_sep.mpr ⟨(mem_sep.mp ha).1, (mem_sep.mp ha).2.symm⟩
  change measureEqSet k g f ∈ˢ U
  rw [← he]
  exact h

/-- **Source:** Jech, Chapter 10, transitivity of equality modulo U, p.135.
**Statement:** Equality modulo a filter is transitive.
**Proof:** Intersect the two large equality events and compose pointwise equalities.
**Formalization:** Uses only filter intersection and upward closure. -/
theorem measureFunctionEq_trans {U k f g h : V} (hU : IsFilterOn U k)
    (hfg : MeasureFunctionEq U k f g) (hgh : MeasureFunctionEq U k g h) :
    MeasureFunctionEq U k f h := by
  apply hU.upwards (hU.inter_mem hfg hgh) sep_subset
  intro a ha
  have hf := mem_sep.mp (mem_inter.mp ha).1
  have hg := mem_sep.mp (mem_inter.mp ha).2
  exact mem_sep.mpr ⟨hf.1, hf.2.trans hg.2⟩

/-- **Source:** Jech, Chapter 10, irreflexivity of the modulo-measure order, p.135.
**Statement:** No ordinal-valued carrier function is strictly below itself modulo a proper filter.
**Proof:** A point of the proposed large event would witness an ordinal belonging to itself.
**Formalization:** Function typing supplies the ordinal value at that actual carrier point. -/
theorem measureFunctionLT_irrefl {U k f : V} (hk : IsOrdinal k) (hU : IsFilterOn U k)
    (hf : IsFunctionFrom f k k) : ¬ MeasureFunctionLT U k f f := by
  intro h
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr (hU.member_ne_empty h)
  have h' := mem_sep.mp ha
  exact (hk.mem (function_value_mem hf h'.1)).not_mem_self h'.2

/-- **Source:** Jech, Chapter 10, transitivity of the modulo-measure order, p.135.
**Statement:** Strict comparison of ordinal-valued carrier functions is transitive modulo a filter.
**Proof:** Intersect the comparison events and use ordinal transitivity at each point.
**Formalization:** Every value used in the ordinal comparison is supplied by the exact function domain and codomain. -/
theorem measureFunctionLT_trans {U k f g h : V} (hk : IsOrdinal k) (hU : IsFilterOn U k)
    (hh : IsFunctionFrom h k k) (hfg : MeasureFunctionLT U k f g)
    (hgh : MeasureFunctionLT U k g h) : MeasureFunctionLT U k f h := by
  apply hU.upwards (hU.inter_mem hfg hgh) sep_subset
  intro a ha
  have hf := mem_sep.mp (mem_inter.mp ha).1
  have hg := mem_sep.mp (mem_inter.mp ha).2
  exact mem_sep.mpr ⟨hf.1, (hk.mem (function_value_mem hh hf.1)).transitive _ _ hg.2 hf.2⟩

/-- **Source:** Jech, Chapter 10, trichotomy modulo U in Theorem 10.20, p.135.
**Statement:** Two ordinal-valued carrier functions are strictly comparable or equivalent modulo an ultrafilter.
**Proof:** If the forward strict event and equality event are both small, their complementary intersection forces the reverse pointwise ordinal comparison.
**Formalization:** This is trichotomy modulo equivalence, before passing to quotient-class equality. -/
theorem measureFunction_trichotomy {U k f g : V} (hk : IsOrdinal k)
    (hU : IsUltrafilterOn U k) (hf : IsFunctionFrom f k k) (hg : IsFunctionFrom g k k) :
    MeasureFunctionLT U k f g ∨ MeasureFunctionEq U k f g ∨ MeasureFunctionLT U k g f := by
  by_cases hlt : MeasureFunctionLT U k f g
  · exact Or.inl hlt
  by_cases heq : MeasureFunctionEq U k f g
  · exact Or.inr (Or.inl heq)
  apply Or.inr
  apply Or.inr
  have hc := hU.inter_mem ((hU.not_mem_iff_complement sep_subset).mp hlt)
    ((hU.not_mem_iff_complement sep_subset).mp heq)
  apply hU.upwards hc sep_subset
  intro a ha
  have hlt' := mem_diff.mp (mem_inter.mp ha).1
  have heq' := mem_diff.mp (mem_inter.mp ha).2
  rcases (hk.mem (function_value_mem hf hlt'.1)).trichotomy
      (hk.mem (function_value_mem hg hlt'.1)) with h | he | h
  · exact (hlt'.2 (mem_sep.mpr ⟨hlt'.1, h⟩)).elim
  · exact (heq'.2 (mem_sep.mpr ⟨hlt'.1, he⟩)).elim
  · exact mem_sep.mpr ⟨hlt'.1, h⟩

private theorem strict_congr_forward {U k f g f' g' : V} (hU : IsFilterOn U k)
    (hf : MeasureFunctionEq U k f f') (hg : MeasureFunctionEq U k g g')
    (hlt : MeasureFunctionLT U k f g) : MeasureFunctionLT U k f' g' := by
  apply hU.upwards (hU.inter_mem hf (hU.inter_mem hg hlt)) sep_subset
  intro a ha
  have heF := mem_sep.mp (mem_inter.mp ha).1
  have hrest := mem_inter.mp (mem_inter.mp ha).2
  have heG := mem_sep.mp hrest.1
  have h := (mem_sep.mp hrest.2).2
  rw [heF.2, heG.2] at h
  exact mem_sep.mpr ⟨heF.1, h⟩

/-- **Source:** Jech, Chapter 10, representative independence of the quotient order, p.135.
**Statement:** Replacing both functions by modulo-U equivalent functions preserves and reflects strict comparison.
**Proof:** Intersect both equality events with the comparison event and rewrite the values; symmetry gives the converse.
**Formalization:** Supplies the exact congruence needed for an actual quotient relation. -/
theorem measureFunctionLT_congr {U k f g f' g' : V} (hU : IsFilterOn U k)
    (hf : MeasureFunctionEq U k f f') (hg : MeasureFunctionEq U k g g') :
    MeasureFunctionLT U k f g ↔ MeasureFunctionLT U k f' g' :=
  ⟨strict_congr_forward hU hf hg,
    strict_congr_forward hU (measureFunctionEq_symm hf) (measureFunctionEq_symm hg)⟩

end Jech.Chapter10
