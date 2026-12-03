import Jech.Chapter05.Introduction
import Jech.Chapter05.ChoicePrinciple
import Jech.Chapter05.FiniteLeast
import Jech.Chapter05.WellOrdering
import Jech.Chapter05.Cardinality
import Jech.Chapter05.EarlyChoiceConsequences
import Jech.Chapter05.SmallAvoidance
import Jech.Chapter05.Bernstein
import Jech.Chapter05.InitialSegmentBounds
import Jech.Chapter05.PowerSetOrder
import Jech.Chapter05.UnionBounds
import Jech.Chapter05.Zorn
import Jech.Chapter05.ZornConverse
import Jech.Chapter05.FiniteCharacter
import Jech.Chapter05.FieldVectorSpaces
import Jech.Chapter05.LinearSpans
import Jech.Chapter05.OneVectorExtensions
import Jech.Chapter05.LinearIndependence
import Jech.Chapter05.HamelBases
import Jech.Chapter05.SubbasisTopologies
import Jech.Chapter05.IndexedProductTopologies
import Jech.Chapter05.UltrafilterCompactness
import Jech.Chapter05.Tychonoff
import Jech.Chapter05.CountableChoiceConsequences
import Jech.Chapter05.CountableChoiceReals
import Jech.Chapter05.CountableChoiceBorel
import Jech.Chapter05.CountableSubsets
import Jech.Chapter05.DependentChoice
import Jech.Chapter05.DependentChoiceCountable
import Jech.Chapter05.CardinalArithmetic
import Jech.Chapter05.CardinalArithmeticSubsets
import Jech.Chapter05.CardinalArithmeticSmallSubsets
import Jech.Chapter05.IndexedCardinals
import Jech.Chapter05.IndexedCardinalLaws
import Jech.Chapter05.IndexedCardinalBounds
import Jech.Chapter05.SingularCardinalSums
import Jech.Chapter05.IndexedCardinalComparison
import Jech.Chapter05.IndexedCardinalReindex
import Jech.Chapter05.CardinalArithmeticExercises
import Jech.Chapter05.AlephProductExercises
import Jech.Chapter05.Konig
import Jech.Chapter05.ContinuumFunction
import Jech.Chapter05.Beths
import Jech.Chapter05.BoundedPowers
import Jech.Chapter05.ContinuumLimits
import Jech.Chapter05.ContinuumShiftExercise
import Jech.Chapter05.CardinalExponentiation
import Jech.Chapter05.StrongLimits
import Jech.Chapter05.SingularCardinalHypothesis
import Jech.Chapter05.AdvancedCardinalExercises
import Jech.Chapter05.AlephPowerExercises
import Jech.Chapter05.GimelExercises
import Jech.Chapter05.MilnerRado
import Jech.Chapter05.HistoricalNotes

/-!
# Chapter 5: Hamel bases and compact products

All numbered results 5.1–5.22, equations (5.1)–(5.23), and all twenty-nine exercises remain checked. The named vector-space application now constructs a basis over an arbitrary internal field, with every independent set extended to a basis and the zero-space boundary included. Tychonoff is proved for actual arbitrary indexed compact products, using the least topology making all coordinate projections continuous, with no Hausdorff restriction and both empty-factor and empty-index cases handled. The algebraic-closure and Hahn–Banach applications remain explicit obligations.

## Remaining scope

- Named Zorn applications: algebraic closure and uniqueness up to base-field isomorphism, and the Hahn–Banach theorem with precise hypotheses and actual constructions.
-/
