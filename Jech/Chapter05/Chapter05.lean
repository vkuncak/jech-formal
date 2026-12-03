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
import Jech.Chapter05.RealVectorSpaces
import Jech.Chapter05.LinearFunctionals
import Jech.Chapter05.LinearOnePointExtension
import Jech.Chapter05.HahnBanachBounds
import Jech.Chapter05.HahnBanach
import Jech.Chapter05.HahnBanachNormBounds
import Jech.Chapter05.FunctionalNorms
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
# Chapter 5: Hahn–Banach and the named Choice applications

Every numbered result 5.1–5.22, equation (5.1)–(5.23), and all twenty-nine exercises remain checked. Actual arbitrary-field vector-space bases and arbitrary compact products are retained. The Hahn–Banach application now proves the real dominated extension theorem and its seminorm/norm corollaries, with an actual operator-norm construction and an exactly norm-preserving extension. The zero-domain boundary is included and completeness of the vector space is unnecessary. This is the real-scalar formulation; a complex-scalar variant is not claimed. Algebraic closure and uniqueness up to base-field isomorphism remain explicit obligations.

## Remaining scope

- Named Zorn application: algebraic closure and uniqueness up to base-field isomorphism, with actual field-extension constructions.
-/
