import Jech.Chapter07.Filters
import Jech.Chapter07.GeneratedFilters
import Jech.Chapter07.Ultrafilters
import Jech.Chapter07.UniformFilters
import Jech.Chapter07.IndependentPatterns
import Jech.Chapter07.IndependentFamilies
import Jech.Chapter07.UniformGenerators
import Jech.Chapter07.UniformUltrafilterCount
import Jech.Chapter07.FilterCompleteness
import Jech.Chapter07.IndexedCompleteness
import Jech.Chapter07.FilterExamples
import Jech.Chapter07.DensityCounts
import Jech.Chapter07.DensityZero
import Jech.Chapter07.DensityConvergence
import Jech.Chapter07.FilterMaps
import Jech.Chapter07.CompleteFilterExamples
import Jech.Chapter07.TailFilters
import Jech.Chapter07.SingularIdeals
import Jech.Chapter07.NullIdeals
import Jech.Chapter07.MeagerIdeals
import Jech.Chapter07.UltrafilterSelections
import Jech.Chapter07.FreeUltrafilters
import Jech.Chapter07.UltrafilterLimits
import Jech.Chapter07.Pseudointersections
import Jech.Chapter07.FinitePredecessorOrders
import Jech.Chapter07.PPointOrders
import Jech.Chapter07.CountablePseudointersections
import Jech.Chapter07.AlmostTowers
import Jech.Chapter07.FunctionPartitions
import Jech.Chapter07.SelectiveUltrafilters
import Jech.Chapter07.InfiniteThinning
import Jech.Chapter07.SelectiveTowers
import Jech.Chapter07.AlmostTowerFilters
import Jech.Chapter07.CHRamsey
import Jech.Chapter07.NonPPointFilter
import Jech.Chapter07.RudinKeislerBasics
import Jech.Chapter07.NaturalDynamics
import Jech.Chapter07.NaturalOrbitParity
import Jech.Chapter07.InvariantUltrafilters
import Jech.Chapter07.CountableSplittings
import Jech.Chapter07.PermutationExtensions
import Jech.Chapter07.RudinKeislerEquivalence
import Jech.Chapter07.RudinKeislerOrder
import Jech.Chapter07.RudinKeislerMinimality
import Jech.Chapter07.BooleanAlgebras
import Jech.Chapter07.BooleanOrder
import Jech.Chapter07.BooleanSubalgebras
import Jech.Chapter07.BooleanHomomorphisms
import Jech.Chapter07.BooleanIdeals
import Jech.Chapter07.BooleanDifferences
import Jech.Chapter07.BooleanQuotientOperations
import Jech.Chapter07.BooleanIdealQuotients
import Jech.Chapter07.SetIdealQuotients
import Jech.Chapter07.BooleanCompleteness
import Jech.Chapter07.BooleanInfinitary
import Jech.Chapter07.BooleanSetCompleteness
import Jech.Chapter07.BooleanQuotientCompleteness
import Jech.Chapter07.SetQuotientCompleteness
import Jech.Chapter07.BooleanSums
import Jech.Chapter07.BooleanIsomorphisms
import Jech.Chapter07.BooleanGeneratedFilters
import Jech.Chapter07.BooleanPrincipalFilters
import Jech.Chapter07.BooleanUltrafilters
import Jech.Chapter07.BooleanPrimeQuotients
import Jech.Chapter07.StoneRepresentation
import Jech.Chapter07.BooleanCuts
import Jech.Chapter07.RegularCutAlgebra
import Jech.Chapter07.BooleanCompletion
import Jech.Chapter07.BooleanDenseSubsets
import Jech.Chapter07.BooleanCompletionUniqueness
import Jech.Chapter07.CompleteSubalgebras
import Jech.Chapter07.BooleanAntichains
import Jech.Chapter07.RegularSubalgebras
import Jech.Chapter07.BooleanInfinitaryLaws
import Jech.Chapter07.RelativeBooleanAlgebras
import Jech.Chapter07.BooleanFirstIsomorphism
import Jech.Chapter07.BooleanAtoms
import Jech.Chapter07.FiniteAtomicAlgebras
import Jech.Chapter07.BooleanIndexedBounds
import Jech.Chapter07.BooleanDistributivity
import Jech.Chapter07.BooleanDistributivityConverse
import Jech.Chapter07.BooleanDistributivityArrays
import Jech.Chapter07.SetBooleanDistributivity
import Jech.Chapter07.BooleanAdjoining
import Jech.Chapter07.BooleanExtensionBounds
import Jech.Chapter07.BooleanOneGeneratorExtension
import Jech.Chapter07.BooleanSikorski
import Jech.Chapter07.BooleanRing
import Jech.Chapter07.BooleanNormalForms
import Jech.Chapter07.BooleanNormalFormSequences
import Jech.Chapter07.FiniteBooleanGeneration
import Jech.Chapter07.BooleanSaturation
import Jech.Chapter07.BooleanSmallAntichains
import Jech.Chapter07.BooleanPartitions
import Jech.Chapter07.SetIdealSaturation
import Jech.Chapter07.CountableBooleanAntichains
import Jech.Chapter07.StableBooleanParts
import Jech.Chapter07.BooleanAntichainRefinements
import Jech.Chapter07.BooleanSaturationCofinality
import Jech.Chapter07.BooleanSaturationRegularity
import Jech.Chapter07.BooleanDescendingChains
import Jech.Chapter07.InfiniteBooleanGeneration
import Jech.Chapter07.BooleanUltrafilterSeparation
import Jech.Chapter07.BooleanUltrafilterCount
import Jech.Chapter07.RegularBooleanEmbeddings
import Jech.Chapter07.BooleanCompletionExtensions
import Jech.Chapter07.BooleanCornerEmbeddings
import Jech.Chapter07.BooleanCornerIteration
import Jech.Chapter07.BooleanCornerPasting
import Jech.Chapter07.BooleanCantorBernstein
import Jech.Chapter07.FiniteBooleanSplitting
import Jech.Chapter07.FiniteBooleanExtensions
import Jech.Chapter07.FinitePartialBooleanIsomorphisms
import Jech.Chapter07.BooleanBackAndForth
import Jech.Chapter07.CountableAtomlessAlgebras

/-!
# Chapter 7: Boolean Cantor–Bernstein and countable atomless algebras

Full Exercise 7.28 now constructs a Boolean Cantor–Bernstein isomorphism from embeddings into complete principal ideals, including the actual iteration, countable join and pasted inverse graph. Full Exercise 7.22 constructs the actual back-and-forth isomorphism between countable atomless Boolean algebras. Both new constructions need no internal Choice assumption. Earlier complete algebra, filter, representation, generation and completion-extension results remain included.

## Remaining scope

- Exercise 7.32 with every subpart.
- Actual first-order provability and Lindenbaum construction, and remaining surrounding applications.
- Historical notes and final source-qualification review.
-/
