import Jech.Chapter04.Introduction
import Jech.Chapter04.Integers
import Jech.Chapter04.Rationals
import Jech.Chapter04.DenseOrders
import Jech.Chapter04.BackAndForth
import Jech.Chapter04.DedekindCompletion
import Jech.Chapter04.Reals
import Jech.Chapter04.RealMultiplication
import Jech.Chapter04.OrderedFieldUniqueness
import Jech.Chapter04.Topology
import Jech.Chapter04.OrderTopology
import Jech.Chapter04.MetricSpaces
import Jech.Chapter04.RealMetric
import Jech.Chapter04.ClosedIntervals
import Jech.Chapter04.BaireCategory
import Jech.Chapter04.TernaryCoding
import Jech.Chapter04.Continuum
import Jech.Chapter04.ContinuumHypothesis
import Jech.Chapter04.ContinuumCardinals
import Jech.Chapter04.AlgebraicReals
import Jech.Chapter04.TopologicalCardinals
import Jech.Chapter04.ContinuousCardinals
import Jech.Chapter04.CountableOrderCodes
import Jech.Chapter04.CountableOrderTypes
import Jech.Chapter04.DescendingSets
import Jech.Chapter04.CantorBendixson
import Jech.Chapter04.RealPerfectSets
import Jech.Chapter04.Borel
import Jech.Chapter04.RealBorel
import Jech.Chapter04.MeasureChoice
import Jech.Chapter04.ExtendedNonnegative
import Jech.Chapter04.NonnegativeSeries
import Jech.Chapter04.SeriesReindexing
import Jech.Chapter04.SeriesApproximation
import Jech.Chapter04.IntervalCompactness
import Jech.Chapter04.OuterMeasure
import Jech.Chapter04.MeasureSequences
import Jech.Chapter04.Caratheodory
import Jech.Chapter04.MeasureOperations
import Jech.Chapter04.CoverMeasurability
import Jech.Chapter04.LebesgueIntervals
import Jech.Chapter04.IntervalCoverLength
import Jech.Chapter04.CompactCovers
import Jech.Chapter04.LebesgueMeasure
import Jech.Chapter04.DyadicRadii
import Jech.Chapter04.MetricConstructions
import Jech.Chapter04.BoundedMetrics
import Jech.Chapter04.UnitInterval
import Jech.Chapter04.HilbertCube
import Jech.Chapter04.CompactHomeomorphisms
import Jech.Chapter04.HomeomorphismTransport
import Jech.Chapter04.BaireSpace
import Jech.Chapter04.BaireSpaceCategory
import Jech.Chapter04.SequentialTrees
import Jech.Chapter04.TreeDerivatives
import Jech.Chapter04.BaireProducts
import Jech.Chapter04.ContinuedFractionIntervals
import Jech.Chapter04.ContinuedFractions
import Jech.Chapter04.ContinuedFractionInverse
import Jech.Chapter04.ContinuedFractionTopology
import Jech.Chapter04.BaireHeadTail
import Jech.Chapter04.IrrationalHomeomorphism
import Jech.Chapter04.BaireMetric
import Jech.Chapter04.CantorSpace
import Jech.Chapter04.UnaryCodingArithmetic
import Jech.Chapter04.BaireUnaryCoding
import Jech.Chapter04.BaireUnaryCylinders
import Jech.Chapter04.BaireUnaryTopology
import Jech.Chapter04.CantorCoverWeights
import Jech.Chapter04.CantorProbability
import Jech.Chapter04.BaireProbability
import Jech.Chapter04.BaireProductFormula
import Jech.Chapter04.NaturalProbability
import Jech.Chapter04.CantorMetric
import Jech.Chapter04.CantorPerfect
import Jech.Chapter04.TernaryGeometry
import Jech.Chapter04.TernaryTopology
import Jech.Chapter04.PerfectMetricCantor
import Jech.Chapter04.Condensation
import Jech.Chapter04.RealPerfectCardinals
import Jech.Chapter04.RealCondensation
import Jech.Chapter04.ContinuityPoints
import Jech.Chapter04.PolishBaireImage
import Jech.Chapter04.ClosedPolishSubspaces
import Jech.Chapter04.PolishEmbedding
import Jech.Chapter04.ProductMetrics
import Jech.Chapter04.PolishExamples
import Jech.Chapter04.HistoricalNotes

/-!
# Chapter 4: real numbers, topology, and measure

All numbered definitions and results 4.1–4.12, every equation (4.1)–(4.10),
all surrounding mathematical constructions in the source inventory,
and Exercises 4.1–4.20 are checked with every subpart. The development
includes the actual complete Lebesgue measure, fair binary probability,
and a complete Baire probability extending its Borel restriction. The
finite product in (4.10) has an internal factor graph, including the
empty cylinder of mass one. Countable Choice assumptions are explicit.
No assertion of minimal completion or measure uniqueness is implicit.
-/
