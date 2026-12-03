import Jech.Chapter10.TotalMeasures
import Jech.Chapter10.MeasureArithmetic
import Jech.Chapter10.MeasureNullIdeals
import Jech.Chapter10.SigmaSaturatedIdeals
import Jech.Chapter10.FiniteNonnegativeSums
import Jech.Chapter10.FiniteSumEstimates
import Jech.Chapter10.FiniteMeasureFamilies
import Jech.Chapter10.MeasureSaturation
import Jech.Chapter10.TwoValuedMeasures
import Jech.Chapter10.MeasureRestrictions
import Jech.Chapter10.MeasureAtoms
import Jech.Chapter10.CompleteFilterTransport
import Jech.Chapter10.NonprincipalTransport
import Jech.Chapter10.AtomUltrafilters
import Jech.Chapter10.LeastMeasurable
import Jech.Chapter10.CardinalMeasures
import Jech.Chapter10.MeasurableInaccessible
import Jech.Chapter10.MeasurePushforwards
import Jech.Chapter10.MeasureTransportCompatibility
import Jech.Chapter10.PositiveSeriesScaling
import Jech.Chapter10.MeasureNormalization
import Jech.Chapter10.NormalizedPushforwards
import Jech.Chapter10.SmallIdealCovers
import Jech.Chapter10.LeastMeasure
import Jech.Chapter10.IdealRestrictions
import Jech.Chapter10.IdealPushforwards
import Jech.Chapter10.LeastSaturatedIdeal
import Jech.Chapter10.IndexedNonnegativeSums
import Jech.Chapter10.IndexedSeriesBridge
import Jech.Chapter10.FiniteSumTransport
import Jech.Chapter10.IndexedSumTransport
import Jech.Chapter10.IndexedSumSupport
import Jech.Chapter10.CountableIndexedSums
import Jech.Chapter10.CountableMeasureFamilies
import Jech.Chapter10.SmallDisjointMeasureFamilies
import Jech.Chapter10.DisjointIndexedFamilies
import Jech.Chapter10.KappaAdditiveMeasures
import Jech.Chapter10.RealValuedMeasurable
import Jech.Chapter10.TwoValuedAdditivity
import Jech.Chapter10.UlamMatrices
import Jech.Chapter10.UlamSaturation
import Jech.Chapter10.UlamConsequences
import Jech.Chapter10.RealTranslations
import Jech.Chapter10.LebesgueTranslations
import Jech.Chapter10.VitaliRepresentatives
import Jech.Chapter10.VitaliTranslations
import Jech.Chapter10.VitaliCoverBounds
import Jech.Chapter10.MeasurableFamilySums
import Jech.Chapter10.VitaliNonmeasurability
import Jech.Chapter10.LocalTranslations
import Jech.Chapter10.DyadicTranslateFamilies
import Jech.Chapter10.InvariantNullSets
import Jech.Chapter10.TranslationObstruction

/-!
# Chapter 10: Vitali sets and the translation-invariance obstruction

The actual interval-cover construction proves translation invariance of Lebesgue outer measure and the measurable-set/measure graph. Zorn constructs maximal rationally separated unit subsets; bounded rational translates prove full Exercise 10.1 and existence of a non-Lebesgue-measurable unit subset. A separate local argument proves that no total probability on the unit interval can satisfy translation invariance: actual dyadic translates force separated sets to be null, and clipped rational translates form a countable null cover of the interval. This argument never evaluates a hypothetical unit measure outside its carrier and does not assume agreement with Lebesgue measure. Earlier additivity, Ulam matrix and weak-inaccessibility results remain included.

## Remaining scope

- Theorem 10.1, Lemma 10.9 and Corollary 10.10 with actual splitting trees, branch-null partitions and induced atomless measures.
- Literal-disjoint sigma-saturation versus Boolean quotient antichains.
- Exact halving trees, Lebesgue extension, scale matrix and Lemma 10.16/Corollary 10.17.
- Measurable-tree, normal quotient, Mahlo and Ramsey results 10.18–10.22.
- Strong compactness and supercompactness with fine normal measures 10.23–10.24 and stated consequences.
- Exercises 10.2–10.3 and 10.5–10.7, remaining displayed constructions, continuity and historical exposition.
-/
