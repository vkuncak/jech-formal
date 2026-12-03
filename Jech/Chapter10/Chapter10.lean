import Jech.Chapter10.TotalMeasures
import Jech.Chapter10.MeasureArithmetic
import Jech.Chapter10.MeasureNullIdeals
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
import Jech.Chapter10.PositiveSeriesScaling
import Jech.Chapter10.MeasureNormalization
import Jech.Chapter10.NormalizedPushforwards
import Jech.Chapter10.SmallIdealCovers
import Jech.Chapter10.LeastMeasure

/-!
# Chapter 10: measures and measurable cardinals

The current development constructs the exact nontrivial measure interface,
null ideals, full-measure filters, and both inverse two-valued measure and
ultrafilter constructions. Atoms and atomlessness are defined and the exact
atom-ultrafilter family (10.5) is constructed on the original carrier.
Lemma 10.2 uses a smaller-carrier first-failure map. Measurable cardinal
uniformity, regularity, and the inaccessible consequence in Lemma 10.4 are proved.

Restriction, positive normalization, and pushforward are actual internal
measure graphs. Positive scaling commutes with finite nonnegative series,
and equation (10.9) has its full countable-additive probability and null-fibre
proof. The first-containing-index construction disjointifies a small ideal
cover and supplies the actual smaller normalized measure proving Lemma 10.5(i).
No large-cardinal existence is assumed, and no additional Choice is used in
the atom, normalization, small-cover, or least-measure arguments.

The chapter remains in progress. Sigma-saturation and Lemma 10.5(ii), arbitrary
indexed sums, the remaining real-valued measurable and Ulam results, splitting
trees, normal measures, strong compactness, supercompactness and exercises are
tracked explicitly in the chapter inventory.
-/
