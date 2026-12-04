import Jech.Chapter11.PolishPreliminaries
import Jech.Chapter11.BorelOperations
import Jech.Chapter11.BorelHierarchy
import Jech.Chapter11.BorelRanks
import Jech.Chapter11.PolishProducts
import Jech.Chapter11.BorelClosure
import Jech.Chapter11.BorelSections
import Jech.Chapter11.UniversalOpen
import Jech.Chapter11.BaireCoordinates
import Jech.Chapter11.UniversalUnion
import Jech.Chapter11.BorelSchedules
import Jech.Chapter11.UniversalBorel
import Jech.Chapter11.BorelSubspaces
import Jech.Chapter11.BorelStrictPolish
import Jech.Chapter11.ProductMaps
import Jech.Chapter11.AnalyticSets
import Jech.Chapter11.BaireUnionParameters
import Jech.Chapter11.ClosedProjectionOperations
import Jech.Chapter11.BorelAnalytic
import Jech.Chapter11.AnalyticPreimages
import Jech.Chapter11.AnalyticFamilies
import Jech.Chapter11.SuslinOperation
import Jech.Chapter11.SuslinClosed
import Jech.Chapter11.ContinuousImageSchemes
import Jech.Chapter11.SuslinRepresentation
import Jech.Chapter11.SuslinAnalytic
import Jech.Chapter11.SuslinBasicExercises
import Jech.Chapter11.DisjointSuslinSchemes
import Jech.Chapter11.CylinderImageChildren
import Jech.Chapter11.BorelSeparation
import Jech.Chapter11.BairePrefixLimits
import Jech.Chapter11.SeparationBranches
import Jech.Chapter11.AnalyticSeparation
import Jech.Chapter11.DisjointAnalyticSupersets
import Jech.Chapter11.ProjectiveHierarchy
import Jech.Chapter11.ProjectivePreimages
import Jech.Chapter11.BaireProductBridge
import Jech.Chapter11.ProjectiveUniversalMaps
import Jech.Chapter11.UniversalProjective
import Jech.Chapter11.ProjectiveInclusions
import Jech.Chapter11.ProjectiveClosure
import Jech.Chapter11.ProjectiveFiniteOperations
import Jech.Chapter11.ProjectiveBorel
import Jech.Chapter11.ProjectiveStrictness
import Jech.Chapter11.OrdinalPolishPreliminaries

/-!
# Chapter 11: Analytic separation and the projective hierarchy

Analytic separation now proves Lemma 11.11, the analytic/coanalytic form of Theorem 11.10, the exact child-union scheme (11.17), and Exercises 11.1–11.3. The actual internal-natural-indexed projective hierarchy realizes (11.12)–(11.14), Lemma 11.8 and Corollary 11.9, continuous-preimage and section preservation, countable and finite closure, all four strict adjacent inclusions, and the literal Delta-one-one=Borel equality and sigma algebra. Earlier positive-rank universal Borel sets, analytic projections and Suslin representations remain included. The later regularity, perfect-set and remaining exercise developments stay explicit.

## Remaining scope

- Literal closed-ball scheme in (11.1), finite-product iteration, and the parenthetical universal-set statement on arbitrary uncountable Polish squares.
- Lebesgue envelopes, Fubini, Baire property and category quotient results 11.12–11.17.
- Analytic regularity and perfect sets in 11.18–11.20 with every subpart.
- Exercises 11.4–11.8, remaining numbered displays and unnumbered constructions, and historical exposition.
-/
