import Jech.Chapter09.FiniteSubsets
import Jech.Chapter09.PartitionRelations
import Jech.Chapter09.ColoringPartitions
import Jech.Chapter09.Ramsey
import Jech.Chapter09.OrderRamsey
import Jech.Chapter09.PairFibres
import Jech.Chapter09.UltrafilterColorings
import Jech.Chapter09.RamseySparse
import Jech.Chapter09.RamseyDiagonal
import Jech.Chapter09.RamseyUltrafilters
import Jech.Chapter09.BinaryColorings
import Jech.Chapter09.BinaryLexBounds
import Jech.Chapter09.SierpinskiPartition
import Jech.Chapter09.PartitionCardinals
import Jech.Chapter09.WeakCompactInaccessible
import Jech.Chapter09.Trees
import Jech.Chapter09.FiniteArityColoring
import Jech.Chapter09.TreeBranches
import Jech.Chapter09.TreeKonig
import Jech.Chapter09.SpecialTrees
import Jech.Chapter09.NormalTreeBranches
import Jech.Chapter09.TreeHistories
import Jech.Chapter09.NormalTreeRepresentation
import Jech.Chapter09.RationalTreeSequences
import Jech.Chapter09.RationalSequenceUnions
import Jech.Chapter09.RationalLimitBranches
import Jech.Chapter09.RationalLevelSelections
import Jech.Chapter09.RationalLimitSelections
import Jech.Chapter09.Aronszajn
import Jech.Chapter09.AronszajnRealLabels
import Jech.Chapter09.AlmostDisjoint
import Jech.Chapter09.BinaryPrefixFamilies
import Jech.Chapter09.AlmostDisjointFunctions
import Jech.Chapter09.DiagonalFamilies
import Jech.Chapter09.StationaryAlmostDisjoint
import Jech.Chapter09.KurepaFunctions
import Jech.Chapter09.OrdinalPrefixTrees
import Jech.Chapter09.KurepaTraceTrees
import Jech.Chapter09.KurepaTraceFamilies
import Jech.Chapter09.DeltaSystems
import Jech.Chapter09.DeltaBounds
import Jech.Chapter09.DeltaClosure
import Jech.Chapter09.DeltaStationary
import Jech.Chapter09.GeneralizedDeltaLemma
import Jech.Chapter09.FiniteDeltaLemma
import Jech.Chapter09.SpecializingTrees
import Jech.Chapter09.FiniteSequenceChanges
import Jech.Chapter09.InfiniteConfigurations
import Jech.Chapter09.InfiniteArityColoring
import Jech.Chapter09.PairCliques
import Jech.Chapter09.OrdinalPairTargets
import Jech.Chapter09.OmegaOnePairs
import Jech.Chapter09.ArityMonotonicity
import Jech.Chapter09.LargeForwardNeighbours
import Jech.Chapter09.RegularPairAvoidance
import Jech.Chapter09.SingularRegularScales
import Jech.Chapter09.PairColorTransport
import Jech.Chapter09.SmallSetRemoval
import Jech.Chapter09.SingularPairBlocks
import Jech.Chapter09.SeparatedCofinalIndices
import Jech.Chapter09.SingularPairGluing
import Jech.Chapter09.DushnikMiller
import Jech.Chapter09.TreeProperty
import Jech.Chapter09.OrdinalSequenceTrees
import Jech.Chapter09.RegularTreeBounds
import Jech.Chapter09.ColoringTreeStep
import Jech.Chapter09.ColoringTrees
import Jech.Chapter09.ColoringTreeBranches
import Jech.Chapter09.TreePropertyPartition
import Jech.Chapter09.OrdinalLexicographic
import Jech.Chapter09.TreeLexicographic
import Jech.Chapter09.OrderAgreementColoring
import Jech.Chapter09.LargeTreeCones
import Jech.Chapter09.WeakCompactTrees
import Jech.Chapter09.LocalTreeBounds
import Jech.Chapter09.LocallyBoundedColorings
import Jech.Chapter09.ConfigurationProfiles
import Jech.Chapter09.FiniteConfigurationEnds
import Jech.Chapter09.FiniteProfileReduction
import Jech.Chapter09.FiniteArityWeakCompact
import Jech.Chapter09.PointColorings
import Jech.Chapter09.PointPartitionBounds
import Jech.Chapter09.IncreasingSetClosure
import Jech.Chapter09.ReflectionPatterns
import Jech.Chapter09.ReflectionClosure
import Jech.Chapter09.ReflectedSequences
import Jech.Chapter09.ErdosRadoLifting
import Jech.Chapter09.ErdosRado

/-!
# Chapter 9: The actual Aronszajn construction

The actual rational-sequence recursion constructs an Aronszajn tree and proves full Theorem 9.16, including exact strict-supremum gap and maximal-prefix-branch conditions (9.10)–(9.11). Exercise 9.8 constructs an explicit strictly order-preserving real-valued graph on that same tree. All exercises now have their full statement and checked subparts represented. The earlier Dushnik–Miller, Erdos–Rado and weak-compactness results remain included. The Suslin line/tree equivalence and its source convention normalization, and the separate rational-valued special-Aronszajn refinement, remain explicit obligations.

## Remaining scope

- Theorems 9.13–9.14: Suslin-line normalization and the Suslin line/tree equivalence, with the Chapter 4 source convention normalized explicitly.
- The separately stated rational-valued special-Aronszajn refinement; the actual real-valued Exercise 9.8 map is already proved.
- Final comparison of all displays and unnumbered assertions, and remaining historical exposition.
-/
