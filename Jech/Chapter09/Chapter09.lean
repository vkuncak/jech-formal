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
# Chapter 9: Erdos–Rado and finite partition relations

The full finite-arity Erdos–Rado theorem is proved using actual reflection closures, reflected endpoint graphs, the lifting argument, and finite binary-power induction. Exercise 9.2, the exact continuum threshold for the uncountable pair relation, one-point/cofinality boundaries, and all higher finite-arity consequences of weak compactness are included. The full Dushnik–Miller theorem and both directions of the weak-compactness/tree-property equivalence remain included. All selection and cardinal-normalization hypotheses remain explicit.

## Remaining scope

- Suslin-line normalization and the Suslin line/tree equivalence, the actual Aronszajn construction, and all associated source constructions.
- Exercise 9.8 with every subpart and exact strict-upper-bound requirements.
- Final comparison of every numbered display and unnumbered assertion, and remaining historical exposition.
-/
