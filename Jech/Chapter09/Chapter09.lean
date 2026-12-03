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

/-!
# Chapter 9: Dushnik–Miller and foundations of the tree property

Theorem 9.7 (Dushnik–Miller) is now proved for every infinite cardinal under the explicit Choice hypothesis, including the actual singular-cardinal block construction and gluing. A precise tree-property interface and its exact tree-carrier size, cofinal-chain and full-branch bridges are included for the forthcoming weak-compactness equivalence. Earlier partition exercises, specialization, delta, almost disjoint and Kurepa results remain included.

## Remaining scope

- Remaining partition results, including Erdos–Rado with all source hypotheses.
- Suslin-line normalization and tree equivalence, Suslin/Aronszajn existence and the two directions of the weak-compactness/tree-property equivalence.
- Exercises 9.2 and 9.8 with every subpart.
- Remaining source constructions and historical exposition.
-/
