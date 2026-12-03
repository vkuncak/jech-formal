import Jech.Chapter06.TransitiveClosure
import Jech.Chapter06.Regularity
import Jech.Chapter06.OrdinalDescriptions
import Jech.Chapter06.CumulativeHierarchy
import Jech.Chapter06.Rank
import Jech.Chapter06.ScottCollection
import Jech.Chapter06.MembershipRecursion
import Jech.Chapter06.HereditaryClasses
import Jech.Chapter06.ClassIsomorphisms
import Jech.Chapter06.ClassWellFounded
import Jech.Chapter06.ClassRecursion
import Jech.Chapter06.ClassRanks
import Jech.Chapter06.Collapse
import Jech.Chapter06.RankOperations
import Jech.Chapter06.HierarchyNumbers
import Jech.Chapter06.HierarchyCardinals
import Jech.Chapter06.InaccessibleHierarchy
import Jech.Chapter06.FoundationalDiscussion

/-!
# Chapter 6: the axiom of Regularity

All fifteen numbered items 6.1–6.15, all fourteen equations (6.1)–(6.14),
and all six exercises are checked, including both corrected parts of 6.6.
The development constructs transitive closure, the cumulative hierarchy,
ranks, Scott representatives, Collection, membership and class recursion,
and Mostowski collapse. It also proves the operation-rank bounds, locates
the constructed number systems in the hierarchy, and calculates the
requested hierarchy cardinalities, including inaccessible stages.
Class predicates are semantic parameters; bounded histories and graphs
are internal sets. The BG and historical discussion makes its unformalized
metatheoretic context explicit. The inventory records the correction to 6.6.
-/
