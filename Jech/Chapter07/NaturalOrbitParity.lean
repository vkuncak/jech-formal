import Jech.Chapter07.NaturalDynamics

/-!
# Parity on infinite increasing orbits

## Giving coalescing orbits a common reference point

These are the numerical parity lemmas. The fixed-point theorem uses the
internal version of the representative and meeting construction.

The remaining case in Exercise 7.10 is a point whose forward orbit
increases forever. Two such orbits may merge, so their parity labels must
be coordinated. Say that two starting points are related when some
iterate of the first equals some iterate of the second. This is an
equivalence relation: after two meetings, advancing further brings all
three paths to a common point.

Choose the least natural starting point in each increasing-orbit class.
For a point $n$ and its representative $a$, find indices $i,j$ with
$F^i(n)=F^j(a)$, and label $n$ by the parity of $i+j$. The next point
$F(n)$ has the opposite label. These two classes therefore separate
every point of an infinite increasing orbit from its image.

<details class="proof" markdown="1">
<summary>Why the parity is well-defined and changes after one step</summary>

Suppose two meetings use indices $(i,j)$ and $(i',j')$. Advance the
first equality by $i'$ steps and the second by $i$ steps. Their left
sides agree. The representative's orbit strictly increases, so equal
terms on the right have equal indices. Hence $i'+j=i+j'$, which implies
that $i+j$ and $i'+j'$ have the same parity.

The original point and its image have the same equivalence class and
therefore the same least representative. If $(i,j)$ is a meeting for
the original point, applying $F$ shows that $(i,j+1)$ is a meeting for
the image. Its sum has the opposite parity. Independence from meeting
witnesses gives the assertion for the assigned labels.

Both the representative and the two meeting indices are obtained by
least-natural searches. This makes the construction canonical and
avoids a separate Choice assumption.

</details>
-/

namespace Jech.Chapter07

/-- **Source:** Jech, Chapter 7, orbit equivalence in the hint to Exercise 7.10, p.87.
**Definition:** Two natural starting points are related when finite forward iterates meet.
**Rationale:** Coalescing orbits must receive compatible parity labels.
**Formalization:** The relation is subsequently used as a predicate in internal Separation. -/
def NaturalOrbitsMeet (F : Nat → Nat) (n m : Nat) : Prop :=
  ∃ i j, naturalIterate F i n = naturalIterate F j m

/-- **Source:** Jech, Chapter 7, reflexivity of orbit equivalence, p.87.
**Statement:** Every orbit meets itself.
**Proof:** Use zero iterates on both sides.
**Formalization:** No orbit-infinitude assumption is required. -/
theorem NaturalOrbitsMeet.refl (F : Nat → Nat) (n : Nat) : NaturalOrbitsMeet F n n :=
  ⟨0,0,rfl⟩

/-- **Source:** Jech, Chapter 7, symmetry of orbit equivalence, p.87.
**Statement:** An orbit meeting can be read in the reverse direction.
**Proof:** Exchange the two iteration indices.
**Formalization:** This is a property of the actual equality of finite iterates. -/
theorem NaturalOrbitsMeet.symm {F : Nat → Nat} {n m : Nat} (h : NaturalOrbitsMeet F n m) :
    NaturalOrbitsMeet F m n := by
  obtain ⟨i,j,he⟩ := h
  exact ⟨j,i,he.symm⟩

/-- **Source:** Jech, Chapter 7, transitivity of orbit equivalence, p.87.
**Statement:** Two successive orbit meetings give a meeting between the outer starting points.
**Proof:** Advance the two equalities to a common further iterate and commute the finite iteration lengths.
**Formalization:** No inverses of the map and no injectivity assumption are used. -/
theorem NaturalOrbitsMeet.trans {F : Nat → Nat} {n m p : Nat}
    (h : NaturalOrbitsMeet F n m) (h' : NaturalOrbitsMeet F m p) : NaturalOrbitsMeet F n p := by
  obtain ⟨i,j,he⟩ := h
  obtain ⟨k,l,he'⟩ := h'
  refine ⟨k+i,j+l,?_⟩
  calc
    naturalIterate F (k+i) n = naturalIterate F k (naturalIterate F i n) := naturalIterate_add F k i n
    _ = naturalIterate F k (naturalIterate F j m) := congrArg (naturalIterate F k) he
    _ = naturalIterate F j (naturalIterate F k m) := by
      rw [← naturalIterate_add,← naturalIterate_add,Nat.add_comm k j]
    _ = naturalIterate F j (naturalIterate F l p) := congrArg (naturalIterate F j) he'
    _ = naturalIterate F (j+l) p := (naturalIterate_add F j l p).symm

/-- **Source:** Jech, Chapter 7, one-step orbit equivalence, p.87.
**Statement:** A point and its image have meeting orbits.
**Proof:** One iterate of the first is zero iterates of its image.
**Formalization:** This identifies the classes used by successive parity labels. -/
theorem NaturalOrbitsMeet.next (F : Nat → Nat) (n : Nat) : NaturalOrbitsMeet F n (F n) :=
  ⟨1,0,rfl⟩

/-- **Source:** Jech, Chapter 7, representatives in the infinite-run part of Exercise 7.10, p.87.
**Definition:** The representative is the least increasing-orbit point whose orbit meets the given orbit.
**Rationale:** Natural leastness coordinates labels without choosing arbitrary class representatives.
**Formalization:** Correctness is stated on the increasing-orbit domain; the least-search default is irrelevant elsewhere. -/
noncomputable def orbitRepresentative (F : Nat → Nat) (n : Nat) : Nat :=
  orbitLeastNatural (fun m => HasIncreasingOrbit F m ∧ NaturalOrbitsMeet F n m)

/-- **Source:** Jech, Chapter 7, canonical orbit representative, p.87.
**Statement:** The representative has an increasing orbit, meets the original orbit, and is least among all such points.
**Proof:** The original point witnesses that the least-search predicate is inhabited.
**Formalization:** This replaces the source's unspecified representative by a proved canonical one. -/
theorem orbitRepresentative_spec {F : Nat → Nat} {n : Nat} (h : HasIncreasingOrbit F n) :
    HasIncreasingOrbit F (orbitRepresentative F n) ∧
      NaturalOrbitsMeet F n (orbitRepresentative F n) ∧
      ∀ m, HasIncreasingOrbit F m → NaturalOrbitsMeet F n m → orbitRepresentative F n ≤ m := by
  have hh := orbitLeastNatural_spec (P := fun m => HasIncreasingOrbit F m ∧ NaturalOrbitsMeet F n m)
    ⟨n,h,NaturalOrbitsMeet.refl F n⟩
  exact ⟨hh.1.1,hh.1.2,fun m hm he => hh.2 m ⟨hm,he⟩⟩

/-- **Source:** Jech, Chapter 7, shared representatives for successive points, p.87.
**Statement:** An increasing-orbit point and its image have the same canonical representative.
**Proof:** Transitivity and symmetry identify the candidate classes; their least members bound one another.
**Formalization:** Equality is proved before comparing parity witnesses. -/
theorem orbitRepresentative_step {F : Nat → Nat} {n : Nat} (h : HasIncreasingOrbit F n) :
    orbitRepresentative F (F n) = orbitRepresentative F n := by
  have hn := orbitRepresentative_spec h
  have hs := orbitRepresentative_spec h.step
  apply Nat.le_antisymm
  · exact hs.2.2 _ hn.1 ((NaturalOrbitsMeet.next F n).symm.trans hn.2.1)
  · exact hn.2.2 _ hs.1 ((NaturalOrbitsMeet.next F n).trans hs.2.1)

/-- **Source:** Jech, Chapter 7, finite meeting indices in Exercise 7.10, p.87.
**Definition:** Choose the least first meeting index and then the least compatible second index.
**Rationale:** This gives a canonical pair of finite witnesses relative to the canonical representative.
**Formalization:** Two least-natural searches replace an arbitrary pair selection. -/
noncomputable def orbitMeeting (F : Nat → Nat) (n : Nat) : Nat × Nat :=
  let i := orbitLeastNatural (fun i => ∃ j, naturalIterate F i n = naturalIterate F j (orbitRepresentative F n))
  (i,orbitLeastNatural (fun j => naturalIterate F i n = naturalIterate F j (orbitRepresentative F n)))

/-- **Source:** Jech, Chapter 7, correctness of the chosen meeting, p.87.
**Statement:** The canonical meeting pair makes the two iterates equal.
**Proof:** The representative's class membership supplies the first search witness and its least result supplies the second.
**Formalization:** Both searches are used only on inhabited predicates. -/
theorem orbitMeeting_spec {F : Nat → Nat} {n : Nat} (h : HasIncreasingOrbit F n) :
    naturalIterate F (orbitMeeting F n).1 n =
      naturalIterate F (orbitMeeting F n).2 (orbitRepresentative F n) := by
  have hfirst := (orbitLeastNatural_spec
    (P := fun i => ∃ j, naturalIterate F i n = naturalIterate F j (orbitRepresentative F n))
    (orbitRepresentative_spec h).2.1).1
  exact (orbitLeastNatural_spec hfirst).1

/-- **Source:** Jech, Chapter 7, independence of the parity label from meeting witnesses, p.87.
**Statement:** Two meetings with the same increasing representative give iteration-index sums of the same parity.
**Proof:** Advance the equations by the opposite first indices, cancel the increasing representative's iteration, and compare sums modulo two.
**Formalization:** This justifies the label even when a pair of meeting indices is not unique. -/
theorem orbit_meeting_parity {F : Nat → Nat} {n r i j k l : Nat}
    (hr : HasIncreasingOrbit F r)
    (h : naturalIterate F i n = naturalIterate F j r)
    (h' : naturalIterate F k n = naturalIterate F l r) : (i+j)%2 = (k+l)%2 := by
  have he : naturalIterate F (k+j) r = naturalIterate F (i+l) r := by
    calc
      naturalIterate F (k+j) r = naturalIterate F k (naturalIterate F j r) := naturalIterate_add F k j r
      _ = naturalIterate F k (naturalIterate F i n) := congrArg (naturalIterate F k) h.symm
      _ = naturalIterate F i (naturalIterate F k n) := by
        rw [← naturalIterate_add,← naturalIterate_add,Nat.add_comm k i]
      _ = naturalIterate F i (naturalIterate F l r) := congrArg (naturalIterate F i) h'
      _ = naturalIterate F (i+l) r := (naturalIterate_add F i l r).symm
  have hi := hr.index_injective he
  omega

/-- **Source:** Jech, Chapter 7, the two infinite-run parity classes in Exercise 7.10, p.87.
**Definition:** The parity label is the sum of the two canonical meeting indices modulo two.
**Rationale:** Forward movement will switch the label while keeping the representative fixed.
**Formalization:** The value is a finite natural and will be used to separate internal natural subsets. -/
noncomputable def increasingOrbitParity (F : Nat → Nat) (n : Nat) : Nat :=
  ((orbitMeeting F n).1 + (orbitMeeting F n).2) % 2

/-- **Source:** Jech, Chapter 7, alternating parity on the infinite increasing-run set, p.87.
**Statement:** An increasing-orbit point and its image have different parity labels.
**Proof:** They share a representative, and advancing a meeting adds one to its second index; parity independence completes the comparison.
**Formalization:** This is the exact separation property later needed by the invariant-ultrafilter argument. -/
theorem increasingOrbitParity_step {F : Nat → Nat} {n : Nat} (h : HasIncreasingOrbit F n) :
    increasingOrbitParity F (F n) ≠ increasingOrbitParity F n := by
  let p := orbitMeeting F n
  let q := orbitMeeting F (F n)
  have hp : naturalIterate F p.1 n = naturalIterate F p.2 (orbitRepresentative F n) := orbitMeeting_spec h
  have hq : naturalIterate F q.1 (F n) = naturalIterate F q.2 (orbitRepresentative F n) := by
    have hh := orbitMeeting_spec h.step
    rwa [orbitRepresentative_step h] at hh
  have hs : naturalIterate F p.1 (F n) = naturalIterate F (p.2+1) (orbitRepresentative F n) := by
    rw [naturalIterate_step,naturalIterate,naturalIterate]
    exact congrArg F hp
  have hc := orbit_meeting_parity (orbitRepresentative_spec h).1 hq hs
  change (q.1+q.2)%2 ≠ (p.1+p.2)%2
  omega

end Jech.Chapter07
