import LogicUnity.CrossRepo.RealizeCompletionTowerCost

/-!
# Reverse projection above a fixed prefix

On a pointwise-minimal chart with all earlier entries fixed,
every admitted chart keeping these entries is above it. Reverse
projection over that prefix is equivalent to domination of each
feasible reply by one at the minimal chart. All arities are allowed.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}

open RealizeAdmittedChart (read_last)
open RealizeTapePointwise (read_lt read_prefix read_attach read_end last_attach take_admitted)

variable {us vs : List ℕ} {p q : ℕ}

theorem same_earlier (u : Force.Fixed P xs)
    (b : Admitted P ys) (le : ys ⊑ xs) :
    ∀ i ≤ P.length, read ys i = read xs i :=
  u ys b (fun i h => (pointwise_iff le.length_eq).mp le i (by rw [b.length];omega))

theorem min_earlier (m : MinimalChart P xs) (b : Admitted P ys)
    (h : ∀ i ≤ P.length, read ys i = read xs i) : xs ⊑ ys := by
  have l := m.1.length
  have d := l.trans b.length.symm
  rcases le_total (read xs (P.length+1)) (read ys (P.length+1)) with e|e
  · apply (pointwise_iff d).mpr
    intro i t
    rcases (show i ≤ P.length+1 by omega).eq_or_lt with rfl|v
    · exact e
    exact (h i (Nat.le_of_lt_succ v)).ge
  have j := m.2 _ b ((pointwise_iff d.symm).mpr (by
    intro i t
    rw [b.length] at t
    rcases (show i ≤ P.length+1 by omega).eq_or_lt with rfl|v
    · exact e
    exact (h i (Nat.le_of_lt_succ v)).le))
  rw [j]
  exact reflexive _

def Stays (H : Leveled) (P : Pat) (k : ℕ) (xs : List ℕ) : Prop :=
  ∀ zs ∈ front H (target P k),
    (∀ i ≤ P.length, read (project P k zs) i = read xs i) →
    project P k zs ∈ front H P

theorem Descends.stays (h : Descends H P k) (xs : List ℕ) : Stays H P k xs :=
  fun _ m _ => h _ m

variable (s : Step P k) (m : MinimalChart P xs) (u : Force.Fixed P xs)

include m u in
theorem Step.stays_iff (H : Leveled) :
    Stays H P k xs ↔
      ∀ ys, Admitted P ys → (∀ i ≤ P.length, read ys i = read xs i) →
        ∀ us, s.Feasible H ys us → ∃ vs, s.Feasible H xs vs ∧ vs ⊑ us := by
  constructor
  · intro d ys b h us r
    have a := s.lift b r
    obtain ⟨zs,z,v⟩ := front_below H a
    have w := ((exact_front H).mp z).1
    obtain ⟨l,t⟩ := (s.compare w.length a.length).mp v
    rw [s.project_splice b.length] at l
    rw [s.replies_splice _ r.len] at t
    have p := s.projected H w
    have e := same_earlier (Force.fixed_transfer u h) p l
    have g (i) (j : i ≤ P.length) := (e i j).trans (h i j)
    have x := ((exact_front H).mp (d _ z g)).2 _ m.1 (min_earlier m p g)
    refine ⟨_,?_,t⟩
    rw [x]
    exact s.observed H w
  intro d zs z h
  have w := ((exact_front H).mp z).1
  have p := s.projected H w
  have e := s.escape_of_minimal z
  obtain ⟨vs,r,l⟩ := d _ p h _ e.1
  have q : xs = project P k zs :=
    Classical.byContradiction fun ne => e.2 _ m.1 (min_earlier m p h) ne vs r l
  rw [←q]
  exact (exact_front H).mpr m

include s m u in
theorem Step.stays_one (H : Leveled) (j : k+1 = P.length) (l : (ask P k).length = 1) :
    Stays H P k xs ↔ s.FloorAt H xs (cost H P k xs) := by
  rw [s.stays_iff m u H]
  constructor
  · intro d
    refine ⟨s.cost_ok l H m.1,fun ys b e t f => ?_⟩
    rw [j] at e
    obtain ⟨_,r,g⟩ := d _ b e _ f
    exact one_le.mp (transitive (s.cheapest l m.1 r) g)
  intro d ys b e us r
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (r.len.trans l)
  rw [←j] at e
  exact ⟨_,d.1,one_le.mpr (d.2 _ b e x r)⟩

include s m u in
theorem Step.both_one (H : Leveled) (j : k+1 = P.length) (l : (ask P k).length = 1) :
    forward H P k xs ∈ front H (target P k) ∧ Stays H P k xs ↔
      ∃ r, chosen H P k xs = [r] ∧ s.FloorAt H xs r := by
  rw [s.preserves_one l ((exact_front H).mpr m),s.stays_one m u H j l]
  exact ⟨fun ⟨c,t⟩ => ⟨_,c,t⟩,fun ⟨r,c,t⟩ => by rw [t.cost_eq m.1];exact ⟨c,t⟩⟩

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.stays_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.stays_one
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.both_one
