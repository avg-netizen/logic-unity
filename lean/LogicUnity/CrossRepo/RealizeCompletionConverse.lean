import LogicUnity.CrossRepo.RealizeCompletionReword

/-!
# When a nonminimal input is indispensable

An input occurs as the projection of a minimal completion exactly
when it has a reply vector escaping every strictly smaller input.
The test for the reverse direction can be restricted to old minima.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open JointPinsRoom.Full.Critical (deck extend read_load loaded extend_strict)
open RoadmapFront (MinimalChart front exact_front)

variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable (s : Step P k) {us vs : List ℕ}

theorem below_admitted (a : Admitted P xs) (b : Admitted P ys) (le : ys ⊑ xs) :
    ys ∈ pool P (last xs) := by
  refine in_pool.mpr ⟨b,?_⟩
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
  have t := hi.trans_eq le.length_eq
  have h := (pointwise_iff le.length_eq).mp le _ hi
  rw [read_pos hi,read_pos t] at h
  exact h.trans (le_last a (List.getElem_mem _))

theorem front_below (H : Leveled) (a : Admitted P xs) :
    ∃ ys ∈ front H P, ys ⊑ xs := by
  let ys := shrink (pool P (last xs)) xs
  obtain ⟨b,le,m⟩ := shrink_spec (pool_iff.mpr ⟨a,le_rfl⟩)
    (fun _ h => (in_pool.mp h).1.length.trans a.length.symm)
  refine ⟨ys,(exact_front H).mpr ⟨(in_pool.mp b).1,?_⟩,le⟩
  intro zs z d
  exact m zs (below_admitted a z (transitive d le)) d

def Step.Escapes (H : Leveled) (xs us : List ℕ) :=
  s.Feasible H xs us ∧ ∀ ys, Admitted P ys → ys ⊑ xs → ys ≠ xs →
    ∀ vs, s.Feasible H ys vs → ¬ vs ⊑ us

def Seen (H : Leveled) (P : Pat) (k : ℕ) (xs : List ℕ) :=
  ∃ ys ∈ front H (target P k), project P k ys = xs

def Descends (H : Leveled) (P : Pat) (k : ℕ) :=
  ∀ ys ∈ front H (target P k), project P k ys ∈ front H P

theorem Step.escape_of_minimal (m : ys ∈ front H (target P k)) :
    s.Escapes H (project P k ys) (replies P k ys) := by
  have a := (exact_front H).mp m
  refine ⟨s.observed H a.1,?_⟩
  intro zs b le ne vs f d
  have z := s.lift b f
  have lt : splice P k zs vs ⊑ ys := by
    rw [s.compare z.length a.1.length,s.project_splice b.length,s.replies_splice _ f.len]
    exact ⟨le,d⟩
  exact ne ((s.project_splice b.length vs).symm.trans (congrArg (project P k) (a.2 _ z lt)))

theorem Step.seen_iff (H : Leveled) :
    Seen H P k xs ↔ Admitted P xs ∧ ∃ us, s.Escapes H xs us := by
  constructor
  · rintro ⟨ys,m,rfl⟩
    exact ⟨s.projected H ((exact_front H).mp m).1,_,s.escape_of_minimal m⟩
  · rintro ⟨a,us,f⟩
    have b := s.lift a f.1
    obtain ⟨zs,m,le⟩ := front_below H b
    have z := ((exact_front H).mp m).1
    obtain ⟨h,g⟩ := (s.compare z.length b.length).mp le
    rw [s.project_splice a.length] at h
    rw [s.replies_splice _ f.1.len] at g
    exact ⟨zs,m,Classical.byContradiction fun ne =>
      f.2 _ (s.projected H z) h ne _ (s.observed H z) g⟩

theorem Step.descends_iff (H : Leveled) :
    Descends H P k ↔
      ∀ xs, Admitted P xs → ∀ us, s.Feasible H xs us →
        ∃ ys ∈ front H P, ys ⊑ xs ∧ ∃ vs, s.Feasible H ys vs ∧ vs ⊑ us := by
  constructor
  · intro d xs a us f
    have b := s.lift a f
    obtain ⟨zs,m,le⟩ := front_below H b
    have z := ((exact_front H).mp m).1
    obtain ⟨h,g⟩ := (s.compare z.length b.length).mp le
    rw [s.project_splice a.length] at h
    rw [s.replies_splice _ f.len] at g
    exact ⟨_,d _ m,h,_,s.observed H z,g⟩
  · intro t zs m
    have a := ((exact_front H).mp m).1
    have e := s.escape_of_minimal m
    obtain ⟨ys,f,d,vs,g,u⟩ := t _ (s.projected H a) _ e.1
    have eq : ys = project P k zs :=
      Classical.byContradiction fun ne => e.2 _ ((exact_front H).mp f).1 d ne _ g u
    rwa [←eq]

include s in
theorem Step.antichain_iff (H : Leveled) :
    Descends H P k ↔ ∀ xs ys, Seen H P k xs → Seen H P k ys → xs ⊑ ys → xs = ys := by
  constructor
  · rintro d _ _ ⟨x,a,rfl⟩ ⟨y,b,rfl⟩ le
    exact ((exact_front H).mp (d _ b)).2 _ ((exact_front H).mp (d _ a)).1 le
  · intro h ys m
    have a := s.projected H ((exact_front H).mp m).1
    obtain ⟨zs,z,le⟩ := front_below H a
    have e := h _ _ (s.front_onto z) ⟨ys,m,rfl⟩ le
    rwa [←e]

def reverseCheck (H : Leveled) (P : Pat) (k : ℕ) :=
  (front H (target P k)).all fun ys => decide (project P k ys ∈ front H P)

theorem reverseCheck_iff :
    reverseCheck H P k = true ↔ Descends H P k := by
  simp only [reverseCheck,List.all_eq_true,decide_eq_true_eq,Descends]

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.seen_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.descends_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.antichain_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.reverseCheck_iff
