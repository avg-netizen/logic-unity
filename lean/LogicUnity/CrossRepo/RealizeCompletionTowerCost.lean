import LogicUnity.CrossRepo.RealizeCompletionTowerTest
import LogicUnity.CrossRepo.RealizeCompletionSingle

/-!
# A single numerical target at every sufficiently high tower

The absolute minimum ranges over all roofs with the same earlier
coordinates. Once attained it stays feasible and optimal forever.
The original choice need not have any monotonicity property.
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


variable {r n : ℕ} (s : Step P k)

def Step.FloorAt (H : Leveled) (xs : List ℕ) (r : ℕ) : Prop :=
  s.Feasible H xs [r] ∧
  ∀ ys, Admitted P ys → (∀ i ≤ k+1, read ys i = read xs i) →
    ∀ t, s.Feasible H ys [t] → r ≤ t

theorem Step.attains_floor (H : Leveled) (u : (ask P k).length = 1) (a : Admitted P xs) :
    ∃ ys r, Admitted P ys ∧ (∀ i ≤ k+1, read ys i = read xs i) ∧ s.FloorAt H ys r := by
  classical
  have e : ∃ r, ∃ ys, Admitted P ys ∧ (∀ i ≤ k+1, read ys i = read xs i) ∧
      s.Feasible H ys [r] := ⟨_,xs,a,fun _ _ => rfl,s.cost_ok u H a⟩
  obtain ⟨ys,f,c,b⟩ := Nat.find_spec e
  exact ⟨ys,Nat.find e,f,c,b,fun zs g d _ v =>
    Nat.find_min' e ⟨zs,g,fun i l => (d i l).trans (c i l),v⟩⟩

variable {s}

theorem Step.FloorAt.higher (h : s.FloorAt H xs r) (a : Admitted P xs) (b : Admitted P ys)
    (e : ∀ i ≤ k+1, read ys i = read xs i) (d : read xs (k+2) < read ys (k+2)) :
    s.FloorAt H ys r :=
  ⟨s.retain_extension s List.prefix_rfl a b e d h.1,fun zs g j _ v =>
    h.2 zs g (fun i l => (j i l).trans (e i l)) _ v⟩

theorem Step.FloorAt.cost_eq (h : s.FloorAt H xs r) (a : Admitted P xs) :
    cost H P k xs = r := by
  have u : (ask P k).length = 1 := h.1.len.symm
  exact le_antisymm (one_le.mp (s.cheapest u a h.1))
    (h.2 xs a (fun _ _ => rfl) _ (s.cost_ok u H a))

theorem Step.FloorAt.at_tower (h : s.FloorAt H xs r) (a : Admitted P xs)
    (j : k+1 = P.length) (d : last xs < Force.start n) :
    s.FloorAt H (Force.input xs n) r := by
  apply h.higher a (Force.input_ok a d.le)
  · rw [j];exact Force.prior a n
  have t : k+2 = P.length+1 := by omega
  rw [t,RealizeAdmittedChart.read_last a,RealizeAdmittedChart.read_last (Force.input_ok a d.le),
    Force.input,RealizeTapePointwise.last_attach]
  exact d

theorem Step.FloorAt.min_iff (h : s.FloorAt H xs r) (a : Admitted P xs) :
    s.MinReply H xs (chosen H P k xs) ↔ chosen H P k xs = [r] := by
  have f := s.chosen_ok H a
  obtain ⟨i,e⟩ := List.length_eq_one_iff.mp (f.len.trans h.1.len.symm)
  rw [e] at f ⊢
  have l := h.2 _ a (fun _ _ => rfl) _ f
  constructor
  · exact fun q => (q.2 _ h.1 (one_le.mpr l)).symm
  intro g
  rw [g]
  refine ⟨h.1,?_⟩
  intro vs z m
  obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp (z.len.trans h.1.len.symm)
  rw [le_antisymm (one_le.mp m) (h.2 _ a (fun _ _ => rfl) _ z)]

theorem Step.FloorAt.forward_iff (h : s.FloorAt H xs r) (a : Admitted P xs)
    (j : k+1 = P.length) (z : read xs 0 = 0) (u : Force.Fixed P xs)
    (l : 0 < n) (d : last xs < Force.start n) :
    let ys := Force.chart (Force.input xs n) n
    let Q := Force.suffix P n
    forward H Q k ys ∈ front H (target Q k) ↔ chosen H P k (Force.input xs n) = [r] :=
  (s.tower_test H a z u l d.le).2.2.trans
    ((h.at_tower a j d).min_iff (Force.input_ok a d.le))

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.attains_floor
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.FloorAt.cost_eq
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.FloorAt.forward_iff
