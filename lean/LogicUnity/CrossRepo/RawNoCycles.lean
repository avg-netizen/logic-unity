import LogicUnity.CrossRepo.RawProtectedBoundary

/-! Any infinite valid raw branch escapes every finite
length bound. Otherwise choose the smallest length
revisited arbitrarily late. Its strict prefix stabilizes
and its last row would have an infinitely descending
normalized boundary budget. This excludes literal cycles
without a finite-cap or large-cardinal assumption. -/
namespace LogicUnity.CrossRepo.RawNoCycles

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawCallOrder RawMacroLeaves RawLiteralReach
open LogicUnity.CrossRepo.RawBLPWellFormed RawPersistentPrefix RawBoundaryCore RawBoundaryCompletion
open LogicUnity.CrossRepo.RawProtectedBoundary RawInfiniteDichotomy RawAncestrySignatures

private def Low (w : ℕ→Pat) (b : ℕ) : Prop :=
  ∀ N,∃ n,N≤n ∧ (w n).length≤b

theorem weak_across (w : ℕ→Pat) {j i m : ℕ} (le : i≤m)
    (valid : ∀ n,Valid (w n)) (step : ∀ n,StepR rawStep (w (n+1)) (w n))
    (room : ∀ n,i≤n→j<(w n).length)
    (same : ∀ n,i≤n→(w n).take j=(w i).take j) :
    Weak (atBudget (w m) j) (atBudget (w i) j) := by
  induction m,le using Nat.le_induction with
  | base => exact .inl rfl
  | succ n en ih =>
    have eq := (same n en).trans (same (n+1) (en.trans (Nat.le_succ _))).symm
    have h := (boundary_budget (valid n) (room n en)
      (room (n+1) (en.trans (Nat.le_succ _))) eq (step n)).1
    exact h.trans ih

theorem every_infinite_path_grows (w : ℕ→Pat) (valid : ∀ n,Valid (w n))
    (step : ∀ n,StepR rawStep (w (n+1)) (w n)) :
    Grows w := by
  classical
  by_contra doesNot
  have low : ∃ b,Low w b := by
    unfold Grows at doesNot
    push Not at doesNot
    exact doesNot
  let b := Nat.find low
  have many : Low w b := Nat.find_spec low
  have ge : 2≤b := by
    obtain ⟨n,_,q⟩ := many 0
    exact (valid n).base_len.trans q
  let j := b-1
  have succ : j+1=b := by dsimp [j]; omega
  have noEarlier : ¬Low w j := by
    intro h
    have first := Nat.find_min' low h
    change b≤j at first
    omega
  unfold Low at noEarlier
  push Not at noEarlier
  obtain ⟨N,room⟩ := noEarlier
  obtain ⟨T,constant⟩ := eventual_take w valid step j ⟨N,room⟩
  let fence := max N T
  have wide (n : ℕ) (h : fence≤n) : j<(w n).length := room n ((le_max_left ..).trans h)
  have material (n m : ℕ) (en : fence≤n) (em : fence≤m) :
      (w n).take j=(w m).take j :=
    (constant n ((le_max_right ..).trans en)).trans (constant m ((le_max_right ..).trans em)).symm
  choose visit future short using many
  let ix : ℕ→ℕ := Nat.rec (visit fence) (fun _ prev=>visit (prev+1))
  have growsIndex (n : ℕ) : ix n+1 ≤ ix (n+1) := future (ix n+1)
  have stays (k : ℕ) : fence ≤ ix k := by
    induction k with
    | zero => exact future fence
    | succ n ih => exact (ih.trans (Nat.le_succ _)).trans (growsIndex n)
  have size (k : ℕ) : (w (ix k)).length=j+1 := by
    have L := wide (ix k) (stays k)
    have U : (w (ix k)).length≤b := by
      cases k with
      | zero => exact short fence
      | succ n => exact short (ix n+1)
    omega
  let z (k : ℕ) := atBudget (w (ix k)) j
  have descent (k : ℕ) : Less (z (k+1)) (z k) := by
    have en := stays k
    have next : fence ≤ ix k+1 := en.trans (Nat.le_succ _)
    have one := boundary_budget (valid (ix k)) (wide _ en) (wide _ next)
      (material _ _ en next) (step (ix k))
    have later := weak_across w (j:=j) (growsIndex k) valid step
      (fun _ t=>wide _ (next.trans t)) (fun _ t=>material _ _ (next.trans t) next)
    exact later.strict (one.2 (size k))
  exact (not_acc_iff_exists_descending_chain.mpr ⟨z,rfl,descent⟩) (less_wf.apply (z 0))

def BelowLength (b : ℕ) (Q P : Pat) : Prop :=
  StepR rawStep Q P ∧ Q.length≤b ∧ P.length≤b

private theorem widen {a b : ℕ} (h : a≤b) {P Q : Pat} (e : BelowLength a Q P) :
    BelowLength b Q P := ⟨e.1,e.2.1.trans h,e.2.2.trans h⟩

private theorem length_step {P Q : Pat} (e : StepR rawStep Q P) : ∃ b,BelowLength b Q P :=
  ⟨max Q.length P.length,e,le_max_left ..,le_max_right ..⟩

theorem finite_length_route {P Q : Pat} (go : TransGen (StepR rawStep) Q P) :
    ∃ b,TransGen (BelowLength b) Q P := by
  induction go with
  | single h =>
    obtain ⟨b,e⟩ := length_step h
    exact ⟨b,.single e⟩
  | tail _ h ih =>
    obtain ⟨b,old⟩ := ih
    obtain ⟨a,new⟩ := length_step h
    exact ⟨max a b,(old.mono (fun _ _=>widen (le_max_right a b))).tail
      (widen (le_max_left a b) new)⟩

private theorem acc_acyclic {α : Type*} {R : α→α→Prop} {p : α} (h : Acc R p) :
    ¬R p p := by
  induction h with
  | intro p _ use => exact fun bad=>use p bad bad

theorem no_valid_cycle {P : Pat} (v : Valid P) : ¬TransGen (StepR rawStep) P P := by
  intro loop
  obtain ⟨b,finite⟩ := finite_length_route loop
  have obstruction : ¬Acc (BelowLength b) P := fun yes=>acc_acyclic yes.transGen finite
  obtain ⟨w,start,step⟩ := not_acc_iff_exists_descending_chain.mp obstruction
  have every (n : ℕ) : Valid (w n) := by
    induction n with
    | zero => exact start.symm ▸ v
    | succ n ih =>
      obtain ⟨i,go⟩ := (step n).1
      exact raw_call_valid ih go
  obtain ⟨n,large⟩ := every_infinite_path_grows w every (fun k=>(step k).1) b
  exact Nat.not_lt_of_ge (step n).2.2 (large n le_rfl)

theorem no_cycles_from_valid {P : Pat} (v : Valid P) : ¬CycleFrom P := by
  rintro ⟨Q,path,loop⟩
  have transfer {P Q : Pat} (go : Reaches P Q) : Valid P→Valid Q := by
    induction go with
    | refl => exact id
    | tail _ step ih =>
      obtain ⟨i,h⟩ := step
      exact fun well=>ih (raw_call_valid well h)
  exact no_valid_cycle (transfer path v) loop

theorem ranked_iff_no_growing_spine {P : Pat} (v : Valid P) :
    Ranked P ↔ ¬ConstrainedSpineFrom P := by
  rw [ranked_iff_no_obstruction v]
  constructor
  · rintro ⟨_,notSpine⟩ ⟨w,s,start,grow,step,rows,steady,_⟩
    exact notSpine ⟨w,s,start,grow,step,rows,steady⟩
  · exact fun no=>⟨no_cycles_from_valid v,fun s=>no (constrain_spine v s)⟩

end LogicUnity.CrossRepo.RawNoCycles

#print axioms LogicUnity.CrossRepo.RawNoCycles.every_infinite_path_grows
#print axioms LogicUnity.CrossRepo.RawNoCycles.no_valid_cycle
#print axioms LogicUnity.CrossRepo.RawNoCycles.ranked_iff_no_growing_spine
