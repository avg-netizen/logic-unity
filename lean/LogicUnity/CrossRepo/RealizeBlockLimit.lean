import LogicUnity.CrossRepo.RealizeElementaryLimit
import LogicUnity.CrossRepo.RealizeDyadicSlots
import LogicUnity.CrossRepo.AppMovingCapWF
import LogicUnity.CrossRepo.AppMovingOrdinalTransfer

/-!
# The actual self-application chain on all dyadic slots

Both the critical levels and the complete finite observer blocks carry
ordered colimits. Projecting a slot to its level commutes with transport.
Active capped states cover all slots except the first point in each block.
-/

namespace LogicUnity.CrossRepo.RealizeBlockLimit

open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppDyadicOutputBound
open AppMovingObserver AppMovingObserverBarrier AppMovingRawLift
open AppMovingCapDichotomy AppMovingCapFrontier AppFirstMovingCap
open AppMovingSameCapNumeric AppMovingSameCapSubsumes AppMovingOrdinalTransfer
open RealizeDyadicSlots RealizeOrderLimit
variable {H : Leveled}


noncomputable def caps (H : Leveled) (n : ℕ) : ℕ ↪o ℕ :=
  OrderEmbedding.ofStrictMono _ (action_mono H (tr H n))

noncomputable def bonds (H : Leveled) (n : ℕ) : ℕ ↪o ℕ :=
  OrderEmbedding.ofStrictMono _ (move_mono H (tr H n))

theorem caps_step (n k : ℕ) :
    caps H n k = AppMovingCapWF.step (canonicalAlgebra H) generator n k :=
  (canonical_read_action H _ k).symm

theorem many_caps (n k r : ℕ) : advance (caps H) n k (n+r) =
    (AppMovingCapWF.step (canonicalAlgebra H) generator n)^[r] k := by
  induction r with
  | zero => exact advance_before _ _ _ le_rfl
  | succ r ih =>
    rw [←Nat.add_assoc,advance_step _ _ _ (Nat.le_add_right _ _),ih,caps_step]
    clear ih
    induction r with
    | zero => rfl
    | succ r hy =>
      rw [Function.iterate_succ_apply' (n := r),show n+(r+1)=n+r+1 from rfl,
        AppMovingCapWF.step_intertwine,Function.iterate_succ_apply' (n := r+1)]
      exact congrArg _ hy

theorem caps_down (H : Leveled) : Down (caps H) = AppMovingCapWF.DLim (canonicalAlgebra H) generator := by
  funext q p
  apply propext
  constructor
  · rintro ⟨l,t⟩
    obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le l
    refine ⟨r,e,?_⟩
    rwa [e,many_caps] at t
  · rintro ⟨r,e,t⟩
    refine ⟨e ▸ Nat.le_add_right _ _,?_⟩
    rw [e,many_caps]
    exact t

theorem caps_wf (b : SameCapBlock H) : WellFoundedLT (Limit (caps H)) := by
  rw [wf_iff,caps_down,AppMovingCapWF.dlim_wf_iff_bands]
  exact AppMovingCapWF.rails_wf_iff_bands.mp (fun r => capLT_wf_of_sameCap r
    ((sameCap_wf_iff H (r+1)).mpr (b (r+1))))

theorem bonds_level (n x : ℕ) : level (bonds H n x) = caps H n (level x) :=
  level_mark _ _

theorem bonds_start (n k : ℕ) : bonds H n (start k) = start (caps H n k) :=
  move_start H _ _

theorem level_advance (x n r : ℕ) :
    level (advance (bonds H) n x (n+r)) = advance (caps H) n (level x) (n+r) := by
  induction r with
  | zero => rw [Nat.add_zero,advance_before _ _ _ le_rfl,advance_before _ _ _ le_rfl]
  | succ r ih =>
    rw [←Nat.add_assoc,advance_step _ _ _ (Nat.le_add_right _ _),bonds_level,ih,
      advance_step _ _ _ (Nat.le_add_right _ _)]

theorem start_advance (k n r : ℕ) :
    advance (bonds H) n (start k) (n+r) = start (advance (caps H) n k (n+r)) := by
  induction r with
  | zero => rw [Nat.add_zero,advance_before _ _ _ le_rfl,advance_before _ _ _ le_rfl]
  | succ r ih =>
    rw [←Nat.add_assoc,advance_step _ _ _ (Nat.le_add_right _ _),ih,bonds_start,
      advance_step _ _ _ (Nat.le_add_right _ _)]

noncomputable def slot (s : State H) := mark s.localCap.top (read s.localCap.word)

theorem slot_eq (s : State H) : slot s = start s.localCap.top + depth s.localCap := rfl
theorem slot_level (s : State H) : level (slot s) = s.localCap.top := level_mark _ _

theorem slot_next (s : State H) : slot s.next = bonds H s.stage (slot s) := by
  change mark _ _ = move H (tr H s.stage) (mark _ _)
  rw [move_mark,mark_eq]
  exact ⟨top_next _,by rw [top_next]; exact canonical_eval_app H _ _ _⟩

theorem slot_future (s : State H) (r : ℕ) :
    slot (s.future r) = advance (bonds H) s.stage (slot s) (s.stage+r) := by
  induction r with
  | zero => exact (advance_before _ _ _ le_rfl).symm
  | succ r ih =>
    rw [State.future,slot_next,State.future_stage,ih,←Nat.add_assoc,
      advance_step _ _ _ (Nat.le_add_right _ _)]

theorem slot_exists (H : Leveled) (n x : ℕ) (h : start (level x) < x) :
    ∃ s : State H, s.stage = n ∧ slot s = x := by
  let k := level x
  let a := (n,k,x-start k)
  have l : 0 < a.2.2 := Nat.sub_pos_of_lt h
  have u : a.2.2 < 2^a.2.1 := by
    have g := ((level_iff x k).mp rfl).2
    change x-start k < 2^k
    unfold start at *
    rw [pow_succ] at g
    omega
  let s := ofKey (H := H) a l u
  have e := key_ofKey (H := H) a l u
  have j : s.localCap.top = k := congrArg (fun t => t.2.1) e
  have z : depth s.localCap = x-start k := congrArg (fun t => t.2.2) e
  exact ⟨s,rfl,by rw [slot_eq,j,z]; exact Nat.add_sub_of_le h.le⟩

end LogicUnity.CrossRepo.RealizeBlockLimit

#print axioms LogicUnity.CrossRepo.RealizeBlockLimit.caps_wf
#print axioms LogicUnity.CrossRepo.RealizeBlockLimit.level_advance
#print axioms LogicUnity.CrossRepo.RealizeBlockLimit.start_advance
#print axioms LogicUnity.CrossRepo.RealizeBlockLimit.slot_future
#print axioms LogicUnity.CrossRepo.RealizeBlockLimit.slot_exists
