import LogicUnity.CrossRepo.RealizeBlockLimit

/-!
# The exact well-order target test for the self-application chain

The complete increasing action on dyadic slots includes both the cap
and depth tests. A well-founded target gives an ordinal realization
directly. Conversely, use the cap colimit first, then rank the positive
depth states, leaving zero to the first slot of a block.
-/

namespace LogicUnity.CrossRepo.RealizeBlockLimit

open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppDyadicOutputBound
open AppMovingObserver AppMovingObserverBarrier AppMovingRawLift
open AppMovingCapDichotomy AppMovingCapFrontier AppFirstMovingCap
open AppMovingSameCapNumeric AppMovingSameCapSubsumes AppMovingOrdinalTransfer
open RealizeDyadicSlots RealizeOrderLimit
variable {H : Leveled}


noncomputable def realization (h : WellFoundedLT (Limit (bonds H))) :
    OrdinalDepthRealization H ℕ (Limit (bonds H)) where
  T i := bonds H i
  ρ := slot
  ρ_next := slot_next
  ρ_local s t _ e l := by rw [slot_eq,slot_eq,e]; exact Nat.add_lt_add_left l _
  π := leg (bonds H)
  π_mono := leg_mono _
  π_glue := compatible _

def Positive (x : ℕ) := start (level x) < x

noncomputable def state (H : Leveled) (n x : ℕ) (h : Positive x) :=
  (slot_exists H n x h).choose

theorem state_stage (n x : ℕ) (h : Positive x) : (state H n x h).stage = n :=
  (slot_exists H n x h).choose_spec.1

theorem state_slot (n x : ℕ) (h : Positive x) : slot (state H n x h) = x :=
  (slot_exists H n x h).choose_spec.2

theorem equal_cap {n x y r : ℕ} (l : x < advance (bonds H) n y (n+r))
    (e : level x = level (advance (bonds H) n y (n+r))) : Positive y := by
  by_contra b
  have z := le_antisymm (not_lt.mp b) (((level_iff y _).mp rfl).1)
  have t : advance (bonds H) n y (n+r) = start (level x) := by
    rw [e,level_advance,←start_advance,←z]
  exact l.not_ge (t.le.trans (((level_iff x _).mp rfl).1))

theorem positive_drop {n x y r : ℕ} (l : x < advance (bonds H) n y (n+r))
    (e : level x = level (advance (bonds H) n y (n+r))) (hx : Positive x) (hy : Positive y) :
    SameCapLess (state H (n+r) x hx) (state H n y hy) := by
  let q := state H (n+r) x hx
  let p := state H n y hy
  have a : p.stage = n := state_stage _ _ _
  have z : slot (p.future r) = advance (bonds H) n y (n+r) := by
    rw [slot_future,a,show slot p = y from state_slot _ _ _]
  have u : slot q = x := state_slot _ _ _
  have t : q.localCap.top = (p.future r).localCap.top := by
    rw [←slot_level,←slot_level,u,z,e]
  refine ⟨r,by rw [State.future_stage,state_stage,state_stage],t,?_⟩
  rw [←z,←u,slot_eq,slot_eq,t] at l
  exact Nat.lt_of_add_lt_add_left l

noncomputable def weight (b : SameCapBlock H) (n x : ℕ) : Ordinal.{0} := by
  classical
  exact if h : Positive x then Order.succ
    ((realization_of_wf (wf_of_block b)).chart (state H n x h)) else 0

theorem weight_drop (b : SameCapBlock H) {n x y r : ℕ}
    (l : x < advance (bonds H) n y (n+r))
    (e : level x = level (advance (bonds H) n y (n+r))) :
    weight b (n+r) x < weight b n y := by
  have hy := equal_cap l e
  unfold weight
  rw [dif_pos hy]
  split
  · rename_i hx
    exact Order.succ_lt_succ ((realization_of_wf (wf_of_block b)).chart_lt
      (positive_drop l e hx hy))
  · exact lt_of_le_of_lt bot_le (Order.lt_succ _)

noncomputable def score (b : SameCapBlock H) (p : ℕ × ℕ) :
    Limit (caps H) ×ₗ Ordinal.{0} :=
  toLex (leg (caps H) p.1 (level p.2),weight b p.1 p.2)

theorem score_drop (b : SameCapBlock H) {q p : ℕ × ℕ}
    (h : Down (bonds H) q p) : score b q < score b p := by
  rcases p with ⟨n,y⟩
  rcases q with ⟨j,x⟩
  change n ≤ j ∧ x < advance (bonds H) n y j at h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h.1
  have l := h.2
  have m : level x ≤ level (advance (bonds H) n y (n+r)) := by
    by_contra! bad
    have u := ((level_iff _ _).mp (rfl : level (advance (bonds H) n y (n+r)) = _)).2
    exact (l.trans u).not_ge ((start_mono.monotone bad).trans ((level_iff x _).mp rfl).1)
  apply Prod.Lex.toLex_lt_toLex.mpr
  change leg (caps H) (n+r) (level x) < leg (caps H) n (level y) ∨
    leg (caps H) (n+r) (level x) = leg (caps H) n (level y) ∧ weight b (n+r) x < weight b n y
  rw [← transport (caps H) (Nat.le_add_right n r) (level y),←level_advance]
  rcases m.lt_or_eq with k|k
  · exact .inl (leg_mono _ _ k)
  · exact .inr ⟨congrArg _ k,weight_drop b l k⟩

theorem block_iff : SameCapBlock H ↔ WellFounded (Down (bonds H)) := by
  refine ⟨fun b => ?_,fun h => ?_⟩
  · haveI := caps_wf b
    exact Subrelation.wf (fun {_ _} l => score_drop b l) (InvImage.wf (score b) wellFounded_lt)
  · haveI := (wf_iff _).mpr h
    exact (realization this).block

theorem block_limit : SameCapBlock H ↔ WellFoundedLT (Limit (bonds H)) :=
  block_iff.trans (wf_iff _).symm

theorem block_of_target {Y : Type*} [LinearOrder Y] [WellFoundedLT Y] (g : ℕ → ℕ → Y)
    (c : RealizeLaverLimit.Compatible (fun i => bonds H i) g) (m : ∀ i, StrictMono (g i)) :
    SameCapBlock H := block_iff.mpr (wf_of_target (b := bonds H) c m)

theorem block_power {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] (U : SubtleOmega.NormalMeasure Ω) :
    SameCapBlock H ↔ WellFounded (Down (shifted U (bonds H))) := by
  rw [shifted_wf,block_iff]
  exact ⟨fun h => ⟨h,inferInstance⟩,And.left⟩

end LogicUnity.CrossRepo.RealizeBlockLimit

#print axioms LogicUnity.CrossRepo.RealizeBlockLimit.positive_drop
#print axioms LogicUnity.CrossRepo.RealizeBlockLimit.score_drop
#print axioms LogicUnity.CrossRepo.RealizeBlockLimit.block_iff
#print axioms LogicUnity.CrossRepo.RealizeBlockLimit.block_limit
#print axioms LogicUnity.CrossRepo.RealizeBlockLimit.block_power
