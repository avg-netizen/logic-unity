import LogicUnity.CrossRepo.BOPathIntervalMinimum

/-!
# The minimum common height lies between the raw and positive image stages
-/

namespace LogicUnity.CrossRepo.BOPath.Interval
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawCallOrder ReflectionCertificates ReflectionCompletion
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R : Pat} {i j k m n l : ℕ} {x y a b : O}
variable {xs ys us zs : List O} {S : Sys O} {T : ImageSys O}
variable {θ : ℕ → O}

open Projection (calls rank_le_calls)
open JointPinsFullDemandReduction
open SubtleOmega (imageSystem)

variable {v : Fin (n+1) → O} {s : ℕ}

variable (t : Feasible)

open RawMacroLeaves (Ranked)

include t in
theorem Feasible.ranked (w : Valid P) : Ranked P := by
  obtain ⟨T,θ,_,d⟩ := t.certificate w
  exact ranked_of_imageCert T w d

theorem calls_min (w : Valid P) : calls P ≤ minTop t (P.length+1) := by
  obtain ⟨T,v,_,d,e⟩ := realizes_min t (P.length+1)
  have h := calls_below T.chainImage w (d.cert w (s:=0) (by omega))
  exact h.trans ((d.1.monotone (Fin.le_last _)).trans_eq e)

theorem calls_below_min (w : Valid P) : calls P < minStage t :=
  (calls_min t w).trans_lt (min_lt t _)

theorem raw_le_min : allRankSup ≤ minStage t := by
  apply Ordinal.iSup_le
  intro p
  exact (rank_le_calls p.property.2.choose_spec).trans (calls_below_min t p.property.1).le

theorem min_le_full (u : Full) (k : ℕ) : minTop t k ≤ fullFactTop u k := by
  obtain ⟨v,w,e⟩ := (fullFactTop_spec u k).1
  exact min_le t ⟨imageSystem O,v,native_inside,w,e⟩

theorem min_le_pos (u : Full) : minStage t ≤ posStageOneI := by
  rw [posStageOneI_eq_iSup_fullFactTop u]
  exact Ordinal.iSup_le fun k=>(min_le_full t u k).trans (Ordinal.le_iSup _ k)

theorem stage_gap (h : Projection.stableSup < allRankSup) :
    allRankSup < minStage t :=
  (raw_le_min t).lt_of_ne fun e=>h.ne (collapse (e.symm ▸ min_principal t)).symm

theorem min_pos : 0 < minStage t := zero_le.trans_lt (min_lt t 0)
theorem min_one : 1 < minStage t :=
  (show (1:O) ≤ minTop t 1 by
    simpa using Order.add_one_le_of_lt
      (zero_le.trans_lt (min_strict t (show 0<1 by decide)))).trans_lt (min_lt t 1)


end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.Feasible.ranked
#print axioms LogicUnity.CrossRepo.BOPath.Interval.calls_min
#print axioms LogicUnity.CrossRepo.BOPath.Interval.calls_below_min
#print axioms LogicUnity.CrossRepo.BOPath.Interval.raw_le_min
#print axioms LogicUnity.CrossRepo.BOPath.Interval.min_le_full
#print axioms LogicUnity.CrossRepo.BOPath.Interval.min_le_pos
#print axioms LogicUnity.CrossRepo.BOPath.Interval.stage_gap
#print axioms LogicUnity.CrossRepo.BOPath.Interval.min_pos
#print axioms LogicUnity.CrossRepo.BOPath.Interval.min_one
