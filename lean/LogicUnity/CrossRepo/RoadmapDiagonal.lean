import LogicUnity.CrossRepo.AppReverseF
import LogicUnity.CrossRepo.AppSingleLevelQiEvaluator

/-! Finite overhead for arbitrary valid tapes. No stability or totality. -/
namespace LogicUnity.CrossRepo.RoadmapDiagonal
open LogicUnity.CrossRepo AppReverseF AppSingleLevelQiEvaluator AppFiniteCriticalAction
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed QiEvaluator LaverFBridge
variable {P : Pat} {m w z : ℕ}

theorem unroll (v : Valid P) (run : Computes (succExt P) m z) :
    ∃ f : ℕ → ℕ, f 0 = m ∧ (∀ i < 2^m, Computes P (f i) (f (i+1))) ∧ f (2^m) = z := by
  have tag := succExt_case v
  cases run with
  | succ _ f init steps endg =>
    rw [succExt_dropLast] at steps
    exact ⟨f,init,steps,endg⟩
  | _ => rename_i h; simp_all [succExt_case v]

theorem twice (v : Valid P) (run : Computes (succExt P) m z) :
    ∃ u t, Computes P m u ∧ Computes P u t ∧ t ≤ z := by
  have pos := run.positive.1
  obtain ⟨f,s,h,e⟩ := unroll v run
  have two : 2 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) pos
  have le (i : ℕ) (hi : i ≤ 2^m) (lo : 2 ≤ i) : f 2 ≤ f i := by
    induction i,lo using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih => exact (ih (by omega)).trans (h i hi).input_lt_output.le
  exact ⟨f 1,f 2,by simpa only [s] using h 0 (by omega),h 1 (by omega),e ▸ le _ le_rfl two⟩

theorem major (v : Valid P) (d : ℕ) (run : Computes (succExtN P d) m z) :
    tower Nat.succ d m ≤ z := by
  induction d generalizing m z with
  | zero => exact run.input_lt_output
  | succ d ih =>
    obtain ⟨f,s,h,e⟩ := unroll (succExtN_valid v d) run
    have lower (i : ℕ) (hi : i ≤ 2^m) : it (tower Nat.succ d) i m ≤ f i := by
      induction i with
      | zero => exact s.ge
      | succ i step =>
        have good : Good Nat.succ := ⟨fun _ _ h => Nat.succ_le_succ h, Nat.lt_succ_self⟩
        exact ((tower_good good d).mono (step (by omega))).trans (ih (h i hi))
    exact (lower _ le_rfl).trans_eq e

theorem first (v : Valid P) (co : Computes P m w) (d : ℕ)
    (run : Computes (succExtN P d) m z) : w ≤ z := by
  induction d generalizing z with
  | zero => exact (co.functional run).le
  | succ d ih =>
    obtain ⟨_,_,r,s,t⟩ := twice (succExtN_valid v d) run
    exact (ih r).trans (s.input_lt_output.le.trans t)

theorem absorb (v : Valid P) (co : Computes P m w) (d : ℕ)
    (run : Computes (succExtN P (d+2)) m z) : ack d w < z := by
  obtain ⟨u,t,r,s,e⟩ := twice (succExtN_valid v (d+1)) run
  obtain ⟨_,_,f,g,l⟩ := twice (succExtN_valid v d) r
  have wu : w+1 ≤ u := (first v co d f).trans_lt (g.input_lt_output.trans_le l)
  have good : Good Nat.succ := ⟨fun _ _ h => Nat.succ_le_succ h, Nat.lt_succ_self⟩
  exact (ack_lt_tower good d w).trans_le (((tower_good good d).mono wu).trans
    ((tower_step_le good d u).trans ((major v (d+1) s).trans e)))

theorem overhead {g : ℕ → ℕ} (pr : Nat.Primrec g) :
    ∃ c : ℕ, ∀ P m w r K, Valid P → Computes P m w → m + P.length + c ≤ r →
      evalL K (uL r) ≠ 2^K → 2^(g w) < K := by
  obtain ⟨d,hd⟩ := exists_lt_ack_of_nat_primrec pr
  refine ⟨d+2,?_⟩
  intro P m w r K v co cost sep
  have vv := succExtN_valid v (d+2)
  have small : m + (succExtN P (d+2)).length ≤ r := by rw [succExtN_length]; omega
  have level := uL_nonzero_earlier small sep
  obtain ⟨z,_,run,_⟩ := single_level_total vv co.positive.1 level
  have lt := (hd w).trans (absorb v co d run)
  have large : 2^z < K := lt_of_not_ge (fun le => level (identity_through_output vv run le))
  exact (Nat.pow_le_pow_right (by decide) lt.le).trans_lt large

end LogicUnity.CrossRepo.RoadmapDiagonal
#print axioms LogicUnity.CrossRepo.RoadmapDiagonal.absorb
#print axioms LogicUnity.CrossRepo.RoadmapDiagonal.overhead

namespace LogicUnity.CrossRepo.RoadmapDiagonal
open LogicUnity.CrossRepo AppReverseF AppSingleLevelQiEvaluator AppFiniteCriticalAction
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed QiEvaluator LaverFBridge
open LogicUnity.Lanes.AstraA2

theorem extract {P : Pat} (v : Valid P) (d : ℕ) {m z : ℕ}
    (run : Computes (succExtN P d) m z) : ∃ w, Computes P m w := by
  induction d generalizing z with
  | zero => exact ⟨z,run⟩
  | succ d ih =>
    obtain ⟨_,_,r,_⟩ := twice (succExtN_valid v d) run
    exact ih r

/-- A separator at r cannot be paid for by a primitive recursive
postprocessing of an output at m, even with r much smaller than m,
provided a few rows are still spare and the tape is stable. -/
theorem advance {g : ℕ → ℕ} (pr : Nat.Primrec g) :
    ∃ d : ℕ, ∀ P m w x r K, Valid P → Stable P → Computes P m w →
      0 < x → m ≤ tower Nat.succ (d+2) x → x + P.length + (d+3) ≤ r →
      evalL K (uL r) ≠ 2^K → 2^(g w) < K := by
  obtain ⟨d,hd⟩ := exists_lt_ack_of_nat_primrec pr
  refine ⟨d,?_⟩
  intro P m w x r K v st co hx mgoal cost sep
  have vv := succExtN_valid v (d+3)
  have small : x + (succExtN P (d+3)).length ≤ r := by rw [succExtN_length]; omega
  have level := uL_nonzero_earlier small sep
  obtain ⟨z,_,run,_⟩ := single_level_total vv hx level
  obtain ⟨y,t,r1,r2,le⟩ := twice (succExtN_valid v (d+2)) run
  have my := mgoal.trans (major v (d+2) r1)
  obtain ⟨u,h⟩ := extract v (d+2) r2
  have wu : w ≤ u := by
    rcases my.eq_or_lt with rfl|l
    · exact (co.functional h).le
    · exact (co.input_strictMono h v st l).le
  have lt := (hd w).trans_le (ack_mono_right d wu)
  have upper := (lt.trans (absorb v h d r2)).trans_le le
  have large : 2^z < K := lt_of_not_ge (fun q => level (identity_through_output vv run q))
  exact (Nat.pow_le_pow_right (by decide) upper.le).trans_lt large

end LogicUnity.CrossRepo.RoadmapDiagonal
#print axioms LogicUnity.CrossRepo.RoadmapDiagonal.advance
