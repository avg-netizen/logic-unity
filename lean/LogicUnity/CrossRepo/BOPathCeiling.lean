import LogicUnity.CrossRepo.BOPathFiniteBounds

/-!
# An executable ceiling for heights

At stage m take the actual child with index m+3. Its rank dominates
one entire Veblen-closed stage containing every address whose first
index is at most m. The canonical form of that child is computed by
the same bounded equality test as any other live input.
-/

namespace LogicUnity.CrossRepo.BOPath.Notation
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open Alexander313.Carlson (coreBound)
open HeightWilkenTrace (rank_coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


open Wilken2021
open BOCalibrationEndpoint (fundamentalGain)
open ConeDownJointStack (child_bound first_step)
open ConeWilkenUpper (index_lt_thetaSup tower_sandwich)
open HeightRelBaseWilkenMuTower (thetaSup_lt_oneInf_of_ladder)

noncomputable def window (m : ℕ) := thetaSup stdΩ (2^(m+1)+1+2) 0

theorem gain_lt (m : ℕ) : fundamentalGain m < window m :=
  (child_bound m).trans (index_lt_thetaSup stdLadder _)

theorem window_lt (m : ℕ) : window m < coreBound := by
  rw [HeightWilkenTrace.C_eq_W]
  exact thetaSup_lt_oneInf_of_ladder stdLadder (2^(m+1)+1+1)

theorem window_mono : Monotone window := by
  refine monotone_nat_of_le_succ fun m => ?_
  have u : StrictMono fun n => thetaSup stdΩ (n+1) 0 :=
    strictMono_nat_of_lt_succ fun n => thetaSup_lt_succ stdLadder (Nat.succ_pos n)
  apply u.monotone (show 2^(m+1)+1+1 ≤ 2^(m+1+1)+1+1 from ?_)
  rw [pow_succ _ (m+1)]
  omega

theorem window_gain (m : ℕ) : window m < fundamentalGain (m+3) := by
  have h : 2^(m+1)+1+1+2 ≤ 2^(m+3) := by
    rw [pow_add (2:ℕ) m 3,pow_succ 2 m]
    norm_num
    have := Nat.two_pow_pos m
    omega
  obtain ⟨u,v,z,_⟩ := tower_sandwich stdLadder stdΩ_zero h
  exact u.trans_le (v.trans z)

theorem child (m : ℕ) : Holds (number [m]) (fundamentalGain m) := by
  obtain ⟨P,_,e,_,t,_⟩ := BOStageMatchedRanks.positive_child_ranks m
  exact ⟨P,by simp [walk,first_step,e],t⟩

namespace Code

def atStep (m : ℕ) : Code :=
  ⟨reduce (number [m]) (child m).live,
    valid_iff.mpr ⟨_,(gain_lt m).trans (window_lt m),(child m).least⟩⟩

theorem atStep_val (m : ℕ) : (atStep m).val = fundamentalGain m :=
  (atStep m).holds.unique (child m).least.1

theorem atStep_le (m : ℕ) : (atStep m).num ≤ number [m] :=
  reduce_le (child m).live

def firstIndex (c : Code) := (pathOf c.num).headD 0

theorem gain (c : Code) : c.val ≤ fundamentalGain c.firstIndex := by
  have v : Result Named.bo (pathOf c.num) c.val := c.holds
  unfold firstIndex
  cases e : pathOf c.num with
  | nil =>
    rw [e] at v
    exact (c.below.ne (hasRankRaw_unique v.nil rank_coreBound)).elim
  | cons m xs =>
    rw [e] at v
    obtain ⟨P,i,r⟩ := v.tail
    obtain ⟨Q,_,f,_,t,_⟩ := BOStageMatchedRanks.positive_child_ranks m
    rw [first_step,f] at i
    obtain rfl := Option.some.inj i
    exact r.le t

theorem inside (c : Code) (u : c.firstIndex ≤ m) : c.val < window m :=
  (c.gain.trans_lt (gain_lt c.firstIndex)).trans_le (window_mono u)

def ceiling (c d : Code) : Code := atStep (max c.firstIndex d.firstIndex + 3)

theorem ceiling_bound (c d : Code) : veblen d.val c.val < (ceiling c d).val := by
  rw [ceiling,atStep_val]
  exact (Bounds.std_closed (d.inside (le_max_right _ _)) (c.inside (le_max_left _ _))).trans
    (window_gain _)

end Code


end LogicUnity.CrossRepo.BOPath.Notation

#print axioms LogicUnity.CrossRepo.BOPath.Notation.window_mono
#print axioms LogicUnity.CrossRepo.BOPath.Notation.window_gain
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Code.atStep_val
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Code.atStep_le
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Code.gain
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Code.ceiling_bound
