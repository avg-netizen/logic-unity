import LogicUnity.CrossRepo.BOPathEffective

/-!
# Single calls are already canonical

Successive calls grow by a proper prefix of the tape, hence strictly
in rank. A smaller number either names the root, or begins with a
strictly earlier call.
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


open BOCalibrationEndpoint (fundamentalGain)
open ConeDownJointStack (first_step)

theorem gains : StrictMono fundamentalGain := by
  apply strictMono_nat_of_lt_succ
  intro i
  obtain ⟨P,_,e,_,p,_⟩ := BOStageMatchedRanks.positive_child_ranks i
  obtain ⟨Q,_,f,_,q,_⟩ := BOStageMatchedRanks.positive_child_ranks (i+1)
  have l := longer bo.valid Named.named_cases.1 e f
  have d := (first_step i).trans e
  have t := (first_step (i+1)).trans f
  exact (siblings d t).lt l (bo.child d) (bo.child t)
    (xs:=[]) ⟨P,rfl,p⟩ q

theorem number_cons (m : ℕ) (xs : List ℕ) :
    number (m::xs) = Nat.pair m (number xs) + 1 := rfl

theorem number_one (m : ℕ) : number [m] = m*m + m + 1 := by
  rw [number_cons,show number [] = 0 from rfl]
  simp [Nat.pair]

theorem starts (h : Holds n a) (e : pathOf n = m::xs) :
    a ≤ fundamentalGain m ∧ number [m] ≤ n := by
  unfold Holds at h
  rw [e] at h
  obtain ⟨P,r,u⟩ := h.tail
  obtain ⟨Q,_,f,_,q,_⟩ := BOStageMatchedRanks.positive_child_ranks m
  rw [first_step,f] at r
  obtain rfl := Option.some.inj r
  refine ⟨u.le q,?_⟩
  have k : number (m::xs) = n := e ▸ number_path n
  rw [← k,number_cons,number_cons]
  exact Nat.succ_le_succ ((show StrictMono (Nat.pair m) from fun _ _ l =>
    Nat.pair_lt_pair_right _ l).monotone (Nat.zero_le _))

theorem singleton_least (m : ℕ) : Least (number [m]) (fundamentalGain m) := by
  refine ⟨child m,fun n t => ?_⟩
  cases e : pathOf n with
  | nil =>
    unfold Holds at t
    rw [e] at t
    exact ((gain_lt m).trans (window_lt m)).ne (hasRankRaw_unique t.nil rank_coreBound) |>.elim
  | cons i xs =>
    obtain ⟨s,k⟩ := starts t e
    apply le_trans _ k
    rw [number_one,number_one]
    have := gains.le_iff_le.mp s
    gcongr

theorem Code.atStep_num (m : ℕ) : (Code.atStep m).num = number [m] :=
  (child m).least.unique (singleton_least m)

theorem Code.atStep_path (m : ℕ) : pathOf (Code.atStep m).num = [m] := by
  rw [Code.atStep_num,path_number]

theorem Code.atStep_index (m : ℕ) : (Code.atStep m).firstIndex = m := by
  rw [Code.firstIndex,Code.atStep_path]
  rfl


end LogicUnity.CrossRepo.BOPath.Notation

#print axioms LogicUnity.CrossRepo.BOPath.Notation.gains
#print axioms LogicUnity.CrossRepo.BOPath.Notation.number_one
#print axioms LogicUnity.CrossRepo.BOPath.Notation.starts
#print axioms LogicUnity.CrossRepo.BOPath.Notation.singleton_least
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Code.atStep_num
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Code.atStep_path
