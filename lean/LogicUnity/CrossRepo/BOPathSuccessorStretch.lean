import LogicUnity.CrossRepo.BOPathSuccessorOrder

/-!
# Replacing the points of an ordinal by finite intervals

At a limit the accumulated lengths still give that limit. To use
this for a successor ordinal keep each point of its finite final
segment at length one.
-/

namespace LogicUnity.CrossRepo.BOPath.Successor
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


open Order (IsSuccLimit)

noncomputable def start (w : O → ℕ) (x : O) : O :=
  Ordinal.limitRecOn x 0 (fun t s=>s+(w t:O)) (fun t _ _=>t)

theorem start_succ (w : O → ℕ) (x : O) : start w (x+1)=start w x+(w x:O) :=
  limitRecOn_add_one ..

theorem start_finite (w : O → ℕ) (x : O) : ∃ m : ℕ,start w x≤x+(m:O) := by
  induction x using Ordinal.limitRecOn with
  | zero => exact ⟨0,by rw [start,limitRecOn_zero];simp⟩
  | add_one x ih =>
    obtain ⟨m,h⟩ := ih
    refine ⟨m+w x,?_⟩
    rw [start_succ,Nat.cast_add,←add_assoc]
    exact add_le_add (h.trans (add_le_add_left (lt_add_one x).le _)) le_rfl
  | limit x l _ => exact ⟨0,by rw [start,limitRecOn_limit _ _ _ _ l];simp⟩

theorem start_mono (w : O → ℕ) : Monotone (start w) := by
  intro x y h
  induction y using Ordinal.limitRecOn with
  | zero => rw [nonpos_iff_eq_zero.mp h]
  | add_one y ih =>
    rcases h.eq_or_lt with rfl|l
    · exact le_rfl
    rw [start_succ]
    exact (ih (Order.lt_succ_iff.mp l)).trans le_self_add
  | limit y l _ =>
    rcases h.eq_or_lt with rfl|t
    · exact le_rfl
    obtain ⟨n,e⟩ := start_finite w x
    have q : start w y=y := limitRecOn_limit _ _ _ _ l
    rw [q]
    exact e.trans (l.add_natCast_lt t n).le

theorem start_next (w : O → ℕ) (l : x<y) : start w x+(w x:O)≤start w y := by
  rw [←start_succ]
  exact start_mono w (Order.succ_le_iff.mpr l)

theorem start_end (w : O → ℕ) (a : O)
    (t : ∀ x<a, a<x+ω → w x≤1) : start w a≤a := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [start,limitRecOn_zero]
  | add_one a ih =>
    rw [start_succ]
    apply add_le_add (ih fun x l k=>t x (l.trans (lt_add_one a))
      ((isSuccLimit_add _ isSuccLimit_omega0).add_one_lt k))
    exact_mod_cast t a (lt_add_one a) ((isNormal_add_right _).strictMono one_lt_omega0)
  | limit a l _ => exact le_of_eq (limitRecOn_limit _ _ _ _ l)

end LogicUnity.CrossRepo.BOPath.Successor

#print axioms LogicUnity.CrossRepo.BOPath.Successor.start_succ
#print axioms LogicUnity.CrossRepo.BOPath.Successor.start_finite
#print axioms LogicUnity.CrossRepo.BOPath.Successor.start_mono
#print axioms LogicUnity.CrossRepo.BOPath.Successor.start_next
#print axioms LogicUnity.CrossRepo.BOPath.Successor.start_end
