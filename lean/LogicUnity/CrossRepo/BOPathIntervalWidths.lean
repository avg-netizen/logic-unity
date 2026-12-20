import LogicUnity.CrossRepo.BOPathIntervalBare

/-!
# The least additive bound containing all the individually bounded demands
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

namespace Bare

variable (t : Available)

include t in
theorem min_exists (k : ℕ) : ∃ a, (∃ T, Fits T k a) ∧ ∀ b, (∃ T, Fits T k b) → a≤b := by
  obtain ⟨_,_,d⟩ := t k
  obtain ⟨a,_,T,u,_⟩ := compress d
  obtain ⟨y,v,m⟩ := (@wellFounded_lt O _ _).has_min {x : O | ∃ T, Fits T k x} ⟨a,T,u⟩
  exact ⟨y,v,fun b h=>not_lt.mp (m b h)⟩

noncomputable def width (k : ℕ) := (min_exists t k).choose
noncomputable def start : ℕ → O
  | 0 => 0
  | k+1 => up (start k) (width t k)
noncomputable def stage := ⨆ k, start t k

theorem fits_width (k : ℕ) : ∃ T, Fits T k (width t k) :=
  (min_exists t k).choose_spec.1

theorem width_le (u : Fits T k a) : width t k ≤ a :=
  (min_exists t k).choose_spec.2 _ ⟨_,u⟩

theorem width_mono : Monotone (width t) := by
  intro i j h
  obtain ⟨_,u⟩ := fits_width t j
  exact width_le t (u.first h)

theorem start_strict : StrictMono (start t) := strictMono_nat_of_lt_succ fun k=>by
  rw [start]
  exact above ..

theorem start_lt (k : ℕ) : start t k < stage t :=
  (start_strict t (Nat.lt_succ_self k)).trans_le (Ordinal.le_iSup _ _)

theorem width_lt (k : ℕ) : width t k < stage t := by
  apply lt_of_le_of_lt _ (start_lt t (k+1))
  rw [start]
  exact le_add_self

theorem start_sum (i j : ℕ) : start t i + start t j ≤ start t (i+j) := by
  induction j with
  | zero => simp [start]
  | succ j ih =>
    rw [start,Nat.add_succ,start]
    unfold up
    rw [←add_assoc,←add_assoc]
    exact add_le_add (add_le_add ih le_rfl) (width_mono t (Nat.le_add_left ..))

theorem principal : IsPrincipal (·+·) (stage t) := by
  intro x y p q
  obtain ⟨i,u⟩ := Ordinal.lt_iSup_iff.mp p
  obtain ⟨j,v⟩ := Ordinal.lt_iSup_iff.mp q
  exact ((add_le_add u.le v.le).trans (start_sum t i j)).trans_lt (start_lt t _)

theorem stage_le (p : IsPrincipal (·+·) a) (o : 1<a) (b : ∀ k, width t k < a) :
    stage t ≤ a := by
  apply Ordinal.iSup_le
  intro k
  suffices start t k < a from this.le
  induction k with
  | zero => exact zero_lt_one.trans o
  | succ k ih =>
    rw [start]
    exact p (p ih o) (b k)

end Bare


end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.min_exists
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.fits_width
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.width_le
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.width_mono
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.start_strict
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.start_lt
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.width_lt
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.start_sum
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.principal
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.stage_le
