import LogicUnity.CrossRepo.JointPinsRankReindexPrograms
import LogicUnity.CrossRepo.JointPinsRankExactCut

/-!
# A Cantor family at every bounded set of observations

For the new generators use the given shift through the desired
prefix and a freely chosen bit at every later label. The growth
rules out every finite program in the old generator.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

namespace Reindex
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
variable {ho : IsSuccPrelimit o} {l r : List ℕ} {a b i k n : ℕ} {f g : ℕ → ℕ}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o

def branch (n : ℕ) (p : ℕ → Bool) (i : ℕ) :=
  if i < n then i+1 else 2*i+2+(p (i-n)).toNat

theorem increasing (n : ℕ) (p : ℕ → Bool) : StrictMono (branch n p) := by
  intro i j h
  have u : (p (i-n)).toNat ≤ 1 := by cases p (i-n) <;> decide
  unfold branch
  split_ifs <;> omega

theorem not_id (n : ℕ) (p : ℕ → Bool) : branch n p ≠ id := by
  intro e
  have h := congrFun e n
  simp [branch] at h
  omega

theorem branch_inj (n : ℕ) : Function.Injective (branch n) := by
  intro p q e
  funext i
  have h := congrFun e (n+i)
  simp only [branch,if_neg (show ¬n+i<n by omega),Nat.add_sub_cancel_left] at h
  cases a : p i <;> cases b : q i <;> simp [a,b] at *

theorem fast (n : ℕ) (p : ℕ → Bool) : ¬RealizeRestriction.TotalMap (branch n p) := by
  rintro ⟨_,k,_,m,h⟩
  have t := h (n+m+k) (by omega)
  rw [branch,if_neg (by omega)] at t
  omega

local notation "Ev" => RealizeQiSource.eval C

theorem continuum (cs : List Code) (d : O) :
    ∃ U : (ℕ → Bool) → Ar, Function.Injective (fun p => (A).act (U p)) ∧ ∀ p,
      Observations z (U p) ∧ EqualBelow d z (U p) ∧
      (∀ b ≤ d, ∀ S i, UnaryProbe z b S i ↔ UnaryProbe (U p) b S i) ∧
      (∀ c ∈ cs, EqualBelow d (Ev z c) (Ev (U p) c) ∧ (A).crit (Ev z c) = (A).crit (Ev (U p) c)) ∧
      ∀ c, Ev z c ≠ U p := by
  obtain ⟨b,h⟩ := finite_bound z cs d
  obtain ⟨n,l⟩ := orbit_cofinal z (max b d)
  let U := fun p => arrow z (increasing n p) (not_id n p)
  refine ⟨U,?_,?_⟩
  · intro p q e
    apply branch_inj n
    funext i
    apply (kappa_strictMono A z).injective
    exact (arrow_act z (increasing n p) _ i).symm.trans
      ((congrFun e _).trans (arrow_act z (increasing n q) _ i))
  intro p
  have m : EqualBelow (κ n) z (U p) := by
    intro x t
    exact (extend_at z (increasing n p) (l:=[0]) (n:=n)
      (by intro i r; simp [route,skipAt,branch,r]) t).symm
  have a := (le_max_right b d).trans_lt l
  refine ⟨observations z _,m.lower a.le,fun _ r => m.unary (r.trans_lt a),
    h _ (m.lower ((le_max_left ..).trans l.le)),?_⟩
  exact fun c e => fast n p ((program_iff z (increasing n p) (not_id n p)).mp ⟨c,e⟩)


end Reindex

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.increasing
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.not_id
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.branch_inj
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.fast
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reindex.continuum
