import LogicUnity.CrossRepo.JointPinsWellorderAdmissible

/-!
# A decreasing pair of unary ranks

A failure at one seed chooses an adjacent variable uniformly. At
a higher cut the shifted solution supplies the admissible value for
the new variable. The same sample now witnesses the second failure
and a strict decrease of ranks.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
namespace OrdinalTest

variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open Bounds
variable {d b : Set.Iio o}

local notation "Lo" => Set.Iio d
local notation "Hi" => Set.Iio ((j) d)
local notation "Main" => Strong.initial (a := z.val) z.prop
local notation "Pres" => Strong.pres (a := z.val) z.prop
local notation "act" => Bounds.actions A z
variable {R : Bounds.Problem} {x : ℕ → Set.Iio o} {i : ℕ}
local notation "Ref" => Bounds.Problem.Refutation
local notation "Win" => Bounds.Problem.Wins

def Loses (R : Bounds.Problem) (x : ℕ → O) (i : ℕ) :=
  Seed z (x i) (fun b => Nonempty (Ref R act i b))

def Drops (R : Bounds.Problem) (x : ℕ → O) (i q : ℕ) :=
  Pair z (x i) (x q) (fun a b => R.rank act q b < R.rank act i a)

theorem uniform_move (t : Loses z R x i) :
    ∃ c, Seed z (x i) (fun a => Win R act i a c) := by
  obtain ⟨d,h,p,v,u⟩ := t
  obtain ⟨c,r⟩ := pick_one z p (fun c a => Win R act i a c)
    (u.mono fun _ h => Bounds.Problem.wins (fun k => ((A).act_strictMono (D k)).monotone) h)
  exact ⟨c,d,h,p,v,r⟩

theorem step (m : R.Solves (Bounds.tail act) x) (t : Loses z R x i) :
    ∃ q, Loses z R x q ∧ Drops z R x i q ∧ x q ≤ (U) 1 (x i) := by
  obtain ⟨c,d,h,p,v,u⟩ := uniform_move z t
  letI : Nonempty (Set.Iio ((j) d)) := ⟨p⟩
  obtain ⟨_,e,_⟩ := Carrier.finite_nonempty z.prop u
  have w : Bounds.Problem.Permits (Bounds.tail act) (x i) c.2 (x c.1) ∧
      x c.1 ≤ (U) 1 (x i) := by
    rcases c with ⟨q,_|k⟩
    · exact ⟨m.1 _ _ e,(m.1 _ _ e).le.trans ((A).act_strictMono (D 1)).le_apply⟩
    exact ⟨m.2 _ _ _ e,(m.2 _ _ _ e).trans (decreasing z _ (Nat.succ_le_succ (Nat.zero_le k)))⟩
  obtain ⟨n,r⟩ := orbit_cofinal z (max d (max (x i) (x c.1)))
  let b := κ n
  have l : d ≤ b := ((le_max_left ..).trans_lt r).le
  have g : max (x i) (x c.1) < b := (le_max_right ..).trans_lt r
  have l₁ : x i < b := (le_max_left ..).trans_lt g
  have l₂ : x c.1 < (j) b := ((le_max_right ..).trans_lt g).trans_le
    (Horizon.index_strict z.val).le_apply
  letI : Nonempty (Set.Iio b) := ⟨⟨x i,l₁⟩⟩
  let p' := widen (a:=z.val) l p
  let q : Set.Iio ((j) b) := ⟨x c.1,l₂⟩
  have a : p'.val = x i := v
  have k := raise_one (Q:=fun a => Win R act i a c) z l p u
  have h' := permits_large z p' q ((Horizon.index_strict z.val) (a.trans_lt l₁))
    c.2 (a.symm ▸ w.1)
  have y : (Main b).Large {s | Nonempty (Ref R act c.1 (s q).val) ∧
      R.rank act c.1 (s q).val < R.rank act i (s p').val} :=
    (k.inter h').mono fun _ v => v.1.2 _ v.2
  exact ⟨c.1,⟨b,inferInstance,q,rfl,y.mono fun _ v => v.1⟩,
    ⟨b,inferInstance,p',q,a,rfl,y.mono fun _ v => v.2⟩,w.2⟩


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.uniform_move
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.step
