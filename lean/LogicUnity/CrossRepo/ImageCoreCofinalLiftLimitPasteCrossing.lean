import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitPasteCore

/-!
# A first crossing requires a wide pair in the previous interval
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y w : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
local notation "W" => crestTowerSup reg

theorem LossLimit.limit (L : LossLimit reg d) (x) : ¬ x ⋖ d := by
  intro h
  obtain ⟨_,a,b,_⟩ := L x h.1
  exact h.2 a b

theorem UnitLoss.limit_crest (U : UnitLoss reg T q) : LossLimit reg (crest reg q) := by
  intro x h
  obtain ⟨n,t⟩ := before_crest h
  exact ⟨_,t.trans_lt (run_cov reg q n).1,run_lt_crest reg _ _,U.steps reg (n+1)⟩

theorem FirstLossCrossing.end_eq (H : FirstLossCrossing reg r d)
    (rx : r ≤ x) (_xd : x < d) (dz : d ≤ z) (h : Fact [x,y,z] 1)
    (xq : x < q) (qd : q < d) (U : UnitLoss reg T q) : d = crest reg q := by
  refine le_antisymm (le_of_not_gt fun k => H.prior _ ((rx.trans_lt xq).trans (lt_crest reg _))
    k (U.limit_crest reg) _ _ _ rx (xq.trans (lt_crest reg _)) (k.le.trans dz) h)
    (crest_le (run_below reg qd (H.supply.limit reg)))

theorem FirstLossCrossing.wide (H : FirstLossCrossing reg r d)
    (_rx : r ≤ x) (xd : x < d) (dz : d ≤ z) (h : Fact [x,y,z] 1) :
    Wide reg x y := by
  have K : Cut d := H.supply.cut reg H.first H.past
  have yd := K h (by simp) ⟨x,by simp,xd⟩ y (by simp)
  exact Wide.some reg h ((crest_le (run_below reg yd (H.supply.limit reg))).trans dz)

theorem FirstLossCrossing.zone (H : FirstLossCrossing reg r d)
    (rx : r ≤ x) (xd : x < d) (dz : d ≤ z) (h : Fact [x,y,z] 1) :
    ∃ b q, LossBoundary reg r b ∧ b < x ∧ crest reg x ≤ y ∧ crest reg y ≤ q ∧
      d = crest reg q ∧ Reach b q ∧ UnitLoss reg T q := by
  let A := {p | x ≤ p ∧ UnitLoss reg T p}
  obtain ⟨a,j,k,V⟩ := H.supply x xd
  have i : a ∈ A := ⟨j.le,V⟩
  let q := wellFounded_lt.min A ⟨a,i⟩
  have M : q ∈ A := wellFounded_lt.min_mem _ _
  have qd : q < d := (wellFounded_lt.min_le (s:=A) i).trans_lt k
  have W' := H.wide reg rx xd dz h
  have xq := M.1.lt_of_ne fun e =>
    M.2.inactive reg (H.first.lt.trans_le (rx.trans M.1)) (e ▸ W'.pin.active)
  have E := H.end_eq reg rx xd dz h xq qd M.2
  obtain ⟨b,L,o,N,G,J⟩ := H.unit.last_interval reg (rx.trans M.1)
  have bx : b ≤ x := le_of_not_gt fun t => by
    obtain ⟨p,j,k,V⟩ := G x rx t
    exact (k.trans_le o).not_ge (wellFounded_lt.min_le (s:=A) (show p ∈ A from ⟨j,V⟩))
  obtain ⟨rb,Z⟩ := J (bx.trans_lt xq)
  have bd := o.trans_lt qd
  have B : LossBoundary reg r b := ⟨H.first,rb,Z,H.prior b rb bd Z,fun z p g v =>
    H.supply.sweep reg H.first H.unit H.past H.prior z p g (v.le.trans bd.le)⟩
  have R := B.reach reg o N
  have f := bx.lt_of_ne fun e => W'.not_sparse (e ▸ Cut.sparse (B.cut reg))
  have Q := R.trim bx M.1
  have C' := (B.maximal reg R M.2).mp (Q.trans W'.reach)
  exact ⟨b,q,B,f,W'.le,C'.2,E,R,M.2⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.LossLimit.limit
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.limit_crest
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstLossCrossing.end_eq
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstLossCrossing.wide
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstLossCrossing.zone
