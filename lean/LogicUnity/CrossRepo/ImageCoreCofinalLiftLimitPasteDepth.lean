import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitPasteWidth

/-!
# A first crossing requires the same earlier limit at every finite depth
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

/-- At depth zero the point is a limit of losses above r.
At each further depth the previous kind of point is cofinal below it. -/
def LossDepth (r : Ω) : ℕ → Ω → Prop
  | 0, b => r < b ∧ LossLimit reg b
  | n+1, b => r < b ∧ LossLimit reg b ∧
      ∀ a < b, ∃ p, a < p ∧ p < b ∧ LossDepth r n p

theorem FirstLossCrossing.depth (H : FirstLossCrossing reg r d)
    (B : LossBoundary reg r b) (R : Reach b q) (U : UnitLoss reg T q)
    (qd : q < d) (bx : b ≤ x) (xq : x < q)
    (V : Width reg n x y) : LossDepth reg r n b := by
  induction n generalizing b q x y with
  | zero => exact ⟨B.start,B.supply⟩
  | succ n ih =>
    refine ⟨B.start,B.supply,?_⟩
    intro a ab
    obtain ⟨p,m,k,L⟩ := B.supply _ (max_lt ab B.start)
    obtain ⟨i,j,pi,ib,v⟩ := B.reflect_width reg R U bx xq V k
    obtain ⟨t,it,tb,W'⟩ := B.supply _ ib
    obtain ⟨c,z,Y,ci,iz,zt,Z,Q,K⟩ := H.before reg
      (((max_lt_iff.mp m).2.trans pi).le) W' it (tb.trans (R.1.trans_lt qd)) v.pin
    exact ⟨c,(max_lt_iff.mp m).1.trans (K _ pi L),ci.trans_lt ib,
      ih Y Z Q ((zt.trans_lt tb).trans (R.1.trans_lt qd)) ci iz v⟩

/-- A single boundary below the crossing survives every finite iteration.
The next loss after that boundary lies at least two ω intervals later. -/
theorem FirstLossCrossing.all_depths (H : FirstLossCrossing reg r d) :
    ∃ b q, LossBoundary reg r b ∧ (∀ n, LossDepth reg r n b) ∧
      Reach b q ∧ UnitLoss reg T q ∧ d = crest reg q ∧
      crest reg (crest reg b) ≤ q ∧
      ∀ n, ∀ a < b, ∃ x y, a < x ∧ x < b ∧ Width reg n x y := by
  obtain ⟨x,y,z,rx,xd,dz,h⟩ := H.hit
  obtain ⟨b,q,B,bx,a,c,e,R,U⟩ := H.zone reg rx xd dz h
  have t := H.wide reg rx xd dz h
  have qd := (lt_crest reg q).trans_eq e.symm
  have xq := t.pin.lt.trans ((lt_crest reg y).trans_le c)
  exact ⟨b,q,B,fun n => H.depth reg B R U qd bx.le xq (t n),R,U,e,
    (crest_mono reg ((crest_mono reg bx.le).trans a)).trans c,
    fun n _ l => B.reflect_width reg R U bx.le xq (t (n+1)) l⟩

theorem UnitLoss.core_of_bounded_depth (u : UnitLoss reg T r) (s : NextCut D r)
    (K : ∀ b, r < b → b < P → ∃ n, ¬LossDepth reg r n b) : PosCoreI P := by
  by_contra v
  obtain ⟨d,H⟩ := u.first_crossing reg s v
  obtain ⟨b,q,B,L,R,_,e,_⟩ := H.all_depths reg
  have bP := R.1.trans_lt ((lt_crest reg q).trans_le (e.ge.trans H.upper))
  obtain ⟨n,N⟩ := K b B.start bP
  exact N (L n)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstLossCrossing.depth
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstLossCrossing.all_depths
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.core_of_bounded_depth
