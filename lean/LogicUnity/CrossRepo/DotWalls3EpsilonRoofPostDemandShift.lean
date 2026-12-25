import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPostDemand
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal
variable {R:Rows} {n q p m l:ℕ} {D:PosDemand n q} {E:PosDemand n p} {x z t A L H P:O}

theorem PostNested.down (hR:presents (·≤n) false R) (hn:2≤n) (T:PostNested R n q D m x z) (ax:A≤x)
    (shift:∀ a b,A≤a→x≤a→a≤b→b≤z→∀ j,1≤j→j≤n→(R j a b↔R j (a-A) (b-A))):
    PostNested R n q D m (x-A) (z-A):=by
  obtain ⟨u,us,ux,uz⟩:=postTuple_sat hn T
  have sat:=satPos_down hR us ax (fun i=>ux ▸ us.1.monotone (Fin.zero_le i))
    (fun i=>uz ▸ us.1.monotone (Fin.le_last i)) shift
  have V:=postTuple_decode hn sat
  simpa only [ux,uz] using V

theorem PostGlued.down (hR:presents (·≤n) false R) (hn:2≤n)
    (T:PostGlued R n q p D E m x z t) (ax:A≤x)
    (shift:∀ a b,A≤a→x≤a→a≤b→b≤t→∀ j,1≤j→j≤n→(R j a b↔R j (a-A) (b-A))):
    PostGlued R n q p D E m (x-A) (z-A) (t-A):=by
  obtain ⟨xz,zt⟩:=T.bounds
  obtain ⟨fork,⟨u,us,uz,ut⟩,one⟩:=T
  refine ⟨fork.down hR hn ax (fun a b Aa xa ab bz j j1 jn=>shift a b Aa xa ab (bz.trans zt) j j1 jn),
    ⟨fun i=>u i-A,?_,congrArg (fun a=>a-A) uz,congrArg (fun a=>a-A) ut⟩,
    (shift x t ax le_rfl (xz.le.trans zt) le_rfl 1 le_rfl (by omega)).1 one⟩
  exact satPos_down hR us ax (fun i=>xz.le.trans (uz ▸ us.1.monotone (Fin.zero_le i)))
    (fun i=>ut ▸ us.1.monotone (Fin.le_last i)) shift

theorem PostGlued.shift_wall (hR:presents (·≤n) false R) (hn:2≤n)
    (T:PostGlued R n q p D E m x z t) (hw:Wall (R 1) A) (ax:A≤x):
    PostGlued R n q p D E m (x-A) (z-A) (t-A):=by
  apply T.down hR hn ax
  intro a b Aa _ ab _ j j1 jn
  have ea:=Ordinal.add_sub_cancel_of_le Aa
  have eb:=Ordinal.add_sub_cancel_of_le (Aa.trans ab)
  have eq:a-A≤b-A:=(add_le_add_iff_left _).1 (by rwa [ea,eb])
  simpa only [ea,eb] using hardWall_shiftN hR hn hw eq j1 jn

theorem PostGlued.shift_min (hR:presents (·≤n) false R) (hn:2≤n)
    (T:PostGlued R n q p D E m x z t) (hm:Min1 (R 1) A) (ax:A < x):
    PostGlued R n q p D E m (x-A) (z-A) (t-A):=by
  apply T.down hR hn ax.le
  intro a b Aa xa ab _ j j1 jn
  have ea:=Ordinal.add_sub_cancel_of_le Aa
  have eb:=Ordinal.add_sub_cancel_of_le (Aa.trans ab)
  have eq:a-A≤b-A:=(add_le_add_iff_left _).1 (by rwa [ea,eb])
  have ap:0 < a-A:=(add_lt_add_iff_left A).1 (by rw [add_zero,ea];exact ax.trans_le xa)
  simpa only [ea,eb] using min1_shiftN_iff hR hn hm ap eq j1 jn

theorem PostGlued.down_period (B:StrictPeriod R n L H P) (k:ℕ)
    (T:PostGlued R n q p D E m x z t) (ax:P*(k:O)≤x):
    PostGlued R n q p D E m (x-P*(k:O)) (z-P*(k:O)) (t-P*(k:O)):=by
  apply T.down B.base.hR B.base.hn ax
  intro a b Aa xa ab bt j j1 jn
  have ea:=Ordinal.add_sub_cancel_of_le Aa
  have eb:=Ordinal.add_sub_cancel_of_le (Aa.trans ab)
  have le:a-P*(k:O)≤b-P*(k:O):=(add_le_add_iff_left _).1 (by rwa [ea,eb])
  simpa only [ea,eb] using B.shift_mul k le j1 jn


#print axioms PostGlued.down
#print axioms PostGlued.shift_wall
#print axioms PostGlued.shift_min
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
