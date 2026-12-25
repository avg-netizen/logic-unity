import LogicUnity.CrossRepo.DotWalls3EpsilonRoofP3Demand
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal
variable {R:Rows} {n q p:ℕ} {D:PosDemand n q} {E:PosDemand n p} {x y z t A L H:O}

theorem P3Nested.down (hR:presents (·≤n) false R) (hn:2≤n)
    (T:P3Nested R n q D x y z) (ax:A≤x)
    (shift:∀ a b,A≤a→x≤a→a≤b→b≤z→∀ j,1≤j→j≤n→(R j a b↔R j (a-A) (b-A))) :
    P3Nested R n q D (x-A) (y-A) (z-A) := by
  obtain ⟨⟨two,w,sat,xw,wy⟩,yz,one⟩:=T
  have wl:∀ i,x<w i:=fun i=>xw.trans_le (sat.1.monotone (Fin.zero_le _))
  have wu:∀ i,w i<y:=fun i=>(sat.1.monotone (Fin.le_last _)).trans_lt wy
  have xy:x<y:=(wl 0).trans (wu 0)
  have xz:=xy.trans yz
  have ex:A+(x-A)=x:=Ordinal.add_sub_cancel_of_le ax
  have ey:A+(y-A)=y:=Ordinal.add_sub_cancel_of_le (ax.trans xy.le)
  have ez:A+(z-A)=z:=Ordinal.add_sub_cancel_of_le (ax.trans xz.le)
  have ew:∀ i,A+(w i-A)=w i:=fun i=>Ordinal.add_sub_cancel_of_le (ax.trans (wl i).le)
  refine ⟨⟨(shift x y ax le_rfl xy.le yz.le 2 (by decide) hn).1 two,
    fun i=>w i-A,⟨?_,?_⟩,?_,?_⟩,?_,(shift y z (ax.trans xy.le) xy.le yz.le le_rfl 1 le_rfl (by omega)).1 one⟩
  · intro i j ij
    exact (add_lt_add_iff_left A).1 (by simp only [ew];exact sat.1 ij)
  · intro i j r d
    have rel:=sat.2 i j r d
    exact (shift _ _ (ax.trans (wl i).le) (wl i).le (rowsN_le hR (by omega) rel) ((wu j).trans yz).le _ (by omega) (by omega)).1 rel
  · exact (add_lt_add_iff_left A).1 (by rwa [ex,ew])
  · exact (add_lt_add_iff_left A).1 (by rwa [ew,ey])
  · exact (add_lt_add_iff_left A).1 (by rwa [ey,ez])

theorem P3Glued.down (hR:presents (·≤n) false R) (hn:2≤n)
    (T:P3Glued R n q p D E x y z t) (ax:A≤x)
    (shift:∀ a b,A≤a→x≤a→a≤b→b≤t→∀ j,1≤j→j≤n→(R j a b↔R j (a-A) (b-A))):
    P3Glued R n q p D E (x-A) (y-A) (z-A) (t-A) := by
  obtain ⟨xy,yz,zt⟩:=T.bounds
  obtain ⟨fork,⟨u,us,uz,ut⟩,one⟩:=T
  have ul:∀ i,z≤u i:=fun i=>uz ▸ us.1.monotone (Fin.zero_le _)
  have uu:∀ i,u i≤t:=fun i=>ut ▸ us.1.monotone (Fin.le_last _)
  have eu:∀ i,A+(u i-A)=u i:=fun i=>Ordinal.add_sub_cancel_of_le (ax.trans ((xy.trans yz).le.trans (ul i)))
  refine ⟨P3Nested.down hR hn fork ax (fun a b aa xa ab bz j j1 jn=>shift a b aa xa ab (bz.trans zt) j j1 jn),
    ⟨fun i=>u i-A,⟨?_,?_⟩,congrArg (fun a=>a-A) uz,congrArg (fun a=>a-A) ut⟩,
    (shift x t ax le_rfl (xy.le.trans (yz.le.trans zt)) le_rfl 1 le_rfl (by omega)).1 one⟩
  · intro i j ij
    exact (add_lt_add_iff_left A).1 (by simp only [eu];exact us.1 ij)
  · intro i j r d
    have rel:=us.2 i j r d
    have xu:x≤u i:=(xy.trans yz).le.trans (ul i)
    exact (shift _ _ (ax.trans xu) xu (rowsN_le hR (by omega) rel) (uu j) _ (by omega) (by omega)).1 rel

theorem P3Glued.shift_wall (hR:presents (·≤n) false R) (hn:2≤n)
    (T:P3Glued R n q p D E x y z t) (hw:Wall (R 1) A) (ax:A≤x):
    P3Glued R n q p D E (x-A) (y-A) (z-A) (t-A) := by
  apply P3Glued.down hR hn T ax
  intro a b Aa _ ab _ j j1 jn
  have ea:=Ordinal.add_sub_cancel_of_le Aa
  have eb:=Ordinal.add_sub_cancel_of_le (Aa.trans ab)
  have eq: a-A≤b-A:=(add_le_add_iff_left A).1 (by rwa [ea,eb])
  simpa only [ea,eb] using hardWall_shiftN hR hn hw eq j1 jn

theorem P3Glued.shift_min (hR:presents (·≤n) false R) (hn:2≤n)
    (T:P3Glued R n q p D E x y z t) (hm:Min1 (R 1) A) (ax:A<x):
    P3Glued R n q p D E (x-A) (y-A) (z-A) (t-A) := by
  apply P3Glued.down hR hn T ax.le
  intro a b Aa xa ab _ j j1 jn
  have ea:=Ordinal.add_sub_cancel_of_le Aa
  have eb:=Ordinal.add_sub_cancel_of_le (Aa.trans ab)
  have eq: a-A≤b-A:=(add_le_add_iff_left A).1 (by rwa [ea,eb])
  have ap:0<a-A:=(add_lt_add_iff_left A).1 (by rw [add_zero,ea];exact ax.trans_le xa)
  simpa only [ea,eb] using min1_shiftN_iff hR hn hm ap eq j1 jn

theorem P3Glued.p3 (T:P3Glued R n q p D E x y z t):HasP3 R x:=
  ⟨y,z,T.bounds.1,T.bounds.2.1,T.1.1.1,T.1.2.2⟩

#print axioms P3Glued.down
#print axioms P3Glued.shift_wall
#print axioms P3Glued.shift_min
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
