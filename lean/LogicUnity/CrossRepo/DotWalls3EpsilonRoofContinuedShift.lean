import LogicUnity.CrossRepo.DotWalls3EpsilonRoofExtendedDemand
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal
variable {R:Rows} {n q:ℕ} {D:PosDemand n q} {x y z A L:O}

theorem Continued.bounds (T:Continued R n q D x y z):x<y∧y<z:=by
  obtain ⟨⟨_,w,sat,xw,wy⟩,yz,_⟩:=T
  exact ⟨xw.trans_le ((sat.1.monotone (Fin.zero_le _)).trans wy.le),yz⟩

theorem Continued.down (hR:presents (·≤n) false R) (hn:2≤n)
    (T:Continued R n q D x y z) (ax:A≤x)
    (shift:∀ a b,A≤a→x≤a→a≤b→b≤z→∀ j,1≤j→j≤n→(R j a b↔R j (a-A) (b-A))) :
    Continued R n q D (x-A) (y-A) (z-A) := by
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
    fun i=>w i-A,⟨?_,?_⟩,?_,?_⟩,?_,(shift x z ax le_rfl xz.le le_rfl 1 le_rfl (by omega)).1 one⟩
  · intro i j ij
    exact (add_lt_add_iff_left A).1 (by simp only [ew];exact sat.1 ij)
  · intro i j r d
    have rel:=sat.2 i j r d
    exact (shift _ _ (ax.trans (wl i).le) (wl i).le (rowsN_le hR (by omega) rel) ((wu j).trans yz).le _ (by omega) (by omega)).1 rel
  · exact (add_lt_add_iff_left A).1 (by rwa [ex,ew])
  · exact (add_lt_add_iff_left A).1 (by rwa [ew,ey])
  · exact (add_lt_add_iff_left A).1 (by rwa [ey,ez])

theorem Continued.shift_wall (hR:presents (·≤n) false R) (hn:2≤n)
    (T:Continued R n q D x y z) (hw:Wall (R 1) A) (ax:A≤x):
    Continued R n q D (x-A) (y-A) (z-A) := by
  apply Continued.down hR hn T ax
  intro a b Aa _ ab _ j j1 jn
  have ea:=Ordinal.add_sub_cancel_of_le Aa
  have eb:=Ordinal.add_sub_cancel_of_le (Aa.trans ab)
  have eq: a-A≤b-A:=(add_le_add_iff_left A).1 (by rwa [ea,eb])
  simpa only [ea,eb] using hardWall_shiftN hR hn hw eq j1 jn

theorem Continued.shift_min (hR:presents (·≤n) false R) (hn:2≤n)
    (T:Continued R n q D x y z) (hm:Min1 (R 1) A) (ax:A<x):
    Continued R n q D (x-A) (y-A) (z-A) := by
  apply Continued.down hR hn T ax.le
  intro a b Aa xa ab _ j j1 jn
  have ea:=Ordinal.add_sub_cancel_of_le Aa
  have eb:=Ordinal.add_sub_cancel_of_le (Aa.trans ab)
  have eq: a-A≤b-A:=(add_le_add_iff_left A).1 (by rwa [ea,eb])
  have ap:0<a-A:=(add_lt_add_iff_left A).1 (by rw [add_zero,ea];exact ax.trans_le xa)
  simpa only [ea,eb] using min1_shiftN_iff hR hn hm ap eq j1 jn

/-- A genuine three-point continuation of a row-two pair cannot
straddle one of the basic translates, nor use the top pair
at the cap. It shifts into the original base with all its
interior demands intact. -/
theorem continued_inside_base (B:Base R n L) (T:Continued R n q D x y z)
    (lx:L≤x) (zz:z≤L*ω+L) :
    ∃ x' y' z',z'<L∧Continued R n q D x' y' z' := by
  have xy:=T.bounds.1;have yz:=T.bounds.2
  obtain ⟨site,fit,eq⟩:=Site.site_of_point B lx ((xy.trans yz).le.trans zz)
  cases site with
  | finite m a =>
    change a<L at fit
    let A:=L*((m+1:ℕ):O)
    let H:=L*((m+2:ℕ):O)
    change A+a=x at eq
    have Ax:A≤x:=eq ▸ le_self_add
    have xH:x<H:=eq ▸ Site.fin_upper m fit
    have yH:y<H:=by
      by_contra! no
      have h: R 2 (A+a) y:=eq.symm ▸ T.1.1
      exact (by omega: ¬ (2:ℕ)=1) ((Base.finite_cross_type B m fit no (yz.le.trans zz) (by decide) B.hn).mp h).2
    have AH:H=A+L:=mul_succ_right L (m+1)
    have a0:0<a:=by
      by_contra! na
      have az:a=0:=le_antisymm na zero_le
      have xA:x=A:=by simpa [az] using eq.symm
      obtain ⟨b,eb⟩:=exists_add_of_le (Ax.trans xy.le)
      have bp:0<b:=by simpa [xA,eb] using xy
      have bL:b<L:=(add_lt_add_iff_left _).mp (by rw [←AH,←eb];exact yH)
      have h:R 2 A (A+b):=by rw [←eb,←xA];exact T.1.1
      exact (by omega:¬(2:ℕ)=1) ((Base.finite_block_root_type B m bp (bL.trans B.L_lt_top) (by decide) B.hn).mp h)
    have zH:z<H:=by
      by_contra! no
      have h:R 1 (A+a) z:=eq.symm ▸ T.2.2
      exact a0.ne' ((Base.finite_cross_type B m fit no zz le_rfl B.n1).mp h).1
    have zL:z-A<L:=(add_lt_add_iff_left A).1 (by rwa [Ordinal.add_sub_cancel_of_le (Ax.trans (xy.trans yz).le),←AH])
    refine ⟨x-A,y-A,z-A,zL,Continued.down B.hR B.hn T Ax ?_⟩
    intro u v Au xu uv vz j j1 jn
    have eu:=Ordinal.add_sub_cancel_of_le Au
    have ev:=Ordinal.add_sub_cancel_of_le (Au.trans uv)
    have up:0<u-A:=(add_lt_add_iff_left A).1 (by rw [add_zero,eu];exact (lt_add_of_pos_right _ a0).trans_le (eq.symm ▸ xu))
    have le:u-A≤v-A:=(add_le_add_iff_left A).1 (by rwa [eu,ev])
    have Q:=B.up (m+1) up le j1 jn
    change R j (A+(u-A)) (A+(v-A)) ↔ R j (u-A) (v-A) at Q
    simpa only [eu,ev] using Q
  | tail a =>
    change a<L at fit
    let A:=L*ω
    change A+a=x at eq
    have Ax:A≤x:=eq ▸ le_self_add
    have a0:0<a:=by
      by_contra! na
      have az:a=0:=le_antisymm na zero_le
      have xA:x=A:=by simpa [az] using eq.symm
      obtain ⟨b,eb⟩:=exists_add_of_le (Ax.trans xy.le)
      have bp:0<b:=by simpa [xA,eb] using xy
      have bL:b≤L:=(add_le_add_iff_left _).mp (by rw [←eb];exact yz.le.trans zz)
      have h:R 2 A (A+b):=by rw [←eb,←xA];exact T.1.1
      obtain bad|⟨_,bl⟩:=(Base.root_top_type B bp bL (by decide:1≤2) B.hn).mp h
      · omega
      · exact yz.not_ge (by simpa [bl,eb] using zz)
    have zcap:z<L*ω+L:=zz.lt_of_ne (fun e=> Base.after_root_cap_type B a0 fit le_rfl B.n1 (by rw [eq,←e];exact T.2.2))
    have zL:z-A<L:=(add_lt_add_iff_left A).1 (by rwa [Ordinal.add_sub_cancel_of_le (Ax.trans (xy.trans yz).le)])
    refine ⟨x-A,y-A,z-A,zL,Continued.down B.hR B.hn T Ax ?_⟩
    intro u v Au xu uv vz j j1 jn
    have eu:=Ordinal.add_sub_cancel_of_le Au
    have ev:=Ordinal.add_sub_cancel_of_le (Au.trans uv)
    have up:0<u-A:=(add_lt_add_iff_left A).1 (by rw [add_zero,eu];exact (lt_add_of_pos_right _ a0).trans_le (eq.symm ▸ xu))
    have le:u-A≤v-A:=(add_le_add_iff_left A).1 (by rwa [eu,ev])
    have vl:v-A≤L:=(add_le_add_iff_left A).1 (by rw [ev];exact vz.trans zz)
    have Q:=B.shift_top up le vl j1 jn
    change R j (A+(u-A)) (A+(v-A)) ↔ R j (u-A) (v-A) at Q
    simpa only [eu,ev] using Q
  | cap =>
    exact False.elim ((xy.trans yz).not_ge (eq ▸ zz))

#print axioms Continued.down
#print axioms continued_inside_base
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
