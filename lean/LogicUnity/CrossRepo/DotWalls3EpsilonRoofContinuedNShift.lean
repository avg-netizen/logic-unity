import LogicUnity.CrossRepo.DotWalls3EpsilonRoofContinuedN
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal
variable {R:Rows} {n q d:ℕ} {D:PosDemand n q} {x y z A L:O}

theorem ContinuedN.down (hR:presents (·≤n) false R) (hn:2≤n) (dp:0<d)
    (T:ContinuedN R n q D d x y z) (ax:A≤x)
    (shift:∀ a b,A≤a→x≤a→a≤b→b≤z→∀ j,1≤j→j≤n→(R j a b↔R j (a-A) (b-A))) :
    ContinuedN R n q D d (x-A) (y-A) (z-A) := by
  have C:=T.toContinued dp
  have H:=Continued.down hR hn C ax shift
  refine ⟨H.1,?_,H.2.2⟩
  have ey:=Ordinal.add_sub_cancel_of_le (ax.trans C.bounds.1.le)
  have ez:=Ordinal.add_sub_cancel_of_le (ax.trans (C.bounds.1.trans C.bounds.2).le)
  exact (add_le_add_iff_left A).1 (by rw [←add_assoc,ey,ez];exact T.2.1)

theorem ContinuedN.shift_wall (hR:presents (·≤n) false R) (hn:2≤n) (dp:0<d)
    (T:ContinuedN R n q D d x y z) (hw:Wall (R 1) A) (ax:A≤x):
    ContinuedN R n q D d (x-A) (y-A) (z-A) := by
  apply ContinuedN.down hR hn dp T ax
  intro a b Aa _ ab _ j j1 jn
  have ea:=Ordinal.add_sub_cancel_of_le Aa
  have eb:=Ordinal.add_sub_cancel_of_le (Aa.trans ab)
  have eq: a-A≤b-A:=(add_le_add_iff_left A).1 (by rwa [ea,eb])
  simpa only [ea,eb] using hardWall_shiftN hR hn hw eq j1 jn

theorem ContinuedN.shift_min (hR:presents (·≤n) false R) (hn:2≤n) (dp:0<d)
    (T:ContinuedN R n q D d x y z) (hm:Min1 (R 1) A) (ax:A<x):
    ContinuedN R n q D d (x-A) (y-A) (z-A) := by
  apply ContinuedN.down hR hn dp T ax.le
  intro a b Aa xa ab _ j j1 jn
  have ea:=Ordinal.add_sub_cancel_of_le Aa
  have eb:=Ordinal.add_sub_cancel_of_le (Aa.trans ab)
  have eq: a-A≤b-A:=(add_le_add_iff_left A).1 (by rwa [ea,eb])
  have ap:0<a-A:=(add_lt_add_iff_left A).1 (by rw [add_zero,ea];exact ax.trans_le xa)
  simpa only [ea,eb] using min1_shiftN_iff hR hn hm ap eq j1 jn

/-- A longer continuation cannot be placed in a roof with a
strictly shorter finite tail, except by shifting wholly into
its original base. The proof is independent of d and m. -/
theorem continuedN_inside_base (B:Base R n L) {m:ℕ} (md:m<d)
    (T:ContinuedN R n q D d x y z) (lx:L≤x) (zz:z≤L*ω+L+(m:O)):
    ∃ x' y' z',z'<L∧ContinuedN R n q D d x' y' z' := by
  have dp:0<d:=by omega
  have C:=T.toContinued dp
  have xy:=C.bounds.1;have yz:=C.bounds.2
  have xcap:x<L*ω+L:=by
    by_contra! low
    obtain ⟨a,ea⟩:=exists_add_of_le low
    have am:a≤(m:O):=(add_le_add_iff_left _).1 (ea ▸ ((xy.trans yz).le.trans zz))
    obtain ⟨r,er⟩:=Ordinal.lt_omega0.1 (am.trans_lt (Ordinal.natCast_lt_omega0 m))
    have eq:L*ω+L+(r:O)=x:=by rw [←er,←ea]
    exact no_finite_tail_source B (eq.symm ▸ (xy.trans yz)) (eq.symm ▸ T.2.2)
  obtain ⟨site,fit,eq⟩:=Site.site_of_point B lx xcap.le
  cases site with
  | finite k a =>
    change a<L at fit
    let A:=L*((k+1:ℕ):O)
    let H:=L*((k+2:ℕ):O)
    change A+a=x at eq
    have Ax:A≤x:=eq ▸ le_self_add
    have xH:x<H:=eq ▸ Site.fin_upper k fit
    have yH:y<H:=by
      by_contra! no
      exact B.cut (k+2) x xH y no T.1.1
    have AH:H=A+L:=mul_succ_right L (k+1)
    have a0:0<a:=by
      by_contra! na
      have az:a=0:=le_antisymm na zero_le
      have xA:x=A:=by simpa [az] using eq.symm
      obtain ⟨b,eb⟩:=exists_add_of_le (Ax.trans xy.le)
      have bp:0<b:=by simpa [xA,eb] using xy
      have bL:b<L:=(add_lt_add_iff_left _).mp (by rw [←AH,←eb];exact yH)
      have h:R 2 A (A+b):=by rw [←eb,←xA];exact T.1.1
      exact (by omega:¬(2:ℕ)=1) ((Base.finite_block_root_type B k bp (bL.trans B.L_lt_top) (by decide) B.hn).mp h)
    have zH:z<H:=by
      by_contra! no
      have h:R 1 (A+a) H:=eq.symm ▸ (rowsN_laws1 B.hR B.n1).between T.2.2 xH.le no
      exact a0.ne' ((Base.finite_block_next_type B k fit le_rfl B.n1).mp h).1
    have zL:z-A<L:=(add_lt_add_iff_left A).1 (by rwa [Ordinal.add_sub_cancel_of_le (Ax.trans (xy.trans yz).le),←AH])
    refine ⟨x-A,y-A,z-A,zL,ContinuedN.down B.hR B.hn dp T Ax ?_⟩
    intro u v Au xu uv vz j j1 jn
    have eu:=Ordinal.add_sub_cancel_of_le Au
    have ev:=Ordinal.add_sub_cancel_of_le (Au.trans uv)
    have up:0<u-A:=(add_lt_add_iff_left A).1 (by rw [add_zero,eu];exact (lt_add_of_pos_right _ a0).trans_le (eq.symm ▸ xu))
    have le:u-A≤v-A:=(add_le_add_iff_left A).1 (by rwa [eu,ev])
    have Q:=B.up (k+1) up le j1 jn
    change R j (A+(u-A)) (A+(v-A)) ↔ R j (u-A) (v-A) at Q
    simpa only [eu,ev] using Q
  | tail a =>
    change a<L at fit
    let A:=L*ω
    change A+a=x at eq
    have Ax:A≤x:=eq ▸ le_self_add
    have ycap:y≤L*ω+L:=by
      by_contra! high
      obtain ⟨b,eb⟩:=exists_add_of_le high.le
      have bm:b≤(m:O):=(add_le_add_iff_left _).1 (eb ▸ yz.le.trans zz)
      have bp:0<b:=by simpa [eb] using high
      obtain ⟨r,er⟩:=Ordinal.lt_omega0.1 (bm.trans_lt (Ordinal.natCast_lt_omega0 m))
      have rp:0<r:=by exact_mod_cast (er ▸ bp)
      obtain ⟨s,rfl⟩:=Nat.exists_eq_succ_of_ne_zero rp.ne'
      have sy:y=L*ω+L+(s:O)+1:=by rw [eb,er];exact cap_nat_succ _ _
      exact no_succ_target B (sy ▸ xy) (sy ▸ T.1.1)
    have a0:0<a:=by
      by_contra! na
      have az:a=0:=le_antisymm na zero_le
      have xA:x=A:=by simpa [az] using eq.symm
      obtain ⟨b,eb⟩:=exists_add_of_le (Ax.trans xy.le)
      have bp:0<b:=by simpa [xA,eb] using xy
      have bL:b≤L:=(add_le_add_iff_left _).mp (by rw [←eb];exact ycap)
      have h:R 2 A (A+b):=by rw [←eb,←xA];exact T.1.1
      obtain bad|⟨_,bl⟩:=(Base.root_top_type B bp bL (by decide:1≤2) B.hn).mp h
      · omega
      have cy:y=L*ω+L:=by simpa [bl] using eb
      have g:(d:O)≤(m:O):=(add_le_add_iff_left _).mp (cy ▸ T.2.1 |>.trans zz)
      exact md.not_ge (by exact_mod_cast g)
    have zcap:z<L*ω+L:=by
      by_contra! no
      have h:= (rowsN_laws1 B.hR B.n1).between T.2.2 xcap.le no
      exact Base.after_root_cap_type B a0 fit le_rfl B.n1 (eq.symm ▸ h)
    have zL:z-A<L:=(add_lt_add_iff_left A).1 (by rwa [Ordinal.add_sub_cancel_of_le (Ax.trans (xy.trans yz).le)])
    refine ⟨x-A,y-A,z-A,zL,ContinuedN.down B.hR B.hn dp T Ax ?_⟩
    intro u v Au xu uv vz j j1 jn
    have eu:=Ordinal.add_sub_cancel_of_le Au
    have ev:=Ordinal.add_sub_cancel_of_le (Au.trans uv)
    have up:0<u-A:=(add_lt_add_iff_left A).1 (by rw [add_zero,eu];exact (lt_add_of_pos_right _ a0).trans_le (eq.symm ▸ xu))
    have le:u-A≤v-A:=(add_le_add_iff_left A).1 (by rwa [eu,ev])
    have vl:v-A≤L:=(add_le_add_iff_left A).1 (by rw [ev];exact vz.trans zcap.le)
    have Q:=B.shift_top up le vl j1 jn
    change R j (A+(u-A)) (A+(v-A)) ↔ R j (u-A) (v-A) at Q
    simpa only [eu,ev] using Q
  | cap => exact False.elim (xcap.ne eq.symm)

#print axioms ContinuedN.down
#print axioms continuedN_inside_base
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
