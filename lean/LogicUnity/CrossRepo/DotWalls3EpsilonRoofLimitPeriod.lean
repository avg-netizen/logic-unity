import LogicUnity.CrossRepo.DotWalls3EpsilonRoofFiniteMissing
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw
open Walls3LocalizedIsoReflection Walls3IsoCoreDownwardCofinal Walls3LaneTopType
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H:O}

/-- At a common fixed index all finite periods coexist at
one actual roof H. The limit of their cap positions is the
next natural root, not another finite period. -/
structure LimitPeriods (R:Rows) (n:ℕ) (L H:O):Prop where
  all:∀ r:ℕ,ForkPeriod R n L H (finitePeriod L r) (r+1)

noncomputable def limitRoot (L:O):O:=⨆ r:ℕ,finitePeriod L r
namespace LimitPeriods
theorem base (B:LimitPeriods R n L H):Base R n L:=(B.all 0).period.base
theorem grow (B:LimitPeriods R n L H) (r:ℕ):finitePeriod L r < finitePeriod L (r+1):=
  (by simpa using (mul_lt_mul_iff_right₀ (B.all r).period.pos).2 (show (1:O)<ω from one_lt_omega0) : finitePeriod L r < finitePeriod L r*ω).trans_le
    (show finitePeriod L r*ω≤finitePeriod L (r+1) from le_self_add)
theorem strictMono (B:LimitPeriods R n L H):StrictMono (finitePeriod L):=
  strictMono_nat_of_lt_succ B.grow
theorem period_lt (B:LimitPeriods R n L H) (r:ℕ):finitePeriod L r < limitRoot L:=
  (B.grow r).trans_le (Ordinal.le_iSup _ (r+1))
theorem cofinal (B:LimitPeriods R n L H) {a:O} (ha:a < limitRoot L):∃ r:ℕ,a < finitePeriod L r:=
  Ordinal.lt_iSup_iff.mp ha
theorem LH (B:LimitPeriods R n L H):L≤H:=rowsN_le B.base.hR B.base.n1 (B.all 0).period.one
theorem QH (B:LimitPeriods R n L H):limitRoot L≤H:=Ordinal.iSup_le fun r=>le_self_add.trans_eq (B.all r).period.absorb
theorem LQ (B:LimitPeriods R n L H):L < limitRoot L:=(B.all 0).period.LP.trans_lt (B.period_lt 0)
theorem pos (B:LimitPeriods R n L H):0 < limitRoot L:=B.base.pos.trans B.LQ
theorem add_lt (B:LimitPeriods R n L H) {a b:O} (ha:a < limitRoot L) (hb:b < limitRoot L):
    a+b < limitRoot L:=by
  obtain ⟨m,hm⟩:=B.cofinal ha
  obtain ⟨k,hk⟩:=B.cofinal hb
  let r:=max m k
  have ar:a≤finitePeriod L r:=hm.le.trans (B.strictMono.monotone (le_max_left _ _))
  have br:b≤finitePeriod L r:=hk.le.trans (B.strictMono.monotone (le_max_right _ _))
  have h:a+b≤finitePeriod L r+finitePeriod L r:=add_le_add ar br
  have lt:finitePeriod L r+finitePeriod L r < finitePeriod L r*ω:=by
    have h:finitePeriod L r*((2:ℕ):O)< finitePeriod L r*ω:=(mul_lt_mul_iff_right₀ (B.all r).period.pos).2 (natCast_lt_omega0 2)
    simpa only [show (2:ℕ)=1+1 by decide,Nat.cast_add,Nat.cast_one,mul_add,mul_one] using h
  exact (h.trans_lt (lt.trans_le (show finitePeriod L r*ω≤finitePeriod L (r+1) from le_self_add))).trans (B.period_lt _)
theorem succLimit (B:LimitPeriods R n L H):Order.IsSuccLimit (limitRoot L):=by
  refine Ordinal.isSuccLimit_iff.2 ⟨B.pos.ne',fun a cov=>?_⟩
  obtain ⟨r,ha⟩:=B.cofinal cov.lt
  exact (cov.2 ha (B.period_lt r))
theorem incoming (B:LimitPeriods R n L H):∀ x < limitRoot L,∀ y,limitRoot L≤y→¬R 2 x y:=by
  intro x xQ y yQ rel
  obtain ⟨r,hx⟩:=B.cofinal xQ
  let P:=finitePeriod L r
  have py:P < y:=(B.period_lt r).trans_le yQ
  have e:P+(y-P)=y:=Ordinal.add_sub_cancel_of_le py.le
  have lt:y < P+(y-P+1):=by rw [←add_assoc,e];exact lt_add_one _
  exact (B.all r).period.cut (y-P+1) x hx.le y py lt rel
theorem not_wall (B:LimitPeriods R n L H):¬HardWall R (limitRoot L):=by
  have reach:=rowOne_succ_of_noRowTwoPred B.base.hR B.base.hn B.pos
    (fun x hx=>⟨Order.succ x,Order.lt_succ _,B.succLimit.succ_lt hx⟩)
    (fun x hx=>B.incoming x hx _ le_rfl)
  exact fun h=>h _ le_rfl _ (lt_add_one _) reach

theorem profile (B:LimitPeriods R n L H):CrossProfile R n (limitRoot L) H:=by
  refine ⟨fun x hx y hy yh=>⟨?_,fun T=>(rowsN_laws1 B.base.hR B.base.n1).between T (hx.le.trans hy) yh⟩,B.incoming⟩
  intro T
  obtain ⟨r,hx⟩:=B.cofinal hx
  exact (B.all r).period.reaches x hx ((rowsN_laws1 B.base.hR B.base.n1).between T hx.le ((B.period_lt r).le.trans hy))

theorem reach (B:LimitPeriods R n L H):R 1 (limitRoot L) H:=by
  classical
  apply (rows1_iff_isoReflects B.base.hR B.base.n1 B.QH).mpr
  intro X Y xQ yQ
  have allX:∃ r:ℕ,∀ x∈X,x < finitePeriod L r:=by
    induction X using Finset.induction_on with
    | empty=>exact ⟨0,by simp⟩
    | @insert a X _ ih=>
      obtain ⟨r,hr⟩:=ih (fun t ht=>xQ t (Finset.mem_insert_of_mem ht))
      obtain ⟨k,hk⟩:=B.cofinal (xQ a (Finset.mem_insert_self _ _))
      refine ⟨max r k,fun t ht=>?_⟩
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact hk.trans_le (B.strictMono.monotone (le_max_right _ _))
      · exact (hr t ht).trans_le (B.strictMono.monotone (le_max_left _ _))
  obtain ⟨r,hr⟩:=allX
  let P:=finitePeriod L r
  have D:Period R n L H P:=(B.all r).period
  obtain ⟨g,gi,_,gL⟩:=(rows1_iff_isoReflects B.base.hR B.base.n1 B.LH).mp D.one ∅ Y (by simp)
    (fun y h=>⟨B.LQ.le.trans (yQ y h).1,(yQ y h).2⟩)
  simp only [Finset.empty_union] at gi
  let f (x:O):=if x < limitRoot L then x else P*(2:O)+g x
  have xf:∀ x∈X,f x=x:=fun x hx=>if_pos (xQ x hx)
  have yf:∀ y∈Y,f y=P*(2:O)+g y:=fun y hy=>if_neg (yQ y hy).1.not_gt
  have fq:∀ y∈Y,f y < limitRoot L:=fun y hy=>by rw [yf y hy];exact B.add_lt (by rw [show (2:O)=1+1 by norm_num,mul_add,mul_one];exact B.add_lt (B.period_lt r) (B.period_lt r)) ((gL y hy).trans B.LQ)
  have fp:∀ y∈Y,P < f y:=fun y hy=>by rw [yf y hy];exact (by simpa using (mul_lt_mul_iff_right₀ D.pos).2 (show (1:O)<2 by norm_num) : P < P*(2:O)).trans_le le_self_add
  have cross:∀ x < P,∀ y,P≤y→y≤H→(R 1 x y↔R 1 x H):=by
    intro x hx y py yh
    exact ⟨fun T=>D.reaches x hx ((rowsN_laws1 B.base.hR B.base.n1).between T hx.le py),
      fun T=>(rowsN_laws1 B.base.hR B.base.n1).between T (hx.le.trans py) yh⟩
  refine ⟨f,iso_of_pairs B.base.hR ?_,xf,fq⟩
  intro x hx y hy xy
  rcases Finset.mem_union.mp hx with hx|hx
  · rcases Finset.mem_union.mp hy with hy|hy
    · rw [xf _ hx,xf _ hy];exact ⟨xy,fun _ _ _=>Iff.rfl⟩
    · rw [xf _ hx]
      refine ⟨(hr x hx).trans_le (fp y hy).le,fun j j1 jn=>?_⟩
      rcases j1.eq_or_lt with rfl|jr
      · exact (cross x (hr _ hx) _ (fp _ hy).le ((fq _ hy).le.trans B.QH)).trans
          (B.profile.one _ (xQ _ hx) _ (yQ _ hy).1 (yQ _ hy).2.le).symm
      · have no:¬R 2 x (f y):=by
          intro T
          have py:=fp y hy
          have ey:P+(f y-P)=f y:=Ordinal.add_sub_cancel_of_le py.le
          exact D.cut (f y-P+1) x (hr x hx).le _ py (by rw [←add_assoc,ey];exact lt_add_one _) T
        exact iff_of_false (fun T=>no (rowsN_mono B.base.hR (by decide) (by omega) jn T))
          (fun T=>B.incoming x (xQ _ hx) y (yQ _ hy).1 (rowsN_mono B.base.hR (by decide) (by omega) jn T))
  · rcases Finset.mem_union.mp hy with hy|hy
    · exact False.elim (((yQ x hx).1.trans_lt xy).not_gt (xQ y hy))
    · rw [yf _ hx,yf _ hy]
      have lt:=gi.1 hx hy xy
      exact ⟨(add_lt_add_iff_left _).2 lt,fun j j1 jn=>(show R j (P*(2:O)+g x) (P*(2:O)+g y)↔_ from by simpa using D.shift_mul 2 lt.le j1 jn).trans (gi.2 _ hx _ hy j j1 jn)⟩

#print axioms incoming
#print axioms not_wall
end LimitPeriods
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
