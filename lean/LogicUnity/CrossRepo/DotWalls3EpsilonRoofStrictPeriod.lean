import LogicUnity.CrossRepo.DotWalls3EpsilonRoofInfiniteFork
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw
open Walls3LocalizedIsoReflection Walls3IsoCoreDownwardCofinal Walls3LaneTopType
open RnCarlsonRecurrence (NoRow2Across)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open scoped Ordinal
variable {R:Rows} {n r:ℕ} {L H P:O}

/-- Strict crossing period boundary. A source is permitted to reach the boundary itself but stop there; genuine crossing still forces reach to H. -/
structure StrictPeriod (R:Rows) (n:ℕ) (L H P:O):Prop where
  base:Base R n L
  one:R 1 L H
  greatest:∀ z,R 1 L z→z≤H
  LP:L≤P
  absorb:P+H=H
  shift:∀ a b,a≤b→∀ j,1≤j→j≤n→(R j (P+a) (P+b)↔R j a b)
  cut:∀ γ,NoRow2Across R P γ
  reaches:∀ x<P,∀ y,P<y→R 1 x y→R 1 x H

namespace StrictPeriod
theorem pos (B:StrictPeriod R n L H P):0<P:=B.base.pos.trans_le B.LP
theorem period_lt (B:StrictPeriod R n L H P) (m:ℕ):P*(m:O)<P*ω:=
  (mul_lt_mul_iff_right₀ B.pos).2 (natCast_lt_omega0 m)
theorem shift_mul (B:StrictPeriod R n L H P) (m:ℕ) {a b:O} (ab:a≤b)
    {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (P*(m:O)+a) (P*(m:O)+b)↔R j a b:=by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [show P*((m+1:ℕ):O)=P+P*(m:O) from mul_succ_left P m]
    have h:=(B.shift _ _ ((add_le_add_iff_left (P*(m:O))).2 ab) _ j1 jn).trans ih
    simpa only [←add_assoc] using h

theorem absorb_mul (B:StrictPeriod R n L H P) (m:ℕ):P*(m:O)+H=H:=by
  induction m with
  | zero=>simp
  | succ m ih=>rw [show P*((m+1:ℕ):O)=P+P*(m:O) from mul_succ_left P m,add_assoc,ih,B.absorb]
theorem omega_bound (B:StrictPeriod R n L H P):P*ω≤H:=by
  rw [←iSup_natCast,Ordinal.mul_iSup];exact Ordinal.iSup_le fun m=>le_self_add.trans_eq (B.absorb_mul m)
theorem cut_mul (B:StrictPeriod R n L H P) (m:ℕ):
    ∀ x<P*(m:O),∀ y,P*(m:O)<y→¬R 2 x y:=by
  induction m with
  | zero=>intro x hx;simp at hx
  | succ m ih=>
    intro x hx y hy T
    rw [show P*((m+1:ℕ):O)=P+P*(m:O) from mul_succ_left P m] at hx hy
    rcases lt_or_ge x P with low|high
    · have cy:P<y:=le_self_add.trans_lt hy
      have ye:P+(y-P)=y:=Ordinal.add_sub_cancel_of_le cy.le
      have yy:y<P+(y-P+1):=calc
        y=P+(y-P):=ye.symm
        _<P+(y-P+1):=(add_lt_add_iff_left _).2 (lt_add_one _)
      exact B.cut (y-P+1) x low.le y cy yy T
    · obtain ⟨a,rfl⟩:=exists_add_of_le high
      obtain ⟨b,rfl⟩:=exists_add_of_le (le_self_add.trans hy.le)
      have al:a<P*(m:O):=(add_lt_add_iff_left _).1 hx
      have bl:P*(m:O)<b:=(add_lt_add_iff_left _).1 hy
      exact ih a al b bl ((B.shift _ _ (al.le.trans bl.le) _ (by decide) B.base.hn).1 T)
theorem omega_cut (B:StrictPeriod R n L H P):
    ∀ x<P*ω,∀ y,P*ω≤y→¬R 2 x y:=by
  intro x hx y hy
  obtain ⟨m,hm⟩:=lt_mul_nat hx
  exact B.cut_mul m x hm y ((B.period_lt m).trans_le hy)
theorem omega_not_wall (B:StrictPeriod R n L H P):¬HardWall R (P*ω):=by
  have lim:Order.IsSuccLimit (P*ω):=(isNormal_mul_right B.pos).map_isSuccLimit isSuccLimit_omega0
  have reach:=rowOne_succ_of_noRowTwoPred B.base.hR B.base.hn lim.bot_lt
    (fun x hx=>⟨Order.succ x,Order.lt_succ _,lim.succ_lt hx⟩)
    (fun x hx=>B.omega_cut x hx _ le_rfl)
  exact fun h=>h _ le_rfl _ (lt_add_one _) reach
theorem cross_mul (B:StrictPeriod R n L H P) (m:ℕ):
    ∀ x<P*(m:O),∀ y,P*(m:O)<y→R 1 x y→R 1 x H:=by
  induction m with
  | zero=>intro x h;simp at h
  | succ m ih=>
    intro x hx y hy T
    rw [show P*((m+1:ℕ):O)=P+P*(m:O) from mul_succ_left P m] at hx hy
    rcases lt_or_ge x P with low|high
    · exact B.reaches x low y (le_self_add.trans_lt hy) T
    · obtain ⟨a,rfl⟩:=exists_add_of_le high
      obtain ⟨b,rfl⟩:=exists_add_of_le (le_self_add.trans_lt hy).le
      have al:a<P*(m:O):=(add_lt_add_iff_left _).1 hx
      have bl:P*(m:O)<b:=(add_lt_add_iff_left _).1 hy
      have rel:=ih a al b bl ((B.shift _ _ (al.le.trans bl.le) _ le_rfl B.base.n1).1 T)
      have ha:=rowsN_le B.base.hR B.base.n1 rel
      have out: R 1 (P+a) (P+H):=(B.shift _ _ ha _ le_rfl B.base.n1).2 rel
      rwa [B.absorb] at out
theorem omega_profile (B:StrictPeriod R n L H P):CrossProfile R n (P*ω) H :=by
  refine ⟨fun x hx y hy yh=>⟨?_,fun T=>(rowsN_laws1 B.base.hR B.base.n1).between T (hx.le.trans hy) yh⟩,B.omega_cut⟩
  intro T
  obtain ⟨m,hm⟩:=lt_mul_nat hx
  exact B.cross_mul m x hm y ((B.period_lt m).trans_le hy) T

theorem omega_reach (B:StrictPeriod R n L H P):R 1 (P*ω) H:=by
  classical
  apply (rows1_iff_isoReflects B.base.hR B.base.n1 B.omega_bound).mpr
  intro X Y xL yL
  have allX:∃ m:ℕ,∀ x∈X,x<P*(m:O):=by
    induction X using Finset.induction_on with
    | empty=>exact ⟨0,by simp⟩
    | @insert a X _ ih=>
      obtain ⟨m,hm⟩:=ih (fun t ht=>xL t (Finset.mem_insert_of_mem ht))
      obtain ⟨k,hk⟩:=lt_mul_nat (xL a (Finset.mem_insert_self _ _))
      refine ⟨max m k,fun t ht=>?_⟩
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact hk.trans_le (mul_le_mul_right (by exact_mod_cast le_max_right m k) P)
      · exact (hm t ht).trans_le (mul_le_mul_right (by exact_mod_cast le_max_left m k) P)
  obtain ⟨m,hm⟩:=allX
  obtain ⟨g,gi,_,gL⟩:=(rows1_iff_isoReflects B.base.hR B.base.n1
    ((rowsN_laws1 B.base.hR B.base.n1).le B.one)).mp B.one ∅ Y (by simp)
    (fun y h=>⟨B.LP.trans ((Ordinal.le_mul_left P omega0_pos).trans (yL y h).1),(yL y h).2⟩)
  simp only [Finset.empty_union] at gi
  let A:=P*((m+1:ℕ):O)
  let f (x:O):=if x<P*ω then x else A+g x
  have xF:∀ x∈X,f x=x:=fun x h=>if_pos (xL x h)
  have yF:∀ y∈Y,f y=A+g y:=fun y h=>if_neg (yL y h).1.not_gt
  have yfQ:∀ y∈Y,f y<P*ω:=by
    intro y hy
    rw [yF _ hy]
    have gp:g y<P:=(gL _ hy).trans_le B.LP
    exact ((add_lt_add_iff_left _).2 gp).trans_le (by rw [←mul_succ_right P (m+1)];exact (B.period_lt (m+2)).le)
  have ym:∀ y∈Y,P*(m:O)<f y:=by
    intro y hy
    rw [yF _ hy]
    exact ((mul_lt_mul_iff_right₀ B.pos).2 (by exact_mod_cast (Nat.lt_succ_self m))).trans_le le_self_add
  refine ⟨f,iso_of_pairs B.base.hR ?_,xF,yfQ⟩
  intro x hx y hy xy
  rcases Finset.mem_union.mp hx with hx|hx
  · rcases Finset.mem_union.mp hy with hy|hy
    · rw [xF _ hx,xF _ hy];exact ⟨xy,fun _ _ _=>Iff.rfl⟩
    · rw [xF _ hx]
      refine ⟨(hm _ hx).trans (ym _ hy),fun j j1 jn=>?_⟩
      rcases j1.eq_or_lt with rfl|jr
      · constructor
        · intro T
          exact (rowsN_laws1 B.base.hR B.base.n1).between (B.cross_mul m x (hm _ hx) _ (ym _ hy) T) xy.le (yL y hy).2.le
        · intro T
          exact (rowsN_laws1 B.base.hR B.base.n1).between (B.cross_mul m x (hm _ hx) y ((B.period_lt m).trans_le (yL y hy).1) T)
            ((hm _ hx).trans (ym _ hy)).le ((yfQ y hy).le.trans B.omega_bound)
      · exact iff_of_false (fun T=>B.cut_mul m x (hm _ hx) _ (ym _ hy) (rowsN_mono B.base.hR (by decide) (by omega) jn T))
          (fun T=>B.omega_cut x (xL _ hx) y (yL _ hy).1 (rowsN_mono B.base.hR (by decide) (by omega) jn T))
  · rcases Finset.mem_union.mp hy with hy|hy
    · exact False.elim (((yL x hx).1.trans_lt xy).not_gt (xL y hy))
    · rw [yF _ hx,yF _ hy]
      have lt:=gi.1 hx hy xy
      exact ⟨(add_lt_add_iff_left _).2 lt,fun j j1 jn=>(B.shift_mul (m+1) lt.le j1 jn).trans (gi.2 _ hx _ hy j j1 jn)⟩

#print axioms omega_cut
#print axioms omega_not_wall
#print axioms omega_reach
end StrictPeriod
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
