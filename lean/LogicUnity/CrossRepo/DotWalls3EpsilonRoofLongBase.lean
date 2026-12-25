import LogicUnity.CrossRepo.DotWalls3EpsilonRoofSelfAbsorb
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RoadWalls3EpsLaw Walls3LocalizedIsoReflection
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H:O}
local notation "P" => L*ω+L
local notation "Q" => P*ω

/-- Long base at self-depth: all earlier ordinary blocks are
available, and the first cap is absorbed by the true roof. -/
structure LongBase (R:Rows) (n:ℕ) (L H:O):Prop where
  base:Base R n L
  one:R 1 L H
  omega:R 1 (L*ω) H
  absorb:L*ω+L+H=H
  top:L*ω+L < H
  long:(L*ω+L)*ω≤H
  greatest:∀ z,R 1 L z→z≤H

namespace LongBase
theorem pos (B:LongBase R n L H):0 < P:=B.base.pos.trans (B.base.L_lt_top.trans_le le_self_add)
theorem period_lt (B:LongBase R n L H) (m:ℕ):P*(m:O) < Q:=
  (mul_lt_mul_iff_right₀ B.pos).2 (natCast_lt_omega0 m)
theorem period_absorb (B:LongBase R n L H) (m:ℕ):P*(m:O)+H=H:=by
  induction m with
  | zero=>simp
  | succ m ih=>rw [show P*((m+1:ℕ):O)=P+P*(m:O) from mul_succ_left P m,add_assoc,ih,B.absorb]
theorem L_absorb (B:LongBase R n L H):L+H=H:=le_antisymm
  ((add_le_add (B.base.L_lt_top.le.trans le_self_add) (le_rfl:H≤H)).trans_eq B.absorb) le_add_self

theorem finite_absorb (B:LongBase R n L H) (m:ℕ):L*(m:O)+H=H:=by
  have la:L+H=H:=le_antisymm ((add_le_add (B.base.L_lt_top.le.trans le_self_add) (le_rfl:H≤H)).trans_eq B.absorb) le_add_self
  induction m with
  | zero=>simp
  | succ m ih=>rw [show L*((m+1:ℕ):O)=L+L*(m:O) from mul_succ_left L m,add_assoc,ih,la]

theorem root_reach (B:LongBase R n L H) (m:ℕ):R 1 (L*((m+1:ℕ):O)) H:=by
  have LH:L≤H:=(rowsN_laws1 B.base.hR B.base.n1).le B.one
  have h:= (B.base.up m B.base.pos LH le_rfl B.base.n1).2 B.one
  rw [B.finite_absorb m] at h
  rwa [mul_succ_right L m]

/-- Within the first period, every point that can see past
the first omega boundary is a universally reaching root. -/
theorem before_omega_reaches (B:LongBase R n L H) {x:O} (xQ:x < L*ω) (T:R 1 x (L*ω)):R 1 x H:=by
  rcases lt_or_ge x L with low|high
  · exact False.elim (B.base.m x low ((rowsN_laws1 B.base.hR B.base.n1).between T low.le B.base.L_lt_top.le))
  obtain ⟨s,fit,eq⟩:=Site.site_of_point B.base high (xQ.le.trans le_self_add)
  cases s with
  | finite m a =>
    change L*((m+1:ℕ):O)+a=x at eq
    change a < L at fit
    have nx:x < L*((m+2:ℕ):O):=eq ▸ Site.fin_upper m fit
    have row:R 1 (L*((m+1:ℕ):O)+a) (L*((m+2:ℕ):O)):=
      eq.symm ▸ ((rowsN_laws1 B.base.hR B.base.n1).between T nx.le (B.base.mul_lt (m+2)).le)
    obtain ⟨az,_⟩:=(Base.finite_block_next_type B.base m fit le_rfl B.base.n1).mp row
    rw [az,add_zero] at eq
    exact eq ▸ B.root_reach m
  | tail a=>exact False.elim (xQ.not_ge (eq ▸ le_self_add))
  | cap=>exact False.elim (xQ.not_ge (eq ▸ le_self_add))

theorem period_reaches (B:LongBase R n L H) {x:O} (xP:x < P) (T:R 1 x P):R 1 x H:=by
  rcases lt_trichotomy x (L*ω) with low|rfl|high
  · exact B.before_omega_reaches low ((rowsN_laws1 B.base.hR B.base.n1).between T low.le le_self_add)
  · exact B.omega
  · obtain ⟨a,rfl⟩:=exists_add_of_le high.le
    have ap:0 < a:=by simpa using high
    have al:a < L:=(add_lt_add_iff_left _).1 xP
    exact False.elim (Base.after_root_cap_type B.base ap al le_rfl B.base.n1 T)

theorem period_cross (B:LongBase R n L H) (m:ℕ):
    ∀ x < P*(m:O),∀ y,P*(m:O)≤y→R 1 x y→R 1 x H:=by
  induction m with
  | zero=>intro x h;simp at h
  | succ m ih=>
    intro x hx y hy T
    rw [show P*((m+1:ℕ):O)=P+P*(m:O) from mul_succ_left P m] at hx hy
    rcases lt_or_ge x P with low|high
    · exact B.period_reaches low ((rowsN_laws1 B.base.hR B.base.n1).between T low.le (le_self_add.trans hy))
    · obtain ⟨a,rfl⟩:=exists_add_of_le high
      obtain ⟨b,rfl⟩:=exists_add_of_le (le_self_add.trans hy)
      have al:a < P*(m:O):=(add_lt_add_iff_left _).1 hx
      have bl:P*(m:O)≤b:=(add_le_add_iff_left _).1 hy
      have r:=ih a al b bl ((global_postcap_shift B.base (al.le.trans bl) le_rfl B.base.n1).1 T)
      have ha:a≤H:=(rowsN_laws1 B.base.hR B.base.n1).le r
      have out: R 1 (P+a) (P+H):=(global_postcap_shift B.base ha le_rfl B.base.n1).2 r
      rwa [B.absorb] at out

/-- A cofinal period block gives exact signed reflection at
Q=P·ω all the way to the actual old roof H. -/
theorem second_root_reaches (B:LongBase R n L H) : R 1 Q H := by
  classical
  apply (rows1_iff_isoReflects B.base.hR B.base.n1 B.long).mpr
  intro X Y xL yL
  have allX:∃ m:ℕ,∀ x∈X,x < P*(m:O):=by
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
    (fun y h=>⟨B.base.L_lt_top.le.trans (le_self_add.trans ((Ordinal.le_mul_left P omega0_pos).trans (yL y h).1)),(yL y h).2⟩)
  simp only [Finset.empty_union] at gi
  let A:=P*((m+1:ℕ):O)
  let f (x:O):=if x < Q then x else A+g x
  have xF:∀ x∈X,f x=x:=fun x h=>if_pos (xL x h)
  have yF:∀ y∈Y,f y=A+g y:=fun y h=>if_neg (yL y h).1.not_gt
  have yfQ:∀ y∈Y,f y < Q:=by
    intro y hy
    rw [yF _ hy]
    have gp:g y < P:=(gL _ hy).trans (B.base.L_lt_top.trans_le le_self_add)
    exact ((add_lt_add_iff_left _).2 gp).trans_le (by rw [←mul_succ_right P (m+1)];exact (B.period_lt (m+2)).le)
  have ym:∀ y∈Y,P*(m:O) < f y:=fun y hy=>by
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
          exact (rowsN_laws1 B.base.hR B.base.n1).between (B.period_cross m x (hm _ hx) _ (ym _ hy).le T) xy.le (yL y hy).2.le
        · intro T
          exact (rowsN_laws1 B.base.hR B.base.n1).between (B.period_cross m x (hm _ hx) y ((B.period_lt m).le.trans (yL y hy).1) T)
            ((hm _ hx).trans (ym _ hy)).le ((yfQ y hy).le.trans B.long)
      · exact iff_of_false (fun T=>cap_mult_cut B.base m x (hm _ hx) _ (ym _ hy) (rowsN_mono B.base.hR (by decide) (by omega) jn T))
          (fun T=>cap_omega_cut B.base x (xL _ hx) y (yL _ hy).1 (rowsN_mono B.base.hR (by decide) (by omega) jn T))
  · rcases Finset.mem_union.mp hy with hy|hy
    · exact False.elim (((yL x hx).1.trans_lt xy).not_gt (xL y hy))
    · rw [yF _ hx,yF _ hy]
      have lt:=gi.1 hx hy xy
      exact ⟨(add_lt_add_iff_left _).2 lt,fun j j1 jn=>(cap_shift_mul B.base (m+1) lt.le j1 jn).trans (gi.2 _ hx _ hy j j1 jn)⟩
end LongBase

variable {i:O}
local notation "S" => canon (· ≤ n) false
local notation "C" => coreBoundN n
local notation "I" => thetaB S C
local notation "w" => lhB S C
local notation "k" => kappaB S C

theorem long_base_of_self_depth (hn:2≤n) (hi:i < I) (earlier:∀ j < i,w j∈canonicalRange n)
    (H:TransDepth i i):LongBase S n (k i) (w i):=by
  have B:=epsilon_base hn hi (transDepth_eps H) earlier
  have ⟨eq,reach⟩:=self_depth_absorb hn hi earlier H
  have top:=self_depth_roof_strict_omega hn hi earlier H
  have one:1≤n:=by omega
  refine ⟨B,(kappaB_spec (presents_canon _ _) one hi).2.1,reach,eq,?_,top.le,(kappaB_spec (presents_canon _ _) one hi).2.2⟩
  have hP:0 < k i*ω+k i:=B.pos.trans (B.L_lt_top.trans_le le_self_add)
  have lt:=((mul_lt_mul_iff_right₀ hP).2 one_lt_omega0).trans top
  simpa using lt

#print axioms LongBase.period_cross
#print axioms LongBase.second_root_reaches
#print axioms long_base_of_self_depth
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
