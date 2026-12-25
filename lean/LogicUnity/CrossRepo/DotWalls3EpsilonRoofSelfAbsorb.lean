import LogicUnity.CrossRepo.DotWalls3EpsilonRoofGlobalPostcap
import LogicUnity.CrossRepo.DotWalls3EpsilonRoofSelfIndex
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RoadWalls3EpsLaw Walls3LaneTopType
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L:O}
local notation "cap" => L*ω+L

theorem cap_shift_mul (B:Base R n L) (m:ℕ) {a b:O} (ab:a≤b)
    {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (cap*(m:O)+a) (cap*(m:O)+b) ↔ R j a b := by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [show cap*((m+1:ℕ):O)=cap+cap*(m:O) from mul_succ_left cap m]
    have Q:=(global_postcap_shift B ((add_le_add_iff_left (cap*(m:O))).2 ab) j1 jn).trans ih
    simpa only [←add_assoc] using Q

theorem cap_mult_cut (B:Base R n L) (m:ℕ) :
    ∀ x < cap*(m:O),∀ y,cap*(m:O) < y→¬R 2 x y := by
  induction m with
  | zero=>intro x hx;simp at hx
  | succ m ih =>
    intro x hx y hy T
    rw [show cap*((m+1:ℕ):O)=cap+cap*(m:O) from mul_succ_left cap m] at hx hy
    rcases lt_or_ge x cap with low|high
    · have cy:cap < y:=le_self_add.trans_lt hy
      have ye:cap+(y-cap)=y:=Ordinal.add_sub_cancel_of_le cy.le
      have yy:y < cap+(y-cap+1):=calc
        y=cap+(y-cap):=ye.symm
        _ < cap+(y-cap+1):=(add_lt_add_iff_left _).2 (lt_add_one _)
      exact no_rowTwo_across_cap_global B (y-cap+1) x low.le y cy yy T
    · obtain ⟨a,rfl⟩:=exists_add_of_le high
      obtain ⟨b,rfl⟩:=exists_add_of_le (le_self_add.trans hy.le)
      have al:a < cap*(m:O):=(add_lt_add_iff_left _).1 hx
      have bl:cap*(m:O) < b:=(add_lt_add_iff_left _).1 hy
      exact ih a al b bl ((global_postcap_shift B (al.le.trans bl.le) (by decide) B.hn).1 T)

theorem cap_omega_cut (B:Base R n L) :
    ∀ x < cap*ω,∀ y,cap*ω≤y→¬R 2 x y:=by
  intro x hx y hy
  obtain ⟨m,hm⟩:=lt_mul_nat hx
  have p:0 < cap:=B.pos.trans (B.L_lt_top.trans_le le_self_add)
  have ml:cap*(m:O) < cap*ω:=(mul_lt_mul_iff_right₀ p).2 (natCast_lt_omega0 m)
  exact cap_mult_cut B m x hm y (ml.trans_le hy)

theorem cap_omega_not_wall (B:Base R n L):¬HardWall R (cap*ω):=by
  have p:0 < cap:=B.pos.trans (B.L_lt_top.trans_le le_self_add)
  have lim:Order.IsSuccLimit (cap*ω):=(isNormal_mul_right p).map_isSuccLimit isSuccLimit_omega0
  have reach:=rowOne_succ_of_noRowTwoPred B.hR B.hn lim.bot_lt
    (fun x hx=>⟨Order.succ x,Order.lt_succ _,lim.succ_lt hx⟩)
    (fun x hx=>cap_omega_cut B x hx _ le_rfl)
  exact fun h=>h _ le_rfl _ (lt_add_one _) reach

variable {i:O}
local notation "S" => canon (· ≤ n) false
local notation "C" => coreBoundN n
local notation "I" => thetaB S C
local notation "w" => lhB S C
local notation "k" => kappaB S C

theorem self_depth_absorb (hn:2≤n) (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n) (H:TransDepth i i) :
    k i*ω+k i+w i=w i ∧ S 1 (k i*ω) (w i) := by
  have hR:presents (· ≤ n) false S:=presents_canon _ _
  have one:1≤n:=by omega
  have e:=transDepth_eps H
  have B:=epsilon_base hn hi e earlier
  have lim:=eps_limit e
  let L:=k i
  let Hcap:=L*ω+L
  have reachL:S 1 (L*ω) (Hcap+L):=by
    apply rowsN_closed1 hR one _ _ (le_self_add.trans le_self_add)
    intro p pp
    rcases lt_or_ge p Hcap with low|high
    · exact ⟨Hcap,low,lt_add_of_pos_right _ B.pos,B.top_step _ le_rfl⟩
    · obtain ⟨a,ea⟩:=exists_add_of_le high
      have al:a < L:=(add_lt_add_iff_left _).1 (ea ▸ pp)
      change a < k i at al
      rw [←iSup_lhB_eq_kappaB_limit hR one lim hi] at al
      obtain ⟨d,ad⟩:=Ordinal.lt_iSup_iff.mp al
      refine ⟨Hcap+w d.1,?_,(add_lt_add_iff_left _).2 (lhB_lt_kappaB_of_lt hR one d.2 hi),?_⟩
      · rw [ea];exact (add_lt_add_iff_left _).2 ad
      · exact transDepth_tail_reach hn d.1 d.2 hi earlier (transDepth_mono H d.2.le)
  have K:=kappaB_spec hR one hi
  have shift:S 1 (Hcap+L) (Hcap+w i):=(global_postcap_shift B (kappaB_le_lhB hR one) le_rfl one).2 K.2.1
  have full:=rowsN_trans hR le_rfl one reachL shift
  have bound:Hcap+w i≤w i:=K.2.2 (rowsN_trans hR le_rfl one B.reach_top full)
  have eq:Hcap+w i=w i:=le_antisymm bound le_add_self
  exact ⟨eq,eq ▸ full⟩

theorem self_depth_roof_strict_omega (hn:2≤n) (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n) (H:TransDepth i i):
    (k i*ω+k i)*ω < w i := by
  have B:=epsilon_base hn hi (transDepth_eps H) earlier
  have eq:=(self_depth_absorb hn hi earlier H).1
  let P:=k i*ω+k i
  have each:∀ m:ℕ,P*(m:O)≤w i:=by
    intro m
    induction m with
    | zero=>simp
    | succ m ih=>
      rw [show P*((m+1:ℕ):O)=P+P*(m:O) from mul_succ_left P m]
      exact ((add_le_add_iff_left P).2 ih).trans_eq eq
  have le:P*ω≤w i:=by rw [←iSup_natCast,Ordinal.mul_iSup];exact Ordinal.iSup_le each
  exact lt_of_le_of_ne le (fun e=>cap_omega_not_wall B (e.symm ▸ lhB_wall hi))

#print axioms cap_omega_cut
#print axioms self_depth_absorb
#print axioms self_depth_roof_strict_omega
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
