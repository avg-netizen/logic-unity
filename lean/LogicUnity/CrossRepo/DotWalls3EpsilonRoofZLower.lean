import LogicUnity.CrossRepo.DotWalls3EpsilonRoofMarkDepth
import LogicUnity.CrossRepo.DotWalls3TransfiniteGeneralIndex
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open DotWalls3Transfinite (lhB_succ_exact)
open scoped Ordinal

noncomputable def forkCap (L:O):O:=ForkCoord.root L+L+L
variable {n:ℕ}
local notation "R" => canon (· ≤ n) false
local notation "C" => coreBoundN n
local notation "I" => thetaB R C
local notation "w" => lhB R C
local notation "k" => kappaB R C

theorem zDepth_tail_reach (hn:2≤n) (d:O) {i:O} (di:d < i) (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n) (H:ZDepth d i):
    R 1 (ForkCoord.root (k i)) (forkCap (k i)+w d) := by
  have hR:presents (· ≤ n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  have hC:=coreBoundN_add_indecomp one
  induction d using WellFoundedLT.induction generalizing i with
  | ind d ih =>
    have fix:=markDepth_mark H
    have e:ω^i=i:=fix ▸ omega0_opow_epsilon i
    have B:=long_base_of_self_depth hn hi earlier (self_depth_iff_epsilon_fixed.2 fix)
    have dI:=di.trans hi
    rcases eq_zero_or_pos d with rfl|dp
    · rw [lhB_zero hR one hC.1,add_zero]
      exact B.Q_after_reach _ le_rfl
    by_cases suc:∃ t:O,d=t+1
    · obtain ⟨t,rfl⟩:=suc
      have td:t < t+1:=lt_add_one _
      have ti:=td.trans di
      have sL:w t < k i:=lhB_lt_kappaB_of_lt hR one ti hi
      have reach:=ih t td ti hi earlier (markDepth_mono H td.le)
      have cof:∀ b < k i,∃ K J,b < K∧LongBase R n K J∧w t < K∧
        R 1 (ForkCoord.root K) (forkCap K+w t)∧forkCap K+w t < k i:=by
        intro b bk
        rw [←iSup_lhB_eq_kappaB_limit hR one (eps_limit e) hi] at bk
        obtain ⟨a,ba⟩:=Ordinal.lt_iSup_iff.mp bk
        obtain ⟨j,aj,ji,Hj⟩:=markDepth_cofinal H td (max_lt a.2 ti)
        have tj:t < j:=(le_max_right _ _).trans_lt aj
        have aj':a.1 < j:=(le_max_left _ _).trans_lt aj
        have jj:=ji.trans hi
        have fj:=markDepth_mark Hj
        have pe:∀ s < j,w s∈canonicalRange n:=fun s sj=>earlier s (sj.trans ji)
        have D:=long_base_of_self_depth hn jj pe (self_depth_iff_epsilon_fixed.2 fj)
        have reachj:=ih t td tj jj pe Hj
        have full:R 1 (k j) (forkCap (k j)+w t):=rowsN_trans hR le_rfl one
          ((rowsN_laws1 hR one).between D.one
            (D.base.L_lt_top.le.trans (le_self_add.trans (Ordinal.le_mul_left _ omega0_pos))) D.long) reachj
        have wall:forkCap (k j)+w t≤w j:=D.greatest _ full
        exact ⟨k j,w j,ba.trans (lhB_lt_kappaB_of_lt hR one aj' jj),D,
          lhB_lt_kappaB_of_lt hR one tj jj,reachj,wall.trans_lt (lhB_lt_kappaB_of_lt hR one ji hi)⟩
      rw [lhB_succ_exact hR hn hC dI,←add_assoc]
      exact reflect_fork_tail B (w t) sL reach cof
    have dl:Order.IsSuccLimit d:=by
      refine Ordinal.isSuccLimit_iff.2 ⟨dp.ne',fun a cov=>?_⟩
      have eq':Order.succ a=d:=cov.succ_eq
      exact suc ⟨a,by simpa [Order.succ_eq_add_one] using eq'.symm⟩
    have sup:=iSup_lhB_eq_kappaB_limit hR one dl dI
    have kp:0 < k d:=zero_le.trans_lt (lhB_lt_kappaB_of_lt hR one dp dI)
    let Fcap:=forkCap (k i)
    have reachK:R 1 (ForkCoord.root (k i)) (Fcap+k d):=by
      apply rowsN_closed1 hR one _ _ (le_self_add.trans (le_self_add.trans le_self_add))
      intro p pp
      rcases lt_or_ge p Fcap with low|high
      · exact ⟨Fcap,low,lt_add_of_pos_right _ kp,B.Q_after_reach _ le_rfl⟩
      · obtain ⟨r,er⟩:=exists_add_of_le high
        have rk:r < k d:=(add_lt_add_iff_left _).1 (er ▸ pp)
        rw [←sup] at rk
        obtain ⟨t,rt⟩:=Ordinal.lt_iSup_iff.mp rk
        refine ⟨Fcap+w t.1,?_,(add_lt_add_iff_left _).2 (lhB_lt_kappaB_of_lt hR one t.2 dI),?_⟩
        · rw [er];exact (add_lt_add_iff_left _).2 rt
        · exact ih t.1 t.2 (t.2.trans di) hi earlier (markDepth_mono H t.2.le)
    have native:R 1 (Fcap+k d) (Fcap+w d):=(global_postfork_shift B (kappaB_le_lhB hR one) le_rfl one).2 (kappaB_spec hR one dI).2.1
    exact rowsN_trans hR le_rfl one reachK native

theorem zDepth_roof_lower (hn:2≤n) {d i:O} (di:d < i) (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n) (H:ZDepth d i):
    forkCap (k i)+w d≤w i:=by
  have hR:presents (· ≤ n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  have B:=long_base_of_self_depth hn hi earlier (self_depth_iff_epsilon_fixed.2 (markDepth_mark (M:=fun i:O=>ε_ i=i) H))
  exact B.greatest _ (rowsN_trans hR le_rfl one
    ((rowsN_laws1 hR one).between B.one
      (B.base.L_lt_top.le.trans (le_self_add.trans (Ordinal.le_mul_left _ omega0_pos))) B.long)
    (zDepth_tail_reach hn d di hi earlier H))

#print axioms zDepth_tail_reach
#print axioms zDepth_roof_lower
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
