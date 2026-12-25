import LogicUnity.CrossRepo.DotWalls3EpsilonRoofTransDepth
import LogicUnity.CrossRepo.DotWalls3TransfiniteGeneralIndex
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open DotWalls3Transfinite (lhB_succ_exact)
open scoped Ordinal
variable {n:ℕ}
local notation "R" => canon (· ≤ n) false
local notation "C" => coreBoundN n
local notation "I" => thetaB R C
local notation "w" => lhB R C
local notation "k" => kappaB R C

/-- Transfinite lower law. The counter of the derivative is
interpreted by the actual hard-wall enumeration w, not simply
by the ordinal counter itself. At a limit, the root of w(d)
provides the entire final reach, by the exact postcap shift. -/
theorem transDepth_tail_reach (hn:2≤n) (d:O) {i:O} (di:d < i) (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n) (H:TransDepth d i):
    R 1 (k i*ω) (k i*ω+k i+w d) := by
  have hR:presents (· ≤ n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  have hC:=coreBoundN_add_indecomp one
  induction d using WellFoundedLT.induction generalizing i with
  | ind d ih =>
    have e:=transDepth_eps H
    have B:=epsilon_base hn hi e earlier
    have dI:=di.trans hi
    rcases eq_zero_or_pos d with rfl|dp
    · rw [lhB_zero hR one hC.1,add_zero]
      exact B.top_step _ le_rfl
    by_cases suc:∃ t:O,d=t+1
    · obtain ⟨t,rfl⟩:=suc
      have td:t < t+1:=lt_add_one _
      have ti:=td.trans di
      have sL:w t < k i:=lhB_lt_kappaB_of_lt hR one ti hi
      have reach:=ih t td ti hi earlier (transDepth_mono H td.le)
      have cof:∀ b < k i,∃ K,b < K∧Base R n K∧w t < K∧R 1 (K*ω) (K*ω+K+w t)∧K*ω+K+w t < k i:=by
        intro b bk
        rw [←iSup_lhB_eq_kappaB_limit hR one (eps_limit e) hi] at bk
        obtain ⟨a,ba⟩:=Ordinal.lt_iSup_iff.mp bk
        obtain ⟨j,aj,ji,Hj⟩:=transDepth_cofinal H td (max_lt a.2 ti)
        have tj:t < j:=(le_max_right _ _).trans_lt aj
        have aj':a.1 < j:=(le_max_left _ _).trans_lt aj
        have jj:=ji.trans hi
        have ej:=transDepth_eps Hj
        have pe:∀ s < j,w s∈canonicalRange n:=fun s sj=>earlier s (sj.trans ji)
        have D:=epsilon_base hn jj ej pe
        have reachj:=ih t td tj jj pe Hj
        have full:R 1 (k j) (k j*ω+k j+w t):=rowsN_trans hR le_rfl one D.reach_top reachj
        have wall:k j*ω+k j+w t≤w j:=(kappaB_spec hR one jj).2.2 full
        exact ⟨k j,ba.trans (lhB_lt_kappaB_of_lt hR one aj' jj),D,
          lhB_lt_kappaB_of_lt hR one tj jj,reachj,wall.trans_lt (lhB_lt_kappaB_of_lt hR one ji hi)⟩
      rw [lhB_succ_exact hR hn hC dI,←add_assoc]
      exact reflect_ordinal_tail B (w t) sL reach cof
    have dl:Order.IsSuccLimit d:=by
      refine Ordinal.isSuccLimit_iff.2 ⟨dp.ne',fun a cov=>?_⟩
      have eq:d=a+1:=by
        have eq':Order.succ a=d:=cov.succ_eq
        simpa [Order.succ_eq_add_one] using eq'.symm
      exact suc ⟨a,eq⟩
    have sup:=iSup_lhB_eq_kappaB_limit hR one dl dI
    have kp:0 < k d:=zero_le.trans_lt (lhB_lt_kappaB_of_lt hR one dp dI)
    let cap:=k i*ω+k i
    have reachK:R 1 (k i*ω) (cap+k d):=by
      apply rowsN_closed1 hR one _ _ (le_self_add.trans le_self_add)
      intro p pp
      rcases lt_or_ge p cap with low|high
      · refine ⟨cap,low,(lt_add_of_pos_right _ kp),?_⟩
        exact B.rowTwo_top |> rowsN_mono hR le_rfl (by decide) hn
      · obtain ⟨r,er⟩:=exists_add_of_le high
        have rk:r < k d:=(add_lt_add_iff_left _).1 (er ▸ pp)
        rw [←sup] at rk
        obtain ⟨t,rt⟩:=Ordinal.lt_iSup_iff.mp rk
        refine ⟨cap+w t.1,?_,(add_lt_add_iff_left _).2 (lhB_lt_kappaB_of_lt hR one t.2 dI),?_⟩
        · rw [er];exact (add_lt_add_iff_left _).2 rt
        · exact ih t.1 t.2 (t.2.trans di) hi earlier (transDepth_mono H t.2.le)
    have dL:w d < k i:=lhB_lt_kappaB_of_lt hR one di hi
    have native:(R 1 (cap+k d) (cap+w d)):= (postcap_shift B (kappaB_le_lhB hR one) dL.le le_rfl one).2 (kappaB_spec hR one dI).2.1
    exact rowsN_trans hR le_rfl one reachK native

theorem transDepth_roof_lower (hn:2≤n) {d i:O} (di:d < i) (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n) (H:TransDepth d i):
    k i*ω+k i+w d≤w i:=by
  have hR:presents (· ≤ n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  exact (kappaB_spec hR one hi).2.2 (rowsN_trans hR le_rfl one
    (epsilon_base hn hi (transDepth_eps H) earlier).reach_top
    (transDepth_tail_reach hn d di hi earlier H))

#print axioms transDepth_tail_reach
#print axioms transDepth_roof_lower
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
