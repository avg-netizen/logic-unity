import LogicUnity.CrossRepo.DotWalls3EpsilonRoofSecondReflect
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

theorem secondCommonMarker_epsilon {i:O} (H:SecondCommonMarker i):ω^i=i:=commonMarker_epsilon (secondCommonMarker_common H)

theorem second_depth_tail_reach (hn:2≤n) 
    (d:O) {i:O} (di:d < i) (hi:i < I) (earlier:∀ j < i,w j∈canonicalRange n)
    (D:MarkDepth SecondCommonMarker d i):
    R 1 (secondRoot (k i)) (secondCap (k i)+w d):=by
  have hR:presents (·≤n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  have hC:=coreBoundN_add_indecomp one
  induction d using WellFoundedLT.induction generalizing i with
  | ind d ih=>
    have E:=secondCommonMarker_epsilon (markDepth_mark D)
    have B:=second_periods_of_common_fixed hn hi earlier (markDepth_mark D)
    have dI:=di.trans hi
    let Q:=secondRoot (k i)
    let Cap:=secondCap (k i)
    have capReach:R 1 Q Cap:=rowsN_trans hR le_rfl one (rowsN_mono hR le_rfl (by decide) hn B.infinity.N_rowTwo) B.infinity.N_succ
    rcases eq_zero_or_pos d with rfl|dp
    · rw [lhB_zero hR one hC.1,add_zero];exact capReach
    by_cases suc:∃ t:O,d=t+1
    · obtain ⟨t,rfl⟩:=suc
      have td:t < t+1:=lt_add_one _
      have ti:=td.trans di
      have sL:w t < k i:=lhB_lt_kappaB_of_lt hR one ti hi
      have reach:=ih t td ti hi earlier (markDepth_mono D td.le)
      have cof:∀ b < k i,∃ K J,b < K∧SecondPeriods R n K J∧w t < K∧
          R 1 (secondRoot K) (secondCap K+w t)∧secondCap K+w t < k i:=by
        intro b bk
        rw [←iSup_lhB_eq_kappaB_limit hR one (eps_limit E) hi] at bk
        obtain ⟨a,ba⟩:=Ordinal.lt_iSup_iff.mp bk
        obtain ⟨j,aj,ji,Hj⟩:=markDepth_cofinal D td (max_lt a.2 ti)
        have tj:t < j:=(le_max_right _ _).trans_lt aj
        have aj':a.1 < j:=(le_max_left _ _).trans_lt aj
        have jj:=ji.trans hi
        have pe:∀ s < j,w s∈canonicalRange n:=fun s sj=>earlier s (sj.trans ji)
        have B' :=second_periods_of_common_fixed hn jj pe (markDepth_mark Hj)
        have reachj:=ih t td tj jj pe Hj
        have wall:=(B'.builder 0).Qbound reachj
        exact ⟨k j,w j,ba.trans (lhB_lt_kappaB_of_lt hR one aj' jj),B',
          lhB_lt_kappaB_of_lt hR one tj jj,reachj,wall.trans_lt (lhB_lt_kappaB_of_lt hR one ji hi)⟩
      rw [lhB_succ_exact hR hn hC dI,←add_assoc]
      exact B.reflect_tail sL reach cof
    have dl:Order.IsSuccLimit d:=by
      refine Ordinal.isSuccLimit_iff.2 ⟨dp.ne',fun a cov=>?_⟩
      have eq':Order.succ a=d:=cov.succ_eq
      exact suc ⟨a,by simpa [Order.succ_eq_add_one] using eq'.symm⟩
    have sup:=iSup_lhB_eq_kappaB_limit hR one dl dI
    have kp:0 < k d:=zero_le.trans_lt (lhB_lt_kappaB_of_lt hR one dp dI)
    have reachK:R 1 Q (Cap+k d):=by
      apply rowsN_closed1 hR one _ _ (B.infinity.Q_lt.le.trans (le_self_add.trans le_self_add))
      intro q qq
      rcases lt_or_ge q Cap with low|high
      · exact ⟨Cap,low,lt_add_of_pos_right _ kp,capReach⟩
      · obtain ⟨a,ea⟩:=exists_add_of_le high
        have ak:a < k d:=(add_lt_add_iff_left _).1 (ea ▸ qq)
        rw [←sup] at ak
        obtain ⟨t,ta⟩:=Ordinal.lt_iSup_iff.mp ak
        exact ⟨Cap+w t.1,by rw [ea];exact (add_lt_add_iff_left _).2 ta,
          (add_lt_add_iff_left _).2 (lhB_lt_kappaB_of_lt hR one t.2 dI),
          ih t.1 t.2 (t.2.trans di) hi earlier (markDepth_mono D t.2.le)⟩
    have native:R 1 (Cap+k d) (Cap+w d):=(B.global_shift (kappaB_le_lhB hR one) le_rfl one).2
      (kappaB_spec hR one dI).2.1
    exact rowsN_trans hR le_rfl one reachK native

theorem second_depth_lower (hn:2≤n) 
    {d i:O} (di:d < i) (hi:i < I) (earlier:∀ j < i,w j∈canonicalRange n) (D:MarkDepth SecondCommonMarker d i):
    secondCap (k i)+w d≤w i:=
  ((second_periods_of_common_fixed hn hi earlier (markDepth_mark D)).builder 0).Qbound (second_depth_tail_reach hn d di hi earlier D)

theorem second_self_absorb (hn:2≤n) 
    {i:O} (hi:i < I) (earlier:∀ j < i,w j∈canonicalRange n) (D:MarkDepth SecondCommonMarker i i):
    secondCap (k i)+w i=w i:=by
  have hR:presents (·≤n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  have E:=secondCommonMarker_epsilon (markDepth_mark D)
  have B:=second_periods_of_common_fixed hn hi earlier (markDepth_mark D)
  let Q:=secondRoot (k i)
  let Cap:=secondCap (k i)
  have capReach:R 1 Q Cap:=rowsN_trans hR le_rfl one (rowsN_mono hR le_rfl (by decide) hn B.infinity.N_rowTwo) B.infinity.N_succ
  have reachL:R 1 Q (Cap+k i):=by
    apply rowsN_closed1 hR one _ _ (B.infinity.Q_lt.le.trans (le_self_add.trans le_self_add))
    intro q qq
    rcases lt_or_ge q Cap with low|high
    · exact ⟨Cap,low,lt_add_of_pos_right _ B.base.pos,capReach⟩
    · obtain ⟨a,ea⟩:=exists_add_of_le high
      have al:a < k i:=(add_lt_add_iff_left _).1 (ea ▸ qq)
      rw [←iSup_lhB_eq_kappaB_limit hR one (eps_limit E) hi] at al
      obtain ⟨d,ad⟩:=Ordinal.lt_iSup_iff.mp al
      exact ⟨Cap+w d.1,by rw [ea];exact (add_lt_add_iff_left _).2 ad,
        (add_lt_add_iff_left _).2 (lhB_lt_kappaB_of_lt hR one d.2 hi),
        second_depth_tail_reach hn d.1 d.2 hi earlier (markDepth_mono D d.2.le)⟩
  have native:R 1 (Cap+k i) (Cap+w i):=(B.global_shift (kappaB_le_lhB hR one) le_rfl one).2
    (kappaB_spec hR one hi).2.1
  have reach:=rowsN_trans hR le_rfl one reachL native
  exact le_antisymm ((B.builder 0).Qbound reach) le_add_self


#print axioms second_depth_tail_reach
#print axioms second_depth_lower
#print axioms second_self_absorb
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
