import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPostReflect
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open DotWalls3Transfinite (lhB_succ_exact)
open scoped Ordinal
variable {n r:ℕ}
local notation "R" => canon (· ≤ n) false
local notation "C" => coreBoundN n
local notation "I" => thetaB R C
local notation "w" => lhB R C
local notation "k" => kappaB R C

def PostSupply (n r:ℕ) (M:O→Prop) (p:O→O):Prop:=
  ∀ i < thetaB (canon (·≤n) false) (coreBoundN n),
    (∀ j < i,lhB (canon (·≤n) false) (coreBoundN n) j∈canonicalRange n)→
    M i→PostPeriod (canon (·≤n) false) n (kappaB (canon (·≤n) false) (coreBoundN n) i)
      (lhB (canon (·≤n) false) (coreBoundN n) i) (p (kappaB (canon (·≤n) false) (coreBoundN n) i)) r

variable {M:O→Prop} {p:O→O}
theorem post_depth_tail_reach (hn:2≤n) (eps:∀ i,M i→ω^i=i) (supply:PostSupply n r M p)
    (d:O) {i:O} (di:d < i) (hi:i < I) (earlier:∀ j < i,w j∈canonicalRange n)
    (D:MarkDepth M d i):
    R 1 (p (k i)*ω) (PostPeriod.nextCap (k i) (p (k i)) r+w d):=by
  have hR:presents (·≤n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  have hC:=coreBoundN_add_indecomp one
  induction d using WellFoundedLT.induction generalizing i with
  | ind d ih=>
    have E:=eps i (markDepth_mark D)
    have B:=supply i hi earlier (markDepth_mark D)
    have A:=B.next_full
    have dI:=di.trans hi
    let Q:=p (k i)*ω
    let Cap:=PostPeriod.nextCap (k i) (p (k i)) r
    have capReach:R 1 Q Cap:=rowsN_mono hR le_rfl (by decide) hn (A.geometry.targets _ (by omega) le_rfl)
    rcases eq_zero_or_pos d with rfl|dp
    · rw [lhB_zero hR one hC.1,add_zero];exact capReach
    by_cases suc:∃ t:O,d=t+1
    · obtain ⟨t,rfl⟩:=suc
      have td:t < t+1:=lt_add_one _
      have ti:=td.trans di
      have sL:w t < k i:=lhB_lt_kappaB_of_lt hR one ti hi
      have reach:=ih t td ti hi earlier (markDepth_mono D td.le)
      have cof:∀ b < k i,∃ K J T,b < K∧PostPeriod R n K J T r∧w t < K∧
          R 1 (T*ω) (PostPeriod.nextCap K T r+w t)∧PostPeriod.nextCap K T r+w t < k i:=by
        intro b bk
        rw [←iSup_lhB_eq_kappaB_limit hR one (eps_limit E) hi] at bk
        obtain ⟨a,ba⟩:=Ordinal.lt_iSup_iff.mp bk
        obtain ⟨j,aj,ji,Hj⟩:=markDepth_cofinal D td (max_lt a.2 ti)
        have tj:t < j:=(le_max_right _ _).trans_lt aj
        have aj':a.1 < j:=(le_max_left _ _).trans_lt aj
        have jj:=ji.trans hi
        have pe:∀ s < j,w s∈canonicalRange n:=fun s sj=>earlier s (sj.trans ji)
        have B' :=supply j jj pe (markDepth_mark Hj)
        have reachj:=ih t td tj jj pe Hj
        have wall:=((B'.period.infinite_fork B'.ordinary).builder 0).Qbound reachj
        exact ⟨k j,w j,p (k j),ba.trans (lhB_lt_kappaB_of_lt hR one aj' jj),B',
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
      apply rowsN_closed1 hR one _ _ (le_self_add.trans le_self_add)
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

theorem post_depth_lower (hn:2≤n) (eps:∀ i,M i→ω^i=i) (supply:PostSupply n r M p)
    {d i:O} (di:d < i) (hi:i < I) (earlier:∀ j < i,w j∈canonicalRange n) (D:MarkDepth M d i):
    PostPeriod.nextCap (k i) (p (k i)) r+w d≤w i:=
  (((supply i hi earlier (markDepth_mark D)).period.infinite_fork (supply i hi earlier (markDepth_mark D)).ordinary).builder 0).Qbound (post_depth_tail_reach hn eps supply d di hi earlier D)

theorem post_self_absorb (hn:2≤n) (eps:∀ i,M i→ω^i=i) (supply:PostSupply n r M p)
    {i:O} (hi:i < I) (earlier:∀ j < i,w j∈canonicalRange n) (D:MarkDepth M i i):
    PostPeriod.nextCap (k i) (p (k i)) r+w i=w i:=by
  have hR:presents (·≤n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  have E:=eps i (markDepth_mark D)
  have B:=supply i hi earlier (markDepth_mark D)
  have A:=B.next_full
  let Q:=p (k i)*ω
  let Cap:=PostPeriod.nextCap (k i) (p (k i)) r
  have capReach:R 1 Q Cap:=rowsN_mono hR le_rfl (by decide) hn (A.geometry.targets _ (by omega) le_rfl)
  have reachL:R 1 Q (Cap+k i):=by
    apply rowsN_closed1 hR one _ _ (le_self_add.trans le_self_add)
    intro q qq
    rcases lt_or_ge q Cap with low|high
    · exact ⟨Cap,low,lt_add_of_pos_right _ B.period.base.pos,capReach⟩
    · obtain ⟨a,ea⟩:=exists_add_of_le high
      have al:a < k i:=(add_lt_add_iff_left _).1 (ea ▸ qq)
      rw [←iSup_lhB_eq_kappaB_limit hR one (eps_limit E) hi] at al
      obtain ⟨d,ad⟩:=Ordinal.lt_iSup_iff.mp al
      exact ⟨Cap+w d.1,by rw [ea];exact (add_lt_add_iff_left _).2 ad,
        (add_lt_add_iff_left _).2 (lhB_lt_kappaB_of_lt hR one d.2 hi),
        post_depth_tail_reach hn eps supply d.1 d.2 hi earlier (markDepth_mono D d.2.le)⟩
  have native:R 1 (Cap+k i) (Cap+w i):=(B.global_shift (kappaB_le_lhB hR one) le_rfl one).2
    (kappaB_spec hR one hi).2.1
  have reach:=rowsN_trans hR le_rfl one reachL native
  exact le_antisymm (((B.period.infinite_fork B.ordinary).builder 0).Qbound reach) le_add_self

#print axioms post_depth_tail_reach
#print axioms post_depth_lower
#print axioms post_self_absorb
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
