import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPeriodBase
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open scoped Ordinal
variable {n:ℕ} {i:O}
local notation "R" => canon (· ≤ n) false
local notation "C" => coreBoundN n
local notation "I" => thetaB R C
local notation "w" => lhB R C
local notation "k" => kappaB R C

theorem zeta_self_depth_absorb (hn:2≤n) (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n) (H:ZDepth i i):
    forkCap (k i)+w i=w i ∧ R 1 (ForkCoord.root (k i)) (w i):=by
  have hR:presents (·≤n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  have fix:=markDepth_mark H
  have e:ω^i=i:=fix ▸ omega0_opow_epsilon i
  have B:=long_base_of_self_depth hn hi earlier (self_depth_iff_epsilon_fixed.2 fix)
  let L:=k i
  let Q:=ForkCoord.root L
  let P:=forkCap L
  have reachL:R 1 Q (P+L):=by
    apply rowsN_closed1 hR one _ _ (by unfold P forkCap Q;exact le_self_add.trans (le_self_add.trans le_self_add))
    intro p pp
    rcases lt_or_ge p P with low|high
    · exact ⟨P,low,lt_add_of_pos_right _ B.base.pos,B.Q_after_reach _ le_rfl⟩
    · obtain ⟨a,ea⟩:=exists_add_of_le high
      have al:a<L:=(add_lt_add_iff_left _).1 (ea ▸ pp)
      change a<k i at al
      rw [←iSup_lhB_eq_kappaB_limit hR one (eps_limit e) hi] at al
      obtain ⟨d,ad⟩:=Ordinal.lt_iSup_iff.mp al
      exact ⟨P+w d.1,by rw [ea];exact (add_lt_add_iff_left _).2 ad,
        (add_lt_add_iff_left _).2 (lhB_lt_kappaB_of_lt hR one d.2 hi),
        zDepth_tail_reach hn d.1 d.2 hi earlier (markDepth_mono H d.2.le)⟩
  have K:=kappaB_spec hR one hi
  have shift:R 1 (P+L) (P+w i):=(global_postfork_shift B (kappaB_le_lhB hR one) le_rfl one).2 K.2.1
  have full:=rowsN_trans hR le_rfl one reachL shift
  have bound:P+w i≤w i:=K.2.2 (rowsN_trans hR le_rfl one
    ((rowsN_laws1 hR one).between B.one (B.base.L_lt_top.le.trans (le_self_add.trans (Ordinal.le_mul_left _ omega0_pos))) B.long) full)
  have eq:P+w i=w i:=le_antisymm bound le_add_self
  exact ⟨eq,eq ▸ full⟩

theorem second_fork_period (hn:2≤n) (hi:i < I) (earlier:∀ j < i,w j∈canonicalRange n)
    (H:ZDepth i i):ForkPeriod R n (k i) (w i) (forkCap (k i)) 2:=by
  have fix:=markDepth_mark H
  have B:=long_base_of_self_depth hn hi earlier (self_depth_iff_epsilon_fixed.2 fix)
  have eq:ForkPeriod.nextCap (k i) (k i*ω+k i) 1=forkCap (k i):=by
    unfold ForkPeriod.nextCap forkCap ForkCoord.root
    rw [mul_succ_right,Nat.cast_one,mul_one,←add_assoc]
  have abs:ForkPeriod.nextCap (k i) (k i*ω+k i) 1+w i=w i:=by rw [eq];exact (zeta_self_depth_absorb hn hi earlier H).1
  rw [←eq]
  exact B.as_period.next_period abs

theorem phi2_fixed_third_fork (hn:2≤n) (hi:i < I) (earlier:∀ j < i,w j∈canonicalRange n)
    (fix:veblen 2 i=i):FullAnchor R n (k i) (w i) (forkCap (k i)*ω) 3:=
  (second_fork_period hn hi earlier (zeta_self_iff_phi2_fixed.2 fix)).next_anchor

#print axioms zeta_self_depth_absorb
#print axioms second_fork_period
#print axioms phi2_fixed_third_fork
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
