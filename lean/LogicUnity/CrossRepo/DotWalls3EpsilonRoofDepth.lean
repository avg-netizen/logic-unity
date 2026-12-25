import LogicUnity.CrossRepo.DotWalls3EpsilonRoofFiniteReflect
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open scoped Ordinal

/-- Finite derivatives of the epsilon indices. We retain the
previous depth explicitly, so this is also a convenient
monotone hierarchy without a separate closure argument. -/
def Depth : ℕ→O→Prop
  | 0,i=>ω^i=i
  | d+1,i=>Depth d i∧∀ b < i,∃ j,b < j∧j < i∧Depth d j

theorem depth_eps {d:ℕ} {i:O} (H:Depth d i):ω^i=i:=by
  induction d with
  | zero => exact H
  | succ d ih => exact ih H.1

theorem depth_mono {a b:ℕ} {i:O} (ab:a≤b) (H:Depth b i):Depth a i:=by
  induction b with
  | zero =>
    have eq:a=0:=by omega
    exact eq.symm ▸ H
  | succ b ih =>
    rcases ab.lt_or_eq with lt|rfl
    · exact ih (by omega) H.1
    · exact H

theorem depth_gap {d:ℕ} {i:O} (H:Depth d i) (N:¬Depth (d+1) i):
    ∃ b < i,∀ j,b < j→j < i→¬Depth d j:=by
  have no:¬∀ b < i,∃ j,b < j∧j < i∧Depth d j:=fun c=>N ⟨H,c⟩
  push Not at no
  exact no

theorem depth_below {d:ℕ} {i:O} (e:ω^i=i) (N:¬Depth d i):
    ∃ m < d,Depth m i∧¬Depth (m+1) i:=by
  induction d with
  | zero => exact False.elim (N e)
  | succ d ih =>
    by_cases H:Depth d i
    · exact ⟨d,by omega,H,N⟩
    obtain ⟨m,md,h,n⟩:=ih H
    exact ⟨m,by omega,h,n⟩

variable {n:ℕ}
local notation "R" => canon (· ≤ n) false
local notation "C" => coreBoundN n
local notation "I" => thetaB R C
local notation "w" => lhB R C
local notation "k" => kappaB R C

theorem depth_tail_reach (hn:2≤n) (d:ℕ) {i:O} (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n) (H:Depth d i):
    R 1 (k i*ω) (k i*ω+k i+(d:O)) := by
  have hR:presents (· ≤ n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  induction d generalizing i with
  | zero =>
    simpa using (epsilon_base hn hi (depth_eps H) earlier).top_step (k i) le_rfl
  | succ d ih =>
    have e:=depth_eps H
    have B:=epsilon_base hn hi e earlier
    have reach:=ih hi earlier H.1
    have cof:∀ b < k i,∃ K,b < K∧Base R n K∧R 1 (K*ω) (K*ω+K+(d:O))∧K*ω+K+(d:O) < k i:=by
      intro b bk
      rw [←iSup_lhB_eq_kappaB_limit hR one (eps_limit e) hi] at bk
      obtain ⟨a,ba⟩:=Ordinal.lt_iSup_iff.mp bk
      obtain ⟨j,aj,ji,Hj⟩:=H.2 a.1 a.2
      have jj:=ji.trans hi
      have ej:=depth_eps Hj
      have pe:∀ t < j,w t∈canonicalRange n:=fun t tj=>earlier t (tj.trans ji)
      have D:=epsilon_base hn jj ej pe
      have reachj:=ih jj pe Hj
      have full: R 1 (k j) (k j*ω+k j+(d:O)):=rowsN_trans hR le_rfl one D.reach_top reachj
      have wall: k j*ω+k j+(d:O)≤w j:=(kappaB_spec hR one jj).2.2 full
      exact ⟨k j,ba.trans (lhB_lt_kappaB_of_lt hR one aj jj),D,reachj,wall.trans_lt (lhB_lt_kappaB_of_lt hR one ji hi)⟩
    simpa only [Nat.cast_succ,←add_assoc] using reflect_finite_tail B d reach cof

theorem depth_roof_lower (hn:2≤n) {d:ℕ} {i:O} (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n) (H:Depth d i) :
    k i*ω+k i+(d:O)≤w i:=by
  have hR:presents (· ≤ n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  exact (kappaB_spec hR one hi).2.2 (rowsN_trans hR le_rfl one
    (epsilon_base hn hi (depth_eps H) earlier).reach_top (depth_tail_reach hn d hi earlier H))

#print axioms depth_below
#print axioms depth_tail_reach
#print axioms depth_roof_lower
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
