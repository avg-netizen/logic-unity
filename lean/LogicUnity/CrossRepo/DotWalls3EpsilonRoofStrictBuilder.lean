import LogicUnity.CrossRepo.DotWalls3EpsilonRoofStrictAnchor
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralCoreHierarchy RnGeneralKappaRecursion RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H P:O}

theorem StrictPeriod.infinite_fork (B:StrictPeriod R n L H P)
    (anchors:∀ m:ℕ,∃ A,A+L*(m:O)≤P∧FullAnchor R n L H A m):
    InfiniteFork R n L H (P*ω):=by
  refine ⟨fun r=>⟨B.base,B.one,B.greatest,B.LP.trans (Ordinal.le_mul_left P omega0_pos),
    B.omega_bound,B.omega_profile,B.omega_cut,?_⟩⟩
  intro m mr b bQ
  obtain ⟨k,hk⟩:=lt_mul_nat bQ
  obtain ⟨A,cap,F⟩:=anchors m
  have G:=F.shift_strict_period B k
  have fit:∀ a < L*(m:O)+P*ω,P*(k:O)+A+a < P*ω:=fun a ha=>FullAnchor.strict_period_fit B cap k ha
  exact ⟨P*(k:O)+A,hk.trans_le le_self_add,G.profile,
    G.open_frame B.base.hR B.base.hn (fun a ha=>(fit a ha).le.trans B.omega_bound),fit⟩

theorem LimitPeriods.strict_period (B:LimitPeriods R n L H) (abs:limitCap L+H=H):
    StrictPeriod R n L H (limitCap L):=by
  refine ⟨B.base,(B.all 0).period.one,(B.all 0).period.greatest,
    B.LQ.le.trans (B.Q_lt_M.le.trans le_self_add),abs,?_ ,B.no_across_cap,?_⟩
  · intro a b ab j j1 jn;exact B.global_shift ab j1 jn
  · intro x xt y ty rel
    rcases lt_trichotomy x (limitRoot L) with low|eq|high
    · exact (B.profile.one x low _ le_rfl B.QH).1
        ((rowsN_laws1 B.base.hR B.base.n1).between rel low.le (B.Q_lt_M.le.trans (le_self_add.trans ty.le)))
    · exact eq ▸ B.reach
    · rcases lt_trichotomy x (limitTarget L) with low|eq|high'
      · exact False.elim (B.inner_dead high low (le_self_add.trans ty.le) rel)
      · exact False.elim (B.M_sharp ty (eq ▸ rel))
      · exact False.elim (xt.not_ge (Order.add_one_le_of_lt high'))

theorem LimitPeriods.all_finite_anchors (B:LimitPeriods R n L H):
    ∀ m:ℕ,∃ A,A+L*(m:O)≤limitCap L∧FullAnchor R n L H A m:=by
  intro m
  obtain ⟨A,cap,F⟩:=(B.all m).anchors m (by omega)
  exact ⟨A,cap.trans ((B.period_lt m).le.trans (B.Q_lt_M.le.trans le_self_add)),F⟩
theorem LimitPeriods.next_infinite_fork (B:LimitPeriods R n L H) (abs:limitCap L+H=H):
    InfiniteFork R n L H (limitCap L*ω):=
  (B.strict_period abs).infinite_fork B.all_finite_anchors

variable {n:ℕ}
local notation "R'" => canon (·≤n) false
local notation "C" => coreBoundN n
local notation "I" => thetaB R' C
local notation "w" => lhB R' C
local notation "k" => kappaB R' C

theorem phiOmega_fixed_next_infinite (hn:2≤n) {i:O} (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n) (fix:veblen ω i=i):
    InfiniteFork R' n (k i) (w i) (limitCap (k i)*ω):=
  (limit_periods_of_common_fixed hn hi earlier ((commonMarker_range i).2 ⟨i,fix⟩)).next_infinite_fork
    (common_self_absorb hn hi earlier (commonMarker_self.2 fix))

#print axioms StrictPeriod.infinite_fork
#print axioms phiOmega_fixed_next_infinite
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
