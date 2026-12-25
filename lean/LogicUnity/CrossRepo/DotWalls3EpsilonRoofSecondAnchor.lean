import LogicUnity.CrossRepo.DotWalls3EpsilonRoofSecondNoShort
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw Walls3LaneMin1Source
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H:O}
local notation "P" => L*ω+L
local notation "Q" => P*ω

structure CrossProfile (R:Rows) (n:ℕ) (A H:O):Prop where
  one : ∀ x < A,∀ y,A≤y→y≤H→(R 1 x y ↔ R 1 x H)
  two : ∀ x < A,∀ y,A≤y→¬R 2 x y

theorem CrossProfile.all (hR:presents (·≤n) false R) (hn:2≤n)
    {A H A' H':O} (a:CrossProfile R n A H) (b:CrossProfile R n A' H)
    {x y z:O} (xa:x < A) (xb:x < A') (ay:A≤y) (by':A'≤z) (yh:y≤H) (zh:z≤H)
    {j:ℕ} (j1:1≤j) (jn:j≤n):R j x y↔R j x z:=by
  rcases j1.eq_or_lt with rfl|jr
  · exact (a.one x xa y ay yh).trans (b.one x xb z by' zh).symm
  · exact iff_of_false (fun T=>a.two x xa y ay (rowsN_mono hR (by decide) (by omega) jn T))
      (fun T=>b.two x xb z by' (rowsN_mono hR (by decide) (by omega) jn T))

namespace LongBase
theorem Q_profile (B:LongBase R n L H):CrossProfile R n Q H := by
  refine ⟨fun x hx y hy yl=>⟨?_,?_⟩,fun x hx y hy=>cap_omega_cut B.base x hx y hy⟩
  · intro T
    obtain ⟨m,hm⟩:=lt_mul_nat hx
    exact B.period_cross m x hm y ((B.period_lt m).le.trans hy) T
  · exact fun T=>(rowsN_laws1 B.base.hR B.base.n1).between T (hx.le.trans hy) yl

theorem anchor0_profile (B:LongBase R n L H) (m:ℕ):
    CrossProfile R n (P*(m:O)+L) H := by
  let A:=P*(m:O)+L
  have bound:P*(m:O) < A:=lt_add_of_pos_right _ B.base.pos
  have hR:=B.base.hR
  have one:=B.base.n1
  have aux:∀ x < A,∀ y,A≤y→R 1 x y→R 1 x H:=by
    intro x hx y hy T
    rcases lt_or_ge x (P*(m:O)) with low|high
    · exact B.period_cross m x low y (bound.le.trans hy) T
    · obtain ⟨a,rfl⟩:=exists_add_of_le high
      obtain ⟨b,rfl⟩:=exists_add_of_le (bound.le.trans hy)
      have al:a < L:=(add_lt_add_iff_left _).1 hx
      have bl:L≤b:=(add_le_add_iff_left _).1 hy
      have r: R 1 a b:=(cap_shift_mul B.base m (al.le.trans bl) le_rfl one).1 T
      exact False.elim (B.base.m a al ((rowsN_laws1 hR one).between r al.le bl))
  refine ⟨fun x hx y hy yh=>⟨aux x hx y hy,fun T=>(rowsN_laws1 hR one).between T (hx.le.trans hy) yh⟩,?_⟩
  intro x hx y hy T
  rcases lt_or_ge x (P*(m:O)) with low|high
  · exact cap_mult_cut B.base m x low y (bound.trans_le hy) T
  · obtain ⟨a,rfl⟩:=exists_add_of_le high
    obtain ⟨b,rfl⟩:=exists_add_of_le (bound.le.trans hy)
    have al:a < L:=(add_lt_add_iff_left _).1 hx
    have bl:L≤b:=(add_le_add_iff_left _).1 hy
    have r:R 2 a b:=(cap_shift_mul B.base m (al.le.trans bl) (by decide) B.base.hn).1 T
    exact B.base.m a al ((rowsN_laws1 hR one).between (rowsN_mono hR le_rfl (by decide) B.base.hn r) al.le bl)

theorem anchor1_profile (B:LongBase R n L H) (m:ℕ):
    CrossProfile R n (P*(m:O)+L*ω) H := by
  let A:=P*(m:O)+L*ω
  have bound:P*(m:O) < A:=lt_add_of_pos_right _ (B.base.pos.trans B.base.L_lt_top)
  have hR:=B.base.hR
  have one:=B.base.n1
  have aux:∀ x < A,∀ y,A≤y→R 1 x y→R 1 x H:=by
    intro x hx y hy T
    rcases lt_or_ge x (P*(m:O)) with low|high
    · exact B.period_cross m x low y (bound.le.trans hy) T
    · obtain ⟨a,rfl⟩:=exists_add_of_le high
      obtain ⟨b,rfl⟩:=exists_add_of_le (bound.le.trans hy)
      have al:a < L*ω:=(add_lt_add_iff_left _).1 hx
      have bl:L*ω≤b:=(add_le_add_iff_left _).1 hy
      have r: R 1 a b:=(cap_shift_mul B.base m (al.le.trans bl) le_rfl one).1 T
      have k:=B.before_omega_reaches al ((rowsN_laws1 hR one).between r al.le bl)
      have h: R 1 (P*(m:O)+a) (P*(m:O)+H):=(cap_shift_mul B.base m ((rowsN_laws1 hR one).le k) le_rfl one).2 k
      rwa [B.period_absorb m] at h
  refine ⟨fun x hx y hy yh=>⟨aux x hx y hy,fun T=>(rowsN_laws1 hR one).between T (hx.le.trans hy) yh⟩,?_⟩
  intro x hx y hy T
  rcases lt_or_ge x (P*(m:O)) with low|high
  · exact cap_mult_cut B.base m x low y (bound.trans_le hy) T
  · obtain ⟨a,rfl⟩:=exists_add_of_le high
    obtain ⟨b,rfl⟩:=exists_add_of_le (bound.le.trans hy)
    have al:a < L*ω:=(add_lt_add_iff_left _).1 hx
    have bl:L*ω≤b:=(add_le_add_iff_left _).1 hy
    exact B.base.cut_top a al b bl ((cap_shift_mul B.base m (al.le.trans bl) (by decide) B.base.hn).1 T)

theorem anchor0_reach (B:LongBase R n L H) (m:ℕ):R 1 (P*(m:O)+L) H:=by
  have h: R 1 (P*(m:O)+L) (P*(m:O)+H):=(cap_shift_mul B.base m ((rowsN_laws1 B.base.hR B.base.n1).le B.one) le_rfl B.base.n1).2 B.one
  rwa [B.period_absorb m] at h

theorem anchor1_reach (B:LongBase R n L H) (m:ℕ):R 1 (P*(m:O)+L*ω) H:=by
  have h: R 1 (P*(m:O)+L*ω) (P*(m:O)+H):=(cap_shift_mul B.base m ((rowsN_laws1 B.base.hR B.base.n1).le B.omega) le_rfl B.base.n1).2 B.omega
  rwa [B.period_absorb m] at h

theorem anchor0_shift (B:LongBase R n L H) (m:ℕ) {a b:O} (ap:0 < a) (ab:a≤b)
    {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (P*(m:O)+L+a) (P*(m:O)+L+b) ↔ R j a b:=by
  rw [add_assoc,add_assoc]
  exact (cap_shift_mul B.base m ((add_le_add_iff_left _).2 ab) j1 jn).trans
    (min1_shiftN_iff B.base.hR B.base.hn B.base.m ap ab j1 jn)

theorem anchor0_no_two (B:LongBase R n L H) (m:ℕ) {b:O} (bp:0 < b):
    ¬R 2 (P*(m:O)+L) (P*(m:O)+L+b):=by
  rw [add_assoc]
  intro T
  exact not_min1_of_rowTwo B.base.hR B.base.hn (lt_add_of_pos_right _ bp)
    ((cap_shift_mul B.base m le_self_add (by decide) B.base.hn).1 T) B.base.m

#print axioms LongBase.Q_profile
#print axioms LongBase.anchor0_profile
#print axioms LongBase.anchor1_profile
#print axioms LongBase.anchor0_shift
end LongBase
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
