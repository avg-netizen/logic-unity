import LogicUnity.CrossRepo.DotWalls3EpsilonRoofSectionShift
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H Q A:O}
namespace InfiniteFork
local notation "W" => L*ω+1
theorem capReach (B:InfiniteFork R n L H Q):R 1 Q (Q+W):=by
  rw [←add_assoc]
  exact rowsN_trans B.base.hR le_rfl B.base.n1 (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn B.M_rowTwo) B.M_succ

theorem peak_section (B:InfiniteFork R n L H Q) (reach:R 1 Q H):
    Section R n Q W H:=by
  refine ⟨(B.builder 0).pos,zero_le.trans_lt (lt_add_one _),B.profile,reach,B.capReach,
    fun b bp j j3 jn=>(B.builder 0).no3 j3 jn (lt_add_of_pos_right _ bp),?_⟩
  intro x qx xc y cy rel
  rcases lt_trichotomy x (Q+L*ω) with low|eq|high
  · exact B.inner_dead qx low ((le_self_add.trans (by simpa only [←add_assoc] using cy.le))) rel
  · exact B.M_sharp (by simpa only [←add_assoc] using cy) (eq ▸ rel)
  · have xx:x=Q+L*ω+1:=le_antisymm (by simpa only [←add_assoc] using xc) (Order.add_one_le_of_lt high)
    have lim:=strict_row_source_isLimit B.base.hR (j:=1) (by decide) B.base.n1 (xc.trans_lt cy) rel
    rw [xx] at lim
    exact Order.not_isSuccLimit_succ (Q+L*ω) (by simpa [Order.succ_eq_add_one] using lim)

theorem peak_eq (B:InfiniteFork R n L H Q) (D:InfiniteFork R n L H A):SectionEq R n Q A W:=by
  intro a b ab bw j j1 jn
  rcases ab.lt_or_eq with lt|rfl
  swap
  · exact iff_of_true (rowsN_refl B.base.hR jn _) (rowsN_refl B.base.hR jn _)
  rcases lt_trichotomy b (L*ω) with low|eq|high
  · obtain ⟨m,hm⟩:=lt_mul_nat low
    obtain ⟨u,uf,ua⟩:=MultiFrame.code_of_offset B.base.pos (d:=0) (by simpa using lt.trans hm)
    obtain ⟨v,vf,vb⟩:=MultiFrame.code_of_offset B.base.pos (d:=0) (by simpa using hm)
    have h:MultiFrame.point Q L u < MultiFrame.point Q L v:=by
      rw [MultiFrame.point_eq,MultiFrame.point_eq,ua,vb]
      exact (add_lt_add_iff_left _).2 lt
    have rel:=(FullAnchor.point_compare B.base.hR B.base.hn B.base D.base (B.frames m) (D.frames m) uf vf uf vf h).2 j j1 jn
    simpa only [MultiFrame.point_eq,ua,vb] using rel.symm
  · subst b
    rcases eq_zero_or_pos a with rfl|ap
    · simp only [add_zero]
      rcases j1.eq_or_lt with rfl|jr
      · exact iff_of_true (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn B.M_rowTwo) (rowsN_mono D.base.hR le_rfl (by decide) D.base.hn D.M_rowTwo)
      rcases (show 2≤j by omega).eq_or_lt with rfl|j3
      · exact iff_of_true B.M_rowTwo D.M_rowTwo
      · exact iff_of_false ((B.builder 0).no3 (by omega) jn B.Q_lt_M) ((D.builder 0).no3 (by omega) jn D.Q_lt_M)
    · exact iff_of_false (fun T=>B.inner_dead (lt_add_of_pos_right _ ap) ((add_lt_add_iff_left _).2 lt) le_rfl (rowsN_mono B.base.hR le_rfl j1 jn T))
        (fun T=>D.inner_dead (lt_add_of_pos_right _ ap) ((add_lt_add_iff_left _).2 lt) le_rfl (rowsN_mono D.base.hR le_rfl j1 jn T))
  · have eb:b=W:=le_antisymm bw (Order.add_one_le_of_lt high)
    subst b
    rcases eq_zero_or_pos a with rfl|ap
    · simp only [add_zero]
      rcases j1.eq_or_lt with rfl|jr
      · exact iff_of_true B.capReach D.capReach
      · have notSucc (Z:O) (F:InfiniteFork R n L H Z):¬R j Z (Z+W):=by
          intro T
          have lim:=RnAllRowCore313.strict_row_target_isLimit F.base.hR F.base.hn (by omega) jn
            (lt_add_of_pos_right _ (zero_le.trans_lt (lt_add_one _))) T
          exact Order.not_isSuccLimit_succ (Z+L*ω) (by simpa [←add_assoc,Order.succ_eq_add_one] using lim)
        exact iff_of_false (notSucc Q B) (notSucc A D)
    · rcases lt_or_ge a (L*ω) with low|large
      · exact iff_of_false (fun T=>B.inner_dead (lt_add_of_pos_right _ ap) ((add_lt_add_iff_left _).2 low)
          (by rw [←add_assoc];exact le_self_add) (rowsN_mono B.base.hR le_rfl j1 jn T))
          (fun T=>D.inner_dead (lt_add_of_pos_right _ ap) ((add_lt_add_iff_left _).2 low)
          (by rw [←add_assoc];exact le_self_add) (rowsN_mono D.base.hR le_rfl j1 jn T))
      · have ea:a=L*ω:=le_antisymm (Order.lt_add_one_iff.mp lt) large
        subst a
        rw [←add_assoc,←add_assoc]
        rcases j1.eq_or_lt with rfl|jr
        · exact iff_of_true B.M_succ D.M_succ
        · have notSucc (Z:O) (F:InfiniteFork R n L H Z):¬R j (Z+L*ω) (Z+L*ω+1):=by
            intro T
            have lim:=RnAllRowCore313.strict_row_target_isLimit F.base.hR F.base.hn (by omega) jn (lt_add_one _) T
            exact Order.not_isSuccLimit_succ (Z+L*ω) (by simpa [Order.succ_eq_add_one] using lim)
          exact iff_of_false (notSucc Q B) (notSucc A D)

#print axioms peak_section
#print axioms peak_eq
end InfiniteFork

namespace LimitPeriods
theorem full_section (B:LimitPeriods R n L H):FullSection R n (limitRoot L) (L*ω+1) H:=by
  have F:InfiniteFork R n L H (limitRoot L):=⟨B.builder⟩
  refine ⟨F.peak_section B.reach,?_,?_⟩
  · intro b bw rel
    exact B.no_extra_target ((add_lt_add_iff_left _).2 ((lt_add_one (L*ω)).trans bw)) rel
  · intro a b ab j j1 jn
    simpa only [limitCap,limitTarget,←add_assoc] using B.global_shift ab j1 jn

theorem next_peak_builder (B:LimitPeriods R n L H) (abs:limitCap L+H=H):
    SectionBuilder R n L H (limitCap L*ω) (L*ω+1):=by
  have P:=B.strict_period abs
  have F:=B.next_infinite_fork abs
  have G:InfiniteFork R n L H (limitRoot L):=⟨B.builder⟩
  exact P.section_builder (F.peak_section P.omega_reach)
    ⟨limitRoot L,by simp [limitCap,limitTarget,←add_assoc],B.full_section,F.peak_eq G⟩

#print axioms full_section
#print axioms next_peak_builder
end LimitPeriods
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
