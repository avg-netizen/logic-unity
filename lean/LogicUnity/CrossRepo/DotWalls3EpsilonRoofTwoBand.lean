import LogicUnity.CrossRepo.DotWalls3EpsilonRoofSecondAfter
import LogicUnity.CrossRepo.R3FirstLaws
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H:O}
local notation "P" => L*ω+L
local notation "Q" => P*ω

/-- Signed comparison data for a rooted double block, with
one proper row-two target at its intervening cap, and a
following interval copied from zero. The second interval
has arbitrary open length d; no finiteness is assumed. -/
structure TwoBand (R:Rows) (n:ℕ) (L A d:O):Prop where
  reach:∀ b < L+d,R 1 A (A+b)
  inner:∀ a b,0 < a→a≤b→b≤L→∀ j,1≤j→j≤n→(R j (A+a) (A+b)↔R j a b)
  noShort:∀ b,0 < b→b < L→¬R 2 A (A+b)
  capTwo:R 2 A (A+L)
  capNo3:∀ j,3≤j→j≤n→¬R j A (A+L)
  noAfter:∀ b,0 < b→b < d→¬R 2 A (A+L+b)
  after:∀ a b,a≤b→b < d→∀ j,1≤j→j≤n→(R j (A+L+a) (A+L+b)↔R j a b)

namespace TwoBand
theorem root_type (hR:presents (·≤n) false R) (hn:2≤n)
    {A d:O} (B:TwoBand R n L A d) {b:O} (bp:0 < b) (bd:b < L+d)
    {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j A (A+b)↔j=1∨(j=2∧b=L):=by
  rcases j1.eq_or_lt with rfl|jr
  · exact iff_of_true (B.reach b bd) (Or.inl rfl)
  rcases lt_trichotomy b L with low|rfl|high
  · exact iff_of_false (fun T=>B.noShort b bp low (rowsN_mono hR (by decide) (by omega) jn T))
      (by simp [show j≠1 by omega,low.ne])
  · rcases (show 2≤j by omega).eq_or_lt with rfl|j3
    · exact iff_of_true B.capTwo (by simp)
    · exact iff_of_false (B.capNo3 j (by omega) jn) (by simp [show j≠1 by omega,show j≠2 by omega])
  · obtain ⟨t,eq⟩:=exists_add_of_le high.le
    have tp:0 < t:=by simpa [eq] using high
    have td:t < d:=(add_lt_add_iff_left L).1 (eq ▸ bd)
    have no:¬R j A (A+b):=by
      intro T
      exact B.noAfter t tp td (by rw [add_assoc,←eq];exact rowsN_mono hR (by decide) (by omega) jn T)
    exact iff_of_false no (by simp [show j≠1 by omega,high.ne'])

theorem compare (hR:presents (·≤n) false R) (hn:2≤n) (min:Min1 (R 1) L)
    {A A' d d':O} (B:TwoBand R n L A d) (C:TwoBand R n L A' d')
    {a b:O} (ab:a < b) (bd:b < L+d) (bd':b < L+d')
    {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (A+a) (A+b)↔R j (A'+a) (A'+b) := by
  rcases eq_zero_or_pos a with rfl|ap
  · simp only [add_zero]
    exact (B.root_type hR hn ab bd j1 jn).trans (C.root_type hR hn ab bd' j1 jn).symm
  rcases lt_or_ge a L with aL|la
  · rcases le_or_gt b L with bl|lb
    · exact (B.inner a b ap ab.le bl j j1 jn).trans (C.inner a b ap ab.le bl j j1 jn).symm
    · have no (Z:O) (s:O) (F:TwoBand R n L Z s):¬ R j (Z+a) (Z+b):=by
        intro T
        have u:R 1 (Z+a) (Z+L):=(rowsN_laws1 hR (by omega)).between (rowsN_mono hR le_rfl j1 jn T)
          ((add_lt_add_iff_left _).2 aL).le ((add_lt_add_iff_left _).2 lb).le
        exact min a aL ((F.inner a L ap aL.le le_rfl 1 le_rfl (by omega)).1 u)
      exact iff_of_false (no A d B) (no A' d' C)
  · obtain ⟨a',rfl⟩:=exists_add_of_le la
    obtain ⟨b',rfl⟩:=exists_add_of_le (la.trans ab.le)
    rw [←add_assoc,←add_assoc,←add_assoc,←add_assoc]
    have ab':a'≤b':=(add_lt_add_iff_left L).1 ab |>.le
    have bb:b'<d:=(add_lt_add_iff_left L).1 bd
    have bb':b'<d':=(add_lt_add_iff_left L).1 bd'
    exact (B.after a' b' ab' bb j j1 jn).trans (C.after a' b' ab' bb' j j1 jn).symm
end TwoBand

namespace LongBase
theorem Q_no3 (B:LongBase R n L H) {j:ℕ} (j3:3≤j) (jn:j≤n) {t:O} (qt:Q < t):¬R j Q t:=by
  intro T
  obtain ⟨x,_,xq,rel⟩:=R3FirstLaws.third_source_rowTwo_cofinal B.base.hR B.base.n1 B.base.hn (j3.trans jn) qt
    (rowsN_mono B.base.hR (by decide) j3 jn T) 0 (B.pos.trans (by simpa using B.period_lt 1))
  exact cap_omega_cut B.base x xq _ le_rfl rel

theorem anchor1_twoBand (B:LongBase R n L H) (m:ℕ):TwoBand R n L (P*(m:O)+L*ω) Q:=by
  let A:=P*(m:O)+L*ω
  have e:A+L=P*((m+1:ℕ):O):=by
    rw [show P*((m+1:ℕ):O)=P*(m:O)+P from mul_succ_right P m];exact add_assoc _ _ _
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro b bnd
    have small:A+b < Q:=by
      rcases lt_or_ge b L with low|high
      · exact ((add_lt_add_iff_left _).2 low).trans_le (by rw [e];exact (B.period_lt (m+1)).le)
      · obtain ⟨c,rfl⟩:=exists_add_of_le high
        rw [←add_assoc,e]
        exact B.periodic_add_lt (m+1) ((add_lt_add_iff_left L).1 bnd)
    exact (rowsN_laws1 B.base.hR B.base.n1).between (B.anchor1_reach m) le_self_add (small.le.trans B.long)
  · intro a b ap ab bL j j1 jn
    rw [add_assoc,add_assoc]
    exact (cap_shift_mul B.base m ((add_le_add_iff_left _).2 ab) j1 jn).trans (B.base.shift_top ap ab bL j1 jn)
  · intro b bp bL
    rw [add_assoc]
    exact fun T=>B.base.no_short b bp bL ((cap_shift_mul B.base m le_self_add (by decide) B.base.hn).1 T)
  · rw [add_assoc]
    exact (cap_shift_mul B.base m le_self_add (by decide) B.base.hn).2 B.base.rowTwo_top
  · intro j j3 jn
    rw [add_assoc]
    exact fun T=>Base.no_row_at_cap_ge3 B.base j3 jn (lt_add_of_pos_right _ B.base.pos) ((cap_shift_mul B.base m le_self_add (by omega) jn).1 T)
  · intro b bp bl
    rw [add_assoc,add_assoc]
    exact fun T=>no_second_top_target B.base (lt_add_of_pos_right _ bp)
      ((cap_shift_mul B.base m (le_self_add.trans le_self_add) (by decide) B.base.hn).1 (by simpa only [add_assoc] using T))
  · intro a b ab bl j j1 jn
    change R j (A+L+a) (A+L+b) ↔ _
    rw [e]
    exact cap_shift_mul B.base (m+1) ab j1 jn

theorem Q_twoBand (B:LongBase R n L H) {d:O} (dL:d≤L)
    (reach:∀ b < d,R 1 Q (Q+L+b)) :TwoBand R n L Q d:=by
  refine ⟨?_,fun _ _ ap ab bL j j1 jn=>shift_second B ap ab bL j1 jn,
    fun b bp bL=>no_short_second B b bp bL,B.Q_rowTwo,?_,?_,?_⟩
  · intro b bl
    rcases le_or_gt b L with low|high
    · exact B.Q_block_reach b low
    obtain ⟨a,rfl⟩:=exists_add_of_le high.le
    rw [←add_assoc]
    exact reach a ((add_lt_add_iff_left _).1 bl)
  · exact fun j j3 jn=>B.Q_no3 j3 jn (lt_add_of_pos_right _ B.base.pos)
  · exact fun b bp bd=>no_short_after_second B b bp (bd.trans_le dL)
  · exact fun a b ab bd j j1 jn=>shift_after_second B ab (bd.le.trans dL) j1 jn

#print axioms TwoBand.compare
#print axioms LongBase.anchor1_twoBand
#print axioms LongBase.Q_twoBand
end LongBase
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
