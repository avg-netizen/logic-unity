import LogicUnity.CrossRepo.DotWalls3EpsilonRoofDoubleP3
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw
open RnCarlsonRecurrence (NoRow2Across)
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H:O}
noncomputable def secondCap (L:O):O:=secondRoot L+secondWidth L+1

def universalDoubleMatrix:Matrix:=
  .conj (.neg (.le 2 1)) (.conj (.neg (.le 3 2)) (.conj (.neg (.le 4 3)) (.conj (.neg (.le 5 4))
    (.conj (.row 2 1 2) (.conj (.row 1 2 3) (.conj (.row 2 1 4) (.conj (.row 1 4 5)
      (.neg (.conj (.le 1 0) (.neg (.row 1 1 0)))))))))))

theorem universalDouble_eval (B:Base R n L) (x:Fin 5→O) (z:Fin 1→O):
    universalDoubleMatrix.eval R (·≤n) false (push 1 z (push 5 x fun _=>0))↔
    x 0 < x 1∧x 1 < x 2∧x 2 < x 3∧x 3 < x 4∧R 2 (x 0) (x 1)∧R 1 (x 1) (x 2)∧
    R 2 (x 0) (x 3)∧R 1 (x 3) (x 4)∧(x 0≤z 0→R 1 (x 0) (z 0)):=by
  simp [universalDoubleMatrix,Matrix.eval,push,not_le,B.hn,B.n1]

namespace SecondPeriods
local notation "Q" => secondRoot L
local notation "N" => Q+secondWidth L
local notation "C" => secondCap L

theorem no_extra_target (B:SecondPeriods R n L H) {t:O} (nt:N < t):¬R 2 Q t:=by
  intro rel
  have F:=B.infinity
  have st:C < t:=by
    refine lt_of_le_of_ne (Order.add_one_le_of_lt nt) fun e=>?_
    have lim:=RnAllRowCore313.strict_row_target_isLimit B.base.hR B.base.hn le_rfl B.base.hn (F.Q_lt.trans nt) rel
    rw [←e] at lim
    exact Order.not_isSuccLimit_succ N (by simpa [secondCap,Order.succ_eq_add_one] using lim)
  have scope:universalDoubleMatrix.inScope ([5,1].sum+0):=by simp [universalDoubleMatrix,Matrix.inScope]
  have tr:=((B.base.hR.2 2 (by decide) B.base.hn _ _).1 rel).2 [5,1] (by simp) 0 universalDoubleMatrix scope
    (fun _=>0) (fun _ h=>False.elim (Nat.not_lt_zero _ h))
  rw [sigma_two,sigma_two] at tr
  have mc:Q+L*ω+1 < N:=by simpa [postWidth,←add_assoc] using F.C0_lt
  have up:∃ x:Fin 5→O,(∀ i,x i < t)∧∀ z:Fin 1→O,(∀ i,z i < t)→
      universalDoubleMatrix.eval R (·≤n) false (push 1 z (push 5 x fun _=>0)):=by
    refine ⟨![Q,Q+L*ω,Q+L*ω+1,N,C],?_,?_⟩
    · intro i;fin_cases i
      · exact (F.peak.Q_lt_M.trans (lt_add_one _)).trans (mc.trans nt)
      · exact (lt_add_one _).trans (mc.trans nt)
      · exact mc.trans nt
      · exact nt
      · exact st
    · intro z hz
      refine (universalDouble_eval B.base _ z).2 ⟨F.peak.Q_lt_M,lt_add_one _,mc,lt_add_one _,F.peak.M_rowTwo,F.peak.M_succ,F.N_rowTwo,F.N_succ,fun h=>?_⟩
      exact (rowsN_laws1 B.base.hR B.base.n1).between (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn rel) h (hz 0).le
  obtain ⟨x,xQ,univ⟩:=tr.mpr up
  obtain ⟨xy,yz,zu,uv,two,one,two',one',_⟩:=(universalDouble_eval B.base x (fun _=>0)).mp (univ (fun _=>0) (fun _=>B.pos))
  have reach:R 1 (x 0) Q:=by
    apply rowsN_closed1 B.base.hR B.base.n1 _ _ (xQ 0).le
    intro p pp
    let z:=max (x 0) (p+1)
    have zp:p < z:=(lt_add_one p).trans_le (le_max_right _ _)
    have zQ:z < Q:=max_lt (xQ 0) (B.succLimit.add_one_lt pp)
    exact ⟨z,zp,zQ,((universalDouble_eval B.base x (fun _=>z)).mp (univ _ (fun _=>zQ))).2.2.2.2.2.2.2.2 (le_max_left _ _)⟩
  exact B.no_double_below (xQ 0) reach ⟨x 1,x 2,x 3,x 4,xy,yz,zu,uv,two,one,two',one'⟩

theorem cap_bound (B:SecondPeriods R n L H):C≤H:=
  (B.builder 0).Qbound (rowsN_trans B.base.hR le_rfl B.base.n1
    (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn B.infinity.N_rowTwo) B.infinity.N_succ)

theorem no_across_cap (B:SecondPeriods R n L H) (γ:O):NoRow2Across R C γ:=by
  intro x xc y cy ye rel
  have F:=B.infinity
  rcases lt_trichotomy x Q with low|eq|high
  · exact B.incoming x low y (F.Q_lt.le.trans (le_self_add.trans cy.le)) rel
  · subst x;exact B.no_extra_target ((lt_add_one N).trans cy) rel
  rcases lt_trichotomy x N with low|eq|high'
  · exact F.inner_dead high low (le_self_add.trans cy.le) (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn rel)
  · subst x;exact F.N_sharp cy (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn rel)
  have eq:x=C:=le_antisymm xc (Order.add_one_le_of_lt high')
  subst x
  have lim:=strict_row_source_isLimit B.base.hR (j:=2) (by decide) B.base.hn cy rel
  exact Order.not_isSuccLimit_succ N (by simpa [secondCap,Order.succ_eq_add_one] using lim)

theorem global_shift (B:SecondPeriods R n L H) {a b:O} (ab:a≤b) {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (C+a) (C+b)↔R j a b:=by
  rcases eq_zero_or_pos a with rfl|ap
  · rcases eq_zero_or_pos b with rfl|bp
    · exact iff_of_true (rowsN_refl B.base.hR jn _) (rowsN_refl B.base.hR jn _)
    have no:¬R j (C+0) (C+b):=by
      intro T
      have rel:R 1 C (C+b):=rowsN_mono B.base.hR le_rfl j1 jn (by simpa using T)
      have lim:=strict_row_source_isLimit B.base.hR (j:=1) (by decide) B.base.n1 (lt_add_of_pos_right _ bp) rel
      exact Order.not_isSuccLimit_succ N (by simpa [secondCap,Order.succ_eq_add_one] using lim)
    have no0:¬R j 0 b:=fun T=>(strict_row_source_isLimit B.base.hR (j:=j) (by omega) jn bp T).bot_lt.false
    exact iff_of_false no no0
  exact mainStructuralLemmaN B.base.hR B.base.hn b (B.no_across_cap b) a b ap ab le_rfl j j1 jn

#print axioms no_extra_target
#print axioms global_shift
end SecondPeriods
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
