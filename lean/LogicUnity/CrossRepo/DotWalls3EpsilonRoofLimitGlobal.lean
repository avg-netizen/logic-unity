import LogicUnity.CrossRepo.DotWalls3EpsilonRoofLimitP3
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw
open RnCarlsonRecurrence (NoRow2Across)
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H:O}
noncomputable def limitCap (L:O):O:=limitTarget L+1
def universalP3Matrix:Matrix:=
  .conj (.neg (.le 2 1)) (.conj (.neg (.le 3 2)) (.conj (.row 2 1 2)
    (.conj (.row 1 2 3) (.neg (.conj (.le 1 0) (.neg (.row 1 1 0)))))))

theorem universalP3_eval (B:Base R n L) (x:Fin 3→O) (z:Fin 1→O):
    universalP3Matrix.eval R (·≤n) false (push 1 z (push 3 x fun _=>0))↔
      x 0 < x 1∧x 1 < x 2∧R 2 (x 0) (x 1)∧R 1 (x 1) (x 2)∧(x 0≤z 0→R 1 (x 0) (z 0)):=by
  simp [universalP3Matrix,Matrix.eval,push,not_le,B.hn,B.n1]

namespace LimitPeriods
local notation "Q" => limitRoot L
local notation "M" => limitTarget L
local notation "T" => limitCap L

theorem no_extra_target (B:LimitPeriods R n L H) {t:O} (mt:M < t):¬R 2 Q t:=by
  intro rel
  have st:T < t:=by
    refine lt_of_le_of_ne (Order.add_one_le_of_lt mt) fun e=>?_
    have lim:=RnAllRowCore313.strict_row_target_isLimit B.base.hR B.base.hn le_rfl B.base.hn (B.Q_lt_M.trans mt) rel
    rw [←e] at lim
    exact Order.not_isSuccLimit_succ M (by simpa [limitCap,Order.succ_eq_add_one] using lim)
  have scope:universalP3Matrix.inScope ([3,1].sum+0):=by simp [universalP3Matrix,Matrix.inScope]
  have tr:=((B.base.hR.2 2 (by decide) B.base.hn _ _).1 rel).2 [3,1] (by simp) 0 universalP3Matrix scope
    (fun _=>0) (fun _ h=>False.elim (Nat.not_lt_zero _ h))
  rw [sigma_two,sigma_two] at tr
  have up:∃ x:Fin 3→O,(∀ i,x i < t)∧∀ z:Fin 1→O,(∀ i,z i < t)→
      universalP3Matrix.eval R (·≤n) false (push 1 z (push 3 x fun _=>0)):=by
    refine ⟨![Q,M,T],?_,?_⟩
    · intro i;fin_cases i
      · exact B.Q_lt_M.trans mt
      · exact mt
      · exact st
    · intro z hz
      apply (universalP3_eval B.base _ z).mpr
      refine ⟨B.Q_lt_M,lt_add_one _,B.M_rowTwo,B.M_succ,fun h=>?_⟩
      exact (rowsN_laws1 B.base.hR B.base.n1).between (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn rel) h (hz 0).le
  obtain ⟨x,xQ,univ⟩:=tr.mpr up
  obtain ⟨xy,yz,two,one,_⟩:=(universalP3_eval B.base x (fun _=>0)).mp (univ (fun _=>0) (fun _=>B.pos))
  have reach:R 1 (x 0) Q:=by
    apply rowsN_closed1 B.base.hR B.base.n1 _ _ (xQ 0).le
    intro p pp
    let z:=max (x 0) (p+1)
    have zp:p < z:=(lt_add_one p).trans_le (le_max_right _ _)
    have zQ:z < Q:=max_lt (xQ 0) (B.succLimit.add_one_lt pp)
    exact ⟨z,zp,zQ,((universalP3_eval B.base x (fun _=>z)).mp (univ _ (fun _=>zQ))).2.2.2.2 (le_max_left _ _)⟩
  exact B.no_p3_below (xQ 0) reach ⟨x 1,x 2,xy,yz,two,one⟩

theorem cap_bound (B:LimitPeriods R n L H):T≤H:=
  (B.builder 0).Qbound (rowsN_trans B.base.hR le_rfl B.base.n1
    (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn B.M_rowTwo) B.M_succ)

theorem no_across_cap (B:LimitPeriods R n L H) (γ:O):NoRow2Across R T γ:=by
  intro x xt y ty _ rel
  rcases lt_trichotomy x Q with low|eq|high
  · exact B.incoming x low y ((B.Q_lt_M.le.trans le_self_add).trans ty.le) rel
  · subst x;exact B.no_extra_target (lt_add_one M |>.trans ty) rel
  rcases lt_trichotomy x M with low|eq|high'
  · exact B.inner_dead high low ((lt_add_one M).le.trans ty.le) (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn rel)
  · subst x;exact B.M_sharp ty (rowsN_mono B.base.hR le_rfl (by decide) B.base.hn rel)
  have eq:x=T:=le_antisymm xt (Order.add_one_le_of_lt high')
  subst x
  have lim:=strict_row_source_isLimit B.base.hR (j:=2) (by decide) B.base.hn ty rel
  exact Order.not_isSuccLimit_succ M (by simpa [limitCap,Order.succ_eq_add_one] using lim)

theorem cap_no_succ (B:LimitPeriods R n L H):¬R 1 T (T+1):=by
  intro rel
  have lim:=strict_row_source_isLimit B.base.hR (j:=1) (by decide) B.base.n1 (lt_add_one T) rel
  exact Order.not_isSuccLimit_succ M (by simpa [limitCap,Order.succ_eq_add_one] using lim)

theorem global_shift (B:LimitPeriods R n L H) {a b:O} (ab:a≤b) {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (T+a) (T+b)↔R j a b:=by
  rcases eq_zero_or_pos a with rfl|ap
  · rcases eq_zero_or_pos b with rfl|bp
    · exact iff_of_true (rowsN_refl B.base.hR jn _) (rowsN_refl B.base.hR jn _)
    have no:¬R j (T+0) (T+b):=fun rel=>B.cap_no_succ
      ((rowsN_laws1 B.base.hR B.base.n1).between (rowsN_mono B.base.hR le_rfl j1 jn (by simpa using rel))
        le_self_add (Order.add_one_le_of_lt (lt_add_of_pos_right _ bp)))
    have no0:¬R j 0 b:=fun rel=>(strict_row_source_isLimit B.base.hR (j:=j) (by omega) jn bp rel).bot_lt.false
    exact iff_of_false no no0
  exact mainStructuralLemmaN B.base.hR B.base.hn b (B.no_across_cap b) a b ap ab le_rfl j j1 jn

#print axioms no_extra_target
#print axioms cap_bound
#print axioms global_shift
end LimitPeriods
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
