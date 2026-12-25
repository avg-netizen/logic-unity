import LogicUnity.CrossRepo.DotWalls3EpsilonRoofIsolated
import LogicUnity.CrossRepo.R3FirstLaws

namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source
open Walls3LocalizedIsoReflection
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal

variable {R:Rows} {n:ℕ} {L:O}

theorem Base.no_rowThree_at_cap (B:Base R n L) (hn:3≤n) {x:O}
    (hx:x < L*ω+L) : ¬ R 3 x (L*ω+L) := by
  intro T
  obtain ⟨y,lo,hi,edge⟩:= R3FirstLaws.third_target_rowOne_cofinal B.hR (by omega) (by omega) hn hx T
    (L*ω) (lt_add_of_pos_right _ B.pos)
  obtain ⟨a,rfl⟩:=exists_add_of_le lo.le
  have a0:0<a:=by simpa using lo
  have al:a<L:=(add_lt_add_iff_left _).mp hi
  exact B.m a al ((B.shift_top a0 al.le le_rfl le_rfl B.n1).mp edge)

theorem Base.no_row_at_cap_ge3 (B:Base R n L) {j:ℕ} (j3:3≤j) (jn:j≤n)
    {x:O} (hx:x < L*ω+L): ¬ R j x (L*ω+L) :=
  fun T=>Base.no_rowThree_at_cap B (j3.trans jn) hx (rowsN_mono B.hR (by omega) j3 jn T)

theorem Base.root_top_type (B:Base R n L) {a:O} (a0:0<a) (aL:a≤L)
    {j:ℕ} (j1:1≤j) (jn:j≤n) :
    R j (L*ω) (L*ω+a) ↔ j=1 ∨ (j=2 ∧ a=L) := by
  rcases j1.eq_or_lt with rfl|j2
  · simp [B.top_step a aL]
  by_cases E:a=L
  · subst a
    rcases (show 2≤j by omega).eq_or_lt with rfl|j3
    · simp [B.rowTwo_top]
    have not:=Base.no_row_at_cap_ge3 B (by omega : 3≤j) jn (lt_add_of_pos_right _ B.pos)
    simp [not, show j≠1 by omega, show j≠2 by omega]
  · have no:=B.no_short a a0 (lt_of_le_of_ne aL E)
    have nr:¬R j (L*ω) (L*ω+a):=fun T=>no (rowsN_mono B.hR (by decide) (by omega) jn T)
    simp [nr,E,show j≠1 by omega]

theorem Base.after_root_cap_type (B:Base R n L) {a:O} (a0:0<a) (aL:a<L)
    {j:ℕ} (j1:1≤j) (jn:j≤n) : ¬ R j (L*ω+a) (L*ω+L) := by
  intro T
  have e: R 1 (L*ω+a) (L*ω+L):=rowsN_mono B.hR le_rfl j1 jn T
  exact B.m a aL ((B.shift_top a0 aL.le le_rfl le_rfl B.n1).mp e)

theorem Base.finite_block_root_type (B:Base R n L) (k:ℕ) {a:O} (a0:0<a) (aL:a<L*ω)
    {j:ℕ} (j1:1≤j) (jn:j≤n) :
    R j (L*((k+1:ℕ):O)) (L*((k+1:ℕ):O)+a) ↔ j=1 := by
  rcases j1.eq_or_lt with rfl|jr
  · exact iff_of_true ((B.blk k).one a a0 aL) rfl
  · have no:¬R j (L*((k+1:ℕ):O)) (L*((k+1:ℕ):O)+a):=
      fun T => (B.blk k).two a a0 aL (rowsN_mono B.hR (by decide) (by omega) jn T)
    exact iff_of_false no (by omega)

theorem Base.finite_block_next_type (B:Base R n L) (k:ℕ) {a:O} (aL:a<L)
    {j:ℕ} (j1:1≤j) (jn:j≤n) :
    R j (L*((k+1:ℕ):O)+a) (L*((k+2:ℕ):O)) ↔ a=0∧j=1 := by
  have eq: L*((k+2:ℕ):O)=L*((k+1:ℕ):O)+L :=mul_succ_right L (k+1)
  rw [eq]
  rcases eq_zero_or_pos a with rfl|a0
  · rw [add_zero,Base.finite_block_root_type B k B.pos B.L_lt_top j1 jn]
    simp
  · have no:¬ R j (L*((k+1:ℕ):O)+a) (L*((k+1:ℕ):O)+L):=by
      intro T
      exact B.m a aL ((B.up (k+1) a0 aL.le le_rfl B.n1).mp (rowsN_mono B.hR le_rfl j1 jn T))
    exact iff_of_false no (fun h=>a0.ne' h.1)

theorem Base.finite_cross_type (B:Base R n L) (k:ℕ) {a y:O} (aL:a<L)
    (lo:L*((k+2:ℕ):O)≤y) (hi:y≤L*ω+L)
    {j:ℕ} (j1:1≤j) (jn:j≤n) :
    R j (L*((k+1:ℕ):O)+a) y ↔ a=0∧j=1 := by
  have xlt:L*((k+1:ℕ):O)+a < L*((k+2:ℕ):O):=by
    rw [show L*((k+2:ℕ):O)=L*((k+1:ℕ):O)+L from mul_succ_right L (k+1)]
    exact (add_lt_add_iff_left _).2 aL
  have hb:∀ z,L≤z→z<L*ω+L+1→R 1 L z:=fun _ h z=> (rowsN_laws1 B.hR B.n1).between B.rowOne_top h (Order.lt_add_one_iff.mp z)
  have E:=B.const_all hb (k:=k+2) xlt lo le_rfl (Order.lt_add_one_iff.mpr hi)
    ((B.mul_lt (k+2)).trans_le le_self_add |>.trans (lt_add_one _)) j1 jn
  exact E.trans (Base.finite_block_next_type B k aL j1 jn)

#print axioms Base.no_rowThree_at_cap
#print axioms Base.root_top_type
#print axioms Base.after_root_cap_type
#print axioms Base.finite_cross_type
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
