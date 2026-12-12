import LogicUnity.CrossRepo.CheckedRawCallOrder
import Mathlib.Order.IsNormal

/-! A geometry only needs to lift each required branch
separately. No simultaneous choice or coherent sequence of
auxiliary witnesses is part of the interface. -/
namespace LogicUnity.CrossRepo.RawOrdinalCover

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawCallOrder CheckedRawCallOrder OmegaLinedSeeds

universe u v

/-- A uniform bound on the second coordinate converts
lexicographic descent into a single ordinal budget. -/
theorem lex_budget_lt {weight a b s t : Ordinal.{v}} (small : s<weight)
    (descends : a<b ∨ (a=b ∧ s<t)) : weight*a+s<weight*b+t := by
  rcases descends with lower|⟨rfl,h⟩
  · calc
      weight*a+s < weight*a+weight := add_lt_add_right small _
      _ = weight*(a+1) := (mul_add_one _ _).symm
      _ ≤ weight*b := mul_le_mul_right (add_one_le_iff.mpr lower) _
      _ ≤ weight*b+t := le_add_right le_rfl
  · exact add_lt_add_right h _

structure Cover (R : Type u) where
  budget : R → Ordinal.{v}
  realizes : R → Pat → Prop
  refineBranch : ∀ x p,realizes x p → ∀ i,needs p i →
    ∃ y q,budget y<budget x ∧ rawStep p i=some q ∧ realizes y q

theorem Cover.rank_bounded {R : Type u} (C : Cover.{u,v} R)
    (x : R) (p : Pat) (h : C.realizes x p) :
    ∃ α,HasRankRaw p α ∧ Ordinal.lift.{v} α≤C.budget x := by
  have wf : WellFounded (fun a b : R=>C.budget a<C.budget b) :=
    InvImage.wf C.budget Ordinal.lt_wf
  induction x using wf.induction generalizing p with
  | h x ih =>
    have children (i : ℕ) (need : needs p i) :
        ∃ q α,rawStep p i=some q ∧ HasRankRaw q α ∧ Ordinal.lift.{v} α<C.budget x := by
      obtain ⟨y,q,less,hq,real⟩ := C.refineBranch x p h i need
      obtain ⟨α,hr,ord⟩ := ih y less q real
      exact ⟨q,α,hq,hr,ord.trans_lt less⟩
    cases c : case p with
    | zero => exact ⟨0,.zero c,by simp⟩
    | del =>
      obtain ⟨q,α,step,hr,bd⟩ := children 0 (by simp [needs,c])
      have eq : p.dropLast=q := by simpa [rawStep,c] using step
      exact ⟨α,.del c (eq.symm ▸ hr),bd.le⟩
    | successor =>
      obtain ⟨q,α,step,hr,bd⟩ := children 0 (by simp [needs,c])
      have eq : p.dropLast=q := by simpa [rawStep,c] using step
      exact ⟨α+1,.succ c (eq.symm ▸ hr),by rw [Ordinal.lift_add_one,add_one_le_iff]; exact bd⟩
    | M =>
      obtain ⟨q,α,step,hr,bd⟩ := children 0 (by simp [needs,c])
      exact ⟨α,.trans c (by simpa [rawStep,c] using step) hr,bd.le⟩
    | limit =>
      classical
      have each (i : ℕ) : ∃ q α,E p (i+1)=some q ∧ HasRankRaw q α ∧
          Ordinal.lift.{v} α<C.budget x := by
        simpa [rawStep,c] using children i (by simp [needs,c])
      choose q f e hr bd using each
      refine ⟨⨆ i,f i,.lim f q c e hr,?_⟩
      have norm : Order.IsNormal (Ordinal.lift.{v,0}) :=
        (Ordinal.liftInitialSeg.{v,0}).isNormal
      rw [norm.map_iSup Ordinal.bddAbove_of_small]
      exact Ordinal.iSup_le (fun i=>(bd i).le)

theorem Cover.checkedOrder_wellFounded {R : Type u} (C : Cover.{u,v} R)
    (all : ∀ p,patternSyntax p=true → ∃ x,C.realizes x p) :
    WellFounded CheckedLT := by
  apply checkedOrder_iff_ranks.mpr
  intro p ok
  obtain ⟨x,h⟩ := all p ok
  obtain ⟨α,hα,_⟩ := C.rank_bounded x p h
  exact ⟨α,hα⟩

end LogicUnity.CrossRepo.RawOrdinalCover

#print axioms LogicUnity.CrossRepo.RawOrdinalCover.lex_budget_lt
#print axioms LogicUnity.CrossRepo.RawOrdinalCover.Cover.rank_bounded
#print axioms LogicUnity.CrossRepo.RawOrdinalCover.Cover.checkedOrder_wellFounded
