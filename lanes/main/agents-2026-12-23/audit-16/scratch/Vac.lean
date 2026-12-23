import LogicUnity.CrossRepo.RoadCrossRootOpsCountFive
import LogicUnity.CrossRepo.RoadCrossRootOpsLiftGap
import LogicUnity.CrossRepo.RoadCrossRootOpsLiftAnti
import LogicUnity.CrossRepo.RoadCrossRootBasesExactFive
import LogicUnity.CrossRepo.RoadCrossRootWqoZlow
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Audit
open Ordinal LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nest
example : ((Finset.univ : Finset (Cla × Count.Op)).filter fun x => ans5 x.1 x.2 = none).card = 2 := by decide
example : Fintype.card (Cla × Count.Op) = 56 := by decide
/-- No tape of the recursive class falls under rule 2 or 3. -/
theorem tree_no_del {X : Pat} (h : TreeIn X) : Raw.case X ≠ .del ∧ Raw.case X ≠ .successor := by
  obtain ⟨U,rfl,h⟩ := h
  have b : Blo .ordZ U := .inl h
  refine ⟨fun r => (blo_root b).free.here r, fun r => linked_succ (blo_linked b) (fun e => ?_) r⟩
  have := tree_least ⟨U,rfl,h⟩
  rw [e] at this; exact absurd this (by decide)
def lab (M r : ℕ) : ℕ := if r = 4 then 1 else if r = 5 then M else if r = 6 then M-1 else 0
/-- The hypothesis of `GapLaw` holds for trees with labels below the top one that grow without bound. -/
theorem tl_path (M : ℕ) (h : 3 ≤ M) : Tl id (lab M) 6 M where
  two := by omega
  gr := ⟨fun i a b => by simp only [id]; omega,fun i a b => by simp only [id]; omega⟩
  std := ⟨fun p q a b c d e => by simp only [id] at e; omega,fun p q i a b c d C m k => by
    have n := C.num
    exfalso
    have : p ≤ 4 := by omega
    have : q ≤ 5 := by omega
    interval_cases p <;> interval_cases q <;> simp [lab] at n <;> omega⟩
  up := fun p q a b c C => by
    intro i i1 qi N gt
    have o := C.one
    have n := C.num
    have hq : q ≤ 5 := by omega
    have : i ≤ 3 := by omega
    interval_cases q <;> interval_cases p <;> simp [lab] at o n <;> (obtain rfl : i = 1 := by omega) <;> refine .inr ⟨by simp only [id]; try omega,?_⟩ <;> simp [lab]
  rt := ⟨fun i a b => by simp only [id]; interval_cases i <;> simp [lab] <;> (try omega),fun p c a b z q => by
    obtain ⟨q1,q2,_⟩ := q
    simp only [id] at q2
    subst q2
    have : p ≤ 5 := by omega
    interval_cases p <;> simp [lab] at z ⊢ <;> (try omega)⟩
  top := fun r a b => by simp only [lab]; split_ifs <;> omega
  rise := fun p c a b q u => by
    obtain ⟨q1,q2,_⟩ := q
    simp only [id] at q2
    subst q2
    have : p ≤ 5 := by omega
    interval_cases p <;> simp [lab] at u ⊢ <;> omega
/-- Its conclusion can fail for a pair. -/
theorem no_umap (M N : ℕ) (h : 3 ≤ N) (l : N < M) : ¬ ∃ f, UMap id (tp M (lab M)) 6 id (tp N (lab N)) 6 f := by
  rintro ⟨f,m⟩
  have a := m.mono 5 6 (by omega) (by omega) le_rfl
  have b := m.mono 4 5 (by omega) (by omega) (by omega)
  have c := m.mono 3 4 (by omega) (by omega) (by omega)
  have d := m.mono 2 3 (by omega) (by omega) (by omega)
  have e := m.le 6 (by omega) le_rfl
  have two := m.two
  have s : f 6 = 6 := by omega
  have n := m.num 6 (by omega) le_rfl
  rw [s] at n
  have x : lab M 6 = M-1 := rfl
  have y : lab N 6 = N-1 := rfl
  rw [tp,tp,x,y,if_neg (by omega),if_neg (by omega)] at n
  have := ENat.coe_le_coe.mp n
  omega
#print axioms tl_path
#print axioms tree_no_del
#print axioms no_umap
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Audit
