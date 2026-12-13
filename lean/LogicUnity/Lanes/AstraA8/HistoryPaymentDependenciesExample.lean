import LogicUnity.Lanes.AstraA8.HistoryPaymentDependencies

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded.PaymentExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient RawStableFrontier
open RawCallOrder RawTransientClosure

def H₃ : Pat := base++[nodeRow 0 3]
def H₄ : Pat := H₃++[nodeRow 0 4]
def terminal : R := ([3,4,5,6],1)
def tape : Pat := H₄++[terminal]

private theorem acc_succ {P : Pat} {r : R} (old : A P) (cs : Raw.case (P++[r])=.successor) :
    A (P++[r]) := by
  refine Acc.intro _ ?_
  rintro Y ⟨n,e⟩
  have g := step_succ cs e
  rw [List.dropLast_concat] at g
  exact g.symm ▸ old

private theorem check_tape : Tape tape ∧ A tape := by
  have v : Valid tape := valid_iff_syntax.mpr (by decide)
  have initial : Clean base := by
    intro r m h
    simp only [base,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact ((by decide : ¬3≤fromEnd [0,1,2] 2) h).elim
    exact ((by decide : ¬3≤fromEnd [0,1,2,3] 2) h).elim
  have three : Clean H₃ := clean_app initial (by
    intro r m;obtain rfl:=List.mem_singleton.mp m
    exact .inl ⟨3,4,rfl⟩)
  have four : Clean H₄ := clean_app three (by
    intro r m;obtain rfl:=List.mem_singleton.mp m
    exact .inl ⟨4,5,rfl⟩)
  have whole : Clean tape := clean_app four (by
    intro r m;obtain rfl:=List.mem_singleton.mp m
    exact .inr (.inr ⟨by decide,by decide⟩))
  have a₀ : A base := (ranked_iff_acc (valid_iff_syntax.mpr (by decide))).mp ⟨_,.zero (by decide)⟩
  have a₃ : A H₃ := acc_succ a₀ (by decide)
  have a₄ : A H₄ := acc_succ a₃ (by decide)
  have a₅ : A (H₄++[nodeRow 0 5]) := acc_succ a₄ (by decide)
  refine ⟨⟨v,whole⟩,Acc.intro _ ?_⟩
  rintro Y ⟨n,call⟩
  have e := step_M (show Raw.case tape=.M by decide)
    (show M tape=some (H₄++[nodeRow 0 5]) by decide) call
  exact e.symm ▸ a₅

/-- A genuine ranked world can save 4 while leaving 3 unsaved.
Trying to add 5 then fails a support check, not a rank test.
The least tight schedule detects the need to reopen the earlier cut. -/
theorem ranked_world_has_earlier_support_debt :
    Real [4] tape ∧ ¬Real [5,4] tape ∧ supportAugment tape [4] {5}={3,5} ∧
    (¬∃ T,AppendTightSchedule tape [4] {5} T) ∧
    Real [4,3] tape ∧ Clear [4,3] 5 (tape.drop 4) := by
  obtain ⟨syn,rank⟩ := check_tape
  have u : Real [] tape := ⟨syn.1.base_len,rank⟩
  let H := tape.take 3
  let D := tape.drop 3
  have shape : H++D=tape := List.take_append_drop ..
  have clear : Clear [] 4 D := by
    rw [show D=[nodeRow 0 4,terminal] from by decide]
    intro r m x mx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · change x∈([0,1,2,4,5]:Row) at mx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mx
      rcases mx with rfl|rfl|rfl|rfl|rfl <;>
        first | exact .inl (by decide) | exact .inr (.inr (.inl (by decide)))
    simp only [terminal,List.mem_cons,List.not_mem_nil,or_false] at mx
    rcases mx with rfl|rfl|rfl|rfl
    · exact .inr (.inr (.inr ⟨by simp,by decide⟩))
    all_goals exact .inr (.inr (.inl (by decide)))
  have block := clear_block_of_one_save (show H.length+1=4 by decide) (by decide)
    (shape.symm ▸ syn.1) (shape.symm ▸ syn.2) (shape.symm ▸ rank) (by simp) clear (by simp)
  have pay : Real [4] tape := (u.saveAbove syn.1 (clean_stable syn.1 syn.2) (by decide)
    (by decide) (by simp)).mpr block
  have fails : ¬Clear [4] 5 (tape.drop (5-1)) :=
    uncleared_lower_name (A:=[]) (r:=terminal) (x:=3) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by simp)
  have repaired : Clear [4,3] 5 (tape.drop 4) := by
    rw [show tape.drop 4=[terminal] by decide]
    intro r m x mx
    obtain rfl := List.mem_singleton.mp m
    simp only [terminal,List.mem_cons,List.not_mem_nil,or_false] at mx
    rcases mx with rfl|rfl|rfl|rfl <;>
      first | exact .inr (.inl (by decide)) | exact .inr (.inr (.inl (by decide)))
  refine ⟨pay,?_,by decide,?_,(first_two_dense_saves syn rank).2 (by decide),repaired⟩
  · intro paid
    exact fails (Worlds.pushed.mp paid).2.2.2.2.1
  intro possible
  have necessary := (append_tight_schedule_iff (W:=tape) (Γ:=[4]) (S:={5})
    (by intro x hx; obtain rfl:=Finset.mem_singleton.mp hx; decide)).mp possible
  exact (by decide : ¬ (4:ℕ) < 3) (necessary 3 (by decide) 4 (by decide))

#print axioms ranked_world_has_earlier_support_debt
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded.PaymentExample
