import LogicUnity.Lanes.AstraA8.HistoryRewindPlanner
import LogicUnity.Lanes.AstraA8.HistoryClearPlannerExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded.PaymentExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure

def R₅ : Pat := H₄++[nodeRow 0 5]
def rewindTerminal : R := ([4,5,6,7],1)
def rewindTape : Pat := R₅++[rewindTerminal]

private theorem rewind_control : Tape rewindTape ∧ A rewindTape := by
  have valid : Valid rewindTape := valid_iff_syntax.mpr (by decide)
  have clean : Clean rewindTape := by
    intro r m lb
    change r∈[_,_,nodeRow 0 3,nodeRow 0 4,nodeRow 0 5,rewindTerminal] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((by decide : ¬3≤fromEnd [0,1,2] 2) lb).elim
    · exact ((by decide : ¬3≤fromEnd [0,1,2,3] 2) lb).elim
    · exact .inl ⟨3,4,rfl⟩
    · exact .inl ⟨4,5,rfl⟩
    · exact .inl ⟨5,6,rfl⟩
    · exact .inr (.inr ⟨by decide,by decide⟩)
  have succ {P : Pat} {r : R} (old : A P) (cs : Raw.case (P++[r])=.successor) :
      A (P++[r]) := by
    refine Acc.intro _ ?_
    rintro Y ⟨n,e⟩
    have g := step_succ cs e
    rw [List.dropLast_concat] at g
    exact g.symm ▸ old
  have a₀ : A base := (ranked_iff_acc (valid_iff_syntax.mpr (by decide))).mp ⟨_,.zero (by decide)⟩
  have a₃ : A H₃ := succ a₀ (by decide)
  have a₄ : A H₄ := succ a₃ (by decide)
  have a₅ : A R₅ := succ a₄ (by decide)
  have a₆ : A (R₅++[nodeRow 0 6]) := succ a₅ (by decide)
  refine ⟨⟨valid,clean⟩,Acc.intro _ ?_⟩
  rintro Y ⟨n,call⟩
  have e := step_M (show Raw.case rewindTape=.M by decide)
    (show M rewindTape=some (R₅++[nodeRow 0 6]) by decide) call
  exact e.symm ▸ a₆

/-- The existing genuine saves are 3 and 5. Installing 6 forces
previously omitted name 4, so only 5 must be reopened. The first replay
save is already rank-certified; the result says nothing about 5 or 6. -/
theorem nonempty_minimum_rewind :
    Real [5,3] rewindTape ∧
    replayFamily rewindTape [5,3] {6}={3,4,5,6} ∧
    replayKeep [5,3] (replayFamily rewindTape [5,3] {6})=[3] ∧
    CanReplay rewindTape [5,3] [3] {6} [4,5,6] ∧
    ¬ (∃ B,CanReplay rewindTape [5,3] [5,3] {6} B) ∧
    Real [4,3] rewindTape := by
  obtain ⟨syn,a⟩ := rewind_control
  have old : Real [3] rewindTape := (first_two_dense_saves syn a).1 (by decide)
  have admitClear : Clear [3] 5 (rewindTape.drop (5-1)) := by
    rw [show rewindTape.drop (5-1)=[nodeRow 0 5,rewindTerminal] from by decide]
    intro r m x mx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · change x∈([0,1,2,5,6]:Row) at mx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mx
      rcases mx with rfl|rfl|rfl|rfl|rfl <;>
        first | exact .inl (by decide) | exact .inr (.inr (.inl (by decide)))
    simp only [rewindTerminal,List.mem_cons,List.not_mem_nil,or_false] at mx
    rcases mx with rfl|rfl|rfl|rfl
    · exact .inr (.inr (.inr ⟨by decide,by decide⟩))
    all_goals exact .inr (.inr (.inl (by decide)))
  have shape : H₄++rewindTape.drop (5-1)=rewindTape := by decide
  have cert := clear_block_of_one_save (show H₄.length+1=5 by decide) (by decide)
    (shape.symm ▸ syn.1) (shape.symm ▸ syn.2) (shape.symm ▸ a)
    (show ∀ x∈([3]:List ℕ),x<5 from by decide) admitClear (by simp)
  have world : Real [5,3] rewindTape := (old.saveAbove syn.1 (clean_stable syn.1 syn.2)
    (by decide) (by decide) (by decide)).mpr cert
  have v : ∀ x∈({6}:Finset ℕ),3≤x ∧ x≤rewindTape.length := by
    intro x m
    obtain rfl := Finset.mem_singleton.mp m
    decide
  obtain ⟨_,replay,_⟩ := minimum_rewind world v
  have replay' : CanReplay rewindTape [5,3] [3] {6} [4,5,6] := by
    have cut : replayKeep [5,3] (replayFamily rewindTape [5,3] {6})=[3] := by decide
    rw [cut] at replay
    have replayNames : (replayFamily rewindTape [5,3] {6} \ [3].toFinset).sort (·≤·)=[4,5,6] := by cbv
    rwa [replayNames] at replay
  refine ⟨world,by decide,by decide,replay',?_,(first_two_dense_saves syn a).2 (by decide)⟩
  intro bad
  have go := (replay_exact world world (fun _ m=>m) v).1.mp bad
  exact (by decide : ¬(5:ℕ)<4) (go 4 (by decide) 5 (by decide))

#print axioms nonempty_minimum_rewind
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded.PaymentExample
