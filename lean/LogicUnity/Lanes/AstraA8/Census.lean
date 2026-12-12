import LogicUnity.Lanes.AstraA8.Packets
namespace LogicUnity.Lanes.AstraA8.Five
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {P Z Q B V : Pat} {r t : R} {a c h i n : ℕ}

def first := base++[last5 0 1,tri 2 4]
def second := base++[last5 0 1,([0,1,4,5],1)]
def first1 := base++[last5 0 1,([0,1,4,5],1),([0,1,4,5,6],2)]
def first2 := base++[last5 0 1,([0,1,4,5],1),tri 4 5,mid 4 5,last5 4 5]
def second1 := base++[last5 0 1,tri 1 4,mid 1 4,last5 1 4]

theorem pull (m : Raw.case P=.M) (cp : copied P=some Q) (e : M P=some Q)
    (ans : Ranked Q ∧ Dry Q) : Ranked P ∧ Dry P := by
  obtain ⟨⟨a,u⟩,d⟩ := ans
  refine ⟨⟨a,.trans m e u⟩,?_⟩
  intro W path
  rcases Relation.ReflTransGen.cases_tail path with eq|⟨Y,path',go⟩
  · subst W; exact fun _=>e.trans cp.symm
  rw [step_M m e go.choose_spec] at path'
  exact d _ path'

theorem first_ranked : Ranked first ∧ Dry first := by
  apply pull (Q:=first1) (by decide) (by decide) (by decide)
  apply pull (Q:=first2) (by decide) (by decide) (by decide)
  have v : Valid first2 := valid_iff_syntax.mpr (by decide)
  have g : Packed first2 := by
    intro t m l
    simp only [first2,base,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with (rfl|rfl)|rfl|rfl|rfl|rfl|rfl
    all_goals try exact absurd l (show ¬4<3 by decide)
    all_goals try exact absurd l (show ¬4<4 by decide)
    · exact ⟨0,1,rfl,by decide,by decide,by decide⟩
    · exact ⟨4,5,rfl,by decide,by decide,by decide⟩
  exact ⟨packed_ranked v g,packed_dry v g⟩

theorem second_ranked : Ranked second ∧ Dry second := by
  apply pull (Q:=second1) (by decide) (by decide) (by decide)
  have v : Valid second1 := valid_iff_syntax.mpr (by decide)
  have g : Packed second1 := by
    intro t m l
    simp only [second1,base,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with (rfl|rfl)|rfl|rfl|rfl|rfl
    all_goals try exact absurd l (show ¬4<3 by decide)
    all_goals try exact absurd l (show ¬4<4 by decide)
    · exact ⟨0,1,rfl,by decide,by decide,by decide⟩
    · exact ⟨1,4,rfl,by decide,by decide,by decide⟩
  exact ⟨packed_ranked v g,packed_dry v g⟩

#print axioms first_ranked
#print axioms second_ranked
end LogicUnity.Lanes.AstraA8.Five
