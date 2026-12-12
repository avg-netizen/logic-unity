import LogicUnity.Lanes.AstraA6.InitTenthCompletion

/-! The first two singleton moves after the four-entry completion
preserve its new even archive for every positive-child shift. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def tenthPostTerm : Bool → Row × ℕ
  | false=>([877,878,879,880,881,882,883,884,885,886,887,888,889],6)
  | true=>([885,886,887,888,889],2)

def tenthPostTail : Row × ℕ := ([877,878,879,880,881,883,884,887,888,889],5)

def tenthPostSuffix : Pat :=
  (eighthFill 0++([initNinthFive 0,ninthFilledEven 0]++(initTenthFilledRows 0).take 4))

def tenthPostState (n : ℕ) (r : Row × ℕ) : Pat :=
  seventhGapFrame n tenthPostSuffix++[mapRow (seventhGapMap n) r]

private theorem old_ninth_frame :
    LocallyStable (seventhGapRef++(eighthFill 0++[initNinthFive 0,ninthFilledEven 0])) := by
  have W : LocallyStable (seventhGapRef++(eighthFill 0++[initNinthFive 0])) := by
    intro r hr h
    rw [←List.append_assoc] at hr ⊢
    rcases List.mem_append.mp hr with left|right
    · exact local_append ((locals_append_even seventh_gap_reference_local (eighth_fill_even 0)) _ left h) _
    · obtain rfl := List.mem_singleton.mp right
      decide +kernel
  rw [show [initNinthFive 0,ninthFilledEven 0]=[initNinthFive 0]++[ninthFilledEven 0] from rfl,
    ←List.append_assoc,←List.append_assoc]
  apply locals_append_even W
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  decide

theorem tenth_post_frame_local :
    LocallyStable (seventhGapRef++tenthPostSuffix) := by
  change LocallyStable (seventhGapRef++(eighthFill 0++([initNinthFive 0,ninthFilledEven 0]++(initTenthFilledRows 0).take 4)))
  rw [←List.append_assoc,←List.append_assoc]
  exact locals_append_even old_ninth_frame (by decide +kernel)

private theorem stable_next (r : Row × ℕ)
    (ok : suitable r.1=true → Local ((seventhGapRef++tenthPostSuffix)++[r]) r) :
    LocallyStable ((seventhGapRef++tenthPostSuffix)++[r]) := by
  intro s hs fit
  rcases List.mem_append.mp hs with old|new
  · exact local_append (tenth_post_frame_local _ old fit) _
  · obtain rfl := List.mem_singleton.mp new
    exact ok fit

private def post_first_chart :
    SingletonChart (seventhGapRef++tenthPostSuffix) (tenthPostTerm false) (tenthPostTerm true) :=
  ⟨882,by decide,by decide,by decide +kernel,by decide,by decide,
    by decide +kernel,by decide +kernel,
    by rw [kind_concat (by decide +kernel : (seventhGapRef++tenthPostSuffix).length≠1)]; decide,
    stable_next _ (by decide +kernel)⟩

private def post_second_chart :
    SingletonChart (seventhGapRef++tenthPostSuffix) (tenthPostTerm true) tenthPostTail :=
  ⟨886,by decide,by decide,by decide +kernel,by decide,by decide,
    by decide +kernel,by decide +kernel,
    by rw [kind_concat (by decide +kernel : (seventhGapRef++tenthPostSuffix).length≠1)]; decide,
    stable_next _ (by decide +kernel)⟩

theorem tenth_post_first (n : ℕ) :
    Raw.case (tenthPostState n (tenthPostTerm false))=.M ∧
      M (tenthPostState n (tenthPostTerm false))=some (tenthPostState n (tenthPostTerm true)) := by
  refine init_seven_frame_move n post_first_chart (fun j hj=>⟨?_,?_,?_⟩)
  · have H : ∀ k∈([71,135,263,391,517,641,763] : List ℕ), k≤fromEnd (tenthPostTerm false).1 2 := by decide +kernel
    exact H j hj
  · have H : ∀ k∈([71,135,263,391,517,641,763] : List ℕ), 882+1≠k := by decide +kernel
    exact H j hj
  · have H : ∀ k∈([71,135,263,391,517,641,763] : List ℕ), k≤882 := by decide +kernel
    exact fun hk=>(hk.not_ge (H j hj)).elim

theorem tenth_post_second (n : ℕ) :
    Raw.case (tenthPostState n (tenthPostTerm true))=.M ∧
      M (tenthPostState n (tenthPostTerm true))=some (tenthPostState n tenthPostTail) := by
  refine init_seven_frame_move n post_second_chart (fun j hj=>⟨?_,?_,?_⟩)
  · have H : ∀ k∈([71,135,263,391,517,641,763] : List ℕ), k≤fromEnd (tenthPostTerm true).1 2 := by decide +kernel
    exact H j hj
  · have H : ∀ k∈([71,135,263,391,517,641,763] : List ℕ), 886+1≠k := by decide +kernel
    exact H j hj
  · have H : ∀ k∈([71,135,263,391,517,641,763] : List ℕ), k≤886 := by decide +kernel
    exact fun hk=>(hk.not_ge (H j hj)).elim

private theorem tenth_post_start (n : ℕ) :
    initTenthCompleted n=tenthPostState n (tenthPostTerm false) := by
  rw [init_tenth_completed_literal,tenthPostState,tenthPostSuffix,
    seventhGapFrame_rows n (eighthFill 0++([initNinthFive 0,ninthFilledEven 0]++(initTenthFilledRows 0).take 4))]
  simp only [initTenthCompletionPrefix,initNinthCompletionPrefix,initNinthBody,
    seventhGapFrame_rows n (eighthFill 0),List.map_append,List.map_cons,List.map_nil,
    mapRow,initNinthFive,ninthFilledEven,Nat.mul_zero,Nat.add_zero,map_ninth_range,
    initTenthFilledRows,tenthPostTerm,List.take_succ_cons,List.take_zero,
    List.append_assoc,List.singleton_append,
    map_seven_full n 877 (by decide),
    map_seven_full n 878 (by decide),
    map_seven_full n 879 (by decide),
    map_seven_full n 880 (by decide),
    map_seven_full n 881 (by decide),
    map_seven_full n 882 (by decide),
    map_seven_full n 883 (by decide),
    map_seven_full n 884 (by decide),
    map_seven_full n 885 (by decide),
    map_seven_full n 886 (by decide),
    map_seven_full n 887 (by decide),
    map_seven_full n 888 (by decide),
    map_seven_full n 889 (by decide)]
  rfl

theorem init_tenth_post_moves (n : ℕ) :
    moves 2 (initTenthCompleted n)=some (tenthPostState n tenthPostTail) := by
  rw [tenth_post_start]
  have S := tenth_post_first n
  have T := tenth_post_second n
  simp only [moves,S.1,S.2,T.1,T.2,if_true,Option.bind_some]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_tenth_post_moves
