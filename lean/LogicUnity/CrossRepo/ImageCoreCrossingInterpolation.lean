import LogicUnity.CrossRepo.ImageCoreCrossingReplyReturn
import LogicUnity.CrossRepo.ImageCoreCrossingForcedMotion

/-!
# Every stride-two request forces a triple on the left
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg

theorem reply_triple (w : Reply z [p,s,u,v] 2 [x] [y]) :
    Fact [u,v,y] 1 ∧ Fact [p,s,x] 1 := by
  have t : Fact [u,v,y] 1 := pointer_of_answer (by simp) w.1 rfl
  have h : Fact ([p,s,x,u,v,y] ++ [z]) 3 := w.2
  have e := before_last h
  have low (b) (i : b ∈ ({u,v,y} : Finset Ω)) : b < z :=
    e _ (by simp at i ⊢;tauto)
  obtain ⟨f,j,k,_⟩ := stride_test h (a:=p) rfl 1 low
  have a : f u = p := k 0 p u rfl rfl (by simp)
  have b : f v = s := k 1 s v rfl rfl (by simp)
  have c : f y = x := k 2 x y rfl rfl (by simp)
  exact ⟨t,by simpa only [List.map_cons,List.map_nil,a,b,c] using j.2.2 _ _ (by simp) t⟩

theorem stride_two_interpolation (h : Fact [p,s,u,v,z] 2) (sx : s < x) (xu : x < u) :
    ∃ y, v < y ∧ y < z ∧ Reply z [p,s,u,v] 2 [x] [y] ∧
      Fact [u,v,y] 1 ∧ Fact [p,s,x] 1 := by
  have t := (fact_shape h).1
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp] at t
  have k : ReqAt ([p,s,u,v] ++ [z]) 2 [x] := by
    refine ⟨by simp,by simp,?_⟩
    intro a i
    rw [List.mem_singleton.mp i]
    simp only [List.cons_append, List.nil_append,List.take_succ_cons,List.take_zero,
      List.drop_succ_cons,List.drop_zero,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp]
    grind
  obtain ⟨y,r,w⟩ := fact_steps z [p,s,u,v] 2 h (by simp [Suitable]) x k
  have e : Reply z [p,s,u,v] 2 [x] [y] := ⟨r,w⟩
  obtain ⟨l,b⟩ := reply_triple e
  exact ⟨y,(triple_shape l).2,(answer_one_iff (by simp)).mp r |>.2.1,e,l,b⟩

/-- The left triple holds throughout the gap, including the first
right label. A single request makes that label a limit. -/
theorem stride_two_interval (h : Fact [p,s,u,v,z] 2) (sx : s < x) (xu : x < u) :
    Pin u v ∧ (∀ t, ¬t ⋖ u) ∧ ∀ t, s < t → t ≤ u → Fact [p,s,t] 1 := by
  obtain ⟨y,_,_,_,l,_⟩ := stride_two_interpolation h sx xu
  have k : Pin u v := ⟨_,l⟩
  refine ⟨k,k.no_prev,?_⟩
  intro t i j
  rcases j.lt_or_eq with m|ji
  · obtain ⟨_,_,_,_,_,r⟩ := stride_two_interpolation h i m
    exact r
  subst t
  have r : Recurs u [p,s] 1 := by
    intro F low
    let G := insert s F
    have n : G.Nonempty := Finset.insert_nonempty ..
    have e : G.max' n < u := (Finset.mem_insert.mp (G.max'_mem n)).elim
      (fun t => t ▸ i) (low _)
    obtain ⟨b,w,l⟩ := (not_preceded_iff _).mp k.no_prev _ e
    have step := (G.le_max' _ (Finset.mem_insert_self ..)).trans_lt w
    obtain ⟨_,_,_,_,_,c⟩ := stride_two_interpolation h step l
    exact ⟨b,l,fun _ j => (G.le_max' _ (Finset.mem_insert_of_mem j)).trans_lt w,c⟩
  exact r.nonsuitable (by simp [Suitable])

theorem stride_two_edge (h : Fact [p,s,u,v,z] 2) (sx : s < x) (xu : x < u) :
    ActiveEdge p s ∧ Fact [p,s,u] 1 ∧ Pin u v := by
  obtain ⟨k,_,m⟩ := stride_two_interval h sx xu
  have e := m _ (sx.trans xu) le_rfl
  exact ⟨⟨u,v,_,e,Exists.choose_spec k⟩,e,k⟩

#print axioms reply_triple
#print axioms stride_two_interpolation
#print axioms stride_two_interval
#print axioms stride_two_edge

end LogicUnity.CrossRepo.ImageCoreCofinalLift
