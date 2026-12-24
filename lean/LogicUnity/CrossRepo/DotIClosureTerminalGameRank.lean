import LogicUnity.CrossRepo.DotIClosureTerminalGameBasicBound

namespace LogicUnity.CrossRepo.DotIClosureTerminalGame
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut
open DotIClosureSignedSplice DotIClosureRelativeReach
open Ordinal Order
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {p q r B : Ω} {W : List Ω} {l : ℕ}

/-- The exact negative game at the component boundary. Basic
labels still depend on q; the entire branching type is fixed. -/
inductive GameBad (B q : Ω) : List Ω→ℕ→Type u
  | basic {W : List Ω} {l : ℕ} (no:¬Basic (BelowR Fact q) q (W++[q]) l) : GameBad B q W l
  | ask {W : List Ω} {l : ℕ} {x : Ω} (s:Suitable (W++[B]) l) (R:ReqAt (W++[B]) l [x])
      (children:∀ y,Answer (BelowR Fact B) (W++[B]) l [x] [y]→
        GameBad B q (extendPair W l x y) (l+1)) : GameBad B q W l

/-- Every request costs at least one, including an empty answer
set. This single convention exactly absorbs all outside-boundary
responses, which have Basic-false children of height zero. -/
noncomputable def GameBad.height : {W:List Ω}→{l:ℕ}→GameBad B q W l→Ordinal.{u}
  | _,_,.basic _=>0
  | W,l,.ask (x:=x) _ _ ch=>
      max 1 (⨆ y : {y : Ω // Answer (BelowR Fact B) (W++[B]) l [x] [y]},
        succ (ch y.1 y.2).height)

noncomputable def plusHeight : {W:List Ω}→{l:ℕ}→BadTree q W l→Ordinal.{u}
  | _,_,.basic _=>0
  | W,l,.ask (x:=x) _ _ ch=>
      max 1 (⨆ y : {y : Ω // Answer (BelowR Fact q) (W++[q]) l [x] [y]},
        succ (plusHeight (ch y.1 y.2)))

theorem bounded_child {x y:Ω} (H:BoundedRow p B W l)
    (s:Suitable (W++[B]) l) (R:ReqAt (W++[B]) l [x])
    (A:Answer (BelowR Fact B) (W++[B]) l [x] [y]) :
    BoundedRow p B (extendPair W l x y) (l+1) := by
  have size:W.length=2*l:=by simpa using s.1
  have E:=(answer_one_iff size).mp A
  have xb:=DotIClosureShiftNative.req_lt size R
  refine ⟨extended_head H s,child_nontrivial (x:=x) (y:=y) s,?_⟩
  intro z hz
  simp only [extendPair,expand,List.mem_append,List.mem_singleton] at hz
  rcases hz with ((K|rfl)|K)|rfl
  · exact H.2.2 _ (List.mem_of_mem_take K)
  · exact xb
  · exact H.2.2 _ (List.mem_of_mem_drop K)
  · exact E.2.1

/-- Pruning every immediately dead outside-component answer cannot
increase the augmented ordinal height. -/
theorem prune_tree (Bq:reachBound reg p≤q) (H:BoundedRow p (reachBound reg p) W l)
    (T:BadTree q W l) :
    ∃ U:GameBad (reachBound reg p) q W l,U.height≤plusHeight T := by
  classical
  let B:=reachBound reg p
  induction T with
  | basic no=>exact ⟨.basic no,le_rfl⟩
  | @ask W l x s R children ih=>
    have size:W.length=2*l:=by simpa using s.1
    have sB:Suitable (W++[B]) l:=⟨by simpa using s.1,s.2⟩
    have RB:=req_change size (by have := s.2;omega) H.2.2 R
    have conv (y:Ω) (A:Answer (BelowR Fact B) (W++[B]) l [x] [y]):
        Answer (BelowR Fact q) (W++[q]) l [x] [y]:=by
      have E:=(answer_one_iff size).mp A
      exact (answer_one_iff size).mpr ⟨E.1,E.2.1.trans_le Bq,E.2.2⟩
    have get (y:Ω) (A:Answer (BelowR Fact B) (W++[B]) l [x] [y]):
      ∃ U:GameBad B q (extendPair W l x y) (l+1),U.height≤plusHeight (children y (conv y A)) :=
      ih y (conv y A) (bounded_child H sB RB A)
    choose ch le using get
    refine ⟨.ask sB RB ch,?_⟩
    rw [GameBad.height,plusHeight]
    apply max_le_max le_rfl
    apply Ordinal.iSup_le
    intro y
    exact (succ_le_succ (le y.1 y.2)).trans
      (Ordinal.le_iSup (fun z : {z : Ω // Answer (BelowR Fact q) (W++[q]) l [x] [z]} => succ (plusHeight (children z.1 z.2))) ⟨y.1,conv y.1 y.2⟩)

/-- Restore every omitted response as a Basic-false leaf, and
recover a full native negative derivation of no greater augmented
ordinal height. Hence the pruning is exact, not only sound. -/
theorem restore_tree (N:¬PosCoreI p) (Bq:reachBound reg p≤q)
    (H:BoundedRow p (reachBound reg p) W l)
    (T:GameBad (reachBound reg p) q W l) :
    ∃ U:BadTree q W l,plusHeight U≤T.height := by
  classical
  let B:=reachBound reg p
  induction T with
  | basic no=>exact ⟨.basic no,le_rfl⟩
  | @ask W l x s R children ih=>
    have size:W.length=2*l:=by simpa using s.1
    have sq:Suitable (W++[q]) l:=⟨by simpa using s.1,s.2⟩
    have Rq:=req_change size (by have := s.2;omega) (fun z hz=>(H.2.2 z hz).trans_le Bq) R
    have get (y:Ω) (A:Answer (BelowR Fact q) (W++[q]) l [x] [y]):
      ∃ U:BadTree q (extendPair W l x y) (l+1),
        succ (plusHeight U)≤(GameBad.ask s R children).height := by
      by_cases yB:y<B
      · have E:=(answer_one_iff size).mp A
        have AB:Answer (BelowR Fact B) (W++[B]) l [x] [y]:=
          (answer_one_iff size).mpr ⟨E.1,yB,E.2.2⟩
        obtain ⟨U,L⟩:=ih y AB (bounded_child H s R AB)
        exact ⟨U,(succ_le_succ L).trans
          ((Ordinal.le_iSup (fun z : {z : Ω // Answer (BelowR Fact B) (W++[B]) l [x] [z]} => succ (children z.1 z.2).height) ⟨y,AB⟩).trans (le_max_right _ _))⟩
      · refine ⟨.basic (outside_reply_basic_false reg N H sq (not_lt.mp yB)),?_⟩
        change succ (0:Ordinal.{u})≤_
        rw [Ordinal.succ_zero]
        exact le_max_left _ _
    choose ch le using get
    refine ⟨.ask sq Rq ch,?_⟩
    rw [plusHeight]
    apply max_le
    · exact le_max_left _ _
    · exact Ordinal.iSup_le (fun y=>le y.1 y.2)

#print axioms prune_tree
#print axioms restore_tree
end LogicUnity.CrossRepo.DotIClosureTerminalGame
