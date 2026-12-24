import LogicUnity.CrossRepo.DotIClosureTerminalGameRank

namespace LogicUnity.CrossRepo.DotIClosureTerminalGame
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut
open DotIClosureSignedSplice DotIClosureRelativeReach DotIClosureLinked
open Ordinal Order
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {p q r B : Ω} {W : List Ω} {l : ℕ}

/-- Exact same attainable minimum ordinal height (with a request
costing at least one) for the common game and full native tree. -/
theorem equivalent_height_bound (N:¬PosCoreI p) (Bq:reachBound reg p≤q)
    (H:BoundedRow p (reachBound reg p) W l) (h:Ordinal.{u}) :
    (∃ T:BadTree q W l,plusHeight T≤h) ↔
      ∃ U:GameBad (reachBound reg p) q W l,U.height≤h := by
  constructor
  · rintro ⟨T,L⟩
    obtain ⟨U,M⟩:=prune_tree reg Bq H T
    exact ⟨U,M.trans L⟩
  · rintro ⟨T,L⟩
    obtain ⟨U,M⟩:=restore_tree reg N Bq H T
    exact ⟨U,M.trans L⟩

/-- Negative Basic-profile inclusion is precisely enough to
transport all negative certificates on the common graph, without
altering their ordinal heights. Only states that occur in a
genuine certificate have to meet the implication. -/
theorem game_negative_transfer (H:BoundedRow p B W l)
    (M:∀ V n,BoundedRow p B V n→
      ¬Basic (BelowR Fact q) q (V++[q]) n→¬Basic (BelowR Fact r) r (V++[r]) n)
    (T:GameBad B q W l) :
    ∃ U:GameBad B r W l,U.height≤T.height := by
  classical
  induction T with
  | basic no=>exact ⟨.basic (M _ _ H no),le_rfl⟩
  | @ask W l x s R children ih=>
    have get (y:Ω) (A:Answer (BelowR Fact B) (W++[B]) l [x] [y]):
      ∃ U:GameBad B r (extendPair W l x y) (l+1),U.height≤(children y A).height:=
      ih y A (bounded_child H s R A)
    choose U L using get
    refine ⟨.ask s R U,?_⟩
    rw [GameBad.height,GameBad.height]
    apply max_le_max le_rfl
    refine Ordinal.iSup_le fun y=>?_
    exact (succ_le_succ (L y.1 y.2)).trans
      (Ordinal.le_iSup (fun z : {z : Ω // Answer (BelowR Fact B) (W++[B]) l [x] [z]}=>
        succ (children z.1 z.2).height) y)

/-- The ordinary negative rank and the one-cost request rank
differ by at most left addition of one. In particular this does
not change infinite ordinal costs. -/
theorem height_sandwich (T:BadTree q W l) :
    T.height≤plusHeight T ∧ plusHeight T≤1+T.height := by
  induction T with
  | basic no=>simp [BadTree.height,plusHeight]
  | @ask W l x s R ch ih=>
    rw [BadTree.height,plusHeight]
    refine ⟨?_,?_⟩
    · apply Ordinal.iSup_le
      intro y
      exact (succ_le_succ (ih y.1 y.2).1).trans
        ((Ordinal.le_iSup (fun z : {z : Ω // Answer (BelowR Fact q) (W++[q]) l [x] [z]}=>
          succ (plusHeight (ch z.1 z.2))) y).trans (le_max_right _ _))
    · apply max_le
      · exact le_self_add
      · apply Ordinal.iSup_le
        intro y
        have L:=succ_le_succ (ih y.1 y.2).2
        rw [←Ordinal.add_one_eq_succ,←Ordinal.add_one_eq_succ,add_assoc] at L
        exact L.trans (add_le_add_right
          (Ordinal.le_iSup (fun z : {z : Ω // Answer (BelowR Fact q) (W++[q]) l [x] [z]}=>
            succ (ch z.1 z.2).height) y) 1)

/-- In terms of native negative trees the transfer is certified at
the same augmented ordinal bound, not merely a new proof of failure. -/
theorem native_negative_transfer (N:¬PosCoreI p) (Bq:reachBound reg p≤q)
    (Br:reachBound reg p≤r) (H:BoundedRow p (reachBound reg p) W l)
    (M:∀ V n,BoundedRow p (reachBound reg p) V n→
      ¬Basic (BelowR Fact q) q (V++[q]) n→¬Basic (BelowR Fact r) r (V++[r]) n)
    (T:BadTree q W l) :
    ∃ U:BadTree r W l,plusHeight U≤plusHeight T := by
  obtain ⟨A,L⟩:=prune_tree reg Bq H T
  obtain ⟨B,K⟩:=game_negative_transfer H M A
  obtain ⟨C,J⟩:=restore_tree reg N Br H B
  exact ⟨C,J.trans (K.trans L)⟩

#print axioms equivalent_height_bound
#print axioms game_negative_transfer
#print axioms height_sandwich
#print axioms native_negative_transfer
end LogicUnity.CrossRepo.DotIClosureTerminalGame
