import LogicUnity.CrossRepo.DotIClosureTerminalGameCost
import LogicUnity.CrossRepo.DotIClosureTerminalGameLimit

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

/-- Actual Basic leaves of a fixed common-game negative certificate.
A request with no admissible answers contributes no Basic leaves. -/
def GameBad.leaves : {W:List Ω}→{l:ℕ}→GameBad B q W l→Set (RowState Ω)
  | W,l,.basic _=>{(W,l)}
  | W,l,.ask (x:=x) _ _ ch=>
    ⋃ y : {y : Ω // Answer (BelowR Fact B) (W++[B]) l [x] [y]},(ch y.1 y.2).leaves

theorem leaves_spec (H:BoundedRow p B W l) (T:GameBad B q W l) :
    ∀ e∈T.leaves,BoundedRow p B e.1 e.2 ∧ ¬Basic (BelowR Fact q) q (e.1++[q]) e.2 := by
  induction T with
  | @basic W l no=>
    intro e mem
    have E:e=(W,l):=Set.mem_singleton_iff.mp mem
    subst e
    exact ⟨H,no⟩
  | @ask W l x s R ch ih=>
    intro e mem
    have M:e∈⋃ y : {y : Ω // Answer (BelowR Fact B) (W++[B]) l [x] [y]},(ch y.1 y.2).leaves:=mem
    obtain ⟨y,L⟩:=Set.mem_iUnion.mp M
    exact ih y.1 y.2 (bounded_child H s R y.2) e L

/-- A certificate transfers with unchanged augmented cost if all
its own Basic leaves stay negative; no test of unrelated states. -/
theorem leaves_transfer (T:GameBad B q W l)
    (M:∀ e∈T.leaves,¬Basic (BelowR Fact r) r (e.1++[r]) e.2) :
    ∃ U:GameBad B r W l,U.height≤T.height := by
  classical
  induction T with
  | @basic W l no=>exact ⟨.basic (M (W,l) (by simp [GameBad.leaves])),le_rfl⟩
  | @ask W l x s R ch ih=>
    have get (y:Ω) (A:Answer (BelowR Fact B) (W++[B]) l [x] [y]):
      ∃ U:GameBad B r (extendPair W l x y) (l+1),U.height≤(ch y A).height := by
      apply ih y A
      intro e E
      apply M e
      exact Set.mem_iUnion.mpr ⟨⟨y,A⟩,E⟩
    choose ch' L using get
    refine ⟨.ask s R ch',?_⟩
    rw [GameBad.height,GameBad.height]
    apply max_le_max le_rfl
    refine Ordinal.iSup_le fun y=>?_
    exact (succ_le_succ (L y.1 y.2)).trans
      (Ordinal.le_iSup (fun z : {z : Ω // Answer (BelowR Fact B) (W++[B]) l [x] [z]}=>
        succ (ch z.1 z.2).height) y)

/-- The failure of cofinal terminal continuity can no longer be
blamed on changing requests or responses. EVERY common-game
certificate of the limiting failure has Basic leaves whose
failed-test thresholds are unbounded at the roof. -/
theorem cofinal_truth_forces_leaf_escape (N:¬PosCoreI p)
    (Bq:reachBound reg p<q) (H:BoundedRow p (reachBound reg p) W l)
    (T:GameBad (reachBound reg p) q W l)
    (C:∀ t<q,∃ y,t<y ∧ y<q ∧ Fact (W++[y]) l) :
    ∀ t<q,∃ y e,t<y ∧ y<q ∧ reachBound reg p<y ∧ e∈T.leaves ∧
      Basic (BelowR Fact y) y (e.1++[y]) e.2 ∧
      ¬Basic (BelowR Fact q) q (e.1++[q]) e.2 := by
  classical
  intro t tq
  obtain ⟨y,J,yq,V⟩:=C _ (max_lt tq Bq)
  have ty:t<y:=(le_max_left _ _).trans_lt J
  have By:reachBound reg p<y:=(le_max_right _ _).trans_lt J
  by_contra! K
  have all:∀ e∈T.leaves,¬Basic (BelowR Fact y) y (e.1++[y]) e.2:=by
    intro e E P
    exact (leaves_spec H T e E).2 (K y e ty yq By E P)
  obtain ⟨U,_⟩:=leaves_transfer T all
  obtain ⟨Q,_⟩:=restore_tree reg N By.le H U
  exact Q.sound.sound V

/-- If the Basic leaf set of one certificate is finite, a limiting
terminal failure cannot have cofinal positive predecessors.
Uniformity is required only over the certificate's actual leaves. -/
theorem finite_leaves_eventual_failure (N:¬PosCoreI p)
    (Bq:reachBound reg p<q) (H:BoundedRow p (reachBound reg p) W l)
    (T:GameBad (reachBound reg p) q W l) (finite:T.leaves.Finite) :
    ∃ t<q,∀ y,t<y→y<q→¬Fact (W++[y]) l := by
  classical
  have thresholds:∀ e∈T.leaves,∃ t<q,∀ y,t<y→y<q→¬Basic (BelowR Fact y) y (e.1++[y]) e.2:=by
    intro e E
    obtain ⟨B,N⟩:=leaves_spec H T e E
    exact basic_false_tail Bq B.2.2 N
  obtain ⟨f,L⟩:=Classical.axiomOfChoice (fun e : T.leaves=>thresholds e.1 e.2)
  let A:=insert (reachBound reg p) (finite.toFinset.image (fun e:RowState Ω=>
    if J:e∈T.leaves then f ⟨e,J⟩ else reachBound reg p))
  have ne:A.Nonempty:=Finset.insert_nonempty _ _
  have small:∀ z∈A,z<q:=by
    intro z Z
    rcases Finset.mem_insert.mp Z with rfl|Z
    · exact Bq
    obtain ⟨e,E,rfl⟩:=Finset.mem_image.mp Z
    have J:e∈T.leaves:=finite.mem_toFinset.mp E
    simpa [J] using (L ⟨e,J⟩).1
  refine ⟨A.max' ne,small _ (A.max'_mem ne),?_⟩
  intro y ty yq V
  have By:reachBound reg p<y:=(Finset.le_max' A _ (Finset.mem_insert_self _ _)).trans_lt ty
  have all:∀ e∈T.leaves,¬Basic (BelowR Fact y) y (e.1++[y]) e.2:=by
    intro e J
    have E:f ⟨e,J⟩∈A:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨e,finite.mem_toFinset.mpr J,by simp [J]⟩)
    exact (L ⟨e,J⟩).2 y ((Finset.le_max' A _ E).trans_lt ty) yq
  obtain ⟨U,_⟩:=leaves_transfer T all
  obtain ⟨Q,_⟩:=restore_tree reg N By.le H U
  exact Q.sound.sound V

#print axioms leaves_spec
#print axioms leaves_transfer
#print axioms cofinal_truth_forces_leaf_escape
#print axioms finite_leaves_eventual_failure
end LogicUnity.CrossRepo.DotIClosureTerminalGame
