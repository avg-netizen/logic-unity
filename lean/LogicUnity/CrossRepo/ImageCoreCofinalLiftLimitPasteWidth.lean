import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitPasteCrossing

/-!
# Width before the endpoint reflects below the interval
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y w : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
local notation "W" => crestTowerSup reg

/-- Each head below the first crossing lies inside an earlier interval.
A loss strictly before the head lies strictly before the whole interval. -/
theorem FirstLossCrossing.before (H : FirstLossCrossing reg r d)
    (rx : r ≤ x) (L : UnitLoss reg T p) (xp : x < p) (pd : p < d)
    (t : Pin x y) :
    ∃ b q, LossBoundary reg r b ∧ b ≤ x ∧ x < q ∧ q ≤ p ∧
      Reach b q ∧ UnitLoss reg T q ∧ ∀ a, a < x → UnitLoss reg T a → a < b := by
  let A := {p | x ≤ p ∧ UnitLoss reg T p}
  have i : p ∈ A := ⟨xp.le,L⟩
  let q := wellFounded_lt.min A ⟨p,i⟩
  have M : q ∈ A := wellFounded_lt.min_mem _ _
  have qp : q ≤ p := wellFounded_lt.min_le (s:=A) i
  have xq := M.1.lt_of_ne fun e =>
    M.2.inactive reg (H.first.lt.trans_le (rx.trans M.1)) (e ▸ t.active)
  obtain ⟨b,_,o,N,G,J⟩ := H.unit.last_interval reg (rx.trans M.1)
  have bx : b ≤ x := le_of_not_gt fun v => by
    obtain ⟨p,j,k,V⟩ := G x rx v
    exact (k.trans_le o).not_ge (wellFounded_lt.min_le (s:=A) (show p ∈ A from ⟨j,V⟩))
  obtain ⟨rb,Z⟩ := J (bx.trans_lt xq)
  have bd := (o.trans qp).trans_lt pd
  have B : LossBoundary reg r b := ⟨H.first,rb,Z,H.prior b rb bd Z,fun z p g v =>
    H.supply.sweep reg H.first H.unit H.past H.prior z p g (v.le.trans bd.le)⟩
  exact ⟨b,q,B,bx,xq,qp,B.reach reg o N,M.2,fun a h U =>
    lt_of_not_ge fun k => N a k (h.trans xq) U⟩

/-- One fewer step of room is visible on a finite set strictly below the last loss. -/
theorem LossBoundary.reflect_width (B : LossBoundary reg r b) (R : Reach b q)
    (U : UnitLoss reg T q) (bx : b ≤ x) (xq : x < q)
    (W' : Width reg (n+1) x y) (a' : a < b) :
    ∃ i j, a < i ∧ i < b ∧ Width reg n i j := by
  classical
  have v := (B.maximal reg R U).mp ((R.trim bx xq.le).trans W'.cover)
  have m := (run_cov reg y (n+1)).1.trans_le v.2
  let S' := (Finset.range (n+2)).image (run reg y)
  let F := insert a (insert x S')
  have I (k : ℕ) (l : k ≤ n+1) : run reg y k ∈ F := by
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
  have ia : a ∈ F := by simp [F]
  have ix : x ∈ F := by simp [F]
  obtain ⟨f,K,h⟩ := R.2 F (by
    intro z i
    simp only [F,Finset.mem_insert] at i
    rcases i with rfl|rfl|i
    · exact a'.trans_le R.1
    · exact xq
    obtain ⟨k,j,rfl⟩ := Finset.mem_image.mp i
    have k' := Finset.mem_range.mp j
    exact ((run_strict reg y).monotone (show k ≤ n+1 by omega)).trans_lt m)
  have V := (W'.mono (Nat.le_succ n)).row
  have M : y ∈ F := I 0 (by omega)
  have Z : run reg y (n+1) ∈ F := I _ le_rfl
  have H : Fact [f x,f y,f (run reg y (n+1))] 1 :=
    K.2.2 [x,y,run reg y (n+1)] 1 (by simp [ix,M,Z]) V
  have c : run reg (f y) (n+1) ≤ f (run reg y (n+1)) :=
    run_le_of_map reg (fun k e => K.1 _ (I k e.le) _ (I (k+1) e)
      (run_cov reg _ _).1) le_rfl
  exact ⟨_,_,(K.2.1 _ ia a').symm.trans_lt (K.1 _ ia _ ix (a'.trans_le bx)),
    h _ ix,_,(run_cov reg _ _).1.trans_le c,H⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstLossCrossing.before
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.LossBoundary.reflect_width
