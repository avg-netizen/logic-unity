import LogicUnity.CrossRepo.ImageCoreCofinalLiftTerminalProgress

/-!
# Unbounded depth below every cut with a unit loss

At finite step n the least terminal head has wide predecessors
to depth n. This gives a single increasing sequence of heads
with exact triple truth at all the designated roofs.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}

open Filter
variable {U : Ultrafilter (Ω → Ω)}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "R" => reachRoot reg
local notation "T" => stepUp reg D

theorem UnitLoss.depth (v : UnitLoss reg T r)
    (h : Fact [x,y,run reg r n] 1) (dx : D < x) (cx : crest reg x ≤ r) :
    WideDepth reg n x := by
  induction n generalizing x y with
  | zero => trivial
  | succ n ih =>
    intro F low
    let G := insert D F
    have i : D ∈ G := Finset.mem_insert_self ..
    have ne : G.Nonempty := ⟨_,i⟩
    have up : G.max' ne < x := (Finset.mem_insert.mp (G.max'_mem ne)).elim
      (fun e => e.trans_lt dx) (low _)
    have l := (lt_crest reg x).trans_le cx
    rw [run_step_eq] at h
    obtain ⟨u,j,k,t⟩ := (v.steps reg n).predecessors reg
      (le_of_not_gt fun t => (cov_step reg _).2 dx t) (l.trans_le (run_ge reg _ _)) h up
    have p : Pin x y := ⟨_,h⟩
    have cu := (crest_le (run_below reg k p.no_prev)).trans l.le
    exact ⟨u,k,fun _ m => (G.le_max' _ (Finset.mem_insert_of_mem m)).trans_lt j,
      (fun m => ⟨_,(run_lt_crest reg x m).trans_le (cx.trans (run_ge reg _ _)),t⟩),
      ih t ((G.le_max' D i).trans_lt j) cu⟩

theorem FirstAt.depth (w : FirstAt reg (run reg r n) x y) (v : UnitLoss reg T r)
    (s : Cut r) (dr : D < r) : WideDepth reg n x := by
  obtain ⟨a,b,z⟩ := v.first_at reg s dr (n+1)
  have cx := (w.progress reg z v s dr).2.trans (v.before reg s dr z.terminal).1.le
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨u,t,j⟩ := v.first_at reg s dr n
    exact v.depth reg w.terminal (j.start.trans_lt (j.progress reg w v s dr).1) cx

theorem UnitLoss.sequence (v : UnitLoss reg T r) (s : Cut r) (dr : D < r) :
    ∃ X Y : ℕ → Ω, StrictMono X ∧ ∀ n,
      D ≤ X n ∧ crest reg (X n) ≤ X (n+1) ∧ X n < Y n ∧ Y n < r ∧ WideDepth reg n (X n) ∧
      FirstAt reg (run reg r n) (X n) (Y n) ∧
      ∀ m, Fact [X n,Y n,run reg r m] 1 ↔ m ≤ n := by
  choose X Y h using v.first_at reg s dr
  have progress (n) := (h n).progress reg (h (n+1)) v s dr
  exact ⟨X,Y,strictMono_nat_of_lt_succ (fun n => (progress n).1),fun n =>
    ⟨(h n).start,(progress n).2,(triple_shape (h n).terminal).1,
      (v.before reg s dr (h n).terminal).2,(h n).depth reg v s dr,h n,
      (h n).span reg v s dr⟩⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.depth
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstAt.depth
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.sequence

