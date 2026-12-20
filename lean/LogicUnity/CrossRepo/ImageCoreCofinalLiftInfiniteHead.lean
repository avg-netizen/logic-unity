import LogicUnity.CrossRepo.ImageCoreCofinalLiftFirstCutLimit

/-!
# A single upper head of every finite depth

At the first high cut with a unit loss the finite sequence
of least heads is bounded strictly below r by another least
head. This head has a triple at every finite successor of r
and arbitrarily deep wide predecessors.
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
local notation "P" => posNext T

theorem UnitLoss.limit_head (u : UnitLoss reg T r) (s : NextCut D r)
    (h : Fact [x,y,crest reg r] 1) (l : D ≤ x) :
    D < x ∧ y < r ∧ Wide reg x y ∧ ∀ n, WideDepth reg n x := by
  obtain ⟨xy,yr⟩ := triple_shape h
  have dx := l.lt_of_ne (fun e => crest_limit reg _ _ ((Cut.sparse s.left).triple_covBy (e ▸ h)))
  have xr : x < r := by
    by_contra! no
    rcases no.eq_or_lt with rfl|w
    · exact u.inactive reg s.lt ⟨y,xy,(show Pin r y from ⟨_,h⟩).reach⟩
    obtain ⟨n,t⟩ := before_crest (xy.trans yr)
    obtain ⟨q,k⟩ := run_limit reg w t
    exact no_triple_succ k _ _ h
  have yr' := s.right h (by simp) ⟨x,by simp,xr⟩ y (by simp)
  have cy := crest_le (run_below reg (yr'.trans (lt_crest reg r)) (crest_limit reg _))
  have v := Wide.some reg h cy
  exact ⟨dx,yr',v,fun n => u.depth reg
    ((s.at_limit reg u l xy yr').mp h n) dx (v.le.trans yr'.le)⟩

theorem UnitLoss.bounded_sequence (u : UnitLoss reg T r) (s : NextCut D r) :
    ∃ a b, D < a ∧ a < b ∧ b < r ∧ Wide reg a b ∧ FirstAt reg (crest reg r) a b ∧
      (∀ n, WideDepth reg n a ∧ Fact [a,b,run reg r n] 1) ∧
      ∃ X Y : ℕ → Ω, StrictMono X ∧ ∀ n,
        D ≤ X n ∧ crest reg (X n) ≤ X (n+1) ∧ X n < a ∧ Y n < r ∧ WideDepth reg n (X n) ∧
        FirstAt reg (run reg r n) (X n) (Y n) ∧ ∀ z, Fact [X n,Y n,z] 1 → z ≤ run reg r n := by
  obtain ⟨a,b,k⟩ := Cut.first_terminal reg (u.crest_cut reg s.right s.lt)
    (s.lt.trans (lt_crest reg _))
  obtain ⟨da,br,w,t⟩ := u.limit_head reg s k.terminal k.start
  have yes := (s.at_limit reg u da.le w.pin.lt br).mp k.terminal
  obtain ⟨X,Y,o,j⟩ := u.sequence reg s.right s.lt
  refine ⟨a,b,da,w.pin.lt,br,w,k,fun n => ⟨t n,yes n⟩,X,Y,o,?_⟩
  intro n
  obtain ⟨dx,c,_,yr,d,h,_⟩ := j n
  exact ⟨dx,c,(o (Nat.lt_succ_self n)).trans_le
    ((j (n+1)).2.2.2.2.2.1.least _ da.le _ (yes _)),yr,d,h,h.ceiling reg s u⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.limit_head
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.bounded_sequence
