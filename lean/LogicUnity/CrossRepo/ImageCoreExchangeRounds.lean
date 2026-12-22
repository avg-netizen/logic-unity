import LogicUnity.CrossRepo.ImageCoreExchangeBudget

/-!
# Any bounded round of the comparison succeeds along the sequence

The play is uniform in the choice of upper roof in [q,d]. At every
position the challenger can stop and ask for any test within budget.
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
variable {U V W : List Ω} {s t o : Ω}

open ExchangeWindows
variable {N D : ℕ}

variable {P : Finset Ω}

def FinitePlay (P : Finset Ω) (N : ℕ) (p q d : Ω) : ℕ → List Ω → List Ω → Prop
  | 0, V, W => BudgetFit P N p q d V W
  | k+1, V, W => BudgetFit P N p q d V W ∧
      ∀ y, AboveList q W y → ∃ x, AboveList q V x ∧
        FinitePlay P N p q d k (V ++ [x]) (W ++ [y])

theorem BudgetFit.lower (h : BudgetFit P N p q d V W) (qe : q ≤ e) (ed : e ≤ d) :
    BudgetFit P N p q e V W := by
  intro G low j k
  obtain ⟨g,i,m,_,r,t⟩ := h G (fun _ i => (low _ i).trans_le ed) j k
  refine ⟨g,i,m,?_,r,t⟩
  intro z i
  exact (lt_or_ge z q).elim (fun u => (t z i u).trans_le qe)
    (fun u => (r z u).trans_lt (low _ i))

theorem FinitePlay.lower (h : FinitePlay P N p q d D V W) (qe : q ≤ e) (ed : e ≤ d) :
    FinitePlay P N p q e D V W := by
  induction D generalizing V W with
  | zero => exact BudgetFit.lower h qe ed
  | succ n ih =>
    rw [FinitePlay] at h ⊢
    refine ⟨h.1.lower qe ed,fun _ j => ?_⟩
    obtain ⟨x,i,t⟩ := h.2 _ j
    exact ⟨x,i,ih t⟩

def playsFrom (q : Ω) (V : List Ω) : Set (List Ω) :=
  {U | ∃ x, AboveList q V x ∧ U = V ++ [x]}

omit [WellFoundedLT Ω] in
theorem Sized.play (h : Sized q n V) (j : AboveList q V x) : Sized q (n+1) (V ++ [x]) :=
  ⟨by simp [h.1],fun _ i => (List.mem_append.mp i).elim (h.2 _)
    (fun u => (List.mem_singleton.mp u).trans_lt j.2)⟩

variable (reg : Reg Ω)

include reg in
theorem regular_play (c : Cut q) (pq : p < q) (qd : q ≤ d) (lo : ∀ z ∈ P, z < q)
    (N n D : ℕ) :
    Regular (fun V W => Sized q n V → Sized q n W → FinitePlay P N p q d D V W) := by
  induction D generalizing n with
  | zero =>
    exact (regular_budget reg c pq qd lo N n).weaken fun _ _ k i _ => k i
  | succ D ih =>
    have a := regular_budget reg c pq qd lo N n
    exact (a.both ((ih (n+1)).backward (playsFrom q))).weaken (by
      intro V W k i j
      rw [FinitePlay]
      refine ⟨k.1 i,fun y r => ?_⟩
      obtain ⟨_,⟨x,u,rfl⟩,w⟩ := k.2 _ ⟨y,r,rfl⟩
      exact ⟨_,u,w (i.play u) (j.play r)⟩)

variable {Y B : ℕ → Ω}

theorem ReplyMatrix.unbounded (m : ReplyMatrix reg d p xs l x q b Y B)
    (lo : ∀ z ∈ P, z < q) (N D L : ℕ) :
    ∃ i j, L ≤ i ∧ i < j ∧
      Blocked p q (Y (i+1)) (xs.drop l ++ [B i]) (xs.drop l ++ [B j]) ∧
      ∀ e, q ≤ e → e ≤ d →
        FinitePlay P N p q e D (xs.drop l ++ [B i]) (xs.drop l ++ [B j]) := by
  let V i := xs.drop l ++ [B i]
  have sz (i) : Sized q (l+1) (V i) := by
    have t := m.test.size
    have v := (m.bounded i).trans m.inside
    refine ⟨by simp [V];omega,fun z j => ?_⟩
    rcases List.mem_append.mp j with s|s
    · exact (m.low_old _ _ (List.mem_of_mem_drop s)).trans v
    exact (List.mem_singleton.mp s).trans_lt v
  obtain ⟨i,j,v,u,k⟩ := (regular_play reg m.test.cut m.test.above m.test.room.le
    lo N (l+1) D).pairs V L
  exact ⟨_,_,v,u,m.blocked (Nat.lt_succ_self i) u,fun _ a b => (k (sz _) (sz _)).lower a b⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.BudgetFit.lower
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FinitePlay.lower
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Sized.play
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.regular_play
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ReplyMatrix.unbounded
