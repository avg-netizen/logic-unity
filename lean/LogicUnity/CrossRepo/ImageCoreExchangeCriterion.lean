import LogicUnity.CrossRepo.ImageCoreExchangeAllRoofs

/-!
# Signed closure by comparing only losing replies that pass bounded tests

All the row signs and the finite copy tests are internal to d.
The cutoff and the budgets may be chosen separately for each request.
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


variable (reg : Reg Ω)
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg

def TestedLoser (P : Finset Ω) (N D : ℕ) (t d p : Ω)
    (xs : List Ω) (l : ℕ) (x q b : Ω) : Prop :=
  Reply q xs l [x] [b] ∧
    (∃ y, t < y ∧ TestLoss reg q d y ∧ Reply y xs l [x] [b] ∧
      ∀ a, Reply y xs l [x] [a] → b ≤ a) ∧
    (∀ y, q ≤ y → y < d → Survives P N p q y D (xs.take l ++ [x]) (xs.drop l ++ [b])) ∧
    ReflectionTests P N p q d (xs.take l ++ [x]) (xs.drop l ++ [b]) ∧
    ∃ z < d, ∀ y, z ≤ y → y < d → ¬ Fact (extendPair xs l x b ++ [y]) (l+1)

def BoundsLosers (d p : Ω) (xs : List Ω) (l : ℕ) (x q : Ω) : Prop :=
  ∃ (P : Finset Ω) (N D : ℕ) (t a : Ω), (∀ z ∈ P, z < q) ∧ t < d ∧
    Reply q xs l [x] [a] ∧ ∀ b, TestedLoser reg P N D t d p xs l x q b →
      ¬ Outlasts reg q d xs l x b a

theorem BestReply.bounds (h : BestReply reg q d xs l x a) (p : Ω) (k : q < d) :
    BoundsLosers reg d p xs l x q :=
  ⟨∅,0,0,q,a,by simp,k,h.1,fun _ s => h.2 _ s.1⟩

variable {Y B : ℕ → Ω}

theorem ReplyMatrix.no_bound (m : ReplyMatrix reg d p xs l x q b Y B) :
    ¬ BoundsLosers reg d p xs l x q := by
  rintro ⟨P,N,D,t,a,low,k,h,e⟩
  obtain ⟨L,w⟩ := m.survives low N D
  obtain ⟨i,u⟩ := m.high _ k
  obtain ⟨j,r⟩ := m.loses _ h
  let n := max L (max i j)
  obtain ⟨v,f,s⟩ := w n (le_max_left ..)
  have ni : i ≤ n := (le_max_left ..).trans (le_max_right ..)
  have nj : j ≤ n := (le_max_right ..).trans (le_max_right ..)
  have yz := m.levels n
  refine e (B n) ⟨m.test.lower_reply reg yz.1.le (m.correct n),
      ⟨_,u.trans_le (m.roofs.monotone ni),yz,m.correct n,m.first n⟩,v,f,
      ⟨_,(m.levels (n+1)).2.1,fun _ a _ => s _ a⟩⟩ ?_
  exact ⟨_,m.levels j,(m.signs n j).mpr nj,r⟩

theorem CutLimit.tested_iff (c : CutLimit S) :
    S = K ↔ ∀ p xs l x q, InteriorRequest reg S p xs l x q →
      BoundsLosers reg S p xs l x q := by
  constructor
  · intro k p xs l x q h
    obtain ⟨a,b⟩ := (c.lifetime_iff reg).mp k p xs l x q h
    exact b.bounds reg p h.room
  intro k
  by_contra n
  obtain ⟨p,xs,l,x,h⟩ := (c.matrix_iff reg).mp ((stageOneI_le_leastCoreI reg).lt_of_ne n)
  obtain ⟨q,_,b,Y,B,m⟩ := h _ (botI_lt_stageOneI reg)
  exact m.no_bound reg (k _ _ _ _ _ m.test)

theorem signed_gap_tested :
    S < K ↔ (∃ p xs l x q, InteriorRequest reg S p xs l x q ∧
      ¬ BoundsLosers reg S p xs l x q) ∨ LastObstruction reg := by
  rw [signed_gap_exact reg]
  apply or_congr_left
  constructor
  · rintro ⟨p,xs,l,x,q,b,Y,B,m⟩
    exact ⟨p,xs,l,x,q,m.test,m.no_bound reg⟩
  rintro ⟨p,xs,l,x,q,j,h⟩
  have gap := j.gap reg (fun a w => h (w.bounds reg p j.room))
  obtain ⟨_,_,_,_,r⟩ := ((j.cofinal.limit reg j.room).matrix_iff reg).mp gap
  obtain ⟨_,_,_,_,_,m⟩ := r _ (botI_lt_stageOneI reg)
  exact ⟨_,_,_,_,_,_,_,_,m⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.BestReply.bounds
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ReplyMatrix.no_bound
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.CutLimit.tested_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.signed_gap_tested
