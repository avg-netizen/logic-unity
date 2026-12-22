import LogicUnity.CrossRepo.ImageCoreCrossingInteriorRequest

/-!
# An exact criterion entirely inside the signed stage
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

/-- A strict comparison of two answers uses a single cut of unit loss. -/
def Outlasts (q d : Ω) (xs : List Ω) (l : ℕ) (x b a : Ω) : Prop :=
  ∃ z, TestLoss reg q d z ∧ Fact (extendPair xs l x b ++ [z]) (l+1) ∧
    ¬Fact (extendPair xs l x a ++ [z]) (l+1)

/-- Maximality only compares answers available at the initial cut. -/
def BestReply (q d : Ω) (xs : List Ω) (l : ℕ) (x b : Ω) : Prop :=
  Reply q xs l [x] [b] ∧ ∀ a, Reply q xs l [x] [a] → ¬Outlasts reg q d xs l x a b

theorem InteriorRequest.lower_reply (v : InteriorRequest reg d p xs l x q)
    (k : q ≤ y) (h : Reply y xs l [x] [b]) : Reply q xs l [x] [b] := by
  have lo := v.answer_low reg h.2
  exact ⟨answer_smaller v.size h.1 lo,Cut.descend reg v.cut le_rfl k lo h.2⟩

theorem InteriorRequest.lifetime (v : InteriorRequest reg d p xs l x q)
    (h : Reply q xs l [x] [a]) (l₁ : Reply q xs l [x] [b]) :
    Outlasts reg q d xs l x b a ↔
      ∃ y, TestLoss reg q d y ∧ Reply y xs l [x] [b] ∧ ¬Reply y xs l [x] [a] := by
  constructor
  · rintro ⟨y,t,f,n⟩
    exact ⟨y,t,⟨answer_smaller v.size l₁.1
      (fun _ i => (v.answer_low reg l₁.2 _ i).trans t.1),f⟩,fun g => n g.2⟩
  rintro ⟨y,t,f,n⟩
  exact ⟨y,t,f.2,fun g => n ⟨answer_smaller v.size h.1
    (fun _ i => (v.answer_low reg h.2 _ i).trans t.1),g⟩⟩

theorem InteriorRequest.best_iff (v : InteriorRequest reg d p xs l x q) :
    BestReply reg q d xs l x b ↔ StableOne d xs l x b := by
  constructor
  · rintro ⟨t,m⟩
    refine ⟨answer_smaller v.size t.1 (fun _ i => (v.answer_low reg t.2 _ i).trans v.room),
      recurs_on_losses reg v.cofinal v.room ?_⟩
    intro y j
    obtain ⟨a,h⟩ := v.exists_reply reg j.1.le j.2.1
    by_contra! n
    exact m a (v.lower_reply reg j.1.le h) ⟨y,j,h.2,n⟩
  rintro ⟨i,u⟩
  obtain ⟨_,_,r⟩ := u.first
  have lo := v.answer_low reg r
  have t (y) (k : q ≤ y) (w : y < d) : Fact (extendPair xs l x b ++ [y]) (l+1) := by
    obtain ⟨_,_,e,z⟩ := u.above w
    exact Cut.descend reg v.cut k e.le lo z
  exact ⟨⟨answer_smaller v.size i lo,t q le_rfl v.room⟩,fun _ _ ⟨y,j,_,g⟩ =>
    g (t _ j.1.le j.2.1)⟩

theorem InteriorRequest.no_best (v : InteriorRequest reg d p xs l x q) :
    (∀ b, ¬BestReply reg q d xs l x b) ↔ SingleEscape d p xs l x := by
  exact ⟨fun h => v.escape_of_none reg fun b t => h b ((v.best_iff reg).mpr t),
    fun s b h => s.no b ((v.best_iff reg).mp h)⟩

/-- The interior obstruction by itself already refutes signed closure.
Even cofinality of the cuts need not be supplied as a hypothesis. -/
theorem InteriorRequest.gap (v : InteriorRequest reg S p xs l x q)
    (h : ∀ b, ¬BestReply reg q S xs l x b) : S < K := by
  have u := (v.no_best reg).mp h
  have c := v.cofinal.limit reg v.room
  exact (stageOneI_le_leastCoreI reg).lt_of_ne fun e =>
    (c.signed_stage reg).mp e _ (v.above.trans v.room) u.escape

theorem CutLimit.lifetime_iff (c : CutLimit S) :
    S = K ↔ ∀ p xs l x q, InteriorRequest reg S p xs l x q →
      ∃ b, BestReply reg q S xs l x b := by
  constructor
  · intro e p xs l x q v
    by_contra! h
    exact (v.gap reg h).ne e
  intro h
  apply (c.signed_stage reg).mpr
  intro p t m
  obtain ⟨xs,l,x,u⟩ := escape_iff_single.mp m
  obtain ⟨q,k,j,z⟩ := c {p} (by simpa)
  have v := u.interior reg z (j p (by simp)) k
  obtain ⟨b,n⟩ := h _ _ _ _ _ v
  exact (v.no_best reg).mpr u b n

#print axioms InteriorRequest.lower_reply
#print axioms InteriorRequest.lifetime
#print axioms InteriorRequest.best_iff
#print axioms InteriorRequest.no_best
#print axioms InteriorRequest.gap
#print axioms CutLimit.lifetime_iff

end LogicUnity.CrossRepo.ImageCoreCofinalLift
