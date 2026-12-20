import LogicUnity.CrossRepo.JointPinsFullLimitStageRoots

/-!
Generators in the direct limit and their cofinal critical ladders.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type} [LinearOrder X] {Y : Type} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}

variable {e d : X ↪o Y}
variable {Z : Type} [LinearOrder Z]
open RnDilatorIteratedCollapse (idEmb compEmb finsetEmb)
namespace Stages
universe u₀ u₁ u₂ u₃
variable {P : Type u₀} {Q : Type u₁} {R : Type u₂} {T : Type u₃}
variable {C : ComposeLaws D} (l : Laver D C)
open RealizeQiUniversality (initial root ops build)
open RealizeQiLeast (initial_gamma)
variable {α : Type u₀} [LinearOrder α] [WellFoundedLT α] {B : EmbeddingAlgebra.{u₀,u₁} α}
variable {r : Finset X → B.A} (L : Leveled)
local notation "j₀" => root L
local notation "D₀" => initial L
variable [WellFoundedLT (Position z X)]
noncomputable def factor (F : Finset X) : (algebra X z).A := (arrows z X).put F z

theorem term_factor (F : Finset X) (t : LTerm) :
    term (algebra X z) (factor z F) t = (arrows z X).put F (term D z t) := by
  induction t with
  | gen => rfl
  | dot s t hs ht =>
    rw [term,hs,ht]
    exact app_put z F _ _

theorem word_factor (F : Finset X) (i : ℕ) :
    uWord (algebra X z) (factor z F) i = (arrows z X).put F (uWord D z i) := by
  rw [←u_eval,←u_eval,term_factor]

theorem gamma_factor (F : Finset X) (n : ℕ) :
    gamma (algebra X z) (factor z F) n = (levels z X).put F (gamma D z n) := by
  rw [gamma,num,term_factor]
  exact crit_put z F _

theorem jump_put (s : Insertion P) (v : a ∉ F) (p : P) :
    (s.diagram X).put (insert a F) (s.jump (pos F a) p) = (s.diagram X).put F p := by
  have t := (s.diagram X).move (Finset.subset_insert a F) p
  rwa [s.action_eq,Finset.union_idempotent,if_neg v,Diagram.self] at t

theorem factors : Roots (algebra X z) (factor z) := by
  intro F a v
  rw [word_factor]
  change (arrows z X).put F z = app z _ ((arrows z X).put (insert a F) z)
  rw [app_put]
  exact (jump_put (maps z) v z).symm

theorem cofinal (F : Finset X) (x : Position z X) :
    ∃ i, x < (levels z X).put F i := by
  obtain ⟨G,j,rfl⟩ := (levels z X).full x
  let K := F ∪ G
  let i := (levels z X).send G K j
  refine ⟨i+1,?_⟩
  rw [←(levels z X).move (show G ⊆ K from Finset.subset_union_right),
    ←(levels z X).move (show F ⊆ K from Finset.subset_union_left)]
  exact level_strict z K ((Nat.lt_succ_self i).trans_le ((mono z F K).le_apply))

theorem factor_cofinal (F : Finset X) (x : Position z X) :
    ∃ i, x < gamma (algebra X z) (factor z F) i := by
  obtain ⟨i,h⟩ := cofinal z F x
  refine ⟨i,?_⟩
  rw [gamma_factor]
  exact h.trans_le ((level_strict z F).monotone ((strict D z).le_apply))

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.term_factor
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.word_factor
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.gamma_factor
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.jump_put
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.factors
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.cofinal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.factor_cofinal
