import LogicUnity.CrossRepo.JointPinsFullLimitStageCriterion

/-!
Existence and uniqueness of the finite generator families under a chosen top.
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
open RealizeQiComparison (index numeral index_numeral)
variable {J : ComposeLaws B} (v : Roots B r) (law : Laver B J)
variable {U V : Finset X}
/-- Equations only up to the given finite set. -/
def Window (B : EmbeddingAlgebra α) (r : Finset X → B.A) (U : Finset X) :=
  ∀ F a, a ∉ F → insert a F ⊆ U →
    r F = B.app (uWord B (r (insert a F)) (pos F a)) (r (insert a F))

theorem Roots.window (h : Roots B r) (U : Finset X) : Window B r U :=
  fun F a t _ => h F a t

theorem Window.restrict (h : Window B r V) (g : U ⊆ V) : Window B r U :=
  fun F a t l => h F a t (l.trans g)

def motions (b : B.A) : Insertion B.A where
  jump i := B.app (uWord B b i)
  diamond := by
    intro i j h t
    rw [←Products.Abstract.jj b h,←B.ld]

noncomputable def down (b : B.A) (U F : Finset X) := ((motions (B:=B) b).diagram X).send F U b

theorem down_top (b : B.A) (U : Finset X) : down (B:=B) b U U = b :=
  ((motions (B:=B) b).diagram X).self _ _

theorem send_word (b : B.A) (F U : Finset X) (i : ℕ) :
    ((motions (B:=B) b).diagram X).send F U (uWord B b i) =
      uWord B (down (B:=B) b U F) i := by
  rw [←u_eval,←u_eval]
  exact (motions (B:=B) b).unary (motions (B:=B) b) (fun x => term B x (uL i))
    (fun _ _ => term_left _ _ _ _) _ _ _

theorem down_window (b : B.A) (U : Finset X) : Window B (down (B:=B) b U) U := by
  intro F a v g
  let s := motions (B:=B) b
  have w := (s.diagram X).twice (Finset.subset_insert a F) g b
  rw [s.action_eq,Finset.union_idempotent,if_neg v,Diagram.self] at w
  change (s.diagram X).send _ _ (B.app (uWord B b (pos F a)) b) = _ at w
  rw [s.binary s s B.app (fun _ _ _ => (B.ld _ _ _).symm),send_word] at w
  exact w.symm

theorem Window.unique (h : Window B r U) (u : F ⊆ U) :
    r F = down (B:=B) (r U) U F := by
  suffices ∀ G F : Finset X, G ∪ F = U → r F = down (B:=B) (r U) U F from
    this U F (Finset.union_eq_left.mpr u)
  intro G
  induction G using Finset.induction_on with
  | empty =>
    intro F t
    rw [Finset.empty_union] at t
    rw [t,down_top]
  | insert a G _ ih =>
    intro F t
    have q : G ∪ insert a F = U := by rw [Finset.union_insert,←Finset.insert_union,t]
    by_cases m : a ∈ F
    · rw [Finset.insert_eq_of_mem m] at q
      exact ih F q
    have g : insert a F ⊆ U := q ▸ Finset.subset_union_right
    rw [h F a m g,down_window (B:=B) (r U) U F a m g,ih _ q]

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Roots.window
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Window.restrict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.down_top
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.send_word
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.down_window
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Window.unique
