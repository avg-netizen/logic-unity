import LogicUnity.CrossRepo.JointPinsWellorderDirectApplication

/-!
# The Laver algebra of all supported rank embeddings
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {a b c : X}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "C" => universeComp ho
local notation "B" => movers z
local notation "R" => Self ho
local notation "jumps" => motions («B»:=universeAlgebra ho) z

open RealizeLaverLists

theorem level_strict (F : Finset X) : StrictMono ((ordinals z X).put F) :=
  fun _ _ a => (put_lt z F _ _).mpr a

theorem left_distrib (a b c : Move z X) :
    application z a (application z b c) =
      application z (application z a b) (application z a c) := by
  obtain ⟨F,p,q,r,rfl,rfl,rfl⟩ := (B X).three (B X) (B X) a b c
  simp only [application_put]
  rw [(A).ld p q r]

theorem cancel (u : Move z X) : Function.Injective (application z u) := by
  intro v w e
  apply action_injective z
  funext x
  apply (elementary z u).injective
  change action z u _ = action z u _
  rw [← action_app z u v x,← action_app z u w x,e]

variable (X) [WellFoundedLT (Height z X)]

noncomputable def algebra : EmbeddingAlgebra (Height z X) where
  «A» := Move z X
  app := application z
  act := onLevels z
  crit := critical z
  ld := left_distrib z
  act_strictMono := onLevels_monotone z
  crit_lt := action_critical z
  crit_fix := by
    intro a x l
    obtain ⟨F,b,i,rfl,rfl⟩ := (B X).together (ordinals z X) a x
    rw [critical_put,put_lt] at l
    rw [onLevels_put,(A).crit_fix _ _ l]
  crit_app := by
    intro a b
    obtain ⟨F,p,q,rfl,rfl⟩ := (B X).together (B X) a b
    rw [application_put,critical_put,critical_put,onLevels_put,(A).crit_app]
  act_app := by
    intro a b x
    obtain ⟨F,p,q,i,rfl,rfl,rfl⟩ := (B X).three (B X) (ordinals z X) a b x
    simp only [application_put,onLevels_put,(A).act_app]

noncomputable def composition : ComposeLaws (algebra X z) where
  comp := compose z
  act_comp := by
    intro a b x
    change onLevels z (compose z a b) x = onLevels z a (onLevels z b x)
    obtain ⟨F,p,q,i,rfl,rfl,rfl⟩ := (B X).three (B X) (ordinals z X) a b x
    simp only [compose_put,onLevels_put,(C).act_comp]
  crit_comp := by
    intro a b
    change critical z (compose z a b) = min (critical z a) (critical z b)
    obtain ⟨F,p,q,rfl,rfl⟩ := (B X).together (B X) a b
    rw [compose_put,critical_put,critical_put,critical_put,(C).crit_comp,
      (level_strict z F).monotone.map_min]

theorem laver : Laver (algebra X z) (composition X z) where
  assoc := by
    intro a b c
    change compose z (compose z a b) c = compose z a (compose z b c)
    apply action_injective z
    funext x
    simp only [action_compose]
  left := by
    intro a b c
    change application z (compose z a b) c = application z a (application z b c)
    obtain ⟨F,p,q,r,rfl,rfl,rfl⟩ := (B X).three (B X) (B X) a b c
    simp only [compose_put,application_put,(universeLaws ho).left]
  right := by
    intro a b c
    change application z a (compose z b c) =
      compose z (application z a b) (application z a c)
    obtain ⟨F,p,q,r,rfl,rfl,rfl⟩ := (B X).three (B X) (B X) a b c
    simp only [compose_put,application_put,(universeLaws ho).right]
  braid := by
    intro a b
    change compose z a b = compose z (application z a b) a
    apply action_injective z
    funext x
    rw [action_compose,action_compose,action_app]

#print axioms level_strict
#print axioms left_distrib
#print axioms cancel
#print axioms algebra
#print axioms composition
#print axioms laver

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
