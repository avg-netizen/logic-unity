import LogicUnity.CrossRepo.JointPinsWellorderPieceMatch

/-!
# Lifting both operations and the critical point to the well-ordered completion
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {x c e : X} {i n k : ℕ} {w : List ℕ}

open Reindex (route)
open RnDilatorIteratedCollapse (Predilator Dilator idEmb compEmb finsetEmb)
variable {B : EmbeddingAlgebra.{0,v} ℕ} (b : B.A)
local notation "names" => Limit.Obj («D»:=B) b
local notation "reindex" => Limit.relabel («D»:=B) b
local notation "baseName" => Limit.anchor («D»:=B) b
local notation "omit₁" => Limit.step («D»:=B) b
local notation "functor₀" => @Limit.pred B b
variable {P₀ : Type w} (s : Insertion P₀) {j : ℕ}
variable {E : EmbeddingAlgebra.{0,w} ℕ} (g : E.A)
local notation "walk" => traverse (Stages.maps («D»:=E) g)
local notation "moved" => traverse (Stages.points («D»:=B) b)
local notation "atWord" => fun w => Limit.relabel («D»:=B) b (routing w)
open RealizeLaverLists
local notation "wordAt₁" => uWord E g
variable {b g}
variable (h : Matches b g)
local notation "run₁" => Respects.act (Matches.exchange h)
variable {C : ComposeLaws E} (l : Laver E C)

variable [WellFoundedLT (Limit.Obj («D»:=B) b ℕ)]

noncomputable def Matches.algebra : EmbeddingAlgebra (names ℕ) where
  A := E.A
  app := E.app
  act := run₁
  crit := baseName ∘ E.crit
  ld := E.ld
  act_strictMono := h.exchange.mono E.act_strictMono
  crit_lt := h.act_crit
  crit_fix := h.act_fix
  crit_app := by
    intro a v
    rw [Function.comp_apply,E.crit_app,Function.comp_apply,Respects.base]
  act_app := h.act_app

noncomputable def Matches.composition : ComposeLaws h.algebra where
  comp := C.comp
  act_comp := h.act_comp l
  crit_comp := by
    intro u v
    change baseName (E.crit (C.comp u v)) = min (baseName (E.crit u)) (baseName (E.crit v))
    rw [C.crit_comp,(Limit.anchor_mono b).monotone.map_min]

theorem Matches.laver : Laver h.algebra (h.composition l) :=
  ⟨l.assoc,l.left,l.right,l.braid⟩

theorem Matches.faithful (t : Function.Injective E.act) : Function.Injective h.algebra.act := by
  intro u v e
  apply t
  funext i
  apply (Limit.anchor_mono b).injective
  exact (h.exchange.base u i).symm.trans ((congrFun e _).trans (h.exchange.base v i))

theorem Matches.native (u : E.A) (n : ℕ) :
    h.algebra.act u (baseName n) = baseName (E.act u n) := h.exchange.base _ _

theorem Matches.critical (u : E.A) : h.algebra.crit u = baseName (E.crit u) := rfl

#print axioms Matches.algebra
#print axioms Matches.composition
#print axioms Matches.laver
#print axioms Matches.faithful
#print axioms Matches.native
#print axioms Matches.critical

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
