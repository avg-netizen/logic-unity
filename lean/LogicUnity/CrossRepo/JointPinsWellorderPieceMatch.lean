import LogicUnity.CrossRepo.JointPinsWellorderPieceExtend

/-!
# An algebra sharing the omission maps acts on all the names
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

def Matches := ∀ i n, Limit.step g i n = omit₁ i n

variable {b g}

theorem Matches.exchange (h : Matches b g) : Respects b (Stages.maps g) E.act := by
  intro i u n
  rw [← h,← h]
  exact E.act_app _ _ _

theorem Matches.run_crit (h : Matches b g) (w : List ℕ) (u : E.A) :
    E.crit (walk w u) = moved w (E.crit u) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change E.crit (E.app (wordAt₁ i) (walk w u)) = omit₁ i (moved w (E.crit u))
    rw [E.crit_app,ih]
    exact h _ _

variable (g) in
theorem run_app (w : List ℕ) (u v : E.A) :
    walk w (E.app u v) = E.app (walk w u) (walk w v) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [traverse,traverse,traverse,ih]
    exact E.ld _ _ _

variable (g) in
theorem run_comp {C : ComposeLaws E} (l : Laver E C) (w : List ℕ) (u v : E.A) :
    walk w (C.comp u v) = C.comp (walk w u) (walk w v) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [traverse,traverse,traverse,ih]
    exact l.right _ _ _

variable (h : Matches b g)
local notation "run₁" => Respects.act (Matches.exchange h)

theorem Matches.act_crit (u : E.A) :
    baseName (E.crit u) < run₁ u (baseName (E.crit u)) := by
  rw [Respects.base]
  exact Limit.anchor_mono b (E.crit_lt _)

theorem Matches.act_fix (u : E.A) (x : names ℕ) (l : x < baseName (E.crit u)) :
    run₁ u x = x := by
  obtain ⟨w,n,e⟩ := reaches_point b x
  have p := ((atWord) w).strictMono l
  rw [e,relabel_base,← h.run_crit] at p
  apply ((atWord) w).injective
  rw [Respects.value _ _ e,e,E.crit_fix _ _ ((Limit.anchor_mono b).lt_iff_lt.mp p)]

theorem Matches.act_app (u v : E.A) (x : names ℕ) :
    run₁ (E.app u v) (run₁ u x) = run₁ u (run₁ v x) := by
  obtain ⟨w,n,e⟩ := reaches_point b x
  apply ((atWord) w).injective
  rw [Respects.value _ _ (h.exchange.value u e),Respects.value _ _ (h.exchange.value v e),
    run_app,E.act_app]

theorem Matches.act_comp {C : ComposeLaws E} (l : Laver E C) (u v : E.A) (x : names ℕ) :
    run₁ (C.comp u v) x = run₁ u (run₁ v x) := by
  obtain ⟨w,n,e⟩ := reaches_point b x
  apply ((atWord) w).injective
  rw [Respects.value _ _ e,Respects.value _ _ (h.exchange.value v e),run_comp _ l,C.act_comp]

#print axioms Matches.exchange
#print axioms Matches.run_crit
#print axioms run_app
#print axioms run_comp
#print axioms Matches.act_crit
#print axioms Matches.act_fix
#print axioms Matches.act_app
#print axioms Matches.act_comp

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
