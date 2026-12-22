import LogicUnity.CrossRepo.JointPinsWellorderPieceRespond

/-!
# The unique action compatible with omissions and the original point action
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
variable (f : P₀ → ℕ → ℕ)
local notation "update" => traverse s
local notation "moved" => traverse (Stages.points («D»:=B) b)
local notation "atWord" => fun w => Limit.relabel («D»:=B) b (routing w)
variable {b s f}
variable {x y : Limit.Obj («D»:=B) b ℕ}
variable (h : Respects b s f)

noncomputable def Respects.act (u : P₀) (x : names ℕ) : names ℕ :=
  (h.exists_unique u x).exists.choose

theorem Respects.value (u : P₀) (e : (atWord) w x = baseName n) :
    (atWord) w (h.act u x) = baseName (f (update w u) n) :=
  (h.exists_unique u x).exists.choose_spec w n e

theorem Respects.base (u : P₀) (n : ℕ) :
    h.act u (baseName n) = baseName (f u n) :=
  (Limit.relabel_id _).symm.trans
    (h.value (w:=[]) (n:=n) u (Limit.relabel_id _))

theorem Respects.mono (r : ∀ u, StrictMono (f u)) (u : P₀) : StrictMono (h.act u) := by
  intro x y l
  obtain ⟨w,i,j,e,g⟩ := pair_points b x y
  have t := ((atWord) w).strictMono l
  rw [e,g] at t
  rw [← ((atWord) w).lt_iff_lt,h.value u e,h.value u g]
  exact (Limit.anchor_mono b) (r _ ((Limit.anchor_mono b).lt_iff_lt.mp t))

theorem Respects.intertwine (u : P₀) (v : List ℕ) (x : names ℕ) :
    (atWord) v (h.act u x) = h.act (update v u) ((atWord) v x) := by
  obtain ⟨w,n,e⟩ := reaches_point b ((atWord) v x)
  apply ((atWord) w).injective
  have k : (atWord) (w ++ v) x = baseName n := by rw [relabel_append,e]
  rw [← relabel_append,h.value u k,traverse_append,h.value _ e]

theorem Respects.step (u : P₀) (i : ℕ) (x : names ℕ) :
    reindex (skipEmb i) (h.act u x) = h.act (s.jump i u) (reindex (skipEmb i) x) :=
  h.intertwine u [i] x

theorem Respects.unique (g : P₀ → names ℕ → names ℕ)
    (p : ∀ u n, g u (baseName n) = baseName (f u n))
    (t : ∀ u i x, reindex (skipEmb i) (g u x) = g (s.jump i u) (reindex (skipEmb i) x)) :
    g = h.act := by
  have v (u : P₀) (w : List ℕ) (x : names ℕ) :
      (atWord) w (g u x) = g (update w u) ((atWord) w x) := by
    induction w with
    | nil => exact (Limit.relabel_id _).trans (congrArg (g u) (Limit.relabel_id _).symm)
    | cons i w ih =>
      have k (a : names ℕ) : (atWord) (i :: w) a = reindex (skipEmb i) ((atWord) w a) :=
        Limit.relabel_comp (skipEmb i) (routing w) a
      rw [k,k,ih,t]
      rfl
  funext u x
  obtain ⟨w,n,e⟩ := reaches_point b x
  apply ((atWord) w).injective
  rw [v,e,p,h.value u e]

#print axioms Respects.act
#print axioms Respects.value
#print axioms Respects.base
#print axioms Respects.mono
#print axioms Respects.intertwine
#print axioms Respects.step
#print axioms Respects.unique

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
