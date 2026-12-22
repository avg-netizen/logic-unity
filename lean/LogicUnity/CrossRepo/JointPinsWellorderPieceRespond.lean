import LogicUnity.CrossRepo.JointPinsWellorderPieceJoin

/-!
# Descending a compatible action through any finite omission word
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

def Respects := ∀ i u n, f (s.jump i u) (omit₁ i n) = omit₁ i (f u n)

theorem relabel_base (w : List ℕ) (n : ℕ) :
    (atWord) w (baseName n) = baseName (moved w n) := by
  induction w with
  | nil => exact Limit.relabel_id _
  | cons i w h =>
    change reindex (compEmb (skipEmb i) (routing w)) _ = _
    rw [Limit.relabel_comp,h,Limit.anchor_step]
    rfl

theorem relabel_append (l r : List ℕ) (x : names ℕ) :
    (atWord) (l ++ r) x = (atWord) l ((atWord) r x) := by
  have g : routing (l ++ r) = compEmb (routing l) (routing r) := by
    ext i
    exact congrFun (Reindex.route_append l r) i
  change reindex (routing (l ++ r)) x = _
  rw [g,Limit.relabel_comp]

variable {b s f}
variable {x y : Limit.Obj («D»:=B) b ℕ}

theorem Respects.many (h : Respects b s f) (w : List ℕ) (u : P₀) (n : ℕ) :
    f (update w u) (moved w n) = moved w (f u n) := by
  induction w with
  | nil => rfl
  | cons i w g =>
    change f (s.jump i _) (omit₁ i (moved w n)) = omit₁ i (moved w (f u n))
    rw [h i,g]

theorem silent (e : (atWord) w x = baseName n) (t : i ∉ Set.range (route w)) :
    omit₁ i n = omit₁ (i+1) n := by
  by_contra d
  have g := (Limit.anchor_support b n i).mpr d
  rw [← e,Limit.supp_natural] at g
  obtain ⟨j,_,r⟩ := Finset.mem_image.mp g
  exact t ⟨j,r⟩

theorem Respects.descend (h : Respects b s f) (u : P₀) (e : (atWord) w x = baseName n) :
    ∃ y, (atWord) w y = baseName (f (update w u) n) := by
  apply (Limit.relabel_range _ _).mpr
  intro i v
  by_contra d
  have g : i ∉ Set.range (route w) := d
  apply (Limit.anchor_support _ _ _).mp v
  rw [← h i,← h (i+1),traverse_hole s g u,silent e g]

theorem Respects.follow (h : Respects b s f) (u : P₀)
    (d : (atWord) w y = baseName (f (update w u) n)) (l : List ℕ) :
    (atWord) l ((atWord) w y) = baseName (f (update l (update w u)) (moved l n)) := by
  rw [d,relabel_base,h.many]

theorem Respects.cohere (h : Respects b s f) (u : P₀) {v : List ℕ}
    (e : (atWord) w x = baseName n) (d : (atWord) w y = baseName (f (update w u) n))
    (g : (atWord) v x = baseName i) :
    (atWord) v y = baseName (f (update v u) i) := by
  have t := join_names b w v x
  rw [e,g,relabel_base,relabel_base] at t
  have m := (Limit.anchor_mono b).injective t
  apply ((atWord) (joinWords w v).2).injective
  rw [← join_names,h.follow u d,relabel_base,join_eq,m,h.many]

theorem Respects.exists_unique (h : Respects b s f) (u : P₀) (x : names ℕ) :
    ∃! y, ∀ w n, (atWord) w x = baseName n → (atWord) w y = baseName (f (update w u) n) := by
  obtain ⟨w,n,e⟩ := reaches_point b x
  obtain ⟨y,d⟩ := h.descend u e
  exact ⟨y,fun _ _ g => h.cohere u e d g,fun a v =>
    ((atWord) w).injective ((v w n e).trans d.symm)⟩

variable (b) in
theorem pair_points (x y : names ℕ) :
    ∃ w i j, (atWord) w x = baseName i ∧ (atWord) w y = baseName j := by
  obtain ⟨l,i,p⟩ := reaches_point b x
  obtain ⟨r,j,q⟩ := reaches_point b y
  refine ⟨(joinWords l r).1 ++ l,moved (joinWords l r).1 i,moved (joinWords l r).2 j,?_,?_⟩
  · rw [relabel_append,p,relabel_base]
  rw [relabel_append,join_names,q,relabel_base]

#print axioms pair_points
#print axioms relabel_base
#print axioms relabel_append
#print axioms Respects.many
#print axioms silent
#print axioms Respects.descend
#print axioms Respects.follow
#print axioms Respects.cohere
#print axioms Respects.exists_unique

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
