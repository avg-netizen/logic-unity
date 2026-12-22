import LogicUnity.CrossRepo.JointPinsWellorderIterateLimit

/-!
# Moving an element between the two copies at a successor stage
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

variable {z} {B : Model.{u,v} ho} {E : Model.{u,w} ho}
variable (S : Successor z.val B E)

noncomputable def rotate (x : E.obj) : E.obj := by
  classical
  exact if h : x ∈ Set.range S.pre then S.post h.choose else x

theorem rotate_pre (b : B.obj) : rotate S (S.pre b) = S.post b := by
  have h := Set.mem_range_self (f:=S.pre) b
  rw [rotate,dif_pos h,S.pre.injective h.choose_spec]

theorem rotate_mem {x : E.obj} (t : x ∈ Set.range S.pre) (c : Space o) :
    Mem (rotate S x) (E.leg c) ↔ Mem x (E.leg (z.val.val c)) := by
  obtain ⟨b,rfl⟩ := t
  rw [rotate_pre,← S.delayed c,← map_mem,← S.triangle (z.val.val c),← map_mem]

theorem rotate_raw {x y : E.obj} (t : x ∈ Set.range S.pre) (v : y ∈ Set.range S.pre)
    (c : Space o) :
    RawValue ho (E.leg c) (rotate S x) (rotate S y) ↔
    RawValue ho (E.leg (z.val.val c)) x y := by
  obtain ⟨b,rfl⟩ := t
  obtain ⟨r,rfl⟩ := v
  rw [rotate_pre,rotate_pre,← S.delayed c,← map_raw,
    ← S.triangle (z.val.val c),← map_raw]

theorem rotate_formula {U : Type*} (φ : membership.Formula U) (x : U → E.obj)
    (h : ∀ i, x i ∈ Set.range S.pre) :
    φ.Realize (rotate S ∘ x) ↔ φ.Realize x := by
  choose b t using h
  have e : x = S.pre ∘ b := funext fun i => (t i).symm
  rw [e,← Function.comp_assoc,show rotate S ∘ S.pre = S.post from funext (rotate_pre S)]
  exact (S.post.map_formula φ b).trans (S.pre.map_formula φ b).symm

theorem rotate_after {x : E.obj} (t : x ∈ Set.range S.pre) :
    rotate S x ∈ Set.range S.post := by
  obtain ⟨b,rfl⟩ := t
  exact ⟨b,(rotate_pre S b).symm⟩

theorem rotate_cancel {x y : E.obj} (t : x ∈ Set.range S.pre) (v : y ∈ Set.range S.pre)
    (p : ∀ d c, (H).Represents d c z.val.val → Mem x (E.leg (V d)) →
      RawValue ho (E.leg c) x y) : rotate S y = x := by
  obtain ⟨b,rfl⟩ := t
  obtain ⟨r,rfl⟩ := v
  obtain ⟨d,c,_,s,m,_⟩ := S.across b
  have w := (map_mem S.pre b (B.leg (V d))).mp m
  rw [S.triangle] at w
  have g := p d c s w
  rw [← S.triangle,← map_raw] at g
  exact (rotate_pre S _).trans (S.across_any s m g)

#print axioms rotate_pre
#print axioms rotate_mem
#print axioms rotate_raw
#print axioms rotate_formula
#print axioms rotate_after
#print axioms rotate_cancel

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
