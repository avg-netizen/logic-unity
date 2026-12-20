import LogicUnity.CrossRepo.JointPinsCardinalStageCarrier

/-!
# Extending arbitrary label actions

The expansion assigns to every increasing map of labels a map
of the whole union. It respects all composition equations and
agrees with the old slot shift wherever the labels agree.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore
variable {H : Set (IterUlt M)} {D S : Set Ω} {ι : Type u} {R : ι → Extra Ω}
variable {t : ℕ → Ω} {p q : ℕ → ℕ} {c : Cardinal.{u}}

open Families.Blocks.Wide (Trials trial valid)
variable {d : Ω}

variable {u : ℕ → Ω}

variable {n i j : ℕ}


namespace Expansion
open RealizePair (slots)
variable {A : Atlas M H} {g : Ω → Ω} {C : Atlas.Code A}
variable {F X Z K : Set (IterUlt M)} {w z y : ℕ → IterUlt M} {r h : IterUlt M → IterUlt M}
variable (b : Basis X) (a : Map X r)
local notation "Y" => hull A X

noncomputable def reindex (A : Atlas M H) (a : Map X r) : Read A X I where
  eval w x := A.build x (r ∘ w)
  mono _ m := strict A (a.good m).1
  recode _ k _ c x e := recode A (a.good k).1 c x (fun i l => congrArg r (e i l))

noncomputable def act (A : Atlas M H) (a : Map X r) (x : hull A X) : hull A X :=
  ⟨(reindex A a).apply x,mem A (a.good (Read.present x).choose_spec.1)
    (Read.present x).choose_spec.2.choose⟩

theorem present (x : Y) : ∃ w, ∃ u : Good X w, ∃ z : H, column A u z = x := by
  obtain ⟨w,k,z,e⟩ := x.property
  exact ⟨w,k,z,Subtype.ext e⟩

include b

theorem along (u : Good X w) (z : H) :
    act A a (column A u z) = column A (a.good u) z :=
  Subtype.ext ((reindex A a).along b u z)

theorem mono : StrictMono (act A a) := (reindex A a).strict b

theorem comp {k : I → I} (d : Map X h) (c : Map X k) (l : ∀ i ∈ X, r (h i) = k i) :
    act A a ∘ act A d = act A c := by
  funext x
  obtain ⟨w,u,y,rfl⟩ := present x
  rw [Function.comp_apply,along b,along b,along b]
  exact Subtype.ext (finite A y (fun i _ => l _ (u.2 i)))

theorem move_mark (v : Pointed A g) {x : I} (m : x ∈ X) : Full.Thin.trim g x ∈ Y := by
  obtain ⟨w,u,k⟩ := has b _ m
  exact ⟨w,u,A.point 0,(label v u.1 0).trans (congrArg _ k)⟩

noncomputable def mark (v : Pointed A g) (x : X) : Y :=
  ⟨Full.Thin.trim g x.val,move_mark b v x.property⟩

theorem mark_mono (v : Pointed A g) : StrictMono (mark b v) :=
  fun _ _ d => Full.Thin.mono v.strict d

theorem on_mark (v : Pointed A g) (x : X) :
    act A a (mark b v x) = mark b v ⟨_,a.maps x.property⟩ := by
  obtain ⟨w,u,k⟩ := has b _ x.property
  have q : mark b v x = column A u (A.point 0) := Subtype.ext
    ((congrArg _ k.symm).trans (label v u.1 0).symm)
  rw [q,along b]
  exact Subtype.ext ((label v (a.good u).1 0).trans (congrArg _ (congrArg r k)))

theorem seed_mark (v : Pointed A g) (i : ℕ) : (mark b v ⟨_,b i⟩).val = s i :=
  Full.Thin.fixes g i

theorem faith (v : Pointed A g) (c : Map X h) :
    act A a = act A c ↔ Set.EqOn r h X := by
  constructor
  · intro e x m
    have t := congrFun e (mark b v ⟨x,m⟩)
    rw [on_mark b,on_mark b] at t
    exact congrArg Subtype.val ((mark_mono b v).injective t)
  intro e
  funext x
  obtain ⟨w,u,y,rfl⟩ := present x
  rw [along b,along b]
  exact Subtype.ext (finite A y (fun i _ => e (u.2 i)))

theorem shift_on (u : Good X w) (z : H) (c : StrictMono p)
    (e : ∀ i, r (w i) = shift M _ c (w i)) :
    (act A a (column A u z)).val = shift M _ c (A.build z w) := by
  rw [along b]
  exact (congrArg (A.build z) (show r ∘ w = shift M _ c ∘ w from funext e)).trans
    (A.shift_build _ _ _)

end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.reindex
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.act
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.present
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.along
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.comp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.move_mark
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.mark_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.on_mark
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.seed_mark
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.faith
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.shift_on
