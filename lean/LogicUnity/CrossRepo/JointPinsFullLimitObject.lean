import LogicUnity.CrossRepo.JointPinsFullLimitRoom

/-!
The order of bounded finite names

Positions within blocks carry no information unless they are marked at
a real coordinate. The order is the original common-extension order.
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

def Admissible (x : State (Room X)) :=
  Bounded z x ∧ ∀ a ∈ active z x, a ∈ Set.range (pinAt X)

abbrev RawName (z : D.A) (X : Type) [LinearOrder X] :=
  {x : State (Room X) // Admissible z x}

def identify (X : Type) [LinearOrder X] : Setoid (RawName z X) where
  r x y := Twin z x.val y.val
  iseqv := ⟨fun _ => twin_self z _,fun t => Twin.symm t,fun t u => Twin.trans t u⟩

def Obj (X : Type) [LinearOrder X] := Quotient (identify z X)

variable {z}

def name (x : RawName z X) : Obj z X := Quotient.mk (identify z X) x

noncomputable def rep (x : Obj z X) : RawName z X := Quotient.out (s:=identify z X) x

theorem name_rep (x : Obj z X) : name (rep x) = x := Quotient.out_eq _

theorem rep_name (x : RawName z X) : Twin z (rep (name x)).val x.val :=
  Quotient.mk_out (s:=identify z X) x

theorem name_eq (x y : RawName z X) : name x = name y ↔ Twin z x.val y.val :=
  Quotient.eq (r:=identify z X)

def Before (x y : Obj z X) := Less z (rep x).val (rep y).val

instance strictOrder : IsStrictTotalOrder (Obj z X) Before where
  irrefl _ := refl_false _ _
  trans _ _ _ := trans _
  trichotomous x y u v := by
    have h := (name_eq (rep x) (rep y)).mpr ⟨u,v⟩
    rwa [name_rep,name_rep] at h

noncomputable instance linear : LinearOrder (Obj z X) := by
  classical
  exact linearOrderOfSTO Before

theorem rep_lt (x y : Obj z X) : x < y ↔ Less z (rep x).val (rep y).val := Iff.rfl

theorem name_lt (x y : RawName z X) : name x < name y ↔ Less z x.val y.val := by
  rw [rep_lt,twin_left z (rep_name x),twin_right z (rep_name y)]

theorem wf_obj (h : WellFounded (Less (X:=Room X) z)) : WellFoundedLT (Obj z X) :=
  ⟨InvImage.wf (fun x : Obj z X => (rep x).val) h⟩

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.name_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.rep_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.name_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.wf_obj
