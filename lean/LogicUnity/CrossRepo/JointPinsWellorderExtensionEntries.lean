import LogicUnity.CrossRepo.JointPinsWellorderExtensionCode

/-!
# Finite admissibility determines the comparison of all entries
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
open Bounds Windows Terms
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)
local notation "act" => Bounds.actions A z
variable {a b d p q x y : Set.Iio o} {i k n : ℕ}
variable {f g : Set.Iio o → Set.Iio o} {R : Set.Iio o → Set.Iio o → Prop}
universe v
variable {L : Type v} {B B' : PrefixData (Set.Iio o) L}
variable {T T' : PrefixTree (Set.Iio o) L}

variable {P : Set.Iio o → Prop} {b₀ : Prop}

theorem Seed.agree (h : Seed z p P ↔ b₀) : Seed z p (fun a => P a ↔ b₀) := by
  by_cases t : b₀
  · exact (h.mpr t).mono z fun _ l => iff_of_true l t
  exact ((Seed.not_iff z).mpr (mt h.mp t)).mono z fun _ l => iff_of_false l t

theorem Seed.extract (h : Seed z p (fun a => P a ↔ b₀)) : Seed z p P ↔ b₀ := by
  refine ⟨fun t => ?_,fun v => h.mono z (fun _ e => e.mpr v)⟩
  obtain ⟨_,e,w⟩ := (h.both z t).witness z
  exact e.mp w

def ReadsTree (T T' : PrefixTree O L) :=
  ∀ (p : O) (l : L) (n : ℕ) (F : ℕ → O → O) (w : ℕ → O),
    (∀ i, Value z p (F i) (w i)) →
    (Seed z p (fun a => T.ok l n (fun i => F i a)) ↔ T'.ok l n w)

theorem ReadsData.height (h : ReadsData z B B') (w : ReadsTree z T T') (x : O) :
    Seed z x (fun a => B.height T a = B'.height T' x) := by
  have e := Seed.agree z (w x (B'.tag x) (B'.len x) B.row
    (fun i => B'.row i x) (fun i => h.row i x))
  refine (((h.tag x).both z (h.len x)).both z e).mono z ?_
  rintro a ⟨⟨t,u⟩,v⟩
  unfold PrefixData.height
  have r : T.ok (B.tag a) (B.len a) (fun i => B.row i a) ↔
      T'.ok (B'.tag x) (B'.len x) (fun i => B'.row i x) := by
    rw [t,u]
    exact v
  by_cases m : T'.ok (B'.tag x) (B'.len x) (fun i => B'.row i x)
  · rw [if_pos (r.mpr m),if_pos m,u]
  rw [if_neg (mt r.mp m),if_neg m]

theorem ReadsData.labels (h : ReadsData z B B') (w : ReadsTree z T T')
    (s : Value z p f x) :
    Seed z p (fun a => B.tag (f a) = B'.tag x ∧ B.height T (f a) = B'.height T' x) :=
  s.at_seed z ((h.tag x).both z (h.height z w x))

theorem ReadsData.entries (h : ReadsData z B B') (w : ReadsTree z T T')
    (s : Value z p f x) (t : Value z p g y) :
    Seed z p (fun a => ∀ i,
      (B.entry T (f a) i = B.entry T (g a) i ↔ B'.entry T' x i = B'.entry T' y i) ∧
      (B.entry T (f a) i < B.entry T (g a) i ↔ B'.entry T' x i < B'.entry T' y i)) := by
  apply (Seed.all_iff z _).mpr
  intro i
  have u := s.comp z (h.row i x)
  have v := t.comp z (h.row i y)
  have r := (Seed.agree z (u.eq z v).symm).both z (Seed.agree z (u.lt z v).symm)
  refine (((h.labels z w s).both z (h.labels z w t)).both z r).mono z ?_
  rintro a ⟨⟨⟨_,e⟩,⟨_,d⟩⟩,q,l⟩
  simp only [Function.comp_apply] at q l
  unfold PrefixData.entry
  rw [e,d]
  by_cases hx : i < B'.height T' x <;> by_cases hy : i < B'.height T' y <;>
    simp [hx,hy,q,l]

variable [LinearOrder L]

theorem ReadsData.before (h : ReadsData z B B') (w : ReadsTree z T T') (x y : O) :
    LiftRel z (B.before T) x y ↔ B'.before T' x y := by
  obtain ⟨p,f,g,s,t⟩ := Windows.joint z x y
  rw [LiftRel.read z s t]
  apply Seed.extract
  have l := Seed.agree z (s.lt z t).symm
  have m := ((h.tag x |> s.at_seed z).both z (t.at_seed z (h.tag y))).both z l
  refine (m.both z (h.entries z w s t)).mono z ?_
  rintro a ⟨⟨⟨u,v⟩,e⟩,r⟩
  simp only [PrefixData.compare,u,v,fun i => (r i).1,fun i => (r i).2,e]

theorem ReadsData.lift (h : ReadsData z B B') (w : ReadsTree z T T') :
    LiftRel z (B.before T) = B'.before T' :=
  funext fun x => funext fun y => propext (h.before z w x y)

variable [WellFoundedLT L]

theorem ReadsTree.order (w : ReadsTree z T T') (b : Frozen z L) (B : PrefixData O L) :
    WellFounded (LiftRel z (B.before T)) ↔ ∀ l x, ¬T'.Branch l x := by
  obtain ⟨B',h⟩ := readsData_exists z b B
  rw [h.lift z w,B'.wf_iff T']

#print axioms ReadsData.before
#print axioms ReadsData.lift
#print axioms ReadsTree.order
#print axioms Seed.agree
#print axioms Seed.extract
#print axioms ReadsData.height
#print axioms ReadsData.labels
#print axioms ReadsData.entries

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest
