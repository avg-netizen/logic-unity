import LogicUnity.CrossRepo.JointPinsCardinalStageAction

/-!
# Essential labels and the exact support after substitution

A comparison of two evaluations of one name sees exactly its
essential labels. The ordinary slots of the resulting point are
the union of the ordinary slots of those labels. Any other
presentation of the point must use every essential label.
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

theorem bound (A : Atlas M H) (x : H) :
    ∃ n, span x ≤ n ∧ ∀ i ∈ slots x.val, i < n := by
  obtain ⟨n,v⟩ := A.cofinal x
  exact ⟨max (span x) n,le_max_left _ _,fun i m =>
    ((RealizePair.slots_below x.val n).mp v i m).trans_le (le_max_right _ _)⟩

theorem compare (A : Atlas M H) (x : H) (m : StrictMono w) (l : StrictMono z) :
    A.build x w = A.build x z ↔ ∀ i ∈ slots x.val, w i = z i := by
  obtain ⟨n,t,v⟩ := bound A x
  obtain ⟨y,d,p,q,h,k,r,u⟩ := merge (X:=Set.univ) (fun _ => trivial)
    (w:=w) (z:=z) ⟨m,fun _ => trivial⟩ ⟨l,fun _ => trivial⟩ n n
  have a : A.build x w = A.build x z ↔ A.act h x = A.act k x := by
    rw [←recode A d.1 h x (w:=w) (fun i e => r _ (e.trans_le t)),
        ←recode A d.1 k x (w:=z) (fun i e => u _ (e.trans_le t))]
    exact (strict A d.1).injective.eq_iff
  rw [a,Subtype.ext_iff]
  refine (RealizePair.slot_agree h k x.val).trans ?_
  refine forall₂_congr fun i b => ?_
  rw [←d.1.injective.eq_iff,r _ (v _ b),u _ (v _ b)]

theorem essential {x y : H} (m : StrictMono w) (l : StrictMono z)
    (e : A.build x w = A.build y z) (b : i ∈ slots x.val) :
    ∃ j ∈ slots y.val, z j = w i := by
  obtain ⟨n,t,v⟩ := bound A x
  obtain ⟨a,f,o⟩ := bound A y
  obtain ⟨u,d,p,q,h,k,r,g⟩ := merge (X:=Set.univ) (fun _ => trivial)
    (w:=w) (z:=z) ⟨m,fun _ => trivial⟩ ⟨l,fun _ => trivial⟩ n a
  have c := (strict A d.1).injective
    ((recode A d.1 h x (w:=w) (fun i e => r _ (e.trans_le t))).trans
      (e.trans (recode A d.1 k y (w:=z) (fun i e => g _ (e.trans_le f))).symm))
  have v' : shift M _ h x.val = shift M _ k y.val := congrArg Subtype.val c
  have p' : p i ∈ slots (shift M _ h x.val) := by
    rw [RealizePair.slots_shift]
    exact Finset.mem_image_of_mem _ b
  rw [v',RealizePair.slots_shift] at p'
  obtain ⟨j,sj,dj⟩ := Finset.mem_image.mp p'
  exact ⟨j,sj,(g _ (o _ sj)).symm.trans ((congrArg u dj).trans (r _ (v _ b)))⟩

theorem absent (x : I) (i : ℕ) : i ∉ slots x ↔ omitSlot M (i+1) x = omitSlot M i x := by
  rw [omitSlot,omitSlot,RealizePair.slot_agree]
  constructor
  · intro h j l
    have v : j ≠ i := fun e => h (e ▸ l)
    unfold skipAt
    split_ifs <;> omega
  intro h b
  simpa [skipAt] using h i b

theorem dependencies (A : Atlas M H) (m : StrictMono w) (x : H) (i : ℕ) :
    i ∈ slots (A.build x w) ↔ ∃ j ∈ slots x.val, i ∈ slots (w j) := by
  apply not_iff_not.mp
  rw [absent,omitSlot,omitSlot,←A.shift_build,←A.shift_build,
    compare _ _ ((shift_strictMono _ _ _).comp m) ((shift_strictMono _ _ _).comp m)]
  simp only [not_exists,not_and,Function.comp_apply,absent,omitSlot]

end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.compare
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.essential
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.absent
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.dependencies
