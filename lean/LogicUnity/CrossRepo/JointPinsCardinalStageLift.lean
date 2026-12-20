import LogicUnity.CrossRepo.JointPinsCardinalStageSupport

/-!
# The lifted actions preserve all signs and reflect the first motion

The strict order on labels suffices for the two native diagrams.
A point below a marked label has a presentation using only earlier
essential labels, hence it is fixed if those earlier labels are.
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
variable (v : Ready A)

include b v

theorem elementary : Elementary (act A a) := by
  intro φ x
  obtain ⟨w,l,f,d⟩ := family A b ((Finset.range (bd φ)).image x)
  have j (i) (m : i < bd φ) : (column A l ∘ (f ∘ x)) i = x i :=
    d _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr m))
  have t (i) (m : i < bd φ) : (column A (a.good l) ∘ (f ∘ x)) i = act A a (x i) :=
    (along b a l _).symm.trans (congrArg _ (j i m))
  exact (sat_congr φ t).symm.trans (((bridge v b (a.good l)).1 φ _).trans
    (((bridge v b l).1 φ _).symm.trans (sat_congr φ j)))

theorem signed (n : ℕ) (x y : ℕ → Y) :
    E n x y ↔ E n (act A a ∘ x) (act A a ∘ y) := by
  classical
  let F := Finset.range (n+1)
  obtain ⟨w,l,f,d⟩ := family A b (F.image x ∪ F.image y)
  have j (i) (m : i ≤ n) : (column A l ∘ (f ∘ x)) i = x i :=
    d _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (Nat.lt_succ_of_le m))))
  have k (i) (m : i ≤ n) : (column A l ∘ (f ∘ y)) i = y i :=
    d _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (Nat.lt_succ_of_le m))))
  have t (i) (m : i ≤ n) : (column A (a.good l) ∘ (f ∘ x)) i = act A a (x i) :=
    (along b a l _).symm.trans (congrArg _ (j i m))
  have u (i) (m : i ≤ n) : (column A (a.good l) ∘ (f ∘ y)) i = act A a (y i) :=
    (along b a l _).symm.trans (congrArg _ (k i m))
  exact (ground_rows j k).symm.trans (((bridge v b l).2 _ _ _).symm.trans
    (((bridge v b (a.good l)).2 _ _ _).trans (ground_rows t u)))

omit v in
theorem marked (x : Y) (z : X) :
    ∃ w, ∃ u : Good X w, ∃ y : H, ∃ i, column A u y = x ∧ w i = z.val := by
  classical
  obtain ⟨t,l,d,rfl⟩ := present x
  obtain ⟨w,u,e⟩ := cover b (insert z.val (band t (span d)))
    fun _ h => (Finset.mem_insert.mp h).elim (fun r => r.symm ▸ z.property) (band_mem l _)
  obtain ⟨i,m⟩ := e z.val (Finset.mem_insert_self _ _)
  obtain ⟨p,h,k⟩ := subindex (n:=span d) l.1 u.1 (fun j q =>
    e _ (Finset.mem_insert_of_mem (band_at _ q)))
  exact ⟨w,u,A.act h d,i,Subtype.ext (recode A u.1 h d k),m⟩

omit v in
theorem fixes (t : Pointed A g) (z : X) (h : ∀ x ∈ X, x < z.val → r x = x)
    (x : Y) (l : x < mark b t z) : act A a x = x := by
  obtain ⟨w,u,y,i,rfl,k⟩ := marked b x z
  have e : mark b t z = column A u (A.point i) := Subtype.ext
    ((congrArg _ k.symm).trans (label t u.1 i).symm)
  rw [e] at l
  have h' : y < A.point i := (strict A u.1).lt_iff_lt.mp l
  rw [along b]
  exact Subtype.ext ((compare A y (a.good u).1 u.1).mpr fun j m =>
    h _ (u.2 j) ((u.1 ((RealizePair.slots_below y.val i).mp h' j m)).trans_eq k))

end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.elementary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.signed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.marked
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.fixes
