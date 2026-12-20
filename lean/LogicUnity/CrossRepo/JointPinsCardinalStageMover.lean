import LogicUnity.CrossRepo.JointPinsCardinalStageLift

/-!
# Actual finite pullbacks on every expansion

Each finite graph factors through one slot shift on the original
name order. The factorization yields genuine finite joint-pin
responses with the required prescribed graph.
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

include b

theorem factor (T F : Finset Y) :
    ∃ w z, ∃ u : Good X w, ∃ l : Good X z, ∃ p : ℕ → ℕ, ∃ k : StrictMono p,
      ∃ g h : Y → H,
        (∀ x ∈ T, column A u (g x) = x) ∧
        (∀ x ∈ T, column A l (A.act k (g x)) = act A a x) ∧
        ∀ x ∈ F, column A l (h x) = x := by
  obtain ⟨w,u,g,e⟩ := family A b T
  obtain ⟨t,k,h,m⟩ := family A b F
  obtain ⟨z,l,p,q,d,v,j,r⟩ := merge b (a.good u) k (T.sup (span ∘ g)) (F.sup (span ∘ h))
  refine ⟨w,z,u,l,p,d,g,A.act v ∘ h,e,fun x t => ?_,fun x m' => ?_⟩
  · have eq : column A l (A.act d (g x)) = column A (a.good u) (g x) :=
      Subtype.ext (recode A l.1 d _ (fun _ y => j _ (y.trans_le (Finset.le_sup (f:=span ∘ g) t))))
    exact eq.trans ((along b a u _).symm.trans (congrArg _ (e _ t)))
  exact (Subtype.ext (recode A l.1 v _ (fun _ y =>
    r _ (y.trans_le (Finset.le_sup (f:=span ∘ h) m')))) :
    column A l (A.act v (h x)) = column A k (h x)).trans (m _ m')

include v

theorem pulls : Pulls (act A a) := by
  classical
  intro c F d
  haveI : Nonempty Y := ⟨c⟩
  let T := insert c (F.image (Function.invFun (act A a)))
  have ct : c ∈ T := Finset.mem_insert_self _ _
  have inv : Function.LeftInverse (Function.invFun (act A a)) (act A a) :=
    Function.leftInverse_invFun (elementary b a v).mono.injective
  have tx (x : Y) (h : act A a x ∈ F) : x ∈ T := Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨_,h,inv x⟩)
  obtain ⟨t,u,w,l,p,b',g,h,e,m,y⟩ := factor b a T F
  have n := ((bridge v b l).1).mono
  have r : Pulls (A.act b') := A.toNative.pulls (shift_pulls M b') (A.maps b')
  obtain ⟨f,o,i,k,q⟩ := r (g c) (F.image h) (by
    intro x s'
    obtain ⟨z,z',rfl⟩ := Finset.mem_image.mp s'
    exact n.lt_iff_lt.mp ((y z z').trans_lt ((d _ z').trans_eq (m _ ct).symm)))
  have a' (x) (z : x ∈ F) := Finset.mem_image_of_mem h z
  refine ⟨column A w ∘ f ∘ h,?_,?_,?_,?_⟩
  · intro x z a j' d
    exact ((bridge v b w).1).mono (o _ (a' _ z) _ (a' _ j')
      (n.lt_iff_lt.mp ((y x z).trans_lt (d.trans_eq (y a j').symm))))
  · intro x z
    have j := tx _ z
    have t : h (act A a x) = A.act b' (g x) := n.injective ((y _ z).trans (m _ j).symm)
    have q' := i (g x) (t ▸ a' _ z)
    exact (congrArg (column A w ∘ f) t).trans ((congrArg (column A w) q').trans (e _ j))
  · exact fun _ z => (((bridge v b w).1).mono (k _ (a' _ z))).trans_eq (e _ ct)
  intro j x z e' h'
  have row : E j (h ∘ x) (h ∘ z) := ((bridge v b l).2 _ _ _).mpr
    (e'.congr (fun _ d => (y _ (h' _ d).1).symm) (fun _ d => (y _ (h' _ d).2).symm))
  exact ((bridge v b w).2 _ _ _).mp (q _ _ _ row
    (fun _ z => ⟨a' _ (h' _ z).1,a' _ (h' _ z).2⟩))

theorem mover (t : Pointed A g) (z : X) (j : ∀ x ∈ X, x < z.val → r x = x)
    (e : z.val < r z.val) : Mover (act A a) (mark b t z) := by
  refine ⟨mono b a,fixes b a t z j,?_,fun n x y => (signed b a v n x y).mp,pulls b a v⟩
  rw [on_mark b]
  exact mark_mono b t e

theorem moverI (t : Pointed A g) (z : X) (j : ∀ x ∈ X, x < z.val → r x = x)
    (e : z.val < r z.val) : ImageMover.MoverI (act A a) (mark b t z) :=
  (elementary b a v).mover (mover b a v t z j e).fix (mover b a v t z j e).moves

end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.factor
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.pulls
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.mover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.moverI
