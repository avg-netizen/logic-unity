import LogicUnity.CrossRepo.JointPinsCardinalBaseMerge

/-!
# Pullback for every increasing relabelling of the ground hull

A finite family of parameters and an arbitrary finite family below
their images fit into a common diagram. On that diagram the
relabelling factors as a genuine slot shift between two increasing
charts. The pullback theorem for that shift gives an actual reply.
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

variable {i j n : ℕ} {r h : Ω → Ω}

variable (v : Checks M d H D R)

local notation "Y" => arena H D
variable (a : Map D r)


include v a

theorem factor (T F : Finset Y) :
    ∃ t u, ∃ w : Good D t, ∃ l : Good D u, ∃ p : ℕ → ℕ, ∃ b : StrictMono p,
      ∃ g h : Y → H,
        (∀ x ∈ T, readAt w (g x) = x) ∧
        (∀ x ∈ T, readAt l (v.act b (g x)) = relabel H a x) ∧
        ∀ x ∈ F, readAt l (h x) = x := by
  obtain ⟨t,w,g,e⟩ := together v T
  obtain ⟨u,k,h,m⟩ := together v F
  obtain ⟨z,l,p,q,b,r,_,_,j,d⟩ := merge v (a.good w) k (T.sup (span ∘ g)) (F.sup (span ∘ h))
  refine ⟨t,z,w,l,p,b,g,v.act r ∘ h,e,fun x t => ?_,fun x m' => ?_⟩
  · exact (j _ (Finset.le_sup (f:=span ∘ g) t)).trans ((act v a w _).symm.trans
      (congrArg (relabel H a) (e _ t)))
  exact (d _ (Finset.le_sup (f:=span ∘ h) m')).trans (m _ m')

theorem pulls : Pulls (relabel H a) := by
  classical
  intro c F d
  haveI : Nonempty Y := ⟨c⟩
  let T := insert c (F.image (Function.invFun (relabel H a)))
  have ct : c ∈ T := Finset.mem_insert_self _ _
  have inv : Function.LeftInverse (Function.invFun (relabel H a)) (relabel H a) :=
    Function.leftInverse_invFun (elementary v a).mono.injective
  have tx (x : Y) (h : relabel H a x ∈ F) : x ∈ T := Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨_,h,inv x⟩)
  obtain ⟨t,u,w,l,p,b,g,h,e,m,y⟩ := factor v a T F
  have n := (readAt_elementary l v).mono
  have r : Pulls (v.act b) := v.toNative.pulls (shift_pulls M b) (v.maps b)
  obtain ⟨f,o,i,k,q⟩ := r (g c) (F.image h) (by
    intro x s'
    obtain ⟨z,z',rfl⟩ := Finset.mem_image.mp s'
    exact n.lt_iff_lt.mp ((y z z').trans_lt ((d _ z').trans_eq (m _ ct).symm)))
  have a' (x) (z : x ∈ F) := Finset.mem_image_of_mem h z
  refine ⟨readAt w ∘ f ∘ h,?_,?_,?_,?_⟩
  · intro x z a b d
    exact (readAt_elementary w v).mono (o _ (a' _ z) _ (a' _ b)
      (n.lt_iff_lt.mp ((y x z).trans_lt (d.trans_eq (y a b).symm))))
  · intro x z
    have j := tx _ z
    have t : h (relabel H a x) = v.act b (g x) := n.injective ((y _ z).trans (m _ j).symm)
    have q' := i (g x) (t ▸ a' _ z)
    exact (congrArg (readAt w ∘ f) t).trans ((congrArg (readAt w) q').trans (e _ j))
  · exact fun _ z => ((readAt_elementary w v).mono (k _ (a' _ z))).trans_eq (e _ ct)
  intro j x z e' h'
  have row : E j (h ∘ x) (h ∘ z) := (readAt_signs l v _ _ _).mpr
    (e'.congr (fun _ d => (y _ (h' _ d).1).symm) (fun _ d => (y _ (h' _ d).2).symm))
  exact (readAt_signs w v _ _ _).mp (q _ _ _ row
    (fun _ z => ⟨a' _ (h' _ z).1,a' _ (h' _ z).2⟩))

theorem mover {z : Ω} (m : z ∈ D) (h : ∀ x ∈ D, x < z → r x = x) (e : z < r z) :
    Mover (relabel H a) ⟨z,seed_subset v m⟩ :=
  ⟨(elementary v a).mono,fixes v a m h,e.trans_eq (on_seed v a _ m).symm,
    fun n x y => (signs v a n x y).mp,pulls v a⟩

theorem moverI {z : Ω} (m : z ∈ D) (h : ∀ x ∈ D, x < z → r x = x) (e : z < r z) :
    ImageMover.MoverI (relabel H a) ⟨z,seed_subset v m⟩ :=
  (elementary v a).mover (mover v a m h e).fix (mover v a m h e).moves

end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.factor
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.pulls
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.mover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.moverI
