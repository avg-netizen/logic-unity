import LogicUnity.CrossRepo.JointPinsApplicationTrace

/-!
# The whole completion experiment on the closed domain

The same map gives every reply. In particular the intermediate point
used in the triple is the fourth entry of the list of length five.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {p : ℕ → ℕ}
open ImageMover
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ}
local notation "s" => seed (M:=M)
open RealizePair
variable {f : H → IterUlt M}
variable {A : Set (IterUlt M)} {R : IterUlt M → IterUlt M}
local notation "j" => up M
local notation "k" => kShift M
local notation "Iffact" => SubtleOmega.Fact

theorem req_map {X : Type u} {Y : Type v} [LinearOrder X] [LinearOrder Y]
    {g : X → Y} (m : StrictMono g) (L U : List X) (n : ℕ) :
    ReqAt (L.map g) n (U.map g) ↔ ReqAt L n U := by
  have t : Keeps (L ++ U) g := fun _ _ _ _ => m.lt_iff_lt.symm
  exact t.reqAt (fun _ => List.mem_append_left _) (fun _ => List.mem_append_right _) n

def Replies (A : Set I) (R : I → I) : Prop :=
  Iffact (packet R) 2 ∧ ∀ U : List I, (∀ x ∈ U, x ∈ A) → ReqAt (packet R) 2 U →
    Answer (BelowR Iffact (s 3)) (packet R) 2 U (U.map R) ∧
      Iffact (fList (packet R) U (U.map R) 2) (2 + U.length)

namespace Inside
variable (v : Inside p H f) (w : Spacing p)
    (a : ∀ x, R (f x) = f (v.toSeedHull.act (third_mono p) x))
include v w a

theorem replies : Replies (Set.range f) R := by
  classical
  haveI : Nonempty H := ⟨v.point 0⟩
  let P := shift M p w.mono
  let Q := shift M _ (third_mono p)
  let rH := v.toSeedHull.act (third_mono p)
  let z (i) := v.point (p i)
  let L := [z 0,z 1,z 2,rH (z 1),z 3]
  have zf (i) : f (z i) = s i := v.at_seed i
  have zp (i) : (z i).val = atSeed P i := (shift_seed M _ w.mono i).symm
  have lu : L.map Subtype.val = pair P Q := by
    simp only [L,List.map_cons,List.map_nil,pair,
      show (rH (z 1)).val = Q (z 1).val from rfl,zp]
  have lf : L.map f = packet R := by
    have e : f (rH (z 1)) = R (f (z 1)) := (a _).symm
    simp only [L,List.map_cons,List.map_nil,packet,e,zf]
  have big := (iterate M).realize w.canonical
  constructor
  · rw [←lf,v.elementary.facts,←v.incl.facts,lu]
    exact big.pair_fact
  intro U sub req
  let V := U.map (Function.invFun f)
  have e : V.map f = U := by
    rw [show V = U.map (Function.invFun f) from rfl,List.map_map]
    exact (List.map_congr_left (g:=id) fun x hx => Function.invFun_eq (sub x hx)).trans
      (List.map_id _)
  have len : V.length = U.length := List.length_map _
  have req0 : ReqAt L 2 V := (req_map v.elementary.mono L V _).mp (by rwa [lf,e])
  have req1 : ReqAt (pair P Q) 2 (V.map Subtype.val) := by
    rw [←lu]
    exact (req_map v.incl.mono _ _ _).mpr req0
  obtain ⟨b,c,_⟩ := big.answers req1
  have a0 := v.incl.complete (z 3) L V (V.map rH) 2
  have a1 := v.elementary.complete (z 3) L V (V.map rH) 2
  have low : (V.map rH).map Subtype.val = (V.map Subtype.val).map Q := by
    simp only [List.map_map]
    rfl
  have hi : (V.map rH).map f = U.map R := by
    calc
      _ = (V.map f).map R := by
        simp only [List.map_map]
        exact List.map_congr_left (fun x _ => (a x).symm)
      _ = _ := by rw [e]
  rw [lu,zp,low] at a0
  rw [lf,zf,hi,e,len] at a1
  rw [List.length_map] at c
  simp only [len] at a0 c
  exact a1.mpr (a0.mp ⟨b,c⟩)

end Inside


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.req_map
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.replies
