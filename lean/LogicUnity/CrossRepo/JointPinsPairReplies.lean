import LogicUnity.CrossRepo.JointPinsPairGraph

/-!
# Completion at every translated packet, with the same signed family
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
namespace PairSlots
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ} {i n a b : ℕ}
variable {g : Ω → Ω → Ω → Ω} {t : ℕ → Ω}
local notation "s" => seed (M:=M)
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff)
local notation "K" => omitSlot M
open RealizePair (atSeed pair iterate)
local notation "Ft" => SubtleOmega.Fact


def packetAt (n : ℕ) (F : I → I) := [s n,s (n+1),s (n+2),F (s (n+1)),s (n+3)]

def RepliesAt (A : Set I) (n : ℕ) (F : I → I) : Prop :=
  Ft (packetAt n F) 2 ∧ ∀ U : List I, (∀ x ∈ U, x ∈ A) → ReqAt (packetAt n F) 2 U →
    Answer (BelowR Ft (s (n+3))) (packetAt n F) 2 U (U.map F) ∧
      Ft (fList (packetAt n F) U (U.map F) 2) (2 + U.length)

namespace Copy
variable (v : Copy H f)

theorem replies (n : ℕ) : RepliesAt (Set.range f) n (v.action n) := by
  classical
  haveI : Nonempty H := ⟨v.point 0⟩
  let p := shift M _ (plan n).mono
  let Q := shift M _ (strict n)
  let z (i) := v.point (P (n+i))
  let L := [z 0,z 1,z 2,v.actR n (z 1),z 3]
  have zf (i) : f (z i) = s (n+i) := v.seed_at _
  have zp (i) : (z i).val = atSeed p i := (shift_seed M _ (plan n).mono i).symm
  have lu : L.map Subtype.val = pair p Q := by
    simp only [L,List.map_cons,List.map_nil,pair,
      show (v.actR n (z 1)).val = Q (z 1).val from rfl,zp]
  have lf : L.map f = packetAt n (v.action n) := by
    simp only [L,List.map_cons,List.map_nil,packetAt,←v.carry,zf,Nat.add_zero]
  have big := (iterate M).realize (plan n)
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
  have req1 : ReqAt (pair p Q) 2 (V.map Subtype.val) := by
    rw [←lu]
    exact (req_map v.incl.mono _ _ _).mpr req0
  obtain ⟨b,c,_⟩ := big.answers req1
  have a0 := v.incl.complete (z 3) L V (V.map (v.actR n)) 2
  have a1 := v.elementary.complete (z 3) L V (V.map (v.actR n)) 2
  have low : (V.map (v.actR n)).map Subtype.val = (V.map Subtype.val).map Q := by
    simp only [List.map_map]
    rfl
  have hi : (V.map (v.actR n)).map f = U.map (v.action n) := by
    calc
      _ = (V.map f).map (v.action n) := by
        simp only [List.map_map]
        exact List.map_congr_left (fun x _ => (v.carry n x).symm)
      _ = _ := by rw [e]
  rw [lu,zp,low] at a0
  rw [lf,zf,hi,e,len] at a1
  rw [List.length_map] at c
  simp only [len] at a0 c
  exact a1.mpr (a0.mp ⟨b,c⟩)

theorem high_old (n : ℕ) {x : I} (h : x ∈ H) (l : x < s (n+3)) :
    x < v.action n (s (n+1)) := by
  rw [v.new]
  exact v.above_old x h l (gap n).1

theorem application : ApplicationDomain H (Set.range f) (v.action 0) := by
  refine ⟨⟨fun n => ⟨_,v.seed_at n⟩,fun h => v.shifts h,v.original,
    v.stable _,v.diagram _⟩,v.toSeedHull,v.cover,fun _ h => v.high_old 0 h,?_,v.replies 0⟩
  intro x h y b
  rw [←old_zero M,←old_one M]
  exact v.graph 0 h b

theorem no_global (n : ℕ) : ¬ StrictMono (v.action n) := by
  induction n with
  | zero => exact v.application.no_global
  | succ n ih =>
    intro a
    apply ih
    intro x y h
    have g := a (omit_strict M 0 h)
    rw [(v.global _).early (Nat.zero_le n),(v.global _).early (Nat.zero_le n)] at g
    exact (omit_strict M _).lt_iff_lt.mp g

end Copy


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.replies
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.high_old
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.application
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.no_global
