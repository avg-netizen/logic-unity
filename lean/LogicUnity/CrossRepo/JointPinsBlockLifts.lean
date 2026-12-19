import LogicUnity.CrossRepo.JointPinsInsideIterate

/-!
# Lifting every old shift by retaining positions within blocks

When consecutive widths are nondecreasing, the block lift is a
faithful action of the whole monoid of increasing slot maps.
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

namespace Blocks

def lift (p q : ℕ → ℕ) (i : ℕ) := p (q (floor p i)) + col p i

variable (h : Blocks p) (w : Spacing p)
include h

theorem offset_eq (i : ℕ) : p (floor p i) + col p i = i :=
  Nat.add_sub_of_le (h.interval i).1

theorem lift_at (q : ℕ → ℕ) (i : ℕ) : lift p q (p i) = p (q i) := by
  simp only [lift,col,h.at_base,Nat.sub_self,Nat.add_zero]

theorem lift_id : lift p id = id := funext h.offset_eq

include w

theorem lift_band (m : StrictMono q) (i : ℕ) :
    p (q (floor p i)) ≤ lift p q i ∧ lift p q i < p (q (floor p i)+1) := by
  have g := w.growth (m.le_apply (x:=floor p i))
  have a := h.interval i
  have b := h.mono (Nat.lt_succ_self (q (floor p i)))
  unfold delta at g
  unfold lift col
  omega

theorem lift_pos (m : StrictMono q) (i : ℕ) :
    floor p (lift p q i) = q (floor p i) ∧ col p (lift p q i) = col p i := by
  have b := h.lift_band w m i
  have e := h.floor_eq b.1 b.2
  exact ⟨e,by unfold col; rw [e];unfold lift col;omega⟩

theorem lift_strict (m : StrictMono q) : StrictMono (lift p q) := by
  intro i j l
  have k := h.mono.lt_iff_lt.mp ((h.interval i).1.trans_lt (l.trans (h.interval j).2))
  rcases (Nat.le_of_lt_succ k).eq_or_lt with e|e
  · have a := h.offset_eq i
    have b := h.offset_eq j
    rw [e] at a
    unfold lift
    rw [e]
    omega
  have t := h.mono.monotone (Nat.succ_le_of_lt (m e))
  exact (h.lift_band w m i).2.trans_le (t.trans (h.lift_band w m j).1)

theorem lift_fill (m : StrictMono q) (u : Ω → Ω) (t : ℕ → Ω) :
    fill p u t ∘ lift p q = fill p u (t ∘ q) := by
  funext i
  obtain ⟨a,b⟩ := h.lift_pos w m i
  simp only [Function.comp_apply,fill,a,b]

theorem lift_comp (m : StrictMono q) (r : ℕ → ℕ) : lift p (r ∘ q) = lift p r ∘ lift p q := by
  funext i
  have t := h.lift_pos w m i
  change p (r (q (floor p i))) + col p i = p (r (floor p (lift p q i))) + col p (lift p q i)
  rw [t.1,t.2]

theorem lift_first : lift p (fun i => i+1) = RealizePair.first p := by
  funext i
  have e := h.lift_col w i
  have d := h.offset_eq (RealizePair.first p i)
  rw [e.1,e.2] at d
  exact d

end Blocks

namespace Inside
variable (v : Inside p H f) (w : Spacing p)
include v w

theorem lift_eq (m : StrictMono q) (x : H) :
    f (v.toSeedHull.act (v.blocks.lift_strict w m) x) = shift M q m (f x) :=
  v.natural _ m (v.blocks.lift_fill w m) x

theorem shift_stable (m : StrictMono q) :
    Set.MapsTo (shift M q m) (Set.range f) (Set.range f) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,v.lift_eq w m x⟩

end Inside


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.lift_band
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.lift_strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.lift_comp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Blocks.lift_first
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.lift_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.shift_stable
