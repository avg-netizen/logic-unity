import LogicUnity.CrossRepo.JointPinsLargeApplication

/-!
# Exactly when the first missing point defeats the equation

Here order and the equation are tested only on F. If the first omitted
seed is the only point of F outside the range, a successful test can be
realized with the equation holding everywhere.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
local notation "k" => kShift M
local notation "j" => up M

def GapTest (F : Set I) : Prop :=
  ∃ r : I → I, StrictMonoOn r F ∧ ∀ x, k x ∈ F → r (k x) = k (j x)

def RoomBelow (F : Set I) := ∃ b < s 1, ∀ x ∈ F, x < s 1 → x < b

variable {F : Set (IterUlt M)}

theorem DiagramOn.test {r : I → I} (h : DiagramOn F r)
    (e : ∀ x, r (k x) = k (j x)) : GapTest F :=
  ⟨r,fun _ a _ b => (h.order a b).mp,fun x _ => e x⟩

theorem gap_small (a : #F ≤ #Ω) : GapTest F := by
  obtain ⟨_,e,h⟩ := large_second_application a
  exact h.test e

theorem gap_bound (h : GapTest F) (a : s 1 ∈ F) (b : s 2 ∈ F) : RoomBelow F := by
  obtain ⟨r,m,e⟩ := h
  have v := skip_mover M
  have t := e (s 1) (by rwa [k_seed_succ M 0])
  have u : j (s 1) = s 2 := shift_seed M _ succ_strict 1
  rw [k_seed_succ M 0,u,k_seed_succ M 1] at t
  have y := (m a b (seed_strictMono M (by decide : 1 < 2))).trans_eq t
  obtain ⟨f,l,_⟩ := unaryAt_cofinal_below_nextSeed M 2 y
  have w : k (j (unaryAt M 0 f)) = unaryAt M 2 f :=
    (congrArg k (shift_unaryAt M _ succ_strict 0 f)).trans
      (shift_unaryAt M _ skipSecond_strict 1 f)
  refine ⟨unaryAt M 0 f,unaryAt_lt_nextSeed M 0 f,?_⟩
  intro x p l'
  have i := v.fix x l'
  have q := e x (i.symm ▸ p)
  rw [i] at q
  exact up_strict.lt_iff_lt.mp (v.mono.lt_iff_lt.mp
    ((q.symm.trans_lt ((m p a l').trans l)).trans_eq w.symm))

theorem first_missing (M : NormalMeasure Ω) :
    seed (M:=M) 1 ∉ Set.range (kShift M) := by
  rintro ⟨x,h⟩
  have m := skip_mover M
  rcases lt_or_ge x (seed (M:=M) 1) with l|l
  · exact l.ne ((m.fix x l).symm.trans h)
  exact (m.moves.trans_le (m.mono.monotone l)).ne h.symm

theorem retract_one_gap (sub : F ⊆ insert (s 1) (Set.range k))
    (h : s 1 ∈ F → s 2 ∈ F → RoomBelow F) :
    ∃ g : I → I, Function.LeftInverse g k ∧ StrictMonoOn g F := by
  classical
  haveI : Nonempty I := ⟨s 0⟩
  have v := skip_mover M
  obtain ⟨b,le,lo,hi⟩ : ∃ b ≤ s 1, (∀ x ∈ F, x < s 1 → x < b) ∧
      (s 1 ∈ F → s 2 ∈ F → b < s 1) := by
    by_cases d : s 1 ∈ F ∧ s 2 ∈ F
    · obtain ⟨b,l,w⟩ := h d.1 d.2
      exact ⟨b,l.le,w,fun _ _ => l⟩
    exact ⟨s 1,le_rfl,fun _ _ e => e,fun u w => (d ⟨u,w⟩).elim⟩
  let g (x : I) := if x = s 1 then b else Function.invFun k x
  have back : Function.LeftInverse g k := by
    intro x
    have n : k x ≠ s 1 := fun e => first_missing M ⟨x,e⟩
    exact (if_neg n).trans (Function.leftInverse_invFun v.mono.injective x)
  have atGap : g (s 1) = b := if_pos rfl
  refine ⟨g,back,?_⟩
  intro x hx y hy l
  rcases Set.mem_insert_iff.mp (sub hx) with rfl|⟨p,rfl⟩ <;>
    rcases Set.mem_insert_iff.mp (sub hy) with rfl|⟨q,rfl⟩
  · exact (lt_irrefl _ l).elim
  · rw [atGap,back q]
    rcases lt_trichotomy q (s 1) with e|rfl|e
    · exact ((l.trans_eq (v.fix q e)).not_ge e.le).elim
    · rw [k_seed_succ M 0] at hy
      exact hi hx hy
    exact le.trans_lt e
  · rw [back p,atGap]
    have t := lo _ hx l
    exact (v.mono.le_apply).trans_lt t
  · rw [back p,back q]
    exact v.mono.lt_iff_lt.mp l

theorem gap_iff (sub : F ⊆ insert (s 1) (Set.range k)) :
    GapTest F ↔ (s 1 ∈ F → s 2 ∈ F → RoomBelow F) := by
  refine ⟨gap_bound,fun h => ?_⟩
  obtain ⟨g,t,w⟩ := retract_one_gap sub h
  refine ⟨k ∘ j ∘ g,fun _ x _ y i => (skip_mover M).mono (up_strict (w x y i)),?_⟩
  intro x _
  simp only [Function.comp_apply,t x]


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.gap_small
#print axioms LogicUnity.CrossRepo.JointPinsRoom.gap_bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.first_missing
#print axioms LogicUnity.CrossRepo.JointPinsRoom.retract_one_gap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.gap_iff
