import LogicUnity.CrossRepo.JointPinsIntervalSupport

/-!
# Simultaneous escape and exact coordinates of all chosen replies

Every answer to the packet must leave the original hull. The chosen
image answer remains inside the common carrier, with exactly the two
endpoints added to the old support.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
open PairSlots ImageMover
namespace Intervals
open Slots
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ} {i n d e : ℕ}
variable {g : Ω → Ω → Ω → Ω} {t : ℕ → Ω}
local notation "s" => seed (M:=M)
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff)
local notation "K" => omitSlot M
open RealizePair (atSeed pair iterate)
local notation "Ft" => SubtleOmega.Fact
variable {A : Set (IterUlt M)} {F : ℕ → IterUlt M → IterUlt M}

variable {x y z : Segment} {m : ℕ}

namespace Native
variable (v : Copy H f)

noncomputable def packet (x : Segment) (i : ℕ) :=
  [loc v (P x.lo),loc v (P i),loc v (P x.hi),full v x (loc v (P i)),loc v (P (x.hi+1))]

theorem dominates (l : x.lo < i) (a : I) (h : a ∈ H) (u : a < s (x.hi+1)) :
    a < (full v x (loc v (P i))).val := by
  rw [(represents v).carry]
  apply v.above_old a h u
  rw [←moves x]
  exact Slots.strict _ (inc l)

theorem escapes (l : x.lo < i) {U V : List (Set.range f)}
    (a : Answer (BelowR Ft (loc v (P (x.hi+1)))) (packet v x i) 2 U V) :
    ∀ y ∈ V, y.val ∉ H := by
  intro y hy w
  have h : y.val < s (x.hi+1) := by
    rw [←at_seed v]
    exact (a.2.2.1 y hy).2 (loc v (P (x.hi+1))) (by simp [packet])
  exact (dominates v l _ w h).not_gt
    ((a.2.2.1 y hy).1 (full v x (loc v (P i))) (by simp [packet]))

theorem answer (l : x.lo < i) (r : i < x.hi)
    {U : List (Set.range f)} (h : ReqAt (packet v x i) 2 U) :
    Ft (packet v x i) 2 ∧
    Answer (BelowR Ft (loc v (P (x.hi+1)))) (packet v x i) 2 U (U.map (full v x)) ∧
    Ft (fList (packet v x i) U (U.map (full v x)) 2) (2 + U.length) ∧
    ∀ a ∈ U, (full v x a).val ∉ H ∧ slots (full v x a).val =
      Insert.insert x.lo (Insert.insert x.hi (slots a.val)) := by
  obtain ⟨u,t⟩ := (represents v).pair l r
  obtain ⟨a,g⟩ := t U h
  refine ⟨u,a,g,fun b m => ⟨escapes v l a _ (List.mem_map_of_mem m),?_⟩⟩
  have y := h.2.2 b m
  apply support v l b
  · rw [←at_seed v]
    exact (y.1 (loc v (P i)) (by simp [packet])).le
  rw [←at_seed v]
  exact y.2 (loc v (P x.hi)) (by simp [packet])

end Native

theorem joint_domain {B : Set I} {κ : Cardinal.{u}} (l : ℵ₀ ≤ κ)
    (b : #B ≤ κ) (m : κ ≤ #Ω) :
    ∃ (H : Set I) (f : H → I) (v : Copy H f), B ⊆ H ∧ H ⊆ Set.range f ∧ #(Set.range f) ≤ κ ∧
      Tower H (Set.range f) v.action ∧ Products.Measured (Set.range f) v.action ∧
      Represents (Native.loc v) (Native.full v) ∧
      ∀ n, (∃ G, Extension n (Native.first v) (Native.second v) G) ↔ n ≤ 3 := by
  obtain ⟨H,h,g,f,v⟩ := copy l b m
  exact ⟨H,f,v,h,v.cover,mk_range_le.trans g,v.tower,Products.measured v,
    Native.represents v,fun _ => Native.exact_length v⟩

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Native.dominates
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Native.escapes
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Native.answer
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.joint_domain
