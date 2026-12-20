import LogicUnity.CrossRepo.JointPinsCardinalBaseCalibration

/-!
# The first point moved by a relabelling of the ground hull

Each comparison needed here uses two finite parts of increasing
charts. After merging the two parts, agreement below a label follows
from the slot characterization of the cut at an actual seed.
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


include v

theorem merge (w : Good D t) (l : Good D u) (i j : ℕ) :
    ∃ z, ∃ b : Good D z, ∃ p q : ℕ → ℕ, ∃ m : StrictMono p, ∃ n : StrictMono q,
      (∀ k < i, z (p k) = t k) ∧ (∀ k < j, z (q k) = u k) ∧
      (∀ x : H, span x ≤ i → readAt b (v.act m x) = readAt w x) ∧
      ∀ x : H, span x ≤ j → readAt b (v.act n x) = readAt l x := by
  classical
  obtain ⟨z,b,e⟩ := covers v.large (band t i ∪ band u j)
    fun _ h => (Finset.mem_union.mp h).elim (band_mem w _) (band_mem l _)
  obtain ⟨p,m,f⟩ := subindex (n:=i) w.1 b.1
    fun _ h => e _ (Finset.mem_union_left _ (band_at _ h))
  obtain ⟨q,n,g⟩ := subindex (n:=j) l.1 b.1
    fun _ h => e _ (Finset.mem_union_right _ (band_at _ h))
  exact ⟨z,b,p,q,m,n,f,g,fun x h => Subtype.ext ((v.reindex b m x).trans
    (sample_agree x fun _ k => f _ (k.trans_le h))), fun x h => Subtype.ext
    ((v.reindex b n x).trans (sample_agree x fun _ k => g _ (k.trans_le h)))⟩

theorem agree_below (w : Good D t) (l : Good D u) (e : ∀ k < i, t k = u k)
    (x : H) (d : x.val < s i) : readAt w x = readAt l x := by
  let N := max i (span x)
  obtain ⟨z,b,p,q,m,n,f,g,h,j⟩ := merge v w l N N
  have k : v.act m x = v.act n x := by
    apply Subtype.ext
    apply (RealizePair.slot_agree m n x.val).mpr
    intro a u
    have y := (RealizePair.slots_below x.val i).mp d a u
    have r : a < N := y.trans_le (le_max_left _ _)
    exact b.1.injective ((f a r).trans ((e a y).trans (g a r).symm))
  rw [←h x (le_max_right _ _),←j x (le_max_right _ _),k]

theorem marked (x : Y) {z : Ω} (b : z ∈ D) :
    ∃ t, ∃ w : Good D t, ∃ y : H, ∃ i, readAt w y = x ∧ t i = z := by
  classical
  obtain ⟨u,l,a,rfl⟩ := present x
  obtain ⟨t,w,e⟩ := covers v.large (insert z (band u (span a)))
    fun _ h => (Finset.mem_insert.mp h).elim (fun r => r.symm ▸ b) (band_mem l _)
  obtain ⟨i,m⟩ := e z (Finset.mem_insert_self _ _)
  obtain ⟨y,r⟩ := read_on v l w a (fun _ h => e _ (Finset.mem_insert_of_mem h))
  exact ⟨t,w,y,i,Subtype.ext r,m⟩

include a in
theorem fixes {z : Ω} (m : z ∈ D) (h : ∀ x ∈ D, x < z → r x = x)
    (x : Y) (l : x.val < z) : relabel H a x = x := by
  obtain ⟨t,w,y,i,rfl,rfl⟩ := marked v x m
  rw [act v a]
  refine agree_below v (a.good w) w (i:=i) (fun j e => h _ (w.2 j) (w.1 e)) y ?_
  exact (v.elementary w).mono.lt_iff_lt.mp (show sample t y < sample t (v.point i) from
    l.trans_eq (v.seed w i).symm)

end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.merge
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.agree_below
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.marked
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.fixes
