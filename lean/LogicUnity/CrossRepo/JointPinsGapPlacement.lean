import LogicUnity.CrossRepo.JointPinsGapCofinality

/-!
# One answer for the whole tested part of the missing interval

Even the lower bound on the new images can be prescribed in advance.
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

theorem place_gap {F : Set I} (b : #F ≤ #Ω) {t : I} (l : t < s 3) :
    ∃ r : I → I, (∀ x, r (k x) = k (j x)) ∧ DiagramOn F r ∧
      (∀ x < s 0, r x = x) ∧ r (s 0) = s 2 ∧ r (s 2) = s 3 ∧
      s 2 < r (s 1) ∧ t < r (s 1) ∧ r (s 1) < s 3 ∧
      SubtleOmega.Fact [s 2,r (s 1),s 3] 1 ∧
      ∀ x ∈ F, s 1 ≤ x → x < s 2 → r (s 1) ≤ r x ∧ r x < s 3 := by
  obtain ⟨f,u,_⟩ := unaryAt_cofinal_below_nextSeed M 2 l
  let a := unaryAt M 0 f
  have al : a < s 1 := unaryAt_lt_nextSeed M 0 f
  let G := insert a (insert (s 0) (insert (s 1) (insert (s 2) F)))
  have z : s 0 ∈ G := by simp [G]
  have o : s 1 ∈ G := by simp [G]
  have w : s 2 ∈ G := by simp [G]
  have i : F ⊆ G := by intro p v; simp [G,v]
  have bg : #G ≤ #Ω := small_insert (small_insert (small_insert (small_insert b _) _) _) _
  obtain ⟨r,e,h⟩ := large_second_application bg
  have fix (x) (hx : x < s 0) : r x = x := by
    have v := (skip_mover M).fix x (hx.trans (seed_strictMono M (by decide : 0 < 1)))
    simpa only [v,(up_mover M).fix x hx] using e x
  have iz : j (s 0) = s 1 := shift_seed M _ succ_strict 0
  have io : j (s 1) = s 2 := shift_seed M _ succ_strict 1
  have rz : r (s 0) = s 2 := by simpa only [k_seed0,iz,k_seed_succ M 0] using e (s 0)
  have rw' : r (s 2) = s 3 := by simpa only [k_seed_succ M 0,io,k_seed_succ M 1] using e (s 1)
  have p : t < r a := by
    have v := e a
    rw [(skip_mover M).fix _ al] at v
    rw [v]
    exact u.trans_eq ((congrArg k (shift_unaryAt M _ succ_strict 0 f)).trans
      (shift_unaryAt M _ skipSecond_strict 1 f)).symm
  refine ⟨r,e,h.restrict i,fix,rz,rw',rz.symm.trans_lt
    ((h.order z o).mp (seed_strictMono M (by decide : 0 < 1))),
    p.trans ((h.order (Set.mem_insert _ _) o).mp al),
    ((h.order o w).mp (seed_strictMono M (by decide : 1 < 2))).trans_eq rw',?_,?_⟩
  · have c : SubtleOmega.Fact [s 0,s 1,s 2] 1 :=
      seed_fact (M:=M) (L:=[0,1,2]) (by decide) (by decide) (by decide)
    have v := (h.facts [s 0,s 1,s 2] 1 (by simp [z,o,w])).mp c
    simpa only [List.map_cons,List.map_nil,rz,rw'] using v
  intro x hx y d
  exact ⟨le_of_not_gt (fun n => y.not_gt ((h.order (i hx) o).mpr n)),
    ((h.order (i hx) w).mp d).trans_eq rw'⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.place_gap
