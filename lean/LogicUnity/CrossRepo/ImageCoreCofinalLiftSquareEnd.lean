import LogicUnity.CrossRepo.ImageCoreCofinalLiftEarliestSquare

/-!
# The exact end of the first width-one head

A positive copy of the annotated pair through its second successor
would give an earlier width-one head. This identifies the exact
reach endpoint of the least head, and shows that the pivot at
distance two is its only width-one target. Such heads occur
arbitrarily late below D with any prescribed lower terminal tests.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω}


open ImageCoreReachMaxAndMinimalScreen
variable {reg : Reg Ω}

namespace FirstWidth
variable (k : FirstWidth reg d x)
include k

theorem bound (dx : d < x) (w : Width reg 1 x y) (u : Reach x p) :
    p ≤ run reg y 2 := by
  by_contra! v
  let H := runs reg {y} 2
  let A := insert d (insert x H)
  have id : d ∈ A := Finset.mem_insert_self _ _
  have ix : x ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have sub : H ⊆ A := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have xy := w.lt.trans_le (run_ge reg y 2)
  have m (z) (j : z ∈ A) : z < p := by
    rcases Finset.mem_insert.mp j with e|e
    · exact e.trans_lt (dx.trans (xy.trans v))
    rcases Finset.mem_insert.mp e with f|f
    · exact f.trans_lt (xy.trans v)
    obtain ⟨q,i,h,l,rfl⟩ := mem_runs.mp f
    rw [Finset.mem_singleton.mp i]
    exact ((run_strict reg _).monotone l).trans_lt v
  obtain ⟨g,h,l⟩ := u.2 A m
  have w' := w.map h ix (fun _ j => sub (runs_mem reg (Finset.mem_singleton_self _) j))
  exact k.least _ ((h.2.1 _ id dx).symm.trans_le (h.1 _ id _ ix dx).le) (l _ ix) _ w'

theorem reach_iff (s : Stopped d) (v : Reach d x) (o : ¬Contact d) (xp : x ≤ p) :
    Reach x p ↔ p ≤ run reg x 4 := by
  have u := k.square_width s v o
  have dx := (k.pinned s v).lt
  have eq : run reg (run reg x 2) 2 = run reg x 4 := run_plus reg x 2 2
  exact ⟨fun h => (k.bound dx u h).trans_eq eq,
    fun h => u.cover.trim xp (h.trans_eq eq.symm)⟩

theorem only (s : Stopped d) (v : Reach d x) (o : ¬Contact d) (w : Width reg 1 x y) :
    y = run reg x 2 := by
  have l := (k.reach_iff s v o (w.lt.le.trans (run_ge reg _ _))).mp w.cover
  rw [show run reg x 4 = run reg (run reg x 2) 2 from (run_plus reg _ 2 2).symm] at l
  exact (le_of_not_gt (fun h => l.not_gt (run_lt reg h _))).antisymm
    (le_of_not_gt fun h => (run_cov reg _ 1).2 w.gap h)

theorem cap (s : Stopped d) (v : Reach d x) (o : ¬Contact d) : Cap reg 1 x := by
  intro y w
  exact w.gap.ne (k.only s v o (w.mono (by decide))).symm

end FirstWidth

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem square_supply (low : ∀ z ∈ F, z ≤ b) (bd : b < D) :
    ∃ r x, b < r ∧ Stopped r ∧ ¬Contact r ∧ r < x ∧
      FirstWidth reg r x ∧ Width reg 1 x (run reg x 2) ∧
      Reach r (run reg x 4) ∧ reachMax reg x = run reg x 4 ∧
      (∀ i ≤ 4, Inside F b D (run reg x i)) ∧
      Fact [x,run reg x 1,run reg x 2,run reg x 3,run reg x 4] 2 := by
  obtain ⟨r,x,l,s,k,j,m,u,h,p⟩ := first_in_component reg
    (fun x => ∃ y, Width reg 1 x y) (fun _ _ t => ⟨_,t 1⟩) low bd
  have t : FirstWidth reg r x := ⟨m.1,h,fun _ a b y w => p _ a b ⟨y,w⟩⟩
  have rx := (t.pinned s m).lt
  have reach := (t.reach_iff s m k (run_ge reg x 4)).mpr le_rfl
  have e : reachMax reg x = run reg x 4 :=
    ((t.reach_iff s m k (le_reachMax reg u)).mp (reach_reachMax reg u)).antisymm
      (reach_le_reachMax reg u reach)
  refine ⟨r,x,l,s,k,rx,t,t.square_width s m k,m.trans reach,e,?_,t.completion s m k⟩
  intro i w
  have a := rx.le.trans (run_ge reg x i)
  have y := ((run_strict reg x).monotone w).trans_eq e.symm
  refine ⟨l.trans_le a,y.trans_lt (reachMax_lt_D reg u),?_⟩
  intro zs q f
  rw [low_type s (fun _ j => (low _ j).trans_lt l) (m.trans (reach_reachMax reg u)) a y]
  exact j _ _ f


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstWidth.reach_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstWidth.only
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstWidth.cap
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.square_supply

