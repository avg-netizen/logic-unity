import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitPaste

/-!
# The first three points at the limit descend together
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y w : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
local notation "W" => crestTowerSup reg

theorem three_free (e : d ⋖ a) (j : a ⋖ b) (v : Fact [x,y,z] 1)
    (hi : ∀ t ∈ G, d ≤ t ∧ t ≤ b) :
    ∃ g, PosCopy d G g ∧ g b = z ∧ (∀ t ∈ G, g t = x ∨ g t = y ∨ g t = z) := by
  let g (t : Ω) := if t = d then x else if t = a then y else z
  have gd : g d = x := by simp [g]
  have ga : g a = y := by simp [g,e.1.ne']
  have gb : g b = z := by simp [g,j.1.ne',(e.1.trans j.1).ne']
  have cases' (t) (i : t ∈ G) : t = d ∨ t = a ∨ t = b := by
    rcases (hi t i).1.eq_or_lt with eq|dt
    · exact .inl eq.symm
    rcases (le_of_not_gt (fun w => e.2 dt w) : a ≤ t).eq_or_lt with eq|at'
    · exact .inr (.inl eq.symm)
    exact .inr (.inr ((hi _ i).2.eq_of_not_lt (fun u => j.2 at' u)))
  obtain ⟨xy,yd⟩ := triple_shape v
  have mono (t) (i : t ∈ G) (z) (q : z ∈ G) (l : t < z) : g t < g z := by
    rcases cases' _ i with q'|q'|q' <;> rcases cases' _ q with l'|l'|l' <;>
      rw [q',l'] at l ⊢ <;> simp only [gd,ga,gb]
    all_goals
      first
      | exact xy
      | exact yd
      | exact xy.trans yd
      | exact (l.false).elim
      | exact (e.1.not_gt l).elim
      | exact (j.1.not_gt l).elim
      | exact ((e.1.trans j.1).not_gt l).elim
  have rng (t) (i : t ∈ G) : g t = x ∨ g t = y ∨ g t = z := by
    rcases cases' _ i with q|q|q <;> rw [q] <;> simp [gd,ga,gb]
  refine ⟨g,⟨mono,fun _ i l => (l.not_ge (hi _ i).1).elim,?_⟩,gb,rng⟩
  intro zs l sub h
  apply full_triple v _ _ _ ((shape_map_iff_of_strictMonoOn mono sub).mp (fact_shape h))
  intro t m
  obtain ⟨r,k,rfl⟩ := List.mem_map.mp m
  simpa using rng r (sub _ k)

theorem UnitLoss.tower_three (u : UnitLoss reg T r) (s : NextCut D r) :
    Reach (W r) (run reg (W r) 3) := by
  refine u.tower_reach reg s (run_ge reg _ _) ?_
  intro G hi a h
  obtain ⟨j,k⟩ := before_crestTowerSup reg h
  let c := crestTower reg r (j+1)
  have ac : a < c := k.trans (crestTower_strictMono reg _ (Nat.lt_succ_self j))
  have c2 : run reg c 2 < W r := by
    apply (run_lt_crest reg c 2).trans
    rw [show crest reg c = crestTower reg r (j+1+1) from (crestTower_succ reg r (j+1)).symm]
    exact crestTower_lt_sup reg _ _
  obtain ⟨f,Q,_,H⟩ := three_free (run_cov reg (W r) 0) (run_cov reg (W r) 1)
    (crestIter_block reg u s j).triple (G:=G) (fun z i =>
      ⟨(hi z i).1,le_of_not_gt fun h' => (run_cov reg _ 2).2 h' (hi z i).2⟩)
  refine ⟨f,Q,?_⟩
  intro z i
  have A : c < run reg c 1 := (run_cov reg c 0).1
  have B := (run_cov reg c 1).1
  rcases H z i with e|e|e <;> rw [e]
  exacts [⟨ac,A.trans (B.trans c2)⟩,⟨ac.trans A,B.trans c2⟩,⟨(ac.trans A).trans B,c2⟩]

theorem UnitLoss.tower_no_loss_two (u : UnitLoss reg T r) (s : NextCut D r) :
    ¬UnitLoss reg T (run reg (W r) 2) := by
  intro v
  apply v
  have a : T ≤ W r := le_of_not_gt fun h =>
    (cov_step reg D).2 (s.lt.trans (crestTower_lt_sup reg r 0)) h
  rw [← run_step_eq]
  exact (u.tower_three reg s).2.mono a (run_ge reg _ _) le_rfl

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.three_free
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.tower_three
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.tower_no_loss_two
