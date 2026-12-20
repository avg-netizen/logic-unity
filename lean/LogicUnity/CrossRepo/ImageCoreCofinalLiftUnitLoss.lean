import LogicUnity.CrossRepo.ImageCoreCofinalLiftFirstTerminal

/-!
# The exact support of positive least tops

A point occurs as the maximum of a least positive placement
exactly when the next one-point interval cannot be compressed
there. These points persist through every finite successor
and are cofinal in the next positive stage.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}

open Filter
variable {U : Ultrafilter (Ω → Ω)}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "R" => reachRoot reg

def UnitLoss (a r : Ω) := ¬Local a r (stepUp reg r)

theorem unit_loss_iff : UnitLoss reg a r ↔ ∃ F, LeastTopPosParam a F (stepUp reg r) := by
  constructor
  · intro v
    unfold UnitLoss Local at v
    push Not at v
    obtain ⟨F,h,k⟩ := v
    refine ⟨F,⟨id,posCopy_id _ _,h⟩,?_⟩
    rintro b ⟨f,m,t⟩
    obtain ⟨x,i,j⟩ := k f m
    exact le_of_not_gt fun e => (cov_step reg _).2 (j.trans_lt (t _ i)) e
  rintro ⟨F,⟨f,m,t⟩,k⟩ u
  have s (x) (i : x ∈ F) := Finset.mem_image_of_mem f i
  have w (y) (i : y ∈ F.image f) : y < stepUp reg r := by
    obtain ⟨x,j,rfl⟩ := Finset.mem_image.mp i
    exact t _ j
  obtain ⟨g,j,z⟩ := u _ w
  exact (cov_step reg _).1.not_ge (k r ⟨_,posCopy_comp le_rfl m s j,fun _ i => z _ (s _ i)⟩)

theorem UnitLoss.step (v : UnitLoss reg a r) : UnitLoss reg a (stepUp reg r) := by
  intro k
  apply v
  intro F low
  have s : F ⊆ insert (stepUp reg r) F := Finset.subset_insert ..
  have i := Finset.mem_insert_self (stepUp reg r) F
  obtain ⟨f,m,t⟩ := k (insert (stepUp reg r) F) (fun _ j =>
    (Finset.mem_insert.mp j).elim (fun u => u.trans_lt (cov_step reg _).1)
      (fun e => (low _ e).trans (cov_step reg _).1))
  have b : f (stepUp reg r) ≤ r := le_of_not_gt fun l => (cov_step reg r).2 l (t _ i)
  exact ⟨_,posCopy_mono_subset m s,fun _ j => (m.1 _ (s j) _ i (low _ j)).trans_le b⟩

theorem UnitLoss.steps (v : UnitLoss reg a r) (n : ℕ) : UnitLoss reg a (run reg r n) := by
  induction n with
  | zero => exact v
  | succ n ih =>
    unfold run
    rw [Function.iterate_succ_apply']
    exact ih.step reg

theorem UnitLoss.bound (v : UnitLoss reg a r) (ca : (Set.Iio a).Countable) : r < posNext a :=
  lt_of_not_ge fun u => v (Local.of_covers (posCovers_mono_right u (posNext_spec reg ca).2.1))

theorem loss_cofinal (ca : (Set.Iio a).Countable) (le : q < posNext a) :
    ∃ r, q ≤ r ∧ r < posNext a ∧ UnitLoss reg a r := by
  obtain ⟨F,t,⟨⟨f,k,w⟩,m⟩,j⟩ := (Iio_posNext_eq_leastTopPosParam reg ca q).mp le
  let H := insert q (F.image f)
  have i : q ∈ H := Finset.mem_insert_self ..
  have ne : H.Nonempty := ⟨_,i⟩
  let r := H.max' ne
  have rt : r < t := by
    rcases Finset.mem_insert.mp (H.max'_mem ne) with e|e
    · exact e.trans_lt j
    obtain ⟨z,o,y⟩ := Finset.mem_image.mp e
    exact y.symm.trans_lt (w _ o)
  have h : UnitLoss reg a r := by
    refine (unit_loss_iff reg).mpr ⟨F,⟨f,k,?_⟩,?_⟩
    · exact fun _ u => (H.le_max' _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ u))).trans_lt (cov_step reg _).1
    exact fun y u => le_of_not_gt fun e => (cov_step reg r).2 (rt.trans_le (m _ u)) e
  exact ⟨r,H.le_max' q i,h.bound reg ca,h⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.unit_loss_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.UnitLoss.steps
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.loss_cofinal

