import LogicUnity.CrossRepo.ImageCoreCofinalLiftLastParameter

/-!
# A first failing successor parameter cannot be stopped

For positive and signed coverage, once every strictly lower
parameter is fixed, the predecessor of a stopped cut can
also be fixed. In particular a stopped jump threshold has
no predecessor. The same obstruction applies at the first
missing signed parameter at or below the positive core.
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


open ImageCoreReachMaxAndMinimalScreen
variable {reg : Reg Ω}
local notation "D" => leastPosCoreI reg
local notation "J" => jumpThreshold reg

theorem fixed_end (ad : a < D) (k : ¬Active a) :
    ∃ A, a ∈ A ∧ ∀ f, PosCopy a A f → a ≤ f a := by
  obtain ⟨H,u⟩ := exists_wall ad
  have e : reachMax reg a = a := (le_reachMax reg ad).eq_of_not_lt
    (fun t => k ⟨_,t,reach_reachMax reg ad⟩) |>.symm
  refine ⟨insert a H,Finset.mem_insert_self ..,?_⟩
  intro f m
  by_contra! l
  apply u.2 _ (posCopy_mono_subset m (Finset.subset_insert ..))
  intro x i
  rw [e]
  exact ((u.1 _ i).trans_eq e).lt_or_eq.elim
    (fun t => (m.1 _ (Finset.mem_insert_of_mem i) _ (Finset.mem_insert_self ..) t).trans l)
    (fun t => (congrArg f t).trans_lt l)

theorem NoProper.pos (s : NoProper p) (e : p ⋖ q)
    (pd : p < D) (k : ¬Active p) (v : PosCovers p b) : PosCovers q b := by
  obtain ⟨A,i,r⟩ := fixed_end pd k
  intro H
  obtain ⟨f,t,m⟩ := v (H ∪ A)
  have ia : A ⊆ H ∪ A := Finset.subset_union_right
  have sub : H ⊆ H ∪ A := Finset.subset_union_left
  have u := r f (posCopy_mono_subset t ia)
  refine ⟨_,posCopy_mono_subset (s.restore_pos e t (ia i) u) sub,?_⟩
  intro x j
  unfold restore
  split
  · next l => exact (l.trans u).trans_lt (m _ (ia i))
  exact m _ (sub j)

theorem NoProper.signed (s : NoProper p) (e : p ⋖ q)
    (pd : p < D) (k : ¬Active p) (v : Covers p b) : Covers q b := by
  obtain ⟨A,i,r⟩ := fixed_end pd k
  intro H
  obtain ⟨f,t,m⟩ := v (H ∪ A)
  have ia : A ⊆ H ∪ A := Finset.subset_union_right
  have sub : H ⊆ H ∪ A := Finset.subset_union_left
  have u := r f (posCopy_mono_subset (posCopy_of_copy t) ia)
  refine ⟨_,copy_mono_subset (s.restore_signed e t (ia i) u) sub,?_⟩
  intro x j
  unfold restore
  split
  · next l => exact (l.trans u).trans_lt (m _ (ia i))
  exact m _ (sub j)

theorem inactive_before_stopped (s : Stopped q) (e : p ⋖ q) : ¬ Active p := by
  rintro ⟨z,t,r⟩
  exact s _ e.1 (r.trim e.1.le (le_of_not_gt fun l => e.2 t l))

theorem signed_step (s : Stopped q) (e : p ⋖ q) (qd : q ≤ D) (v : Covers p b) :
    Covers q b :=
  NoProper.signed (noProper_before_stopped s e qd) e (e.1.trans_le qd) (inactive_before_stopped s e) v

theorem positive_step (s : Stopped q) (e : p ⋖ q) (qd : q ≤ D) (v : PosCovers p b) :
    PosCovers q b :=
  NoProper.pos (noProper_before_stopped s e qd) e (e.1.trans_le qd) (inactive_before_stopped s e) v

theorem stopped_jump_limit (s : Stopped J) (p : Ω) : ¬ p ⋖ J := by
  intro e
  have jd := jumpThreshold_le_D reg
  have cj := (Iio_leastPosCoreI_countable reg).mono
    (show Set.Iio J ⊆ Set.Iio D from fun _ i => i.trans_le jd)
  have cp := cj.mono (show Set.Iio p ⊆ Set.Iio J from fun _ i => i.trans e.1)
  have w := positive_step s e jd (posNext_spec reg cp).2.1
  have h := (posNext_spec reg cj).2.2.1 _ w
  rw [posNext_jumpThreshold reg] at h
  exact (posNext_lt_D_of_lt_jumpThreshold reg e.1).not_ge h

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.fixed_end
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.signed_step
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.positive_step
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.stopped_jump_limit
