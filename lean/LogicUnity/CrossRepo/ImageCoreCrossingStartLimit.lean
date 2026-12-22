import LogicUnity.CrossRepo.ImageCoreCrossingStartBound

/-!
# A nontrivial bound carries cofinal signed copies of every old finite interval
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg

theorem StartBound.old (v : StartBound reg a b) (k : t < b) (F : Finset Ω) :
    ∃ f, Copy O F f ∧ (∀ x ∈ F, f x < S) ∧ t ≤ f a ∧
      ∀ x ∈ F, x < b → f x < b := by
  let L := F.filter (· < b)
  rcases L.eq_empty_or_nonempty with h|h
  · obtain ⟨f,j,u,w⟩ := v.move reg k F
    refine ⟨f,j,u,w,fun x i m => ?_⟩
    have e : x ∈ L := Finset.mem_filter.mpr ⟨i,m⟩
    simp [h] at e
  have i := Finset.mem_filter.mp (L.max'_mem h)
  obtain ⟨H,_,g⟩ := v.below reg i.2
  obtain ⟨f,j,u,w⟩ := v.move reg k (F ∪ H)
  have s : F ⊆ F ∪ H := Finset.subset_union_left
  have p := g f (copy_mono_subset j Finset.subset_union_right) (fun _ l => u _ (Finset.mem_union_right _ l))
  refine ⟨f,copy_mono_subset j s,fun _ q => u _ (s q),w,?_⟩
  intro x z l
  rcases (L.le_max' _ (Finset.mem_filter.mpr ⟨z,l⟩)).lt_or_eq with r|r
  · exact (j.1 _ (s z) _ (s i.1) r).trans p
  exact (congrArg f r).trans_lt p

theorem StartBound.successor (v : StartBound reg a b) (ab : a < b) (p : x ⋖ b) :
    a = x := by
  refine (le_of_not_gt (p.2 · ab)).eq_of_not_lt ?_
  intro ax
  obtain ⟨f,j,_,w,m⟩ := v.old reg p.1 {a,x}
  exact p.2 (w.trans_lt (j.1 _ (by simp) _ (by simp) ax)) (m x (by simp) p.1)

theorem LastCut.bound_limit (v : LastCut a S) (n : ¬Covers (stepUp reg a) S)
    (u : StartBound reg a b) (x) : ¬x ⋖ b := by
  intro w
  have g := v.guard reg
  have e : a ⋖ b := (u.successor reg (u.above reg g) w).symm ▸ w
  obtain ⟨F,r⟩ := (no_step_iff reg v.cut (v.positive reg) v.lt).mp n
  obtain ⟨M,_,m⟩ := u.bound
  obtain ⟨N,_,j⟩ := g
  obtain ⟨f,k,l⟩ := (next_spec reg (Iio_botI_countable reg)).2.1 (F ∪ M ∪ N)
  have s : F ⊆ F ∪ M ∪ N := Finset.subset_union_left.trans Finset.subset_union_left
  have i : M ⊆ F ∪ M ∪ N := Finset.subset_union_right.trans Finset.subset_union_left
  have t := j _ (copy_mono_subset k Finset.subset_union_right)
  have p (y) (h : y ∈ F) : a ≤ f y ∧ f y < S := by
    refine ⟨?_,l _ (s h)⟩
    exact (r.high _ h).eq_or_lt.elim (fun z => t.trans_eq (congrArg f z))
      (fun z => t.trans (k.1 _ (s r.start) _ (s h) z).le)
  exact e.2 (r.obstacle f (copy_mono_subset k s) p).1
    (m _ (copy_mono_subset k i) (fun _ h => l _ (i h)))

theorem StartBound.tail (v : StartBound reg a b) (lim : ∀ x, ¬ x ⋖ b)
    (k : t < b) (hi : ∀ x ∈ H, a ≤ x) :
    ∃ f, Copy O H f ∧ (∀ x ∈ H, t < f x ∧ f x < S) ∧
      ∀ x ∈ H, x < b → f x < b := by
  obtain ⟨p,l,w⟩ := (not_preceded_iff b).mp lim _ k
  obtain ⟨f,j,i,m,r⟩ := v.old reg w (insert a H)
  have s := Finset.subset_insert a H
  refine ⟨f,copy_mono_subset j s,fun _ z => ⟨?_,i _ (s z)⟩,fun _ z => r _ (s z)⟩
  exact (hi _ z).eq_or_lt.elim (fun e => (l.trans_le m).trans_eq (congrArg f e))
    (fun e => (l.trans_le m).trans (j.1 _ (Finset.mem_insert_self ..) _ (s z) e))

#print axioms StartBound.old
#print axioms StartBound.successor
#print axioms LastCut.bound_limit
#print axioms StartBound.tail

end LogicUnity.CrossRepo.ImageCoreCofinalLift
