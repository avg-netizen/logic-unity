import LogicUnity.CrossRepo.ImageCoreCrossingRestoreGuard

/-!
# Lifting signed parameters by one at a positive cut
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

def UpperStep (a b : Ω) : Prop :=
  ∀ H : Finset Ω, a ∈ H → (∀ y ∈ H, a ≤ y) →
    ∃ f, Copy O H f ∧ (∀ y ∈ H, a ≤ f y ∧ f y < b) ∧
      RootChoice a (f a) ∧ KeepsSuccessors a H f

theorem upper_of_step (c : Cut a) (h : Covers (stepUp reg a) b) :
    UpperStep reg a b := by
  intro H i hi
  obtain ⟨f,j,w⟩ := h H
  have id := j.2.1 _ i (cov_step reg a).1
  refine ⟨f,copy_param j (botI_le reg _),fun _ t => ⟨?_,w _ t⟩,.inl id.symm,?_⟩
  · exact (hi _ t).eq_or_lt.elim (fun e => e ▸ id.ge)
      fun u => id.ge.trans (j.1 _ i _ t u).le
  intro y iy z iz p t
  have m : Fact [f a,f y,f z] 1 := (j.2.2 [a,y,z] 1 (by simp [i,iy,iz])).mp (p.at_succ t)
  exact c.first.sparse.triple_covBy (id ▸ m)

theorem UpperStep.fixes (h : UpperStep reg a b) (c : Cut a)
    (i : a ∈ G) (hi : ∀ y ∈ G, a ≤ y) :
    ∃ f, Copy a G f ∧ f a = a ∧ ∀ y ∈ G, f y < b := by
  classical
  let B := G ∪ G.image (stepUp reg)
  have sub : G ⊆ B := Finset.subset_union_left
  have ne : B.Nonempty := ⟨a,sub i⟩
  have u (x) (v : x ∈ B) : a ≤ x ∧ x ≤ B.max' ne := by
    refine ⟨?_,B.le_max' _ v⟩
    rcases Finset.mem_union.mp v with j|j
    · exact hi _ j
    obtain ⟨y,k,rfl⟩ := Finset.mem_image.mp j
    exact (hi _ k).trans (cov_step reg _).1.le
  obtain ⟨H,k,_⟩ := pin_guard reg c (B.le_max' _ (sub i)) u
  obtain ⟨f,j,w,p,e⟩ := h H k.start k.high
  have m := sub.trans k.sub
  have gaps := keeps_gaps reg m (Finset.subset_union_right.trans k.sub) (posCopy_of_copy j)
  have e' := carries_of_choice k.start j p e
  have r : CarriesAdjacent a G f := fun _ l _ z => e' _ (m l) _ (m z)
  have guard : PinGuard a G H := ⟨k.start,m,k.high,fun _ l => k.missing _ (sub l)⟩
  have t := guard.restore c.first.sparse i j (w _ k.start).1 gaps r
  refine ⟨_,t,if_pos le_rfl,?_⟩
  intro y iy
  unfold restore
  split
  · exact (by assumption : y ≤ a).trans_lt ((w _ k.start).1.trans_lt (w _ k.start).2)
  exact (w _ (m iy)).2

theorem upper_step_iff (c : Cut a) (v : PosCoreI a) (ab : a < b) :
    Covers (stepUp reg a) b ↔ UpperStep reg a b := by
  refine ⟨upper_of_step reg c,?_⟩
  intro h A
  let F := A.filter (· < a)
  let G := insert a (A.filter (a ≤ ·))
  have lo (x) (i : x ∈ F) := (Finset.mem_filter.mp i).2
  have hi (x) (i : x ∈ G) : a ≤ x := (Finset.mem_insert.mp i).elim
    (fun e => e.ge) (fun e => (Finset.mem_filter.mp e).2)
  have sub : A ⊆ F ∪ G := fun x i => by simp [F,G,i,lt_or_ge x a]
  have ia : a ∈ G := Finset.mem_insert_self ..
  obtain ⟨f,j,id,w⟩ := h.fixes reg c ia hi
  have up (x) (i : x ∈ G) : a ≤ f x := (hi _ i).eq_or_lt.elim
    (fun e => e ▸ id.ge) fun l => id.ge.trans (j.1 _ ia _ i l).le
  have test (x) (i : x ∈ G) : TerminalType F x = TerminalType F (f x) := by
    funext xs l
    apply propext
    apply and_congr_right
    intro sub
    have q (y : Ω) (m : a ≤ y) : Fact (xs ++ [y]) l ↔ Fact (xs ++ [a]) l :=
      cut_interval c ⟨m,Local.of_covers v⟩ le_rfl m (fun _ e => lo _ (sub _ e))
    exact (q _ (hi _ i)).trans (q _ (up _ i)).symm
  have k := copy_mono_subset (c.join lo hi up test j) sub
  refine ⟨_,⟨k.1,?_,k.2.2⟩,?_⟩
  · intro x _ l
    rcases (le_of_not_gt (fun e => (cov_step reg a).2 e l)).lt_or_eq with t|t
    · exact if_pos t
    rw [t,if_neg (lt_irrefl _),id]
  intro x i
  split
  · exact lt_trans (by assumption) ab
  exact w _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨i,le_of_not_gt (by assumption)⟩))

#print axioms upper_of_step
#print axioms UpperStep.fixes
#print axioms upper_step_iff

end LogicUnity.CrossRepo.ImageCoreCofinalLift
