import LogicUnity.CrossRepo.ImageCoreCrossingGateReach

/-!
# A finite positive support witnessing a chain of proper crossings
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

/-- Start at a, and traverse finitely many rows, stopping at any
point up to the last proper label of the row just used. -/
inductive Threaded (a : Ω) : Ω → Prop where
  | start : Threaded a a
  | advance {x y t : Ω} {zs : List Ω} {l : ℕ}
      (prev : Threaded a x) (lt : x < t) (hi : t ≤ y)
      (row : Fact zs l) (len : l + 2 ≤ zs.length)
      (hd : zs.head? = some x) (pt : y ∈ zs.dropLast) : Threaded a t

theorem Threaded.le (h : Threaded a b) : a ≤ b := by
  induction h with
  | start => exact le_rfl
  | advance _ l _ _ _ _ _ ih => exact ih.trans l.le

theorem Threaded.trim (h : Threaded a b) (k : a ≤ r) (l : r ≤ b) : Threaded a r := by
  induction h with
  | start => rw [← k.antisymm l]; exact .start
  | @advance x y t zs n prev lt hi row len hd pt ih =>
    rcases le_or_gt r x with w|w
    · exact ih w
    exact .advance prev w (l.trans hi) row len hd pt

theorem Threaded.reach (h : Threaded a b) : Reach a b := by
  induction h with
  | start => exact reach_refl _
  | @advance x y t zs n prev lt hi row len hd pt ih =>
    have u := reach_member row len pt
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hd
    rw [hd] at u
    exact ih.trans (u.trim lt.le hi)

include reg in
theorem Threaded.past (h : Threaded a b) (ab : a < b) : Reach a (stepUp reg b) := by
  cases h with
  | start => exact (ab.false).elim
  | @advance x y t zs n prev lt hi row len hd pt =>
    obtain ⟨_,_,_,z,e,_,u,w⟩ := crossing_drop row len
      ⟨_,List.mem_of_head? hd,lt⟩ pt hi
    obtain rfl := Option.some.inj (hd.symm.trans e)
    refine prev.reach.trans ⟨(lt.trans (cov_step reg _).1).le,z.2.trans ?_⟩
    intro F low
    obtain ⟨f,k,g⟩ := w F (fun _ r => le_of_not_gt fun z => (cov_step reg _).2 z (low _ r))
    exact ⟨f,k,fun _ r => (g _ r).trans_lt u⟩

theorem CutBase.threaded (v : CutBase a b) : Threaded a b := by
  induction b using (show WellFounded ((· < ·) : Ω → Ω → Prop) from wellFounded_lt).induction with
  | h b ih =>
    rcases v.le.eq_or_lt with e|l
    · rw [← e]
      exact .start
    have u : ¬Cut b := fun c => l.not_ge (v.greatest b c le_rfl)
    unfold Cut at u
    push Not at u
    obtain ⟨zs,n,row,len,e,y,pt,hi⟩ := u
    obtain ⟨x,i,t,_,hd,_⟩ := crossing_drop row len e pt hi
    have k := le_of_not_gt (fun r => (l.le.trans hi).not_gt (v.cut row len ⟨x,i,r⟩ _ pt))
    exact .advance (ih x t ⟨v.cut,k,fun _ c z => v.greatest _ c (z.trans t.le)⟩)
      t hi row len hd pt

theorem LastCut.threaded (v : LastCut a s) (ab : a ≤ b) (bs : b < s) : Threaded a b :=
  CutBase.threaded ⟨v.cut,ab,fun _ c l => v.greatest _ c (l.trans_lt bs)⟩

theorem Threaded.guard (h : Threaded a b) :
    ∃ F : Finset Ω, a ∈ F ∧ b ∈ F ∧ ∀ r f, PosCopy r F f → Threaded (f a) (f b) := by
  induction h with
  | start => exact ⟨{a},by simp,by simp,fun _ _ _ => .start⟩
  | @advance x y t zs n prev lt hi row len hd pt ih =>
    obtain ⟨F,i,j,w⟩ := ih
    let H := insert t (F ∪ zs.toFinset)
    have s : F ⊆ H := Finset.subset_union_left.trans (Finset.subset_insert ..)
    have m (z) (iz : z ∈ zs) : z ∈ H :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (List.mem_toFinset.mpr iz))
    have it : t ∈ H := Finset.mem_insert_self ..
    refine ⟨H,s i,it,?_⟩
    intro r f k
    have u : f t ≤ f y := hi.eq_or_lt.elim (fun e => (congrArg f e).le)
      (fun p => (k.1 _ it _ (m _ (List.mem_of_mem_dropLast pt)) p).le)
    exact .advance (w r f (posCopy_mono_subset k s)) (k.1 _ (s j) _ it lt)
      u (k.2.2 _ _ m row) (by simpa using len) (by rw [List.head?_map,hd];rfl)
      (by rw [← List.map_dropLast];exact List.mem_map_of_mem pt)

#print axioms Threaded.le
#print axioms Threaded.trim
#print axioms Threaded.reach
#print axioms Threaded.past
#print axioms CutBase.threaded
#print axioms LastCut.threaded
#print axioms Threaded.guard

end LogicUnity.CrossRepo.ImageCoreCofinalLift
