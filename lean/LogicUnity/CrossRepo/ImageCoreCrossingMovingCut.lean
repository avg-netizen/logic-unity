import LogicUnity.CrossRepo.ImageCoreCrossingMovable

/-!
# Cofinal movement separates at a cut and fixes the lower terminal signs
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

theorem FirstMovable.split (w : FirstMovable reg a b) (k : t < S) (F : Finset Ω) :
    ∃ f, Copy a F f ∧ (∀ x ∈ F, f x < S) ∧
      (∀ x ∈ F, x < b → f x < b) ∧ (∀ x ∈ F, b ≤ x → t < f x) := by
  have h : ∃ H : Finset Ω, F ⊆ H ∧
      ∀ f, Copy a H f → ∀ x ∈ F, x < b → f x < b := by
    let L := F.filter (· < b)
    rcases L.eq_empty_or_nonempty with e|e
    · refine ⟨F,Finset.Subset.refl _,?_⟩
      intro _ _ x i v
      have j : x ∈ L := Finset.mem_filter.mpr ⟨i,v⟩
      simp [e] at j
    have m := Finset.mem_filter.mp (L.max'_mem e)
    obtain ⟨G,_,u⟩ := w.hold reg m.2
    have s : F ⊆ F ∪ G := Finset.subset_union_left
    refine ⟨_,s,?_⟩
    intro f j x i r
    have v := u _ (copy_mono_subset j Finset.subset_union_right)
    rcases (L.le_max' x (Finset.mem_filter.mpr ⟨i,r⟩)).lt_or_eq with p|p
    · exact (j.1 x (s i) _ (s m.1) p).trans v
    exact (congrArg f p).trans_lt v
  obtain ⟨H,s,u⟩ := h
  obtain ⟨f,j,l,m⟩ := w.move t k (insert b H)
  have z := s.trans (Finset.subset_insert b H)
  refine ⟨_,copy_mono_subset j z,fun _ i => l _ (z i),
    u _ (copy_mono_subset j (Finset.subset_insert ..)),?_⟩
  intro x i e
  exact e.eq_or_lt.elim (fun p => m.trans_eq (congrArg f p))
    (fun p => m.trans (j.1 _ (Finset.mem_insert_self ..) _ (z i) p))

theorem FirstMovable.cut (w : FirstMovable reg a b) (v : Covers a S) (c : CutLimit S) :
    Cut b := by
  rcases (w.le_stage reg v).eq_or_lt with e|e
  · rw [e];exact c.cut
  intro zs l h n low y j
  by_contra! u
  obtain ⟨q,k,r,m⟩ := c {b} (by simpa)
  obtain ⟨f,t,_,s,g⟩ := w.split reg k zs.toFinset
  have mem (x) (i : x ∈ zs) := List.mem_toFinset.mpr i
  obtain ⟨x,i,bx⟩ := low
  have z := m ((t.2.2 zs l mem).mp h) (by simpa using n)
    ⟨_,List.mem_map_of_mem i,(s _ (mem _ i) bx).trans (r _ (by simp))⟩
  exact (g _ (mem _ (List.mem_of_mem_dropLast j)) u).not_ge
    (z _ (by rw [← List.map_dropLast];exact List.mem_map_of_mem j)).le

/-- Any prefix already fixed by the parameter has the same terminal
sign at every movable roof. This also handles negative tests. -/
theorem FirstMovable.terminal (w : FirstMovable reg a b) (v : Covers a S) (c : CutLimit S)
    (as' : a ≤ S) (lo : ∀ x ∈ xs, x < a) (by' : b ≤ y) :
    Fact (xs ++ [y]) l ↔ Fact (xs ++ [S]) l := by
  have bs := w.le_stage reg v
  have k : Cut b := w.cut reg v c
  have low (x) (i : x ∈ xs) := (lo _ i).trans_le (w.above reg as')
  rcases le_or_gt S y with m|m
  · have h := c.positive reg (signed_stage_cofinal reg)
    exact cut_interval c.cut ⟨m,Local.of_covers h⟩ le_rfl m
      (fun x i => (lo _ i).trans_le as')
  refine ⟨?_,Cut.descend reg k by' m.le low⟩
  intro h
  obtain ⟨q,t,u,C⟩ := c xs.toFinset (fun _ i => (lo _ (List.mem_toFinset.mp i)).trans_le as')
  let H := (xs ++ [y,S]).toFinset
  have mem (x) (i : x ∈ xs) : x ∈ H := List.mem_toFinset.mpr (List.mem_append_left _ i)
  have iy : y ∈ H := by simp [H]
  have is' : S ∈ H := by simp [H]
  obtain ⟨f,j,e,_,g⟩ := w.split reg t H
  have eq : xs.map f = xs := (List.map_congr_left (g:=id)
    (fun _ i => j.2.1 _ (mem _ i) (lo _ i))).trans (List.map_id _)
  have map (z) (i : z ∈ H) : Fact (xs ++ [z]) l ↔ Fact (xs ++ [f z]) l := by
    have p := j.2.2 (xs ++ [z]) l (fun _ r => (List.mem_append.mp r).elim (mem _)
      (fun v => (List.mem_singleton.mp v).symm ▸ i))
    rwa [List.map_append,List.map_singleton,eq] at p
  apply (map _ is').mpr
  obtain ⟨r,jr,_,mr⟩ := w.move.later reg by' _ (e _ is') H
  have rr : xs.map r = xs := (List.map_congr_left (g:=id)
    (fun _ i => jr.2.1 _ (mem _ i) (lo _ i))).trans (List.map_id _)
  have z := (jr.2.2 (xs ++ [y]) l (fun _ v => (List.mem_append.mp v).elim
    (mem _) (fun v => (List.mem_singleton.mp v).symm ▸ iy))).mp h
  rw [List.map_append,List.map_singleton,rr] at z
  exact Cut.descend reg C (g _ is' bs).le mr.le (fun _ i => u _ (List.mem_toFinset.mpr i)) z

#print axioms FirstMovable.split
#print axioms FirstMovable.cut
#print axioms FirstMovable.terminal

end LogicUnity.CrossRepo.ImageCoreCofinalLift
