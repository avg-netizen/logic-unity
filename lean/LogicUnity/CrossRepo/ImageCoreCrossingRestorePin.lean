import LogicUnity.CrossRepo.ImageCoreCrossingSignedLimit
import LogicUnity.CrossRepo.ImageCoreCofinalLiftRootRows
import LogicUnity.CrossRepo.ImageCoreCofinalLiftLastParameter

/-!
# Restoring a cut on a signed support reduces exactly to its adjacent pins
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

def CarriesAdjacent (a : Ω) (G : Finset Ω) (f : Ω → Ω) :=
  ∀ y ∈ G, ∀ z ∈ G, Pin a y → y ⋖ z → Pin a (f y) ∧ f y ⋖ f z

theorem sparse_edge (s : Sparse a) (h : Fact [a,y,z] 1) :
    Pin a y ∧ y ⋖ z := ⟨⟨z,h⟩,s.triple_covBy h⟩

omit [WellFoundedLT Ω] in
private theorem min_index (h : zs.Pairwise (· < ·)) (j : a ∈ zs)
    (low : ∀ x ∈ zs, a ≤ x) (k : 0 < zs.length) : zs[0] = a := by
  obtain ⟨b,t,rfl⟩ := List.mem_iff_getElem.mp j
  cases b with
  | zero => rfl
  | succ b => exact ((low _ (List.getElem_mem k)).not_gt
      (List.pairwise_iff_getElem.mp h 0 _ k t (Nat.succ_pos _))).elim

theorem sparse_forward (s : Sparse a) (low : ∀ x ∈ G, a ≤ x)
    (mono : ∀ x ∈ G, ∀ y ∈ G, x < y → f x < f y)
    (edge : ∀ y ∈ G, ∀ z ∈ G, Fact [a,y,z] 1 → Fact [f a,f y,f z] 1)
    (sub : ∀ x ∈ zs, x ∈ G) (j : a ∈ zs) (h : Fact zs l) :
    Fact (zs.map f) l := by
  have m := (shape_map_iff_of_strictMonoOn mono sub).mp (fact_shape h)
  rcases lt_or_ge zs.length (l+2) with n|n
  · exact (fact_iff_shape_of_len_lt (by simpa using n)).mpr m
  have ne : zs ≠ [] := List.ne_nil_of_length_pos (by omega)
  have last := List.getLast?_eq_some_getLast ne
  have hd := min_index (fact_shape h).1 j (fun _ v => low _ (sub _ v)) (by omega)
  have len := (sparse_row h n last (hd.symm ▸ s)).1
  have v := pivot_triple h n last
  rw [hd] at v
  have u := edge _ (sub _ (List.getElem_mem _)) _ (sub _ (List.getLast_mem ne)) v
  have t : (zs.map f).getLast? = some (f (zs.getLast ne)) := by
    rw [List.getLast?_map,last];rfl
  apply (one_pin_iff m (by simpa using len) t).mpr
  rwa [List.getElem_map,List.getElem_map,hd]

theorem sparse_restore (s : Sparse a) (i : a ∈ G) (low : ∀ x ∈ G, a ≤ x)
    (k : Copy r G f) (u : a ≤ f a)
    (edge : ∀ y ∈ G, ∀ z ∈ G,
      Fact [a,y,z] 1 ↔ Fact [a,restore a f y,restore a f z] 1) :
    Copy a G (restore a f) := by
  have mono := restore_mono k.1 i u
  have id : restore a f a = a := if_pos le_rfl
  refine ⟨mono,fun _ _ l => if_pos l.le,?_⟩
  intro zs l sub
  by_cases j : a ∈ zs
  · refine ⟨sparse_forward s low mono (fun _ t _ w h => by
      rw [id];exact (edge _ t _ w).mp h) sub j,?_⟩
    intro h
    have m := (shape_map_iff_of_strictMonoOn mono sub).mpr (fact_shape h)
    rcases lt_or_ge zs.length (l+2) with n|n
    · exact (fact_iff_shape_of_len_lt n).mpr m
    have ne : zs ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hd := min_index m.1 j (fun _ v => low _ (sub _ v)) (by omega)
    have last := List.getLast?_eq_some_getLast ne
    have t : (zs.map (restore a f)).getLast? = some (restore a f (zs.getLast ne)) := by
      rw [List.getLast?_map,last];rfl
    have p : l+2 ≤ (zs.map (restore a f)).length := by simpa using n
    have len := (sparse_row h p t (by rwa [List.getElem_map,hd,id])).1
    have v := pivot_triple h p t
    rw [List.getElem_map,List.getElem_map,hd,id] at v
    apply (one_pin_iff m (by simpa using len) last).mpr
    rw [hd]
    exact (edge _ (sub _ (List.getElem_mem _)) _ (sub _ (List.getLast_mem ne))).mpr v
  have eq : zs.map (restore a f) = zs.map f := by
    apply List.map_congr_left
    intro x w
    exact if_neg ((low _ (sub _ w)).lt_of_ne (fun e => j (e.symm ▸ w))).not_ge
  rw [eq]
  exact k.2.2 zs l sub

#print axioms sparse_forward
#print axioms sparse_restore

end LogicUnity.CrossRepo.ImageCoreCofinalLift
