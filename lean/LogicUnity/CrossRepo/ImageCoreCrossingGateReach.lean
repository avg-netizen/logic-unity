import LogicUnity.CrossRepo.ImageCoreCrossingStartGate

/-!
# An internal start bound is reached from below through its first forced coordinate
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

theorem FirstForced.guarded (v : FirstForced reg b d) : Guarded reg d d := by
  obtain ⟨A,i,j⟩ := v.force
  refine ⟨A,i,fun f k => le_of_not_gt fun e => v.prior _ e ?_⟩
  exact ⟨A.image f,Finset.mem_image_of_mem _ i,fun g w q =>
    j _ (k.comp (fun _ h => Finset.mem_image_of_mem _ h) w)
      (fun _ h => q _ (Finset.mem_image_of_mem _ h))⟩

/-- Crossing a boundary at any proper coordinate yields reach
including the boundary as a tested point. -/
theorem reach_past_crossing (h : Fact zs l) (n : l+2 ≤ zs.length)
    (e : ∃ z ∈ zs, z < d) (i : y ∈ zs.dropLast) (j : d ≤ y) :
    ∃ x ∈ zs, x < d ∧ Reach x (stepUp reg d) := by
  obtain ⟨x,m,u,w,_,q,t,v⟩ := crossing_drop h n e i j
  refine ⟨x,m,u,(u.trans (cov_step reg d).1).le,w.2.trans ?_⟩
  intro F low
  obtain ⟨f,k,g⟩ := v F (fun _ r => le_of_not_gt fun z => (cov_step reg d).2 z (low _ r))
  exact ⟨f,k,fun _ r => (g _ r).trans_lt t⟩

theorem LastCut.gate_crossing (v : LastCut a S) (n : ¬Covers (stepUp reg a) S)
    (u : StartBound reg a b) (w : FirstForced reg b d) (bd : b ≤ d) (ds : d < S)
    (k : t < b) : ∃ r, t < r ∧ r < b ∧ Reach r (stepUp reg d) := by
  have ad := (u.above reg (v.guard reg)).trans_le bd
  have no : ¬Cut d := fun c => ad.not_ge (v.greatest d c ds)
  unfold Cut at no
  push Not at no
  obtain ⟨zs,l,h,m,⟨z,j,e⟩,y,i,g⟩ := no
  have high (x) (ix : x ∈ zs) : a ≤ x := le_of_not_gt fun q =>
    (ad.le.trans g).not_gt (v.cut h m ⟨x,ix,q⟩ _ i)
  obtain ⟨p,tp,pb⟩ := (not_preceded_iff b).mp (v.bound_limit reg n u) _ k
  obtain ⟨f,c,_,lft,mid,rgt⟩ := u.split reg (v.guard reg) w pb zs.toFinset
  have mem (x) (ix : x ∈ zs) := List.mem_toFinset.mpr ix
  obtain ⟨r,ir,rd,rx⟩ := reach_past_crossing reg ((c.2.2 _ _ mem).mp h)
    (by simpa using m) ⟨f z,List.mem_map_of_mem j,(mid _ (mem _ j) e).trans_le bd⟩
    (y:=f y) (by rw [← List.map_dropLast];exact List.mem_map_of_mem i)
    (rgt _ (mem _ (List.mem_of_mem_dropLast i)) g)
  obtain ⟨x,ix,rfl⟩ := List.mem_map.mp ir
  have xd : x < d := lt_of_not_ge (fun u => rd.not_ge (rgt _ (mem _ ix) u))
  exact ⟨_,tp.trans_le (lft _ (mem _ ix) (high _ ix)),mid _ (mem _ ix) xd,rx⟩

/-- Finitely many fixed low parameters can all be put below one
of the cofinal heads. -/
theorem reach_of_heads (ab : a < b) (bd : b ≤ d)
    (h : ∀ t < b, ∃ r, t < r ∧ r < b ∧ Reach r d) : Reach b d := by
  refine ⟨bd,?_⟩
  intro F i
  let L := insert a (F.filter (· < b))
  have ne : L.Nonempty := Finset.insert_nonempty ..
  have v : L.max' ne < b := (Finset.mem_insert.mp (L.max'_mem ne)).elim
    (fun e => e.trans_lt ab) (fun j => (Finset.mem_filter.mp j).2)
  obtain ⟨r,t,u,k⟩ := h _ v
  obtain ⟨f,m,g⟩ := k.2 F i
  refine ⟨f,⟨m.1,?_,m.2.2⟩,fun _ z => (g _ z).trans u⟩
  intro x ix l
  exact m.2.1 _ ix ((L.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨ix,l⟩))).trans_lt t)

theorem LastCut.gate_reach (v : LastCut a S) (n : ¬Covers (stepUp reg a) S)
    (u : StartBound reg a b) (bs : b < S) :
    ∃ d, b ≤ d ∧ d < S ∧ FirstForced reg b d ∧ Guarded reg d d ∧
      Reach b (stepUp reg d) ∧ Active b := by
  obtain ⟨d,z,s,w⟩ := u.gate reg bs
  have k := z.trans_lt (cov_step reg d).1
  have r := reach_of_heads (u.above reg (v.guard reg)) k.le (fun _ => v.gate_crossing reg n u w z s)
  exact ⟨_,z,s,w,w.guarded reg,r,_,k,r⟩

#print axioms FirstForced.guarded
#print axioms reach_past_crossing
#print axioms LastCut.gate_crossing
#print axioms reach_of_heads
#print axioms LastCut.gate_reach

end LogicUnity.CrossRepo.ImageCoreCofinalLift
