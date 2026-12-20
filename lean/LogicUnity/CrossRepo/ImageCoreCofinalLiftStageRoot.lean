import LogicUnity.CrossRepo.ImageCoreCofinalLiftReiterate

/-!
# The root of the first signed stage

If a stopped component starts strictly below the first signed stage
and reaches it, its root is the least positive core.  A split pulling
the root to its right gives signed coverage by finite iteration.  A
split pulling it to the left puts every high diagram back inside the
component.  Apply this to the finite positive obstruction through its
last reachable point.  The terminal signs against low parameters
agree throughout that interval, contradicting the obstruction.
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
local notation "S" => stageOneI reg
local notation "D" => leastPosCoreI reg
local notation "E" => reachMax reg

theorem Split.no_left (k : Split reg a d) (s : Stopped a) (t : Reach a S)
    (lt : a < S) (small : a < D) : a < d := by
  by_contra! le
  obtain ⟨H,v⟩ := exists_wall small
  have se := reach_le_reachMax reg small t
  let F := H.filter (· < a)
  let G := H.filter (a ≤ ·)
  have low (x) (i : x ∈ F) : x < a := (Finset.mem_filter.mp i).2
  have high (x) (i : x ∈ G) : a ≤ x := (Finset.mem_filter.mp i).2
  have part : F ∪ G = H := by ext x; simp [F,G,← and_or_left,lt_or_ge x a]
  obtain ⟨f,q,m,u⟩ := k G
  have up (x) (i : x ∈ G) : a ≤ f x :=
    le_of_not_gt (fun e => (le.trans (high _ i)).not_gt ((u _ i).mpr e))
  have p : PosCopy a G f :=
    ⟨q.1,fun _ i e => ((high _ i).not_gt e).elim,
      fun _ _ z h => (q.2.2 _ _ z).mp h⟩
  have term (x) (i : x ∈ G) : TerminalType F x = TerminalType F (f x) :=
    (low_type s low (reach_reachMax reg small) (high _ i)
      (v.1 _ (Finset.mem_filter.mp i).1)).trans (low_type s low t (up _ i) (m _ i).le).symm
  have w := pos_paste s low high (fun _ j _ i => (low _ j).trans_le (up _ i)) p
    (fun _ i _ _ h => term _ i ▸ h)
  rw [part] at w
  apply v.2 _ w
  intro x i
  split
  · exact lt_of_lt_of_le (lt_trans (by assumption) lt) se
  exact (m _ (Finset.mem_filter.mpr ⟨i,le_of_not_gt (by assumption)⟩)).trans_le se

theorem positive_core_of_cover_reach (v : Covers a b) (u : Reach a b) : PosCoreI a := by
  intro F
  obtain ⟨f,t,w⟩ := posCovers_of_covers v F
  have sub (x) (i : x ∈ F) := Finset.mem_image_of_mem f i
  have lim (x) (i : x ∈ F.image f) : x < b := by
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    exact w _ j
  obtain ⟨g,h,l⟩ := u.2 _ lim
  exact ⟨g ∘ f,posCopy_comp le_rfl t sub h,fun _ i => l _ (sub _ i)⟩

theorem stopped_stage_root (s : Stopped a) (t : Reach a S) (lt : a < S) : a = D := by
  apply le_antisymm
  · exact le_of_not_gt (fun da => s _ da
      ⟨da.le,Local.of_covers (leastPosCoreI_posCoreI reg)⟩)
  by_contra! small
  obtain ⟨d,_,k,_,v⟩ := restart_split (separates_reached s t) lt
  have ad := k.no_left s t lt small
  exact small.not_ge (leastPosCoreI_le reg (positive_core_of_cover_reach (v.mono_left ad.le) t))

theorem stage_root (reg : Reg Ω) :
    reachRoot reg (stageOneI reg) = min (stageOneI reg) (leastPosCoreI reg) := by
  rcases (reachRoot_le reg (stageOneI reg)).lt_or_eq with lt|eq
  · have e := stopped_stage_root (stopped_reachRoot reg (stageOneI reg))
      (reach_reachRoot reg (stageOneI reg)) lt
    rw [e,min_eq_right (e.symm.le.trans lt.le)]
  have le : stageOneI reg ≤ leastPosCoreI reg := le_of_not_gt (fun v => ((stopped_iff_reachRoot_eq reg).mpr eq) _ v
    ⟨v.le,Local.of_covers (leastPosCoreI_posCoreI reg)⟩)
  rw [min_eq_left le,eq]

theorem stopped_stage_iff (reg : Reg Ω) :
    Stopped (stageOneI reg) ↔ stageOneI reg ≤ leastPosCoreI reg := by
  rw [stopped_iff_reachRoot_eq reg,stage_root reg,min_eq_left_iff]

theorem reach_stage_lower (v : a < S) (k : Reach a S) : D ≤ a := by
  have u := reachRoot_le_of_reach reg k
  rw [stage_root reg] at u
  exact (min_le_iff.mp u).resolve_left v.not_ge

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Split.no_left
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.stopped_stage_root
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.stage_root
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.stopped_stage_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.reach_stage_lower
