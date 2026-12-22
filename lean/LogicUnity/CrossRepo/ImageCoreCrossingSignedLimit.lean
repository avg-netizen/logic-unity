import LogicUnity.CrossRepo.ImageCoreCrossingJoin

/-!
# Exact signed core criterion at all limits of cuts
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

include reg in
theorem CutLimit.exact_tail (v : CutLimit d) (u : PosCoreI d)
    (lo : ∀ x ∈ F, x < d) (k : ∀ x ∈ F, ¬EscapeAt d x) :
    ∃ q < d, Cut q ∧ (∀ x ∈ F, x < q) ∧
      ∀ z, d ≤ z → ∀ y, q < y → y < d → TerminalType F z = TerminalType F y := by
  obtain ⟨a,l,b,c⟩ := v F lo
  obtain ⟨r,i,j,t⟩ := no_escape_tail u l lo k
  obtain ⟨q,m,n,g⟩ := v {r} (by simpa)
  have rq := n _ (Finset.mem_singleton_self _)
  have aq := j.trans_lt rq
  refine ⟨q,m,g,fun _ h => (b _ h).trans aq,?_⟩
  intro z dz y qy yd
  funext xs l
  apply propext
  apply and_congr_right
  intro h
  refine ⟨c.descend reg (aq.trans qy).le (yd.le.trans dz) (fun _ w => b _ (h _ w)),?_⟩
  exact fun e => (cut_interval v.cut ⟨dz,Local.of_covers u⟩ le_rfl dz
    (fun _ w => lo _ (h _ w))).mpr (t _ (rq.trans qy) yd _ _ h e)

theorem CutLimit.signed (v : CutLimit d) (h : CofinalSignedCopy reg d)
    (k : ∀ x < d, ¬EscapeAt d x) : CoreI d := by
  intro A
  let F := A.filter (· < d)
  let G := A.filter (d ≤ ·)
  have lo (x) (i : x ∈ F) := (Finset.mem_filter.mp i).2
  have hi (x) (i : x ∈ G) := (Finset.mem_filter.mp i).2
  have sub : A ⊆ F ∪ G := fun x i => by simp [F,G,i,lt_or_ge x d]
  obtain ⟨q,l,c,u,t⟩ := v.exact_tail reg (v.positive reg h) lo (fun _ i => k _ (lo _ i))
  obtain ⟨f,j,w⟩ := h G hi q l
  have r := c.join u (fun _ i => l.le.trans (hi _ i)) (fun _ i => (w _ i).1.le)
    (fun _ i => t _ (hi _ i) _ (w _ i).1 (w _ i).2) j
  have z := copy_mono_subset r sub
  refine ⟨_,⟨z.1,?_,z.2.2⟩,?_⟩
  · intro x i xd
    exact if_pos (u _ (Finset.mem_filter.mpr ⟨i,xd⟩))
  intro x i
  rcases lt_or_ge x d with b|b
  · rw [if_pos (u _ (Finset.mem_filter.mpr ⟨i,b⟩))]
    exact b
  rw [if_neg (l.le.trans b).not_gt]
  exact (w _ (Finset.mem_filter.mpr ⟨i,b⟩)).2

theorem CutLimit.core_iff (v : CutLimit d) :
    CoreI d ↔ CofinalSignedCopy reg d ∧ ∀ x < d, ¬EscapeAt d x := by
  refine ⟨fun t => ⟨?_,?_⟩,fun k => v.signed reg k.1 k.2⟩
  · intro G hi b l
    obtain ⟨f,j,u⟩ := t (insert b G)
    have s := Finset.subset_insert b G
    have i := Finset.mem_insert_self b G
    exact ⟨f,copy_param (copy_mono_subset j s) (botI_le reg _),fun _ m =>
      ⟨(j.2.1 _ i l).symm.trans_lt (j.1 _ i _ (s m) (l.trans_le (hi _ m))),u _ (s m)⟩⟩
  intro x l e
  exact (escape_iff (posCoreI_of_coreI t) l).mp e (v.closed_of_core reg t)

theorem CutLimit.signed_stage (v : CutLimit S) :
    S = K ↔ ∀ x < S, ¬EscapeAt S x :=
  (stageOneI_eq_leastCoreI_iff reg).trans
    ((v.core_iff reg).trans (and_iff_right (signed_stage_cofinal reg)))

theorem stages_cases :
    (CutLimit S ∧ PosCoreI S ∧ (S = K ↔ ∀ x < S, ¬EscapeAt S x)) ∨
    ∃ a, LastCut a S ∧ D ≤ a ∧ PosCoreI a ∧ Guarded reg a a ∧ Covers a S := by
  rcases cut_limit_or_last reg S (botI_lt_stageOneI reg) with v|⟨a,v⟩
  · exact .inl ⟨v,v.positive reg (signed_stage_cofinal reg),v.signed_stage reg⟩
  exact .inr ⟨a,v,leastPosCoreI_le reg (v.positive reg),v.positive reg,v.guard reg,v.covers reg⟩

#print axioms CutLimit.exact_tail
#print axioms CutLimit.signed
#print axioms CutLimit.core_iff
#print axioms CutLimit.signed_stage
#print axioms stages_cases

end LogicUnity.CrossRepo.ImageCoreCofinalLift
