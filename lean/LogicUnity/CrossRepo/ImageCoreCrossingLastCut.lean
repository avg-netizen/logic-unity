import LogicUnity.CrossRepo.ImageCoreCrossingFirstGuard

/-!
# The last strict cut below the first signed stage is a positive core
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

structure LastCut (a s : Ω) : Prop where
  cut : Cut a
  lt : a < s
  greatest : ∀ x, Cut x → x < s → x ≤ a

theorem cut_limit_or_last (d : Ω) (z : O < d) : CutLimit d ∨ ∃ a, LastCut a d := by
  classical
  let M := {a | ∀ x, Cut x → x < d → x ≤ a}
  have i : d ∈ M := fun _ _ t => t.le
  let a := wellFounded_lt.min M ⟨d,i⟩
  have w : a ∈ M := wellFounded_lt.min_mem M _
  have step (v) (l : v < a) : ∃ p, Cut p ∧ p < d ∧ v < p := by
    have m : ¬∀ x, Cut x → x < d → x ≤ v :=
      fun u => wellFounded_lt.not_lt_min M u l
    push Not at m
    exact m
  have ad : a ≤ d := wellFounded_lt.min_le i
  rcases ad.lt_or_eq with h|h
  · right
    refine ⟨a,?_,h,w⟩
    rintro zs n k t ⟨v,j,u⟩ y m
    obtain ⟨p,c,s,b⟩ := step v u
    exact (c k t ⟨v,j,b⟩ _ m).trans_le (w p c s)
  left
  intro F lo
  let G := insert O F
  have n : G.Nonempty := Finset.insert_nonempty _ _
  have gd : G.max' n < d := (Finset.mem_insert.mp (G.max'_mem n)).elim
    (fun e => e.trans_lt z) (lo _)
  obtain ⟨p,c,s,b⟩ := step _ (gd.trans_eq h.symm)
  exact ⟨p,s,fun _ j => (G.le_max' _ (Finset.mem_insert_of_mem j)).trans_lt b,c⟩

theorem LastCut.guard (v : LastCut a S) : Guarded reg a a := by
  obtain ⟨d,k,u,c,g⟩ := Cut.guarded_above reg v.cut v.lt
  rwa [k.antisymm (v.greatest d c u)]

theorem LastCut.reach (v : LastCut a S) : Reach a S := by
  refine ⟨v.lt.le,ImageCoreCrestNextLoss.local_of_no_unitLoss reg ?_⟩
  intro p i j
  by_contra h
  have u : UnitLoss reg a p := h
  have m := cov_step reg p
  have k := (le_of_not_gt (m.2 j)).lt_of_ne fun e => stageOneI_not_covBy reg (e ▸ m)
  exact (i.trans_lt m.1).not_ge (v.greatest _ (Cut.unit_after reg v.cut (u.step reg)
    (i.trans m.1.le)) k)

theorem Guarded.upper (u : Guarded reg a a) (high : ∀ x ∈ G, a ≤ x) :
    ∃ f, Copy O G f ∧ ∀ x ∈ G, a ≤ f x ∧ f x < S := by
  obtain ⟨H,i,j⟩ := u
  obtain ⟨f,t,l⟩ := (next_spec reg (Iio_botI_countable reg)).2.1 (G ∪ H)
  have s : G ⊆ G ∪ H := Finset.subset_union_left
  have k := j f (copy_mono_subset t Finset.subset_union_right)
  refine ⟨f,copy_mono_subset t s,fun x m => ⟨?_,l _ (s m)⟩⟩
  rcases (high _ m).lt_or_eq with v|v
  · exact k.trans (t.1 _ (Finset.mem_union_right _ i) _ (s m) v).le
  exact k.trans_eq (congrArg f v)

theorem Guarded.positive (c : Cut a) (v : Guarded reg a a) (r : Reach a S) :
    PosCoreI a := by
  intro A
  let F := A.filter (· < a)
  let G := A.filter (a ≤ ·)
  have lo (x) (i : x ∈ F) := (Finset.mem_filter.mp i).2
  have hi (x) (i : x ∈ G) := (Finset.mem_filter.mp i).2
  have sub : A ⊆ F ∪ G := fun x i => by simp [F,G,i,lt_or_ge x a]
  obtain ⟨f,k,h⟩ := v.upper reg hi
  have p : PosCopy a G f :=
    ⟨k.1,fun _ i l => (l.not_ge (hi _ i)).elim,(posCopy_of_copy k).2.2⟩
  have test (y) (i : y ∈ G) : Tests F y (f y) := by
    rw [show Tests F y (f y) ↔ ∀ xs l, TerminalType F y xs l → TerminalType F (f y) xs l from Iff.rfl,
      c.low_type lo r (h _ i).1 (h _ i).2.le]
    exact fun _ _ j => ⟨j.1,c.descend reg le_rfl (hi _ i) (fun _ m => lo _ (j.1 _ m)) j.2⟩
  let g (x) := if x < a then x else f x
  have j : PosCopy a A g := posCopy_mono_subset
    (c.paste lo hi (fun _ i _ m => (lo _ i).trans_le (h _ m).1) p test) sub
  have small (x) (i : x ∈ A.image g) : x < S := by
    obtain ⟨y,m,rfl⟩ := Finset.mem_image.mp i
    unfold g
    split
    · exact lt_of_lt_of_le (by assumption) r.1
    exact (h _ (Finset.mem_filter.mpr ⟨m,le_of_not_gt (by assumption)⟩)).2
  obtain ⟨u,q,e⟩ := r.2 _ small
  have mem (x) (i : x ∈ A) := Finset.mem_image_of_mem g i
  exact ⟨_,posCopy_comp le_rfl j mem q,fun _ i => e _ (mem _ i)⟩

theorem LastCut.positive (v : LastCut a S) : PosCoreI a :=
  (v.guard reg).positive reg v.cut (v.reach reg)

theorem LastCut.separates (v : LastCut a S) : Separates a Set.univ := by
  refine ⟨fun _ => v.cut,?_⟩
  intro xs l low y z b _ t _
  have e (x) (h : a ≤ x) : Fact (xs ++ [x]) l ↔ Fact (xs ++ [a]) l :=
    cut_interval v.cut ⟨h,Local.of_covers (v.positive reg)⟩ le_rfl h low
  exact (e _ b).trans (e _ t).symm

theorem LastCut.covers (v : LastCut a S) : Covers a S :=
  (v.separates reg).covers v.lt

#print axioms cut_limit_or_last
#print axioms LastCut.guard
#print axioms LastCut.reach
#print axioms Guarded.upper
#print axioms Guarded.positive
#print axioms LastCut.positive
#print axioms LastCut.separates
#print axioms LastCut.covers

end LogicUnity.CrossRepo.ImageCoreCofinalLift
