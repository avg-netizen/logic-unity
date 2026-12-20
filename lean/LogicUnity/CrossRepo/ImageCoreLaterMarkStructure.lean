import LogicUnity.CrossRepo.ImageCoreCofinalLiftAlternatives
import LogicUnity.CrossRepo.ImageCoreCofinalLiftEndpoints
import LogicUnity.CrossRepo.ImageCoreCofinalLiftFiniteTargets

/-!
# Structural consequences of `LaterMark` and `FiniteTarget` criteria

This file links the `LaterMark` / `MoveFirst` dichotomy
(`ImageCoreCofinalLiftAlternatives`) with:
1. Lower bounds on every `Gap` and `FirstGap` (`ImageCoreCofinalLiftEndpoints`),
2. Self-holding (`HoldsUp d (Copy d) d`), `TailCovers d p b ↔ Covers p b`,
   and the stage-one collapse `next d = stageOneI reg = next D` when `D < S`,
3. Stabilizing-branch and `Holes` / `jumpThreshold` witnesses,
4. Singleton `HighLoss` witnesses from `Marked reg d`, and
5. `FiniteTarget` criteria (`ImageCoreCofinalLiftFiniteTargets`) for
   `MoveFirst`, `CofinalSignedCopy`, `Marked`, and `¬ HighLoss`.
-/

namespace LogicUnity.CrossRepo.ImageCoreLaterMarkStructure

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreSignedRestart ImageCoreCofinalLift

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}
variable (reg : Reg Ω)

local notation "D" => leastPosCoreI reg
local notation "J" => jumpThreshold reg
local notation "S" => stageOneI reg
local notation "C" => leastCoreI reg
local notation "O" => botI reg

/-! ## 1. Lower bounds on `Gap` and `FirstGap` -/

theorem tailSplit_le_gap (t : TailSplit reg d) (bd : b < D)
    (g : Gap D O (Set.Ioo b D) p) : d ≤ p := by
  by_contra! pd
  obtain ⟨G, lim, no⟩ := g
  obtain ⟨f, c, low, spl⟩ := t G (fun _ i => (lim _ i).1) b bd
  exact no f c (fun _ i => ⟨low _ i, (spl _ i).mp ((lim _ i).2.trans_lt pd)⟩)

theorem laterMark_le_gap (h : LaterMark reg d) (bd : b < D)
    (g : Gap D O (Set.Ioo b D) p) : d ≤ p :=
  tailSplit_le_gap reg h.split bd g

theorem laterMark_exists_firstGap (h : LaterMark reg d) :
    ∃ b < D, ∃ p, d ≤ p ∧ p < C ∧ FirstGap D O (Set.Ioo b D) p := by
  have no : ¬ CofinalSignedCopy reg D := (marked_iff reg).mpr ⟨d, h.marked⟩
  obtain ⟨b, bd, p, _, pc, fg⟩ := (cofinal_gap reg).mp no
  exact ⟨b, bd, p, laterMark_le_gap reg h bd fg.1, pc, fg⟩

/-! ## 2. Self-holding, `TailCovers`, and stage-one collapse at `d` -/

theorem laterMark_D_lt_C (h : LaterMark reg d) : D < C := by
  obtain ⟨_, _, p, dp, pc, _⟩ := laterMark_exists_firstGap reg h
  exact h.above.trans (dp.trans_lt pc)

theorem laterMark_lt_C (h : LaterMark reg d) : d < C := by
  have hcov : Covers D C :=
    Covers.mono_left (show Covers C C from (leastCoreI_spec reg).2.2.1)
      (leastPosCoreI_le_leastCoreI reg)
  have hnext : next D ≤ C :=
    (next_spec reg (Iio_leastPosCoreI_countable reg)).2.2.2 _
      (leastPosCoreI_le_leastCoreI reg) hcov
  exact h.below.trans_le hnext

theorem laterMark_not_coreI (h : LaterMark reg d) : ¬ CoreI d :=
  fun hc => (laterMark_lt_C reg h).not_ge ((leastCoreI_spec reg).2.2.2.2 _ hc)

theorem laterMark_holdsUp (h : LaterMark reg d) : HoldsUp d (Copy d) d := by
  have nc : ¬ ∀ H, ∃ f, Copy d H f ∧ f d < d :=
    mt (h.separates.core_iff reg).mpr (laterMark_not_coreI reg h)
  push Not at nc
  obtain ⟨H, w⟩ := nc
  exact ⟨insert d H, Finset.mem_insert_self _ _,
    fun _ k => w _ (copy_mono_subset k (Finset.subset_insert _ _))⟩

theorem laterMark_tailCovers_iff (h : LaterMark reg d) (dp : d ≤ p) :
    TailCovers d p b ↔ Covers p b :=
  ⟨fun t => t.covers h.separates, tail_of_holds (laterMark_holdsUp reg h) dp⟩

theorem laterMark_Iio_countable (h : LaterMark reg d) :
    Set.Countable (Set.Iio d) :=
  (next_spec reg (Iio_leastPosCoreI_countable reg)).2.2.1.mono
    (fun _ i => i.trans h.below)

theorem laterMark_next_isLeast (h : LaterMark reg d) :
    IsLeast {b | TailCovers d d b} (next d) := by
  have t := next_spec reg (laterMark_Iio_countable reg h)
  refine ⟨(laterMark_tailCovers_iff reg h le_rfl).mpr t.2.1, ?_⟩
  intro b k
  exact t.2.2.2 _ (TailCovers.lt k).le ((laterMark_tailCovers_iff reg h le_rfl).mp k)

theorem laterMark_covers_stageOne (h : LaterMark reg d) (ds : D < S) :
    d < S ∧ Covers d S ∧ TailCovers d d S := by
  have hds : d < S := h.below.trans_eq (next_D_of_lt reg ds)
  have hc : Covers d S := h.separates.covers hds
  exact ⟨hds, hc, (laterMark_tailCovers_iff reg h le_rfl).mpr hc⟩

theorem laterMark_next_eq_stageOne (h : LaterMark reg d) (ds : D < S) :
    next d = S ∧ next d = next D := by
  have ⟨_, _, htc⟩ := laterMark_covers_stageOne reg h ds
  have hleastS : IsLeast {b | TailCovers d d b} S := by
    refine ⟨htc, ?_⟩
    intro b tb
    have cb : Covers O b :=
      ((laterMark_tailCovers_iff reg h le_rfl).mp tb).mono_left (botI_le reg _)
    exact (next_spec reg (Iio_botI_countable reg)).2.2.2 _ (botI_le reg _) cb
  have heq : next d = S := (laterMark_next_isLeast reg h).unique hleastS
  exact ⟨heq, heq.trans (next_D_of_lt reg ds).symm⟩

/-! ## 3. Stabilizing-branch and `Holes` consequences -/

theorem laterMark_stabilizes_and_hole_band (h : LaterMark reg d) :
    (∃ n, positive reg n = D) ∧
      ∃ x y, Beyond reg x y D ∧ J ≤ reachBound reg x ∧ reachBound reg x < D ∧
        posNext (reachBound reg x) = D := by
  have hJD : J < D := (h.gap reg).1
  have hstab : ∃ n, positive reg n = D :=
    (jumpThreshold_lt_D_iff_stabilizes reg).mp hJD
  obtain ⟨xs, l, hh⟩ := h.hole
  obtain ⟨x, y, _, hbey, hJx, hBxD⟩ := hh.band reg
  exact ⟨hstab, x, y, hbey, hJx, hBxD,
    posNext_eq_D_of_jumpThreshold_le reg hJx hBxD.le⟩

/-! ## 4. Singleton `HighLoss` witness from `Marked` -/

theorem marked_highLoss_singleton (m : Marked reg d) :
    ∃ b < D, ∃ H : Finset Ω, d ∈ H ∧ (∀ x ∈ H, D ≤ x) ∧
      NoSignedCopyIn reg b D H ∧ HighLoss D {b} H := by
  obtain ⟨b, bd, H, hd, high, no⟩ := m
  have hnsc : NoSignedCopyIn reg b D H :=
    fun f c lim => (lim d hd).2.not_ge (no f c (fun x i => (lim x i).1))
  exact ⟨b, bd, H, hd, high, hnsc,
    highLoss_singleton_of_noSignedCopyIn reg bd high hnsc⟩

/-! ## 5. `FiniteTarget` criteria for `MoveFirst`, `CofinalSignedCopy`, `Marked`, and `HighLoss` -/

theorem moveFirst_capped_of_finiteTarget
    (h : ∀ H : Finset Ω, D ∈ H → (∀ x ∈ H, D ≤ x) → ∀ b < D,
      ∃ f, FiniteTarget reg H f ∧ b < f D ∧ f D < D) :
    ∀ H : Finset Ω, D ∈ H → (∀ x ∈ H, D ≤ x) → ∀ b < D,
      ∃ n g, Copy O H g ∧ b < g D ∧ g D < D ∧ ∀ x ∈ H, Cap reg n (g x) := by
  intro H hD high b bd
  obtain ⟨f, t, hbf, hfD⟩ := h H hD high b bd
  have below : ∀ x ∈ ({b} : Finset Ω), ∀ y ∈ H, x < f y := by
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx]
    rcases (high y hy).lt_or_eq with hDy | rfl
    · exact hbf.trans (t.strict D hD y hy hDy)
    · exact hbf
  obtain ⟨n, g, c, w, u, _⟩ :=
    t.lower (a := O) (F := {b}) (fun x _ => botI_le reg x) below
  exact ⟨n, g, c, u b (Finset.mem_singleton_self b) D hD,
    (w D hD).1.trans_lt hfD, fun x hx => (w x hx).2⟩

theorem moveFirst_of_finiteTarget
    (h : ∀ H : Finset Ω, D ∈ H → (∀ x ∈ H, D ≤ x) → ∀ b < D,
      ∃ f, FiniteTarget reg H f ∧ b < f D ∧ f D < D) :
    MoveFirst reg := by
  intro H hD high b bd
  obtain ⟨_, g, c, hbg, hgD, _⟩ := moveFirst_capped_of_finiteTarget reg h H hD high b bd
  exact ⟨g, c, hbg, hgD⟩

theorem cofinalSignedCopy_capped_of_finiteTarget
    (h : ∀ H : Finset Ω, (∀ x ∈ H, D ≤ x) → ∀ b < D,
      ∃ f, FiniteTarget reg H f ∧ ∀ x ∈ H, b < f x ∧ f x < D) :
    ∀ H : Finset Ω, (∀ x ∈ H, D ≤ x) → ∀ b < D,
      ∃ n g, Copy O H g ∧ ∀ x ∈ H, b < g x ∧ g x < D ∧ Cap reg n (g x) := by
  intro H high b bd
  obtain ⟨f, t, hf⟩ := h H high b bd
  obtain ⟨n, g, c, w, u, _⟩ :=
    t.lower (a := O) (F := {b}) (fun x _ => botI_le reg x)
      (fun x hx y hy => by rw [Finset.mem_singleton.mp hx]; exact (hf y hy).1)
  exact ⟨n, g, c, fun x hx => ⟨u b (Finset.mem_singleton_self b) x hx,
    (w x hx).1.trans_lt (hf x hx).2, (w x hx).2⟩⟩

theorem cofinalSignedCopy_of_finiteTarget
    (h : ∀ H : Finset Ω, (∀ x ∈ H, D ≤ x) → ∀ b < D,
      ∃ f, FiniteTarget reg H f ∧ ∀ x ∈ H, b < f x ∧ f x < D) :
    CofinalSignedCopy reg D := by
  intro H high b bd
  obtain ⟨_, g, c, hg⟩ := cofinalSignedCopy_capped_of_finiteTarget reg h H high b bd
  exact ⟨g, c, fun x hx => ⟨(hg x hx).1, (hg x hx).2.1⟩⟩

theorem marked_no_finiteTarget (m : Marked reg d) :
    ∃ b < D, ∃ H : Finset Ω, d ∈ H ∧ (∀ x ∈ H, D ≤ x) ∧
      ∀ f, FiniteTarget reg H f → (∀ x ∈ H, b < f x) → D ≤ f d := by
  obtain ⟨b, bd, H, hd, high, no⟩ := m
  refine ⟨b, bd, H, hd, high, ?_⟩
  intro f t hf
  obtain ⟨_, g, c, w, u, _⟩ :=
    t.lower (a := O) (F := {b}) (fun x _ => botI_le reg x)
      (fun x hx y hy => by rw [Finset.mem_singleton.mp hx]; exact hf y hy)
  exact (no g c (fun x hx => u b (Finset.mem_singleton_self b) x hx)).trans (w d hd).1

theorem not_highLoss_of_finiteTarget_screen (s : Screen F b) (bd : b < D)
    (high : ∀ x ∈ G, D ≤ x) (t : FiniteTarget reg G f)
    (u : ∀ x ∈ G, b < f x ∧ f x < D ∧ Tests F D (f x)) :
    ¬ HighLoss D F G := by
  intro hl
  obtain ⟨h, hpos, hcopy, hbd, _⟩ := clear_of_finiteTarget reg s bd high t u
  have hlt : ∀ x ∈ F ∪ G, h x < D := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxF | hxG
    · have hxD : x < D := (s x hxF).1.trans_lt bd
      rwa [hpos.2.1 x hx hxD]
    · exact (hbd x hxG).2
  exact (no_add_iff (posCopy_mono_subset hpos Finset.subset_union_right)).mpr hcopy
    (hl.2.2 h hpos hlt)

end LogicUnity.CrossRepo.ImageCoreLaterMarkStructure

#print axioms LogicUnity.CrossRepo.ImageCoreLaterMarkStructure.tailSplit_le_gap
#print axioms LogicUnity.CrossRepo.ImageCoreLaterMarkStructure.laterMark_le_gap
#print axioms LogicUnity.CrossRepo.ImageCoreLaterMarkStructure.laterMark_exists_firstGap
#print axioms LogicUnity.CrossRepo.ImageCoreLaterMarkStructure.laterMark_D_lt_C
#print axioms LogicUnity.CrossRepo.ImageCoreLaterMarkStructure.laterMark_lt_C
#print axioms LogicUnity.CrossRepo.ImageCoreLaterMarkStructure.laterMark_not_coreI
#print axioms LogicUnity.CrossRepo.ImageCoreLaterMarkStructure.laterMark_holdsUp
#print axioms LogicUnity.CrossRepo.ImageCoreLaterMarkStructure.laterMark_tailCovers_iff
#print axioms LogicUnity.CrossRepo.ImageCoreLaterMarkStructure.laterMark_next_isLeast
#print axioms LogicUnity.CrossRepo.ImageCoreLaterMarkStructure.laterMark_covers_stageOne
#print axioms LogicUnity.CrossRepo.ImageCoreLaterMarkStructure.laterMark_next_eq_stageOne
#print axioms LogicUnity.CrossRepo.ImageCoreLaterMarkStructure.laterMark_stabilizes_and_hole_band
#print axioms LogicUnity.CrossRepo.ImageCoreLaterMarkStructure.marked_highLoss_singleton
#print axioms LogicUnity.CrossRepo.ImageCoreLaterMarkStructure.moveFirst_capped_of_finiteTarget
#print axioms LogicUnity.CrossRepo.ImageCoreLaterMarkStructure.moveFirst_of_finiteTarget
#print axioms LogicUnity.CrossRepo.ImageCoreLaterMarkStructure.cofinalSignedCopy_capped_of_finiteTarget
#print axioms LogicUnity.CrossRepo.ImageCoreLaterMarkStructure.cofinalSignedCopy_of_finiteTarget
#print axioms LogicUnity.CrossRepo.ImageCoreLaterMarkStructure.marked_no_finiteTarget
#print axioms LogicUnity.CrossRepo.ImageCoreLaterMarkStructure.not_highLoss_of_finiteTarget_screen
