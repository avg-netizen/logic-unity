import LogicUnity.CrossRepo.JointPinsClosureRestoreAll

/-!
# Simultaneous alignment at all tested successors

The induction descends strictly in the ceiling. At each smaller
ceiling it supplies alignment for every preceding successor, so
arbitrarily many intervening limits can be treated at once.
-/
namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


theorem Guarded.restrict (G : Guarded q a) (v : b ≤ a) : Guarded q b :=
  fun _ h l => G _ h (l.trans v)

theorem AlignedSteps.restrict (H : AlignedSteps q a t c) (v : b ≤ a) : AlignedSteps q b t c :=
  fun _ h j k => H _ h j (k.trans v)

theorem StartReach.steps (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Z : Quiet q c) (nz : o < q)
    (G : Guarded q a) (v : a ≤ t) : AlignedSteps q a t c := by
  classical
  have A := T.aligned hreg L Z nz
  suffices main : ∀ d ≤ c, AlignedSteps q a t d from main _ le_rfl
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro u b g K j n x y e k i h l s F low
    have W := k.trans_le u
    have O := e.shape.right _ _ h le_rfl
    have Y := l.trans O
    have X := (e.shape.le _ le_rfl).trans_lt k
    have G' := G.restrict j
    let B := insert q (insert b F)
    have Q : q ∈ B := by simp [B]
    have P : b ∈ B := by simp [B]
    have J : F ⊆ B := fun _ m => by simp [B,m]
    obtain ⟨C',m,V⟩ := G'.package hreg K B
    have N : B ⊆ B ∪ C' := Finset.subset_union_left
    obtain ⟨f,H,R⟩ := A _ _ _ e W i h (g.trans l) s (B ∪ C') (by
      intro z a
      simp only [B,Finset.mem_union,Finset.mem_insert] at a
      rcases a with (rfl|rfl|a)|a
      exacts [g.trans Y,Y,low _ a,(m _ a).trans_lt Y])
    have fq := R _ (N Q) le_rfl
    have U : PosCopy (x n) q (B ∪ C') f :=
      ⟨H.mono,fun _ m t => R _ m t.le,H.bound,H.keep⟩
    have D := V _ Finset.subset_union_right _ _ _ U fq
    have U' := U.restrict N
    have I := restore_order U'.mono P (D _ P g le_rfl).le
    have L' := T.rigid_through hreg A Z G' (j.trans v) e W (g.trans Y).le
    refine ⟨restoreThrough b f,⟨fun _ z _ r => I _ (J z) _ (J r),?_,?_,?_,?_⟩,
      fun _ _ r => if_pos r⟩
    · intro z n a
      by_cases d : z ≤ b
      · exact if_pos d
      exact (show restoreThrough b f z = f z from if_neg d).trans (H.fix _ (N (J n)) a)
    · intro z a r
      by_cases d : y z ≤ b
      · have z' : z < n := a.lt_of_ne fun h =>
          Y.not_ge ((congrArg y h.symm).le.trans d)
        exact (show restoreThrough b f (y z) = y z from if_pos d).trans
          (L' _ z' ((e.shape.le _ a).trans d)).symm
      exact (show restoreThrough b f (y z) = f (y z) from if_neg d).trans
        (H.pin _ a (N (J r)))
    · intro z m
      by_cases a : z ≤ b
      · exact (show restoreThrough b f z = z from if_pos a).trans_lt
          ((a.trans (D _ P g le_rfl).le).trans_lt (U'.bound _ P))
      exact (show restoreThrough b f z = f z from if_neg a).trans_lt (U'.bound _ (J m))
    intro r X' Y' e' mem
    have M : On B r X' Y' := fun _ k => ⟨J (mem _ k).1,J (mem _ k).2⟩
    exact T.keep_segment hreg L A Z G' K g (j.trans v) e'
      ((low _ (mem _ le_rfl).2).trans W) M U' Q P fq D
      ((ih _ X (X.le.trans u)).restrict j)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.steps
