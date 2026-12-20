import LogicUnity.CrossRepo.JointPinsClosureOneTest

/-!
# Alignment at a relative level

Induct on the ceiling, using the same interval at every stage.
The argument also works when its upper endpoint is the terminal
level of the initial reach.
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


theorem StartReach.align_above (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Z : Quiet q c) (nz : o < q)
    (K : PrefixLevel q a) (g : q < a) (v : a ≤ t)
    (D : FixedBetween q a c) : AlignAbove q a t c := by
  classical
  have A := T.aligned hreg L Z nz
  obtain ⟨W,m,V⟩ := K
  have K : PrefixLevel q a := ⟨W,m,V⟩
  suffices main : ∀ d ≤ c, AlignAbove q a t d from main _ le_rfl
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro u n x y e s k i h l j F low
    have J := k.trans_le u
    have Y := s.trans_le (e.shape.le _ le_rfl)
    have X := (e.shape.le _ le_rfl).trans_lt k
    let B := insert q (insert a (W ∪ F))
    have Q : q ∈ B := by simp [B]
    have P : a ∈ B := by simp [B]
    have U : F ⊆ B := fun _ m => by simp [B,m]
    obtain ⟨f,H,R⟩ := A _ _ _ e J i h l j B (by
      intro z r
      simp only [B,Finset.mem_insert,Finset.mem_union] at r
      rcases r with rfl|rfl|r|r
      exacts [g.trans Y,Y,(m _ r).trans_lt Y,low _ r])
    have fq := R _ Q le_rfl
    have N : PosCopy (x n) q B f :=
      ⟨H.mono,fun _ m h => R _ m h.le,H.bound,H.keep⟩
    have fa := V _ (fun _ m => by simp [B,m]) _ _ _ N R
    have I := restore_order N.mono P fa
    refine ⟨restoreThrough a f,⟨fun _ z _ r => I _ (U z) _ (U r),?_,?_,?_,?_⟩,
      fun _ _ r => if_pos r⟩
    · intro z n b
      by_cases d : z ≤ a
      · exact if_pos d
      exact (show restoreThrough a f z = f z from if_neg d).trans (H.fix _ (U n) b)
    · intro z b r
      by_cases d : y z ≤ a
      · have z' : z < n := b.lt_of_ne fun h =>
          Y.not_ge ((congrArg y h.symm).le.trans d)
        rw [show restoreThrough a f (y z) = y z from if_pos d]
        rcases lt_or_ge q (y z) with m|m
        · exact (D _ _ _ e s J _ z' (T.above hreg e z' m (d.trans v))
            ((e.shape.le _ b).trans d)).symm
        exact (R _ (U r) m).symm.trans (H.pin _ b (U r))
      exact (show restoreThrough a f (y z) = f (y z) from if_neg d).trans
        (H.pin _ b (U r))
    · intro z r
      by_cases d : z ≤ a
      · exact (show restoreThrough a f z = z from if_pos d).trans_lt (d.trans_lt s)
      exact (show restoreThrough a f z = f z from if_neg d).trans_lt (H.bound _ (U r))
    intro r X' Y' e' mem
    have M : On B r X' Y' := fun _ k => ⟨U (mem _ k).1,U (mem _ k).2⟩
    exact T.keep_level hreg L Z nz K g v D e'
      ((low _ (mem _ le_rfl).2).trans J) M N Q P fq fa (ih _ X (X.le.trans u))

theorem StartReach.tested_between (T : StartReach (o) q p t)
    (A : Aligned q t c) (v : a ≤ t)
    (G : ∀ z, q < z → z ≤ a → LowerTest q z a) :
    FixedBetween q a c := by
  classical
  intro n x y e j k i s g l
  refine (e.shape.le _ s.le).eq_or_lt.resolve_right ?_
  intro h
  have b : y i ≤ t := le_of_not_gt fun d => (l.trans v).not_gt (Level.above T.lvl e s.le d)
  obtain ⟨W,m,V⟩ := G _ g l
  let B := insert q (insert (x i) (insert (y i) W))
  have Q : q ∈ B := by simp [B]
  have X : x i ∈ B := by simp [B]
  have Y : y i ∈ B := by simp [B]
  have Z := j.trans_le (e.shape.le _ le_rfl)
  obtain ⟨f,H,R⟩ := A _ _ _ e k i s (g.trans h) b B (by
    intro z r
    simp only [B,Finset.mem_insert] at r
    rcases r with rfl|rfl|rfl|r
    exacts [(g.trans_le l).trans Z,l.trans_lt Z,e.shape.right _ _ s le_rfl,
      (m _ r).trans_lt Z])
  have N : PosCopy (x n) q B f :=
    ⟨H.mono,fun _ m h => R _ m h.le,H.bound,H.keep⟩
  have L := V _ (fun _ r => by simp [B,r]) _ _ _ N (R _ Q le_rfl)
  exact L.not_gt ((H.mono _ X _ Y h).trans_eq (H.pin _ s.le Y))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.align_above
#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.tested_between
