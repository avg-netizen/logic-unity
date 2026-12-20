import LogicUnity.CrossRepo.JointPinsClosureRestartKeep

/-!
# Relative levels transfer reach after the restart

Cofinality lets us choose each restoring level above the
exceptional interval. This is the only restriction needed in
the induction on copied rows.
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


variable {r : Ω}

theorem RestartRegion.align_above (T : RestartRegion q r t c)
    (K : PrefixLevel q a) (Z : r ≤ a) (g : q < a) (v : a ≤ t)
    (D : FixedBetween q a c) : AlignAbove q a t c := by
  classical
  obtain ⟨C',E'⟩ := T.out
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
    let B := insert q (insert a (W ∪ (C' ∪ F)))
    have Q : q ∈ B := by simp [B]
    have P : a ∈ B := by simp [B]
    have U : F ⊆ B := fun _ m => by simp [B,m]
    obtain ⟨f,H,R⟩ := T.fixed _ _ _ e J i h l.le j (Z.trans_lt Y) B (by
      intro z r
      simp only [B,Finset.mem_insert,Finset.mem_union] at r
      rcases r with rfl|rfl|r|r|r
      exacts [g.trans Y,Y,(m _ r).trans_lt Y,(E'.1 _ r).trans_lt (g.trans Y),low _ r])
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
        · exact (D _ _ _ e s J _ z' (T.over e J z' m (d.trans v) (Z.trans_lt Y))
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
    exact T.keep E' (fun _ j => by simp [B,j]) K Z g v D e'
      ((low _ (mem _ le_rfl).2).trans J) M N Q P fq fa (ih _ X (X.le.trans u))

theorem RestartRegion.net_transfer (T : RestartRegion q r t c)
    (N : LevelNet q d c) (S' : r < d) (v : d ≤ t) (B : b ≤ c) (R : Age q d b) :
    Reach d b := by
  classical
  obtain ⟨C',E'⟩ := T.out
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => R.le⟩,?_⟩
  intro F low
  let A := insert q (F.filter (· < d))
  have m : A.Nonempty := Finset.insert_nonempty _ _
  have j : A.max' m < d := (Finset.mem_insert.mp (A.max'_mem m)).elim
    (fun e => e.trans_lt R.lo) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨a,z,g,k,K,D⟩ := N _ (max_lt j S')
  obtain ⟨z,s'⟩ := max_le_iff.mp z
  have h : a ≤ t := k.le.trans v
  obtain ⟨W,r,Y⟩ := K
  have K : PrefixLevel q a := ⟨W,r,Y⟩
  let G := insert q (insert a (W ∪ (C' ∪ F)))
  have U : F ⊆ G := fun _ i => by simp [G,i]
  have Z : q ∈ G := by simp [G]
  have P : a ∈ G := by simp [G]
  have l := k.trans_le R.le
  obtain ⟨f,H⟩ := E.respond R G (by
    intro x u
    simp only [G,Finset.mem_insert,Finset.mem_union] at u
    rcases u with rfl|rfl|u|u|u
    exacts [g.trans l,l,(r _ u).trans_lt l,(E'.1 _ u).trans_lt (g.trans l),low _ u])
  have M : PosCopy d q G f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have fq : f q = q := H.pin 0 (by decide) Z
  have fa := Y _ (fun _ j => by simp [G,j]) _ _ _ M (by
    intro x i u
    rcases u.eq_or_lt with e|e
    · subst x; exact fq
    exact M.fix _ i e)
  have I := restore_order M.mono P fa
  have J := T.align_above K s' g h D
  have J' : AlignAbove q a t d := fun _ _ _ e m b =>
    J _ _ _ e m (b.trans_le (R.le.trans B))
  refine ⟨restoreThrough a f,fun _ i _ j => I _ (U i) _ (U j),?_,
    fun _ _ i => (lt_irrefl b (low _ i)).elim,?_,?_⟩
  · intro x i h
    exact if_pos ((A.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨i,h⟩))).trans z)
  · intro x i
    by_cases s : x ≤ a
    · exact (show restoreThrough a f x = x from if_pos s).trans_lt (s.trans_lt k)
    exact (show restoreThrough a f x = f x from if_neg s).trans_lt (M.bound _ (U i))
  intro n x y e mem
  have m : On G n x y := fun _ h => ⟨U (mem _ h).1,U (mem _ h).2⟩
  exact T.keep E' (fun _ j => by simp [G,j]) K s' g h D e
    ((low _ (mem _ le_rfl).2).trans_le B) m M Z P fq fa J'


end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RestartRegion.align_above
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RestartRegion.net_transfer

