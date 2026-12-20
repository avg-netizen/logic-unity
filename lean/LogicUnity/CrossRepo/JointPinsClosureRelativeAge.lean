import LogicUnity.CrossRepo.JointPinsClosureRegion

/-!
# Relative levels and intervals of the age relation

Positive tests fixing a prefix give an intrinsic criterion for
a terminal age relation. The relative levels are closed under
successor. Every failed age relation encounters such a level.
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


theorem PrefixLevel.base (q : Ω) : PrefixLevel q q :=
  (LowerTest.base q).to_level le_rfl

theorem PrefixLevel.next (L : PrefixLevel q a) (w : a ⋖ b) : PrefixLevel q b := by
  classical
  obtain ⟨W,l,j⟩ := L
  refine ⟨insert a (insert b W),?_,?_⟩
  · intro z m
    simp only [Finset.mem_insert] at m
    rcases m with rfl|rfl|m
    exacts [w.le,le_rfl,(l _ m).trans w.le]
  intro F B v u f H Z
  have M := j _ (fun _ m => B (by simp [m])) _ _ _ H Z
  exact le_of_not_gt (w.2 (M.trans_lt
    (H.mono _ (B (by simp)) _ (B (by simp)) w.lt)))

theorem PrefixLevel.blocks (L : PrefixLevel q a) (U : Age q d b) (g : d ≤ a) : b ≤ a := by
  classical
  by_contra! l
  obtain ⟨A,m,V⟩ := L
  let F := insert a A
  have P : a ∈ F := Finset.mem_insert_self _ _
  obtain ⟨f,H⟩ := E.respond U F (by
    intro x h
    rcases Finset.mem_insert.mp h with rfl|h
    exacts [l,(m _ h).trans_lt l])
  have G : PosCopy d q F f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  refine (V F (Finset.subset_insert _ _) _ _ _ G ?_).not_gt ((G.bound _ P).trans_le g)
  intro s j u
  rcases u.eq_or_lt with rfl|u
  exacts [H.pin 0 (by decide) j,G.fix _ j u]

theorem Region.level (H : Region q t S) : PrefixLevel q t := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨a,w⟩ := exists_covBy_of_noMaxOrder t
  have l := (le_of_not_gt (w.2 H.bound)).lt_of_ne
    (fun e => JointPinsStageTwoTest.stageOne_not_covBy hreg t (e ▸ w))
  obtain ⟨_,_,J⟩ := H.out
  exact (prefix_level_iff H.lt w).mpr fun e =>
    (lt_irrefl q) ((J _ _ _ e l H.lt le_rfl w.lt).2.1 0 (by decide))

include hreg in
theorem age_no_level (g : q < d) (v : d ≤ b)
    (N : ∀ z, d ≤ z → z < b → ¬PrefixLevel q z) : Age q d b := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
    · intro i j k h
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 1 := by omega
      exact g
    · intro i j k h
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 1 := by omega
      exact g.trans_le v
    · intro i j
      interval_cases i
      exacts [le_rfl,v]
    intro F low
    let A := insert q F
    have m : A.Nonempty := Finset.insert_nonempty _ _
    let z := A.max' m
    have l : z < b := (Finset.mem_insert.mp (A.max'_mem m)).elim
      (fun e => e.trans_lt (g.trans_le v)) (low _)
    have y (x) (j : x ∈ F) : x ≤ z := A.le_max' _ (Finset.mem_insert_of_mem j)
    rcases lt_or_ge z d with h|h
    · refine ⟨id,fun _ _ _ _ t => t,fun _ _ _ => rfl,?_,
        fun _ m => (y _ m).trans_lt h,fun _ _ _ e _ => e⟩
      intro i j m
      interval_cases i
      exacts [rfl,(lt_irrefl b (low _ m)).elim]
    obtain ⟨a,w⟩ := exists_covBy_of_noMaxOrder z
    have U := ih _ l h (fun _ k u => N _ k (u.trans l))
    have V := Classical.byContradiction fun e =>
      N _ h l ((prefix_level_iff (g.trans_le h) w).mpr e)
    have R : Age q d a := E.comp U V
    obtain ⟨f,H⟩ := E.respond R F (fun _ j => (y _ j).trans_lt w.lt)
    refine ⟨f,H.mono,H.fix,?_,H.bound,H.keep⟩
    intro i j m
    interval_cases i
    exacts [H.pin 0 (by decide) m,(lt_irrefl b (low _ m)).elim]

include hreg in
theorem missing_age (g : q < d) (v : d ≤ b) (N : ¬Age q d b) :
    ∃ z, d ≤ z ∧ z < b ∧ PrefixLevel q z := by
  by_contra! h
  exact N (age_no_level hreg g v h)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Region.level
#print axioms LogicUnity.CrossRepo.JointPinsClosure.age_no_level
