import LogicUnity.CrossRepo.JointPinsClosureLimitKeep

/-!
# Region starts cannot be closed under limits

A proper input at the immediate successor of a limit start moves
to the start. Thus the limiting pair itself cannot be a region.
The argument uses the actual response definition and every width.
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

theorem RegionLimit.first_move (L : RegionLimit q d t c)
    (v : p ≤ t) (k : t < c) (w : d ⋖ p) (s : p ⋖ r) :
    Motion (o) r d p := by
  classical
  have g := (botElem_le hreg _).trans_lt L.1
  refine ⟨w.lt,unfold_E.mpr ⟨trip_shape g w.le s.lt,?_⟩⟩
  intro F low
  let A := insert q (F.filter (· < d))
  have m : A.Nonempty := Finset.insert_nonempty _ _
  have z : A.max' m < d := (Finset.mem_insert.mp (A.max'_mem m)).elim
    (fun e => e.trans_lt L.1) (fun h => (Finset.mem_filter.mp h).2)
  obtain ⟨b,u,h,_,T⟩ := L.2 _ z
  have B (a) (j : a ∈ F) (l : a < d) : a < b :=
    (A.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨j,l⟩))).trans_lt u
  let f := Function.update (Function.update id d b) p d
  have K (a) (l : a < d) : f a = a := by simp [f,(l.trans w.lt).ne,l.ne]
  have J : f d = b := by simp [f,w.lt.ne]
  have P : f p = d := Function.update_self ..
  have D (a) (i : a ∈ F) := s.le_of_lt (low _ i)
  have V (a) (i : a ∈ F) (l : a < p) : f a < d := by
    rcases (w.le_of_lt l).eq_or_lt with rfl|t
    exacts [J.trans_lt h,(K _ t).trans_lt t]
  have O : OrderOn F f := by
    intro a i z j l
    rcases (D _ j).eq_or_lt with rfl|b
    · exact (V _ i l).trans_eq P.symm
    have y := l.trans_le (w.le_of_lt b)
    rw [K _ y]
    rcases (w.le_of_lt b).eq_or_lt with rfl|m
    exacts [(B _ i y).trans_eq J.symm,l.trans_eq (K _ m).symm]
  refine ⟨f,O,fun z _ h => (no_bottom hreg z h).elim,?_,?_,?_⟩
  · intro i j u
    interval_cases i
    exacts [K _ g,P,(lt_irrefl r (low _ u)).elim]
  · intro z i
    change f z < r
    rcases (D _ i).eq_or_lt with rfl|l
    exacts [P.trans_lt (w.lt.trans s.lt),(V _ i l).trans (w.lt.trans s.lt)]
  exact fun _ _ _ e m => L.first_keep v k w h
    (Reach.lower T.top.1 (h.le.trans w.le) v) O D B (fun _ _ => K _) J P e m

theorem RegionLimit.not_region (L : RegionLimit q d t S) (v : d < t) (k : t < S) :
    ¬Region d t S := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder d
  obtain ⟨r,s⟩ := exists_covBy_of_noMaxOrder p
  have h := le_of_not_gt (w.2 v)
  have j := h.trans_lt k
  have u := (le_of_not_gt (s.2 j)).lt_of_ne fun e =>
    JointPinsStageTwoTest.stageOne_not_covBy hreg p (e ▸ s)
  have M := L.first_move hreg h k w s
  intro T
  exact lt_irrefl d (T.over M.2 u (i:=1) (by decide) w.lt h)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RegionLimit.first_move
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RegionLimit.not_region
