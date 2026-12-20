import LogicUnity.CrossRepo.JointPinsClosureQuietAdvance

/-!
# Successor closure at a quiet limit of levels reaching a level

The two-point test forces the image of the successor below the terminal
level of the reach. This allows insertion throughout every copied diagram.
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


theorem StartReach.close_quiet (T : StartReach (o) q p t) (L : LimitOfTops q)
    (Z : Quiet q a) (nz : o < q) (V : FixedParam a q) (l : p < a) : FixedParam a p := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨d,w⟩ := exists_covBy_of_noMaxOrder t
  intro b u
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j k g
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact l
  · intro i j k g
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact l.trans_le u
  · intro i j
    interval_cases i
    exacts [le_rfl,u]
  intro F low
  let G := insert q (insert p F)
  have Q : q ∈ G := by simp [G]
  have P : p ∈ G := by simp [G]
  have z : F ⊆ G := fun _ m => by simp [G,m]
  obtain ⟨f,H⟩ := exists_posCopy (a:=a) (p:=p)
    (fun _ k => V.mono_left (T.next.le_of_lt k)) ⟨q,T.next.lt⟩ G
  have k := H.fix _ Q T.next.lt
  have R : Reach (f q) (f p) :=
    H.keep _ _ _ (T.high.lower T.next.le T.end_le) (fun _ _ => ⟨Q,P⟩)
  rw [k] at R
  have v : f p ≤ t := le_of_not_gt fun z =>
    (T.next.le.trans T.end_le).not_gt (Level.above T.lvl R le_rfl z)
  have m := update_order T.next H.mono Q P k
  refine ⟨Function.update f p p,fun _ j _ d => m _ (z j) _ (z d),?_,?_,?_,?_⟩
  · intro r v h
    exact (Function.update_of_ne (show r < p from h).ne _ _).trans (H.fix _ (z v) h)
  · intro i j d
    interval_cases i
    · exact Function.update_self _ _ _
    exact (lt_irrefl b (low _ d)).elim
  · intro r v
    by_cases h : r = p
    · subst r; simpa [cons] using l
    rw [Function.update_of_ne h]
    exact H.bound _ (z v)
  intro m X Y e on'
  have M : On G m X Y := fun _ j => ⟨z (on' _ j).1,z (on' _ j).2⟩
  exact T.keep hreg e M H Q P k (v.trans_lt w.lt)
    (T.insert_quiet hreg L Z nz w (H.keep _ _ _ e M) (H.bound _ (M _ le_rfl).2))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.close_quiet
