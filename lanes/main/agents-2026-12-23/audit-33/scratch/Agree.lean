import LogicUnity.CrossRepo.RoadCrossRootMainCoitAgreeNormal
import LogicUnity.CrossRepo.RoadCrossRootMainCoitWeak

/-! Audit 33, part 3. The hypotheses of `agree_club` and `pred_notin` are met by the structures of `exists_level_card` (also for two different κ);
those of `measure_unique_explicit` by normal measures on all subsets. -/

namespace Audit33
open Cardinal Ordinal Set
open LogicUnity LogicUnity.CrossRepo.MainCoitPart LogicUnity.CrossRepo.MainCoitPart.Stg
open LogicUnity.CrossRepo.MainCoit (Stage clubs)
open Rel Str
universe u

/-- Both theorems for the structures of the game. -/
theorem met {κ κ' : Cardinal.{u}} (h : ℵ₀ < κ) (h' : ℵ₀ < κ') (hyp : ∀ δ < (Order.succ κ).ord, Answers κ.ord.ToType δ)
    (hyp' : ∀ δ < (Order.succ κ').ord, Answers κ'.ord.ToType δ) {θ : Cardinal.{u}} (r : θ.IsRegular) (hθ : κ < θ) (hθ' : κ' < θ) :
    ∃ (A : Type u) (_ : LinearOrder A) (_ : WellFoundedLT A) (c : A) (hE : Ample (typeLT A)) (V : Set ZFSet.{u}) (H : NormalAt V (place c) (typeLT A))
      (B : Type u) (_ : LinearOrder B) (_ : WellFoundedLT B) (c' : B) (hE' : Ample (typeLT B)) (V' : Set ZFSet.{u}) (H' : NormalAt V' (place c') (typeLT B))
      (_ : ∀ a : Stage θ, WellFoundedLT (OI hE H (Iio a))) (_ : ∀ a : Stage θ, WellFoundedLT (OI hE' H' (Iio a))),
      place c = κ.ord ∧ place c' = κ'.ord ∧
      (∃ C, LogicUnity.CrossRepo.MainCoit.ClubIn θ C ∧ ∀ a : Stage θ, place a ∈ C → kp hE H a = place a ∧ kp hE' H' a = place a ∧
        ∀ d ≤ dl hE H a, d ≤ dl hE' H' a → Lev (vv hE H a) d = Lev (vv hE' H' a) d) ∧
      ∀ a b : Stage θ, a < b → ¬ ∃ u ∈ Lev (vv hE H b) (dl hE H b), ∀ y, y ∈ u ↔ y ∈ vv hE H a := by
  obtain ⟨A, _, _, c, hE, V, H, e, s, wf, -⟩ := exists_level_card h hyp
  obtain ⟨B, _, _, c', hE', V', H', e', s', wf', -⟩ := exists_level_card h' hyp'
  have w (a : Stage θ) : WellFoundedLT (OI hE H (Iio a)) := wf_ord hE H _ (wf _)
  have w' (a : Stage θ) : WellFoundedLT (OI hE' H' (Iio a)) := wf_ord hE' H' _ (wf' _)
  have hA : #A < θ := by
    have := lt_ord.mp s; rw [card_type] at this; exact (Order.lt_succ_iff.mp this).trans_lt hθ
  have hB : #B < θ := by
    have := lt_ord.mp s'; rw [card_type] at this; exact (Order.lt_succ_iff.mp this).trans_lt hθ'
  obtain ⟨C, hC, k⟩ := agree_club hE H hE' H' r (h.trans hθ) hA hB
  exact ⟨A, _, _, c, hE, V, H, B, _, _, c', hE', V', H', w, w', e, e', ⟨C, hC, fun a ha => ⟨(k a ha).1, (k a ha).2.1, (k a ha).2.2.2⟩⟩,
    fun a b l => pred_notin hE H l⟩

#print axioms met
#print axioms one_measure
#print axioms measure_unique_explicit
#print axioms unique_of_common
#check @stV_lev
#check @measure_unique_explicit
end Audit33
