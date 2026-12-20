import LogicUnity.CrossRepo.JointPinsClosureSteps

/-!
# Alignment at the intervening limits

A finite test strictly below a limit is covered by some preceding
successor. To fix the limit as well, one can normally align at
its successor. If that successor is the proper pin in the row,
the test for the limit leaves exactly one possible value.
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


variable {i : ℕ} {F : Finset Ω}

include hreg in
theorem AlignedSteps.strict (Y : AlignedSteps q a t c)
    (K : ¬ Step a) (g : q < a) (e : E n x y) (b : y n < c)
    (j : i < n) (h : a < y i) (l : y i ≤ t)
    (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ ∀ z ∈ F, z < a → f z = z := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  let B := insert q (F.filter (· < a))
  have m : B.Nonempty := Finset.insert_nonempty _ _
  have d : B.max' m < a := (Finset.mem_insert.mp (B.max'_mem m)).elim
    (fun r => r.trans_lt g) (fun j => (Finset.mem_filter.mp j).2)
  obtain ⟨u,w⟩ := exists_covBy_of_noMaxOrder (B.max' m)
  have v : u ≤ a := le_of_not_gt (w.2 d)
  have G := (B.le_max' _ (Finset.mem_insert_self _ _)).trans_lt w.lt
  have s : u < a := v.lt_of_ne fun eq => K ⟨_,eq ▸ w⟩
  obtain ⟨f,H,V⟩ := Y _ G ⟨_,w⟩ v _ _ _ e b i j (s.trans h) l F low
  exact ⟨f,H,fun _ m h => V _ m ((B.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨m,h⟩))).trans w.le)⟩

include hreg in
theorem AlignedSteps.at_limit (Y : AlignedSteps q a t c)
    (G : Guarded q a) (r : Ω) (h : q < r) (v : r ≤ a)
    (K : ¬ Step r) (U : ∀ b, r ⋖ b → b ≤ a) :
    Aligned r t c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro n x y e b i j k u F low
  obtain ⟨s,w⟩ := exists_covBy_of_noMaxOrder r
  rcases (le_of_not_gt (w.2 k)).eq_or_lt with H|H
  · obtain ⟨W,m,D⟩ := (G _ h v).test w
    let B := insert q (insert r (insert s (W ∪ F)))
    have Q : q ∈ B := by simp [B]
    have R : r ∈ B := by simp [B]
    have P : y i ∈ B := by simp [B,H]
    have M : F ⊆ B := fun _ g => by simp [B,g]
    have Z := e.shape.right _ _ j le_rfl
    obtain ⟨f,H',L⟩ := (Y.restrict v).strict hreg K h e b j k u (F:=B) (by
      intro z m'
      simp only [B,Finset.mem_insert,Finset.mem_union] at m'
      rcases m' with rfl|rfl|rfl|m'|m'
      exacts [h.trans (k.trans Z),k.trans Z,H.trans_lt Z,
        (m _ m').trans_lt (H.trans_lt Z),low _ m'])
    have J : PosCopy (x n) (x 0) B f := ⟨H'.mono,H'.fix,H'.bound,H'.keep⟩
    have d := D _ (fun _ g => by simp [B,g]) _ _ _ J (L _ Q h)
    have l := (H'.mono _ R _ P k).trans_le
      ((H'.pin _ j.le P).le.trans ((e.shape.le _ j.le).trans_eq H.symm))
    have V := J.restrict M
    refine ⟨f,⟨V.mono,V.fix,fun _ k j => H'.pin _ k (M j),V.bound,V.keep⟩,?_⟩
    intro z p g
    rcases g.eq_or_lt with rfl|g
    exacts [le_antisymm (w.le_of_lt l) d,L _ (M p) g]
  obtain ⟨f,H',D⟩ := Y _ (h.trans w.lt) ⟨_,w⟩ (U _ w) _ _ _ e b i j H u F low
  exact ⟨f,H',fun _ m k => D _ m (k.trans w.le)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.AlignedSteps.at_limit
