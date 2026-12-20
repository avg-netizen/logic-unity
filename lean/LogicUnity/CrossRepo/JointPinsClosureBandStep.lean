import LogicUnity.CrossRepo.JointPinsClosureBandReset

/-!
# Extending the fixed segment in every response

Induction on the ceiling of the test rows extends alignment by
one successor. The smaller ceiling is precisely the current roof,
since every copied value lies strictly below it.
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

theorem StartReach.next_aligned (T : StartReach (o) q p t)
    (A : Aligned a t c) (D : Immobile q a c)
    (w : a ⋖ r) (v : r ≤ t) (g : q < r) (B : (Set.Icc q a).Finite) :
    Aligned r t c := by
  classical
  suffices main : ∀ b ≤ c, Aligned r t b from main _ le_rfl
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro u n x y e l i j z h F low
    have W := l.trans_le u
    have O := e.shape.right _ _ j le_rfl
    let G := insert q (insert a (insert r (insert (y i) F)))
    have Q : q ∈ G := by simp [G]
    have P : a ∈ G := by simp [G]
    have R : r ∈ G := by simp [G]
    have Y : y i ∈ G := by simp [G]
    have K : F ⊆ G := fun _ m => by simp [G,m]
    obtain ⟨f,H,M⟩ := A n _ _ e W i j (w.lt.trans z) h G (by
      intro s m
      simp only [G,Finset.mem_insert] at m
      rcases m with rfl|rfl|rfl|rfl|m
      exacts [g.trans (z.trans O),w.lt.trans (z.trans O),z.trans O,O,low _ m])
    have V : PosCopy (x n) r G f :=
      ⟨H.mono,fun _ m k => M _ m (w.le_of_lt k),H.bound,H.keep⟩
    have k := M _ P le_rfl
    have fr := le_of_not_gt (w.2 (k.ge.trans_lt (H.mono _ P _ R w.lt)))
    have ft := (H.mono _ R _ Y z).le.trans
      ((H.pin _ j.le Y).le.trans ((e.shape.le _ j.le).trans h))
    have U := update_order w H.mono P R k
    refine ⟨Function.update f r r,⟨fun _ b _ l => U _ (K b) _ (K l),?_,?_,?_,?_⟩,?_⟩
    · intro s m b
      by_cases Z : s = r
      · simp [Z]
      rw [Function.update_of_ne Z]
      exact H.fix _ (K m) b
    · intro s m b
      by_cases Z : y s = r
      · have s' := m.lt_of_ne (fun e =>
          (lt_irrefl _) ((low _ b).trans_eq (congrArg y e.symm)))
        rw [Z,Function.update_self,(A.rigid T.lvl w v e W s').mpr Z]
      rw [Function.update_of_ne Z]
      exact H.pin _ m (K b)
    · intro s m
      by_cases Z : s = r
      · rw [Z,Function.update_self]; exact fr.trans_lt (H.bound _ R)
      rw [Function.update_of_ne Z]
      exact H.bound _ (K m)
    · intro m X Y e' mem
      have J : On G m X Y := fun _ j => ⟨K (mem _ j).1,K (mem _ j).2⟩
      have L := (H.bound _ (J _ le_rfl).2).trans_le (e.shape.le _ le_rfl)
      exact T.keep_band hreg A D w v g B e' ((low _ (mem _ le_rfl).2).trans W)
        J V Q fr ft ((ih _ l W.le).ready (H.keep _ _ _ e' J) L)
    intro s m h
    rcases h.eq_or_lt with h|h
    · simp [h]
    rw [Function.update_of_ne h.ne]
    exact V.fix s (K m) h

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.next_aligned
