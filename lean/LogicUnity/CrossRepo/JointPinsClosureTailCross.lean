import LogicUnity.CrossRepo.JointPinsClosureTailFix

/-!
# Clipping a positive copy with the moving origin fixed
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

open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

omit [WellFoundedLT Ω] in
theorem fixed_above (P : OrderOn F f) (B : b ∈ F) (X : f b = b)
    (A : a ∈ F) : b ≤ f a ↔ b ≤ a := by
  constructor
  · exact fun v => le_of_not_gt fun h => ((P _ A _ B h).trans_eq X).not_ge v
  intro h
  exact h.eq_or_lt.elim (fun r => X.ge.trans_eq (congrArg f r))
    (fun r => X.ge.trans (P _ B _ A r).le)

omit [WellFoundedLT Ω] in
theorem restored_above (X : f b = b) (H : b ≤ a) : restoreThrough b f a = f a := by
  rcases H.eq_or_lt with rfl|h
  exacts [(show restoreThrough b f _ = _ from if_pos le_rfl).trans X.symm,if_neg h.not_ge]

theorem GuardTail.clip_row (U : QuietObstruction q d t δ) (D : GuardTail d b t δ)
    (M : AnyMotion (o) d b) (e : E n x y) (m : On F n x y)
    (P : PosCopy s' d F f) (A : d ∈ F) (B : b ∈ F) (X : f d = d) (Y : f b = b)
    (s : i < n) (H : b ≤ y i) (R : Reach b (f (y n))) (V : f (y n) ≤ t) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  have Q := P.keep _ _ _ e m
  have O := restore_order P.mono B Y.ge
  have u := (fixed_above P.mono B Y (m _ s.le).2).mpr H
  have v := H.trans_lt (e.shape.right _ _ s le_rfl)
  have g := Q.shape.right _ _ s le_rfl
  have K := V.trans_lt U.base.bound
  have W := g.le.trans V
  by_cases N : Marked (Response n (f ∘ x) (f ∘ y) E E) (f (y n)) d d
  · have L := (fixed_above P.mono B Y (m _ s.le).1).mp
      (D.floor Q K s u W (R.lower u g.le) N)
    have J := L.trans_lt (e.shape.left _ _ s le_rfl)
    have G (a) (r : a ≤ n) (h : x a < b) : x a = y a := by
      have Z := D.before Q K s u W (R.lower u g.le) N r
        ((P.mono _ (m _ r).1 _ B h).trans_eq Y)
      exact (e.shape.le _ r).eq_or_lt.resolve_right fun p => (P.mono _ (m _ r).1 _ (m _ r).2 p).ne Z
    by_cases C' : ∃ a < n, d ≤ x a ∧ x a < b
    · obtain ⟨a,p,r,h⟩ := C'
      exact replace_low e m P.mono B Y D.low J.le G
        (fun _ z => D.fix_prior hreg U M Q s R u V N p
          ((fixed_above P.mono A X (m _ p.le).1).mpr r)
          ((P.mono _ (m _ p.le).1 _ B h).trans_eq Y) z)
    have F₁ (a) (r : a ≤ n) : f (x a) = restoreThrough b f (x a) := by
      rcases lt_or_ge (x a) b with h|h
      · have z := r.lt_of_ne fun t => h.not_ge (J.le.trans_eq (congrArg x t).symm)
        have l := lt_of_not_ge fun g => C' ⟨_,z,g,h⟩
        exact (P.fix _ (m _ r).1 l).trans (show restoreThrough b f (x a) = _ from if_pos h.le).symm
      exact (restored_above Y h).symm
    refine Q.congr F₁ ?_
    intro a r
    rcases lt_or_ge (x a) b with h|h
    · simpa only [Function.comp_apply,← G a r h] using F₁ a r
    exact (restored_above Y (h.trans (e.shape.le _ r))).symm
  have Z := QuietObstruction.exceptional hreg U Q K s (D.low.le.trans u) W N
  have T := QuietObstruction.direct hreg U Z.motion V
  have K' := U.immediate hreg Z.motion
  have y' := restored_above Y H
  have n' := restored_above Y v.le
  have G (a) (r : a ∈ F) : d ≤ f a → d ≤ restoreThrough b f a := by
    intro l
    unfold restoreThrough
    split
    exacts [(fixed_above P.mono A X r).mp l,l]
  refine DirectPin.universal (j:=d) ?_ (image_shape e.shape O m) ?_ s
    (G _ (m _ s.le).1 Z.lower) ?_ ?_
  · simp only [Function.comp_apply,y',n']
    exact T
  · simp only [Function.comp_apply,y',n']
    exact K'
  · have a := le_of_not_gt fun r => (X.symm.trans_lt (P.mono _ A _ (m _ (Nat.zero_le _)).1 r)).not_ge Z.anchor
    exact (show restoreThrough b f _ = _ from if_pos (a.trans D.low.le)).le.trans a
  intro a p r
  obtain ⟨E',L⟩ := Z.prior _ p r
  have a' := (e.shape.le _ p.le).eq_or_lt.resolve_right fun h =>
    (P.mono _ (m _ p.le).1 _ (m _ p.le).2 h).ne E'
  have r' := lt_of_not_ge fun h => L.not_ge ((fixed_above P.mono A X (m _ p.le).2).mpr h)
  exact ⟨congrArg _ a',(show restoreThrough b f _ = _ from if_pos (r'.le.trans D.low.le)).trans_lt r'⟩

#print axioms fixed_above
#print axioms GuardTail.clip_row

end LogicUnity.CrossRepo.JointPinsClosure
