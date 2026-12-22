import LogicUnity.CrossRepo.JointPinsClosureTwinGuard

/-!
# Preserving both exceptional rows when restoring a prefix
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

theorem RootException.restore (X : RootException z' a n x y i)
    (s : i < n) (e : E n x y) (m : On F n x y) (P : OrderOn F f)
    (K : u ∈ F) (H : u ≤ f u) (L : a ≤ u)
    (h : u < y i) (W : f (y i) ⋖ f (y n)) (T : DirectPin a (f (y i)) (f (y n))) :
    E n (restoreThrough u f ∘ x) (restoreThrough u f ∘ y) := by
  have Y : restoreThrough u f (y i) = f (y i) := if_neg h.not_ge
  have V : restoreThrough u f (y n) = f (y n) :=
    if_neg (h.trans (e.shape.right _ _ s le_rfl)).not_ge
  refine X.copy s e m (restore_order P K H) (fun _ _ v => if_pos (v.trans L))
    ?_ (by rwa [Y,V]) (by rwa [Y,V])
  intro z r g
  unfold restoreThrough
  split
  · exact g
  next l => exact L.trans (H.trans (P _ K _ r (lt_of_not_ge l)).le)

variable (U : QuietObstruction q d t δ) (D : TwinGuard (botElem hreg) d b j k l t δ)
include hreg U D

theorem TwinGuard.exception_copy
    (e : E n x y) (m : On F n x y) (P : PosCopy s' b F f)
    (A : d ∈ F) (B : b ∈ F) (Z : f b = b)
    (K : u ∈ F) (H : u ≤ f u) (L : b ≤ u)
    (V : y n ≤ l) (Y : f (y n) ≤ t) (s : i < n) (g : j ≤ y i) (h : u < y i)
    (X : ¬(Marked (Response n x y E E) (y n) d d ∧ Marked (Response n x y E E) (y n) b b)) :
    E n (restoreThrough u f ∘ x) (restoreThrough u f ∘ y) := by
  have r := (e.shape.right _ _ s le_rfl).le.trans V
  have G := (D.pin.lt.trans_le g).le
  have δ' := (V.trans D.bound).trans_lt U.base.bound
  have w := (L.trans H).trans_lt (P.mono _ K _ (m _ s.le).2 h)
  by_cases M : Marked (Response n x y E E) (y n) d d
  · have R := reach_trans D.pin.reach (D.reach.lower g r)
    obtain ⟨W,T⟩ := D.tail.exception hreg U D.stop e δ' s G (r.trans D.bound) R M
      (fun a => X ⟨M,a⟩)
    have Q := (D.tail.pin hreg U D.moves T.motion W (r.trans D.bound) R).map P B
      (m _ s.le).2 (m _ le_rfl).2
    rw [Z] at Q
    exact T.restore s e m P.mono K H L h (D.immediate hreg U Q w Y) Q
  have T := QuietObstruction.exceptional hreg U e δ' s (D.pin.low.le.trans G) (r.trans D.bound) M
  have Q := (QuietObstruction.direct hreg U T.motion (V.trans D.bound)).map P A
    (m _ s.le).2 (m _ le_rfl).2
  rw [P.fix _ A D.pin.low] at Q
  have W := Q.motion ((botElem_le hreg _).trans_lt U.limit.1) (D.pin.low.trans w)
  exact T.restore s e m P.mono K H (D.pin.low.le.trans L) h (U.immediate hreg W) Q

def TwinFix (d b j k c : Ω) :=
  ∀ ⦃n : ℕ⦄ ⦃x y : ℕ → Ω⦄ ⦃i : ℕ⦄, E n x y → k < y n → y n < c → i < n →
    j ≤ y i → Marked (Response n x y E E) (y n) d d →
    Marked (Response n x y E E) (y n) b b → RootPin b k n x → FixThrough k n x y

theorem TwinGuard.keep
    (e : E n x y) (m : On F n x y) (P : PosCopy s' b F f)
    (A : d ∈ F) (B : b ∈ F) (Z : f b = b)
    (K : k ∈ F) (H : k ≤ f k)
    (T : y n ≤ l) (V : f (y n) ≤ l) (W : y n < c) (I : TwinFix d b j k c) :
    E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y) := by
  rcases le_or_gt (y n) k with h|h
  · have Y (i) (g : i ≤ n) : y i ≤ k := g.eq_or_lt.elim
      (fun z => (congrArg y z).le.trans h) (fun z => (e.shape.right _ _ z le_rfl).le.trans h)
    exact e.congr (fun _ g => (show restoreThrough k f _ = _ from
      if_pos ((e.shape.le _ g).trans (Y _ g))).symm)
      (fun _ g => (show restoreThrough k f _ = _ from if_pos (Y _ g)).symm)
  by_cases X : ∃ i < n, j ≤ y i
  · obtain ⟨i,s,g⟩ := X
    by_cases M : Marked (Response n x y E E) (y n) d d ∧ Marked (Response n x y E E) (y n) b b
    · exact keep_root_pin hreg e m P K H h (D.row e T s g M.1 M.2).2 (I e h W s g M.1 M.2)
    have W' : k < y i := by
      have δ' := (T.trans D.bound).trans_lt U.base.bound
      have v := (e.shape.right _ _ s le_rfl).le.trans T
      have w := v.trans D.bound
      have r := D.pin.lt.le.trans g
      suffices a : y i ⋖ y n by
        rcases g.eq_or_lt with t|t
        · exact (a.2 (t.symm.trans_lt D.step.lt) h).elim
        exact (le_of_not_gt (D.step.2 t)).lt_of_ne fun t' => by
          have Q : AnyMotion (o) d (y i) := by
            by_cases N : Marked (Response n x y E E) (y n) d d
            · have R := reach_trans D.pin.reach (D.reach.lower g v)
              have Y := D.tail.exception hreg U D.stop e δ' s r w R N (fun m => M ⟨N,m⟩)
              exact (D.tail.pin hreg U D.moves Y.2.motion Y.1 w R).active hreg D.moves Y.2.motion.1
            exact ⟨_,(QuietObstruction.exceptional hreg U e δ' s (D.pin.low.le.trans r) w N).motion⟩
          exact QuietObstruction.safe_succ hreg U (D.pin.active hreg D.moves) D.step
            (D.high.trans D.bound) (t'.symm ▸ Q)
      by_cases N : Marked (Response n x y E E) (y n) d d
      · exact (D.tail.exception hreg U D.stop e δ' s r w
          (reach_trans D.pin.reach (D.reach.lower g v)) N (fun m => M ⟨N,m⟩)).1
      exact U.immediate hreg (QuietObstruction.exceptional hreg U e δ' s (D.pin.low.le.trans r) w N).motion
    exact D.exception_copy hreg U e m P A B Z K H (D.pin.lt.le.trans D.step.le)
      T (V.trans D.bound) s g W' M
  push Not at X
  have L := H.trans_lt (P.mono _ K _ (m _ le_rfl).2 h)
  exact restore_lower ((FiniteLayer.base _).next D.step) e m h X
    (D.reach.lower (D.step.le.trans h.le) T) (D.reach.lower (D.step.le.trans L.le) V) L
    (restore_order P.mono K H) (P.keep _ _ _ e m) K H P.mono

#print axioms RootException.restore
#print axioms TwinGuard.exception_copy
#print axioms TwinGuard.keep

end LogicUnity.CrossRepo.JointPinsClosure
