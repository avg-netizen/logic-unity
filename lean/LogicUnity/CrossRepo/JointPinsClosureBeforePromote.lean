import LogicUnity.CrossRepo.JointPinsClosureMovingInterval

/-!
# Responses fixing the anchor up to the first level after the last mover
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


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}

theorem FixThrough.lock (T : FixThrough a n x y) (e : E n x y)
    (h : i < n) (l : x i ≤ a) : x i = y i := by
  classical
  refine (e.shape.le _ h.le).eq_or_lt.resolve_right ?_
  intro g
  have k := e.shape.right _ _ h le_rfl
  let F : Finset Ω := {x i, y i}
  obtain ⟨f,H,L⟩ := T F (by
    intro z m
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with rfl|rfl
    exacts [g.trans k,k])
  have X : x i ∈ F := by simp [F]
  have Y : y i ∈ F := by simp [F]
  exact (L _ X l).ge.not_gt ((H.mono _ X _ Y g).trans_eq (H.pin _ h.le Y))

variable (D : MovingInterval hreg q d a p c t δ b r u w v)
include D

theorem MovingInterval.levels (z : j < u) :
    ∃ h, j ≤ h ∧ a < h ∧ h < u ∧ PrefixLevel a h ∧ ¬AnyMotion (o) d h := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have P : p < u := (le_of_not_gt (D.band.step.2 (D.start hreg))).lt_of_ne (by
    intro e
    exact D.first.1.ne (D.stuck.quiet_at hreg D.motion (D.low.trans D.band.high)
      _ _ _ D.first.2 e 1 (by decide) D.stuck.limit.1.le))
  obtain ⟨h,A,J,L⟩ := missing_age hreg
    (D.band.step.lt.trans_le (le_max_right j p)) (max_lt z P).le (D.no_age hreg (max_lt z P))
  obtain ⟨X,Z⟩ := max_le_iff.mp A
  have Y := D.band.step.lt.trans_le Z
  by_cases N : AnyMotion (o) d h
  · obtain ⟨s,F⟩ := exists_covBy_of_noMaxOrder h
    obtain ⟨_,M⟩ := N
    have P (W : AnyMotion (o) d s) (V : s ≤ t) : False := by
      obtain ⟨_,T⟩ := W
      exact M.1.ne (D.stuck.quiet_at hreg T V _ _ _ (M.trim F).2 rfl 1
        (by decide) D.stuck.limit.1.le)
    have k := le_of_not_gt (F.2 J)
    have l := (k.trans D.low).trans D.band.high
    exact ⟨s,X.trans F.le,Y.trans F.lt,k.lt_of_ne fun E =>
      P (E.symm ▸ (show AnyMotion (o) d u from ⟨_,D.motion⟩)) l,L.next F,fun W => P W l⟩
  exact ⟨h,X,Y,J,L,N⟩

theorem MovingInterval.promote (g : w < v)
    (e : E n x y) (V : y n < δ) (l : r < y n) (W : ∀ z < y n, z ≤ v)
    (h : i < n) (Y : a ≤ y i) (B : b ≤ y i ∨ y n ≤ c)
    (N : Marked (Response n x y E E) (y n) d d) :
    a ≤ x i ∧ FixThrough a n x y := by
  have k := (W _ (e.shape.right _ _ h le_rfl)).trans (D.long hreg g)
  have z := (e.shape.le _ h.le).trans k
  have X := D.stuck.limit.floor e V h (D.first.1.le.trans Y) (k.trans D.band.high)
  have A : a ≤ x i := le_of_not_gt fun s =>
    (s.trans_le Y).ne (D.band.first.hold hreg e
      ((D.layer.lt.trans D.next.hi).trans l).le V h X s N).1
  refine ⟨A,D.band.post_promote_aux hreg D.stuck D.prior D.first D.next
    D.layer.lt e V l h A B k ?_⟩
  rcases lt_or_ge (x i) b with J|J
  · exact (D.band.finite_touch hreg D.stuck e V h A z
      ((D.layer.all _ J).resolve_left A.not_gt) N).2
  exact D.band.short_fixed hreg D.stuck D.prior D.first D.layer D.next
    (D.brief hreg) D.upper D.high (fun _ j => W _ (j.trans_le (e.shape.le _ le_rfl)))
    e V l h J z N

theorem MovingInterval.promote_below (g : w < v) (A : a < j) (J : ¬AnyMotion (o) d j)
    (e : E n x y) (V : y n < δ) (l : j < y n) (W : y n ≤ v)
    (h : i < n) (Y : a ≤ y i) (B : x i ≤ j)
    (N : Marked (Response n x y E E) (y n) d d) :
    a ≤ x i ∧ FixThrough a n x y := by
  have k := ((e.shape.right _ _ h le_rfl).le.trans W).trans (D.long hreg g)
  rcases lt_or_ge j b with z|z
  · have X := D.stuck.limit.floor e V h (D.first.1.le.trans Y) (k.trans D.band.high)
    have H : a ≤ x i := le_of_not_gt fun s =>
      (s.trans_le Y).ne (D.band.first.hold hreg e (A.trans l).le V h X s N).1
    exact ⟨H,D.band.finite_promote hreg D.stuck e V h
      ((D.layer.all _ (B.trans_lt z)).resolve_left H.not_gt) k N⟩
  have s := z.lt_of_ne fun E => J ⟨_,E ▸ D.next⟩
  have R := le_of_not_gt ((D.stuck.immediate hreg D.next).2 s)
  exact D.promote hreg g e V (R.trans_lt l) (fun _ h => h.le.trans W) h Y
    (.inr (W.trans (D.long hreg g))) N

theorem MovingInterval.lock (H : PrefixLevel a j) (k : j < u)
    (e : E n x y) (T : FixThrough a n x y) (l : j < y n)
    (h : i < n) (p : x i ≤ j) : x i = y i := by
  rcases lt_or_ge a (x i) with z|z
  · exact (e.shape.le _ h.le).eq_or_lt.resolve_right fun s =>
      D.no_over hreg k H _ _ _ (T.relative_motion e h z s) p l
  exact T.lock e h z

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FixThrough.lock
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.levels
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.promote
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.promote_below
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.lock
