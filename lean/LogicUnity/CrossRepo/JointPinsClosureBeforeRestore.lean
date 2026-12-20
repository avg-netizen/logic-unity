import LogicUnity.CrossRepo.JointPinsClosureBeforePromote

/-!
# Restoring a nonmoving prefix level inside the band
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

def RestoreBelow (z q d a j t δ v l : Ω) : Prop :=
  ∀ F f, WideCopy z q d j t δ l F f → a ∈ F →
    (∀ x ∈ F, x ≤ a → f x = x) → (∀ x ∈ F, x ≤ v) →
    PosCopy l j F (restoreThrough j f)

variable (D : MovingInterval hreg q d a p c t δ b r u w v)
include D

theorem MovingInterval.untouched (g : w < v) (A : a < j) (L : PrefixLevel a j)
    (P : WideCopy (o) q d j t δ l F f) (H : ∀ z ∈ F, z ≤ a → f z = z)
    (W : ∀ z ∈ F, z ≤ v) (V : ∀ z < l, z ≤ v)
    (e : E n x y) (m : On F n x y) (Y : j < y n)
    (N : ∀ i < n, x i ≤ j → y i < a) :
    E n (restoreThrough j f ∘ x) (restoreThrough j f ∘ y) := by
  by_cases K : a ≤ x n ∧ x n ≤ j
  · have Z := P.raised.trans_lt (P.copy.mono _ P.cut _ (m _ le_rfl).2 Y)
    exact restore_terminal e K.1 K.2 Y
      (fun _ i => N _ i ((e.shape.left _ _ i le_rfl).le.trans K.2))
      (Reach.lower D.band.top.1 (A.trans Y).le ((W _ (m _ le_rfl).2).trans (D.long hreg g)))
      (Reach.lower D.band.top.1 (A.trans Z).le
        ((V _ (P.copy.bound _ (m _ le_rfl).2)).trans (D.long hreg g)))
      Z (fun k R => Y.not_ge (L.blocks (R.param k) K.2))
  have J (z) (p : z ∈ F) (h : z ≤ j → z < a) : f z = restoreThrough j f z := by
    by_cases k : z ≤ j
    · exact (H _ p (h k).le).trans (show restoreThrough j f z = z from if_pos k).symm
    exact (show restoreThrough j f z = f z from if_neg k).symm
  refine (P.copy.keep _ _ _ e m).congr ?_ ?_
  · intro i h
    refine J _ (m _ h).1 ?_
    intro k
    rcases h.eq_or_lt with rfl|h
    exacts [lt_of_not_ge fun t => K ⟨t,k⟩,(e.shape.le _ h.le).trans_lt (N _ h k)]
  intro i h
  refine J _ (m _ h).2 ?_
  intro k
  exact N _ (h.lt_of_ne fun r => Y.not_ge (r ▸ k)) ((e.shape.le _ h).trans k)

theorem MovingInterval.restore_one (g : w < v) (A : a < j) (J : j < u) (L : PrefixLevel a j)
    (N : ¬AnyMotion (o) d j) (V : ∀ z < l, z ≤ v)
    (I : ∀ n (x y : ℕ → Ω), E n x y → x 0 = a → y 0 = a →
      j < x n → y n < l → FixThrough j n x y) :
    RestoreBelow (o) q d a j t δ v l := by
  intro F f P X H W
  have h := P.raised.trans_lt (P.copy.bound _ P.cut)
  have k := A
  refine ⟨restore_order P.copy.mono P.cut P.raised,fun _ _ l => if_pos l.le,?_,?_⟩
  · intro z m
    rcases le_or_gt z j with s|s
    · exact (show restoreThrough j f z = z from if_pos s).trans_lt (s.trans_lt h)
    exact (show restoreThrough j f z = f z from if_neg s.not_ge).trans_lt (P.copy.bound _ m)
  intro n x y e m
  rcases le_or_gt (y n) j with Y|Y
  · have B (i) (s : i ≤ n) : y i ≤ j := s.eq_or_lt.elim
      (fun k => (congrArg y k).le.trans Y) (fun k => (e.shape.right _ _ k le_rfl).le.trans Y)
    exact e.congr (fun _ s => (show restoreThrough j f _ = _ from
      if_pos ((e.shape.le _ s).trans (B _ s))).symm)
      (fun _ s => (show restoreThrough j f _ = _ from if_pos (B _ s)).symm)
  by_cases R : ∃ i < n, x i ≤ j ∧ a ≤ y i
  · obtain ⟨i,s,B,U⟩ := R
    have v' := W _ (m _ le_rfl).2
    by_cases M : Marked (Response n x y E E) (y n) d d
    · obtain ⟨Z,T⟩ := D.promote_below hreg g A N e (P.src _ (m _ le_rfl).2) Y v' s U B M
      have G : j < x n := lt_of_not_ge fun t =>
        Y.not_ge (L.blocks (T.age e (Z.trans_lt (e.shape.left _ _ s le_rfl))) t)
      have R0 : x 0 ≤ j := (Nat.zero_le i).eq_or_lt.elim
        (fun t => (congrArg x t).le.trans B) (fun t => (e.shape.left _ _ t s.le).le.trans B)
      refine mapped_suffix hreg P.copy e m T X P.cut k.le P.raised G R0
        (fun _ l => D.lock hreg L J e T Y l) ?_
      intro r X' Y' e' p q X0 Y0
      exact I _ _ _ e' (p.trans (H _ X le_rfl)) (q.trans (H _ X le_rfl))
        ((P.raised.trans_lt (P.copy.mono _ P.cut _ (m _ le_rfl).1 G)).trans_eq X0.symm)
        (Y0.trans_lt (P.copy.bound _ (m _ le_rfl).2))
    exact JointPinsClosureStuckLimit.WideCopy.exceptional_quiet hreg P (H _ P.start D.first.1.le) D.stuck
      (D.first.1.trans k) N e m Y s (D.first.1.le.trans U)
      ((W _ (m _ s.le).2).trans D.upper) M
  exact D.untouched hreg g k L P H W V e m Y
    fun i s B => lt_of_not_ge fun K => R ⟨_,s,B,K⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.untouched
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.restore_one
