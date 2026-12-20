import LogicUnity.CrossRepo.JointPinsClosureFiniteCopy

/-!
# Preserving positive tests at a finite cap

A terminal crossing from the finite layer cannot have a
proper input in that layer. This leaves only shortening
inside common reach and the original exterior law.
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


variable {F A : Finset Ω} {f : Ω → Ω}

theorem FiniteCap.low (L : FiniteCap hreg q d b t) (e : E n x y)
    (r : d ≤ x n) (h : x n ≤ b) (k : b < y n) (u : y n ≤ t) :
    ∀ i < n, y i < d := by
  intro i j
  by_contra! z
  have J := (e.shape.right _ _ j le_rfl).le.trans u
  have R := (L.high hreg).lower z J
  have g : d ≤ x i := by
    rcases (e.shape.le _ j.le).eq_or_lt with w|w
    · exact z.trans_eq w.symm
    exact incoming_floor hreg (L.long hreg).1 R
      (descend hreg e (JointPinsCoreHardWalls.reach_refl _) j (e.shape.right _ _ j le_rfl) w)
  have m := (e.shape.left _ _ j le_rfl).le
  have X := L.hold hreg e (u.trans_lt L.base.bound) k j
    (L.band.lower g (m.trans h))
  exact (h.trans_lt k).ne (marked_finite e (anchor_mark e j rfl X.symm) le_rfl
    ((L.band.lower r h).suffix g m))

theorem FiniteCap.inner (L : FiniteCap hreg q d b t)
    (e : E n x y) (m : On F n x y) (K : TwoCopy d b t a F f)
    (r : d ≤ x n) (h : x n ≤ b) (k : b < y n) (u : y n ≤ t) :
    At n x y (x n) (f (y n)) := by
  have D := L.band.le
  have fd : f d ≤ f b := (K.copy.mono _ K.root _ K.high L.gt).le
  have R : Reach (f d) (f (y n)) :=
    K.copy.keep _ _ _ ((L.high hreg).lower (D.trans k.le) u)
      (fun _ _ => ⟨K.root,(m _ le_rfl).2⟩)
  have T := JointPinsCoreHardWalls.reach_trans
    ((L.high hreg).lower K.floor (fd.trans K.ceiling)) R
  rcases Nat.eq_zero_or_pos n with rfl|pos
  · have U : Reach (x 0) (y 0) :=
      e.congr (by intro i j; interval_cases i; rfl) (by intro i j; interval_cases i; rfl)
    have z := r.eq_or_lt.resolve_right fun l =>
      (L.band.lower r h).no_reach l (h.trans_lt k) U
    refine E.congr T ?_ ?_ <;> intro i j <;> interval_cases i <;> simp [z]
  have Y := L.low hreg e r h k u
  have W := K.copy.keep _ _ _ e m
  have v : d ≤ f (x n) := by
    rcases r.eq_or_lt with z|z
    exacts [K.floor.trans_eq (congrArg f z),K.floor.trans (K.copy.mono _ K.root _ (m _ le_rfl).1 z).le]
  have w (i) (j : i < n) : (f ∘ y) i < d :=
    (K.copy.fix _ (m _ j.le).2 (Y _ j)).trans_lt (Y _ j)
  have B := (h.trans K.raised).trans (K.copy.mono _ K.high _ (m _ le_rfl).2 k).le
  have Z := shorten_terminal W pos T v w r B le_rfl
  refine E.congr Z ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
  · simp
  · simp [j.ne,K.copy.fix _ (m _ j.le).1 ((e.shape.le _ j.le).trans_lt (Y _ j))]
  · simp
  simp [j.ne,K.copy.fix _ (m _ j.le).2 (Y _ j)]

theorem FiniteCap.keep (L : FiniteCap hreg q d b t) (J : Exterior q t S A)
    (s : A ⊆ F) (Q : q ∈ F) (K : TwoCopy d b t a F f) (I : ThroughBand b t a)
    (e : E n x y) (v : y n < S) (m : On F n x y) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  classical
  have W := K.copy.keep _ _ _ e m
  have D := L.band.le
  rcases le_or_gt (y n) b with l|l
  · have Y (i) (j : i ≤ n) : y i ≤ b := by
      rcases j.eq_or_lt with rfl|j
      exacts [l,(e.shape.right _ _ j le_rfl).le.trans l]
    exact e.congr (fun _ j => (show restoreThrough b f _ = _ from
      if_pos ((e.shape.le _ j).trans (Y _ j))).symm)
      (fun _ j => (show restoreThrough b f _ = _ from if_pos (Y _ j)).symm)
  rcases lt_or_ge b (x n) with k|k
  · refine K.above I e m k ?_
    intro i j u
    apply L.hold hreg e v l j
    rcases u with ⟨g,h⟩|⟨g,h⟩
    · exact L.band.lower (le_of_not_gt fun r => g (K.copy.fix _ (m _ j.le).1 r)) h
    exact (L.long hreg).pass hreg e j
      (L.band.lower (le_of_not_gt fun r => g (K.copy.fix _ (m _ j.le).2 r)) h)
  rcases le_or_gt d (x n) with r|r
  · have U : At n x y (x n) (f (y n)) ∧ ∀ i < n, y i < d := by
      rcases le_or_gt (y n) t with g|g
      · exact ⟨L.inner hreg e m K r k l g,L.low hreg e r k l g⟩
      obtain ⟨_,Y,B⟩ := J.2 _ _ _ e v (L.limit.1.trans_le r)
        (k.trans (L.bound hreg).le) g
      have H : PosCopy a q F f :=
        ⟨K.copy.mono,fun _ z h => K.copy.fix _ z (h.trans L.limit.1),K.copy.bound,K.copy.keep⟩
      have u := (k.trans K.raised).trans (K.copy.mono _ K.high _ (m _ le_rfl).2 l).le
      exact ⟨B _ _ _ s m H Q (K.copy.fix _ Q L.limit.1) u,fun _ j => (Y _ j).trans L.limit.1⟩
    obtain ⟨N,Y⟩ := U
    refine E.congr N ?_ ?_ <;> intro i u <;> rcases u.eq_or_lt with rfl|u
    · simp [restoreThrough,k]
    · simp [restoreThrough,u.ne,(e.shape.le _ u.le).trans ((Y _ u).le.trans D)]
    · simp [restoreThrough,l.not_ge]
    simp [restoreThrough,u.ne,(Y _ u).le.trans D]
  have X (i) (u : i ≤ n) : x i < d := by
    rcases u.eq_or_lt with rfl|u
    exacts [r,(e.shape.left _ _ u le_rfl).trans r]
  refine W.congr ?_ ?_
  · intro i u
    exact (K.copy.fix _ (m _ u).1 (X _ u)).trans
      (show restoreThrough b f (x i) = x i from if_pos ((X _ u).le.trans D)).symm
  intro i u
  by_cases w : y i ≤ b
  · have j' := u.lt_of_ne fun h => l.not_ge (h ▸ w)
    have z : y i < d := lt_of_not_ge fun h =>
      (X _ u).not_ge ((L.long hreg).pass hreg e j' (L.band.lower h w)).le
    exact (K.copy.fix _ (m _ u).2 z).trans (show restoreThrough b f (y i) = y i from if_pos w).symm
  exact (show restoreThrough b f (y i) = f (y i) from if_neg w).symm

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteCap.keep

