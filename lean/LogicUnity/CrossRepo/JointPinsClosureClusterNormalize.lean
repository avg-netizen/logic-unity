import LogicUnity.CrossRepo.JointPinsClosureClusterRows

/-!
# A response lowering the limit can be made to fix the entire original base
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
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
variable (U : QuietObstruction q d t δ) (D : GuardLimit d j t δ)
include U D hreg

theorem GuardLimit.normalize
    (P : PosCopy s' b F f) (O : o ∈ F) (A : d ∈ F)
    (R' : Reach j l) (b' : l ≤ t) (T : ∀ z ∈ F, z ≤ l) (V : ∀ z ∈ F, f z ≤ l)
    (B : Region r t δ) (nz : o < r) (h : r < d)
    (C' : r ∈ F) (L : ∀ z ∈ F, z < d → z ≤ r) (H : r ≤ f r)
    (Y : w ∈ F) (G : j ≤ w) (X : d ≤ f d) (K : f d < j) (W : j ≤ f w) :
    PosCopy s' d F (restoreThrough d f) := by
  have R := D.image hreg U P A Y G ((T _ Y).trans b') X K W R'
  have Q := B.reset_before hreg nz P C' H (fun _ m => (T _ m).trans b')
    (fun _ m => (V _ m).trans b') L
  have M : restoreThrough r f d = f d := if_neg h.not_ge
  have V' (z) (m : z ∈ F) : restoreThrough r f z ≤ l := by
    unfold restoreThrough
    split
    exacts [T _ m,V _ m]
  have N : ¬AnyMotion (o) d d := fun p => lt_irrefl _ p.choose_spec.1
  have J := (RowGuard.base U).restrict le_rfl
    ((U.limit.reach hreg U.lt.le).2.lower (D.low.le.trans (reach_le R')) b')
    (b'.trans_lt U.base.bound) b' (.inl rfl) N
  have Z := J.reset hreg U b' Q O A A A (X.trans_eq M.symm)
    (by rw [M]; exact R) T V'
  have E : restoreThrough d (restoreThrough r f) = restoreThrough d f := by
    funext z
    by_cases p : z ≤ d
    · simp [restoreThrough,p]
    have m := mt (fun v : z ≤ r => v.trans h.le) p
    simp [restoreThrough,p,m]
  rwa [E] at Z

omit D in
theorem QuietObstruction.earlier_test (e : E n x y) (V : y n < δ) (s : i < n)
    (g : d ≤ y i) (v : y i ≤ t) (F : Finset Ω) :
    ∃ r, Region r t δ ∧ o < r ∧ r < d ∧ (∀ z ∈ F, z < d → z ≤ r) ∧
      Marked (Response n x y E E) (y n) r r := by
  classical
  let B := insert q (F.filter (· < d))
  have m := Finset.insert_nonempty q (F.filter (· < d))
  have h : B.max' m < d := (Finset.mem_insert.mp (B.max'_mem m)).elim
    (fun e => e.trans_lt U.limit.1) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨r,w,z,_,T⟩ := U.limit.2 _ h
  have nz := ((botElem_le hreg q).trans (B.le_max' _ (Finset.mem_insert_self _ _))).trans_lt w
  exact ⟨_,T,nz,z,fun _ i a => (B.le_max' _
    (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨i,a⟩))).trans w.le,
    T.marker hreg nz e V s (z.le.trans g) v⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.GuardLimit.normalize
#print axioms LogicUnity.CrossRepo.JointPinsClosure.QuietObstruction.earlier_test
