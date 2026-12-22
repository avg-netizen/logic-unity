import LogicUnity.CrossRepo.DotJointPinsReachLimitSingleOrigin

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitNormalizeCeiling
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlain DotJointPinsReachLimitPlainRows DotJointPinsReachLimitPlainTail
open DotJointPinsReachLimitOriginReset DotJointPinsReachLimitRowInduction DotJointPinsReachLimitPivot
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d j q t δ w k l r : Ω} {s' : Ω} {F : Finset Ω} {f : Ω → Ω}
variable {n i : ℕ} {x y : ℕ → Ω}


theorem normalize_before_ordered_ceiling
    (U : QuietObstruction q d t δ) (dj : d < j)
    (A' : SourceRowsBefore (o) d j t δ) (Act : AnyMotion (o) d j)
    (P : PosCopy s' b F f) (O : o ∈ F) (A : d ∈ F)
    (R' : j ≤ l) (b' : l ≤ t) (T : ∀ z ∈ F, z ≤ l) (V : ∀ z ∈ F, f z ≤ l)
    (B : Region r t δ) (nz : o < r) (h : r < d)
    (C' : r ∈ F) (L : ∀ z ∈ F, z < d → z ≤ r) (H : r ≤ f r)
    (Y : w ∈ F) (G : j ≤ w) (X : d ≤ f d) (K : f d < j) (W : j ≤ f w) :
    PosCopy s' d F (restoreThrough d f) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have R : Reach (f d) (f w) := P.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (dj.le.trans G) ((T _ Y).trans b'))
    (fun _ _ => ⟨A,Y⟩)
  have Q := B.reset_before hreg nz P C' H (fun _ m => (T _ m).trans b')
    (fun _ m => (V _ m).trans b') L
  let g := restoreThrough r f
  have M : g d = f d := if_neg h.not_ge
  have V' (z) (m : z ∈ F) : g z ≤ l := by
    unfold g restoreThrough
    split
    exacts [T _ m,V _ m]
  have N : ¬AnyMotion (o) d d := fun p => lt_irrefl _ p.choose_spec.1
  have J := (RowGuard.base U).restrict le_rfl
    ((U.limit.reach hreg U.lt.le).2.lower (dj.le.trans R') b')
    (b'.trans_lt U.base.bound) b' (.inl rfl) N
  have X' := X.trans_eq M.symm
  have Z : PosCopy s' d F (restoreThrough d g) := by
    rcases X.eq_or_lt with E|E
    · exact J.reset hreg U b' Q O A A A X'
        (by rw [M,←E]; exact (RowGuard.base U).lower b') T V'
    have Kj := R.lower K.le W
    have NA := (ChainActive.before hreg (.inr Act) Kj E.le).resolve_left E.ne'
    have S := A' K NA Kj
    obtain ⟨c,Cc⟩ := exists_covBy_of_noMaxOrder l
    have Fix := J.fix_below hreg U b' c (fun _ L => Cc.le_of_lt L)
    refine ⟨restore_order Q.mono A X',fun _ _ p => if_pos p.le,?_,?_⟩
    · intro z m
      rcases le_or_gt z d with L|L
      · exact (show restoreThrough d g z = z from if_pos L).trans_lt
          (L.trans_lt (X'.trans_lt (Q.bound _ A)))
      exact (show restoreThrough d g z = g z from if_neg L.not_ge).trans_lt (Q.bound _ m)
    intro n x y e m
    have M' := (m _ le_rfl).2
    exact keep_at_plain_root hreg U J b' e m Q O A A A X'
      (M.symm ▸ NA) (M.symm ▸ S) (T _ M') (V' _ M') ((T _ M').trans_lt Cc.lt) Fix
  have E : restoreThrough d g = restoreThrough d f := by
    funext z
    by_cases p : z ≤ d
    · simp [g,restoreThrough,p]
    have m := mt (fun v : z ≤ r => v.trans h.le) p
    simp [g,restoreThrough,p,m]
  rwa [E] at Z




#print axioms normalize_before_ordered_ceiling
end LogicUnity.CrossRepo.DotJointPinsReachLimitNormalizeCeiling
