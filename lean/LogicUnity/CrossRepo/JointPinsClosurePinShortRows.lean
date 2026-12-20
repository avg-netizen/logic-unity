import LogicUnity.CrossRepo.JointPinsClosurePinTwo

/-!
# Propagation when every point reached after a pin is a successor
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
open JointPinsClosureClusterSite (EarlierEnds)

structure ShortEscape (z d p w k : Ω) : Prop where
  step : w ⋖ k
  active : AnyMotion z d w
  cap : ∀ r, Reach p r → w < r → Step r
  site : w = p ∨ ReachParent p w ∧ DirectPin p w k

def ShortRow (z d p t δ : Ω) :=
  ∀ ⦃n : ℕ⦄ ⦃x y : ℕ → Ω⦄ ⦃i : ℕ⦄, E n x y → y n < δ → i < n →
    p ≤ y i → y i ≤ t → Reach p (y i) → Marked (Response n x y E E) (y n) d d →
      (Marked (Response n x y E E) (y n) p p ∧ ∀ m ≤ n, x m ≤ p → x m = y m) ∨
      ShortEscape z d p (y i) (y n)

theorem RowGuard.short_row (D : RowGuard d p t δ) (z : Ω) :
    ShortRow z d p t δ :=
  fun {_ _ _ _} e V s g v R M => Or.inl (D e V s g v R M)

theorem ShortEscape.before (D : ShortEscape z' d p w k) (R : Reach p j) (N : ¬Step j) :
    j ≤ w := by
  exact le_of_not_gt fun h => N (D.cap _ R h)

theorem ShortEscape.unique (D : ShortEscape z' d p w k) (g : p < j) (R : Reach p j)
    (N : ¬Step j) (Y : Reach j w) : w = j ∧ DirectPin p j k := by
  have L := D.before R N
  obtain ⟨A,T⟩ := D.site.resolve_left (g.trans_le L).ne'
  have W := L.eq_or_lt.resolve_right fun h => A.gap _ g h Y
  exact ⟨W.symm,W.symm ▸ T⟩

theorem ShortEscape.below_limit (D : ShortEscape z' d p w k) (g : p < j)
    (R : Reach p j) (Q : ReachCofinal j j) (Y : Reach j w) : False := by
  obtain ⟨u,h,b,T⟩ := Q _ g
  have N : ¬Step j := by
    rintro ⟨r,W⟩
    obtain ⟨_,X,L,_⟩ := Q _ W.lt
    exact W.2 X L
  obtain ⟨rfl,_⟩ := D.unique g R N Y
  exact ((D.site.resolve_left g.ne').1.gap _ h b T)

theorem ShortRow.ordinary (D : ShortRow (o) d p t δ)
    (N : ¬AnyMotion (o) d p) (g : d < p) : RowGuard d p t δ := by
  intro n x y i e V s b v R M
  apply (D e V s b v R M).resolve_right
  intro X
  exact N ((ChainActive.before hreg (Or.inr X.active) R g.le).resolve_left g.ne')

theorem ShortRow.through (D : ShortRow z' d p t δ) (g : p < j)
    (R : Reach p j) (N : ¬Step j) (B : j ≤ t)
    (H : ∀ k, j ⋖ k → ¬DirectPin p j k) : RowGuard d p j δ := by
  intro n x y i e V s b v X M
  apply (D e V s b (v.trans B) X M).resolve_right
  intro Y
  have E := v.antisymm (Y.before R N)
  exact H _ (E ▸ Y.step) (E ▸ (Y.site.resolve_left (g.trans_eq E.symm).ne').2)

theorem ShortRow.along (D : ShortRow z' d p t δ) (g : p < j)
    (R : Reach p j) (Q : ReachCofinal j j) (H : Reach j l) (B : l ≤ t) :
    RowGuard d p l δ := by
  intro n x y i e V s b v X M
  apply (D e V s b (v.trans B) X M).resolve_right
  intro Y
  have N : ¬Step j := by
    rintro ⟨u,U⟩
    obtain ⟨_,A,L,_⟩ := Q _ U.lt
    exact U.2 A L
  exact Y.below_limit g R Q (H.lower (Y.before R N) v)

def EarlierShortRows (z d j t δ : Ω) :=
  ∀ v < j, ¬Step v → ChainActive z d v → ShortRow z d v t δ

theorem EarlierShortRows.unrestricted (E' : EarlierShortRows (o) d j t δ)
    (U : QuietObstruction q d t δ) (B : j ≤ t) (M : AnyMotion (o) d j)
    (Q : ReachCofinal j j) : GuardLimit d j t δ := by
  have h := M.choose_spec.1
  have L (a) (g : d ≤ a) (k : a < j) (R : Reach a j) (l) (T : Reach j l) :
      RowGuard d a l δ := by
    have X := ChainActive.before hreg (Or.inr M) R g
    have V := U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans h).le B) T)
    exact (E' a k (no_step_of_reach R k) X).along k R Q T V
  refine ⟨h,B,Q,L,?_⟩
  obtain ⟨a,l,H,_⟩ := Q.shared U h B
  intro z b
  obtain ⟨u,g,k,R⟩ := Q _ (max_lt H.below b)
  have p := (le_max_left _ _).trans g.le
  have T := L _ (H.above.le.trans p) k R l (H.closed hreg Q)
  exact ⟨_,(le_max_right _ _).trans_lt g,k,R,T.extend_top (fun _ => H.sub p k.le)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShortEscape.unique
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShortRow.through
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShortRow.ordinary
#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlierShortRows.unrestricted
