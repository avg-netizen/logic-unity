import LogicUnity.CrossRepo.JointPinsClosureWindowControl

/-!
# Lifting a limit roof past any family of blocked inputs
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
variable {u' w' : Ω}
def BlockBelow (d u j l : Ω) :=
  ∃ A : Finset Ω, (∀ z ∈ A, z < l) ∧
    ∀ F, A ⊆ F → ∀ v f, PosCopy v d F f → f d = d → u ≤ f u → j ≤ f j

theorem InputBlock.below (B : InputBlock d u j) (g : j < k) (h : k < l) :
    BlockBelow d u j l := by
  obtain ⟨A,L,T⟩ := B
  exact ⟨A,fun _ i => (L _ g _ i).trans_lt h,T⟩

theorem InputBlock.step_below (B : InputBlock d u j) (H : j ⋖ k) (h : k < l) :
    BlockBelow d u k l := by
  classical
  obtain ⟨A,L,T⟩ := B
  refine ⟨insert j (insert k A),?_,?_⟩
  · intro z p
    simp only [Finset.mem_insert] at p
    rcases p with rfl|rfl|p
    exacts [H.lt.trans h,h,(L _ H.lt _ p).trans_lt h]
  intro F I v f P X U
  exact le_of_not_gt (H.2 ((T _ (fun _ m => I (by simp [m])) _ _ P X U).trans_lt
    (P.mono _ (I (by simp)) _ (I (by simp)) H.lt)))

variable (D : ShieldedWindow hreg q d a p c t δ b r u w v)
include D

theorem ShieldedWindow.lift_avoiding (g : u < l) (k : l ≤ v)
    (L : ∀ z < l, AnyMotion (o) d z → ∃ y, z < y ∧ y < l)
    (C' : Avoids hreg d a p u w v l)
    (T : ∀ z, u ≤ z → z < l → BlockBelow d u z l)
    (Z : ∀ z, u < z → z < l → ¬Reach z l) :
    LiftableRoof u l := by
  classical
  obtain ⟨_,p,t'⟩ := L _ g ⟨_,D.motion⟩
  have z' := (le_of_not_gt (D.step.2 p)).trans_lt t'
  refine ⟨g,?_,Z⟩
  · intro n x y e Y i s h
    have V := Y.le.trans k
    have b := V.trans_lt (D.bound hreg)
    have J (i) (s : i < n) := e.shape.right _ _ s le_rfl
    have H (i) (s : i < n) := (J _ s).le.trans (V.trans (D.upper hreg))
    have P (i) (s : i < n) (m : d ≤ y i) := D.stuck.limit.floor e b s m (H _ s)
    have W := D.motion.1.le.trans h
    have A := row_system hreg e s D.first.lo ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower
      (P _ s W) ((e.shape.le _ s.le).trans (H _ s)))
    have N (z) (r : z < y n) (M : AnyMotion (o) d z) : ∃ p, z < p ∧ p < y n :=
      Y.symm ▸ L z (r.trans_eq Y) M
    have M := (A.dichotomy hreg (D.stuck.limit.rigid hreg D.stuck.lt
      D.stuck.base.bound)).resolve_right (by
      rintro ⟨Q,M⟩
      obtain ⟨_,p,h⟩ := N _ Q.lt ⟨_,M⟩
      exact Q.2 p h)
    have low (j) (r : j < n) (m : d ≤ y j) (q : x j < u) : x j = y j := by
      obtain ⟨_,K,_,h',R,_⟩ := D.shields _ q
      exact (R.hold e ((h'.trans g).trans_eq Y.symm) b r (P _ r m) K M).1
    have X := le_of_not_gt fun m => m.not_ge (h.trans_eq (low _ s W m).symm)
    have B (F : Finset Ω) (I : ∀ z ∈ F, z < y n) :=
      D.control_to hreg e (z'.trans_eq Y.symm) V N C'
        ((e.shape.le _ s.le).trans ((J _ s).le.trans_eq Y)) s X M I
    intro j r
    rcases r.eq_or_lt with rfl|r
    · refine (e.shape.le _ le_rfl).eq_or_lt.resolve_right ?_
      intro m
      obtain ⟨A',K,Q⟩ := T _ (X.trans (e.shape.left _ _ s le_rfl).le) (m.trans_eq Y)
      obtain ⟨f,H,R,fd,fu⟩ := B (insert (x j) A') (by
        intro z p
        rcases Finset.mem_insert.mp p with rfl|p
        exacts [m,(K _ p).trans_eq Y.symm])
      exact (Q _ (Finset.subset_insert _ _) _ _ R fd fu).not_gt
        (H.bound _ (Finset.mem_insert_self _ _))
    rcases lt_or_ge (y j) d with h'|h'
    · have j' : j < i := by
        by_contra! m
        rcases m.eq_or_lt with rfl|m
        exacts [h'.not_ge W,h'.not_ge (W.trans (e.shape.right _ _ m r.le).le)]
      exact D.stuck.limit.prior e b s W (H _ s) j' h'
    rcases lt_or_ge (x j) u with p|p
    · exact low _ r h' p
    refine (e.shape.le _ r.le).eq_or_lt.resolve_right ?_
    intro m
    obtain ⟨A',K,Q⟩ := T _ p ((m.trans (J _ r)).trans_eq Y)
    let F := insert (x j) (insert (y j) A')
    obtain ⟨f,H',R,fd,fu⟩ := B F (by
      intro z p
      simp only [F,Finset.mem_insert] at p
      rcases p with rfl|rfl|p
      exacts [m.trans (J _ r),J _ r,(K _ p).trans_eq Y.symm])
    have m' : y j ∈ F := by simp [F]
    exact (Q _ (fun _ m => by simp [F,m]) _ _ R fd fu).not_gt
      ((H'.mono _ (by simp [F]) _ m' m).trans_eq (H'.pin _ r.le m'))

theorem ShieldedWindow.lift_guarded (g : u < l) (k : l ≤ v)
    (L : ∀ z < l, AnyMotion (o) d z → ∃ y, z < y ∧ y < l)
    (C' : ∀ z, u < z → z < l → ¬Step z → EndsNext z ∨ AnyMotion (o) d z)
    (T : ∀ z, u ≤ z → z < l → BlockBelow d u z l)
    (Z : ∀ z, u < z → z < l → ¬Reach z l) :
    LiftableRoof u l := by
  refine D.lift_avoiding hreg g k L ?_ T Z
  intro s' F f P O X A _ U W m t'
  obtain ⟨x',N⟩ := D.skips hreg P O X A U W m t'
  exact le_of_not_gt fun h => (C' _ x' h (D.skip_step hreg P X U)).elim N
    (D.skip_mover hreg P O X A U W m t')

theorem ShieldedWindow.lift_inside (g : u < l) (k : l ≤ v)
    (L : ∀ z < l, ∃ y, z < y ∧ y < l)
    (C' : ∀ z, u < z → z < l → EndsNext z)
    (T : ∀ z, u ≤ z → z < l → InputBlock d u z) :
    LiftableRoof u l := by
  refine D.lift_guarded hreg g k (fun _ h _ => L _ h) (fun _ i s _ => .inl (C' _ i s)) ?_ ?_
  · intro z i h
    obtain ⟨_,p,q⟩ := L _ h
    exact (T _ i h).below p q
  intro z i h R
  obtain ⟨_,h',b⟩ := L _ h
  exact C' _ i h h' b R

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.lift_avoiding
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.lift_guarded
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.lift_inside
