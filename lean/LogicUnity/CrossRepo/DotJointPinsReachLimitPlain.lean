import LogicUnity.CrossRepo.DotJointPinsReachLimitLanding

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitPlain
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPivot DotJointPinsReachLimitLanding
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ j u v l k c : Ω}
variable {n i : ℕ} {x y : ℕ → Ω} {F : Finset Ω} {s' : Ω} {f : Ω → Ω}

/-- With the SourceRow at the landing point, a mapped short exception
must still have an immediate roof. Full fixedness there is unnecessary. -/
theorem mapped_exception_source (U : QuietObstruction q d t δ)
    (M : Motion (o) (y n) d (y i)) (Y : y n ≤ t) (Z : f (y n) ≤ t)
    (P : PosCopy s' d F f) (O : o ∈ F) (D : d ∈ F)
    (V : y i ∈ F) (N : y n ∈ F) (Act : AnyMotion (o) d (f d))
    (R : SourceRow (o) d (f d) t δ) :
    f (y i) ⋖ f (y n) ∧ DirectPin d (f (y i)) (f (y n)) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have fd := Act.choose_spec.1
  have T := (QuietObstruction.direct hreg U M Y).map P D V N
  have L := P.mono _ D _ V M.1
  have B := T.motion ((botElem_le hreg _).trans_lt (U.limit.1.trans fd)) L
  have B' := B.hi.le.trans Z
  have K : f (y i) ⋖ f (y n) := by
    by_cases X : Marked (Response 2 (triple (o) (f d) (f (y n)))
      (triple (o) (f (y i)) (f (y n))) E E) (f (y n)) d d
    · rcases R B.2 (Z.trans_lt U.base.bound) (i:=1) (by decide) L.le B' T.reach X with ⟨_,H⟩|E
      · exact (L.ne (H 1 (by decide) le_rfl)).elim
      exact E.step
    exact U.immediate hreg
      (QuietObstruction.exceptional hreg U B.2 (Z.trans_lt U.base.bound) (i:=1) (by decide)
        (fd.trans L).le B' X).motion
  obtain ⟨b,W⟩ := exists_covBy_of_noMaxOrder (f d)
  have H : b ≤ t := (le_of_not_gt (W.2 L)).trans B'
  have Q := QuietObstruction.direct hreg U (Act.choose_spec.trim W) H
  exact ⟨K,direct_pin_trans Q T K fd L⟩

theorem keep_at_plain_root (U : QuietObstruction q d t δ)
    (D : RootGuard (o) d u k l) (B : l ≤ t)
    (e : E n x y) (m : On F n x y) (P : PosCopy s' d F f)
    (O : o ∈ F) (A : d ∈ F) (J : u ∈ F) (K : k ∈ F) (X : u ≤ f u)
    (Act : AnyMotion (o) d (f d)) (S : SourceRow (o) d (f d) t δ)
    (T : y n ≤ l) (V : f (y n) ≤ l) (W : y n < c)
    (I : RootFixBelow d u k c) :
    E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y) := by
  rcases le_or_gt (y n) k with h|h
  · have Y (i) (g : i ≤ n) : y i ≤ k := g.eq_or_lt.elim
      (fun z => (congrArg y z).le.trans h) (fun z => (e.shape.right _ _ z le_rfl).le.trans h)
    exact e.congr (fun _ g => (show restoreThrough k f _ = _ from
      if_pos ((e.shape.le _ g).trans (Y _ g))).symm)
      (fun _ g => (show restoreThrough k f _ = _ from if_pos (Y _ g)).symm)
  have R := D.raise P.mono J K X
  by_cases Z : ∃ i < n, u ≤ y i
  · obtain ⟨i,p,z⟩ := Z
    by_cases M : Marked (Response n x y E E) (y n) d d
    · exact keep_root_pin hreg e m P K R h (D.row e h T p z M).2 (I e h W p z M)
    have N := QuietObstruction.exceptional hreg U e ((T.trans B).trans_lt U.base.bound)
      p (D.low.trans z) ((e.shape.right _ _ p le_rfl).le.trans (T.trans B)) M
    have g := ((U.immediate hreg N.motion).le_of_lt h).lt_of_ne fun q =>
      D.safe ⟨_,q.symm ▸ N.motion⟩
    obtain ⟨St,Pin⟩ := mapped_exception_source hreg U N.motion (T.trans B) (V.trans B)
      P O A (m _ p.le).2 (m _ le_rfl).2 Act S
    exact N.restore p e m P.mono K R (D.low.trans D.finite.le) g St Pin
  push Not at Z
  have H := R.trans_lt (P.mono _ K _ (m _ le_rfl).2 h)
  exact restore_lower D.finite e m h Z (D.reach.lower (D.finite.le.trans h.le) T)
    (D.reach.lower (D.finite.le.trans H.le) V) H (restore_order P.mono K R)
    (P.keep _ _ _ e m) K R P.mono

/-- Full endpoint test for a plain moving class root, assuming only
SourceRow (not RowGuard or absence of pins) at possible landing points. -/
theorem plain_class_landing_from_source_rows (U : QuietObstruction q d t δ)
    (D : RootGuard (o) d u k l) (du : d < u) (B : l ≤ t) (K : k ≤ l)
    (Top : IsGreatest {z | Reach u z} l) (VM : AnyMotion (o) d v)
    (Rows : ∀ a, u ≤ a → a ≤ v → Reach a v → IsGreatest {z | Reach a z} l → SourceRow (o) d a t δ) :
    ClassLanding d u v l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨c,Cc⟩ := exists_covBy_of_noMaxOrder l
  have ub := D.finite.le.trans K
  obtain ⟨Z,ZL,ZT⟩ := max_level hreg (((botElem_le hreg _).trans_lt U.limit.1).trans_le D.low) Top
  let A := {o,d,u,k,l} ∪ Z
  have oA : o ∈ A := by simp [A]
  have dA : d ∈ A := by simp [A]
  have uA : u ∈ A := by simp [A]
  have kA : k ∈ A := by simp [A]
  have lA : l ∈ A := by simp [A]
  have AL (z) (J : z ∈ A) : z ≤ l := by
    simp only [A,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at J
    rcases J with (rfl|rfl|rfl|rfl|rfl)|J
    exacts [botElem_le hreg _,D.low.trans ub,ub,K,le_rfl,ZL _ J]
  refine ⟨A,AL,?_⟩
  intro F s f I P U' V' R T'
  have P' := P.restrict I
  have FD : AnyMotion (o) d (f d) := (ChainActive.before hreg (.inr VM) R
    (du.le.trans U')).resolve_left (du.trans_le U').ne'
  have X : u ≤ f u := U'.trans (P'.mono _ dA _ uA du).le
  have pR := D.raise P'.mono uA kA X
  by_contra! L
  have FL (z) (m : z ∈ A) : f z ≤ l := (AL _ m).eq_or_lt.elim
    (fun e => ((congrArg f e).trans_lt L).le) (fun e => ((P'.mono _ m _ lA e).trans L).le)
  have W : PosCopy s k A (restoreThrough k f) := by
    refine ⟨restore_order P'.mono kA pR,fun _ _ g => if_pos g.le,?_,?_⟩
    · intro z m
      rcases le_or_gt z k with g|g
      · exact (show restoreThrough k f z = z from if_pos g).trans_lt
          (g.trans_lt (pR.trans_lt (P'.bound _ kA)))
      exact (show restoreThrough k f z = f z from if_neg g.not_ge).trans_lt (P'.bound _ m)
    intro n x y e m
    have p := (m _ le_rfl).2
    exact keep_at_plain_root hreg U D B e m P' oA dA uA kA X FD (Rows _ U' V' R T')
      (AL _ p) (FL _ p) ((AL _ p).trans_lt Cc.lt)
      (D.fix_below hreg U B c (fun _ H => Cc.le_of_lt H))
  have R' := ZT _ (fun _ m => by simp [A,m]) _ _ _ W (fun _ _ a => if_pos (a.trans D.finite.le))
  rcases K.eq_or_lt with rfl|h
  · exact L.not_ge pR
  exact L.not_ge (R'.trans_eq (show restoreThrough k f l = f l from if_neg h.not_ge))

#print axioms mapped_exception_source
#print axioms keep_at_plain_root
#print axioms plain_class_landing_from_source_rows

end LogicUnity.CrossRepo.DotJointPinsReachLimitPlain

