import LogicUnity.CrossRepo.DotJointPinsReachLimitRestoreOrigin

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitOriginStep
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPivot DotJointPinsReachLimitPlain DotJointPinsReachLimitPlainRows
open DotJointPinsReachLimitRestoreOrigin
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d q t δ v l k c : Ω}
variable {F : Finset Ω} {f : Ω → Ω} {s' : Ω}
variable {n i : ℕ} {x y : ℕ → Ω}

theorem same_through_origin_next (D : GuardTail d b t δ)
    (K : b ⋖ k) (e : E n x y) (V : y n < δ) (s : i < n)
    (H : b ≤ y i) (Y : y i ≤ t) (R : Reach b (y i))
    (M : Marked (Response n x y E E) (y n) d d)
    (N : Marked (Response n x y E E) (y n) b b) :
    ∀ m ≤ n, x m ≤ k → x m = y m := by
  intro m r L
  rcases lt_or_ge (x m) b with a|a
  · exact D.before e V s H Y R M r a
  exact marked_finite e N r (((FiniteLayer.base b).next K).lower a L)

theorem keep_origin_step (U : QuietObstruction q d t δ) (D : GuardTail d b t δ)
    (A : SourceRowsBefore (o) d b t δ) (Act : AnyMotion (o) d b)
    (K : b ⋖ k) (R : Reach b l) (B : l ≤ t) (P : PosCopy s' d F f)
    (D₀ : d ∈ F) (B₀ : b ∈ F) (K₀ : k ∈ F) (Fd : f d = d) (Fb : b ≤ f b)
    (Rows : SourceRow (o) d (f b) t δ) (Rise : b < f b → PinnedFrom d b (f b))
    (e : E n x y) (m : On F n x y) (Y : y n ≤ l) (V : f (y n) ≤ l) (W : y n < c)
    (Fix : TwinFix d b b k c)
    (NoRoot : k < y n → (∀ a ≤ n, x a ≤ k → x a = y a) → ¬RootPin b k n x →
       E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y)) :
    E n (restoreThrough k f ∘ x) (restoreThrough k f ∘ y) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have FK : k ≤ f k := le_of_not_gt (K.2 (Fb.trans_lt (P.mono _ B₀ _ K₀ K.lt)))
  rcases le_or_gt (y n) k with h|h
  · have Y (i) (g : i ≤ n) : y i ≤ k := g.eq_or_lt.elim
      (fun z => (congrArg y z).le.trans h) (fun z => (e.shape.right _ _ z le_rfl).le.trans h)
    exact e.congr (fun _ g => (show restoreThrough k f _ = _ from
      if_pos ((e.shape.le _ g).trans (Y _ g))).symm)
      (fun _ g => (show restoreThrough k f _ = _ from if_pos (Y _ g)).symm)
  by_cases G : ∃ i < n, b ≤ y i
  · obtain ⟨i,s,g⟩ := G
    have yT := Y.trans B
    have yi := (e.shape.right _ _ s le_rfl).le.trans Y
    have eps := yT.trans_lt U.base.bound
    have Fy := V.trans B
    have Mv : ¬AnyMotion (o) d k := QuietObstruction.safe_succ hreg U Act K (h.le.trans yT)
    by_cases Md : Marked (Response n x y E E) (y n) d d
    · by_cases Mb : Marked (Response n x y E E) (y n) b b
      · have X := same_through_origin_next D K e eps s g (yi.trans B) (R.lower g yi) Md Mb
        by_cases N : RootPin b k n x
        · have v := N.choose_spec
          have s0 := (Nat.zero_le N.choose).eq_or_lt.elim
            (fun p => (congrArg x p).le.trans v.2.2)
            (fun p => (e.shape.left _ _ p v.1.le).le.trans v.2.2)
          have hX := lt_of_not_ge fun p => h.not_ge ((X _ le_rfl p).symm.le.trans p)
          exact mapped_suffix hreg P e m (Fix e h W s g Md Mb N) K₀ K₀ le_rfl FK hX s0
            (fun _ p => X _ p.le)
            (fun _ _ _ E A B _ _ => through_head E (A.trans B.symm) (FK.trans_eq A.symm))
        exact NoRoot h X N
      obtain ⟨H,E⟩ := exception_from_earlier_rows hreg U D A Act e eps s g (yi.trans B)
        (R.lower g yi) Md Mb
      have Du := D.pin hreg U Act E.motion H (yi.trans B) (R.lower g yi)
      have C := Du.map P B₀ (m _ s.le).2 (m _ le_rfl).2
      have fB := P.mono _ B₀ _ (m _ s.le).2 E.motion.1
      have S := source_row_forces_pin_step hreg U C (D.low.le.trans Fb) fB Fy Rows
      have Pn : DirectPin b (f (y i)) (f (y n)) := by
        rcases Fb.eq_or_lt with E|E
        · exact E.symm ▸ C
        exact direct_pin_trans (Rise E).pin.choose_spec C S E fB
      have wk := (H.le_of_lt h).lt_of_ne (fun e => Mv (e ▸ Du.active hreg Act E.motion.1))
      exact E.restore s e m P.mono K₀ FK K.le wk S Pn
    have E := QuietObstruction.exceptional hreg U e eps s (D.low.le.trans g) (yi.trans B) Md
    have H := U.immediate hreg E.motion
    have Du := (QuietObstruction.direct hreg U E.motion yT).map P D₀ (m _ s.le).2 (m _ le_rfl).2
    rw [Fd] at Du
    have fd := Fd.symm.trans_lt (P.mono _ D₀ _ (m _ s.le).2 E.motion.1)
    have S := U.immediate hreg (Du.motion ((botElem_le hreg _).trans_lt U.limit.1) fd)
    have wk := (H.le_of_lt h).lt_of_ne (fun e => Mv ⟨_,e ▸ E.motion⟩)
    exact E.restore s e m P.mono K₀ FK (D.low.le.trans K.le) wk S Du
  push Not at G
  have H := FK.trans_lt (P.mono _ K₀ _ (m _ le_rfl).2 h)
  exact restore_lower ((FiniteLayer.base b).next K) e m h G
    (R.lower (K.le.trans h.le) Y) (R.lower (K.le.trans H.le) V) H
    (restore_order P.mono K₀ FK) (P.keep _ _ _ e m) K₀ FK P.mono

#print axioms same_through_origin_next
#print axioms keep_origin_step

end LogicUnity.CrossRepo.DotJointPinsReachLimitOriginStep

