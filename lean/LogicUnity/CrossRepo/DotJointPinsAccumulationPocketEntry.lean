import LogicUnity.CrossRepo.DotJointPinsAccumulationDeepFrontier
namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPocketEntry
open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsSlidingDichotomy
open DotJointPinsReachLimitGeometryWindow DotJointPinsAccumulationInnerStops
open DotJointPinsAccumulationInnerMin DotJointPinsAccumulationHorizonRows
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r h a w k c : Ω} {n i : ℕ} {x y : ℕ → Ω}

theorem pocket_entry (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (Mr : AnyMotion (o) d r) (D : InnerSeal d r a w k c t) (ch : c ≤ h)
    (Early : EarlierSourceGeometryFrom (o) d r a t δ) (Rows : RowsFrom (o) d r a t δ) :
    ∃ p, p ≤ a ∧ Reach p c ∧ ThinMovingWindowFrom (o) d r r p t δ := by
  obtain ⟨p, g, Z, R⟩ := first_reaching D.after
  have H := reach_le R
  have B := H.trans ((reach_le D.reach).trans D.bound)
  have Rp := (show Reach r h from G.top.1).lower g.le (H.trans ((reach_le D.reach).trans ch))
  have A : ReachParent r p := ⟨g, Rp, Z⟩
  exact ⟨p, H, reach_trans R D.reach, .inr Mr, A, g.le, B, Early.mono H,
    Rows.mono H, fun {_ _ _ _} Mv =>
      thin_skip_no_actual_move hreg U PB le_rfl A (.inr Mr) g.le B J
        (Early.mono H) (Rows.mono H) Mv⟩

theorem pocket_fixed_through_marked (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (Mr : AnyMotion (o) d r) (M : AnyMotion (o) d a) (D : InnerSeal d r a w k c t) (ch : c ≤ h)
    (Early : EarlierSourceGeometryFrom (o) d r a t δ) (Rows : RowsFrom (o) d r a t δ)
    (e : E n x y) (V : y n < δ) (cY : c < y n) (s : i < n)
    (rx : r ≤ x i) (xc : x i ≤ c) (yh : y i ≤ h) (Md : Marked (Response n x y E E) (y n) d d)
    (Fix : FixThrough d n x y) : x i = y i := by
  classical
  by_contra ne
  have m := (e.shape.le _ s.le).lt_of_ne ne
  have qx := U.limit.1.trans (PB.low.trans_le rx)
  have ry := rx.trans m.le
  obtain ⟨Mk, _⟩ := (G.row.plain hreg PB.no_incoming PB.no_cofinal) e V s ry
    (yh.trans G.bound) ((show Reach r h from G.top.1).lower ry yh) Md
  obtain ⟨A', AL', AT'⟩ := Mk
  obtain ⟨A, AL, AT⟩ := inner_pin_roof_test hreg U PB.low.le D.bound (D.interval hreg U M)
    (first_inner_roof_min hreg U PB.low.le D.after D.reach D.bound Rows)
  have yc : y i ≤ c := by
    by_contra! hy
    let F := {d,c,y i} ∪ (A ∪ A')
    have FL : ∀ z ∈ F, z < y n := by
      intro z zF
      simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at zF
      rcases zF with (rfl | rfl | rfl) | zF | zF
      exacts [D.low.trans ((reach_le D.reach).trans_lt cY), cY,
        e.shape.right _ _ s le_rfl, (AL _ zF).trans_lt cY, AL' _ zF]
    obtain ⟨f, P, Z⟩ := Fix F FL
    have Q : PosCopy (x n) d F f := ⟨P.mono, fun _ b z => Z _ b z.le, P.bound, P.keep⟩
    have H := AT (fun _ z => by simp [F,z]) Q
      (.inl (Z _ (by simp [F]) le_rfl)) (AT' _ _ P (fun _ z => by simp [F,z]))
    exact xc.not_gt (H.trans_lt ((P.mono _ (by simp [F]) _ (by simp [F]) hy).trans_eq
      (P.pin _ s.le (by simp [F]))))
  obtain ⟨p, pa, Rc, W⟩ := pocket_entry hreg U J PB G Mr D ch Early Rows
  have py := (reach_le Rc).trans_lt cY
  have Mark : SourceMark d r n x y := ⟨⟨A',AL',AT'⟩, fun _ H => (PB.no_incoming ⟨_,H⟩).elim⟩
  have px : p ≤ x i := by
    refine le_of_not_gt fun xp => ?_
    have RY := (show Reach r h from G.top.1).lower ry yh
    rcases thin_skip_window_fixed_or_escape hreg W e V py.le (.inl py) s rx xp RY
      (yh.trans G.bound) Md Mark with F | E
    · exact ne F
    have Yc := yc.eq_or_lt.resolve_right fun Y => E.step.2 Y cY
    have M' : AnyMotion (o) d c := Yc ▸ E.active
    have Quiet := U.quiet_at hreg M'.choose_spec D.bound
    have HH := U.limit.1.trans D.low
    exact D.pinLt.ne (Quiet _ _ _ (D.longPin.motion ((botElem_le hreg _).trans_lt HH) D.pinLt).2
      rfl 1 (by decide) HH.le)
  refine ne (inner_hold hreg D (inner_quiet hreg U M D) U.limit.1 e s qx xc ?_)
  intro F FL
  let T := {q,d,r,p,c,y i} ∪ (A ∪ A' ∪ F)
  have TF : ∀ z ∈ T, z < y n := by
    intro z zT
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at zT
    rcases zT with (rfl | rfl | rfl | rfl | rfl | rfl) | (zT | zT) | zT
    exacts [qx.trans (m.trans (e.shape.right _ _ s le_rfl)), D.low.trans ((reach_le D.reach).trans_lt cY),
      W.parent.lt.trans py, py, cY, e.shape.right _ _ s le_rfl,
      (AL _ zT).trans_lt cY, AL' _ zT, (FL _ zT).trans_lt cY]
  obtain ⟨f, P, Z⟩ := Fix T TF
  have Q : PosCopy (x n) d T f := ⟨P.mono, fun _ b z => Z _ b z.le, P.bound, P.keep⟩
  have Hr := AT' _ _ P (fun _ b => by simp [T,b])
  have Fy := P.pin _ s.le (show y i ∈ T by simp [T])
  have H := AT (fun _ z => by simp [T,z]) Q (.inl (Z _ (by simp [T]) le_rfl)) Hr
  have Rp := P.keep _ _ _ Rc (fun _ _ => ⟨by simp [T], by simp [T]⟩)
  have fp := (P.mono _ (by simp [T]) _ (by simp [T]) (px.trans_lt m)).trans_eq Fy
  have rf := Hr.trans_lt (P.mono _ (by simp [T]) _ (by simp [T]) W.parent.lt)
  have Fc := le_antisymm (D.cap PB.low.le rf (fp.le.trans xc) Rp) H
  have sub : insert (y i) F ⊆ T := by
    intro z m
    rcases Finset.mem_insert.mp m with rfl | m
    exacts [by simp [T], by simp [T,m]]
  exact ⟨f, (show PosCopy (x n) q T f from ⟨P.mono, fun _ b z => Z _ b (z.trans U.limit.1).le,
    P.bound, P.keep⟩).restrict sub, Z _ (by simp [T]) U.limit.1.le, Fy, Fc⟩

#print axioms pocket_entry
#print axioms pocket_fixed_through_marked
end LogicUnity.CrossRepo.DotJointPinsAccumulationPocketEntry
