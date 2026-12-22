import LogicUnity.CrossRepo.DotJointPinsReachLimitImageSpectrum
import LogicUnity.CrossRepo.DotJointPinsReachLimitSuccessorClip
namespace LogicUnity.CrossRepo.DotJointPinsReachLimitImageClip
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitInteriorTop DotJointPinsReachLimitPlainRows DotJointPinsReachLimitSingleOrigin
open DotJointPinsReachLimitWeakBasePlan DotJointPinsReachLimitNormalizeCeiling
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a d q t δ l w k : Ω} {n i : ℕ} {x y : ℕ → Ω}

open DotJointPinsReachLimitImageSpectrum DotJointPinsReachLimitOutgoingHorizon
variable {b c : Ω}

include hreg in
/-- Below the complete reach horizon, an arbitrarily requested
finite support admits a lowering response normalized at d that
fixes the horizon and takes the literal output w exactly to a. -/
theorem normalized_compression_at_exact_image
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Top : IsGreatest {z | Reach a z} l) (Lt : l ≤ t)
    (Earlier : EarlierSourceTests (o) d a t δ)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n)
    (R : Reach a (y i)) (Yt : y i ≤ t) (AW : a ≤ w) (WL : w ≤ l) (L : l < y n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Wm : Marked (Response n x y E E) (y n) a w)
    (AB : a ≤ b) (BW : b < w) (AW' : a < w)
    (Exact : UniformImage a w n x y (· = b))
    (F : Finset Ω) (FL : ∀ z ∈ F, z ≤ l) :
    ∃ f, PosCopy (x n) d F f ∧ f d = d ∧ f b < a ∧ f w = b ∧ f l = l := by
  classical
  have da := M.choose_spec.1
  have al := reach_le (show Reach a l from Top.1)
  have dY := da.le.trans (reach_le R)
  obtain ⟨T,TL,TT⟩ := lowering_cofinal_root_fixes_horizon hreg U M Q Top Lt
    Earlier Rows e V s R Yt L AW WL Md Wm Marks
  obtain ⟨E,EL,ET⟩ := Md
  obtain ⟨r,Reg,nz,rd,Fn,A,AL,AT⟩ := QuietObstruction.earlier_test hreg U e V s dY Yt F
  let G₀ := {o,r,d,a,b,w,l} ∪ F
  let G₁ := G₀ ∪ (A ∪ (E ∪ T))
  have BL (z) (m : z ∈ G₀) : z ≤ l := by
    simp only [G₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,rd.le.trans (da.le.trans al),da.le.trans al,al,BW.le.trans WL,WL,le_rfl,FL _ m]
  have BL' (z) (m : z ∈ G₁) : z < y n := by
    simp only [G₁,Finset.mem_union] at m
    rcases m with m|m|m|m
    exacts [(BL _ m).trans_lt L,AL _ m,EL _ m,TL _ m]
  obtain ⟨G,f,Resp,I,_,Fw,Fsmall⟩ := Exact G₁ BL'
  have Fa := Fsmall a (by simp [G₁,G₀]) AW'
  have Fb := Fsmall b (by simp [G₁,G₀]) BW
  have Gm : G₀ ⊆ G := Finset.subset_union_left.trans I
  have Pos : PosCopy (x n) (x 0) G₀ f :=
    (show PosCopy (x n) (x 0) G f from ⟨Resp.mono,Resp.fix,Resp.bound,Resp.keep⟩).restrict Gm
  have lG : l ∈ G₀ := by simp [G₀]
  have aG : a ∈ G₀ := by simp [G₀]
  have dG : d ∈ G₀ := by simp [G₀]
  have wG : w ∈ G₀ := by simp [G₀]
  have Fl := TT _ _ Resp (fun _ m => I (by simp [G₁,m])) Fa
  have Fd := ET _ _ Resp (fun _ m => I (by simp [G₁,m]))
  have Fr := AT _ _ Resp (fun _ m => I (by simp [G₁,m]))
  have Bounds (z) (m : z ∈ G₀) : f z ≤ l :=
    ((BL _ m).eq_or_lt.elim (fun e => (congrArg f e).le)
      (fun e => (Pos.mono _ m _ lG e).le)).trans_eq Fl
  have Low (z) (m : z ∈ G₀) (H : z < d) : z ≤ r := by
    simp only [G₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,le_rfl,(lt_irrefl _ H).elim,da.not_gt H |>.elim,
      (da.trans_le AB).not_gt H |>.elim,(da.trans_le AW).not_gt H |>.elim,
      (da.le.trans al).not_gt H |>.elim,Fn _ m H]
  have AJ : SourceRowsBefore (o) d a t δ :=
    fun _ g A R => Rows _ g (no_step_of_reach R g) A
  have Norm := normalize_before_later_origin hreg U da AJ M Pos
    (by simp [G₀]) dG Top.1 Lt BL Bounds Reg nz rd (by simp [G₀]) Low Fr lG al Fd
    ((Pos.mono _ dG _ aG da).trans Fa) (al.trans_eq Fl.symm)
  let g := restoreThrough d f
  have Eq (z) (H : d < z) : g z = f z := if_neg H.not_ge
  refine ⟨g,Norm.restrict Finset.subset_union_right,if_pos le_rfl,
    (Eq _ (da.trans_le AB)).trans_lt Fb,(Eq _ (da.trans_le AW)).trans Fw,(Eq _ (da.trans_le al)).trans Fl⟩


include hreg in
/-- An exact image may be strictly above the source a. If that
image reaches the first marked output, the same clip argument
maps a genuine motion from an earlier source to that image. -/
theorem no_reachable_exact_image_at_interior_clip
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Top : IsGreatest {z | Reach a z} l) (Lt : l ≤ t)
    (Earlier : EarlierSourceTests (o) d a t δ)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach a (y i)) (Yt : y i ≤ t)
    (AW : a < w) (K : w ⋖ k) (P : DirectPin a w k) (WL : w ≤ l)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Wm : Marked (Response n x y E E) (y n) a w)
    (AB : a ≤ b) (BW : b < w) (RW : Reach b w)
    (LK : k < c) (LC : l ≤ c) (CY : c < y n)
    (Thin : ∀ z < c, z ≤ l) :
    ¬UniformImage a w n x y (· = b) := by
  classical
  intro Exact
  have da := M.choose_spec.1
  have DB := da.trans_le AB
  have W := K.lt.trans LK
  have Lower (F : Finset Ω) (LF : ∀ z ∈ F, z ≤ l) :=
    normalized_compression_at_exact_image hreg U M Q Top Lt Earlier Rows e V s R Yt
      AW.le WL (LC.trans_lt CY) Md Marks Wm AB BW AW Exact F LF
  have Move : Motion d c b w := by
    refine ⟨BW,unfold_E.mpr ⟨trip_shape DB BW.le W,?_⟩⟩
    intro F LF
    let G := insert l F
    have S : F ⊆ G := Finset.subset_insert _ _
    have lg : l ∈ G := Finset.mem_insert_self _ _
    obtain ⟨f,P,Fd,_,Fw,Fl⟩ := Lower G (by
      intro z m
      exact (Finset.mem_insert.mp m).elim Eq.le (fun H => Thin _ (LF _ H)))
    refine ⟨f,fun _ m _ p => P.mono _ (S m) _ (S p),fun _ m => P.fix _ (S m),?_,?_,?_⟩
    · intro j s m
      interval_cases j
      exacts [Fd,Fw,(lt_irrefl _ (LF _ m)).elim]
    · intro z m
      rcases (Thin _ (LF _ m)).eq_or_lt with E|E
      · exact ((congrArg f E).trans Fl).trans_lt (E.symm.trans_lt (LF _ m))
      exact ((P.mono _ (S m) _ lg E).trans_eq Fl).trans_le LC
    intro n x y E On
    exact P.keep _ _ _ E (fun j m => ⟨S (On _ m).1,S (On _ m).2⟩)
  obtain ⟨A,AL,AT⟩ := Md
  let F := ({d,a,b,w,k,c} : Finset Ω) ∪ A
  have LF (z) (m : z ∈ F) : z < y n := by
    simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [(da.trans (AW.trans W)).trans CY,(AW.trans W).trans CY,(BW.trans W).trans CY,
      W.trans CY,LK.trans CY,CY,AL _ m]
  obtain ⟨G,f,Resp,I,_,Fw,Small⟩ := Exact F LF
  have dG : d ∈ G := I (by simp [F])
  have aG : a ∈ G := I (by simp [F])
  have bG : b ∈ G := I (by simp [F])
  have wG : w ∈ G := I (by simp [F])
  have kG : k ∈ G := I (by simp [F])
  have cG : c ∈ G := I (by simp [F])
  have fa := Small a (by simp [F]) AW
  have fb := Small b (by simp [F]) BW
  have Pos : PosCopy (x n) (x 0) G f := ⟨Resp.mono,Resp.fix,Resp.bound,Resp.keep⟩
  have Fd := AT _ _ Resp (Finset.subset_union_right.trans I)
  have Motion' : Motion (f d) (f c) (f b) b := Fw ▸ Move.map Pos dG bG wG cG
  have Pin' := P.map Pos aG wG kG
  have B' : Reach (f a) b := Fw ▸ Pin'.reach
  have DA := Fd.trans_lt (Pos.mono _ dG _ aG da)
  have AA := (ChainActive.before hreg (.inr M) (B'.lower fa.le AB) DA.le).resolve_left DA.ne'
  have Mb := Fw ▸ Pin'.active hreg AA (Pos.mono _ aG _ wG AW)
  have RB' : Reach (f b) (f w) := Pos.keep _ _ _ RW (fun _ _ => ⟨bG,wG⟩)
  have RB : Reach (f b) b := Fw ▸ RB'
  have DB' := Fd.trans_lt (Pos.mono _ dG _ bG DB)
  have Act := (ChainActive.before hreg (.inr Mb) RB DB'.le).resolve_left DB'.ne'
  have Bound : f c < δ := (Pos.bound _ cG).trans ((e.shape.le _ le_rfl).trans_lt V)
  have DC : d < f c := DB'.trans ((fb.trans_le AB).trans Motion'.hi)
  have Md' : Marked (Response 2 (triple (f d) (f b) (f c)) (triple (f d) b (f c)) E E) (f c) d d :=
    ⟨{d},by simpa using DC,fun G g S I => by
      have DG := I (Finset.mem_singleton_self _)
      rcases Fd.eq_or_lt with E|E
      · exact ((congrArg g E).trans ((S.pin 0 (by decide) (E ▸ DG)).trans E.symm)).ge
      exact (S.fix _ DG E).ge⟩
  rcases Rows _ fb (no_step_of_reach RB (fb.trans_le AB)) Act Motion'.2 Bound (i:=1) (by decide)
    (fb.le.trans AB) (BW.le.trans (WL.trans Lt)) RB Md' with ⟨_,Agree⟩|Escape
  · exact (fb.trans_le AB).ne (Agree 1 (by decide) le_rfl)
  exact Escape.step.2 (Fw.symm.trans_lt (Pos.mono _ wG _ kG K.lt)) (Pos.mono _ kG _ cG LK)

#print axioms normalized_compression_at_exact_image
#print axioms no_reachable_exact_image_at_interior_clip
end LogicUnity.CrossRepo.DotJointPinsReachLimitImageClip
