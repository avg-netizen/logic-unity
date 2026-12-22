import LogicUnity.CrossRepo.DotJointPinsReachLimitInteriorExact
namespace LogicUnity.CrossRepo.DotJointPinsReachLimitBoundedInteriorClip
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

open DotJointPinsReachLimitInteriorExact DotJointPinsReachLimitAllOriginFloor
variable {c : Ω}

include hreg in
/-- An exact drop under a left-roof bound gives normalized
responses on the complete finite test at any intervening clip. -/
theorem normalized_lowering_below_clip
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n)
    (R : Reach a (y i)) (Yt : y i ≤ t) (AW : a ≤ w) (WW : w ≤ c)
    (Xc : x n ≤ c) (Ct : c ≤ t) (C : c < y n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Exact : ExactDrop a w n x y)
    (F : Finset Ω) (FL : ∀ z ∈ F, z ≤ c) :
    ∃ f, PosCopy (x n) d F f ∧ f d = d ∧ f a < a ∧ f w = a := by
  classical
  have da := M.choose_spec.1
  have ac := AW.trans WW
  have dY := da.le.trans (reach_le R)
  have Md' := Md
  obtain ⟨E,EL,ET⟩ := Md'
  obtain ⟨r,Reg,nz,rd,Fn,A,AL,AT⟩ := QuietObstruction.earlier_test hreg U e V s dY Yt F
  let G₀ := {o,r,d,a,w,y i} ∪ F
  let G₁ := G₀ ∪ (A ∪ E)
  have BL (z) (m : z ∈ G₀) : z ≤ t := by
    simp only [G₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,rd.le.trans (da.le.trans (ac.trans Ct)),da.le.trans (ac.trans Ct),ac.trans Ct,WW.trans Ct,Yt,(FL _ m).trans Ct]
  have BL' (z) (m : z ∈ G₁) : z < y n := by
    simp only [G₁,Finset.mem_union] at m
    rcases m with m|m|m
    · simp only [G₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
      exacts [(botElem_le hreg c).trans_lt C,(rd.le.trans (da.le.trans ac)).trans_lt C,
        (da.le.trans ac).trans_lt C,ac.trans_lt C,WW.trans_lt C,
        e.shape.right _ _ s le_rfl,(FL _ m).trans_lt C]
    exacts [AL _ m,EL _ m]
  obtain ⟨G,f,Resp,I,Fa,Fw⟩ := Exact G₁ BL'
  have Gm : G₀ ⊆ G := Finset.subset_union_left.trans I
  have Pos : PosCopy (x n) (x 0) G₀ f :=
    (show PosCopy (x n) (x 0) G f from ⟨Resp.mono,Resp.fix,Resp.bound,Resp.keep⟩).restrict Gm
  have lG : y i ∈ G₀ := by simp [G₀]
  have aG : a ∈ G₀ := by simp [G₀]
  have dG : d ∈ G₀ := by simp [G₀]
  have wG : w ∈ G₀ := by simp [G₀]
  have Fd := ET _ _ Resp (fun _ m => I (by simp [G₁,m]))
  have Fr := AT _ _ Resp (fun _ m => I (by simp [G₁,m]))
  have Bounds (z) (m : z ∈ G₀) : f z ≤ t := (Pos.bound _ m).le.trans (Xc.trans Ct)
  have Low (z) (m : z ∈ G₀) (H : z < d) : z ≤ r := by
    simp only [G₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,le_rfl,(lt_irrefl _ H).elim,da.not_gt H |>.elim,
      (da.trans_le AW).not_gt H |>.elim,(dY).not_gt H |>.elim,Fn _ m H]
  have AJ : SourceRowsBefore (o) d a t δ :=
    fun _ g A R => Rows _ g (no_step_of_reach R g) A
  have Norm := normalize_before_ordered_ceiling hreg U da AJ M Pos
    (by simp [G₀]) dG (ac.trans Ct) le_rfl BL Bounds Reg nz rd (by simp [G₀]) Low Fr lG (reach_le R) Fd
    ((Pos.mono _ dG _ aG da).trans Fa) ((all_origin_floor hreg Q U M AJ e V s R Yt Md Marks).1.trans_eq
    (Resp.pin _ s.le (Gm lG)).symm)
  let g := restoreThrough d f
  have Eq (z) (H : d < z) : g z = f z := if_neg H.not_ge
  refine ⟨g,Norm.restrict Finset.subset_union_right,if_pos le_rfl,
    (Eq _ da).trans_lt Fa,(Eq _ (da.trans_le AW)).trans Fw⟩

include hreg in
/-- An interior outgoing motion cannot be clipped at an earlier
roof that still covers its left roof and the successor of the
first output: its earlier image would violate a source row. -/
theorem no_exact_interior_pin_below_earlier_clip
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach a (y i)) (Yt : y i ≤ t)
    (AW : a < w) (K : w ⋖ k) (P : DirectPin a w k)
    (KL : k < c) (L : c < y n) (Xc : x n ≤ c) (Ct : c ≤ t)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    :
    ¬ExactDrop a w n x y := by
  classical
  intro Exact
  have da := M.choose_spec.1
  have W := K.lt.trans KL
  have Lower (F : Finset Ω) (LF : ∀ z ∈ F, z ≤ c) :=
    normalized_lowering_below_clip hreg U M Q Rows e V s R Yt
      AW.le W.le Xc Ct L Md Marks Exact F LF
  have Move : Motion d c a w := by
    refine ⟨AW,unfold_E.mpr ⟨trip_shape da AW.le W,?_⟩⟩
    intro F LF
    let G := F
    have S : F ⊆ G := Finset.Subset.refl _
    obtain ⟨f,C,Fd,_,Fw⟩ := Lower G (fun _ m => (LF _ m).le)
    refine ⟨f,fun _ m _ p => C.mono _ (S m) _ (S p),fun _ m => C.fix _ (S m),?_,
      fun z m => (C.bound _ (S m)).trans_le Xc,?_⟩
    · intro j s m
      interval_cases j
      exacts [Fd,Fw,(lt_irrefl _ (LF _ m)).elim]
    intro n x y E On
    exact C.keep _ _ _ E (fun j m => ⟨S (On _ m).1,S (On _ m).2⟩)
  let F : Finset Ω := {d,a,w,k,c}
  obtain ⟨g,Pos,Gd,Ga,Gw⟩ := Lower F (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    exacts [(da.trans (AW.trans W)).le,(AW.trans W).le,W.le,KL.le,le_rfl])
  have DG : d ∈ F := by simp [F]
  have AG : a ∈ F := by simp [F]
  have WG : w ∈ F := by simp [F]
  have KG : k ∈ F := by simp [F]
  have LG : c ∈ F := by simp [F]
  have Move' : Motion d (g c) (g a) a := by
    have H := Move.map Pos DG AG WG LG
    rwa [Gd,Gw] at H
  have P' := P.map Pos AG WG KG
  have R : Reach (g a) a := Gw ▸ P'.reach
  have dG := Gd.symm.trans_lt (Pos.mono _ DG _ AG da)
  have Act := (ChainActive.before hreg (.inr M) R dG.le).resolve_left dG.ne'
  have Start : Marked (Response 2 (triple d (g a) (g c)) (triple d a (g c)) E E) (g c) d d :=
    ⟨{d},by simpa using Gd.symm.trans_lt (Pos.mono _ DG _ LG (da.trans (AW.trans W))),
      fun _ _ f H => (f.pin 0 (by decide) (H (Finset.mem_singleton_self _))).ge⟩
  rcases Rows _ Ga (no_step_of_reach R Ga) Act Move'.2 ((Pos.bound _ LG).trans ((e.shape.le _ le_rfl).trans_lt V)) (i:=1) (by decide) Ga.le
    (AW.le.trans (W.le.trans Ct)) R Start with ⟨_,Eq⟩|Esc
  · exact Ga.ne (Eq 1 (by decide) le_rfl)
  have AK := Gw.symm.trans_lt (Pos.mono _ WG _ KG K.lt)
  have Kl' := Pos.mono _ KG _ LG KL
  exact Esc.step.2 AK Kl'


#print axioms normalized_lowering_below_clip
#print axioms no_exact_interior_pin_below_earlier_clip
end LogicUnity.CrossRepo.DotJointPinsReachLimitBoundedInteriorClip
