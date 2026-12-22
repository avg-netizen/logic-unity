import LogicUnity.CrossRepo.DotJointPinsReachLimitInteriorClip
namespace LogicUnity.CrossRepo.DotJointPinsReachLimitInteriorExact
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

def ExactDrop (a w : Ω) (n : ℕ) (x y : ℕ → Ω) :=
  ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
    ∃ G f, Response n x y E E G f ∧ F ⊆ G ∧ f a < a ∧ f w = a

include hreg in
/-- Below the complete reach horizon, an arbitrarily requested
finite support admits a lowering response normalized at d that
fixes the horizon and takes the literal output w exactly to a. -/
theorem normalized_lowering_at_exact_interior
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Top : IsGreatest {z | Reach a z} l) (Lt : l ≤ t)
    (Earlier : EarlierSourceTests (o) d a t δ)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n)
    (R : Reach a (y i)) (Yt : y i ≤ t) (AW : a ≤ w) (WL : w ≤ l) (L : l < y n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Wm : Marked (Response n x y E E) (y n) a w)
    (Exact : ExactDrop a w n x y)
    (F : Finset Ω) (FL : ∀ z ∈ F, z ≤ l) :
    ∃ f, PosCopy (x n) d F f ∧ f d = d ∧ f a < a ∧ f w = a ∧ f l = l := by
  classical
  have da := M.choose_spec.1
  have al := reach_le (show Reach a l from Top.1)
  have dY := da.le.trans (reach_le R)
  obtain ⟨T,TL,TT⟩ := lowering_cofinal_root_fixes_horizon hreg U M Q Top Lt
    Earlier Rows e V s R Yt L AW WL Md Wm Marks
  obtain ⟨E,EL,ET⟩ := Md
  obtain ⟨r,Reg,nz,rd,Fn,A,AL,AT⟩ := QuietObstruction.earlier_test hreg U e V s dY Yt F
  let G₀ := {o,r,d,a,w,l} ∪ F
  let G₁ := G₀ ∪ (A ∪ (E ∪ T))
  have BL (z) (m : z ∈ G₀) : z ≤ l := by
    simp only [G₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,rd.le.trans (da.le.trans al),da.le.trans al,al,WL,le_rfl,FL _ m]
  have BL' (z) (m : z ∈ G₁) : z < y n := by
    simp only [G₁,Finset.mem_union] at m
    rcases m with m|m|m|m
    exacts [(BL _ m).trans_lt L,AL _ m,EL _ m,TL _ m]
  obtain ⟨G,f,Resp,I,Fa,Fw⟩ := Exact G₁ BL'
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
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,le_rfl,(lt_irrefl _ H).elim,da.not_gt H |>.elim,
      (da.trans_le AW).not_gt H |>.elim,(da.le.trans al).not_gt H |>.elim,Fn _ m H]
  have AJ : SourceRowsBefore (o) d a t δ :=
    fun _ g A R => Rows _ g (no_step_of_reach R g) A
  have Norm := normalize_before_later_origin hreg U da AJ M Pos
    (by simp [G₀]) dG Top.1 Lt BL Bounds Reg nz rd (by simp [G₀]) Low Fr lG al Fd
    ((Pos.mono _ dG _ aG da).trans Fa) (al.trans_eq Fl.symm)
  let g := restoreThrough d f
  have Eq (z) (H : d < z) : g z = f z := if_neg H.not_ge
  refine ⟨g,Norm.restrict Finset.subset_union_right,if_pos le_rfl,
    (Eq _ da).trans_lt Fa,(Eq _ (da.trans_le AW)).trans Fw,(Eq _ (da.trans_le al)).trans Fl⟩

include hreg in
/-- A literal outward input cannot have the successor of its
output strictly below a complete earlier reach horizon. The
old copy of the motion at that horizon descends to an earlier
source, retaining an interior point and contradicting its row. -/
theorem no_exact_interior_pin_with_room_below_roof
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Top : IsGreatest {z | Reach a z} l) (Lt : l ≤ t)
    (Earlier : EarlierSourceTests (o) d a t δ)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach a (y i)) (Yt : y i ≤ t)
    (AW : a < w) (K : w ⋖ k) (P : DirectPin a w k)
    (KL : k < l) (L : l < y n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Wm : Marked (Response n x y E E) (y n) a w) :
    ¬ExactDrop a w n x y := by
  classical
  intro Exact
  have da := M.choose_spec.1
  have W := K.lt.trans KL
  have Lower (F : Finset Ω) (LF : ∀ z ∈ F, z ≤ l) :=
    normalized_lowering_at_exact_interior hreg U M Q Top Lt Earlier Rows e V s R Yt
      AW.le W.le L Md Marks Wm Exact F LF
  have Move : Motion d l a w := by
    refine ⟨AW,unfold_E.mpr ⟨trip_shape da AW.le W,?_⟩⟩
    intro F LF
    let G := insert l F
    have S : F ⊆ G := Finset.subset_insert _ _
    have lg : l ∈ G := Finset.mem_insert_self _ _
    obtain ⟨f,C,Fd,_,Fw,Fl⟩ := Lower G (by
      intro z m
      exact (Finset.mem_insert.mp m).elim Eq.le (fun H => (LF _ H).le))
    refine ⟨f,fun _ m _ p => C.mono _ (S m) _ (S p),fun _ m => C.fix _ (S m),?_,
      fun z m => (C.mono _ (S m) _ lg (LF _ m)).trans_eq Fl,?_⟩
    · intro j s m
      interval_cases j
      exacts [Fd,Fw,(lt_irrefl _ (LF _ m)).elim]
    intro n x y E On
    exact C.keep _ _ _ E (fun j m => ⟨S (On _ m).1,S (On _ m).2⟩)
  let F : Finset Ω := {d,a,w,k,l}
  obtain ⟨g,Pos,Gd,Ga,Gw,Gl⟩ := Lower F (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    exacts [(da.trans (AW.trans W)).le,(AW.trans W).le,W.le,KL.le,le_rfl])
  have DG : d ∈ F := by simp [F]
  have AG : a ∈ F := by simp [F]
  have WG : w ∈ F := by simp [F]
  have KG : k ∈ F := by simp [F]
  have LG : l ∈ F := by simp [F]
  have Move' : Motion d l (g a) a := by
    have H := Move.map Pos DG AG WG LG
    rwa [Gd,Gw,Gl] at H
  have P' := P.map Pos AG WG KG
  have R : Reach (g a) a := Gw ▸ P'.reach
  have dG := Gd.symm.trans_lt (Pos.mono _ DG _ AG da)
  have Act := (ChainActive.before hreg (.inr M) R dG.le).resolve_left dG.ne'
  have Start : Marked (Response 2 (triple d (g a) l) (triple d a l) E E) l d d :=
    ⟨{d},by simpa using da.trans (AW.trans W),
      fun _ _ f H => (f.pin 0 (by decide) (H (Finset.mem_singleton_self _))).ge⟩
  rcases Rows _ Ga (no_step_of_reach R Ga) Act Move'.2 (L.trans V) (i:=1) (by decide) Ga.le
    (AW.le.trans (W.le.trans Lt)) R Start with ⟨_,Eq⟩|Esc
  · exact Ga.ne (Eq 1 (by decide) le_rfl)
  have AK := Gw.symm.trans_lt (Pos.mono _ WG _ KG K.lt)
  have Kl' := (Pos.mono _ KG _ LG KL).trans_eq Gl
  exact Esc.step.2 AK Kl'


include hreg in
/-- If the actual input is within the hinge pair, the first
marked output admits an exact lowering response on every
finite test. A strictly larger active image cannot fit at the
inactive successor. -/
theorem exact_drop_of_output_at_hinge
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (K : a ⋖ k) (KT : k ≤ t)
    (e : E n x y) (s : i < n) (XK : x i ≤ k) (WY : w ≤ y i)
    {u : Ω} (AW : a < w) (Wu : w ⋖ u) (UY : u < y n)
    (P : DirectPin a w u)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Wm : Marked (Response n x y E E) (y n) a w)
    (No : ¬Marked (Response n x y E E) (y n) a a) :
    ExactDrop a w n x y := by
  classical
  intro F FL
  obtain ⟨A,AL,AT⟩ := Md
  obtain ⟨B,BL,BT⟩ := Wm
  let G₀ := ({d,a,w,u,y i} : Finset Ω) ∪ F
  let H := G₀ ∪ (A ∪ B)
  have Low (z) (m : z ∈ H) : z < y n := by
    simp only [H,G₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with ((rfl|rfl|rfl|rfl|rfl)|m)|m|m
    exacts [M.choose_spec.1.trans (AW.trans (Wu.lt.trans UY)),AW.trans (Wu.lt.trans UY),
      Wu.lt.trans UY,UY,e.shape.right _ _ s le_rfl,FL _ m,AL _ m,BL _ m]
  unfold Marked at No
  push Not at No
  obtain ⟨G,f,R,I,Fa⟩ := No H Low
  have S : G₀ ⊆ G := Finset.subset_union_left.trans I
  have D := AT _ _ R (fun _ m => I (by simp [H,m]))
  have W := BT _ _ R (fun _ m => I (by simp [H,m]))
  have Pos : PosCopy (x n) (x 0) G f := ⟨R.mono,R.fix,R.bound,R.keep⟩
  have AG : a ∈ G := S (by simp [G₀])
  have WG : w ∈ G := S (by simp [G₀])
  have Yi : y i ∈ G := S (by simp [G₀])
  have Map := P.map Pos AG WG (S (by simp [G₀]))
  have FW : f w ≤ k := (WY.eq_or_lt.elim (fun E => (congrArg f E).le)
    (fun E => (Pos.mono _ WG _ Yi E).le)).trans ((R.pin _ s.le Yi).le.trans XK)
  have Fd := D.trans_lt (Pos.mono _ (S (by simp [G₀])) _ AG M.choose_spec.1)
  have RA := Map.reach.lower Fa.le W
  have Ma := (ChainActive.before hreg (.inr M) RA Fd.le).resolve_left Fd.ne'
  have Move := Map.active hreg Ma (Pos.mono _ AG _ WG AW)
  have Safe := QuietObstruction.safe_succ hreg U M K KT
  exact ⟨G,f,R,Finset.subset_union_right.trans S,Fa,
    W.antisymm' (K.le_of_lt (FW.lt_of_ne fun E => Safe (E ▸ Move)))⟩

#print axioms normalized_lowering_at_exact_interior
#print axioms no_exact_interior_pin_with_room_below_roof
#print axioms exact_drop_of_output_at_hinge
end LogicUnity.CrossRepo.DotJointPinsReachLimitInteriorExact
