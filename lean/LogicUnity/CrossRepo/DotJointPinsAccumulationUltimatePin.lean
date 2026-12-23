import LogicUnity.CrossRepo.DotJointPinsAccumulationShellTransition

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationUltimatePin

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_refl)
open JointPinsStageOne
open DotJointPinsAccumulationFrameShield
open DotJointPinsAccumulationShellTransition DotJointPinsAccumulationFrameLimit DotJointPinsAccumulationPlateauShield DotJointPinsAccumulationFramePlateau
open DotJointPinsReachLimitPlainRows DotJointPinsReachLimitOutgoingHorizon
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationFrameRestore
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationFrameTransition
open DotJointPinsAccumulationPlateauCompress

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ a h : Ω}

/-- The first-mark alternative at the unpinned moving accumulation uses
only earlier reach sources: the cofinal frames supply plain repair plans. -/
theorem shell_cofinal_row_iff (U : QuietObstruction q d t δ)
    (Top : IsGreatest {v | Reach a v} h) (ht : h ≤ t)
    (C : ReachCofinal a a) (M : AnyMotion (o) d a)
    (P : PlainPrior d a t δ) (NP : ¬IncomingPin d a)
    (Good : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b) :
    RowGuard d a t δ ↔ ¬∃ w k, a < w ∧ w < h ∧ w ⋖ k ∧ k < δ ∧ DirectPin a w k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  constructor
  · intro A ⟨w,k,aw,wh,K,kδ,Pin⟩
    have Md : Marked (Response 1 (cons a (fun _ => k)) (cons w (fun _ => k)) E E) k d d := by
      refine ⟨{d},fun z m => ?_,fun _ _ V I => (V.fix _ (I (by simp)) M.choose_spec.1).ge⟩
      obtain rfl := Finset.mem_singleton.mp m
      exact M.choose_spec.1.trans (aw.trans K.lt)
    have W := A Pin kδ (i:=0) (by decide) aw.le (wh.le.trans ht) Pin.reach Md
    exact aw.ne (W.2 0 (by decide) le_rfl)
  · intro No n x y i e V si ay yt R Md
    have Origins : ∀ a', PinnedFrom d a' a → Marked (Response n x y E E) (y n) a' a' :=
      fun _ T => (NP ⟨_,T⟩).elim
    obtain ⟨Floor,Fix⟩ := cofinal_origin_floor hreg C U M
      (PlainPrior.source_rows hreg P) e V si R yt Md Origins
    have Land : Marked (Response n x y E E) (y n) a (y i) :=
      ⟨{y i}, by simpa using e.shape.right _ _ si le_rfl,
        fun _ _ H S => Floor.trans_eq (H.pin _ si.le (S (Finset.mem_singleton_self _))).symm⟩
    obtain ⟨w,⟨aw,W⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min
      {w | a ≤ w ∧ Marked (Response n x y E E) (y n) a w} ⟨y i,ay,Land⟩
    have wy : w ≤ y i := le_of_not_gt (Min _ ⟨ay,Land⟩)
    rcases aw.eq_or_lt with rfl | aw
    · refine ⟨W,fun m sm xm => ?_⟩
      rcases xm.eq_or_lt with E | L
      · exact marked_finite e W sm (E.symm ▸ FiniteLayer.base _)
      exact Fix _ sm L
    obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder w
    have Roof := wy.trans_lt (e.shape.right _ _ si le_rfl)
    have kδ := (le_of_not_gt (K.2 Roof)).trans_lt V
    have Pin := plateau_first_mark_pin hreg C M U (PlainPrior.source_rows hreg P)
      Good e V le_rfl si R yt aw wy K Md Origins W (fun z az zw Z => Min _ ⟨az,Z⟩ zw)
    have Rk := quiet_outgoing_roof_reached hreg U C M ((reach_le Top.1).trans ht) Pin aw K
    exact (No ⟨w,k,aw,K.lt.trans_le (Top.2 Rk),K,kδ,Pin⟩).elim

/-- If the plateau's accumulation has an ordinary row, its successor is
a genuine relative seed, even though the accumulation has no reach parent. -/
theorem shell_cofinal_seed (U : QuietObstruction q d t δ)
    (ah : a < h) (ht : h ≤ t) (T : Reach a h)
    (P : PlainPrior d a t δ) (Outer : OutsideGuard d a h δ)
    (Co : ∀ z < a, ∃ s, z < s ∧ s < a ∧ AnyMotion (o) d s)
    (da : d < a) (Row : RowGuard d a t δ) {k : Ω} (K : a ⋖ k) :
    PocketBelow d a k h δ := by
  classical
  refine ⟨K.lt,le_of_not_gt (K.2 ah),?_,?_,?_,?_⟩
  · exact fun _ _ au uk _ => (au.not_ge (K.le_of_lt uk)).elim
  · exact fun _ _ uk => ⟨a,K.le_of_lt uk,K.lt,PrefixLevel.base _⟩
  · exact fun _ _ _ au uk _ _ => (le_antisymm (K.le_of_lt uk) au) ▸ ChainStop.base d a _
  intro n i x y e V ky Md si ax xk
  have X := le_antisymm (K.le_of_lt xk) ax
  refine (e.shape.le _ si.le).eq_or_lt.resolve_right fun N => ?_
  have Y := X.symm.trans_lt N
  rcases le_or_gt (y i) h with yh | hy
  · have A := Row e V si Y.le (yh.trans ht) (T.lower Y.le yh) Md
    exact N.ne (A.2 i si.le X.le)
  have Fx : FixThrough d n x y := by
    by_contra NF
    obtain ⟨r,dr,ra,F⟩ := Co d da
    haveI : NoMaxOrder Ω := hreg.noMaxOrder
    obtain ⟨s,S⟩ := exists_covBy_of_noMaxOrder r
    have sa := le_of_not_gt (S.2 ra)
    have Pin := QuietObstruction.direct hreg U (F.choose_spec.trim S) (sa.trans (ah.le.trans ht))
    let A : Finset Ω := {d,r,s,y i}
    have yY := e.shape.right _ _ si le_rfl
    have yt := U.base.proper _ _ _ e V _ si (U.limit.1.le.trans (da.le.trans X.ge)) (X.trans_le (ah.le.trans ht))
    obtain ⟨f,_,W,df,fx,R,Fy⟩ := rising_replies hreg U e V si (da.trans Y) yt Md NF A (by
      intro z m
      simp only [A,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl | rfl | rfl | rfl
      exacts [da.trans (Y.trans yY),ra.trans (Y.trans yY),sa.trans_lt (Y.trans yY),yY])
    have Aa := P _ df (fx.trans_eq X) (X ▸ R)
    have Pm := Pin.map W (by simp [A]) (by simp [A]) (by simp [A])
    have Fr := W.mono _ (by simp [A]) _ (by simp [A]) dr
    have Fh := (W.mono _ (by simp [A]) _ (by simp [A]) (ra.trans Y)).trans_eq (Fy.trans X)
    exact plain_root_has_no_outpin hreg U df Aa Fr Fh (ah.le.trans ht) Pm.reach ⟨df,Fr,_,Pm⟩
  exact Outer e V si ax (X.trans_le ah.le) hy Md Fx


def PlateauSegments (d r a h δ : Ω) : Prop :=
  ∀ v, r ≤ v → v < a → ∃ s u, s ≤ v ∧ v < u ∧ u ≤ a ∧
    PocketBelow d s u h δ ∧ IsGreatest {z | Reach s z} h

/-- A bad shell cannot continue forever by merely changing its ordinary
root. At the least remaining horizon the full set of covered continuations
has a supremum, where there must be a real outgoing pin. -/
theorem bad_shell_forces_outgoing_pin (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (No : ¬PathSuccess (o) q d t δ)
    {r₀ h₀ : Ω} (F : BadShell hreg q d t δ r₀ h₀) :
    ∃ r a h w k, h ≤ h₀ ∧ d < r ∧ r < a ∧ a < w ∧ w < h ∧
      w ⋖ k ∧ k < δ ∧ DirectPin a w k ∧ IsGreatest {v | Reach a v} h ∧
      ReachCofinal a a ∧ AnyMotion (o) d a ∧ PlainPrior d a t δ ∧ ¬IncomingPin d a ∧
      FrameBefore d a δ ∧ OutsideGuard d a h δ ∧ PlateauSegments d r a h δ := by
  classical
  let Horizons := {h | ∃ r, BadShell hreg q d t δ r h}
  obtain ⟨h,⟨r,R⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min Horizons ⟨h₀,r₀,F⟩
  have hh := le_of_not_gt (Min h₀ ⟨r₀,F⟩)
  let Path := {u | r ≤ u ∧ BadShell hreg q d t δ u h ∧ PlateauSegments d r u h δ}
  have Base : r ∈ Path :=
    ⟨le_rfl,R,fun _ rv vr => (vr.not_ge rv).elim⟩
  have Next (u : Ω) (A : u ∈ Path) : ∃ s, u < s ∧ s ∈ Path ∧ ¬ReachCofinal s s := by
    obtain ⟨s,l,us,lh,S,P,NC⟩ := bad_shell_next hreg U J No A.2.1
    have E := lh.eq_or_lt.resolve_right (Min _ ⟨s,S⟩)
    subst l
    refine ⟨s,us,⟨A.1.trans us.le,S,?_⟩,NC⟩
    intro v rv vs
    rcases lt_or_ge v u with vu | uv
    · obtain ⟨b,c,bv,vc,cu,Pc,Tc⟩ := A.2.2 v rv vu
      exact ⟨b,c,bv,vc,cu.trans us.le,Pc,Tc⟩
    exact ⟨u,s,uv,vs,le_rfl,P,A.2.1.shell.top⟩
  obtain ⟨a,Upper,Least⟩ := (@wellFounded_lt Ω _ _).has_min
    {b | ∀ u ∈ Path, u ≤ b} ⟨h,fun u H => H.2.1.shell.longer.le⟩
  have ah : a ≤ h := le_of_not_gt (Least h (fun u H => H.2.1.shell.longer.le))
  have Below (u : Ω) (H : u ∈ Path) : u < a := by
    obtain ⟨s,us,S,_⟩ := Next u H
    exact us.trans_le (Upper s S)
  have ra := Below r Base
  have da := R.low.trans ra
  have Later (z : Ω) (za : z < a) : ∃ s, z < s ∧ s ∈ Path := by
    by_contra! N
    exact Least z (fun s S => le_of_not_gt (fun L => N s L S)) za
  have Cof (z : Ω) (za : z < a) : ∃ s, z < s ∧ s < a ∧ s ∈ Path ∧ ¬ReachCofinal s s := by
    obtain ⟨u,zu,U'⟩ := Later z za
    obtain ⟨s,us,S,NC⟩ := Next u U'
    exact ⟨s,zu.trans us,Below s S,S,NC⟩
  have C (z : Ω) (za : z < a) : ∃ s, z < s ∧ s < a ∧
      IsGreatest {v | Reach s v} h ∧ AnyMotion (o) d s ∧
      PlainAnchor d s t δ ∧ PlainPrior d s t δ := by
    obtain ⟨s,zs,sa,F',_⟩ := Cof z za
    have FS := F'.2.1
    exact ⟨s,zs,sa,FS.shell.top,FS.moves,FS.plain,FS.prior⟩
  have gd := (botElem_le hreg _).trans_lt U.limit.1
  obtain ⟨AH,Top,CA,M,Pr,NP⟩ := frame_limit hreg da gd ah C
  have ht := R.shell.bound
  have B : FrameBefore d a δ := by
    intro n i x y e V ay Md si dx xa
    obtain ⟨s,xs,sa,F',_⟩ := Cof (x i) xa
    exact F'.2.1.before e V (sa.trans ay) Md si dx xs
  have O : OutsideGuard d a h δ := by
    intro n i x y e V si ax xh hy Md Fix
    exact R.outside e V si (ra.le.trans ax) xh hy Md Fix
  have Seg : PlateauSegments d r a h δ := by
    intro v rv va
    obtain ⟨s,vs,sa,F',_⟩ := Cof v va
    obtain ⟨b,c,bv,vc,cs,P,T⟩ := F'.2.2 v rv vs
    exact ⟨b,c,bv,vc,cs.trans sa.le,P,T⟩
  have Good (z : Ω) (za : z < a) : ∃ b, z < b ∧ b < a ∧ Reach b a ∧
      ¬ReachCofinal b b ∧ ¬IncomingPin d b := by
    obtain ⟨s,zs,sa,F',N⟩ := Cof z za
    have FS := F'.2.1
    exact ⟨s,zs,sa,(show Reach s h from FS.shell.top.1).lower sa.le ah,N,FS.plain.no_incoming⟩
  have Pin : ∃ w k, a < w ∧ w < h ∧ w ⋖ k ∧ k < δ ∧ DirectPin a w k := by
    by_contra N
    have Row := (shell_cofinal_row_iff hreg U Top ht CA M Pr NP Good).mpr N
    have A : PlainAnchor d a t δ := ⟨Row,NP⟩
    have Bad : ¬FrameShield d a h t δ :=
      fun G => R.shield_bad (plateau_shield_transfer hreg U R.moves ra AH ht Top Pr A B Seg G)
    haveI : NoMaxOrder Ω := hreg.noMaxOrder
    obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder a
    have Seed := shell_cofinal_seed hreg U AH ht Top.1 Pr O
      (fun z za => by
        obtain ⟨s,zs,sa,F',_⟩ := Cof z za
        exact ⟨s,zs,sa,F'.2.1.moves⟩) da Row K
    have In : a ∈ Path := ⟨ra.le,⟨da,A,Pr,⟨AH,Top,ht⟩,M,O,B,Bad,⟨k,Seed⟩⟩,Seg⟩
    exact (lt_irrefl a) (Below a In)
  obtain ⟨w,k,aw,wh,K,W,P⟩ := Pin
  exact ⟨r,a,h,w,k,hh,R.low,ra,aw,wh,K,W,P,Top,CA,M,Pr,NP,B,O,Seg⟩

/-- Thus the remaining stage-gap witness is a genuine outgoing pin at
a cofinal, incoming-free plateau, not an omitted finite successor shell. -/
theorem gap_forces_plateau_pin (Gap : Subtype.val (iterCore hreg 1) < coreLimit hreg) :
    ∃ q d t δ r a h w k, δ ≤ Subtype.val (iterCore hreg 1) ∧
      LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      d < r ∧ r < a ∧ a < w ∧ w < h ∧
      w ⋖ k ∧ k < δ ∧ DirectPin a w k ∧ IsGreatest {v | Reach a v} h ∧
      ReachCofinal a a ∧ AnyMotion (o) d a ∧ PlainPrior d a t δ ∧ ¬IncomingPin d a ∧
      FrameBefore d a δ ∧ OutsideGuard d a h δ ∧ PlateauSegments d r a h δ := by
  obtain ⟨q,d,t,δ,r₀,h₀,L,J,U,P,N,F⟩ := gap_has_bad_frame hreg Gap
  obtain ⟨r,a,h,w,k,_,D,A,AW,WH,K,W,Pin,T,C,M,Pr,NP,B,O,S⟩ :=
    bad_shell_forces_outgoing_pin hreg U J N (BadShell.of_frame hreg F)
  exact ⟨q,d,t,δ,r,a,h,w,k,L,J,U,P,N,D,A,AW,WH,K,W,Pin,T,C,M,Pr,NP,B,O,S⟩

#print axioms shell_cofinal_row_iff
#print axioms shell_cofinal_seed
#print axioms bad_shell_forces_outgoing_pin
#print axioms gap_forces_plateau_pin
end LogicUnity.CrossRepo.DotJointPinsAccumulationUltimatePin
