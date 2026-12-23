import LogicUnity.CrossRepo.JointPinsClosureLimitHorizon

/-!
# Protecting a roof using one earlier interval

Retain reach-closed intervals with immediate internal motions when taking a supremum.
An earlier pin diagram with one point above its roof excludes an active copy of the
base in *any* of those intervals. The extra point may be the new roof itself.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
  JointPinsFiniteGapRigidity JointPinsClosureFiniteRankAdvance JointPinsClosureStuckLimit
  JointPinsClosureLimitHorizon SubtleOmega
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ z₀ : Ω}
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg

/-- Pointwise coverage is enough. Neither an enumeration nor a choice of adjacent
endpoints is needed at a limit. -/
def IntervalCover (z₀ d r : Ω) : Prop :=
  ∀ u, d < u → u < r → ∃ b c, b ≤ u ∧ u ≤ c ∧ ImmediateBetween z₀ d b c ∧
    ∀ ⦃v y⦄, d < v → v ≤ c → Reach v y → y ≤ c

theorem IntervalCover.base (K : d ⋖ r) : IntervalCover z₀ d r :=
  fun _ h m => (K.2 h m).elim

theorem IntervalCover.extend (C : IntervalCover z₀ d r)
    (I : ImmediateBetween z₀ d r c) (Closed : ∀ ⦃v y⦄, d < v → v ≤ c → Reach v y → y ≤ c)
    (K : c ⋖ j) : IntervalCover z₀ d j := by
  intro u du uj
  rcases lt_or_ge u r with ur | ru
  · exact C _ du ur
  exact ⟨r, c, ru, K.le_of_lt uj, I, Closed⟩

/-- An image of the base carries an outgoing direct pin, so only points
with cofinal reach need a witness. Closure is needed only from that point. -/
def CofinalCover (z₀ d r : Ω) : Prop :=
  ∀ u, d < u → u < r → ReachCofinal u u →
    ∃ b c, b ≤ u ∧ ImmediateBetween z₀ d b c ∧ ∀ ⦃y⦄, Reach u y → y ≤ c

theorem IntervalCover.cofinal (C : IntervalCover z₀ d r) : CofinalCover z₀ d r := by
  intro u du ur _
  obtain ⟨b,c,bu,uc,I,Z⟩ := C _ du ur
  exact ⟨b,c,bu,I,fun _ => Z du uc⟩

theorem CofinalCover.extend (C : CofinalCover z₀ d r)
    (I : ImmediateBetween z₀ d r c) (Closed : ∀ ⦃v y⦄, d < v → v ≤ c → Reach v y → y ≤ c)
    (K : c ⋖ j) : CofinalCover z₀ d j := by
  intro u du uj L
  rcases lt_or_ge u r with ur | ru
  · exact C _ du ur L
  exact ⟨r,c,ru,I,fun _ => Closed du (K.le_of_lt uj)⟩

/-- The old pin forbids a moved active base anywhere under the cover, even if the
copy sends the new roof up. -/
theorem CofinalCover.exclude (C : CofinalCover (o) d r)
    (B : PinInterval d b) (bj : b < j) (R : Reach d j) :
    ∃ A : Finset Ω, (∀ u ∈ A, u ≤ j) ∧
      ∀ ⦃F s f⦄, A ⊆ F → PosCopy s d F f → AnyMotion (o) d (f d) → r ≤ f d := by
  classical
  obtain ⟨a, p, w, k, da, pb, Q, aw, wk, kb, H, L⟩ := B
  let A : Finset Ω := {d, a, p, w, k, b, j}
  refine ⟨A, ?_, ?_⟩
  · intro u hu
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [reach_le R, (reach_le L).trans bj.le, pb.trans bj.le,
      (wk.trans (kb.trans bj)).le, (kb.trans bj).le, bj.le, le_rfl]
  intro F s f S P M
  by_contra! fr
  have df := M.choose_spec.1
  have dF : d ∈ F := S (by simp [A])
  have aF : a ∈ F := S (by simp [A])
  have pF : p ∈ F := S (by simp [A])
  have wF : w ∈ F := S (by simp [A])
  have kF : k ∈ F := S (by simp [A])
  have bF : b ∈ F := S (by simp [A])
  have jF : j ∈ F := S (by simp [A])
  have Lf := (Q.map P dF aF pF).cofinal (P.mono _ dF _ aF da)
  obtain ⟨v, c, vf, I, T⟩ := C _ df fr Lf
  have fj := T (show Reach (f d) (f j) from P.keep 0 _ _ R (fun _ _ => ⟨dF,jF⟩))
  have fa := P.mono _ dF _ aF da
  have Ma := (Q.map P dF aF pF).active hreg M fa
  have Ra : Reach (f a) (f w) :=
    P.keep 0 _ _ (L.lower aw.le (wk.trans kb).le) (fun _ _ => ⟨aF,wF⟩)
  have W := (H.map P aF wF bF).motion
    ((botElem_le hreg _).trans_lt (df.trans fa)) (P.mono _ aF _ wF aw)
  have K := I (vf.trans fa.le) Ma Ra W ((P.mono _ bF _ jF bj).trans_le fj)
  exact K.2 (P.mono _ wF _ kF wk) (P.mono _ kF _ bF kb)

theorem CofinalCover.active (C : CofinalCover (o) d r)
    (B : PinInterval d b) (bj : b < j) (R : Reach d j) (jr : j ≤ r)
    (T : BlockThrough d d j j) : ActiveLevel (o) d j := by
  classical
  obtain ⟨A, L, X⟩ := C.exclude hreg B bj R
  obtain ⟨G, H, Z⟩ := T
  refine ⟨{d, j} ∪ A ∪ G, ?_, ?_⟩
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hu
    rcases hu with ((rfl | rfl) | m) | m
    exacts [reach_le R, le_rfl, L _ m, H _ m]
  intro F s f S P M
  rcases M with E | M
  · exact Z _ (Finset.subset_union_right.trans S) _ _ P E E.ge
  have ff := X (Finset.subset_union_right.trans (Finset.subset_union_left.trans S)) P M
  obtain ⟨a, _, _, _, da, _, _, aw, wk, kb, _⟩ := B
  exact (jr.trans ff).trans
    (P.mono _ (S (by simp)) _ (S (by simp)) (da.trans (aw.trans (wk.trans (kb.trans bj))))).le


/-- The joint induction hypothesis records a previous pin as well as the half-open
cover. Only the first step has to supply its own active test. -/
def CoveredEnd (z₀ d j t δ : Ω) : Prop :=
  ∃ c, c ⋖ j ∧ ProtectedThroughAct z₀ d c t δ ∧ PinInterval d c ∧ IntervalCover z₀ d j

theorem CoveredEnd.below (F : CoveredEnd z₀ d j t δ) : ProtectedBelow z₀ d j t δ := by
  obtain ⟨_, K, D, _⟩ := F
  exact D.to_below K

theorem CoveredEnd.next (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (No : ¬PathSuccess (o) q d t δ)
    (PB : ProtectedBelow (o) d r t δ) (C : IntervalCover (o) d r)
    (K : b ⋖ r) (db : d ≤ b) (A : ActiveLevel (o) d b) :
    ∃ j, r < j ∧ CoveredEnd (o) d j t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨a, ra, _, M, Early, I, Rows⟩ :=
    unpassed_path_requires_interior_from hreg U J PB No
  have H : ∀ u, b < u → r ≤ u := fun _ bu => le_of_not_gt (K.2 bu)
  obtain ⟨w,k,c,D⟩ := InteriorE_sealed_above hreg U PB ra M A H (K.lt.trans ra) I Rows
  have P := D.protectedThroughAct_above hreg U J PB ra db A H (K.lt.trans ra) M Early Rows
  obtain ⟨j,K'⟩ := exists_covBy_of_noMaxOrder c
  exact ⟨j, ra.trans ((reach_le D.reach).trans_lt K'.lt), c, K', P,
    D.interval hreg U M, C.extend (D.immediate_from hreg U ra Rows) P.through.closed K'⟩

/-- Supremum of the covered ends, including all their local data. -/
structure MaxCover (z₀ d r t δ : Ω) : Prop where
  below : ProtectedBelow z₀ d r t δ
  cover : IntervalCover z₀ d r
  limit : ¬Step r
  bounds : ∀ j, CoveredEnd z₀ d j t δ → j ≤ r
  cofinal : ∀ x < r, ∃ j, CoveredEnd z₀ d j t δ ∧ x < j ∧ j < r

theorem MaxCover.exists_of_failure (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (No : ¬PathSuccess (o) q d t δ) :
    ∃ r, MaxCover (o) d r t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,K⟩ := exists_covBy_of_noMaxOrder d
  obtain ⟨j,_,E⟩ := CoveredEnd.next hreg U J No (ProtectedBelow.of_base U K)
    (IntervalCover.base K) K le_rfl (ActiveLevel.base (o) d)
  let S : Set Ω := {u | CoveredEnd (o) d u t δ}
  obtain ⟨r,PB,UB,Or⟩ := ProtectedBelow.exists_max_of_family hreg S
    ⟨j,E⟩ (fun _ h => CoveredEnd.below h)
  have N : r ∉ S := by
    rintro ⟨b,K',D,_,C⟩
    obtain ⟨j',rj,F⟩ := CoveredEnd.next hreg U J No PB C K' D.through.low D.activeLevel
    exact rj.not_ge (UB _ F)
  obtain ⟨L,T⟩ := Or.resolve_left N
  refine ⟨r,PB,?_,L,UB,T⟩
  intro u du ur
  obtain ⟨_,⟨_,_,_,_,C⟩,uj,_⟩ := T _ ur
  exact C _ du uj

theorem MaxCover.pin (X : MaxCover z₀ d r t δ) :
    ∃ b, b < r ∧ PinInterval d b := by
  obtain ⟨_,⟨b,K,_,B,_⟩,_,jr⟩ := X.cofinal d X.below.low
  exact ⟨b, K.lt.trans jr, B⟩

/-- In a maximal cover, *any* sealed interior at the new obstruction is impossible.
The active test for its roof uses an earlier interval, regardless of how the new
interior was sealed. -/
theorem MaxCover.no_seal (X : MaxCover (o) d r t δ) (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (ra : r < a) (M : AnyMotion (o) d a)
    (Early : EarlierSourceGeometryFrom (o) d r a t δ)
    (Rows : RowsFrom (o) d r a t δ) (D : SealedInterior d a w k c t) : False := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,br,B⟩ := X.pin
  obtain ⟨j,K⟩ := exists_covBy_of_noMaxOrder c
  have rc := ra.trans_le (reach_le D.reach)
  have C := X.cover.extend (D.immediate_from hreg U ra Rows)
    (fun _ _ => D.test.isolates D.low D.reach) K
  have R := (U.limit.reach hreg U.lt.le).2.lower (X.below.low.trans rc).le D.bound
  have Act := C.cofinal.active hreg B (br.trans rc) R K.le (roof_blockThrough_from hreg U ra M D Rows)
  have P := D.protectedThroughAct_of_roof hreg U J X.below ra Act M Early Rows
  exact (rc.trans K.lt).not_ge (X.bounds j ⟨c,K,P,D.interval hreg U M,C⟩)


open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitCoreReduction
  DotJointPinsReachLimitRestoreOrigin

/-- The data obtained before making a test for the first interior obstruction. -/
structure InteriorRoof (z₀ d r a w k c t δ : Ω) : Prop where
  above : r < a
  active : AnyMotion z₀ d a
  early : EarlierSourceGeometryFrom z₀ d r a t δ
  rows : RowsFrom z₀ d r a t δ
  interior : InteriorE d a t δ
  lt : a < w
  first : w ⋖ k
  second : k ⋖ c
  pin : DirectPin a w k
  longPin : DirectPin a w c
  reach : Reach a c
  bound : c ≤ t

theorem ProtectedBelow.interiorRoof (PB : ProtectedBelow (o) d r t δ)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (No : ¬PathSuccess (o) q d t δ) :
    ∃ a w k c, InteriorRoof (o) d r a w k c t δ := by
  obtain ⟨a,ra,_,M,Early,I,Rows⟩ := unpassed_path_requires_interior_from hreg U J PB No
  obtain ⟨n,x,y,i,w,k,e,s,R,Y,V,AW,WY,K,KY,P,Ka,Md,Marks,Wm,First⟩ := I.witness
  obtain ⟨H,Pin,Ra,T⟩ := skip_interior_roof_exact hreg U M I.reachLimit I.origins
    (PB.rows_before Rows ra.le le_rfl) e V s R Y AW WY K KY P Ka Md Marks Wm First
  exact ⟨a,w,k,y n,ra,M,Early,Rows,I,AW,K,H,P,Pin,Ra,T⟩

theorem InteriorRoof.seal (D : InteriorRoof z₀ d r a w k c t δ)
    (A : BlockThrough d d a c) : SealedInterior d a w k c t :=
  ⟨D.active.choose_spec.1, D.lt, D.first, D.second, D.pin, D.longPin,
    D.reach, D.bound, A, D.interior.origins⟩

/-- A remaining obstruction forces the protected limit itself to be active and
its greatest reach to lie strictly above the *whole* first roof. -/
theorem MaxCover.over (X : MaxCover (o) d r t δ) (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (D : InteriorRoof (o) d r a w k c t δ)
    (G : SourceGeometry (o) d d r t δ l) (N : ∀ z, l < z → ¬Age d r z) :
    c < l ∧ AnyMotion (o) d r ∧ RowGuard d r t δ ∧ ¬BlockThrough d d a c := by
  have H : ¬BlockThrough d d a c := fun A =>
    X.no_seal hreg U J D.above D.active D.early D.rows (D.seal A)
  have cl : c < l := by
    by_contra! lc
    have T := blockThrough_of_protected_limit hreg X.below G.top.1 N
    exact H (long_pin_block_above_of_horizon_le hreg U D.above D.active T lc D.rows
      D.longPin D.reach D.lt D.first.lt D.second.lt D.bound)
  have ra : Reach r a := (show Reach r l from G.top.1).lower D.above.le
    ((reach_le D.reach).trans cl.le)
  exact ⟨cl, (ChainActive.before hreg (.inr D.active) ra X.below.low.le).resolve_left
    X.below.low.ne', G.row.plain hreg X.below.no_incoming X.below.no_cofinal, H⟩

theorem gap_nested_interior (Gap : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ q d t δ r l a w k c,
      δ ≤ (iterCore hreg 1).1 ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      MaxCover (o) d r t δ ∧ SourceGeometry (o) d d r t δ l ∧ (∀ z, l < z → ¬Age d r z) ∧
      InteriorRoof (o) d r a w k c t δ ∧ c < l ∧ AnyMotion (o) d r ∧ RowGuard d r t δ ∧
      ¬BlockThrough d d a c := by
  obtain ⟨q,d,t,δ,S,J,U,_,P,No⟩ := first_path_in_gap hreg Gap
  obtain ⟨r,X⟩ := MaxCover.exists_of_failure hreg U J No
  obtain ⟨l,G,N⟩ := X.below.at_limit_geometry hreg U J X.limit
  obtain ⟨a,w,k,c,D⟩ := X.below.interiorRoof hreg U J No
  exact ⟨q,d,t,δ,r,l,a,w,k,c,S,J,U,P,No,X,G,N,D,X.over hreg U J D G N⟩

#print axioms SealedInterior.protectedThroughAct_of_roof
#print axioms CofinalCover.exclude
#print axioms CofinalCover.active
#print axioms MaxCover.exists_of_failure
#print axioms MaxCover.no_seal
#print axioms MaxCover.over
#print axioms gap_nested_interior

end LogicUnity.CrossRepo.JointPinsClosure
