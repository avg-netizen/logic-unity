import LogicUnity.CrossRepo.DotEClosurePacketLayer
import LogicUnity.CrossRepo.JointPinsClosureHorizonLayer
import LogicUnity.CrossRepo.JointPinsClosureSourceRow

/-!
# Transfinite layer-end climb and maximal `FixedBelow` obstruction for E-CLOSURE

Starting from `JointPinsClosure.gap_beyond_first_layer` (`d < r < a < w ⋖ k ⋖ c < j < l ≤ t < δ`),
we push unconditionally past `j` through **all** transfinite `LayerEnd`s inside `[j, l]`:

1. **`gap_beyond_transfinite_layers`** (Landmark 1, `u_min`):
   Extracts the **unique least** `u_min ∈ [j, l]` where `¬MarkFromRoot d r u_min ∨ ReachCofinal u_min u_min`.
   We prove `j < u_min < l`, `¬Step u_min`, that `u_min` is **closed under `LayerEnd`**
   (`∀ v, j ≤ v → v < u_min → ∃ w, v < w ∧ w < u_min ∧ LayerEnd v w`), that every `v ∈ [j, u_min)`
   carries `MarkFromRoot d r v ∧ FixedBelow d v δ ∧ ¬ReachCofinal v v` (and `RowGuard d v t δ` at
   every nonstep), and that `u_min` carries `FixedBelow d u_min δ`, `FlatRoof d u_min`,
   `PacketCover hreg d u_min`, `SpineStop d u_min`, `¬IncomingPin d u_min`, and the sharp dichotomy
   between `ReachCofinal u_min u_min` (`GuardTail` + `AnyMotion → SourceRow`) and
   `¬ReachCofinal u_min u_min` (`¬MarkFromRoot` + `RowGuard`).

2. **`gap_at_max_fixed_below`** (Landmark 2, `u_max`):
   Extracts the **unique maximum** `u_max ≤ l` carrying `FixedBelow d u_max δ` with no cofinal
   points in `[j, u_max)`. We prove `j < u_min ≤ u_max ≤ l`, `not_fixedBelow_horizon_succ`
   (refuting `FixedBelow d l' δ` with `noC` on `[j, l')` directly from `MaxCofinalCover`, without
   needing `MarkFromRoot`), and the exhaustive two-branch obstruction at `u_max`:
   - **Branch A (First Cofinal Limit):** `u_max < l ∧ ¬Step u_max ∧ ReachCofinal u_max u_max`,
     with `FlatRoof`, `GuardTail`, and `AnyMotion → SourceRow`.
   - **Branch B (Concrete Jump Row + Nested `SourceGeometry`):** `¬ReachCofinal u_max u_max` and
     `¬MarkFromRoot d r u_max`, with an explicit row `e : E n x y` (`y n < δ`, `u_max < y n`,
     `Marked d d`, `i < n`, `x i = u_max < y i ≤ l`, `FixThrough d n x y`, `Marked r r`),
     and at the greatest nonstep limit `w ≤ u_max` (`j < w ≤ u_max`, `w < l`, `FiniteLayer w u_max`,
     `¬Step w`, `¬ReachCofinal w w`, `¬MarkFromRoot d r w`, `FixedBelow d w δ`, `RowGuard d w t δ`),
     an unconditional **`¬Reach w (y i)`** (via `marked_finite`) and a full nested
     **`SourceGeometry (o) d p w t δ l_w`** with `p = r ∨ j ≤ p` and `w < l_w < y i ≤ l`.
-/

namespace LogicUnity.CrossRepo.DotEClosurePacketHorizon
open DotEClosureSubcapCover DotEClosurePacketGeometry DotEClosurePacketLayer

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneBarriers
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsOpusRestart
open LogicUnity.CrossRepo.JointPinsSlidingDichotomy
open LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity
open LogicUnity.CrossRepo.JointPinsClosure
open LogicUnity.CrossRepo.JointPinsClosureFiniteRankAdvance
open LogicUnity.CrossRepo.JointPinsClosureStuckLimit
open LogicUnity.CrossRepo.JointPinsClosureLimitHorizon
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.JointPinsCoreHardWalls
  (reach_trans reach_le reach_refl reach_right_limit)
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge
  (exists_covBy_of_noMaxOrder)
open LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryWindow
open LogicUnity.CrossRepo.DotJointPinsReachLimitCoreReduction
open LogicUnity.CrossRepo.DotJointPinsReachLimitRestoreOrigin

set_option linter.unusedSectionVars false

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ z₀ : Ω}
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {n i : ℕ} {x y : ℕ → Ω} {m u : Ω}

/-- A cofinal point cannot be a successor. -/
theorem not_step_of_reachCofinal (C : ReachCofinal v v) : ¬Step v := by
  rintro ⟨b, K⟩
  obtain ⟨z, bz, zv, _⟩ := C b K.lt
  exact K.2 bz zv

omit [WellFoundedLT Ω] in
/-- A point strictly above `c` in a finite layer over `c` is a successor. -/
theorem step_of_finiteLayer_lt (F : FiniteLayer c v) (cv : c < v) : Step v := by
  obtain ⟨m, H⟩ := F
  cases m with
  | zero => exact (cv.ne (iterSucc_zero.mp H)).elim
  | succ m =>
    obtain ⟨b, _, K⟩ := H
    exact ⟨b, K⟩

omit [WellFoundedLT Ω] in
/-- Prepending a covering step to a `FiniteLayer`. -/
theorem finiteLayer_cons {b w v : Ω} (K : b ⋖ w) (F : FiniteLayer w v) :
    FiniteLayer b v := by
  obtain ⟨m, H⟩ := F
  induction m generalizing v with
  | zero =>
    obtain rfl := iterSucc_zero.mp H
    exact (FiniteLayer.base b).next K
  | succ m ih =>
    obtain ⟨z, Hz, Kz⟩ := H
    exact (ih Hz).next Kz

include hreg in
/-- `LayerEnd u v` implies `¬Step v`. -/
theorem layerEnd_not_step (Luv : LayerEnd u v) : ¬Step v := by
  rintro ⟨b, Kb⟩
  obtain ⟨z, bz, zv⟩ := Luv.limit hreg Kb.lt
  exact Kb.2 bz zv

/-- `LayerEnd u v` implies `¬ReachCofinal v v`. -/
theorem layerEnd_not_cofinal (Luv : LayerEnd u v) : ¬ReachCofinal v v := by
  intro C
  obtain ⟨z, uz, zv, R⟩ := C u Luv.lt
  have F : FiniteLayer u z := (Luv.all z zv).resolve_left uz.not_gt
  exact no_step_of_reach R zv (step_of_finiteLayer_lt F uz)

/-- Finite witness forcing `u ≤ f u` on any `PosCopy` fixing `d` and not
lowering `r`, with witness set strictly below any `m > y > u`. -/
def MarkFromRoot (d r u : Ω) : Prop :=
  ∀ ⦃y m : Ω⦄, u < y → y < m →
    ∃ A : Finset Ω, (∀ z ∈ A, z < m) ∧
      ∀ ⦃F s f⦄, A ⊆ F → PosCopy s d F f → f d = d → r ≤ f r → u ≤ f u

namespace MarkFromRoot

theorem of_blockThrough (T : BlockThrough d r u u) : MarkFromRoot d r u := by
  intro y m uy ym
  obtain ⟨A, L, W⟩ := T
  exact ⟨A, fun z hz => (L z hz).trans_lt (uy.trans ym),
    fun _ _ _ Sub PC fd fr => W _ Sub _ _ PC fd fr⟩

theorem succ (H : MarkFromRoot d r u) {u' : Ω} (K : u ⋖ u') :
    MarkFromRoot d r u' := by
  classical
  intro y m u'y ym
  obtain ⟨A, L, W⟩ := H (K.lt.trans u'y) ym
  refine ⟨{u, u'} ∪ A, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl) | hz
    exacts [(K.lt.trans u'y).trans ym, u'y.trans ym, L z hz]
  intro F s f Sub PC fd fr
  have fu : u ≤ f u := W (Finset.subset_union_right.trans Sub) PC fd fr
  have lt : f u < f u' := PC.mono _ (Sub (by simp)) _ (Sub (by simp)) K.lt
  exact le_of_not_gt fun h => K.2 (fu.trans_lt lt) h

theorem finiteLayer (H : MarkFromRoot d r u) (F : FiniteLayer u v) :
    MarkFromRoot d r v := by
  obtain ⟨k, Hk⟩ := F
  induction k generalizing v with
  | zero =>
    obtain rfl := iterSucc_zero.mp Hk
    exact H
  | succ k ih =>
    obtain ⟨w, Hw, Kw⟩ := Hk
    exact (ih Hw).succ Kw

theorem layerEnd (H : MarkFromRoot d r u) (L : LayerEnd u v)
    {v' : Ω} (K : v ⋖ v') (R : Reach v v') : MarkFromRoot d r v := by
  classical
  intro y m vy ym
  have v'm : v' < m := (le_of_not_gt (K.2 vy)).trans_lt ym
  obtain ⟨A, LA, WA⟩ := H L.lt (vy.trans ym)
  refine ⟨{u, v, v'} ∪ A, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl | rfl) | hz
    exacts [L.lt.trans (vy.trans ym), vy.trans ym, v'm, LA z hz]
  intro F s f Sub PC fd fr
  have uF : u ∈ F := Sub (by simp)
  have vF : v ∈ F := Sub (by simp)
  have v'F : v' ∈ F := Sub (by simp)
  have fu : u ≤ f u := WA (Finset.subset_union_right.trans Sub) PC fd fr
  have ufv : u < f v := fu.trans_lt (PC.mono _ uF _ vF L.lt)
  by_contra! fvv
  have Ffv : FiniteLayer u (f v) := (L.all (f v) fvv).resolve_left ufv.not_gt
  have Rfv : Reach (f v) (f v') := PC.keep 0 _ _ R (fun _ _ => ⟨vF, v'F⟩)
  exact no_step_of_reach Rfv (PC.mono _ vF _ v'F K.lt) (step_of_finiteLayer_lt Ffv ufv)

end MarkFromRoot

section CoreHorizonLemmas

variable (B : PacketFarRoof hreg d r a w k c l t δ)
  (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)

include hreg B U J in
/-- If no point in `[j, u]` is cofinal, `ChainStop d d v m` holds for all `v ∈ [d, u]`
and `m > u`. -/
theorem chainStop_of_noCofinal_below (L : LayerEnd c j) (jl : j ≤ l)
    (ju : j ≤ u)
    (noC : ∀ z, j ≤ z → z ≤ u → ¬ReachCofinal z z)
    (dv : d ≤ v) (vu : v ≤ u) (um : u < m) :
    ChainStop d d v m := by
  classical
  rcases lt_or_ge v j with vj | jv
  · exact B.stop_before hreg U J L jl dv vj (ju.trans_lt um).le
  obtain ⟨p, pc, Q⟩ := B.roof.base_pin hreg U
  have da := B.below.low.trans B.roof.above
  have rc := B.roof.above.trans B.roof.roof_lt
  have cj := L.lt
  have cm : c < m := cj.trans (ju.trans_lt um)
  refine ⟨{d, a, p}, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [(da.trans B.roof.roof_lt).trans cm, B.roof.roof_lt.trans cm, pc.trans_lt cm]
  intro F s f Sub PC R
  by_contra! df
  have dF : d ∈ F := Sub (by simp)
  have aF : a ∈ F := Sub (by simp)
  have pF : p ∈ F := Sub (by simp)
  have C : ReachCofinal (f d) (f d) :=
    (Q.map PC dF aF pF).cofinal (PC.mono _ dF _ aF da)
  have rv : r ≤ v := (rc.trans (cj.trans_le jv)).le
  have rf : r < f d :=
    (B.below.source_above rv df R).lt_of_ne fun e => B.below.no_cofinal (e.symm ▸ C)
  rcases le_or_gt (f d) c with fdc | cfd
  · have S := B.roof.local_seal hreg U B.below.low
    exact (cj.trans_le jv).not_ge (S.test.isolates S.low S.reach rf fdc R)
  rcases lt_or_ge (f d) j with fdj | jfd
  · have Ffd : FiniteLayer c (f d) := (L.all _ fdj).resolve_left cfd.not_gt
    exact not_step_of_reachCofinal C (step_of_finiteLayer_lt Ffd cfd)
  exact noC (f d) jfd ((reach_le R).trans vu) C

include hreg B U in
/-- If no point in `[j, u)` is cofinal, then `SpineStop d u` holds (even if `u` itself
is cofinal). -/
theorem spineStop_of_noCofinal_below (L : LayerEnd c j) (ju : j ≤ u)
    (noC : ∀ z, j ≤ z → z < u → ¬ReachCofinal z z) :
    SpineStop d u := by
  classical
  obtain ⟨p, pc, Q⟩ := B.roof.base_pin hreg U
  have da := B.below.low.trans B.roof.above
  have rc := B.roof.above.trans B.roof.roof_lt
  have cu : c < u := L.lt.trans_le ju
  refine ⟨{d, a, p}, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [(da.trans B.roof.roof_lt).trans cu, B.roof.roof_lt.trans cu, pc.trans_lt cu]
  intro F s b f Sub PC _ fdu R
  by_contra! df
  have dF : d ∈ F := Sub (by simp)
  have aF : a ∈ F := Sub (by simp)
  have pF : p ∈ F := Sub (by simp)
  have C : ReachCofinal (f d) (f d) :=
    (Q.map PC dF aF pF).cofinal (PC.mono _ dF _ aF da)
  have ru : r ≤ u := (rc.trans cu).le
  have rf : r < f d :=
    (B.below.source_above ru df R).lt_of_ne fun e => B.below.no_cofinal (e.symm ▸ C)
  rcases le_or_gt (f d) c with fdc | cfd
  · have S := B.roof.local_seal hreg U B.below.low
    exact cu.not_ge (S.test.isolates S.low S.reach rf fdc R)
  rcases lt_or_ge (f d) j with fdj | jfd
  · have Ffd : FiniteLayer c (f d) := (L.all _ fdj).resolve_left cfd.not_gt
    exact not_step_of_reachCofinal C (step_of_finiteLayer_lt Ffd cfd)
  exact noC (f d) jfd fdu C

include hreg B U in
/-- If no point in `[j, m)` is cofinal, `PacketCover hreg d m` extends all the way to `m`. -/
theorem cofinalCover_of_noCofinal_below (L : LayerEnd c j)
    (noC : ∀ z, j ≤ z → z < m → ¬ReachCofinal z z) :
    PacketCover hreg d m := by
  intro v dv vm M p Pin j' pj R
  have PP := Pin
  obtain ⟨a',p₀,w₀,k₀,va,pb,Q,aw,wk,kb,J₀,L₀⟩ := Pin
  have Cv := Q.cofinal va
  rcases lt_or_ge v r with vr | rv
  · exact B.cover v dv vr M p PP j' pj R
  rcases rv.eq_or_lt with rfl | rv
  · exact (B.below.no_cofinal Cv).elim
  rcases le_or_gt v c with vc | cv
  · have S := B.roof.local_seal hreg U B.below.low
    have jc := S.test.isolates S.low S.reach rv vc R
    have ma := Q.active hreg M va
    have K := (B.roof.immediate hreg U B.below.low) (rv.le.trans va.le) ma J₀.reach
      (J₀.motion ((botElem_le hreg _).trans_lt (dv.trans va)) aw) (pj.trans_le jc)
    exact K.2 wk kb
  rcases lt_or_ge v j with vj | jv
  · have Fv : FiniteLayer c v := (L.all _ vj).resolve_left cv.not_gt
    exact (not_step_of_reachCofinal Cv (step_of_finiteLayer_lt Fv cv)).elim
  exact (noC v jv vm Cv).elim

include hreg B U J in
/-- Any marked row moving `x i = u ∈ [j, l]` upward (with no cofinal points in `[j, u]`)
fixes `d` through the row, lands inside `≤ l`, and marks `r`. -/
theorem jump_row_properties (L : LayerEnd c j) (jl : j ≤ l)
    (ju : j ≤ u) (ul : u ≤ l)
    (noC : ∀ z, j ≤ z → z ≤ u → ¬ReachCofinal z z)
    (e : E n x y) (V : y n < δ) (un : u < y n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (s : i < n) (xiu : x i = u) (m : x i < y i) :
    y i ≤ l ∧ FixThrough d n x y ∧ Marked (Response n x y E E) (y n) r r := by
  have ru : r < u := B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le ju))
  have du : d < u := B.below.low.trans ru
  have dx : d < x i := xiu ▸ du
  have Y := U.base.proper _ _ _ e V _ s (U.limit.1.le.trans dx.le)
    ((xiu.le.trans ul).trans B.top.bound)
  have Z : FixThrough d n x y := by
    by_contra N
    obtain ⟨A, T, W⟩ :=
      chainStop_of_noCofinal_below hreg B U J L jl ju noC dx.le xiu.le un
    obtain ⟨_, _, P, df, _, R, _⟩ :=
      rising_replies hreg U e V s (dx.trans m) Y Md N A T
    exact df.not_ge (W (Finset.Subset.refl _) P R)
  have yl : y i ≤ l :=
    (B.level hreg U).blocks (age_motion (Z.relative_motion e s dx m)) (xiu.le.trans ul)
  have ry : r ≤ y i := (ru.trans (xiu ▸ m)).le
  have Mr := (B.guard hreg e V s ry Y ((show Reach r l from B.top.top.1).lower ry yl) Md).1
  exact ⟨yl, Z, Mr⟩

include hreg B U J in
/-- `MarkFromRoot d r u` advances `FixedBelow d u δ` across a successor step `u ⋖ u'`. -/
theorem fixedBelow_succ_of_mark (L : LayerEnd c j) (jl : j ≤ l)
    (ju : j ≤ u) (ul : u ≤ l)
    (noC : ∀ z, j ≤ z → z ≤ u → ¬ReachCofinal z z)
    (Hu : FixedBelow d u δ) (Mu : MarkFromRoot d r u) {u' : Ω} (K : u ⋖ u') :
    FixedBelow d u' δ := by
  classical
  intro n i x y e V u'yn Md s dx xu'
  have xle : x i ≤ u := K.le_of_lt xu'
  rcases xle.lt_or_eq with xlt | xiu
  · exact Hu e V (K.lt.le.trans u'yn) Md s dx xlt
  refine (e.shape.le _ s.le).eq_or_lt.resolve_right fun m => ?_
  have un : u < y n := K.lt.trans_le u'yn
  obtain ⟨yl, Z, Mr⟩ := jump_row_properties hreg B U J L jl ju ul noC e V un Md s xiu m
  have uy : u < y i := xiu ▸ m
  have yyn : y i < y n := e.shape.right _ _ s le_rfl
  obtain ⟨A, LA, WA⟩ := Mu uy yyn
  obtain ⟨Pr, LPr, WPr⟩ := Mr
  have du : d < u :=
    B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le ju)))
  let G : Finset Ω := {d, u, y i} ∪ (A ∪ Pr)
  obtain ⟨f, P, X⟩ := Z G (by
    intro z hz
    simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl | rfl) | hz | hz
    exacts [du.trans un, un, yyn, LA z hz, LPr z hz])
  have fd : f d = d := X d (by simp [G]) le_rfl
  have PC : PosCopy (x n) d G f := ⟨P.mono, fun _ hz g => X _ hz g.le, P.bound, P.keep⟩
  have fr : r ≤ f r := WPr _ _ P (fun _ hz => by simp [G, hz])
  have fu : u ≤ f u := WA (fun _ hz => by simp [G, hz]) PC fd fr
  have yG : y i ∈ G := by simp [G]
  exact fu.not_gt ((P.mono _ (by simp [G]) _ yG uy).trans_eq ((P.pin _ s.le yG).trans xiu))

include hreg B U J in
/-- `FixedBelow d l' δ` (for `l ⋖ l'`) with no cofinal points in `[j, l')` contradicts
`MaxPacketCover hreg d r t δ` directly, without needing `MarkFromRoot`. -/
theorem not_fixedBelow_horizon_succ (Xmax : MaxPacketCover hreg d r t δ)
    (L : LayerEnd c j) (jl : j ≤ l)
    {l' : Ω} (Kl : l ⋖ l')
    (H : FixedBelow d l' δ)
    (noC : ∀ z, j ≤ z → z < l' → ¬ReachCofinal z z) : False := by
  have noCle : ∀ z, j ≤ z → z ≤ l → ¬ReachCofinal z z :=
    fun z jz zl => noC z jz (zl.trans_lt Kl.lt)
  have Cov : PacketCover hreg d l' :=
    cofinalCover_of_noCofinal_below hreg B U L noC
  have dl : d < l := B.below.low.trans B.top.longer
  obtain ⟨b, br, Pin⟩ := B.pin
  have Rdl : Reach d l := (U.limit.reach hreg U.lt.le).2.lower dl.le B.top.bound
  have Act : ActiveLevel (o) d l :=
    PacketCover.active hreg Cov Pin (br.trans B.top.longer) Rdl Kl.le
      (B.below.test_last hreg U B.top B.noAge B.active)
  have lt_t : l < t := by
    refine B.top.bound.lt_of_ne fun EqTop => ?_
    obtain ⟨n, x, y, i, e, Ht, V, s, G, m, Y⟩ := QuietObstruction.high_witness U
    have W : t < y n := Ht.trans_le (e.shape.le _ le_rfl)
    have Z := (U.minimal.local_lower hreg U.base e Ht V s (U.limit.1.trans G) m Y).1
    have Md : Marked (Response n x y E E) (y n) d d := by
      by_contra N
      exact (U.immediate hreg (QuietObstruction.exceptional hreg U e V s
        (G.trans m).le Y N).motion).2 Z W
    have l'yn : l' ≤ y n := le_of_not_gt (Kl.2 (EqTop.symm ▸ W))
    have xl' : x i < l' := ((m.le.trans Y).trans_eq EqTop.symm).trans_lt Kl.lt
    exact m.ne (H e V l'yn Md s G.le xl')
  have Closed : ∀ ⦃u w⦄, d < u → u ≤ l → Reach u w → w ≤ l := by
    intro u w du ul R
    rcases lt_or_ge u r with ur | ru
    · exact (B.below.closed du ur R).le.trans B.top.longer.le
    exact B.top.top.2 (reach_trans ((show Reach r l from B.top.top.1).lower ru ul) R)
  have Stop : ∀ ⦃v z m⦄, d ≤ v → v ≤ l → l < z → z < m → ChainStop d d v m :=
    fun _ _ _ dv vl lz zm =>
      chainStop_of_noCofinal_below hreg B U J L jl jl noCle dv vl (lz.trans zm)
  have Fixed : ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → l < y n →
      Marked (Response n x y E E) (y n) d d → i < n → d ≤ x i → x i ≤ l → x i = y i :=
    fun _ _ _ _ e V lyn Md s dx xl =>
      H e V (le_of_not_gt (Kl.2 lyn)) Md s dx (xl.trans_lt Kl.lt)
  have PT : ProtectedThroughAct (o) d l t δ :=
    ⟨⟨dl.le, lt_t, Act.to_prefixLevel dl.le, Closed, Stop, Fixed⟩, Act⟩
  exact (B.top.longer.trans Kl.lt).not_ge (Xmax.bounds l' (PT.to_below Kl) Cov)

include hreg B U in
/-- If no point in `[j, u)` is cofinal, then `u` has no incoming pin from above `d`. -/
theorem no_incomingPin_of_noCofinal_below (L : LayerEnd c j) (ju : j ≤ u)
    (noC : ∀ z, j ≤ z → z < u → ¬ReachCofinal z z) : ¬IncomingPin d u := by
  rintro ⟨a', P⟩
  rcases lt_or_ge a' r with ar | ra
  · exact (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le ju))).not_gt
      (B.below.closed P.low ar P.reach)
  rcases ra.eq_or_lt with rfl | ra
  · exact B.below.no_cofinal P.cofinal
  rcases le_or_gt a' c with ac | ca
  · have S := B.roof.local_seal hreg U B.below.low
    exact (L.lt.trans_le ju).not_ge (S.test.isolates S.low S.reach ra ac P.reach)
  rcases lt_or_ge a' j with aj | ja
  · have Fa : FiniteLayer c a' := (L.all _ aj).resolve_left ca.not_gt
    exact not_step_of_reachCofinal P.cofinal (step_of_finiteLayer_lt Fa ca)
  exact noC a' ja P.lt P.cofinal

include hreg B U in
/-- Every nonstep, non-cofinal `u ∈ [j, l]` with no cofinal points in `[j, u)` has a
nonstep `ReachParent p u` with `p = r ∨ (j ≤ p ∧ p < u)`. -/
theorem reachParent_of_noCofinal (Xmax : MaxPacketCover hreg d r t δ)
    (L : LayerEnd c j) (ju : j ≤ u) (ul : u ≤ l)
    (noCu : ¬ReachCofinal u u)
    (noC : ∀ z, j ≤ z → z < u → ¬ReachCofinal z z) :
    ∃ p, (p = r ∨ (j ≤ p ∧ p < u)) ∧ ¬Step p ∧ ReachParent p u := by
  have ru : r < u := B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le ju))
  have Rru : Reach r u := (show Reach r l from B.top.top.1).lower ru.le ul
  let T : Set Ω := {z | z < u ∧ ∀ w, z < w → w < u → ¬Reach w u}
  have Tne : T.Nonempty := by
    by_contra h
    apply noCu
    intro b bu
    by_contra! H
    exact h ⟨b, bu, H⟩
  obtain ⟨p, ⟨pu, pgap⟩, pmin⟩ := (@wellFounded_lt Ω _ _).has_min T Tne
  have rp : r ≤ p := by
    by_contra! pr
    exact pgap r pr ru Rru
  have no_mid : ∀ w, r < w → w < u → Reach w u → j ≤ w := by
    intro w rw wu Rwu
    rcases le_or_gt w c with wc | cw
    · have S := B.roof.local_seal hreg U B.below.low
      exact ((L.lt.trans_le ju).not_ge (S.test.isolates S.low S.reach rw wc Rwu)).elim
    rcases lt_or_ge w j with wj | jw
    · have Fw : FiniteLayer c w := (L.all _ wj).resolve_left cw.not_gt
      exact (no_step_of_reach Rwu wu (step_of_finiteLayer_lt Fw cw)).elim
    exact jw
  have Rpu : Reach p u := by
    rcases rp.eq_or_lt with rfl | rp'
    · exact Rru
    by_contra nRpu
    have step_below : ∀ b < p, ∃ w, b < w ∧ w < p ∧ Reach w u := by
      intro b bp
      have nb : b ∉ T := fun hb => pmin b hb bp
      simp only [T, Set.mem_setOf_eq, not_and, not_forall, not_not] at nb
      obtain ⟨w, bw, wu, Rwu⟩ := nb (bp.trans pu)
      have wp : w ≤ p := le_of_not_gt fun pw => pgap w pw wu Rwu
      exact ⟨w, bw, wp.lt_of_ne (fun e => nRpu (e ▸ Rwu)), Rwu⟩
    obtain ⟨w₀, rw₀, w₀p, Rw₀u⟩ := step_below r rp'
    have jp : j ≤ p := (no_mid w₀ rw₀ (w₀p.trans pu) Rw₀u).trans w₀p.le
    have Cp : ReachCofinal p p := by
      intro b bp
      obtain ⟨w, bw, wp, Rwu⟩ := step_below b bp
      exact ⟨w, bw, wp, Rwu.lower wp.le pu.le⟩
    exact noC p jp pu Cp
  have ploc : p = r ∨ (j ≤ p ∧ p < u) := by
    rcases rp.eq_or_lt with rfl | rp'
    · exact .inl rfl
    exact .inr ⟨no_mid p rp' pu Rpu, pu⟩
  have Np : ¬Step p := by
    rcases ploc with rfl | ⟨_, _⟩
    · exact Xmax.limit
    exact no_step_of_reach Rpu pu
  exact ⟨p, ploc, Np, pu, Rpu, pgap⟩

include hreg B U in
/-- Given `FixedBelow d z δ` for all `z ∈ [j, u]` and no cofinal points in `[j, u)`, every
nonstep, non-cofinal `v ∈ [j, u]` carries `RowGuard d v t δ`. -/
theorem rowGuard_of_fixedBelow_noCofinal (Xmax : MaxPacketCover hreg d r t δ)
    (L : LayerEnd c j) (ul : u ≤ l)
    (Hbelow : ∀ z, j ≤ z → z ≤ u → FixedBelow d z δ)
    (noC : ∀ z, j ≤ z → z < u → ¬ReachCofinal z z) :
    ∀ v, j ≤ v → v ≤ u → ¬Step v → ¬ReachCofinal v v → RowGuard d v t δ := by
  intro v
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro jv vu Nv noCv
    have noCv_below : ∀ z, j ≤ z → z < v → ¬ReachCofinal z z :=
      fun z jz zv => noC z jz (zv.trans_le vu)
    obtain ⟨p, ploc, Np, Ppv⟩ :=
      reachParent_of_noCofinal hreg B U Xmax L jv (vu.trans ul) noCv noCv_below
    have Rp : RowGuard d p t δ := by
      rcases ploc with rfl | ⟨jp, pv⟩
      · exact B.guard hreg
      exact ih p pv jp (pv.le.trans vu) Np (noCv_below p jp pv)
    have dp : d ≤ p := by
      rcases ploc with rfl | ⟨jp, _⟩
      · exact B.below.low.le
      exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
    exact (Hbelow v jv vu).row Ppv Rp dp

include hreg B U in
/-- At a cofinal point `u ∈ [j, l]` with `FixedBelow d z δ` on `[j, u]` and no earlier
cofinal points in `[j, u)`, `GuardTail d u t δ` holds. -/
theorem guardTail_of_fixedBelow_noCofinal (Xmax : MaxPacketCover hreg d r t δ)
    (L : LayerEnd c j) (ju : j ≤ u) (ul : u ≤ l)
    (Hbelow : ∀ z, j ≤ z → z ≤ u → FixedBelow d z δ) (Cu : ReachCofinal u u)
    (noC : ∀ z, j ≤ z → z < u → ¬ReachCofinal z z) :
    GuardTail d u t δ := by
  have du : d < u :=
    B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le ju)))
  refine ⟨du, ul.trans B.top.bound, ?_⟩
  intro z zu
  have jlt : j < u := ju.lt_of_ne fun e =>
    layerEnd_not_cofinal L (e ▸ Cu)
  obtain ⟨b, mzb, bu, Rbu⟩ := Cu (max j z) (max_lt jlt zu)
  have jb : j ≤ b := (le_max_left j z).trans_lt mzb |>.le
  have zb : z < b := (le_max_right j z).trans_lt mzb
  have Nb : ¬Step b := no_step_of_reach Rbu bu
  have noCb : ¬ReachCofinal b b := noC b jb bu
  exact ⟨b, zb, bu, Rbu,
    rowGuard_of_fixedBelow_noCofinal hreg B U Xmax L ul Hbelow noC b jb bu.le Nb noCb⟩

include hreg U in
/-- `GuardTail` + `SpineStop` + `AnyMotion` directly implies `SourceRow`. -/
theorem guardTail_sourceRow_of_spineStop (D : GuardTail d u t δ)
    (M : AnyMotion (o) d u) (X : SpineStop d u) : SourceRow (o) d u t δ := by
  intro n x y i e V s g v R A
  by_cases Bm : Marked (Response n x y E E) (y n) u u
  · refine Or.inl ⟨⟨Bm, ?_⟩, ?_⟩
    · intro b P
      exact (D.no_cross hreg U P.pin.choose_spec P.low P.lt (reach_refl _)).elim
    intro m r' h
    rcases h.eq_or_lt with eq' | lt'
    · exact marked_finite e Bm r' (eq'.symm ▸ FiniteLayer.base _)
    exact D.before e V s g v R A r' lt'
  obtain ⟨K, H⟩ := (D.dichotomy hreg U X e V s g v R A).resolve_left Bm
  have T := D.pin hreg U M H K v R
  exact Or.inr ⟨K, T.active hreg M H.1, _, le_rfl, ⟨D.low, H.1, _, T⟩, Bm⟩

/-- `RowGuard` + `¬IncomingPin` directly implies `SourceRow`. -/
theorem sourceRow_of_rowGuard (Rw : RowGuard d u t δ) (N : ¬IncomingPin d u) :
    SourceRow (o) d u t δ := by
  intro n x y i e V s g v R Md
  obtain ⟨Mu, Fix⟩ := Rw e V s g v R Md
  exact .inl ⟨⟨Mu, fun b P => (N ⟨b, P⟩).elim⟩, Fix⟩

/-- `FlatRoof` is upward closed in its lower cut. -/
theorem flatRoof_of_le (F : FlatRoof d u) (dp : d ≤ p) : FlatRoof p u :=
  fun n x y e xn yn i s py => F n x y e xn yn i s (dp.trans py)

include hreg B U in
/-- If a nonstep, non-cofinal `w ∈ [j, l]` carries `FixedBelow d w δ` and `RowGuard d w t δ`
(with no cofinal points in `[j, w]`) and fails to reach some `y_hi ∈ (w, l]`, then `w` carries
a full nested `SourceGeometry (o) d p w t δ l_w` with `p = r ∨ (j ≤ p ∧ p < w)` and
`w < l_w < y_hi`. -/
theorem sourceGeometry_of_unreached (Xmax : MaxPacketCover hreg d r t δ)
    (L : LayerEnd c j) {w_lim : Ω} (jw : j ≤ w_lim) (wl : w_lim ≤ l)
    (Nw : ¬Step w_lim)
    (noCw : ∀ z, j ≤ z → z ≤ w_lim → ¬ReachCofinal z z)
    (Hw : FixedBelow d w_lim δ) (Rw : RowGuard d w_lim t δ)
    {y_hi : Ω} (wy : w_lim < y_hi) (yl : y_hi ≤ l) (nR : ¬Reach w_lim y_hi) :
    ∃ p l_w, (p = r ∨ (j ≤ p ∧ p < w_lim)) ∧ ¬Step p ∧
      w_lim < l_w ∧ l_w < y_hi ∧ SourceGeometry (o) d p w_lim t δ l_w := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have noC_below : ∀ z, j ≤ z → z < w_lim → ¬ReachCofinal z z :=
    fun z jz zw => noCw z jz zw.le
  obtain ⟨p, ploc, Np, Ppw⟩ :=
    reachParent_of_noCofinal hreg B U Xmax L jw wl (noCw w_lim jw le_rfl) noC_below
  have dp : d ≤ p := by
    rcases ploc with rfl | ⟨jp, _⟩
    · exact B.below.low.le
    exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
  have dw : d < w_lim :=
    B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jw)))
  have wt : w_lim ≤ t := wl.trans B.top.bound
  have Flat_w : FlatRoof p w_lim := flatRoof_of_le (Hw.flat hreg U wt Nw) dp
  have SR_w : SourceRow (o) d w_lim t δ :=
    sourceRow_of_rowGuard hreg Rw (no_incomingPin_of_noCofinal_below hreg B U L jw noC_below)
  obtain ⟨w', Kw⟩ := exists_covBy_of_noMaxOrder w_lim
  have Rww' : Reach w_lim w' := Hw.further hreg U dw wt Nw Kw
  let Bad : Set Ω := {v | w_lim < v ∧ ¬Reach w_lim v}
  have Bad_ne : Bad.Nonempty := ⟨y_hi, wy, nR⟩
  obtain ⟨m_bad, ⟨wmb, nRmb⟩, mb_min⟩ := (@wellFounded_lt Ω _ _).has_min Bad Bad_ne
  have mb_le : m_bad ≤ y_hi := le_of_not_gt fun h => mb_min y_hi ⟨wy, nR⟩ h
  have reach_below : ∀ z, w_lim ≤ z → z < m_bad → Reach w_lim z := by
    intro z wz zmb
    rcases wz.eq_or_lt with rfl | wz'
    · exact reach_refl w_lim
    by_contra nRz
    exact mb_min z ⟨wz', nRz⟩ zmb
  have step_mb : Step m_bad := by
    by_contra nS
    apply nRmb
    refine reach_right_limit wmb ?_ reach_below
    intro z zmb
    obtain ⟨z', Kz⟩ := exists_covBy_of_noMaxOrder z
    have z'le : z' ≤ m_bad := le_of_not_gt (Kz.2 zmb)
    exact ⟨z', Kz.lt, z'le.lt_of_ne fun e => nS ⟨z, e ▸ Kz⟩⟩
  obtain ⟨l_w, Klw⟩ := step_mb
  have w'_lt_mb : w' < m_bad := by
    by_contra! h
    exact nRmb (Rww'.lower wmb.le h)
  have w_lt_lw : w_lim < l_w := Kw.lt.trans_le (Klw.le_of_lt w'_lt_mb)
  have lw_lt_y : l_w < y_hi := Klw.lt.trans_le mb_le
  have Rwlw : Reach w_lim l_w := reach_below l_w w_lt_lw.le Klw.lt
  have greatest : IsGreatest {v | Reach w_lim v} l_w := by
    refine ⟨Rwlw, ?_⟩
    intro v Rv
    by_contra! lwv
    have mbv : m_bad ≤ v := le_of_not_gt (Klw.2 lwv)
    exact nRmb ((show Reach w_lim v from Rv).lower wmb.le mbv)
  have lw_t : l_w ≤ t := (lw_lt_y.le.trans yl).trans B.top.bound
  exact ⟨p, l_w, ploc, Np, w_lt_lw, lw_lt_y,
    ⟨Ppw, Nw, SR_w, Flat_w, w_lt_lw, greatest, lw_t⟩⟩

/-- Every `u` has a greatest nonstep `w ≤ u` such that `FiniteLayer w u`. -/
theorem exists_nonstep_base_of_finiteLayer (u : Ω) :
    ∃ w, w ≤ u ∧ ¬Step w ∧ FiniteLayer w u := by
  let S : Set Ω := {w | FiniteLayer w u}
  obtain ⟨w, Fwu, wmin⟩ := (@wellFounded_lt Ω _ _).has_min S ⟨u, FiniteLayer.base u⟩
  have Nw : ¬Step w := by
    rintro ⟨b, Kb⟩
    exact wmin b (finiteLayer_cons Kb Fwu) Kb.lt
  exact ⟨w, Fwu.le, Nw, Fwu⟩

end CoreHorizonLemmas

/-- `FiniteLayer` is downward closed in its upper endpoint. -/
theorem finiteLayer_of_le {w z u : Ω} (F : FiniteLayer w u) (wz : w ≤ z) (zu : z ≤ u) :
    FiniteLayer w z := by
  obtain ⟨k, Hk⟩ := F
  induction k generalizing u with
  | zero =>
    obtain rfl := iterSucc_zero.mp Hk
    exact le_antisymm zu wz ▸ FiniteLayer.base w
  | succ k ih =>
    obtain ⟨b, Hb, Kb⟩ := Hk
    rcases zu.eq_or_lt with rfl | zu'
    · exact ⟨k + 1, b, Hb, Kb⟩
    exact ih (Kb.le_of_lt zu') Hb

section MainTheorems

include hreg in
/-- A nonstep `u` with `FixedBelow d u δ` cannot reach the top `l` of `FarRoof`. -/
theorem lt_horizon_of_fixedBelow_nonstep (B : PacketFarRoof hreg d r a w k c l t δ)
    (U : QuietObstruction q d t δ)
    (du : d < u) (ul : u ≤ l) (Nu : ¬Step u) (Hu : FixedBelow d u δ) : u < l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  refine ul.lt_of_ne fun e => ?_
  rcases e with rfl
  obtain ⟨l', Kl⟩ := exists_covBy_of_noMaxOrder u
  have Rll' : Reach u l' := Hu.further hreg U du B.top.bound Nu Kl
  exact Kl.lt.not_ge (B.top.top.2 (reach_trans B.top.top.1 Rll'))

/-- **Landmark 1 (`u_min`, transfinite layer-end frontier):**
Pushes `gap_beyond_first_layer` unconditionally past `j` through **all** transfinite
`LayerEnd`s inside `[j, l]`. Returns the unique least `u_min ∈ [j, l]` where
`¬MarkFromRoot d r u_min ∨ ReachCofinal u_min u_min`, proving `j < u_min < l`,
`¬Step u_min`, closure of `[j, u_min)` under `LayerEnd`, `MarkFromRoot` + `FixedBelow` +
`¬ReachCofinal` + `RowGuard` (at nonsteps) on `[j, u_min)`, and at `u_min`:
`FixedBelow`, `FlatRoof`, `CofinalCover`, `SpineStop`, `¬IncomingPin`, and the sharp
dichotomy between `ReachCofinal u_min u_min` (`GuardTail` + `AnyMotion → SourceRow`) and
`¬ReachCofinal u_min u_min` (`¬MarkFromRoot` + `RowGuard`). -/
theorem gap_beyond_transfinite_layers (Gap : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ q d t δ r l a w k c j u_min,
      δ ≤ (iterCore hreg 1).1 ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      MaxPacketCover hreg d r t δ ∧ PacketFarRoof hreg d r a w k c l t δ ∧
      LayerEnd c j ∧ j < u_min ∧ u_min < l ∧ ¬Step u_min ∧
      (∀ v, j ≤ v → v < u_min →
        MarkFromRoot d r v ∧ FixedBelow d v δ ∧ ¬ReachCofinal v v ∧
        (¬Step v → RowGuard d v t δ)) ∧
      (∀ v, j ≤ v → v < u_min → ∃ w', v < w' ∧ w' < u_min ∧ LayerEnd v w') ∧
      FixedBelow d u_min δ ∧ FlatRoof d u_min ∧
      PacketCover hreg d u_min ∧ SpineStop d u_min ∧ ¬IncomingPin d u_min ∧
      ((ReachCofinal u_min u_min ∧ GuardTail d u_min t δ ∧
          (AnyMotion (o) d u_min → SourceRow (o) d u_min t δ)) ∨
       (¬ReachCofinal u_min u_min ∧ ¬MarkFromRoot d r u_min ∧ RowGuard d u_min t δ)) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨q, d, t, δ, r, l, a, w, k, c, j, S, J, U, P, No, Xmax, B, L, jl, _, Fj, _, _⟩ :=
    DotEClosurePacketLayer.gap_beyond_first_layer hreg Gap
  have dr : d < r := B.below.low
  have rc : r < c := B.roof.above.trans B.roof.roof_lt
  have dj : d < j := dr.trans (rc.trans L.lt)
  have Nj : ¬Step j := layerEnd_not_step hreg L
  have noCj : ¬ReachCofinal j j := layerEnd_not_cofinal L
  have Mj : MarkFromRoot d r j := by
    obtain ⟨j', Kj⟩ := exists_covBy_of_noMaxOrder j
    have Rjj' : Reach j j' := Fj.further hreg U dj (jl.le.trans B.top.bound) Nj Kj
    exact (MarkFromRoot.of_blockThrough (B.roof.relative_roof hreg U dr)).layerEnd L Kj Rjj'
  let Bad : Set Ω := {u | j ≤ u ∧ u ≤ l ∧ (¬MarkFromRoot d r u ∨ ReachCofinal u u)}
  have Bad_ne : Bad.Nonempty := by
    by_contra hBad
    have all_good : ∀ u, j ≤ u → u ≤ l → MarkFromRoot d r u ∧ ¬ReachCofinal u u := by
      intro u ju ul
      by_contra h
      push Not at h
      exact hBad ⟨u, ju, ul, by
        by_cases hm : MarkFromRoot d r u
        · exact .inr (h hm)
        · exact .inl hm⟩
    have fixed_all : ∀ u, j ≤ u → u ≤ l → FixedBelow d u δ := by
      intro u
      induction u using WellFoundedLT.induction with
      | ind u ih =>
        intro ju ul
        rcases ju.eq_or_lt with rfl | ju'
        · exact Fj
        by_cases hs : Step u
        · obtain ⟨b, Kb⟩ := hs
          have jb : j ≤ b := Kb.le_of_lt ju'
          have bl : b ≤ l := Kb.lt.le.trans ul
          have noCb : ∀ z, j ≤ z → z ≤ b → ¬ReachCofinal z z :=
            fun z jz zb => (all_good z jz (zb.trans bl)).2
          exact fixedBelow_succ_of_mark hreg B U J L jl.le jb bl noCb
            (ih b Kb.lt jb bl) (all_good b jb bl).1 Kb
        · intro n i x y e V uyn Md s dx xu
          rcases lt_or_ge (x i) j with xj | jx
          · exact Fj e V (ju'.le.trans uyn) Md s dx xj
          obtain ⟨v, Kv⟩ := exists_covBy_of_noMaxOrder (x i)
          have vu : v < u := (le_of_not_gt (Kv.2 xu)).lt_of_ne fun e' => hs ⟨x i, e' ▸ Kv⟩
          exact ih v vu (jx.trans Kv.lt.le) (vu.le.trans ul) e V (vu.le.trans uyn) Md s dx Kv.lt
    obtain ⟨l', Kl⟩ := exists_covBy_of_noMaxOrder l
    have noCl : ∀ z, j ≤ z → z ≤ l → ¬ReachCofinal z z :=
      fun z jz zl => (all_good z jz zl).2
    have Hl' : FixedBelow d l' δ :=
      fixedBelow_succ_of_mark hreg B U J L jl.le jl.le le_rfl noCl
        (fixed_all l jl.le le_rfl) (all_good l jl.le le_rfl).1 Kl
    exact not_fixedBelow_horizon_succ hreg B U J Xmax L jl.le Kl Hl'
      (fun z jz zl' => noCl z jz (Kl.le_of_lt zl'))
  obtain ⟨u_min, ⟨ju, ul, hbad⟩, umin_min⟩ := (@wellFounded_lt Ω _ _).has_min Bad Bad_ne
  have j_lt_u : j < u_min := ju.lt_of_ne fun e => by
    subst e
    rcases hbad with nm | cu
    · exact nm Mj
    · exact noCj cu
  have good_below : ∀ v, j ≤ v → v < u_min → MarkFromRoot d r v ∧ ¬ReachCofinal v v := by
    intro v jv vu
    by_contra h
    have hv : v ∈ Bad := ⟨jv, vu.le.trans ul, by
      by_cases hm : MarkFromRoot d r v
      · exact .inr (by
          by_contra hc
          exact h ⟨hm, hc⟩)
      · exact .inl hm⟩
    exact umin_min v hv vu
  have noC_below : ∀ z, j ≤ z → z < u_min → ¬ReachCofinal z z :=
    fun z jz zu => (good_below z jz zu).2
  have Nu : ¬Step u_min := by
    rintro ⟨b, Kb⟩
    have jb : j ≤ b := Kb.le_of_lt j_lt_u
    have Mb : MarkFromRoot d r b := (good_below b jb Kb.lt).1
    rcases hbad with nm | cu
    · exact nm (Mb.succ Kb)
    · exact not_step_of_reachCofinal cu ⟨b, Kb⟩
  have fixed_below_u : ∀ v, j ≤ v → v < u_min → FixedBelow d v δ := by
    intro v
    induction v using WellFoundedLT.induction with
    | ind v ih =>
      intro jv vu
      rcases jv.eq_or_lt with rfl | jv'
      · exact Fj
      by_cases hs : Step v
      · obtain ⟨b, Kb⟩ := hs
        have jb : j ≤ b := Kb.le_of_lt jv'
        have bu : b < u_min := Kb.lt.trans vu
        have noCb : ∀ z, j ≤ z → z ≤ b → ¬ReachCofinal z z :=
          fun z jz zb => noC_below z jz (zb.trans_lt bu)
        exact fixedBelow_succ_of_mark hreg B U J L jl.le jb (bu.le.trans ul) noCb
          (ih b Kb.lt jb bu) (good_below b jb bu).1 Kb
      · intro n i x y e V vyn Md s dx xv
        rcases lt_or_ge (x i) j with xj | jx
        · exact Fj e V (jv'.le.trans vyn) Md s dx xj
        obtain ⟨z, Kz⟩ := exists_covBy_of_noMaxOrder (x i)
        have zv : z < v := (le_of_not_gt (Kz.2 xv)).lt_of_ne fun e' => hs ⟨x i, e' ▸ Kz⟩
        exact ih z zv (jx.trans Kz.lt.le) (zv.trans vu) e V (zv.le.trans vyn) Md s dx Kz.lt
  have Hu : FixedBelow d u_min δ := by
    intro n i x y e V uyn Md s dx xu
    rcases lt_or_ge (x i) j with xj | jx
    · exact Fj e V (ju.trans uyn) Md s dx xj
    obtain ⟨z, Kz⟩ := exists_covBy_of_noMaxOrder (x i)
    have zu : z < u_min := (le_of_not_gt (Kz.2 xu)).lt_of_ne fun e' => Nu ⟨x i, e' ▸ Kz⟩
    exact fixed_below_u z (jx.trans Kz.lt.le) zu e V (zu.le.trans uyn) Md s dx Kz.lt
  have du : d < u_min := dj.trans j_lt_u
  have u_lt_l : u_min < l := lt_horizon_of_fixedBelow_nonstep hreg B U du ul Nu Hu
  have Hbelow_u : ∀ z, j ≤ z → z ≤ u_min → FixedBelow d z δ := by
    intro z jz zu
    rcases zu.eq_or_lt with rfl | zu'
    · exact Hu
    · exact fixed_below_u z jz zu'
  have below_all : ∀ v, j ≤ v → v < u_min →
      MarkFromRoot d r v ∧ FixedBelow d v δ ∧ ¬ReachCofinal v v ∧
      (¬Step v → RowGuard d v t δ) := by
    intro v jv vu
    exact ⟨(good_below v jv vu).1, fixed_below_u v jv vu, noC_below v jv vu,
      fun Nv => rowGuard_of_fixedBelow_noCofinal hreg B U Xmax L ul Hbelow_u noC_below
        v jv vu.le Nv (noC_below v jv vu)⟩
  have layer_closed : ∀ v, j ≤ v → v < u_min → ∃ w', v < w' ∧ w' < u_min ∧ LayerEnd v w' := by
    intro v jv vu
    have nNear : ¬NearLayer v u_min := fun h =>
      h.elim vu.asymm fun Fvu => Nu (step_of_finiteLayer_lt Fvu vu)
    obtain ⟨w', w'u, Lvw'⟩ := layer_end nNear
    have w'_lt_u : w' < u_min := w'u.lt_of_ne fun e => by
      rcases e with rfl
      obtain ⟨u', Ku⟩ := exists_covBy_of_noMaxOrder w'
      have Ruu' : Reach w' u' := Hu.further hreg U du (ul.trans B.top.bound) Nu Ku
      have Mu : MarkFromRoot d r w' := (good_below v jv vu).1.layerEnd Lvw' Ku Ruu'
      rcases hbad with nm | cu
      · exact nm Mu
      · exact layerEnd_not_cofinal Lvw' cu
    exact ⟨w', Lvw'.lt, w'_lt_u, Lvw'⟩
  have Flat_u : FlatRoof d u_min := Hu.flat hreg U (ul.trans B.top.bound) Nu
  have Cov_u : PacketCover hreg d u_min := cofinalCover_of_noCofinal_below hreg B U L noC_below
  have Spine_u : SpineStop d u_min := spineStop_of_noCofinal_below hreg B U L ju noC_below
  have NoPin_u : ¬IncomingPin d u_min := no_incomingPin_of_noCofinal_below hreg B U L ju noC_below
  have dich : (ReachCofinal u_min u_min ∧ GuardTail d u_min t δ ∧
      (AnyMotion (o) d u_min → SourceRow (o) d u_min t δ)) ∨
      (¬ReachCofinal u_min u_min ∧ ¬MarkFromRoot d r u_min ∧ RowGuard d u_min t δ) := by
    by_cases Cu : ReachCofinal u_min u_min
    · have GT : GuardTail d u_min t δ :=
        guardTail_of_fixedBelow_noCofinal hreg B U Xmax L ju ul Hbelow_u Cu noC_below
      exact .inl ⟨Cu, GT, fun M => guardTail_sourceRow_of_spineStop hreg U GT M Spine_u⟩
    · have nm : ¬MarkFromRoot d r u_min := hbad.resolve_right Cu
      have Rw : RowGuard d u_min t δ :=
        rowGuard_of_fixedBelow_noCofinal hreg B U Xmax L ul Hbelow_u noC_below u_min ju le_rfl Nu Cu
      exact .inr ⟨Cu, nm, Rw⟩
  exact ⟨q, d, t, δ, r, l, a, w, k, c, j, u_min, S, J, U, P, No, Xmax, B, L,
    j_lt_u, u_lt_l, Nu, below_all, layer_closed, Hu, Flat_u, Cov_u, Spine_u, NoPin_u, dich⟩

/-- **Landmark 2 (`u_max`, maximal `FixedBelow` obstruction + nested `SourceGeometry`):**
Extracts the unique maximum `u_max ≤ l` carrying `FixedBelow d u_max δ` with no cofinal
points in `[j, u_max)`, proving `j < u_min ≤ u_max ≤ l` and the exhaustive two-branch
obstruction:
- **Branch A:** `u_max < l ∧ ¬Step u_max ∧ ReachCofinal u_max u_max` with `FlatRoof`,
  `GuardTail`, and `AnyMotion → SourceRow`.
- **Branch B:** `¬ReachCofinal u_max u_max ∧ ¬MarkFromRoot d r u_max`, an explicit jump row
  `e : E n x y` moving `x i = u_max < y i ≤ l` (`y n < δ`, `u_max < y n`, `Marked d d`,
  `FixThrough d n x y`, `Marked r r`), and at the greatest nonstep `w ≤ u_max`
  (`j < w ≤ u_max`, `w < l`, `FiniteLayer w u_max`, `¬Step w`, `¬ReachCofinal w w`,
  `¬MarkFromRoot d r w`, `FixedBelow d w δ`, `RowGuard d w t δ`), an unconditional
  `¬Reach w (y i)` and a full nested `SourceGeometry (o) d p w t δ l_w` with
  `p = r ∨ (j ≤ p ∧ p < w)` and `w < l_w < y i ≤ l`. -/
theorem gap_at_max_fixed_below (Gap : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ q d t δ r l a w k c j u_min u_max,
      δ ≤ (iterCore hreg 1).1 ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      MaxPacketCover hreg d r t δ ∧ PacketFarRoof hreg d r a w k c l t δ ∧
      LayerEnd c j ∧ j < u_min ∧ u_min ≤ u_max ∧ u_max ≤ l ∧
      FixedBelow d u_max δ ∧
      (∀ z, j ≤ z → z ≤ u_max → FixedBelow d z δ) ∧
      (∀ z, j ≤ z → z < u_max → ¬ReachCofinal z z) ∧
      PacketCover hreg d u_max ∧ SpineStop d u_max ∧ ¬IncomingPin d u_max ∧
      IsGreatest {v | j ≤ v ∧ v ≤ l ∧ (∀ z, j ≤ z → z ≤ v → FixedBelow d z δ) ∧
        ∀ z, j ≤ z → z < v → ¬ReachCofinal z z} u_max ∧
      ((u_max < l ∧ ¬Step u_max ∧ ReachCofinal u_max u_max ∧ FlatRoof d u_max ∧
          GuardTail d u_max t δ ∧
          (AnyMotion (o) d u_max → SourceRow (o) d u_max t δ)) ∨
       (¬ReachCofinal u_max u_max ∧ ¬MarkFromRoot d r u_max ∧
          ∃ (n i : ℕ) (x y : ℕ → Ω),
            E n x y ∧ y n < δ ∧ u_max < y n ∧
            Marked (Response n x y E E) (y n) d d ∧
            i < n ∧ x i = u_max ∧ x i < y i ∧ y i ≤ l ∧
            FixThrough d n x y ∧ Marked (Response n x y E E) (y n) r r ∧
            ∃ w_lim p l_w,
              j < w_lim ∧ w_lim ≤ u_max ∧ w_lim < l ∧
              ¬Step w_lim ∧ FiniteLayer w_lim u_max ∧
              ¬ReachCofinal w_lim w_lim ∧ ¬MarkFromRoot d r w_lim ∧
              FixedBelow d w_lim δ ∧ RowGuard d w_lim t δ ∧
              ¬Reach w_lim (y i) ∧
              (p = r ∨ (j ≤ p ∧ p < w_lim)) ∧ ¬Step p ∧
              w_lim < l_w ∧ l_w < y i ∧
              SourceGeometry (o) d p w_lim t δ l_w)) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨q, d, t, δ, r, l, a, w, k, c, j, u_min,
    S, J, U, P, No, Xmax, B, L, j_lt_umin, umin_lt_l, _, below_all, _, Humin, _, _, _, _, _⟩ :=
    gap_beyond_transfinite_layers hreg Gap
  have dr : d < r := B.below.low
  have rc : r < c := B.roof.above.trans B.roof.roof_lt
  have dj : d < j := dr.trans (rc.trans L.lt)
  have jl : j < l := j_lt_umin.trans umin_lt_l
  have Fj : FixedBelow d j δ := (below_all j le_rfl j_lt_umin).2.1
  have Mj : MarkFromRoot d r j := (below_all j le_rfl j_lt_umin).1
  let Sfixed : Set Ω :=
    {v | j ≤ v ∧ v ≤ l ∧ (∀ z, j ≤ z → z ≤ v → FixedBelow d z δ) ∧
      ∀ z, j ≤ z → z < v → ¬ReachCofinal z z}
  have Sfixed_down : ∀ v ∈ Sfixed, ∀ z, j ≤ z → z ≤ v → z ∈ Sfixed := by
    rintro v ⟨_, vl, Hv, noCv⟩ z jz zv
    exact ⟨jz, zv.trans vl, fun w' jw' w'z => Hv w' jw' (w'z.trans zv),
      fun w' jw' w'z => noCv w' jw' (w'z.trans_le zv)⟩
  have umin_mem : u_min ∈ Sfixed :=
    ⟨j_lt_umin.le, umin_lt_l.le, fun z jz zu =>
      zu.eq_or_lt.elim (fun e => e ▸ Humin) (fun zu' => (below_all z jz zu').2.1),
      fun z jz zu => (below_all z jz zu).2.2.1⟩
  obtain ⟨l', Kl⟩ := exists_covBy_of_noMaxOrder l
  let Out : Set Ω := {v | j ≤ v ∧ v ∉ Sfixed}
  have Out_ne : Out.Nonempty := ⟨l', jl.le.trans Kl.le, fun h => Kl.lt.not_ge h.2.1⟩
  obtain ⟨m_out, ⟨jm, hm_out⟩, mout_min⟩ := (@wellFounded_lt Ω _ _).has_min Out Out_ne
  have j_lt_m : j < m_out := jm.lt_of_ne fun e =>
    hm_out (e ▸ Sfixed_down u_min umin_mem j le_rfl j_lt_umin.le)
  have below_in : ∀ v, j ≤ v → v < m_out → v ∈ Sfixed := by
    intro v jv vm
    by_contra h
    exact mout_min v ⟨jv, h⟩ vm
  have step_m : Step m_out := by
    by_contra Nm
    have m_le_l : m_out ≤ l := by
      have m_le_l' : m_out ≤ l' := le_of_not_gt fun h =>
        mout_min l' ⟨jl.le.trans Kl.le, fun h' => Kl.lt.not_ge h'.2.1⟩ h
      exact Kl.le_of_lt (m_le_l'.lt_of_ne fun e => Nm ⟨l, e ▸ Kl⟩)
    have Hm : FixedBelow d m_out δ := by
      intro n i x y e V myn Md s dx xm
      rcases lt_or_ge (x i) j with xj | jx
      · exact Fj e V (jm.trans myn) Md s dx xj
      obtain ⟨z, Kz⟩ := exists_covBy_of_noMaxOrder (x i)
      have zm : z < m_out := (le_of_not_gt (Kz.2 xm)).lt_of_ne fun e => Nm ⟨x i, e ▸ Kz⟩
      exact (below_in z (jx.trans Kz.lt.le) zm).2.2.1 z (jx.trans Kz.lt.le) le_rfl
        e V (zm.le.trans myn) Md s dx Kz.lt
    have Hm_all : ∀ z, j ≤ z → z ≤ m_out → FixedBelow d z δ := by
      intro z jz zm
      rcases zm.eq_or_lt with rfl | zm'
      · exact Hm
      · exact (below_in z jz zm').2.2.1 z jz le_rfl
    have noCm : ∀ z, j ≤ z → z < m_out → ¬ReachCofinal z z := by
      intro z jz zm
      obtain ⟨z', Kz⟩ := exists_covBy_of_noMaxOrder z
      have z'm : z' < m_out := (le_of_not_gt (Kz.2 zm)).lt_of_ne fun e => Nm ⟨z, e ▸ Kz⟩
      exact (below_in z' (jz.trans Kz.lt.le) z'm).2.2.2 z jz Kz.lt
    exact hm_out ⟨jm, m_le_l, Hm_all, noCm⟩
  obtain ⟨u_max, Km⟩ := step_m
  have ju_max : j ≤ u_max := Km.le_of_lt j_lt_m
  have umax_mem : u_max ∈ Sfixed := below_in u_max ju_max Km.lt
  have umax_le_l : u_max ≤ l := umax_mem.2.1
  have Hbelow_umax : ∀ z, j ≤ z → z ≤ u_max → FixedBelow d z δ := umax_mem.2.2.1
  have Humax : FixedBelow d u_max δ := Hbelow_umax u_max ju_max le_rfl
  have noC_umax : ∀ z, j ≤ z → z < u_max → ¬ReachCofinal z z := umax_mem.2.2.2
  have umax_greatest : IsGreatest Sfixed u_max := by
    refine ⟨umax_mem, ?_⟩
    intro v hv
    by_contra! huv
    have mv : m_out ≤ v := le_of_not_gt (Km.2 huv)
    exact hm_out (Sfixed_down v hv m_out jm mv)
  have umin_le_umax : u_min ≤ u_max := umax_greatest.2 umin_mem
  have Cov_umax : PacketCover hreg d u_max :=
    cofinalCover_of_noCofinal_below hreg B U L noC_umax
  have Spine_umax : SpineStop d u_max :=
    spineStop_of_noCofinal_below hreg B U L ju_max noC_umax
  have NoPin_umax : ¬IncomingPin d u_max :=
    no_incomingPin_of_noCofinal_below hreg B U L ju_max noC_umax
  have branches :
      (u_max < l ∧ ¬Step u_max ∧ ReachCofinal u_max u_max ∧ FlatRoof d u_max ∧
        GuardTail d u_max t δ ∧
        (AnyMotion (o) d u_max → SourceRow (o) d u_max t δ)) ∨
      (¬ReachCofinal u_max u_max ∧ ¬MarkFromRoot d r u_max ∧
        ∃ (n i : ℕ) (x y : ℕ → Ω),
          E n x y ∧ y n < δ ∧ u_max < y n ∧
          Marked (Response n x y E E) (y n) d d ∧
          i < n ∧ x i = u_max ∧ x i < y i ∧ y i ≤ l ∧
          FixThrough d n x y ∧ Marked (Response n x y E E) (y n) r r ∧
          ∃ w_lim p l_w,
            j < w_lim ∧ w_lim ≤ u_max ∧ w_lim < l ∧
            ¬Step w_lim ∧ FiniteLayer w_lim u_max ∧
            ¬ReachCofinal w_lim w_lim ∧ ¬MarkFromRoot d r w_lim ∧
            FixedBelow d w_lim δ ∧ RowGuard d w_lim t δ ∧
            ¬Reach w_lim (y i) ∧
            (p = r ∨ (j ≤ p ∧ p < w_lim)) ∧ ¬Step p ∧
            w_lim < l_w ∧ l_w < y i ∧
            SourceGeometry (o) d p w_lim t δ l_w) := by
    by_cases Cumax : ReachCofinal u_max u_max
    · have Numax : ¬Step u_max := not_step_of_reachCofinal Cumax
      have umax_lt_l : u_max < l :=
        lt_horizon_of_fixedBelow_nonstep hreg B U (dj.trans_le ju_max) umax_le_l Numax Humax
      have Flat_umax : FlatRoof d u_max :=
        Humax.flat hreg U (umax_le_l.trans B.top.bound) Numax
      have GT_umax : GuardTail d u_max t δ :=
        guardTail_of_fixedBelow_noCofinal hreg B U Xmax L ju_max umax_le_l Hbelow_umax Cumax noC_umax
      exact .inl ⟨umax_lt_l, Numax, Cumax, Flat_umax, GT_umax,
        fun M => guardTail_sourceRow_of_spineStop hreg U GT_umax M Spine_umax⟩
    · have noC_le : ∀ z, j ≤ z → z ≤ u_max → ¬ReachCofinal z z := by
        intro z jz zu
        rcases zu.eq_or_lt with rfl | zu'
        · exact Cumax
        · exact noC_umax z jz zu'
      have nFm : ¬FixedBelow d m_out δ := by
        intro Hm
        rcases umax_le_l.eq_or_lt with rfl | umax_lt_l
        · exact not_fixedBelow_horizon_succ hreg B U J Xmax L jl.le Km Hm
            (fun z jz zm => noC_le z jz (Km.le_of_lt zm))
        · have m_le_l : m_out ≤ l := le_of_not_gt (Km.2 umax_lt_l)
          have Hm_all : ∀ z, j ≤ z → z ≤ m_out → FixedBelow d z δ := fun z jz zm =>
            zm.eq_or_lt.elim (fun e => e ▸ Hm) (fun zm' => Hbelow_umax z jz (Km.le_of_lt zm'))
          exact hm_out ⟨jm, m_le_l, Hm_all, fun z jz zm => noC_le z jz (Km.le_of_lt zm)⟩
      have nMark : ¬MarkFromRoot d r u_max := fun Mu =>
        nFm (fixedBelow_succ_of_mark hreg B U J L jl.le ju_max umax_le_l noC_le Humax Mu Km)
      have ex_row : ∃ (n i : ℕ) (x y : ℕ → Ω),
          E n x y ∧ y n < δ ∧ m_out ≤ y n ∧
          Marked (Response n x y E E) (y n) d d ∧
          i < n ∧ d ≤ x i ∧ x i < m_out ∧ x i ≠ y i := by
        by_contra h
        push Not at h
        exact nFm h
      obtain ⟨n, i, x, y, e, V, myn, Md, s, dx, xm, neq⟩ := ex_row
      have xle : x i ≤ u_max := Km.le_of_lt xm
      have xiu : x i = u_max := xle.eq_or_lt.resolve_right fun xlt =>
        neq (Humax e V (Km.lt.le.trans myn) Md s dx xlt)
      have m_lt : x i < y i := (e.shape.le _ s.le).lt_of_ne neq
      have uyn : u_max < y n := Km.lt.trans_le myn
      obtain ⟨yl, Z, Mr⟩ :=
        jump_row_properties hreg B U J L jl.le ju_max umax_le_l noC_le e V uyn Md s xiu m_lt
      obtain ⟨w_lim, w_le_u, Nw, Fwu⟩ := exists_nonstep_base_of_finiteLayer u_max
      have j_le_w : j ≤ w_lim := by
        by_contra! wj
        have Fwj : FiniteLayer w_lim j := finiteLayer_of_le Fwu wj.le ju_max
        exact layerEnd_not_step hreg L (step_of_finiteLayer_lt Fwj wj)
      have nMark_w : ¬MarkFromRoot d r w_lim := fun Mw => nMark (Mw.finiteLayer Fwu)
      have j_lt_w : j < w_lim := j_le_w.lt_of_ne fun e' => nMark_w (e' ▸ Mj)
      have Hw : FixedBelow d w_lim δ := Hbelow_umax w_lim j_le_w w_le_u
      have w_lt_l : w_lim < l :=
        lt_horizon_of_fixedBelow_nonstep hreg B U (dj.trans j_lt_w) (w_le_u.trans umax_le_l) Nw Hw
      have noC_w : ¬ReachCofinal w_lim w_lim := noC_le w_lim j_le_w w_le_u
      have Rw : RowGuard d w_lim t δ :=
        rowGuard_of_fixedBelow_noCofinal hreg B U Xmax L umax_le_l Hbelow_umax noC_umax
          w_lim j_le_w w_le_u Nw noC_w
      have w_lt_y : w_lim < y i := w_le_u.trans_lt (xiu ▸ m_lt)
      have nReach_wy : ¬Reach w_lim (y i) := by
        intro Rwy
        have Mw := (Rw e V s w_lt_y.le (yl.trans B.top.bound) Rwy Md).1
        exact m_lt.ne (marked_finite e Mw s.le (xiu.symm ▸ Fwu))
      obtain ⟨p, l_w, ploc, Np, w_lt_lw, lw_lt_y, SG⟩ :=
        sourceGeometry_of_unreached hreg B U Xmax L j_le_w (w_le_u.trans umax_le_l) Nw
          (fun z jz zw => noC_le z jz (zw.trans w_le_u)) Hw Rw w_lt_y yl nReach_wy
      exact .inr ⟨Cumax, nMark, n, i, x, y, e, V, uyn, Md, s, xiu, m_lt, yl, Z, Mr,
        w_lim, p, l_w, j_lt_w, w_le_u, w_lt_l, Nw, Fwu, noC_w, nMark_w, Hw, Rw,
        nReach_wy, ploc, Np, w_lt_lw, lw_lt_y, SG⟩
  exact ⟨q, d, t, δ, r, l, a, w, k, c, j, u_min, u_max,
    S, J, U, P, No, Xmax, B, L, j_lt_umin, umin_le_umax, umax_le_l,
    Humax, Hbelow_umax, noC_umax, Cov_umax, Spine_umax, NoPin_umax, umax_greatest, branches⟩

end MainTheorems

#print axioms not_fixedBelow_horizon_succ
#print axioms sourceGeometry_of_unreached
#print axioms gap_beyond_transfinite_layers
#print axioms gap_at_max_fixed_below

end LogicUnity.CrossRepo.DotEClosurePacketHorizon
