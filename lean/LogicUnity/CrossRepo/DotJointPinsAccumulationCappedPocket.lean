import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauExactRoof
import LogicUnity.CrossRepo.DotJointPinsAccumulationSideHorizonTail

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPocket

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsRoom (next_iff)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationPlateauSinglePin
open DotJointPinsAccumulationPlateauExactRoof

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ a s w h k : Ω}
include hreg

def RowBelowCap (d a w t δ : Ω) : Prop :=
  ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → i < n →
    y i < w → y i ≤ t → Reach a (y i) → Marked (Response n x y E E) (y n) d d →
    Marked (Response n x y E E) (y n) a a ∧ ∀ m ≤ n, x m ≤ a → x m = y m

theorem plateau_row_inside_cap (U : QuietObstruction q d t δ)
    (Top : IsGreatest {v | Reach a v} h) (ht : h ≤ t)
    (C : ReachCofinal a a) (M : AnyMotion (o) d a)
    (Pr : PlainPrior d a t δ) (NP : ¬IncomingPin d a)
    (Good : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b)
    (aw : a < w) (K : w ⋖ k) (Pin : DirectPin a w k) :
    RowBelowCap d a w t δ := by
  intro n i x y e V si yw yt R Md
  exact (plateau_row_or_literal_roof hreg U Top ht C M Pr NP Good aw K Pin
    e V si R yt Md).resolve_right (fun H => yw.ne H.2)

structure CappedPocket (d a s w δ : Ω) : Prop where
  low : a < s
  bound : s ≤ w
  closed : ∀ ⦃u z⦄, a < u → u < s → Reach u z → z < s
  level : ∀ ⦃v⦄, a ≤ v → v < s → ∃ c, v ≤ c ∧ c < s ∧ PrefixLevel a c
  stop : ∀ ⦃v j l⦄, a ≤ v → v < s → s ≤ j →
    (j < l ∨ (j = l ∧ ¬Step j)) → ChainStop d a v l
  fixed : ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → s ≤ y n →
    Marked (Response n x y E E) (y n) d d →
    i < n → a ≤ x i → x i < s → y i < w → x i = y i

theorem capped_seed (Pa : ReachParent a w) (wt : w ≤ t)
    (B : RowBelowCap d a w t δ) {u : Ω} (K : a ⋖ u) :
    CappedPocket d a u w δ where
  low := K.lt
  bound := le_of_not_gt (K.2 Pa.lt)
  closed := fun _ _ au uu _ => (au.not_ge (K.le_of_lt uu)).elim
  level := fun _ _ vu => ⟨a,K.le_of_lt vu,K.lt,PrefixLevel.base _⟩
  stop := fun _ _ _ av vu _ _ => (le_antisymm (K.le_of_lt vu) av) ▸ ChainStop.base d a _
  fixed := by
    intro n i x y e V un Md si ax xu yw
    have R := Pa.reach.lower (ax.trans (e.shape.le _ si.le)) yw.le
    exact (B e V si yw (yw.le.trans wt) R Md).2 _ si.le (K.le_of_lt xu)

theorem capped_parent (Pa : ReachParent a w) (P : CappedPocket d a s w δ) :
    ReachParent a s :=
  ⟨P.low,Pa.reach.lower P.low.le P.bound,fun _ B C R => (lt_irrefl s) (P.closed B C R)⟩

/-- New proper roots inside the side recover full ordinary rows. Their
reachable inputs never get as far as the exceptional pinned input. -/
theorem capped_cut_plain (U : QuietObstruction q d t δ)
    (da : d < a) (at' : a ≤ t) (Pr : PlainPrior d a t δ)
    (NP : ¬IncomingPin d a) (Pin : PinnedFrom d a w)
    (B : RowBelowCap d a w t δ) (P : CappedPocket d a s w δ) (sw : s < w) :
    PlainAnchor d s t δ := by
  have Pa := plateau_pin_parent hreg U da at' Pr Pin
  have Ps := capped_parent hreg Pa P
  have No : ¬IncomingPin d s := by
    rintro ⟨b,Q⟩
    rcases lt_trichotomy b a with ba | E | ab
    · exact NP ⟨_,Q.trim hreg ba Ps.reach⟩
    · exact sw.ne (plateau_pin_unique hreg U da at' Pr (E ▸ Q) Pin)
    exact (lt_irrefl s) (P.closed ab Q.lt Q.reach)
  refine ⟨?_,No⟩
  intro n x y i e V si sy yt R Md
  have yw : y i < w := lt_of_not_ge fun W => Pa.gap _ P.low sw (R.lower sw.le W)
  obtain ⟨Ma,Fix⟩ := B e V si yw yt (reach_trans Ps.reach R) Md
  have Roof := sy.trans_lt (e.shape.right _ _ si le_rfl)
  have Xi : s ≤ x i := le_of_not_gt fun X => by
    have E : x i = y i := by
      rcases le_or_gt (x i) a with L | L
      · exact Fix _ si.le L
      exact P.fixed e V Roof.le Md si L.le X yw
    exact X.not_ge (sy.trans_eq E.symm)
  have Ms := Ps.mark e si Xi R Ma
  refine ⟨Ms,fun m mi xm => ?_⟩
  rcases xm.eq_or_lt with E | X
  · exact marked_finite e Ms mi (E.symm ▸ FiniteLayer.base _)
  have mI : m < i := lt_of_not_ge fun I => by
    have Xle : x i ≤ x m := I.eq_or_lt.elim (fun E => (congrArg x E).le)
      (fun L => (e.shape.left _ _ L mi).le)
    exact X.not_ge (Xi.trans Xle)
  have yw' := (e.shape.right _ _ mI si.le).trans yw
  rcases le_or_gt (x m) a with L | L
  · exact Fix _ mi L
  exact P.fixed e V Roof.le Md (mI.trans si) L.le X yw'

theorem capped_cut_flat (U : QuietObstruction q d t δ)
    (da : d < a) (wt : w ≤ t) (Pa : ReachParent a w)
    (B : RowBelowCap d a w t δ) (P : CappedPocket d a s w δ) (N : ¬Step s) :
    FlatRoof a s := by
  intro n x y e X Y i si ay m mi
  have ys := (e.shape.right _ _ si le_rfl).trans_eq Y
  have yt := ys.le.trans (P.bound.trans wt)
  have V := Y.trans_lt (P.bound.trans_lt (wt.trans_lt U.base.bound))
  have Md : Marked (Response n x y E E) (y n) d d := by
    by_contra M
    have D := QuietObstruction.exceptional hreg U e V si (da.le.trans ay) yt M
    exact N ⟨_,Y ▸ U.immediate hreg D.motion⟩
  have Fix := (B e V si (ys.trans_le P.bound) yt (Pa.reach.lower ay (ys.le.trans P.bound)) Md).2
  rcases mi.eq_or_lt with rfl | mm
  · exact X.trans Y.symm
  rcases le_or_gt (x m) a with L | L
  · exact Fix _ mi L
  exact P.fixed e V Y.ge Md mm L.le ((e.shape.left _ _ mm le_rfl).trans_eq X)
    (((e.shape.right _ _ mm le_rfl).trans_eq Y).trans_le P.bound)

/-- A proper nonstep side cut has a genuine smaller greatest reach
and an ordinary source geometry, not merely a reflected finite pin. -/
theorem capped_child_geometry (U : QuietObstruction q d t δ)
    (da : d < a) (wt : w ≤ t) (Pr : PlainPrior d a t δ)
    (NP : ¬IncomingPin d a) (Pin : PinnedFrom d a w)
    (B : RowBelowCap d a w t δ) (P : CappedPocket d a s w δ)
    (sw : s < w) (NS : ¬Step s) :
    ∃ l, s < l ∧ l < w ∧ SourceGeometry (o) d a s t δ l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have at' := Pin.lt.le.trans wt
  have Pa := plateau_pin_parent hreg U da at' Pr Pin
  have Ps := capped_parent hreg Pa P
  have Flat := capped_cut_flat hreg U da wt Pa B P NS
  have H (z : Ω) (R : Reach s z) : z < w :=
    lt_of_not_ge fun W => Pa.gap _ P.low sw (R.lower sw.le W)
  obtain ⟨l,T⟩ := bounded_reach_top (fun z R => (H z R).le)
  obtain ⟨u,K⟩ := exists_covBy_of_noMaxOrder s
  have sl := K.lt.trans_le (T.2 ((next_iff K).mpr
    (Flat.recurrent_of_limit Ps.lt Ps.reach NS)))
  have lw := H _ T.1
  exact ⟨l,sl,lw,⟨Ps,NS,(capped_cut_plain hreg U da at' Pr NP Pin B P sw).source,
    Flat,sl,T,lw.le.trans wt⟩⟩

#print axioms plateau_row_inside_cap
#print axioms capped_seed
#print axioms capped_cut_plain
#print axioms capped_child_geometry
end LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPocket
