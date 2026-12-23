import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPocket
import LogicUnity.CrossRepo.DotJointPinsAccumulationThinStops

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationCappedMax
open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsRoom (Age)
open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitPlainRows
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationCappedPocket
open DotJointPinsAccumulationPlateauSinglePin

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {d r c s h δ : Ω}

structure CappedThrough (d r c h δ : Ω) : Prop where
  low : r < c
  high : c < h
  level : PrefixLevel r c
  closed : ∀ ⦃u z⦄, r < u → u ≤ c → Reach u z → z ≤ c
  stop : ∀ ⦃v j l⦄, r ≤ v → v ≤ c → c < j → j < l → ChainStop d r v l
  fixed : ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → c < y n →
    Marked (Response n x y E E) (y n) d d →
    i < n → r ≤ x i → x i ≤ c → y i < h → x i = y i

theorem CappedPocket.of_through (P : CappedThrough d r c h δ) (K : c ⋖ s) :
    CappedPocket d r s h δ where
  low := P.low.trans K.lt
  bound := le_of_not_gt (K.2 P.high)
  closed := fun _ _ ru us R => (P.closed ru (K.le_of_lt us) R).trans_lt K.lt
  level := fun _ _ vs => ⟨c, K.le_of_lt vs, K.lt, P.level⟩
  stop := fun _ _ l rv vs sj JL => by
    have sl : s < l := by
      rcases JL with jl | ⟨rfl, N⟩
      · exact sj.trans_lt jl
      · exact sj.lt_of_ne fun e => N ⟨c, e ▸ K⟩
    exact P.stop rv (K.le_of_lt vs) K.lt sl
  fixed := fun _ _ _ _ e V sy Md si rx xs yh =>
    P.fixed e V (K.lt.trans_le sy) Md si rx (K.le_of_lt xs) yh

theorem CappedPocket.of_limit
    (NE : ∃ s', s' < s ∧ CappedPocket d r s' h δ)
    (Lim : ∀ x < s, ∃ s', x < s' ∧ s' < s ∧ CappedPocket d r s' h δ)
    (B : s ≤ h) : CappedPocket d r s h δ where
  low := by
    obtain ⟨s', l, P⟩ := NE
    exact P.low.trans l
  bound := B
  closed := fun _ _ ru us R => by
    obtain ⟨s', us', s's, P⟩ := Lim _ us
    exact (P.closed ru us' R).trans s's
  level := fun _ rv vs => by
    obtain ⟨s', vs', s's, P⟩ := Lim _ vs
    obtain ⟨c, vc, cs', L⟩ := P.level rv vs'
    exact ⟨c, vc, cs'.trans s's, L⟩
  stop := fun _ j l rv vs sj JL => by
    obtain ⟨s', vs', s's, P⟩ := Lim _ vs
    have L : s' < l := by
      rcases JL with jl | ⟨rfl, _⟩
      · exact s's.trans (sj.trans_lt jl)
      · exact s's.trans_le sj
    exact P.stop rv vs' le_rfl (.inl L)
  fixed := fun _ _ _ _ e V sy Md si rx xs yh => by
    obtain ⟨s', xs', s's, P⟩ := Lim _ xs
    exact P.fixed e V (s's.le.trans sy) Md si rx xs' yh


theorem CappedPocket.exists_max (NE : ∃ s, CappedPocket d r s h δ) :
    ∃ s, CappedPocket d r s h δ ∧ ∀ s', CappedPocket d r s' h δ → s' ≤ s := by
  classical
  let U : Set Ω := {s | ∀ s', CappedPocket d r s' h δ → s' ≤ s}
  obtain ⟨s, H, M⟩ := (@wellFounded_lt Ω _ _).has_min U
    ⟨h, fun _ P => P.bound⟩
  by_cases Mem : CappedPocket d r s h δ
  · exact ⟨s, Mem, H⟩
  have Lim : ∀ b < s, ∃ u, b < u ∧ u < s ∧ CappedPocket d r u h δ := by
    intro b bs
    have Z : ¬∀ u, CappedPocket d r u h δ → u ≤ b := fun K => M b K bs
    push Not at Z
    obtain ⟨u, P, bu⟩ := Z
    exact ⟨u, bu, (H _ P).lt_of_ne (fun e => Mem (e ▸ P)), P⟩
  obtain ⟨u, P⟩ := NE
  have us := (H _ P).lt_of_ne (fun e => Mem (e ▸ P))
  exact ⟨s, CappedPocket.of_limit ⟨u, us, P⟩ Lim
    (le_of_not_gt (M h fun _ T => T.bound)), H⟩


variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q a w t l : Ω}

theorem capped_sources_before (U : QuietObstruction q d t δ)
    (da : d < a) (wt : w ≤ t) (Pr : PlainPrior d a t δ) (NP : ¬IncomingPin d a)
    (Pin : PinnedFrom d a w) (B : RowBelowCap d a w t δ) (P : CappedPocket d a s w δ) :
    SourceRowsBefore (o) d s t w := by
  have at' := Pin.lt.le.trans wt
  have Pa := plateau_pin_parent hreg U da at' Pr Pin
  intro b bs M R
  rcases lt_trichotomy b a with ba | E | ab
  · have T : SourceRow (o) d b t δ :=
      (Pr _ M.choose_spec.1 ba (R.lower ba.le P.low.le)).source
    intro n x y i e V si bx yt R' Md
    exact T e (V.trans (wt.trans_lt U.base.bound)) si bx yt R' Md
  · subst b
    intro n x y i e V si bx yt R' Md
    obtain ⟨Mark,Fix⟩ := B e (V.trans (wt.trans_lt U.base.bound)) si
      ((e.shape.right _ _ si le_rfl).trans V) yt R' Md
    exact .inl ⟨⟨Mark,fun _ Pin' => (NP ⟨_,Pin'⟩).elim⟩,Fix⟩
  exact ((lt_irrefl s) (P.closed ab bs R)).elim

theorem capped_cut_exact_level (U : QuietObstruction q d t δ)
    (da : d < a) (wt : w ≤ t) (Pr : PlainPrior d a t δ) (NP : ¬IncomingPin d a)
    (Pin : PinnedFrom d a w) (B : RowBelowCap d a w t δ) (P : CappedPocket d a s w δ)
    (sw : s < w) (NS : ¬Step s) (M : AnyMotion (o) d a) :
    ∃ l, SourceGeometry (o) d a s t δ l ∧ l < w ∧
      IsLeast {v | s ≤ v ∧ PrefixLevel a v} l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨l,sl,lw,S⟩ := capped_child_geometry hreg U da wt Pr NP Pin B P sw NS
  have SW : SourceGeometry (o) d a s t w l := by
    refine ⟨S.parent,S.nonstep,?_,S.flat,S.longer,S.top,S.bound⟩
    intro n x y i e V si sx yt R Md
    exact S.row e (V.trans (wt.trans_lt U.base.bound)) si sx yt R Md
  have SB := capped_sources_before hreg U da wt Pr NP Pin B P
  have NoAge : ∀ v, l < v → ¬Age a s v := fun _ lv =>
    thin_skip_parent_child_no_age hreg U (.inr M) SW lw SB (fun _ av vs => P.level av.le vs) lv
  have R : Reach s l := S.top.1
  refine ⟨l,S,lw,⟨⟨sl.le,?_⟩,?_⟩⟩
  · obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder l
    exact (prefix_level_iff (P.low.trans sl) K).mpr fun H =>
      NoAge _ K.lt (E.comp (R.param P.low) H)
  · intro v V
    change s ≤ v ∧ PrefixLevel a v at V
    apply le_of_not_gt
    intro vl
    obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
    exact (prefix_level_iff (P.low.trans_le V.1) K).mp V.2
      (age_part hreg (R.param P.low) V.1 K.le (le_of_not_gt (K.2 vl)))

#print axioms CappedPocket.exists_max
#print axioms capped_cut_exact_level
end LogicUnity.CrossRepo.DotJointPinsAccumulationCappedMax
