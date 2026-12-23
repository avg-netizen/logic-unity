import LogicUnity.CrossRepo.RoadCrossRootOpsNestMain
import LogicUnity.CrossRepo.RoadCrossRootWqoVanti
/-!
# CROSS-ROOT: comparison with `covP`

Both relations are monotone for the rank and well-quasi-orders where they are defined, and none contains the other, already below `ε_0`:
* **`cov_not_nest`**: the tape of `2` and the tape of `ω^2`: `covP` holds, `NestEmb` fails (the only row `R` of the second tape cannot take two rows `R`).
* **`nest_not_cov`**: the tape of `ω^2` and the tape of `ω^ω`: `NestEmb` holds, `covP` fails.
* **`gap_needed`**: without the gap condition a tape with 7 rows maps into a tape with 8 rows of smaller rank.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.TrackA hiding S F K
open Ordinal LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Shape (Kd NestEmb)
variable {P Q : Pat}

/-- The terms of `ω^2` and `ω^ω`. -/
def sqT : Te Ix := .pw (Te.mx 0 2) .z
def powT : Te Ix := .pw (Te.mx 1 0) .z
def duoP : Pat := tapeZ (Te.mx 0 2)
def sqP : Pat := tapeZ sqT
def wwP : Pat := tapeZ powT

theorem tw_cone : InCh duoP := (pairR_in 0).imp fun i w => w.trans (clips_reach (ks:=[4]) ((rootAt epsilon_jump i).1.reached w) (by decide +kernel))
theorem sq_cone : InCh sqP := (pairR_in 0).imp fun i w => w.trans (clips_reach (ks:=[5,5]) ((rootAt epsilon_jump i).1.reached w) (by decide +kernel))
theorem ww_cone : InCh wwP := (pairR_in 0).imp fun i w => w.trans (clips_reach (ks:=[5]) ((rootAt epsilon_jump i).1.reached w) (by decide +kernel))
theorem pw_in {a b : ℕ} : OrdP (tapeZ (.pw (Te.mx a b) .z)) := tapeZ_inP (allAtt_iff.mpr ⟨Te.mx_all a b,trivial⟩)
theorem mxpow_nf {a b : ℕ} (h : (ω*a+b : O) < ω^(ω*a+b : O)) : Nz (.pw (Te.mx a b) .z) := by
  refine ⟨Te.mx_nf a b,trivial,?_,?_⟩
  · change (0:O) < _; exact opow_pos _ omega0_pos
  · rw [Te.mx_val]; exact h.ne'
theorem two_lt : (ω*(0:ℕ)+(2:ℕ) : O) < ω^(ω*(0:ℕ)+(2:ℕ) : O) := by
  rw [Nat.cast_zero,mul_zero,zero_add]
  refine (natCast_lt_omega0 2).trans_le ?_
  conv_lhs => rw [← opow_one ω]
  exact opow_le_opow_right omega0_pos (by exact_mod_cast (show 1 ≤ 2 by omega))
theorem om_lt : (ω*(1:ℕ)+(0:ℕ) : O) < ω^(ω*(1:ℕ)+(0:ℕ) : O) := by
  rw [Nat.cast_one,mul_one,Nat.cast_zero,add_zero]
  conv_lhs => rw [← opow_one ω]
  exact (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0
theorem pw_term {a b : ℕ} (h : (ω*a+b : O) < ω^(ω*a+b : O)) (p : OrdP (tapeZ (.pw (Te.mx a b) .z))) : termP _ p = .pw (Te.mx a b) .z := termP_eq p (mxpow_nf h) (tapeZ_rank _).2

theorem cov_not_nest : InCh duoP ∧ InCh sqP ∧ HasRankRaw duoP 2 ∧ HasRankRaw sqP (ω^(2:O)) ∧ (∀ (p : OrdP duoP) (q : OrdP sqP), covP _ _ p q = true) ∧ ¬ NestEmb duoP sqP := by
  refine ⟨tw_cone,sq_cone,?_,?_,fun p q => ?_,?_⟩
  · have := mx_rank 0 2; simpa [duoP] using this
  · have := (tapeZ_rank sqT).2
    rw [vl,sqT,Te.val,Te.mx_val,Te.val] at this; simpa [sqP,sqT] using this
  · rw [covP,show termP duoP p = _ from mx_term 0 2 p,show termP sqP q = _ from pw_term two_lt q]; decide +kernel
  · rintro ⟨f,M⟩
    have l1 : duoP.length = 4 := by decide +kernel
    have l2 : sqP.length = 5 := by decide +kernel
    rw [l1,l2] at M
    have a := M.mono 3 (by omega) 2 (by omega) le_rfl
    have b := M.mono 4 (by omega) 3 (by omega) (by omega)
    have c := M.le 4 (by omega) (by omega)
    rw [M.two] at a
    have k := M.kind 4 (by omega) (by omega)
    have : ∀ x, 4 ≤ x → x ≤ 5 → Shape.kno (Shape.kdAt sqP) x ≠ Shape.kno (Shape.kdAt duoP) 4 := by decide +kernel
    exact this (f 4) (by omega) c k
theorem nest_not_cov : InCh sqP ∧ InCh wwP ∧ HasRankRaw sqP (ω^(2:O)) ∧ HasRankRaw wwP (ω^(ω:O)) ∧ (∀ (p : OrdP sqP) (q : OrdP wwP), covP _ _ p q = false) ∧ NestEmb sqP wwP := by
  refine ⟨sq_cone,ww_cone,cov_not_nest.2.2.2.1,?_,fun p q => ?_,?_⟩
  · have := (tapeZ_rank powT).2
    rw [vl,powT,Te.val,Te.mx_val,Te.val] at this; simpa [wwP,powT] using this
  · rw [covP,show termP sqP p = _ from pw_term two_lt p,show termP wwP q = _ from pw_term om_lt q]; decide +kernel
  · have l1 : sqP.length = 5 := by decide +kernel
    have l2 : wwP.length = 5 := by decide +kernel
    exact ⟨fun i => i,by rw [l1,l2]; decide +kernel⟩

/-! ## The gap condition is needed -/

/-- `B B R N3 K4 F5 K4 F8`; its first 7 rows, and `B B R N3 K4 F5 N4 K7`. -/
def gapW : Pat := (clips (pairR 1) [7,7,7,7,7]).getD []
def gapU : Pat := gapW.take 7
def gapV : Pat := ((rawStep gapU 0).getD []).take 8
/-- **Without the gap condition the relation is not monotone.** An increasing map that keeps kinds and levels, and sends the reference of a row to a row on the chain
of references from the image, goes from a tape with 7 rows to a tape of smaller rank with 8 rows. -/
theorem gap_needed : InCh gapU ∧ InCh gapV ∧ (∃ x y, HasRankRaw gapU x ∧ HasRankRaw gapV y ∧ y < x ∧ x < coreBound) ∧
    ∃ f : ℕ → ℕ, f 2 = 2 ∧ (∀ j < gapU.length+1, ∀ i < j, 2 ≤ i → f i < f j) ∧ (∀ i < gapU.length+1, 2 ≤ i → f i ≤ gapV.length) ∧
      (∀ i < gapU.length+1, 3 ≤ i → Shape.kno (Shape.kdAt gapV) (f i) = Shape.kno (Shape.kdAt gapU) i) ∧
      ∀ i < gapU.length+1, 3 ≤ i → Shape.Chn (0,0) (Shape.kdAt gapV) gapV.length (f (Shape.pt (Shape.kdAt gapU) i)) (f i) := by
  obtain ⟨i,w⟩ := pairR_in 1
  have hR := (rootAt epsilon_jump i).1.reached w
  have w1 : Reaches (pairR 1) gapW := clips_reach (ks:=[7,7,7,7,7]) hR (by decide +kernel)
  have w2 : Reaches (pairR 1) gapU := w1.trans (reach_pre (hR.reached w1) (List.take_prefix _ _) (by decide +kernel))
  have hU := hR.reached w2
  obtain ⟨Q,e⟩ : ∃ Q, rawStep gapU 0 = some Q := Option.isSome_iff_exists.mp (by decide +kernel)
  have hQ := hU.child e
  have eV : gapV = Q.take 8 := by unfold gapV; rw [e]; rfl
  have w3 : Reaches Q gapV := by
    rw [eV]; refine reach_pre hQ (List.take_prefix _ _) ?_
    rw [← eV]; decide +kernel
  obtain ⟨b,rb⟩ := hR.ranked
  obtain ⟨x,xb,rx⟩ := reach_rank w2 rb
  obtain ⟨q,rq⟩ := hQ.ranked
  obtain ⟨y,_,ry⟩ := reach_rank w3 rq
  obtain ⟨q',qx,rq'⟩ := reach_rank (.call ⟨0,e⟩) rx
  obtain rfl := hasRankRaw_unique rq rq'
  have yq : y < q := (prefix_lt hQ rq ry (by rw [eV]; exact List.take_prefix _ _) (by decide +kernel)).2 fun h => by
    have : rawStep gapU 0 ≠ some gapV := by decide +kernel
    exact this (h ▸ e)
  refine ⟨⟨i,w.trans w2⟩,⟨i,(w.trans w2).trans ((Reaches.call ⟨0,e⟩).trans w3)⟩,⟨x,y,rx,ry,yq.trans_le qx,xb.trans_lt (pair_low rb)⟩,fun i => if i = 7 then 8 else i,?_⟩
  decide +kernel
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cov_not_nest
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.nest_not_cov
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.gap_needed
