import LogicUnity.CrossRepo.RoadCrossRootWqoZtree
import LogicUnity.CrossRepo.RoadCrossRootOpsNestCov

/-!
# CROSS-ROOT: how far `covL` is from the order of ranks and from the other relations

* **`covL_below`**: if the larger rank is below `C`, `covL` is `covW`. **`covL_low`**: if it is below `ε_1`, `covL` is also `covP`. Both bounds are sharp (`covL_sharp`).
* `anti_tapesL`, **`two_leastL`**, **`three_leastL`**: the least antichains are those of `covP` and `covW`.
* **`one_e0`**: the ranks 1 and `ε_0` are incomparable; more generally `small_e0`: no rank `0 < x < ε_0` is below `ε_0` or below `C`.
* **`nest_covL`**: on tapes of the chain cones neither of `covL` and `NestEmb` contains the other.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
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
open Shape (NestEmb)
open Wide (Tm ll_z ll_pw ll_at hl_sd hl_ix hl_mv ll_refl ll_of_le hl_of_has)
namespace Sc
/-- No point of the seed or of an inscribed step. -/
def NoSd : Tm → Prop
  | .z => True
  | .pw e t => NoSd e ∧ NoSd t
  | .at (.ix c) t => NoSd c ∧ NoSd t
  | .at _ _ => False
theorem noSd_of : ∀ {t : Tm}, t.Nf → t.val < coreBound → NoSd t
  | .z, _, _ => trivial
  | .pw e t, n, h => by
    rw [Tm.val] at h
    exact ⟨noSd_of n.1 ((right_le_opow _ one_lt_omega0).trans_lt (le_self_add.trans_lt h)),noSd_of n.2.1 (le_add_self.trans_lt h)⟩
  | .at (.ix c) t, n, h => by
    rw [Tm.val,Wide.At.val] at h
    exact ⟨noSd_of n.1.1 (epsilon_jump.normal.strictMono.le_apply.trans_lt (le_self_add.trans_lt h)),noSd_of n.2.1 (le_add_self.trans_lt h)⟩
  | .at .sd t, _, h => by
    rw [Tm.val,Wide.At.val] at h; exact absurd (le_self_add.trans_lt h) (lt_irrefl _)
  | .at (.mv i p q c) t, n, h => by
    rw [Tm.val] at h
    exact absurd ((n.1.2.2.2.1.trans (Wide.At.mv_gt i p q c).le).trans_lt (le_self_add.trans_lt h)) (lt_irrefl _)
theorem ll_le : ∀ {t : Tm}, NoSd t → ∀ {s : Tm}, Tm.ll s t = true → Tm.le s t = true
  | .z, _, _, h => Wide.le_z.mpr (ll_z.mp h)
  | .pw e t, n, _, h => Wide.le_pw.mpr <| (ll_pw.mp h).imp (fun ⟨x,y,k,h1,h2⟩ => ⟨x,y,k,ll_le n.1 h1,ll_le n.2 h2⟩)
      fun ⟨e',t',k,h1,h2⟩ => ⟨e',t',k,ll_le n.1 h1,ll_le n.2 h2⟩
  | .at (.ix c) t, n, _, h =>
    let ⟨x,y,k,h1,h2⟩ := ll_at.mp h
    Wide.le_at.mpr ⟨x,y,k,Wide.has_ix.mpr ((hl_ix.mp h1).imp (ll_le n.1) fun ⟨c',q,h⟩ => ⟨c',q,ll_le n.1 h⟩),ll_le n.2 h2⟩
end Sc

variable {P Q R : Pat} {x y z : O}
/-- **Below `C`** the new clause is not used. Only the larger rank is bounded. -/
theorem covL_below (p : Wide.OrdW P) (q : Wide.OrdW Q) (hy : HasRankRaw Q y) (l : y < coreBound) : Wide.covL P Q p q = Wide.covW P Q p q := by
  rw [Bool.eq_iff_iff]
  refine ⟨fun h => Sc.ll_le (Sc.noSd_of (Wide.back_spec (Wide.termW_spec q).nf).1 ?_) h,Wide.covL_of_covW⟩
  obtain ⟨_,d⟩ := Wide.back_spec (Wide.termW_spec q).nf
  rw [d,← hasRankRaw_unique hy (Wide.termW_spec q).rank]; exact l
theorem e1_core : (ε_ 1:O) < coreBound := by
  have := low_lt_core oneN
  rwa [one_repr] at this
/-- **Below `ε_1`** all three relations agree. -/
theorem covL_low (p : OrdP P) (q : OrdP Q) (hy : HasRankRaw Q y) (l : y < ε_ 1) : covOne P Q p q = covP P Q p q := by
  rw [covOne,covL_below _ _ hy (l.trans e1_core)]; exact both_low p q hy l
/-- **Both bounds are sharp.** -/
theorem covL_sharp : (∃ P Q, ∃ (p : OrdP P) (q : OrdP Q), HasRankRaw Q (ε_ 1) ∧ covOne P Q p q = true ∧ covP P Q p q = false) ∧
    ∃ P Q, ∃ (p : OrdP P) (q : OrdP Q), HasRankRaw Q coreBound ∧ covOne P Q p q = true ∧ Wide.covW P Q (Wide.ordP_ordW p) (Wide.ordP_ordW q) = false :=
  ⟨let ⟨P,Q,p,q,_,b,c,d⟩ := covL_not_covP; ⟨P,Q,p,q,b,c,d⟩,let ⟨P,Q,p,q,_,b,_,c,d⟩ := covL_onlyP; ⟨P,Q,p,q,b,d,c⟩⟩

/-! ## Antichains -/

theorem mx_core (a b : ℕ) : (ω*a+b:O) < coreBound := by
  have h1 : (ω*a+b:O) < ω*(a+1:ℕ) := by
    rw [Nat.cast_succ,mul_add_one]; exact add_lt_add_right (natCast_lt_omega0 b) _
  have h2 : (ω*(a+1:ℕ):O) ≤ ω^(2:O) := by
    rw [show (2:O) = 1+1 by norm_num,opow_add,opow_one]; exact mul_le_mul_right (natCast_lt_omega0 _).le _
  have h3 : (ω^(2:O):O) < ε_ 0 := by
    have : (2:O) < ε_ 0 := by exact_mod_cast (natCast_lt_omega0 2).trans (omega0_lt_epsilon 0)
    have k := (opow_lt_opow_iff_right one_lt_omega0).mpr this
    rwa [omega0_opow_epsilon] at k
  exact ((h1.trans_le h2).trans h3).trans_le Sc.low_core
/-- An antichain of `k+1` tapes of ranks below `ω·(k+1)`, for every `k`. -/
theorem anti_tapesL {i j k : ℕ} (h : i < j) (l : j ≤ k) : covOne _ _ (mx_in i (2*k-2*i)) (mx_in j (2*k-2*j)) = false ∧
    covOne _ _ (mx_in j (2*k-2*j)) (mx_in i (2*k-2*i)) = false := by
  rw [covOne,covOne,covL_below _ _ (mx_rank _ _) (mx_core _ _),covL_below _ _ (mx_rank _ _) (mx_core _ _)]
  exact Wide.anti_tapesW h l
/-- **Two incomparable tapes have a rank from `ω` on**, reached by the ranks 2 and `ω`. -/
theorem two_leastL (p : Wide.OrdW P) (q : Wide.OrdW Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) (h : ¬ Wide.covL P Q p q = true) (k : ¬ Wide.covL Q P q p = true) : ω ≤ max x y :=
  Wide.two_leastW p q hx hy (fun a => h (Wide.covL_of_covW a)) fun a => k (Wide.covL_of_covW a)
/-- **Three incomparable tapes have a rank from `ω·2` on.** -/
theorem three_leastL (p : Wide.OrdW P) (q : Wide.OrdW Q) (r : Wide.OrdW R) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) (hz : HasRankRaw R z)
    (h1 : ¬ Wide.covL P Q p q = true) (h2 : ¬ Wide.covL Q P q p = true) (h3 : ¬ Wide.covL P R p r = true) (h4 : ¬ Wide.covL R P r p = true)
    (h5 : ¬ Wide.covL Q R q r = true) (h6 : ¬ Wide.covL R Q r q = true) : ω*2 ≤ max x (max y z) :=
  Wide.three_leastW p q r hx hy hz (fun a => h1 (Wide.covL_of_covW a)) (fun a => h2 (Wide.covL_of_covW a)) (fun a => h3 (Wide.covL_of_covW a))
    (fun a => h4 (Wide.covL_of_covW a)) (fun a => h5 (Wide.covL_of_covW a)) fun a => h6 (Wide.covL_of_covW a)

/-- **No rank strictly between 0 and `ε_0` is below `ε_0` or below `C`** in `covL`. -/
theorem small_e0 (p : Wide.OrdW P) (q : Wide.OrdW Q) (hx : HasRankRaw P x) (h0 : 0 < x) (h1 : x < ε_ 0) (hy : HasRankRaw Q y) (e : y = ε_ 0 ∨ y = coreBound) :
    Wide.covL P Q p q = false := by
  obtain ⟨_,b⟩ := Wide.back_spec (Wide.termW_spec p).nf
  rw [← hasRankRaw_unique hx (Wide.termW_spec p).rank] at b
  have small : ∀ a : Wide.At, Wide.back (Wide.termW P p) ≠ .at a .z := fun a q => by
    rw [q,Tm.val,Tm.val,add_zero] at b
    have lo : (ε_ 0:O) ≤ a.val := Wide.At.ge_e0 a
    exact absurd (b ▸ h1) (not_lt.mpr lo)
  have nz : Wide.back (Wide.termW P p) ≠ .z := fun q => by rw [q,Tm.val] at b; exact h0.ne b
  rw [Bool.eq_false_iff]
  intro h
  rcases e with rfl|rfl
  · rw [Wide.covL,Wide.point_term Wide.ix0_nf q (by rw [Wide.At.val,Tm.val]; exact hy)] at h
    rcases hl_ix.mp (Wide.ll_atom.mp h) with h|⟨_,h,_⟩
    · exact nz (ll_z.mp h)
    · exact small _ h
  · rw [Wide.covL,Wide.point_term Wide.sd_nf q (by rw [Wide.At.val]; exact hy)] at h
    rcases hl_sd.mp (Wide.ll_atom.mp h) with h|h|h
    · exact nz h
    · exact small _ h
    · exact small _ h
/-- **The ranks 1 and `ε_0` are incomparable.** -/
theorem one_e0 : ∃ P Q, ∃ (p : OrdP P) (q : OrdP Q), HasRankRaw P 1 ∧ HasRankRaw Q (ε_ 0) ∧ covOne P Q p q = false ∧ covOne Q P q p = false := by
  obtain ⟨q,rq,_⟩ := letter_in (D:=lowI) ((attB_iff _).mp (by decide +kernel))
  rw [show lowI.d.rank = ε_ 0 from rfl] at rq
  have rp : HasRankRaw (tapeZ (Te.mx 0 1)) 1 := by have := mx_rank 0 1; simpa using this
  have l : (1:O) < ε_ 0 := one_lt_omega0.trans (omega0_lt_epsilon 0)
  exact ⟨_,_,mx_in 0 1,q,rp,rq,small_e0 _ _ rp zero_lt_one l rq (.inl rfl),Bool.eq_false_iff.mpr fun h => absurd (Wide.covL_rank h rq rp) (not_le.mpr l)⟩

/-! ## Rows -/

/-- **`covL` and `NestEmb`** where both apply: the ranks 2 and `ω^2` in `covL` only, the ranks `ω^2` and `ω^ω` in `NestEmb` only. All tapes are in a chain cone. -/
theorem nest_covL : ((InCh duoP ∧ InCh sqP ∧ HasRankRaw duoP 2 ∧ HasRankRaw sqP (ω^(2:O))) ∧ (∀ (p : OrdP duoP) (q : OrdP sqP), covOne _ _ p q = true) ∧ ¬ NestEmb duoP sqP) ∧
    (InCh sqP ∧ InCh wwP ∧ HasRankRaw wwP (ω^(ω:O))) ∧ (∀ (p : OrdP sqP) (q : OrdP wwP), covOne _ _ p q = false) ∧ NestEmb sqP wwP := by
  obtain ⟨a1,a2,a3,a4,a5,a6⟩ := cov_not_nest
  obtain ⟨b1,b2,_,b4,b5,b6⟩ := nest_not_cov
  refine ⟨⟨⟨a1,a2,a3,a4⟩,fun p q => covL_of_covP p q (a5 p q),a6⟩,⟨b1,b2,b4⟩,fun p q => ?_,b6⟩
  rw [covL_low p q b4 ?_]
  · exact b5 p q
  · have k := (opow_lt_opow_iff_right one_lt_omega0).mpr (omega0_lt_epsilon 1)
    rwa [omega0_opow_epsilon] at k
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covL_below
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covL_low
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covL_sharp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.anti_tapesL
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.two_leastL
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.three_leastL
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.small_e0
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.one_e0
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.nest_covL
