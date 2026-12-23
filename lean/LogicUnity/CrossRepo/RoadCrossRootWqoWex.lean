import LogicUnity.CrossRepo.RoadCrossRootWqoWrd
/-!
# CROSS-ROOT: a new rank below the seed, and checks by evaluation

**`low_new`**: `ε_(ω^ω+1)` is the rank of a row of the wider class, and of no tape of the recursive class or of `OrdP`. Here no letter is new:
the word is a letter of rank `ω^ω` and then a bare ε-step, which the words of the recursive class do not have after a letter below `ε₀`.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (eps_fix lt_by_head)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
namespace Wide
variable {x : O}

/-- `ω^ω+1`. -/
def lowT : Tm := .pw omT oneT
theorem lowT_spec : lowT.Nf ∧ lowT.val = (ω:O)^(ω:O)+1 := by
  obtain ⟨u,v⟩ := om_spec
  obtain ⟨u',v'⟩ := one_spec
  refine ⟨⟨u,u',?_,?_⟩,by rw [lowT,Tm.val,v,v']⟩
  · rw [v,v']; exact one_lt_opow.mpr ⟨one_lt_omega0,(add_pos_of_nonneg_of_pos zero_le zero_lt_one).ne'⟩
  · rw [v]
    conv_rhs => rw [← opow_one ω]
    exact ((opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0).ne'

theorem low_new : (∃ B : Bl, B.ex.isSome = true ∧ HasRankRaw (stem ++ B.rows) (ε_ ((ω:O)^(ω:O)+1))) ∧
    (¬ ∃ P, TreeIn P ∧ HasRankRaw P (ε_ ((ω:O)^(ω:O)+1))) ∧ ¬ RankP (ε_ ((ω:O)^(ω:O)+1)) := by
  obtain ⟨n,v⟩ := lowT_spec
  have lt : lowT.val < ε₀ := by
    rw [v]
    have h : (ω:O)^(ω:O) < ε₀ := by have := small_tow; rwa [tow_spec.2] at this
    have p := isPrincipal_add_omega0_opow (ε₀:O)
    rw [eps_fix] at p
    exact p h (one_lt_omega0.trans om_e0)
  have na : (At.ix lowT).Nf := ⟨n,fun e => absurd (e ▸ lt) (not_lt.mpr (epsilon_jump.normal.strictMono.monotone zero_le))⟩
  have no : ∀ D : Desc, D.Ok → Att D → D.rank ≠ ε_ ((ω:O)^(ω:O)+1) := by
    intro D ok at' e
    cases D with
    | low f =>
      have q : f.repr = (ω:O)^(ω:O)+1 := epsilon_jump.normal.strictMono.injective e
      rcases at' with h|h
      · rw [q] at h; exact absurd ((lt_add_one _).trans h) (lt_irrefl _)
      · rw [q,← Order.succ_eq_add_one] at h; exact Order.not_isSuccLimit_succ _ h
    | idx c =>
      have q : cnfVal εF c = (ω:O)^(ω:O)+1 := epsilon_jump.normal.strictMono.injective e
      obtain ⟨gc,_,w,f,t,e⟩ := ok
      have h : coreBound ≤ cnfVal εF c := by
        rw [e,cnfVal_cons]
        refine le_trans ?_ (le_self_add (a:=(ω:O)^optExp εF (some w) f))
        exact ((w.val_ge_coreBound epsilon_jump).trans (le_self_add (b:=f.repr))).trans (right_le_opow _ one_lt_omega0)
      rw [q,← v] at h
      exact absurd (lt.trans_le e0_core) (not_lt.mpr h)
  refine ⟨?_,fun q => ?_,fun q => ?_⟩
  · obtain ⟨B,h,r,_⟩ := wide_ranks.mpr ⟨_,na,by rw [attA]; exact dig_small n lt,rfl⟩
    rw [At.ix_fix,v] at r
    exact ⟨B,h,r⟩
  · obtain ⟨D,ok,h,e⟩ := class_ranks.mp q
    exact no D ok h e
  · obtain ⟨t,nt,h,e⟩ := ordP_ranks.mp q
    obtain ⟨D,rfl⟩ := Te.eps_form nt (by change (ω:O)^vl t = vl t; rw [e]; exact eps_fix _)
    rw [vl_atom] at e
    exact no D.d D.ok h.1 e

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
