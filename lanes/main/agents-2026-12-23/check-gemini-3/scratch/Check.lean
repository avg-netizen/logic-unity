import LogicUnity.CrossRepo.GeminiCrossRootFreeBaseVeblen
import LogicUnity.CrossRepo.RoadCrossRootOpsEdgeMain
/-! check-gemini-3: the results of `GeminiCrossRootFreeBaseVeblen` in other words, derived from them.
Mathlib's `veblen` takes the place of `fVeb`, `phiOmega`, `zet`; `FreeBase`, `InCone`, `Block`, `freeB`, `stair`, `tw` are written out. -/
namespace CheckGeminiThree
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open RawBLPWellFormed RawCallOrder RawLiteralReach BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot RoadCrossRoot.Walk RoadCrossRoot.Calc.Gen RoadCrossRoot.Open RoadCrossRoot.Compose GeminiCrossRootFreeBaseVeblen
open Alexander313.Carlson (coreBound)
open scoped Ordinal
abbrev O := Ordinal.{0}

/-! ### The names of the module are the usual functions -/
theorem level (k : ℕ) : fVeb k = veblen ((k : O)+1) := by
  induction k with
  | zero => funext a; simp [fVeb]
  | succ k ih => rw [Nat.cast_succ,veblen_add_one,← ih]; rfl
theorem zet_two : zet = veblen 2 := by
  have := level 1; rw [fVeb_one_eq] at this; rw [this]; norm_num [one_add_one_eq_two]
/-- `phiOmega` is φ(ω,0). -/
theorem omega_level : GeminiCrossRootFreeBaseVeblen.phiOmega = veblen (ω:O) 0 := by
  apply le_antisymm
  · refine Ordinal.iSup_le fun k => ?_
    rw [level]; exact veblen_zero_le_veblen_zero.mpr (by exact_mod_cast (natCast_lt_omega0 (k+1)).le)
  · rw [(isNormal_veblen_zero).le_iff_forall_le isSuccLimit_omega0]
    intro b hb
    obtain ⟨n,rfl⟩ := lt_omega0.mp hb
    refine le_trans ?_ (Ordinal.le_iSup (fun k : ℕ => fVeb k 0) n)
    rw [level]; exact veblen_zero_le_veblen_zero.mpr le_self_add

/-! ### The three statements, written out -/
/-- One round: the rows `stub j`, `back j (j+1)` at the end of a tape; `k` rounds. -/
def rounds (Z : Pat) : ℕ → Pat
  | 0 => Z
  | k+1 => rounds Z k ++ feedTwo (slot (rounds Z k))
theorem rounds_eq {Z : Pat} (l : 0 < Z.length) : ∀ k, rounds Z k = freeB Z k
  | 0 => (freeB_zero Z).symm
  | k+1 => by rw [rounds,rounds_eq l k,freeB_succ l]

/-- **Bases.** For ζ = ε_ζ below φ(ω,0) there is a nonempty list of rows whose tape has rank ζ, and each number of rounds over it is reached by calls from a tape of the chain. -/
theorem bases (z : O) (f : veblen 1 z = z) (l : z < veblen ω 0) :
    ∃ Z : Pat, Z ≠ [] ∧ HasRankRaw (stem++Z) z ∧ ∀ k, ∃ m, Reaches (family epsStep m) (stem++rounds Z k) := by
  obtain ⟨Z,b,_⟩ := bases_below_phi_omega z f (l.trans_eq omega_level.symm)
  exact ⟨Z,fun e => by have := b.len; simp [e] at this,by have r := b.block.rank; have g : ε_ z = z := f; rwa [g] at r,fun k => by rw [rounds_eq b.len]; exact b.cone k⟩

/-- **Successors.** `ε_(y+1)[n]` is `2^(n+1)+1` powers of ω over `ε_y·2`, for y < φ(ω,0). -/
theorem successors (y : O) (l : y < veblen ω 0) (u : CNam) (e : u.ord = veblen 1 (y+1)) (n : ℕ) :
    (CNam.fs u n).ord = (fun x : O => ω^x)^[2^(n+1)+1] (veblen 1 y*2) := by
  rw [succ_rule_below_phi_omega y (l.trans_eq omega_level.symm) u n e]
  generalize 2^(n+1)+1 = k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',← ih]; rfl

/-- **Fixed points with a successor index.** `ζ_(i+1)[n] = ε_x`, x the value after `2^(n+1)` steps `x ↦ x+ε_x` from `ζ_i`, for `ζ_(i+1) < φ(ω,0)`. -/
theorem fixed (i : O) (l : veblen 2 (i+1) < veblen ω 0) (u : CNam) (e : u.ord = veblen 2 (i+1)) (n : ℕ) :
    (CNam.fs u n).ord = veblen 1 ((fun x : O => x+veblen 1 x)^[2^(n+1)] (veblen 2 i)) := by
  rw [← zet_two] at l e ⊢
  rw [fixed_rule_below_phi_omega i (l.trans_eq omega_level.symm) u n e]
  rfl

/-- φ(ω,0)[n] = φ(2^(n+1),0). -/
theorem at_omega (u : CNam) (e : u.ord = veblen ω 0) (n : ℕ) : (CNam.fs u n).ord = veblen ((2^(n+1) : ℕ) : O) 0 := by
  rw [fs_phi_omega (e.trans omega_level.symm) n,level,← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel Nat.one_le_two_pow]

/-! ### No empty cases: names exist; the new cases are more than the known ones -/
theorem core_height : (coreBound:O) < height (fun a : O => ε_ a) := Wide.rankW_height Wide.rankW_clo.seed
theorem omega_core : veblen (ω:O) 0 < coreBound := omega_level ▸ phi_omega_lt_coreBound
theorem names (y : O) (l : y < veblen ω 0) : ∃ u : CNam, u.ord = veblen 1 (y+1) := by
  refine CNam.ord_onto ((?_ : _ < (coreBound:O)).trans core_height)
  have o : (1:O) < coreBound := (one_lt_omega0.trans (omega0_lt_epsilon 0)).trans (((veblen_zero_lt_veblen_zero.mpr one_lt_omega0)).trans omega_core)
  exact BOPath.Notation.veblen_lt o (RoadCrossRoot.Calc.Gen.core_succ (l.trans omega_core))
/-- ζ_i is below φ(ω,0) for every i < φ(ω,0), e.g. all ζ_i with i < φ(5,0). -/
theorem many (i : O) (l : i < veblen ω 0) : veblen 2 i < veblen ω 0 := by
  have f : veblen 2 (veblen (ω:O) 0) = veblen ω 0 := veblen_veblen_of_lt (by exact_mod_cast natCast_lt_omega0 2) 0
  rw [← f]; exact veblen_right_strictMono 2 l

/-! ### What stays open: each of the three is asked beyond φ(ω,0) too -/
theorem omega_fix : veblen 1 (veblen (ω:O) 0) = veblen ω 0 := veblen_veblen_of_lt one_lt_omega0 0
/-- `BasesBelow` is this result and the same question on [φ(ω,0), C). The first open point is φ(ω,0) itself. -/
theorem bases_rest : BasesBelow ↔ ∀ z : O, veblen 1 z = z → veblen ω 0 ≤ z → z < coreBound → ∃ Z, FreeBase Z z := by
  refine ⟨fun h z f _ l => h z f l,fun h z f l => ?_⟩
  rcases lt_or_ge z (veblen ω 0) with a|a
  · obtain ⟨Z,b,_⟩ := bases_below_phi_omega z f (a.trans_eq omega_level.symm); exact ⟨Z,b⟩
  · exact h z f a l
theorem bases_first : BasesBelow → ∃ Z, FreeBase Z (veblen (ω:O) 0) := fun h => h _ omega_fix omega_core
theorem fixed_rest : FixedBelow ↔ FixedRule fun i => veblen ω 0 ≤ zet (i+1) ∧ zet (i+1) < coreBound := by
  refine ⟨fun h i l => h i l.2,fun h i l => ?_⟩
  rcases lt_or_ge (zet (i+1)) (veblen ω 0) with a|a
  · exact fixed_rule_below_phi_omega i (a.trans_eq omega_level.symm)
  · exact h i ⟨a,l⟩
/-- The first open case of `FixedBelow` exists: i = φ(ω,0). -/
theorem fixed_first : veblen ω 0 ≤ zet (veblen (ω:O) 0+1) ∧ zet (veblen (ω:O) 0+1) < coreBound := by
  rw [zet_two]
  have two : (2:O) < coreBound := (by exact_mod_cast natCast_lt_omega0 2 : (2:O) < ω).trans ((left_le_veblen (ω:O) 0).trans_lt omega_core)
  exact ⟨le_self_add.trans (right_le_veblen _ _),BOPath.Notation.veblen_lt two (RoadCrossRoot.Calc.Gen.core_succ omega_core)⟩
theorem succ_rest : SuccAll ↔ SuccRule fun y => veblen ω 0 ≤ y := by
  refine ⟨fun h y _ => h y trivial,fun h y _ => ?_⟩
  rcases lt_or_ge y (veblen ω 0) with a|a
  · exact succ_rule_below_phi_omega y (a.trans_eq omega_level.symm)
  · exact h y a
/-- ζ-indices that are limits are in no case of `FixedRule`: it speaks of `ζ_(i+1)` only. -/
theorem limit_index (i : O) : ¬ Order.IsSuccLimit (i+1) := fun h => h.succ_ne i rfl

#print axioms bases
#print axioms successors
#print axioms fixed
#print axioms at_omega
#print axioms names
#print axioms many
#print axioms bases_rest
#print axioms bases_first
#print axioms fixed_rest
#print axioms fixed_first
#print axioms succ_rest
/- the walk of two calls, by evaluation and not by the kernel -/
#eval hops (stem ++ factorRows) [(7, 0), (7, 0)] == some (stem ++ phiOmegaTape)
end CheckGeminiThree
