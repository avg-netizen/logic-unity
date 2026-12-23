import LogicUnity.CrossRepo.RoadCrossRootWqoFwalk

/-!
# CROSS-ROOT: the sequences at `ε_x` for `x` below `ζ_0`, and bases for the next two intervals

`zet i` is the fixed point number `i` of `a ↦ ε_a`. `C = coreBound` is a fixed point, but not the first: `ζ_0` is below it (`zeta_rank`).

* `free_zero`, `free_one`, `free_two`: bases at `0`, `ζ_0`, `ζ_1`; so the laws of `WqoFwalk` hold for `x < ζ_0`, `ζ_0 < x < ζ_1`, `ζ_1 < x < ζ_2`. `FreeBase.close`: the closing row gives the next fixed point.
* For `x < ζ_0`: **`fs_eps_succ`**, **`fs_eps_rule`**, **`fs_eps_drop`** (one power less at the last term `ω^ω`), **`fs_eps_jump`** (one copy more at `x = t·ω`, `t = ε₀, ε_(ε₀), …`).
* **`eps_rule_iff`**: `ε_x[n] = ε_(x[n])` holds exactly outside these two exceptions, for every `n`.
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
open LogicUnity.CrossRepo.DotCrossRootGapScalar LogicUnity.CrossRepo.DotCrossRootGapLift LogicUnity.CrossRepo.DotCrossRootGapEmit
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (feedTwo feedTwo_segment zetaRows zeta_rank zeta_place towerRows tower_succ tower_rank)
open BOGainMultiplication (stub)
open Order (IsSuccLimit)
variable {U V W X P Q D B Z : Pat} {a b c d e p x y z q r : O} {n m k i j : ℕ} {u v w : CNam} {g : ℕ → O}

/-- `ζ_i`: the fixed points of `a ↦ ε_a` in order. -/
noncomputable def zet (i : O) : O := deriv εF i
theorem zet_fix (i : O) : ε_ (zet i) = zet i := deriv_fp epsilon_jump.normal i
theorem zet_mono : StrictMono zet := (isNormal_deriv εF).strictMono
theorem zet_first (h : x < zet 0) (y : O) (le : y ≤ x) : ε_ y ≠ y := fun f => by
  obtain ⟨ξ,hξ⟩ := (mem_range_deriv epsilon_jump.normal).mpr f
  exact absurd (le.trans_lt h) (not_lt.mpr (hξ ▸ zet_mono.monotone zero_le))
theorem zet_between {i : O} (h : x < zet (i+1)) (y : O) (gt : zet i < y) (le : y ≤ x) : ε_ y ≠ y := fun f => by
  obtain ⟨ξ,rfl⟩ := (mem_range_deriv epsilon_jump.normal).mpr f
  have a := zet_mono.lt_iff_lt.mp gt
  have b := zet_mono.lt_iff_lt.mp (le.trans_lt h)
  rw [← Order.succ_eq_add_one] at b
  exact absurd (Order.lt_succ_iff.mp b) (not_le.mpr a)

/-! ## The closing row -/

theorem stair_below (f : ε_ y = y) (h : z < y) : ∀ k, stair z k < y
  | 0 => h
  | k+1 => by
    have p := isPrincipal_add_omega0_opow y
    have w : (ω:O)^y = y := by conv_lhs => rw [← f,eps_pow]
                               exact f
    rw [w] at p
    rw [stair_succ]
    exact p (stair_below f h k) ((epsilon_jump.normal.strictMono (stair_below f h k)).trans_eq f)

/-- **The closed base has the next fixed point as its rank.** -/
theorem FreeBase.close (h : FreeBase Z z) (hz : z < y) (f : ε_ y = y) (nf : ∀ r, z < r → r < y → ε_ r ≠ r) : Block (closeAt Z (feedTwo (slot Z))) y := by
  have e : (⨆ m : ℕ, ε_ (stair z (2^(m+1)))) = y := by
    apply le_antisymm
    · exact Ordinal.iSup_le fun m => ((epsilon_jump.normal.strictMono (stair_below f hz _)).trans_eq f).le
    · by_contra lt
      rw [not_le] at lt
      set s : O := ⨆ m : ℕ, ε_ (stair z (2^(m+1))) with hs
      have mono : StrictMono (stair z) := strictMono_nat_of_lt_succ fun _ => stair_lt
      have up : ∀ k, stair z (k+1) ≤ s := fun k => by
        have : k+1 ≤ 2^(k+1) := (Nat.lt_two_pow_self (n:=k+1)).le
        exact ((mono.monotone this).trans (stair_le z _)).trans (Ordinal.le_iSup (fun m : ℕ => ε_ (stair z (2^(m+1)))) k)
      have zs : z < s := lt_of_lt_of_le (stair_lt (z:=z) (k:=0)) (up 0)
      obtain ⟨k,r,r0,le,q⟩ := stair_cover zs fun r a b => nf r a (b.trans_lt lt)
      have l1 : s ≤ stair z (k+1) := by rw [q,stair_succ]; exact (add_le_add_iff_left _).mpr le
      exact absurd (l1.trans_lt (stair_lt.trans_le (up (k+1)))) (lt_irrefl _)
  rw [← e]
  exact Block.close (feed_ok h.block h.len).1 (by simp [feedTwo]) fun m => h.rank (2^(m+1))

/-! ## The bases -/

/-- Hops: a prefix, then a call. -/
def hops : Pat → List (ℕ×ℕ) → Option Pat
  | P,[] => some P
  | P,(k,i)::ks => if 2 ≤ k then (rawStep (P.take k) i).bind fun Q => hops Q ks else none
theorem hops_reach : ∀ {ks : List (ℕ×ℕ)} {P Q : Pat}, Root P → hops P ks = some Q → Reaches P Q
  | [],_,_,_,h => by obtain rfl := Option.some.inj h; exact .refl _
  | (k,i)::ks,P,Q,p,h => by
    rw [hops] at h
    split at h
    next t =>
      obtain ⟨R,e,q⟩ := Option.bind_eq_some_iff.mp h
      have v := reach_pre p (List.take_prefix k P) (by rw [List.length_take]; exact le_min t p.valid.base_len)
      have w := v.trans (Reaches.call ⟨i,e⟩)
      exact w.trans (hops_reach (p.reached w) q)
    contradiction

/-- A tape reached from the tape of `C`, as a block. -/
theorem reached_block {ks : List (ℕ×ℕ)} (h : hops (stem++factorRows) ks = some (stem++X)) (l : X.all formOK = true) : ∃ b, Block X b ∧ InCone (stem++X) := by
  have w := hops_reach factor_block.root h
  have lk : Linked X := fun r m => formOK_iff.mp (List.all_eq_true.mp l r m)
  obtain ⟨y,_,ry⟩ := reach_rank w factor_block.rank
  exact ⟨y,⟨lk,factor_block.root.reached w,ry⟩,factor_cone.path w⟩

/-- **The base `ε₀`.** -/
theorem free_zero : FreeBase rootZero 0 := by
  refine ⟨rootZero_block,by decide,fun k => ?_⟩
  have e : freeB rootZero k = towerRows k := by
    have s := feedTwo_segment
    induction k with
    | zero => decide
    | succ k ih =>
      rw [freeB_succ (by decide),ih]
      exact (s.repeat_step (U:=atomRows) (by decide) (k+1)).symm
  rw [e]
  refine (factor_cone.place factor_block zeta_place).place zeta_rank ?_
  refine inplace_close (U:=atomRows) (V:=feedTwo (slot atomRows)) (Compose.tower_rank 0) (by decide) (by decide) k (.pre (sequence_mono ?_) (.refl _))
  exact (Nat.lt_two_pow_self (n:=k+1)).le

theorem stair_tower : ∀ k, stair 0 k = Compose.tower k
  | 0 => rfl
  | k+1 => by
    rw [stair_succ,stair_tower k,tower_succ]
    have l : Compose.tower k < ε_ (Compose.tower k) := by rw [←  tower_succ]; exact Compose.tower_strict (Nat.lt_succ_self k)
    conv_lhs => rw [← eps_pow (Compose.tower k)]
    rw [← eps_pow (Compose.tower k)] at l
    rw [Ordinal.add_of_omega0_opow_le l le_rfl,eps_pow]

/-- The base of rank `ζ_0`: four rows of a chain tape. -/
def baseOne : Pat := rootZero ++ [back 5 7]
/-- The base of rank `ζ_1`. -/
def baseTwo : Pat := closeAt baseOne (feedTwo (slot baseOne))

/-- The base of rank `ζ_2` (`next_rank`). -/
def nextTwo : Pat := closeAt baseTwo (feedTwo (slot baseTwo))

set_option maxRecDepth 8000 in
theorem next_walk : hops (stem++factorRows) [(7,0),(7,0),(7,1),(8,0),(8,0),(10,0),(11,0),(11,0),(11,0)] = some (stem++nextTwo) := by decide +kernel

theorem next_reached : ∃ b, Block nextTwo b ∧ InCone (stem++nextTwo) := reached_block next_walk (by decide +kernel)

/-- A prefix of a chain block is a chain block. -/
theorem prefix_cone (h : InCone (stem++(U++V))) (b : Block (U++V) x) : (∃ y, Block U y) ∧ InCone (stem++U) := by
  obtain ⟨y,k⟩ := blockOfPrefix b (List.prefix_append U V)
  exact ⟨⟨y,k⟩,h.place b (.pre (List.prefix_append ..) (.refl _))⟩

theorem baseTwo_ok : (∃ y, Block baseTwo y) ∧ InCone (stem++baseTwo) := by
  obtain ⟨b,k,c⟩ := next_reached
  have e : nextTwo = baseTwo ++ nextTwo.drop baseTwo.length := by decide +kernel
  rw [e] at k c; exact prefix_cone c k
theorem baseOne_ok : (∃ y, Block baseOne y) ∧ InCone (stem++baseOne) := by
  obtain ⟨⟨b,k⟩,c⟩ := baseTwo_ok
  have e : baseTwo = baseOne ++ baseTwo.drop baseOne.length := by decide +kernel
  rw [e] at k c; exact prefix_cone c k

theorem baseOne_rank : Block baseOne (zet 0) := by
  obtain ⟨⟨b,k⟩,_⟩ := baseOne_ok
  have r : HasRankRaw (stem++baseOne) (zet 0) := .trans (by decide) (by decide) zeta_rank.rank
  rwa [hasRankRaw_unique k.rank r] at k

theorem zet_next (i : O) : zet i < zet (i+1) := zet_mono (lt_add_one i)

/-- **The base `ζ_0`.** -/
theorem free_one : FreeBase baseOne (zet 0) := by
  obtain ⟨⟨_,k⟩,c⟩ := baseTwo_ok
  exact .of_close (by rw [zet_fix]; exact baseOne_rank) (by decide) c k

theorem baseTwo_rank : Block baseTwo (zet 1) := by
  have := free_one.close (y:=zet (0+1)) (zet_next 0) (zet_fix _) fun r a b f => zet_between (i:=(0:O)) b r a le_rfl f
  rwa [zero_add] at this

/-- **The base `ζ_1`.** -/
theorem free_two : FreeBase baseTwo (zet 1) := by
  obtain ⟨_,k,c⟩ := next_reached
  exact .of_close (by rw [zet_fix]; exact baseTwo_rank) (by decide) c k

theorem next_rank : Block nextTwo (zet 2) := by
  have := free_two.close (y:=zet (1+1)) (zet_next 1) (zet_fix _) fun r a b f => zet_between (i:=(1:O)) b r a le_rfl f
  rwa [one_add_one_eq_two] at this

/-- **`C` is not the first fixed point of ε**: `ζ_0`, `ζ_1`, `ζ_2` are below it. -/
theorem zet_core : zet 2 < coreBound := by
  obtain ⟨Q,e⟩ : ∃ Q, rawStep (stem++factorRows) 0 = some Q := Option.isSome_iff_exists.mp (by decide +kernel)
  have w : hops Q [(7,0),(7,0),(7,1),(8,0),(8,0),(10,0),(11,0),(11,0),(11,0)] = some (stem++nextTwo) := by
    have k : (rawStep (stem++factorRows) 0).bind (fun Q => hops Q [(7,0),(7,0),(7,1),(8,0),(8,0),(10,0),(11,0),(11,0),(11,0)]) = some (stem++nextTwo) := by decide +kernel
    rwa [e] at k
  have q : Reaches (stem++factorRows) Q := .call ⟨0,e⟩
  obtain ⟨z,_,rz⟩ := reach_rank q factor_block.rank
  have lt : z < coreBound := (factor_block.root.strict_iff e factor_block.rank rz).mpr (by decide +kernel)
  obtain ⟨y,l,r⟩ := reach_rank (hops_reach (factor_block.root.reached q) w) rz
  obtain rfl := hasRankRaw_unique r next_rank.rank
  exact l.trans_lt lt

/-! ## All indices below `ζ_0` -/

/-- **Successors**: `ε_(y+1)[n]` is a tower of `N+1` powers of ω with top `ε_y·2`. -/
theorem fs_eps_succ (lt : y+1 < zet 0) (eu : u.ord = ε_ (y+1)) (n : ℕ) : (CNam.fs u n).ord = tw (2^(n+1)+1) (ε_ y*2) :=
  free_zero.succ zero_le (fun r _ l => zet_first lt r l) eu n

/-- **The rule**: `ε_x[n] = ε_(x[n])` for limits `x < ζ_0` whose last term is not `ω^ω` and that are not `t·ω`, `t = ε₀, ε_(ε₀), …` -/
theorem fs_eps_rule (lt : x < zet 0) (t : LastTerm x c e) (e0 : e ≠ 0) (ne : e ≠ ω) (nj : ∀ j, x ≠ Compose.tower (j+1)*ω)
    (ew : w.ord = x) (eu : u.ord = ε_ x) (n : ℕ) : (CNam.fs u n).ord = ε_ (CNam.fs w n).ord := by
  refine free_zero.keep (.inl rfl) (pos_iff_ne_zero.mpr ?_) (fun r _ l => zet_first lt r l) t e0 ne (fun j => ?_) ew eu n
  · rintro rfl; exact (lt_of_lt_of_le (opow_pos e omega0_pos) le_add_self).ne' t.1.symm
  · rw [stair_tower,← tower_succ]; exact nj j

/-- **Exception 1**, one power less: `ε_(c+ω^ω)[n] = ε_(c+ω^(N-1))`, while `(c+ω^ω)[n] = c+ω^N`. -/
theorem fs_eps_drop (lt : x < zet 0) (t : LastTerm x c ω) (ew : w.ord = x) (eu : u.ord = ε_ x) (n : ℕ) :
    (CNam.fs u n).ord = ε_ (c+ω^((2^(n+1)-1 : ℕ) : O)) ∧ (CNam.fs w n).ord = c+ω^((2^(n+1) : ℕ) : O) := by
  refine ⟨free_zero.drop (.inl rfl) (pos_iff_ne_zero.mpr ?_) (fun r _ l => zet_first lt r l) t eu n,drop_value t ew n⟩
  rintro rfl; exact (lt_of_lt_of_le (opow_pos ω omega0_pos) le_add_self).ne' t.1.symm

/-- **Exception 2**, one copy more: `ε_(t·ω)[n] = ε_(t·(N+1))`, while `(t·ω)[n] = t·N`, for `t = ε₀, ε_(ε₀), …` -/
theorem fs_eps_jump (j : ℕ) (ew : w.ord = Compose.tower (j+1)*ω) (eu : u.ord = ε_ (Compose.tower (j+1)*ω)) (n : ℕ) :
    (CNam.fs u n).ord = ε_ (Compose.tower (j+1)*((2^(n+1)+1 : ℕ) : O)) ∧ (CNam.fs w n).ord = Compose.tower (j+1)*((2^(n+1) : ℕ) : O) := by
  have e : ε_ (stair 0 j) = Compose.tower (j+1) := by rw [stair_tower,tower_succ]
  obtain ⟨a,b⟩ := free_zero.jump j (by rw [e]; exact ew) (by rw [e]; exact eu) n
  rw [e] at a b
  refine ⟨?_,b⟩
  rw [a,stair_tower,nat_one,mul_add,mul_one]

/-- **The exact set**: for limits `0 < x < ζ_0`, `ε_x[n] = ε_(x[n])` fails for every `n` at the two exceptions, and holds for every `n` elsewhere. -/
theorem eps_rule_iff (lt : x < zet 0) (t : LastTerm x c e) (e0 : e ≠ 0) (ew : w.ord = x) (eu : u.ord = ε_ x) (n : ℕ) :
    (CNam.fs u n).ord = ε_ (CNam.fs w n).ord ↔ e ≠ ω ∧ ∀ j, x ≠ Compose.tower (j+1)*ω := by
  have inj := epsilon_jump.normal.strictMono.injective
  constructor
  · intro h
    refine ⟨?_,fun j q => ?_⟩
    · rintro rfl
      obtain ⟨a,b⟩ := fs_eps_drop lt t ew eu n
      rw [a,b] at h
      have := (opow_right_inj one_lt_omega0).mp ((add_right_inj c).mp (inj h))
      have := Nat.cast_injective this
      have := Nat.two_pow_pos (n+1)
      omega
    · subst q
      obtain ⟨a,b⟩ := fs_eps_jump j ew eu n
      rw [a,b] at h
      have p : (0:O) < Compose.tower (j+1) := by rw [tower_succ]; exact epsilon_pos _
      have := Nat.cast_injective (mul_left_cancel₀ p.ne' (inj h))
      omega
  · exact fun ⟨a,b⟩ => fs_eps_rule lt t e0 a b ew eu n

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.FreeBase.close
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.free_zero
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.free_one
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.free_two
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.fs_eps_succ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.fs_eps_rule
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.fs_eps_drop
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.fs_eps_jump
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.eps_rule_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.zet_core
