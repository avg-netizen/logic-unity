import LogicUnity.CrossRepo.RoadCrossRootWqoFex
import LogicUnity.CrossRepo.RoadCrossRootWqoEex
/-!
# CROSS-ROOT: open points on the sequences at epsilon numbers

Continues `RoadCrossRootMainOpen` for `u[n] = CNam.fs u n` (see there for the word **OPEN**). `N = 2^(n+1)`, `ζ_i = zet i` the fixed points of `a ↦ ε_a`, `C = coreBound`.

* OPEN: `SuccAll`, `BasesBelow`, `FixedBelow`. Below φ(ω,0) all three hold: `succ_rule_below_phi_omega`, `bases_below_phi_omega`, `fixed_rule_below_phi_omega` in `GeminiCrossRootFreeBaseVeblen`, by Gemini, second reader N:check-gemini-3; what is open is from φ(ω,0) on. `BasesBelow.succ`: bases below C give the rule at successors below C.
* **`fs_zeta`**, **`fs_fixed_three`**: the sequences at the first three fixed points of `a ↦ ε_a`.
* **`core_entries`**: every entry of the sequence at C lies from `ζ_2` on and below C and is no rank of `OrdW`. A formula for the entries is not known; "a formula" has no exact form here, so there is no definition for it.
* **`no_base_core`**: a base in the sense of `FreeBase` does not exist at C, so bases can only be asked for below C.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Open
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder RawLiteralReach
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Calc.Gen
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (feedTwo)
open Order (IsSuccLimit)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
variable {P Q Z : Pat} {x y z : O} {n m k : ℕ} {u v w : CNam}

/-- The rule at successors for the indices of `K`: `ε_(y+1)[n]` is a tower of `2^(n+1)+1` powers of ω with top `ε_y·2`. -/
def SuccRule (K : O → Prop) : Prop := ∀ y, K y → ∀ (u : CNam) (n : ℕ), u.ord = ε_ (y+1) → (CNam.fs u n).ord = tw (2^(n+1)+1) (ε_ y*2)
/-- **OPEN**: it holds at every index. Known below φ(ω,0), see the head. -/
def SuccAll : Prop := SuccRule fun _ => True
/-- **OPEN: a base at every fixed point of `a ↦ ε_a` below C.** Known below φ(ω,0), see the head. -/
def BasesBelow : Prop := ∀ z : O, ε_ z = z → z < coreBound → ∃ Z, FreeBase Z z

/-- **Known**: bases at the first two fixed points. -/
theorem bases_known : (∃ Z, FreeBase Z (zet 0)) ∧ ∃ Z, FreeBase Z (zet 1) := ⟨⟨_,free_one⟩,_,free_two⟩
/-- **Known**: the rule below the first fixed point. -/
theorem succ_low : SuccRule fun y => y+1 < zet 0 := fun _ h _ n e => fs_eps_succ h e n
/-- **Known**: the rule above the fixed points `z_m` (`z_0 = C`), up to the next fixed point. -/
theorem succ_up : SuccRule fun y => ∃ m k x, x < ε_ (upI m k) ∧ y = upI m k+x := fun _ ⟨m,k,_,l,e⟩ _ n h => by
  subst e; exact fs_eps_up_succ m k l h n

/-- The greatest fixed point up to `y`, or 0. -/
theorem last_fixed (y : O) : ∃ z, (z = 0 ∨ ε_ z = z) ∧ z ≤ y ∧ ∀ r, z < r → r ≤ y → ε_ r ≠ r := by
  by_cases h : y < zet 0
  · exact ⟨0,.inl rfl,zero_le,fun r _ l => zet_first h r l⟩
  rw [not_lt] at h
  obtain ⟨i,a,b⟩ : ∃ i, zet i ≤ y ∧ y < zet (i+1) := by
    have nz : Order.IsNormal zet := isNormal_deriv εF
    have ne : {j | y < zet j}.Nonempty := ⟨y+1,(lt_add_one y).trans_le nz.strictMono.le_apply⟩
    have hj := csInf_mem ne
    set j := sInf {j | y < zet j} with ej
    have below : ∀ i < j, zet i ≤ y := fun i l => not_lt.mp fun c => absurd (csInf_le' (s:={j | y < zet j}) c) (not_le.mpr (ej ▸ l))
    rcases Ordinal.zero_or_succ_or_isSuccLimit j with e|⟨i,e⟩|l
    · rw [e] at hj; exact absurd h (not_le.mpr hj)
    · exact ⟨i,below i (by rw [← e]; exact Order.lt_succ i),by rw [← e] at hj; exact hj⟩
    · exact absurd ((nz.le_iff_forall_le l).mpr below) (not_le.mpr hj)
  exact ⟨zet i,.inr (zet_fix i),a,fun r g l => zet_between b r g l⟩

/-- **A base at every fixed point below C gives the rule at every index below C.** -/
theorem BasesBelow.succ (h : BasesBelow) : SuccRule fun y => y < coreBound := fun y l u n e => by
  obtain ⟨z,zz,le,nf⟩ := last_fixed y
  obtain ⟨Z,b⟩ : ∃ Z, FreeBase Z z := zz.elim (fun e => e ▸ ⟨_,free_zero⟩) fun f => h z f (le.trans_lt l)
  refine b.succ le (fun r g t f => ?_) e n
  rcases t.lt_or_eq with t|t
  · exact nf r g (Order.lt_add_one_iff.mp t) f
  · have : IsSuccLimit r := by rw [← f,← eps_pow]; exact isSuccLimit_opow_left isSuccLimit_omega0 (epsilon_pos r).ne'
    exact this.succ_ne y (by rw [t]; rfl)

/-- **At C there is no such base**: above C the last term `ω^ω` keeps its power (`fs_eps_up`), over a base it loses one (`FreeBase.drop`). So `BasesBelow` cannot be asked for all fixed points below H. -/
theorem no_base_core : ¬ ∃ Z, FreeBase Z coreBound := by
  rintro ⟨Z,b⟩
  have hC : ε_ (coreBound:O) = coreBound := core_epsilon
  have c0 : ε_ (0:O) < coreBound := ((epsilon_jump.normal.strictMono (epsilon_pos 0)).trans gap_nonempty)
  have hw : (ω:O)^(ω:O) < coreBound := om_low.trans c0
  have hx : (coreBound:O)+ω^(ω:O) < ε_ (coreBound+1) := by
    have p : (coreBound:O) < ε_ (coreBound+1) := by
      conv_lhs => rw [← hC]
      exact epsilon_jump.normal.strictMono (lt_add_one _)
    exact BOPath.Calibration.eps_add (eps_pow _) p (hw.trans p)
  have nf : ∀ r, coreBound < r → r ≤ coreBound+(ω:O)^(ω:O) → ε_ r ≠ r := fun r g l f => by
    have : ε_ (coreBound+1) ≤ ε_ r := epsilon_jump.normal.strictMono.monotone (Order.add_one_le_of_lt g)
    exact absurd (hx.trans_le this) (not_lt.mpr (f.trans_le l))
  have t : LastPow (coreBound+(ω:O)^(ω:O)) coreBound ω := ⟨rfl,by
    have : (coreBound:O) = ω^(coreBound:O) := by conv_lhs => rw [← hC,← eps_pow,hC]
    rw [this]; exact opow_dvd_opow _ ((omega0_lt_epsilon 0).trans c0).le⟩
  have up0 : upI 0 0 = coreBound := rfl
  have H0 : (coreBound:O) < height εF := Wide.rankW_height Wide.rankW_clo.seed
  obtain ⟨w,ew⟩ := CNam.ord_onto (x:=(ω:O)^(ω:O)) (hw.trans H0)
  have H1 : (coreBound:O)+ω^(ω:O) < height εF := lt_of_lt_of_le hx (by
    have q := Wide.height_index H0
    have l : (coreBound:O)+1 < height εF := by
      rw [← Compose.height_eps epsilon_jump]
      rw [← Compose.height_eps epsilon_jump] at H0
      exact isPrincipal_add_omega0_opow _ H0 (one_lt_omega0.trans (((omega0_lt_epsilon 0).trans c0).trans H0))
    exact (Wide.height_index l).le)
  obtain ⟨u,eu⟩ := CNam.ord_onto (x:=ε_ (coreBound+(ω:O)^(ω:O))) (Wide.height_index H1)
  have a := b.drop (.inr hC) (lt_add_of_pos_right _ (opow_pos _ omega0_pos)) nf t eu 0
  have c := fs_eps_up 0 0 (w:=w) (u:=u) (by rw [ew]; exact isSuccLimit_opow one_lt_omega0 isSuccLimit_omega0) (by rw [ew,up0,hC]; exact hw) (by rw [ew,up0]; exact eu) 0
  have d : (CNam.fs w 0).ord = ω^((2:ℕ):O) := by
    rw [CNam.fs_pow_lim (omega0_lt_epsilon 0) isSuccLimit_omega0 ew 0]
    have := S0_one 0
    rw [opow_one] at this
    rw [this]; norm_num
  rw [d,up0] at c
  have q := epsilon_jump.normal.strictMono.injective (a.symm.trans c)
  have q := (opow_right_inj one_lt_omega0).mp (add_left_cancel q)
  exact absurd (Nat.cast_injective q) (by decide)

/-! ## Fixed points -/

/-- **The sequence at a fixed point `y` that follows a base**: `y[n] = ε_(i_N)`, `N = 2^(n+1)`, with `i_0 = z`, `i_(k+1) = i_k+ε_(i_k)` (`stair`), if a chain cone holds the closed base. -/
theorem fs_next (h : FreeBase Z z) (hz : z < y) (f : ε_ y = y) (nf : ∀ r, z < r → r < y → ε_ r ≠ r) (c : InCone (stem++closeAt Z (feedTwo (slot Z)))) (e : u.ord = y) (n : ℕ) :
    (CNam.fs u n).ord = ε_ (stair z (2^(n+1))) := by
  have l : Later (closeAt Z (feedTwo (slot Z))) (fun n => ε_ (stair z (2^(n+1)))) := closed_calls (feed_ok h.block h.len).1 h.len (by simp [feedTwo]) fun m => h.rank (2^(m+1))
  exact (Call.callAt ⟨_,l,rfl⟩).name c (e ▸ (h.close hz f nf).rank)

/-- `ζ_0[n]` has `N` letters ε over 0. It does not fit `fs_next` with the base `rootZero`: that closed tape has the rank `ζ_0` too, but one letter more in its calls, so it is in no chain cone (`closed_out`). -/
theorem fs_zeta (e : u.ord = zet 0) (n : ℕ) : (CNam.fs u n).ord = Compose.tower (2^(n+1)) := by
  have l : Later (closeAt Calc.atomRows (feedTwo (slot Calc.atomRows))) (fun n => Compose.tower (2^(n+1))) :=
    closed_calls (U:=Calc.atomRows) (V:=feedTwo (slot Calc.atomRows)) (Compose.tower_rank 0) (by decide) (by decide) fun m => by
      have x := Compose.tower_rank (2^(m+1)-1)
      rw [← Compose.tower_succ,Nat.sub_add_cancel Nat.one_le_two_pow] at x
      simpa [Compose.towerRows,Nat.sub_add_cancel (Nat.one_le_two_pow)] using x
  exact (Call.callAt ⟨_,l,rfl⟩).name (factor_cone.place factor_block Compose.zeta_place) (by rw [e]; exact Compose.zeta_rank.rank)

/-- **Known: the sequences at the first three fixed points**: `ζ_0[n]` is `tower N`, with `N` letters ε over 0, and `ζ_(i+1)[n] = ε_(i_N)` with `i_0 = ζ_i`. -/
theorem fs_fixed_three (n : ℕ) : (∀ u : CNam, u.ord = zet 0 → (CNam.fs u n).ord = Compose.tower (2^(n+1))) ∧
    (∀ u : CNam, u.ord = zet 1 → (CNam.fs u n).ord = ε_ (stair (zet 0) (2^(n+1)))) ∧ ∀ u : CNam, u.ord = zet 2 → (CNam.fs u n).ord = ε_ (stair (zet 1) (2^(n+1))) := by
  refine ⟨fun u e => ?_,fun u e => ?_,fun u e => ?_⟩
  · exact fs_zeta e n
  · refine fs_next free_one (zet_mono zero_lt_one) (zet_fix 1) (fun r a b => ?_) baseTwo_ok.2 e n
    rw [← zero_add (1:O)] at b; exact zet_between b r a le_rfl
  · obtain ⟨_,_,c⟩ := next_reached
    refine fs_next free_two (zet_mono one_lt_two) (zet_fix 2) (fun r a b => ?_) c e n
    rw [← one_add_one_eq_two] at b; exact zet_between b r a le_rfl

/-- The other tape of rank `ζ_0`, closed over `rootZero`, is in no chain cone. -/
theorem closed_out : ¬ InCone (stem++closeAt Calc.rootZero (feedTwo (slot Calc.rootZero))) := fun c => by
  obtain ⟨u,e⟩ := CNam.ord_onto (x:=zet 0) (((zet_mono zero_lt_two).trans zet_core).trans (Wide.rankW_height Wide.rankW_clo.seed))
  have a := fs_next free_zero ((epsilon_pos _).trans_eq (zet_fix 0)) (zet_fix 0) (fun r _ l => zet_first l r le_rfl) c e 0
  rw [fs_zeta e 0,stair_tower,← Compose.tower_succ] at a
  exact absurd (Compose.tower_strict.injective a) (by decide)

/-- The same rule for the fixed points `ζ_(i+1)` with `K i`. -/
def FixedRule (K : O → Prop) : Prop := ∀ i, K i → ∀ (u : CNam) (n : ℕ), u.ord = zet (i+1) → (CNam.fs u n).ord = ε_ (stair (zet i) (2^(n+1)))
/-- **OPEN**: it holds at all fixed points `ζ_(i+1)` below C. Known below φ(ω,0), see the head. -/
def FixedBelow : Prop := FixedRule fun i => zet (i+1) < coreBound
theorem fixed_known : FixedRule fun i => i = 0 ∨ i = 1 := by
  rintro _ (rfl|rfl) u n e
  · rw [zero_add] at e; exact (fs_fixed_three n).2.1 u e
  · rw [one_add_one_eq_two] at e; exact (fs_fixed_three n).2.2 u e

/-- **What is known at C**: every entry lies from `ζ_2` on and below C, and is no rank of `OrdW`. (`seed_out` said this from some number on.) -/
theorem core_entries (e : u.ord = coreBound) (n : ℕ) : zet 2 ≤ (CNam.fs u n).ord ∧ (CNam.fs u n).ord < coreBound ∧ ¬ Wide.RankW (CNam.fs u n).ord := by
  obtain ⟨Q,q⟩ : ∃ Q, rawStep (stem++factorRows) 0 = some Q := Option.isSome_iff_exists.mp (by decide +kernel)
  have r : HasRankRaw (stem++factorRows) u.ord := e ▸ factor_block.rank
  have rQ := CNam.fs_any factor_cone (by decide +kernel) r q
  have w : hops Q [(7,0),(7,0),(7,1),(8,0),(8,0),(10,0),(11,0),(11,0),(11,0)] = some (stem++nextTwo) := by
    have k : (rawStep (stem++factorRows) 0).bind (fun Q => hops Q [(7,0),(7,0),(7,1),(8,0),(8,0),(10,0),(11,0),(11,0),(11,0)]) = some (stem++nextTwo) := by decide +kernel
    rwa [q] at k
  obtain ⟨y,l,s⟩ := Calc.reach_rank (hops_reach (factor_block.root.reached (.call ⟨0,q⟩)) w) rQ
  obtain rfl := hasRankRaw_unique s next_rank.rank
  have k : u.kindC = .limit := (u.kindC_spec _).mpr (by rw [e,← core_epsilon,← eps_pow]; exact isSuccLimit_opow_left isSuccLimit_omega0 (epsilon_pos _).ne')
  have a : zet 2 ≤ (CNam.fs u n).ord := l.trans (CNam.le_ord.mp (CNam.fs_mono u (Nat.zero_le n)))
  have b : (CNam.fs u n).ord < coreBound := e ▸ CNam.lt_ord.mp (CNam.fs_lt (CNam.limit_iff.mp k).1 n)
  refine ⟨a,b,fun r => absurd (gap_core r b) (not_lt.mpr (le_trans ?_ a))⟩
  exact (below_zet le_rfl).le.trans (zet_mono.monotone zero_le)
end LogicUnity.CrossRepo.RoadCrossRoot.Open
