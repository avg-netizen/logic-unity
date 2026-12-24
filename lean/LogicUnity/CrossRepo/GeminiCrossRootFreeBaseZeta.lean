import LogicUnity.CrossRepo.RoadCrossRootWqoOpen

/-!
# CROSS-ROOT: `FreeBase` tower, `FixedRule`, `SuccRule`, and limit sequences up to `ζ_(ω^ω)`

Advances the open targets `BasesBelow`, `FixedBelow`, `SuccAll`, and the lower bound
in `core_entries` from `RoadCrossRootWqoOpen.lean`:

* Defines the iterated closing segments `stepIter d` (`d : ℕ`), where `stepIter 0 j` is
  `feedTwo j ++ [nodeRow j (j+2)]` and `stepIter (d+1) j = stepIter d j ++ [nodeRow j (j+d+3)]`.
* Proves by induction on `d` (`zeta_tower`) that any chain-cone block of the form
  `closeAt U (stepIter d (slot U))` over a block `U` of rank `ζ_α` has rank `ζ_(α + ω^(d+1))`,
  provides a `FreeBase` at `ζ_(α + γ)` and `FixedRule` at `α + γ` for every `γ < ω^(d+1)`,
  and determines the fundamental sequence at `ζ_(α + ω^(d+1))` as `ζ_(α + ω^d · 2^(n+1))`.
* Exhibits the 7-hop witness `zetaOmegaOmega = closeAt (baseOne ++ feedTwo 8) [nodeRow 8 10]`
  reached from `stem ++ factorRows`, showing:
  - `bases_below_zet_ww`: every fixed point `z < ζ_(ω^ω)` of `ε` has a `FreeBase`;
  - `fixed_rule_below_ww`: `FixedRule` holds for all `i < ω^ω`;
  - `succ_rule_below_zet_ww`: `SuccRule` holds for all `y < ζ_(ω^ω)`;
  - `fs_zet_omega` and `fs_zet_ww`: exact fundamental sequences at `ζ_ω` (`ζ_(2^(n+1))`)
    and `ζ_(ω^ω)` (`ζ_(ω^(2^(n+1)-1))`);
  - `zet_ww_lt_coreBound` and `core_entries_ww`: `ζ_(ω^ω) < coreBound` and
    `ζ_(ω^ω) ≤ (CNam.fs u n).ord` at `u.ord = coreBound`.
-/
namespace LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal IsSuccLimit)
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Open
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (feedTwo feedTwo_segment)
open BOGainMultiplication (stub)
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-! ## Iterated closing segments -/

/-- One closing step over `feedTwo`: `[stub j, back j (j+1), nodeRow j (j+2)]`. -/
def stepZeta (j : ℕ) : Pat := [stub j, back j (j + 1), nodeRow j (j + 2)]

/-- `d`-fold iterated closing segment: `stepZeta j` followed by `d` closing nodes
`nodeRow j (j+3), …, nodeRow j (j+d+2)`. -/
def stepIter : ℕ → ℕ → Pat
  | 0, j => stepZeta j
  | d + 1, j => stepIter d j ++ [nodeRow j (j + d + 3)]

theorem stepIter_length : ∀ (d j : ℕ), (stepIter d j).length = d + 3
  | 0, _ => rfl
  | d + 1, j => by simp [stepIter, stepIter_length d j]

theorem stepIter_pos (d j : ℕ) : 0 < (stepIter d j).length := by
  rw [stepIter_length]; omega

theorem stepZeta_segment : Segment stepZeta := by
  refine ⟨fun j _ => ⟨[back j (j + 1), nodeRow j (j + 2)], rfl⟩, ?_⟩
  intro j g c e l d
  have hj0 : j ≠ 0 := by omega
  simp [stepZeta, stub, back, nodeRow, hj0, liftAt, mapRow, sh,
    show 0 < c by omega, show 1 < c by omega, show 2 < c by omega,
    show 3 < c by omega, show 4 < c by omega,
    show ¬j < c by omega, show ¬j + 1 < c by omega,
    show ¬j + 2 < c by omega, show ¬j + 3 < c by omega]
  omega

theorem stepIter_segment : ∀ d : ℕ, Segment (stepIter d)
  | 0 => stepZeta_segment
  | d + 1 => by
    have ih := stepIter_segment d
    refine ⟨fun j g => ?_, ?_⟩
    · obtain ⟨R, hR⟩ := ih.head j g
      exact ⟨R ++ [nodeRow j (j + d + 3)], by simp [stepIter, hR]⟩
    · intro j g c e l m
      have hj0 : j ≠ 0 := by omega
      have hlift : liftAt c m (stepIter d j ++ [nodeRow j (j + d + 3)]) =
          liftAt c m (stepIter d j) ++ liftAt c m [nodeRow j (j + d + 3)] := by
        simp [liftAt]
      rw [stepIter, stepIter, hlift, ih.shift j g c e l m]
      congr 1
      simp [nodeRow, hj0, liftAt, mapRow, sh,
        show 0 < c by omega, show 1 < c by omega, show 2 < c by omega,
        show ¬j < c by omega, show ¬j + d + 3 < c by omega, show ¬j + d + 3 + 1 < c by omega]
      omega

theorem closeAt_feedTwo_eq (U : Pat) :
    closeAt U (feedTwo (slot U)) = U ++ stepIter 0 (slot U) := by
  have hs : slot (U ++ feedTwo (slot U)) = slot U + 2 := by
    rw [slot_add]; rfl
  rw [closeAt, hs]
  simp [feedTwo, stepIter, stepZeta, List.append_assoc]

theorem closeAt_stepIter_eq (U : Pat) (d : ℕ) :
    closeAt U (stepIter d (slot U)) = U ++ stepIter (d + 1) (slot U) := by
  have hs : slot (U ++ stepIter d (slot U)) = slot U + d + 3 := by
    rw [slot_add, stepIter_length]; omega
  rw [closeAt, hs]
  simp [stepIter, List.append_assoc]

/-! ## `Block` and `Linked` transfer along `InPlace` and `Product.sequence` -/

theorem linked_sequence {U V : Pat} (hU : Linked U) (hV : Linked V) (lU : 0 < U.length) (k : ℕ) :
    Linked (Product.sequence U V k) := by
  have h3 : 3 ≤ slot U := by have := slot_gt lU; omega
  induction k with
  | zero => rwa [sequence_zero]
  | succ k ih =>
    rw [sequence_step]
    exact Linked.cat.mpr ⟨ih, hV.lift h3 _⟩

theorem block_of_inplace {V W : Pat} {b : O} (h : Block V b) (d : InPlace V W) (lW : Linked W) :
    ∃ y, Block W y := by
  have r := d.reaches h
  obtain ⟨y, _, hy⟩ := reach_rank r h.rank
  exact ⟨y, lW, h.root.reached r, hy⟩

theorem close_sequence_ok {U V : Pat} {a b : O}
    (hUV : Block (U ++ V) a) (lU : 0 < U.length) (lV : 0 < V.length)
    (hC : Block (closeAt U V) b) (cC : InCone (stem ++ closeAt U V)) (k : ℕ) :
    (∃ y, Block (Product.sequence U V k) y) ∧ InCone (stem ++ Product.sequence U V k) := by
  have hk : k ≤ 2 ^ (k + 1) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
  have ip : InPlace (closeAt U V) (Product.sequence U V k) :=
    inplace_close hUV lV lU k (.pre (sequence_mono hk) (.refl _))
  have ⟨hU, hV⟩ := Linked.cat.mp hUV.linked
  exact ⟨block_of_inplace hC ip (linked_sequence hU hV lU k), cC.place hC ip⟩

/-! ## Ordinal helpers -/

private theorem iSup_two_pow_nat : (⨆ m : ℕ, ((2 ^ (m + 1) : ℕ) : O)) = ω := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun m => (Ordinal.natCast_lt_omega0 _).le
  · rw [← Ordinal.iSup_natCast]
    exact Ordinal.iSup_le fun n =>
      (Nat.cast_le.mpr (Nat.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)))).trans
        (Ordinal.le_iSup (fun m : ℕ => ((2 ^ (m + 1) : ℕ) : O)) n)

private theorem iSup_zet_add_pow (α : O) (d : ℕ) :
    (⨆ m : ℕ, zet (α + (ω : O) ^ (d : O) * ((2 ^ (m + 1) : ℕ) : O))) =
      zet (α + (ω : O) ^ ((d + 1 : ℕ) : O)) := by
  have nz : IsNormal zet := isNormal_deriv εF
  rw [← nz.map_iSup bddAbove_of_small]
  congr 1
  have h1 : (⨆ m : ℕ, (α + (ω : O) ^ (d : O) * ((2 ^ (m + 1) : ℕ) : O))) =
      α + ⨆ m : ℕ, ((ω : O) ^ (d : O) * ((2 ^ (m + 1) : ℕ) : O)) :=
    (Ordinal.isNormal_add_right α).map_iSup bddAbove_of_small |>.symm
  rw [h1]
  congr 1
  have h2 : (⨆ m : ℕ, ((ω : O) ^ (d : O) * ((2 ^ (m + 1) : ℕ) : O))) =
      (ω : O) ^ (d : O) * (⨆ m : ℕ, ((2 ^ (m + 1) : ℕ) : O)) :=
    (Ordinal.isNormal_mul_right (opow_pos (d : O) omega0_pos)).map_iSup bddAbove_of_small |>.symm
  rw [h2, iSup_two_pow_nat, Nat.cast_succ, opow_add_one]

private theorem lt_omega_pow_succ {d : ℕ} {γ : O} (hγ : γ < (ω : O) ^ ((d + 1 : ℕ) : O)) :
    ∃ (k : ℕ) (δ : O), δ < (ω : O) ^ (d : O) ∧ γ = (ω : O) ^ (d : O) * (k : O) + δ := by
  have hp : (0 : O) < (ω : O) ^ (d : O) := opow_pos (d : O) omega0_pos
  have hq : γ / (ω : O) ^ (d : O) < ω := by
    rw [← Ordinal.lt_mul_iff_div_lt hp.ne', ← opow_add_one, ← Nat.cast_succ]
    exact hγ
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hq
  refine ⟨k, γ % (ω : O) ^ (d : O), Ordinal.mod_lt γ hp.ne', ?_⟩
  rw [← hk, Ordinal.div_add_mod]

/-! ## Inductive `FreeBase` tower over `stepIter d` -/

/-- **Inductive tower theorem**: if `closeAt U (stepIter d (slot U))` is a chain-cone block
over a block `U` of rank `ζ_α`, then:
1. its rank is `ζ_(α + ω^(d+1))`;
2. every `ζ_(α + γ)` with `γ < ω^(d+1)` has a `FreeBase`;
3. `FixedRule` holds at every `α + γ` with `γ < ω^(d+1)`;
4. the fundamental sequence at `ζ_(α + ω^(d+1))` is `ζ_(α + ω^d · 2^(n+1))`. -/
theorem zeta_tower : ∀ (d : ℕ) (U : Pat) (α r : O),
    Block U (zet α) → 0 < U.length →
    Block (closeAt U (stepIter d (slot U))) r →
    InCone (stem ++ closeAt U (stepIter d (slot U))) →
    Block (closeAt U (stepIter d (slot U))) (zet (α + (ω : O) ^ ((d + 1 : ℕ) : O))) ∧
    (∀ γ < (ω : O) ^ ((d + 1 : ℕ) : O), ∃ Z, FreeBase Z (zet (α + γ))) ∧
    (∀ γ < (ω : O) ^ ((d + 1 : ℕ) : O), ∀ (u : CNam) (n : ℕ),
      u.ord = zet (α + γ + 1) → (CNam.fs u n).ord = ε_ (stair (zet (α + γ)) (2 ^ (n + 1)))) ∧
    (∀ (u : CNam) (n : ℕ), u.ord = zet (α + (ω : O) ^ ((d + 1 : ℕ) : O)) →
      (CNam.fs u n).ord = zet (α + (ω : O) ^ (d : O) * ((2 ^ (n + 1) : ℕ) : O)))
  | 0 => fun U α r hU lU hC cC => by
    have hpre : U ++ stepIter 0 (slot U) <+: closeAt U (stepIter 0 (slot U)) := by
      simp [closeAt, List.prefix_append]
    obtain ⟨V, hV⟩ := hpre
    have ⟨⟨b1, hb1⟩, c1⟩ := prefix_cone (hV ▸ cC) (hV ▸ hC)
    have hU_free : FreeBase U (zet α) := by
      rw [← closeAt_feedTwo_eq] at hb1 c1
      exact .of_close (by rw [zet_fix]; exact hU) lU c1 hb1
    have hUV : Block (U ++ stepIter 0 (slot U)) (zet (α + 1)) := by
      rw [← closeAt_feedTwo_eq]
      exact hU_free.close (zet_next α) (zet_fix _) fun x a b f => zet_between b x a le_rfl f
    set S : ℕ → Pat := Product.sequence U (stepIter 0 (slot U))
    have hS_len : ∀ k, 0 < (S k).length := fun k => by
      simp only [S, Product.sequence, List.length_append]
      exact Nat.add_pos_left lU _
    have hS_succ : ∀ k, S (k + 1) = closeAt (S k) (feedTwo (slot (S k))) := fun k => by
      rw [show S (k + 1) = S k ++ stepIter 0 (slot (S k)) from
        (stepIter_segment 0).repeat_step lU k, closeAt_feedTwo_eq]
    have hS_ok : ∀ k, (∃ y, Block (S k) y) ∧ InCone (stem ++ S k) := fun k =>
      close_sequence_ok hUV lU (stepIter_pos 0 (slot U)) hC cC k
    have hS_rank : ∀ k : ℕ, Block (S k) (zet (α + (k : O))) ∧ FreeBase (S k) (zet (α + (k : O))) := by
      intro k
      induction k with
      | zero =>
        have h0 : Block (S 0) (zet (α + (0 : ℕ))) := by
          simpa [S, sequence_zero] using hU
        obtain ⟨⟨_, hb⟩, hc⟩ := hS_ok 1
        rw [hS_succ 0] at hb hc
        exact ⟨h0, .of_close (by rw [zet_fix]; exact h0) (hS_len 0) hc hb⟩
      | succ k ih =>
        have hk : Block (S (k + 1)) (zet (α + ((k + 1 : ℕ) : O))) := by
          rw [hS_succ k, Nat.cast_succ, ← add_assoc]
          exact ih.2.close (zet_next _) (zet_fix _) fun x a b f => zet_between b x a le_rfl f
        obtain ⟨⟨_, hb⟩, hc⟩ := hS_ok (k + 2)
        rw [hS_succ (k + 1)] at hb hc
        exact ⟨hk, .of_close (by rw [zet_fix]; exact hk) (hS_len (k + 1)) hc hb⟩
    have hclose : Block (closeAt U (stepIter 0 (slot U))) (zet (α + (ω : O) ^ ((0 + 1 : ℕ) : O))) := by
      rw [← iSup_zet_add_pow α 0]
      refine Block.close hUV (stepIter_pos 0 (slot U)) fun m => ?_
      simpa [S] using (hS_rank (2 ^ (m + 1))).1
    have hfs : ∀ (u : CNam) (n : ℕ), u.ord = zet (α + (ω : O) ^ ((0 + 1 : ℕ) : O)) →
        (CNam.fs u n).ord = zet (α + (ω : O) ^ ((0 : ℕ) : O) * ((2 ^ (n + 1) : ℕ) : O)) := by
      intro u n eu
      have l : Later (closeAt U (stepIter 0 (slot U)))
          (fun m => zet (α + (ω : O) ^ ((0 : ℕ) : O) * ((2 ^ (m + 1) : ℕ) : O))) :=
        closed_calls hUV lU (stepIter_pos 0 (slot U)) fun m => by
          simpa [S] using (hS_rank (2 ^ (m + 1))).1
      exact (Call.callAt ⟨_, l, rfl⟩).name cC (eu ▸ hclose.rank)
    refine ⟨hclose, ?_, ?_, hfs⟩
    · intro γ hγ
      rw [show ((0 + 1 : ℕ) : O) = 1 by simp, opow_one] at hγ
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hγ
      exact ⟨S k, (hS_rank k).2⟩
    · intro γ hγ u n eu
      rw [show ((0 + 1 : ℕ) : O) = 1 by simp, opow_one] at hγ
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hγ
      obtain ⟨_, hc⟩ := hS_ok (k + 1)
      rw [hS_succ k] at hc
      exact fs_next (hS_rank k).2 (zet_next _) (zet_fix _)
        (fun x a b f => zet_between b x a le_rfl f) hc eu n
  | d + 1 => fun U α r hU lU hC cC => by
    have hpre : U ++ stepIter (d + 1) (slot U) <+: closeAt U (stepIter (d + 1) (slot U)) := by
      simp [closeAt, List.prefix_append]
    obtain ⟨V, hV⟩ := hpre
    have ⟨⟨b1, hb1⟩, c1⟩ := prefix_cone (hV ▸ cC) (hV ▸ hC)
    rw [← closeAt_stepIter_eq U d] at hb1 c1
    have hUV : Block (U ++ stepIter (d + 1) (slot U)) (zet (α + (ω : O) ^ ((d + 1 : ℕ) : O))) := by
      rw [← closeAt_stepIter_eq U d]
      exact (zeta_tower d U α b1 hU lU hb1 c1).1
    set S : ℕ → Pat := Product.sequence U (stepIter (d + 1) (slot U))
    have hS_len : ∀ k, 0 < (S k).length := fun k => by
      simp only [S, Product.sequence, List.length_append]
      exact Nat.add_pos_left lU _
    have hS_succ : ∀ k, S (k + 1) = closeAt (S k) (stepIter d (slot (S k))) := fun k => by
      rw [show S (k + 1) = S k ++ stepIter (d + 1) (slot (S k)) from
        (stepIter_segment (d + 1)).repeat_step lU k, closeAt_stepIter_eq]
    have hS_ok : ∀ k, (∃ y, Block (S k) y) ∧ InCone (stem ++ S k) := fun k =>
      close_sequence_ok hUV lU (stepIter_pos (d + 1) (slot U)) hC cC k
    have hS_rank : ∀ k : ℕ, Block (S k) (zet (α + (ω : O) ^ ((d + 1 : ℕ) : O) * (k : O))) := by
      intro k
      induction k with
      | zero => simpa [S, sequence_zero] using hU
      | succ k ih =>
        obtain ⟨⟨b', hb'⟩, hc'⟩ := hS_ok (k + 1)
        rw [hS_succ k] at hb' hc' ⊢
        have step := (zeta_tower d (S k) (α + (ω : O) ^ ((d + 1 : ℕ) : O) * (k : O)) b'
          ih (hS_len k) hb' hc').1
        have heq : α + (ω : O) ^ ((d + 1 : ℕ) : O) * (k : O) + (ω : O) ^ ((d + 1 : ℕ) : O) =
            α + (ω : O) ^ ((d + 1 : ℕ) : O) * ((k + 1 : ℕ) : O) := by
          rw [add_assoc, ← mul_add_one, ← Nat.cast_succ]
        rwa [heq] at step
    have hclose : Block (closeAt U (stepIter (d + 1) (slot U)))
        (zet (α + (ω : O) ^ ((d + 1 + 1 : ℕ) : O))) := by
      rw [← iSup_zet_add_pow α (d + 1)]
      exact Block.close hUV (stepIter_pos (d + 1) (slot U)) fun m => hS_rank (2 ^ (m + 1))
    have hfs : ∀ (u : CNam) (n : ℕ), u.ord = zet (α + (ω : O) ^ ((d + 1 + 1 : ℕ) : O)) →
        (CNam.fs u n).ord = zet (α + (ω : O) ^ ((d + 1 : ℕ) : O) * ((2 ^ (n + 1) : ℕ) : O)) := by
      intro u n eu
      have l : Later (closeAt U (stepIter (d + 1) (slot U)))
          (fun m => zet (α + (ω : O) ^ ((d + 1 : ℕ) : O) * ((2 ^ (m + 1) : ℕ) : O))) :=
        closed_calls hUV lU (stepIter_pos (d + 1) (slot U)) fun m => hS_rank (2 ^ (m + 1))
      exact (Call.callAt ⟨_, l, rfl⟩).name cC (eu ▸ hclose.rank)
    refine ⟨hclose, ?_, ?_, hfs⟩
    · intro γ hγ
      obtain ⟨k, δ, hδ, rfl⟩ := lt_omega_pow_succ hγ
      obtain ⟨⟨b', hb'⟩, hc'⟩ := hS_ok (k + 1)
      rw [hS_succ k] at hb' hc'
      have hih := (zeta_tower d (S k) (α + (ω : O) ^ ((d + 1 : ℕ) : O) * (k : O)) b'
        (hS_rank k) (hS_len k) hb' hc').2.1 δ hδ
      rwa [add_assoc] at hih
    · intro γ hγ u n eu
      obtain ⟨k, δ, hδ, rfl⟩ := lt_omega_pow_succ hγ
      obtain ⟨⟨b', hb'⟩, hc'⟩ := hS_ok (k + 1)
      rw [hS_succ k] at hb' hc'
      have hih := (zeta_tower d (S k) (α + (ω : O) ^ ((d + 1 : ℕ) : O) * (k : O)) b'
        (hS_rank k) (hS_len k) hb' hc').2.2.1 δ hδ u n
      simpa only [add_assoc] using hih (by simpa only [add_assoc] using eu)

/-! ## The 7-hop witness `zetaOmegaOmega` of rank `ζ_(ω^ω)` -/

/-- The 7-hop witness `closeAt (baseOne ++ feedTwo 8) [nodeRow 8 10]` = `baseTwo ++ [nodeRow 10 11]`. -/
def zetaOmegaOmega : Pat :=
  closeAt (baseOne ++ feedTwo (slot baseOne)) [nodeRow (slot baseOne) (slot baseOne + 2)]

set_option maxRecDepth 8000 in
theorem zetaOmegaOmega_walk :
    hops (stem ++ factorRows) [(7,0),(7,0),(7,1),(8,0),(8,0),(10,0),(11,0)] =
      some (stem ++ zetaOmegaOmega) := by decide +kernel

theorem zetaOmegaOmega_reached :
    ∃ b, Block zetaOmegaOmega b ∧ InCone (stem ++ zetaOmegaOmega) :=
  reached_block zetaOmegaOmega_walk (by decide +kernel)

theorem sequence_nodeRow : ∀ k : ℕ,
    Product.sequence (baseOne ++ feedTwo (slot baseOne))
      [nodeRow (slot baseOne) (slot baseOne + 2)] (k + 2) =
      closeAt baseOne (stepIter k (slot baseOne))
  | 0 => by decide
  | k + 1 => by
    rw [sequence_step, sequence_nodeRow k]
    rw [closeAt_stepIter_eq, closeAt_stepIter_eq]
    have hslot : slot (baseOne ++ feedTwo (slot baseOne)) = 10 := by decide
    have hslot1 : slot baseOne = 8 := by decide
    rw [hslot, hslot1]
    simp only [List.length_singleton, one_mul, stepIter, List.append_assoc]
    congr 1
    congr 1
    simp [liftAt, mapRow, nodeRow, sh]
    omega

theorem stepIter_baseOne_ok (d : ℕ) :
    (∃ b, Block (closeAt baseOne (stepIter d (slot baseOne))) b) ∧
    InCone (stem ++ closeAt baseOne (stepIter d (slot baseOne))) := by
  obtain ⟨_, hC, cC⟩ := zetaOmegaOmega_reached
  have hUV : Block ((baseOne ++ feedTwo (slot baseOne)) ++
      [nodeRow (slot baseOne) (slot baseOne + 2)]) (zet 1) := by
    have heq : (baseOne ++ feedTwo (slot baseOne)) ++
        [nodeRow (slot baseOne) (slot baseOne + 2)] = baseTwo := by decide
    rw [heq]; exact baseTwo_rank
  have hok := close_sequence_ok hUV (by decide) (by decide) hC cC (d + 2)
  rwa [sequence_nodeRow d] at hok

theorem stepIter_baseOne_tower (d : ℕ) :
    Block (closeAt baseOne (stepIter d (slot baseOne))) (zet ((ω : O) ^ ((d + 1 : ℕ) : O))) ∧
    (∀ γ < (ω : O) ^ ((d + 1 : ℕ) : O), ∃ Z, FreeBase Z (zet γ)) ∧
    (∀ γ < (ω : O) ^ ((d + 1 : ℕ) : O), ∀ (u : CNam) (n : ℕ),
      u.ord = zet (γ + 1) → (CNam.fs u n).ord = ε_ (stair (zet γ) (2 ^ (n + 1)))) ∧
    (∀ (u : CNam) (n : ℕ), u.ord = zet ((ω : O) ^ ((d + 1 : ℕ) : O)) →
      (CNam.fs u n).ord = zet ((ω : O) ^ (d : O) * ((2 ^ (n + 1) : ℕ) : O))) := by
  obtain ⟨⟨b, hb⟩, hc⟩ := stepIter_baseOne_ok d
  have h := zeta_tower d baseOne 0 b baseOne_rank (by decide) hb hc
  simpa only [zero_add] using h

private theorem iSup_omega_pow_sub_one :
    (⨆ m : ℕ, (ω : O) ^ ((2 ^ (m + 1) - 1 : ℕ) : O)) = (ω : O) ^ (ω : O) := by
  rw [← (isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
  congr 1
  apply le_antisymm
  · exact Ordinal.iSup_le fun m => (Ordinal.natCast_lt_omega0 _).le
  · rw [← Ordinal.iSup_natCast]
    exact Ordinal.iSup_le fun n =>
      (Nat.cast_le.mpr (by have := Nat.lt_two_pow_self (n := n + 1); omega)).trans
        (Ordinal.le_iSup (fun m : ℕ => ((2 ^ (m + 1) - 1 : ℕ) : O)) n)

/-- **`zetaOmegaOmega` has exact rank `ζ_(ω^ω)`.** -/
theorem zetaOmegaOmega_rank : Block zetaOmegaOmega (zet ((ω : O) ^ (ω : O))) := by
  have hUV : Block ((baseOne ++ feedTwo (slot baseOne)) ++
      [nodeRow (slot baseOne) (slot baseOne + 2)]) (zet 1) := by
    have heq : (baseOne ++ feedTwo (slot baseOne)) ++
        [nodeRow (slot baseOne) (slot baseOne + 2)] = baseTwo := by decide
    rw [heq]; exact baseTwo_rank
  have hsup : (⨆ m : ℕ, zet ((ω : O) ^ ((2 ^ (m + 1) - 1 : ℕ) : O))) =
      zet ((ω : O) ^ (ω : O)) := by
    have nz : IsNormal zet := isNormal_deriv εF
    rw [← nz.map_iSup bddAbove_of_small, iSup_omega_pow_sub_one]
  rw [← hsup]
  refine Block.close hUV (by decide) fun m => ?_
  have h2 : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (Nat.succ_ne_zero m) 2
  have heq : 2 ^ (m + 1) = (2 ^ (m + 1) - 2) + 2 := by omega
  have heq1 : (2 ^ (m + 1) - 2) + 1 = 2 ^ (m + 1) - 1 := by omega
  have h := (stepIter_baseOne_tower (2 ^ (m + 1) - 2)).1
  rw [heq1, ← sequence_nodeRow, ← heq] at h
  exact h

/-! ## Main results: `BasesBelow`, `FixedRule`, `SuccRule`, limit sequences, and `coreBound` -/

private theorem lt_omega_pow_omega {i : O} (hi : i < (ω : O) ^ (ω : O)) :
    ∃ d : ℕ, i < (ω : O) ^ ((d + 1 : ℕ) : O) := by
  have hsup : (⨆ d : ℕ, (ω : O) ^ ((d + 1 : ℕ) : O)) = (ω : O) ^ (ω : O) := by
    rw [← (isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
    congr 1
    apply le_antisymm
    · exact Ordinal.iSup_le fun d => (Ordinal.natCast_lt_omega0 _).le
    · rw [← Ordinal.iSup_natCast]
      exact Ordinal.iSup_le fun n =>
        (Nat.cast_le.mpr (Nat.le_succ n)).trans
          (Ordinal.le_iSup (fun d : ℕ => ((d + 1 : ℕ) : O)) n)
  rw [← hsup] at hi
  exact Ordinal.lt_iSup_iff.mp hi

/-- **Infinitely many `FreeBase` blocks**: every fixed point `ζ_i` with `i < ω^ω` has a `FreeBase`. -/
theorem free_zeta_below_ww (i : O) (hi : i < (ω : O) ^ (ω : O)) : ∃ Z, FreeBase Z (zet i) := by
  obtain ⟨d, hd⟩ := lt_omega_pow_omega hi
  exact (stepIter_baseOne_tower d).2.1 i hd

/-- **`BasesBelow` up to `ζ_(ω^ω)`**: every fixed point `z < ζ_(ω^ω)` of `ε` has a `FreeBase`. -/
theorem bases_below_zet_ww (z : O) (fz : ε_ z = z) (hz : z < zet ((ω : O) ^ (ω : O))) :
    ∃ Z, FreeBase Z z := by
  obtain ⟨i, rfl⟩ := (mem_range_deriv epsilon_jump.normal).mpr fz
  exact free_zeta_below_ww i (zet_mono.lt_iff_lt.mp hz)

/-- **`FixedRule` for all `i < ω^ω`** (extending `fixed_known` from `{0, 1}` to `Iio (ω^ω)`). -/
theorem fixed_rule_below_ww : FixedRule fun i => i < (ω : O) ^ (ω : O) := by
  intro i hi u n eu
  obtain ⟨d, hd⟩ := lt_omega_pow_omega hi
  exact (stepIter_baseOne_tower d).2.2.1 i hd u n eu

/-- **`SuccRule` for all `y < ζ_(ω^ω)`** (extending `succ_low` from `< ζ_0` to `< ζ_(ω^ω)`). -/
theorem succ_rule_below_zet_ww : SuccRule fun y => y < zet ((ω : O) ^ (ω : O)) := by
  intro y hy u n eu
  obtain ⟨z, zz, le, nf⟩ := last_fixed y
  obtain ⟨Z, b⟩ : ∃ Z, FreeBase Z z :=
    zz.elim (fun e => e ▸ ⟨_, free_zero⟩) fun f => bases_below_zet_ww z f (le.trans_lt hy)
  refine b.succ le (fun r g t f => ?_) eu n
  rcases t.lt_or_eq with t | t
  · exact nf r g (Order.lt_add_one_iff.mp t) f
  · have : IsSuccLimit r := by
      rw [← f, ← eps_pow]
      exact isSuccLimit_opow_left isSuccLimit_omega0 (epsilon_pos r).ne'
    exact this.succ_ne y (by rw [t]; rfl)

/-- **Fundamental sequence at `ζ_(ω^(d+1))`**: `(ζ_(ω^(d+1)))[n] = ζ_(ω^d · 2^(n+1))`. -/
theorem fs_zet_omega_pow (d : ℕ) {u : CNam} (eu : u.ord = zet ((ω : O) ^ ((d + 1 : ℕ) : O))) (n : ℕ) :
    (CNam.fs u n).ord = zet ((ω : O) ^ (d : O) * ((2 ^ (n + 1) : ℕ) : O)) :=
  (stepIter_baseOne_tower d).2.2.2 u n eu

/-- **Fundamental sequence at `ζ_ω`**: `(ζ_ω)[n] = ζ_(2^(n+1))`. -/
theorem fs_zet_omega {u : CNam} (eu : u.ord = zet (ω : O)) (n : ℕ) :
    (CNam.fs u n).ord = zet ((2 ^ (n + 1) : ℕ) : O) := by
  have h := fs_zet_omega_pow 0 (by simpa using eu) n
  simpa using h

/-- **Fundamental sequence at `ζ_(ω^ω)`**: `(ζ_(ω^ω))[n] = ζ_(ω^(2^(n+1)-1))`. -/
theorem fs_zet_ww {u : CNam} (eu : u.ord = zet ((ω : O) ^ (ω : O))) (n : ℕ) :
    (CNam.fs u n).ord = zet ((ω : O) ^ ((2 ^ (n + 1) - 1 : ℕ) : O)) := by
  obtain ⟨_, _, cC⟩ := zetaOmegaOmega_reached
  have hUV : Block ((baseOne ++ feedTwo (slot baseOne)) ++
      [nodeRow (slot baseOne) (slot baseOne + 2)]) (zet 1) := by
    have heq : (baseOne ++ feedTwo (slot baseOne)) ++
        [nodeRow (slot baseOne) (slot baseOne + 2)] = baseTwo := by decide
    rw [heq]; exact baseTwo_rank
  have l : Later zetaOmegaOmega (fun m => zet ((ω : O) ^ ((2 ^ (m + 1) - 1 : ℕ) : O))) :=
    closed_calls hUV (by decide) (by decide) fun m => by
      have h2 : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (Nat.succ_ne_zero m) 2
      have heq : 2 ^ (m + 1) = (2 ^ (m + 1) - 2) + 2 := by omega
      have heq1 : (2 ^ (m + 1) - 2) + 1 = 2 ^ (m + 1) - 1 := by omega
      have h := (stepIter_baseOne_tower (2 ^ (m + 1) - 2)).1
      rw [heq1, ← sequence_nodeRow, ← heq] at h
      exact h
  exact (Call.callAt ⟨_, l, rfl⟩).name cC (eu ▸ zetaOmegaOmega_rank.rank)

/-- **`ζ_(ω^ω)` is strictly below `coreBound`** (extending `zet_core : ζ_2 < coreBound`). -/
theorem zet_ww_lt_coreBound : zet ((ω : O) ^ (ω : O)) < coreBound := by
  obtain ⟨Q, e⟩ : ∃ Q, rawStep (stem ++ factorRows) 0 = some Q :=
    Option.isSome_iff_exists.mp (by decide +kernel)
  have w : hops Q [(7,0),(7,0),(7,1),(8,0),(8,0),(10,0),(11,0)] = some (stem ++ zetaOmegaOmega) := by
    have k : (rawStep (stem ++ factorRows) 0).bind
        (fun Q => hops Q [(7,0),(7,0),(7,1),(8,0),(8,0),(10,0),(11,0)]) =
        some (stem ++ zetaOmegaOmega) := by decide +kernel
    rwa [e] at k
  have q : Reaches (stem ++ factorRows) Q := .call ⟨0, e⟩
  obtain ⟨z, _, rz⟩ := reach_rank q factor_block.rank
  have lt : z < coreBound := (factor_block.root.strict_iff e factor_block.rank rz).mpr (by decide +kernel)
  obtain ⟨y, l, r⟩ := reach_rank (hops_reach (factor_block.root.reached q) w) rz
  obtain rfl := hasRankRaw_unique r zetaOmegaOmega_rank.rank
  exact l.trans_lt lt

/-- **Strengthened `core_entries`**: every entry of `coreBound`'s fundamental sequence is at least
`ζ_(ω^ω)` (strengthening `zet 2 ≤ (CNam.fs u n).ord`). -/
theorem core_entries_ww {u : CNam} (e : u.ord = coreBound) (n : ℕ) :
    zet ((ω : O) ^ (ω : O)) ≤ (CNam.fs u n).ord ∧
    (CNam.fs u n).ord < coreBound ∧ ¬ Wide.RankW (CNam.fs u n).ord := by
  obtain ⟨Q, q⟩ : ∃ Q, rawStep (stem ++ factorRows) 0 = some Q :=
    Option.isSome_iff_exists.mp (by decide +kernel)
  have r : HasRankRaw (stem ++ factorRows) u.ord := e ▸ factor_block.rank
  have rQ := CNam.fs_any factor_cone (by decide +kernel) r q
  have w : hops Q [(7,0),(7,0),(7,1),(8,0),(8,0),(10,0),(11,0)] = some (stem ++ zetaOmegaOmega) := by
    have k : (rawStep (stem ++ factorRows) 0).bind
        (fun Q => hops Q [(7,0),(7,0),(7,1),(8,0),(8,0),(10,0),(11,0)]) =
        some (stem ++ zetaOmegaOmega) := by decide +kernel
    rwa [q] at k
  obtain ⟨y, l, s⟩ := reach_rank (hops_reach (factor_block.root.reached (.call ⟨0, q⟩)) w) rQ
  obtain rfl := hasRankRaw_unique s zetaOmegaOmega_rank.rank
  have a : zet ((ω : O) ^ (ω : O)) ≤ (CNam.fs u n).ord :=
    l.trans (CNam.le_ord.mp (CNam.fs_mono u (Nat.zero_le n)))
  obtain ⟨_, b, c⟩ := core_entries e n
  exact ⟨a, b, c⟩

end LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta

#print axioms LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta.zeta_tower
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta.zetaOmegaOmega_rank
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta.free_zeta_below_ww
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta.bases_below_zet_ww
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta.fixed_rule_below_ww
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta.succ_rule_below_zet_ww
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta.fs_zet_omega_pow
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta.fs_zet_omega
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta.fs_zet_ww
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta.zet_ww_lt_coreBound
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFreeBaseZeta.core_entries_ww
