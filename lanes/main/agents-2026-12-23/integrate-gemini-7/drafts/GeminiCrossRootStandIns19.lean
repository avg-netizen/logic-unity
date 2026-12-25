import LogicUnity.CrossRepo.RoadCrossRootStandInsSquare
/-!
# CROSS-ROOT: 14 of the 19 open 7-row tapes outside `OrdG` have stand-ins in `OrdE`

This file resolves 14 of the 19 open 7-row linked tapes outside `OrdG` from HANDOVER §3
(`N:stand-ins`, `N:idle-rows`, Queue target `CROSS-ROOT`):

* **Section 1 (Iterated `lap`, Group 0A — 1 tape):**
  General `lapK` / `LimK` rank law on `WLawStep` and `lap2` closing row, giving exact rank
  `ε_(ω^(ω^ω)) < height εF` and an `OrdE` stand-in (`tape0A_spec`) for
  `head1 [stub 5, nodeRow 5 6, ([3, 4, 6, 7, 8], 2)]`.
* **Section 2 (General `fiveAt` M-step & Pivot-`A.length+1` Layer Laws, Groups 1a & 2a — 6 tapes):**
  - `fiveAt_step` & `triv_fiveAt_of_head`: whenever `B` starts with a row `r0` having `fromEnd r0.1 3 ≤ 4`,
    appending `([3, 4, slot A, slot (A++B), slot (A++B)+1], 2)` after `A ++ B` is `Triv` (preserving `Stable`)
    and reduces in one `M`-step to `Product.layer (A.length + 1) (A ++ B) A`.
  - `weak_layer_mul_omega` and `weak_layer_pow_omega`: exact rank laws `a * ω^b` and `a ^ (ω^b)`
    for `Product.layer (A.length + 1) (A ++ [nodeRow p (slot A)]) V` (`p = 3, 4`).
  - `step_five3`, `step_five4`: general `WStep` laws `x ↦ x * ω^x` and `x ↦ x ^ (ω^x)` for
    `[nodeRow p j, ([3, 4, j, j+1, j+2], 2)]`, giving exact rank `ε_0` and explicit `OrdE` stand-in
    `standInEps0 = head1 [stub 5, nodeRow 5 6]` for all 3 tapes of Group 1a (including the smallest open
    tape of `stand-ins/NOTE.md` §5) and all 3 tapes of Group 2a (`same_rank_eps0_6`).
* **Section 3 (Relational `WBound` Layer Theorem & Veblen Tower, Groups 1b & 2b — 7 tapes):**
  - `wbound_layer`: relational upper-bound layer theorem for any `WBound T f` (`f` monotone).
  - `WBound.fiveSucc`: appending `fiveAt j (j + (T j).length)` advances `WBound T (phi k)` to
    `WBound _ (phi (k + 1))` below `Γ_0 = stage εF 1 0 < height εF`, proving `L3_low` and `L7_low`
    and hence `OrdE` stand-ins for all 7 tapes of Groups 1b & 2b.
* **Section 4 (Master Theorems & Verification):**
  Bundles all 14 resolved 7-row tapes (`same_rank_14`: each verified `length = 7`, `Valid`, `¬ OrdE`,
  and sharing its rank with a tape in `OrdE`).
-/
namespace LogicUnity.CrossRepo.GeminiCrossRootStandIns19
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.StandIns
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OutsideFour
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Joint
open TransfiniteVeblenCodeSem (FixAll Diag Sec sec_zero_coef sec_normal sec_fix range_sec_base diag_eq_self_iff)
open Order (IsNormal)
open RawAffineTransient (rowAt_last)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

private theorem sup_sub' {g : ℕ → O} (hm : Monotone g) (φ : ℕ → ℕ) (hφ : ∀ n, n ≤ φ n) :
    (⨆ n : ℕ, g (φ n)) = ⨆ n : ℕ, g n :=
  le_antisymm
    (Ordinal.iSup_le fun n => Ordinal.le_iSup g (φ n))
    (Ordinal.iSup_le fun n => (hm (hφ n)).trans (Ordinal.le_iSup (fun m => g (φ m)) n))

/-! ## Section 1: Iterated `lap` and Group 0A (`ε_(ω^(ω^ω))`) -/

/-- The `n`-th iterated closing tail after a word `T j` of length `len`. -/
def tailK : ℕ → ℕ → ℕ → Pat
  | 0, j, len => [nodeRow j (j + len)]
  | n + 1, j, len => tailK n j len ++ [nodeRow (j + len) (j + len + n + 1)]

theorem tailK_len (n j len : ℕ) : (tailK n j len).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tailK, ih]

/-- `lapK 0 T = cap T`, `lapK 1 T = lap T`, and `lapK (n+1) T` appends one more closing row at `j + len`. -/
def lapK (n : ℕ) (T : ℕ → Pat) (j : ℕ) : Pat := T j ++ tailK n j (T j).length

theorem lapK_zero (T : ℕ → Pat) (j : ℕ) : lapK 0 T j = cap T j := rfl

theorem lapK_len (n : ℕ) (T : ℕ → Pat) (j : ℕ) : (lapK n T j).length = (T j).length + (n + 1) := by
  simp [lapK, tailK_len]

theorem lapK_iter_len (n : ℕ) (T : ℕ → Pat) (j m : ℕ) :
    (((lapK n)^[m] T) j).length = (T j).length + m * (n + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', lapK_len, ih]
    ring

theorem lift_tailK_above {c j len : ℕ} (hc : 4 < c) (cj : c ≤ j) (d : ℕ) :
    ∀ n, liftAt c d (tailK n j len) = tailK n (j + d) len
  | 0 => by
    simp only [tailK]
    rw [lift_node hc cj (by omega) d, show j + len + d = j + d + len by omega]
  | n + 1 => by
    simp only [tailK, lift_append, lift_tailK_above hc cj d n]
    rw [lift_node hc (by omega) (by omega) d,
      show j + len + d = j + d + len by omega,
      show j + len + n + 1 + d = j + d + len + n + 1 by omega]

theorem lift_tailK_low {j len : ℕ} (hj : 4 < j) (hlen : 0 < len) (d : ℕ) :
    ∀ n, liftAt (j + len) d (tailK n j len) = tailK n j (len + d)
  | 0 => by
    simp only [tailK]
    rw [lift_node_low (by omega) (by omega) (by omega) le_rfl d,
      show j + len + d = j + (len + d) by omega]
  | n + 1 => by
    simp only [tailK, lift_append, lift_tailK_low hj hlen d n]
    rw [lift_node (by omega) le_rfl (by omega) d,
      show j + len + d = j + (len + d) by omega,
      show j + len + n + 1 + d = j + (len + d) + n + 1 by omega]

theorem lapK_seq {U : Pat} {T : ℕ → Pat} (l : 0 < U.length) (p : 0 < (T (slot U)).length) (n m : ℕ) :
    Product.sequence (U ++ T (slot U)) (tailK n (slot U) (T (slot U)).length) m =
      U ++ ((lapK n)^[m] T) (slot U) := by
  have g := slot_gt l
  induction m with
  | zero => rw [sequence_zero]; rfl
  | succ m ih =>
    rw [sequence_step, ih, Function.iterate_succ_apply', slot_add, tailK_len]
    set R := ((lapK n)^[m] T)
    have hR : (R (slot U)).length = (T (slot U)).length + m * (n + 1) := lapK_iter_len n T (slot U) m
    unfold lapK
    rw [List.append_assoc, hR, Nat.mul_comm (n + 1) m]
    have hlift := lift_tailK_low (j := slot U) (len := (T (slot U)).length) g p (m * (n + 1)) n
    simpa [Nat.add_assoc] using congrArg (fun X => U ++ (R (slot U) ++ X)) hlift

/-- Iterated closing operator on rank functions: `LimK 0 = lim`, `LimK (n+1) F x = ⨆ m, ((LimK n)^[m] F) x`. -/
noncomputable def LimK : ℕ → (O → O) → O → O
  | 0, F, x => lim F x
  | n + 1, F, x => ⨆ m : ℕ, ((LimK n)^[m] F) x

theorem le_LimK : ∀ n (F : O → O) (x : O), F x ≤ LimK n F x
  | 0, F, x => le_lim F x
  | n + 1, F, x => by
    have h1 : F x ≤ ((LimK n)^[1] F) x := le_LimK n F x
    exact h1.trans (Ordinal.le_iSup (fun m : ℕ => ((LimK n)^[m] F) x) 1)

theorem LimK_iter_mono (n : ℕ) (F : O → O) (x : O) : Monotone fun m => ((LimK n)^[m] F) x :=
  monotone_nat_of_le_succ fun m => by
    rw [Function.iterate_succ_apply']
    exact le_LimK n _ _

theorem LimK_mono_n (F : O → O) (x : O) : Monotone fun n => LimK n F x :=
  monotone_nat_of_le_succ fun n => Ordinal.le_iSup (fun m : ℕ => ((LimK n)^[m] F) x) 1

/-- Weak-block version of `Law` (no upper bound needed to run `lapK`). -/
structure WLawStep (T : ℕ → Pat) (F : O → O) : Prop where
  shift : ∀ j, 4 < j → ∀ c, 4 < c → c ≤ j → ∀ d, liftAt c d (T j) = T (j + d)
  pos : ∀ j, 4 < j → 0 < (T j).length
  act : ∀ ⦃U x⦄, Block U x → 0 < U.length → Block (U ++ T (slot U)) (F x)
  infl : ∀ x, 1 < x → x ≤ F x

theorem Law.toWLawStep {T : ℕ → Pat} {F : O → O} {m k : O} (s : Law T F m k) : WLawStep T F :=
  ⟨s.shift, s.pos, s.act, s.infl⟩

theorem WLawStep.cap {T : ℕ → Pat} {F : O → O} (s : WLawStep T F) : WLawStep (cap T) (lim F) where
  shift j g c hc cj d := by
    have e := s.shift j g c hc cj d
    have len : (T (j + d)).length = (T j).length := by rw [← e, Above.lift_len]
    unfold OutsideFour.cap
    rw [len, lift_append, e]
    refine congrArg _ ?_
    rw [show j + d + (T j).length = j + (T j).length + d by omega]
    exact lift_node hc cj (by omega) d
  pos _ _ := by unfold OutsideFour.cap; simp
  act U x u l := by
    have rep : ∀ n, Product.sequence U (T (slot U)) (n + 1) =
        Product.sequence U (T (slot U)) n ++ T (slot (Product.sequence U (T (slot U)) n)) := fun n => by
      have e := slot_gt l
      rw [sequence_step, sequence_slot, s.shift _ e _ e le_rfl]
    have iter_large : ∀ n, 1 < F^[n] x := fun n => by
      induction n with
      | zero => exact u.large l
      | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans_le (s.infl _ ih)
    have iter_mono : Monotone fun n => F^[n] x :=
      monotone_nat_of_le_succ fun n => by rw [Function.iterate_succ_apply']; exact s.infl _ (iter_large n)
    have iterates : ∀ n, Block (Product.sequence U (T (slot U)) n) (F^[n] x) := fun n => by
      induction n with
      | zero => rw [sequence_zero]; exact u
      | succ n ih =>
        rw [rep n, Function.iterate_succ_apply']
        exact s.act ih (by simp only [Product.sequence, List.length_append]; omega)
    have a := Block.close (s.act u l) (s.pos _ (slot_gt l)) (g := fun n => F^[2^(n+1)] x) fun n => iterates _
    have e : (⨆ n : ℕ, F^[2^(n+1)] x) = lim F x := sup_sub' iter_mono (fun n => 2^(n+1)) two_big
    rw [e] at a
    rwa [cap_at]
  infl x _ := Ordinal.le_iSup (fun n : ℕ => F^[n] x) 0

theorem WLawStep.lapK : ∀ (n : ℕ) {T : ℕ → Pat} {F : O → O}, WLawStep T F → WLawStep (GeminiCrossRootStandIns19.lapK n T) (LimK n F)
  | 0, T, F, s => s.cap
  | n + 1, T, F, s => by
    have iters : ∀ m, WLawStep ((GeminiCrossRootStandIns19.lapK n)^[m] T) ((LimK n)^[m] F) := fun m => by
      induction m with
      | zero => exact s
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact WLawStep.lapK n ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j g c hc cj d
      have e := s.shift j g c hc cj d
      have len : (T (j + d)).length = (T j).length := by rw [← e, Above.lift_len]
      unfold GeminiCrossRootStandIns19.lapK
      rw [len, lift_append, e, lift_tailK_above hc cj d (n + 1)]
    · intro j _; unfold GeminiCrossRootStandIns19.lapK; simp [tailK_len]
    · intro U x u l
      have p := s.pos _ (slot_gt l)
      have a := Block.close (U := U ++ T (slot U)) (V := tailK n (slot U) (T (slot U)).length)
        (g := fun m => ((LimK n)^[2^(m+1)] F) x) (a := LimK n F x)
        (by rw [List.append_assoc]; exact (WLawStep.lapK n s).act u l)
        (by simp [tailK_len])
        (fun m => by rw [lapK_seq l p n]; exact (iters _).act u l)
      have e : (⨆ m : ℕ, ((LimK n)^[2^(m+1)] F) x) = LimK (n + 1) F x :=
        sup_sub' (LimK_iter_mono n F x) (fun m => 2^(m+1)) two_big
      rw [e] at a
      have r : closeAt (U ++ T (slot U)) (tailK n (slot U) (T (slot U)).length) =
          U ++ GeminiCrossRootStandIns19.lapK (n + 1) T (slot U) := by
        unfold closeAt GeminiCrossRootStandIns19.lapK
        rw [tailK]
        simp only [slot_add, List.append_assoc, List.length_append, tailK_len]
        rw [show slot U + ((T (slot U)).length + (n + 1)) = slot U + (T (slot U)).length + n + 1 by omega]
      rwa [r] at a
    · intro x hx
      exact (s.infl x hx).trans (le_LimK (n + 1) F x)

theorem lap2_seq {U : Pat} {T : ℕ → Pat} (l : 0 < U.length) (p : 0 < (T (slot U)).length) (n : ℕ) :
    Product.sequence (U ++ OutsideFour.cap T (slot U))
      [nodeRow (slot U + (T (slot U)).length) (slot U + (T (slot U)).length + 1)] n =
      U ++ lapK n T (slot U) := by
  have g := slot_gt l
  induction n with
  | zero => rw [sequence_zero]; rfl
  | succ n ih =>
    rw [sequence_step, ih, slot_add]
    have hcaplen : (OutsideFour.cap T (slot U)).length = (T (slot U)).length + 1 := by
      simp [OutsideFour.cap]
    rw [hcaplen]
    unfold lapK
    rw [tailK]
    simp only [List.length_singleton, Nat.one_mul, List.append_assoc]
    rw [show slot U + ((T (slot U)).length + 1) = slot U + (T (slot U)).length + 1 by omega]
    have hlift := lift_node_low (c := slot U + (T (slot U)).length + 1)
      (p := slot U + (T (slot U)).length) (q := slot U + (T (slot U)).length + 1)
      (by omega) (by omega) (by omega) le_rfl n
    rw [hlift, show slot U + (T (slot U)).length + 1 + n = slot U + (T (slot U)).length + n + 1 by omega]

/-- Value of `LimK n F (ε_ a)` when `F (ε_ a) = ε_ (a + b)`. -/
theorem LimK_eps : ∀ (n : ℕ) {F : O → O} {b : O}, 0 < b → (∀ a, F (ε_ a) = ε_ (a + b)) →
    ∀ a, LimK n F (ε_ a) = ε_ (a + b * (ω : O) ^ ((ω : O) ^ (n : O)))
  | 0, F, b, _, hF, a => by
    simp only [LimK, Nat.cast_zero, opow_zero, opow_one]
    exact lim_eps hF a
  | n + 1, F, b, hb, hF, a => by
    have hit : ∀ m : ℕ, ((LimK n)^[m] F) (ε_ a) = ε_ (a + b * ((ω : O) ^ ((ω : O) ^ (n : O))) ^ (m : O)) := by
      intro m
      induction m generalizing a with
      | zero => simp [hF]
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        have hpos : 0 < b * ((ω : O) ^ ((ω : O) ^ (n : O))) ^ (m : O) :=
          mul_pos hb (opow_pos _ (opow_pos _ omega0_pos))
        rw [LimK_eps n hpos ih, mul_assoc, ← opow_add_one, ← Nat.cast_succ]
    unfold LimK
    rw [iSup_congr hit, ← epsilon_jump.normal.map_iSup bddAbove_of_small,
      ← Ordinal.add_iSup, ← Ordinal.mul_iSup]
    have hbase : 1 < (ω : O) ^ ((ω : O) ^ (n : O)) :=
      one_lt_opow.mpr ⟨one_lt_omega0, (opow_pos _ omega0_pos).ne'⟩
    have hsup : (⨆ m : ℕ, ((ω : O) ^ ((ω : O) ^ (n : O))) ^ (m : O)) =
        ((ω : O) ^ ((ω : O) ^ (n : O))) ^ (ω : O) := by
      rw [← (isNormal_opow hbase).map_iSup bddAbove_of_small, iSup_natCast]
    rw [hsup, ← opow_mul, Nat.cast_succ, opow_add_one]

theorem LimK_sp_eps : ∀ (n : ℕ) (a : O), LimK (n + 1) sp (ε_ a) = ε_ (a + (ω : O) ^ ((ω : O) ^ ((n + 1 : ℕ) : O))) := by
  intro n
  induction n with
  | zero =>
    intro a
    change Lim sp (ε_ a) = _
    have h1 : Lim sp (ε_ a) = ⨆ m : ℕ, (lim^[m + 1] sp) (ε_ a) := by
      unfold Lim
      exact (sup_sub' (lims_mono sp (ε_ a)) (fun m => m + 1) (fun m => by omega)).symm
    rw [h1, iSup_congr (fun m => self_caps m a),
      ← epsilon_jump.normal.map_iSup bddAbove_of_small, ← Ordinal.add_iSup,
      ← (isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small, iSup_natCast]
    simp
  | succ n ih =>
    intro a
    have hit : ∀ m : ℕ, ∀ b : O, ((LimK (n + 1))^[m + 1] sp) (ε_ b) =
        ε_ (b + ((ω : O) ^ ((ω : O) ^ ((n + 1 : ℕ) : O))) ^ ((m + 1 : ℕ) : O)) := by
      intro m
      induction m with
      | zero => intro b; simpa using ih b
      | succ m ihm =>
        intro b
        rw [Function.iterate_succ_apply']
        have hpos : 0 < ((ω : O) ^ ((ω : O) ^ ((n + 1 : ℕ) : O))) ^ ((m + 1 : ℕ) : O) :=
          opow_pos _ (opow_pos _ omega0_pos)
        rw [LimK_eps (n + 1) hpos ihm, ← opow_add_one, ← Nat.cast_succ]
    have h1 : LimK (n + 2) sp (ε_ a) = ⨆ m : ℕ, ((LimK (n + 1))^[m + 1] sp) (ε_ a) := by
      unfold LimK
      exact (sup_sub' (LimK_iter_mono (n + 1) sp (ε_ a)) (fun m => m + 1) (fun m => by omega)).symm
    rw [h1, iSup_congr (fun m => hit m a), ← epsilon_jump.normal.map_iSup bddAbove_of_small, ← Ordinal.add_iSup]
    have hbase : 1 < (ω : O) ^ ((ω : O) ^ ((n + 1 : ℕ) : O)) :=
      one_lt_opow.mpr ⟨one_lt_omega0, (opow_pos _ omega0_pos).ne'⟩
    have hsup : (⨆ m : ℕ, ((ω : O) ^ ((ω : O) ^ ((n + 1 : ℕ) : O))) ^ ((m + 1 : ℕ) : O)) =
        ((ω : O) ^ ((ω : O) ^ ((n + 1 : ℕ) : O))) ^ (ω : O) := by
      have hm : Monotone fun k : ℕ => ((ω : O) ^ ((ω : O) ^ ((n + 1 : ℕ) : O))) ^ (k : O) :=
        fun x y h => opow_le_opow_right (zero_lt_one.trans hbase) (Nat.cast_le.mpr h)
      rw [sup_sub' hm (fun m => m + 1) (fun m => by omega),
        ← (isNormal_opow hbase).map_iSup bddAbove_of_small, iSup_natCast]
    rw [hsup, ← opow_mul, ← opow_add_one, ← Nat.cast_succ]

theorem lim_mono_x {F : O → O} (hF : ∀ x y, 1 ≤ x → x ≤ y → F x ≤ F y) (hi : ∀ x, 1 ≤ x → x ≤ F x) :
    ∀ x y, 1 ≤ x → x ≤ y → lim F x ≤ lim F y := by
  intro x y hx hxy
  refine Ordinal.iSup_le fun n => (?_ : F^[n] x ≤ F^[n] y).trans (Ordinal.le_iSup (fun m => F^[m] y) n)
  induction n with
  | zero => exact hxy
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 : 1 ≤ F^[n] x := by
      clear ih hxy
      induction n with
      | zero => exact hx
      | succ k ihk => rw [Function.iterate_succ_apply']; exact ihk.trans (hi _ ihk)
    exact hF _ _ h1 ih

theorem LimK_mono_x : ∀ (n : ℕ) {F : O → O},
    (∀ x y, 1 ≤ x → x ≤ y → F x ≤ F y) → (∀ x, 1 ≤ x → x ≤ F x) →
    (∀ x y, 1 ≤ x → x ≤ y → LimK n F x ≤ LimK n F y) ∧ (∀ x, 1 ≤ x → x ≤ LimK n F x)
  | 0, F, hF, hi => ⟨lim_mono_x hF hi, fun x hx => (hi x hx).trans (le_lim F x)⟩
  | n + 1, F, hF, hi => by
    have hit : ∀ m, (∀ x y, 1 ≤ x → x ≤ y → ((LimK n)^[m] F) x ≤ ((LimK n)^[m] F) y) ∧
        (∀ x, 1 ≤ x → x ≤ ((LimK n)^[m] F) x) := fun m => by
      induction m with
      | zero => exact ⟨hF, hi⟩
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact LimK_mono_x n ih.1 ih.2
    refine ⟨fun x y hx hxy => Ordinal.iSup_le fun m =>
      ((hit m).1 x y hx hxy).trans (Ordinal.le_iSup (fun k => ((LimK n)^[k] F) y) m),
      fun x hx => (hi x hx).trans (le_LimK (n + 1) F x)⟩

theorem sp_mono_1 : ∀ x y : O, 1 ≤ x → x ≤ y → sp x ≤ sp y := by
  intro x y hx hxy
  exact (opow_le_opow_left _ hxy).trans (opow_le_opow_right (zero_lt_one.trans_le (hx.trans hxy)) hxy)

theorem sp_infl_1 : ∀ x : O, 1 ≤ x → x ≤ sp x := by
  intro x hx
  exact left_le_opow x (zero_lt_one.trans_le hx)

theorem LimK_iter_sp_props (n m : ℕ) :
    (∀ x y, 1 ≤ x → x ≤ y → ((LimK n)^[m] sp) x ≤ ((LimK n)^[m] sp) y) ∧
    (∀ x, 1 ≤ x → x ≤ ((LimK n)^[m] sp) x) := by
  induction m with
  | zero => exact ⟨sp_mono_1, sp_infl_1⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact LimK_mono_x n ih.1 ih.2

theorem LimK_sp_omega (n : ℕ) : LimK (n + 1) sp ω = ε_ ((ω : O) ^ ((ω : O) ^ ((n + 1 : ℕ) : O))) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, Nat.cast_one, opow_one]
    exact self_lap_omega
  | succ n _ =>
    have hhi : LimK (n + 2) sp ω ≤ ε_ ((ω : O) ^ ((ω : O) ^ ((n + 2 : ℕ) : O))) := by
      have h1 := (LimK_mono_x (n + 2) sp_mono_1 sp_infl_1).1 ω (ε_ 0) one_lt_omega0.le (omega0_lt_epsilon 0).le
      rw [LimK_sp_eps (n + 1) 0, zero_add] at h1
      exact h1
    have hlo : ε_ ((ω : O) ^ ((ω : O) ^ ((n + 2 : ℕ) : O))) ≤ LimK (n + 2) sp ω := by
      rw [← zero_add ((ω : O) ^ ((ω : O) ^ ((n + 2 : ℕ) : O))), ← LimK_sp_eps (n + 1) 0]
      have hsub : LimK (n + 2) sp (ε_ 0) = ⨆ m : ℕ, ((LimK (n + 1))^[m + 1] sp) (ε_ 0) := by
        unfold LimK
        exact (sup_sub' (LimK_iter_mono (n + 1) sp (ε_ 0)) (fun m => m + 1) (fun m => by omega)).symm
      rw [hsub]
      refine Ordinal.iSup_le fun m => ?_
      set G := ((LimK (n + 1))^[m + 1] sp)
      have hG := LimK_iter_sp_props (n + 1) (m + 1)
      have hε : ε_ 0 ≤ G ω := by
        have h0 : ε_ 0 = LimK 0 sp ω := by
          change ε_ 0 = lim sp ω
          rw [lim_self le_rfl, end_omega]
        rw [h0]
        exact (LimK_mono_n sp ω (Nat.zero_le (n + 1))).trans
          (LimK_iter_mono (n + 1) sp ω (Nat.succ_le_succ (Nat.zero_le m)))
      have h1 : G (ε_ 0) ≤ G (G ω) := hG.1 (ε_ 0) (G ω) (one_lt_omega0.le.trans (omega0_lt_epsilon 0).le) hε
      have h2 : G (G ω) ≤ LimK 0 G ω := Ordinal.le_iSup (fun k : ℕ => G^[k] ω) 2
      have h3 : LimK 0 G ω ≤ LimK (n + 1) G ω := LimK_mono_n G ω (Nat.zero_le (n + 1))
      have h4 : LimK (n + 1) G ω = ((LimK (n + 1))^[m + 2] sp) ω := by
        change LimK (n + 1) ((LimK (n + 1))^[m + 1] sp) ω = ((LimK (n + 1))^[m + 2] sp) ω
        rw [← Function.iterate_succ_apply' (LimK (n + 1)) (m + 1) sp]
      exact h1.trans (h2.trans (h3.trans (h4 ▸ Ordinal.le_iSup (fun k : ℕ => ((LimK (n + 1))^[k] sp) ω) (m + 2))))
    exact le_antisymm hhi hlo

/-- Group 0A limit tape: `head1 [stub 5, nodeRow 5 6, nodeRow 6 7, nodeRow 7 8]` has rank `ε_(ω^(ω^ω))`. -/
def L0A : Pat := head1 [BOGainMultiplication.stub 5, nodeRow 5 6, nodeRow 6 7, nodeRow 7 8]

theorem L0A_rank : HasRankRaw L0A (ε_ ((ω : O) ^ ((ω : O) ^ (ω : O)))) := by
  have s : WLawStep (fun j => [BOGainMultiplication.stub j]) sp := Law.toWLawStep law_self
  have h1 : Block (oneRow ++ lapK 1 (fun j => [BOGainMultiplication.stub j]) 5) (LimK 1 sp ω) :=
    (s.lapK 1).act one_block (by decide)
  have hclose := Block.close
    (U := oneRow ++ OutsideFour.cap (fun j => [BOGainMultiplication.stub j]) 5)
    (V := [nodeRow 6 7])
    (g := fun m => LimK (2 ^ (m + 1)) sp ω)
    (a := LimK 1 sp ω)
    (by simpa [lapK, tailK, OutsideFour.cap, List.append_assoc] using h1)
    (by simp)
    (fun m => by
      have hseq := lap2_seq (U := oneRow) (T := fun j => [BOGainMultiplication.stub j]) (by decide) (by decide) (2 ^ (m + 1))
      have hact := (s.lapK (2 ^ (m + 1))).act one_block (by decide)
      simpa [OutsideFour.cap, List.append_assoc] using hseq ▸ hact)
  have hsup : (⨆ m : ℕ, LimK (2 ^ (m + 1)) sp ω) = ε_ ((ω : O) ^ ((ω : O) ^ (ω : O))) := by
    rw [sup_sub' (LimK_mono_n sp ω) (fun m => 2 ^ (m + 1)) two_big,
      ← sup_sub' (LimK_mono_n sp ω) (fun n => n + 1) (fun n => by omega),
      iSup_congr LimK_sp_omega,
      ← epsilon_jump.normal.map_iSup bddAbove_of_small,
      ← (isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small,
      ← (isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
    have hi : (⨆ n : ℕ, ((n + 1 : ℕ) : O)) = ω := by
      rw [sup_sub' (g := fun n : ℕ => (n : O)) (fun a b h => Nat.cast_le.mpr h) (fun n => n + 1) (fun n => by omega),
        iSup_natCast]
    rw [hi]
  rw [hsup] at hclose
  have hL : closeAt (oneRow ++ OutsideFour.cap (fun j => [BOGainMultiplication.stub j]) 5) [nodeRow 6 7] =
      oneRow ++ [BOGainMultiplication.stub 5, nodeRow 5 6, nodeRow 6 7, nodeRow 7 8] := by
    decide
  rw [hL] at hclose
  exact hclose.rank

theorem eps_tower_lt_height : ε_ ((ω : O) ^ ((ω : O) ^ (ω : O))) < height εF :=
  Wide.height_index (height_opow omega_low (height_opow omega_low omega_low))

/-- Group 0A tape (1 of the 19): rank `ε_(ω^(ω^ω))`, has an `OrdE` stand-in. -/
def tape0A : Pat := head1 [BOGainMultiplication.stub 5, nodeRow 5 6, ([3, 4, 6, 7, 8], 2)]

theorem tape0A_spec : ∃ Q, OrdE Q ∧ HasRankRaw tape0A (ε_ ((ω : O) ^ ((ω : O) ^ (ω : O)))) ∧
    HasRankRaw Q (ε_ ((ω : O) ^ ((ω : O) ^ (ω : O)))) := by
  obtain ⟨Q, hQ, rQ⟩ := ordE_ranks.mpr eps_tower_lt_height
  have rP : HasRankRaw tape0A (ε_ ((ω : O) ^ ((ω : O) ^ (ω : O)))) :=
    fives_rank 60 tape0A (by
      have e : fives 60 tape0A = L0A := by decide +kernel
      exact e ▸ L0A_rank)
  exact ⟨Q, hQ, rP, rQ⟩

/-! ## Section 2: General `fiveAt` M-step, Pivot-`A.length+1` Layer Laws, and Groups 1a & 2a -/

/-- The 5-entry step-2 row `(3, 4, j, i, i+1)/2`. -/
def fiveAt (j i : ℕ) : Row × ℕ := ([3, 4, j, i, i + 1], 2)

theorem fiveAt_at {j i : ℕ} (hj : 4 < j) (ji : j < i) : RowAt i (fiveAt j i) := by
  refine ⟨?_, show 3 ≤ 5 by decide, rfl, rfl, Or.inl ⟨by simp [fiveAt], by simp [fiveAt]⟩⟩
  show List.Pairwise (· < ·) [3, 4, j, i, i + 1]
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨hj, by omega, by omega⟩, ⟨ji, by omega⟩, by omega, by simp⟩

theorem fiveAt_form {j i : ℕ} (hj : 4 < j) (ji : j < i) : Form (fiveAt j i) :=
  .upper ⟨fun x hx => by simp only [fiveAt, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega, le_rfl⟩

theorem shift_fiveAt {c j i : ℕ} (hc : 4 < c) (cj : c ≤ j) (ji : j < i) (d : ℕ) :
    mapRow (sh c d) (fiveAt j i) = fiveAt (j + d) (i + d) := by
  simp only [mapRow, fiveAt, List.map_cons, List.map_nil,
    sh_low (show 3 < c by omega), sh_low hc, sh_up cj, sh_up (show c ≤ i by omega), sh_up (show c ≤ i + 1 by omega)]
  simp; omega

theorem shift_fiveAt_low {c j i : ℕ} (hc : 4 < c) (jc : j < c) (ci : c ≤ i) (d : ℕ) :
    mapRow (sh c d) (fiveAt j i) = fiveAt j (i + d) := by
  simp only [mapRow, fiveAt, List.map_cons, List.map_nil,
    sh_low (show 3 < c by omega), sh_low hc, sh_low jc, sh_up ci, sh_up (show c ≤ i + 1 by omega)]
  simp; omega

theorem apEntry_fiveAt {j i x : ℕ} (hj : 4 < j) (ji : j < i) (hx : x ≤ j) :
    apEntry [3, 4, j, i, i + 1] 2 x = some (jump (j - 3) (i - 4) x) := by
  have hfe3 : fromEnd [3, 4, j, i, i + 1] 3 = j := rfl
  have hfe4 : fromEnd [3, 4, j, i, i + 1] 4 = 4 := rfl
  have hfe2 : fromEnd [3, 4, j, i, i + 1] 2 = i := rfl
  have hhd : [3, 4, j, i, i + 1].headD 0 = 3 := rfl
  unfold apEntry jump sh
  rw [hfe3, hfe4, hfe2, hhd]
  rw [if_neg (by omega : ¬ j < x)]
  by_cases h3 : x < 3
  · rw [if_pos h3, if_neg (by omega), if_pos (by omega)]
  · rw [if_neg h3]
    by_cases h4 : x < 4
    · have hx3 : x = 3 := by omega
      subst hx3
      rw [if_pos (by omega), if_pos (by simp), if_pos rfl]
      have hidx : [3, 4, j, i, i + 1].idxOf 3 = 0 := by simp
      rw [hidx]
      simp; omega
    · rw [if_neg h4, if_neg (by omega), if_neg (by omega)]
      congr 1; omega

theorem remap_fiveAt {j i : ℕ} (hj : 4 < j) (ji : j < i) {r : Row × ℕ} (hr : ∀ x ∈ r.1, x ≤ j) :
    remap (fiveAt j i) r = some (mapRow (jump (j - 3) (i - 4)) r) := by
  unfold remap fiveAt ap mapRow
  rw [if_neg (by simp [fromEnd])]
  have hmap : ∀ (s : Row), (∀ x ∈ s, x ≤ j) → optMap (apEntry [3, 4, j, i, i + 1] 2) s = some (s.map (jump (j - 3) (i - 4))) := by
    intro s
    induction s with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hs
      simp only [optMap, List.map_cons]
      rw [apEntry_fiveAt hj ji (hs x (by simp)), ih (fun y hy => hs y (by simp [hy]))]
  rw [hmap r.1 hr]; rfl

/-- **General `fiveAt` M-step**: appending `(3, 4, slot A, slot (A++B), slot (A++B)+1)/2` after `A ++ B`
reduces in one `M`-step to `Product.layer (A.length + 1) (A ++ B) A`. -/
theorem fiveAt_step {A B : Pat} {u x : O} (hA : 0 < A.length) (hB : 0 < B.length)
    (hU : Weak (A ++ B) u) (hL : Weak (Product.layer (A.length + 1) (A ++ B) A) x)
    (htriv : ∀ tail : Pat, Triv (stem ++ (A ++ B) ++ [fiveAt (slot A) (slot (A ++ B))] ++ tail)
      (fiveAt (slot A) (slot (A ++ B)))) :
    Weak (A ++ B ++ [fiveAt (slot A) (slot (A ++ B))]) x := by
  have hj : 4 < slot A := slot_gt hA
  have ji : slot A < slot (A ++ B) := by rw [slot_add]; omega
  have rowA : RowAt (slot (A ++ B)) (fiveAt (slot A) (slot (A ++ B))) := fiveAt_at hj ji
  have v := valid_snoc hU.valid (by rw [← slot_eq']; exact rowA)
  have hvalidA : Valid (stem ++ A) := by
    have pre : stem ++ A <+: stem ++ (A ++ B) := by rw [← List.append_assoc]; exact List.prefix_append ..
    exact hU.valid.prefix ((List.prefix_append base _).trans (List.prefix_append ..)) pre
  have hbd : ∀ r ∈ A, ∀ y ∈ r.1, y ≤ slot A := by
    intro r hr y hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    have hlt : (stem ++ A)[stem.length + k]'(by simp; omega) = A[k] := by simp
    have hat := hvalidA.rows (stem.length + k) (by simp; omega)
    rw [hlt] at hat
    have hlen : 0 < (A[k]).1.length := by have := hat.nontrivial; omega
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hy
    have hle_last : (A[k]).1[idx] ≤ (A[k]).1[(A[k]).1.length - 1]'(by omega) := by
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hidx) with hlt' | heq'
      · exact (List.pairwise_iff_getElem.mp hat.increasing idx ((A[k]).1.length - 1) hidx (by omega) hlt').le
      · simp [heq']
    have hlast : (A[k]).1[(A[k]).1.length - 1]'(by omega) = stem.length + k + 2 := by
      have hnext := hat.next
      unfold fromEnd at hnext
      rwa [List.getD_eq_getElem _ _ (by omega)] at hnext
    rw [slot_eq]
    have hstem : stem.length = 3 := rfl
    omega
  have cp : copied (stem ++ (A ++ B) ++ [fiveAt (slot A) (slot (A ++ B))]) =
      some (stem ++ Product.layer (A.length + 1) (A ++ B) A) := by
    rw [copy_stem v (by omega : 4 ≤ 4), Product.body]
    have hspan : spanRows (stem ++ (A ++ B)) (fiveAt (slot A) (slot (A ++ B))) = A := by
      have hlo : cutLo (fiveAt (slot A) (slot (A ++ B))) = 4 := rfl
      have hhi : cutHi (fiveAt (slot A) (slot (A ++ B))) = slot A := rfl
      unfold spanRows
      rw [hlo, hhi]
      have hdrop : (stem ++ (A ++ B)).drop 3 = A ++ B := by
        have hlen3 : stem.length = 3 := rfl
        rw [← hlen3, List.drop_left]
      rw [hdrop, show slot A - 4 = A.length from by rw [slot_eq]; omega]
      exact List.take_left
    rw [hspan]
    have hopt : optMap (remap (fiveAt (slot A) (slot (A ++ B)))) A =
        some (relabel (A.length + 1) (A ++ B).length A) := by
      have hp : slot A - 3 = A.length + 1 := by rw [slot_eq]; omega
      have hd : slot (A ++ B) - 4 = (A ++ B).length := by rw [slot_eq]; omega
      rw [← hp, ← hd]
      unfold relabel
      have hgen : ∀ (L : Pat), (∀ r ∈ L, ∀ y ∈ r.1, y ≤ slot A) →
          optMap (remap (fiveAt (slot A) (slot (A ++ B)))) L =
            some (L.map (mapRow (jump (slot A - 3) (slot (A ++ B) - 4)))) := by
        intro L
        induction L with
        | nil => intro _; rfl
        | cons r rs ih =>
          intro hL'
          simp only [optMap, List.map_cons]
          rw [remap_fiveAt hj ji (hL' r (by simp)), ih (fun r' hr' => hL' r' (by simp [hr']))]
      exact hgen A hbd
    rw [hopt]
    simp [Product.layer, List.append_assoc]
  have tag : Raw.case (stem ++ (A ++ B) ++ [fiveAt (slot A) (slot (A ++ B))]) = .M := by
    rw [Raw.case, if_neg (by simp; omega), cp, if_neg (by simp)]
    exact kind_concat (q := stem ++ (A ++ B)) (s := [3, 4, slot A, slot (A ++ B), slot (A ++ B) + 1]) (l := 2)
      (by simp; omega)
  have step := M_of_triv cp (fun r m z => by simpa using hL.stable [] r m z)
  have hst : Stable (stem ++ (A ++ B) ++ [fiveAt (slot A) (slot (A ++ B))]) := by
    intro tail r hr hs
    rw [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · rw [List.append_assoc]
      exact hU.stable ([fiveAt (slot A) (slot (A ++ B))] ++ tail) r hr hs
    · exact htriv tail
  refine ⟨Linked.cat.mpr ⟨hU.linked, fun r m => by obtain rfl := List.mem_singleton.mp m; exact fiveAt_form hj ji⟩,
    ?_, ?_, ?_⟩
  · rw [← List.append_assoc]; exact v
  · rw [← List.append_assoc]; exact hst
  · rw [← List.append_assoc]; exact .trans tag step hL.rank

/-! ### Shifting `relabel` at `slot A` -/

theorem lift_relabel_pivot {p d j : ℕ} (hp : p = j - 3) (hpd : p ≤ d) (hj : 4 < j) (hjd : j ≤ 4 + d)
    (V : Pat) (δ : ℕ) :
    liftAt j δ (relabel p d V) = relabel (p + δ) (d + δ) V := by
  unfold relabel liftAt
  rw [List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply, mapRow, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, jump, sh]
  split_ifs <;> omega

/-! ### Exact Pivot-`A.length+1` Layer Laws over `nodeRow 3` and `nodeRow 4` -/

/-- Over `A ++ [nodeRow 3 (slot A)]`, placing `V` (of rank `b`) at pivot `A.length + 1` multiplies by `ω^b`. -/
theorem weak_layer_mul_omega {V : Pat} {b : O} (k : Weak V b) :
    ∀ ⦃A : Pat⦄ ⦃a : O⦄, Weak A a → 0 < A.length →
      Weak (Product.layer (A.length + 1) (A ++ [nodeRow 3 (slot A)]) V) (a * (ω : O) ^ b) := by
  suffices H : ∀ P, Acc (Relation.TransGen (StepR rawStep)) P → ∀ V b, P = stem ++ V → Weak V b →
      ∀ ⦃A : Pat⦄ ⦃a : O⦄, Weak A a → 0 < A.length →
        HasRankRaw (lay (A.length + 1) (A ++ [nodeRow 3 (slot A)]) V) (a * (ω : O) ^ b) from
    fun A a hA lA => (hA.first).layer k (H _ (raw_calls_accessible k.rank).transGen V b rfl k hA lA)
  intro P acc
  induction acc with
  | intro P _ ih =>
  rintro V b rfl k A a hA lA
  set U := A ++ [nodeRow 3 (slot A)]
  have hU : Weak U (a * ω) := hA.first
  have hUlen : U.length = A.length + 1 := by simp [U]
  rcases V.eq_nil_or_concat with rfl | ⟨D, t, rfl⟩
  · rw [hasRankRaw_unique k.rank StandIns.stem_rank, opow_one]
    simpa [lay, relabel] using hU.rank
  simp only [List.concat_eq_append] at *
  have v := k.valid
  rw [← List.append_assoc] at v
  rcases Form.view (rowAt_last v) (k.linked t (by simp)) with hi | ⟨r0, lo, fit, rfl⟩
  · obtain ⟨s, g⟩ := active_tags (pivot := A.length + 1) hU.valid v hi
    rw [List.append_assoc] at s
    by_cases n : (body D t).isNone = true
    · rw [if_pos n] at s g
      have kr := k.rank
      have r : HasRankRaw (stem ++ D) b := by
        cases kr with
        | del _ r => rwa [← List.append_assoc, List.dropLast_concat] at r
        | _ => simp [s] at *
      obtain ⟨c, j, e⟩ := k.prefix
      have := hasRankRaw_unique j.rank r; subst this
      refine .del g ?_
      rw [lay_snoc, List.dropLast_concat]
      exact ih _ e D _ rfl j hA lA
    rw [if_neg n] at s g
    obtain ⟨out, l, r, f⟩ := active_moves_at_cut (pivot := A.length + 1) hU.valid hU.stable v (Linked.cat.mp k.linked).1 hi
    obtain ⟨Q, j, q⟩ := rank_m s k.rank
    rw [← List.append_assoc, l] at j
    obtain ⟨W, o, rfl⟩ := Option.map_eq_some_iff.mp j
    have step : rawStep (stem ++ (D ++ [t])) 0 = some (stem ++ W) := by
      simp only [rawStep, s, if_true]; rw [← List.append_assoc, l, o]; rfl
    exact .trans g (by rw [r, o]; rfl) (ih _ (.single ⟨_, step⟩) W b rfl (k.child (f W o) step q) hA lA)
  have big : 4 ≤ (stem ++ D).length + 1 := by simp
  rcases lo.eq_or_lt with e | l
  · subst e
    obtain ⟨c, j, e⟩ := k.prefix
    have jf := j.first
    rw [slot_eq'] at jf
    rw [hasRankRaw_unique k.rank jf.rank, ← as_layer, layer_node big le_rfl]
    have hjump : jump (A.length + 1) U.length 3 = slot A := by
      rw [hUlen, jump, if_pos rfl, min_self, slot_eq]; omega
    rw [hjump]
    -- Close `[nodeRow 3 (slot A)] ++ relabel (A.length+1) (A.length+1) D` at `slot A`
    let TD : ℕ → Pat := fun j0 => [nodeRow 3 j0] ++ relabel (j0 - 3) (j0 - 3) D
    have hTD : ∀ ⦃A' : Pat⦄ ⦃a' : O⦄, Weak A' a' → 0 < A'.length →
        Weak (A' ++ TD (slot A')) (a' * (ω : O) ^ c) := fun A' a' hA' lA' => by
      have hlen' : (A' ++ [nodeRow 3 (slot A')]).length = A'.length + 1 := by simp
      have hp' : slot A' - 3 = A'.length + 1 := by rw [slot_eq]; omega
      have heq : A' ++ TD (slot A') = Product.layer (A'.length + 1) (A' ++ [nodeRow 3 (slot A')]) D := by
        simp [TD, Product.layer, hlen', hp', List.append_assoc]
      rw [heq]
      exact hA'.first.layer j (ih _ e D c rfl j hA' lA')
    have hshift : ∀ j0, 4 < j0 → ∀ δ, liftAt j0 δ (TD j0) = TD (j0 + δ) := fun j0 hj0 δ => by
      simp only [TD, lift_append]
      have h1 := lift_node_low (c := j0) (p := 3) (q := j0) hj0 (by omega) (by omega) le_rfl δ
      have h2 := lift_relabel_pivot (p := j0 - 3) (d := j0 - 3) (j := j0) rfl le_rfl hj0 (by omega) D δ
      rw [h1, h2, show j0 - 3 + δ = j0 + δ - 3 by omega]
    have hseq : ∀ n, Weak (Product.sequence A (TD (slot A)) n) (a * ((ω : O) ^ c) ^ (n : O)) := fun n => by
      induction n with
      | zero => rw [sequence_zero, Nat.cast_zero, opow_zero, mul_one]; exact hA
      | succ n ihn =>
        rw [sequence_step, hshift _ (slot_gt lA), ← sequence_slot A (TD (slot A)) n, Nat.cast_succ, opow_add_one, ← mul_assoc]
        exact hTD ihn (by simp only [Product.sequence, List.length_append]; omega)
    have hclose := Weak.close (U := A) (V := TD (slot A)) (hTD hA lA) (by simp [TD])
      (g := fun m => a * ((ω : O) ^ c) ^ ((2 ^ (m + 1) : ℕ) : O)) (fun m => hseq (2 ^ (m + 1)))
    have hsup : (⨆ m : ℕ, a * ((ω : O) ^ c) ^ ((2 ^ (m + 1) : ℕ) : O)) = a * (ω : O) ^ (c * ω) := by
      rw [← Ordinal.mul_iSup,
        sup_pow (one_lt_opow.mpr ⟨one_lt_omega0, j.pos.ne'⟩) (fun m => 2 ^ (m + 1)) two_big, ← opow_mul]
    rw [hsup] at hclose
    have hpat : closeAt A (TD (slot A)) =
        Product.layer (A.length + 1) U D ++ [nodeRow (slot A) ((stem ++ Product.layer (A.length + 1) U D).length + 1)] := by
      have hp : slot A - 3 = A.length + 1 := by rw [slot_eq]; omega
      have hcat : A ++ TD (slot A) = Product.layer (A.length + 1) U D := by
        simp [TD, U, Product.layer, hUlen, hp, List.append_assoc]
      unfold closeAt
      rw [hcat, slot_eq', slot_eq']
    rw [hpat] at hclose
    exact hclose.rank
  · obtain ⟨_, j, _⟩ := k.prefix
    obtain ⟨z, g⟩ := node_tags (pivot := A.length + 1) (U := U) (D := D) lo big
    obtain ⟨f, q, rfl, e, r⟩ := rank_lim z k.rank
    have H' : ∀ m, ∃ R, E (lay (A.length + 1) U (D ++ [nodeRow r0 ((stem ++ D).length + 1)])) (m + 1) = some R ∧
        HasRankRaw R (a * (ω : O) ^ (f m)) := by
      intro m
      obtain ⟨W, w, o, l'⟩ := @later U D (a * ω) (A.length + 1) r0 hU j.valid j.linked l fit _ big (m + 1) _ (e m)
      have step : rawStep (stem ++ (D ++ [nodeRow r0 ((stem ++ D).length + 1)])) m = some (stem ++ W) := by
        simp only [rawStep, z]; rw [← w]; exact e m
      exact ⟨_, o, ih _ (.single ⟨_, step⟩) W _ rfl (k.child l' step (w ▸ r m)) hA lA⟩
    choose w step ranked using H'
    rw [(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small, Ordinal.mul_iSup]
    exact .lim _ w g step ranked

/-- Over `A ++ [nodeRow 4 (slot A)]`, placing `V` (of rank `b`) at pivot `A.length + 1` raises to `ω^b`. -/
theorem weak_layer_pow_omega {V : Pat} {b : O} (k : Weak V b) :
    ∀ ⦃A : Pat⦄ ⦃a : O⦄, Weak A a → 1 < a → 0 < A.length →
      Weak (Product.layer (A.length + 1) (A ++ [nodeRow 4 (slot A)]) V) (a ^ ((ω : O) ^ b)) := by
  suffices H : ∀ P, Acc (Relation.TransGen (StepR rawStep)) P → ∀ V b, P = stem ++ V → Weak V b →
      ∀ ⦃A : Pat⦄ ⦃a : O⦄, Weak A a → 1 < a → 0 < A.length →
        HasRankRaw (lay (A.length + 1) (A ++ [nodeRow 4 (slot A)]) V) (a ^ ((ω : O) ^ b)) from
    fun A a hA ha lA => (hA.omega ha lA).layer k (H _ (raw_calls_accessible k.rank).transGen V b rfl k hA ha lA)
  intro P acc
  induction acc with
  | intro P _ ih =>
  rintro V b rfl k A a hA ha lA
  set U := A ++ [nodeRow 4 (slot A)]
  have hU : Weak U (a ^ (ω : O)) := hA.omega ha lA
  have hUlen : U.length = A.length + 1 := by simp [U]
  rcases V.eq_nil_or_concat with rfl | ⟨D, t, rfl⟩
  · rw [hasRankRaw_unique k.rank StandIns.stem_rank, opow_one]
    simpa [lay, relabel] using hU.rank
  simp only [List.concat_eq_append] at *
  have v := k.valid
  rw [← List.append_assoc] at v
  rcases Form.view (rowAt_last v) (k.linked t (by simp)) with hi | ⟨r0, lo, fit, rfl⟩
  · obtain ⟨s, g⟩ := active_tags (pivot := A.length + 1) hU.valid v hi
    rw [List.append_assoc] at s
    by_cases n : (body D t).isNone = true
    · rw [if_pos n] at s g
      have kr := k.rank
      have r : HasRankRaw (stem ++ D) b := by
        cases kr with
        | del _ r => rwa [← List.append_assoc, List.dropLast_concat] at r
        | _ => simp [s] at *
      obtain ⟨c, j, e⟩ := k.prefix
      have := hasRankRaw_unique j.rank r; subst this
      refine .del g ?_
      rw [lay_snoc, List.dropLast_concat]
      exact ih _ e D _ rfl j hA ha lA
    rw [if_neg n] at s g
    obtain ⟨out, l, r, f⟩ := active_moves_at_cut (pivot := A.length + 1) hU.valid hU.stable v (Linked.cat.mp k.linked).1 hi
    obtain ⟨Q, j, q⟩ := rank_m s k.rank
    rw [← List.append_assoc, l] at j
    obtain ⟨W, o, rfl⟩ := Option.map_eq_some_iff.mp j
    have step : rawStep (stem ++ (D ++ [t])) 0 = some (stem ++ W) := by
      simp only [rawStep, s, if_true]; rw [← List.append_assoc, l, o]; rfl
    exact .trans g (by rw [r, o]; rfl) (ih _ (.single ⟨_, step⟩) W b rfl (k.child (f W o) step q) hA ha lA)
  have big : 4 ≤ (stem ++ D).length + 1 := by simp
  rcases lo.eq_or_lt with e | l
  · subst e
    obtain ⟨c, j, e⟩ := k.prefix
    have jf := j.first
    rw [slot_eq'] at jf
    rw [hasRankRaw_unique k.rank jf.rank, ← as_layer, layer_node big le_rfl]
    have hjump : jump (A.length + 1) U.length 3 = slot A := by
      rw [hUlen, jump, if_pos rfl, min_self, slot_eq]; omega
    rw [hjump]
    let TD : ℕ → Pat := fun j0 => [nodeRow 4 j0] ++ relabel (j0 - 3) (j0 - 3) D
    have hTD : ∀ ⦃A' : Pat⦄ ⦃a' : O⦄, Weak A' a' → 1 < a' → 0 < A'.length →
        Weak (A' ++ TD (slot A')) (a' ^ ((ω : O) ^ c)) := fun A' a' hA' ha' lA' => by
      have hlen' : (A' ++ [nodeRow 4 (slot A')]).length = A'.length + 1 := by simp
      have hp' : slot A' - 3 = A'.length + 1 := by rw [slot_eq]; omega
      have heq : A' ++ TD (slot A') = Product.layer (A'.length + 1) (A' ++ [nodeRow 4 (slot A')]) D := by
        simp [TD, Product.layer, hlen', hp', List.append_assoc]
      rw [heq]
      exact (hA'.omega ha' lA').layer j (ih _ e D c rfl j hA' ha' lA')
    have hshift : ∀ j0, 4 < j0 → ∀ δ, liftAt j0 δ (TD j0) = TD (j0 + δ) := fun j0 hj0 δ => by
      simp only [TD, lift_append]
      have h1 := lift_node_low (c := j0) (p := 4) (q := j0) hj0 (by omega) hj0 le_rfl δ
      have h2 := lift_relabel_pivot (p := j0 - 3) (d := j0 - 3) (j := j0) rfl le_rfl hj0 (by omega) D δ
      rw [h1, h2, show j0 - 3 + δ = j0 + δ - 3 by omega]
    have hseq : ∀ n, Weak (Product.sequence A (TD (slot A)) n) (a ^ (((ω : O) ^ c) ^ (n : O))) := fun n => by
      induction n with
      | zero => rw [sequence_zero, Nat.cast_zero, opow_zero, opow_one]; exact hA
      | succ n ihn =>
        rw [sequence_step, hshift _ (slot_gt lA), ← sequence_slot A (TD (slot A)) n, Nat.cast_succ, opow_add_one, opow_mul]
        have hgt : 1 < a ^ (((ω : O) ^ c) ^ (n : O)) :=
          one_lt_opow.mpr ⟨ha, (opow_pos _ (opow_pos _ omega0_pos)).ne'⟩
        exact hTD ihn hgt (by simp only [Product.sequence, List.length_append]; omega)
    have hclose := Weak.close (U := A) (V := TD (slot A)) (hTD hA ha lA) (by simp [TD])
      (g := fun m => a ^ (((ω : O) ^ c) ^ ((2 ^ (m + 1) : ℕ) : O))) (fun m => hseq (2 ^ (m + 1)))
    have hsup : (⨆ m : ℕ, a ^ (((ω : O) ^ c) ^ ((2 ^ (m + 1) : ℕ) : O))) = a ^ ((ω : O) ^ (c * ω)) := by
      rw [← (isNormal_opow ha).map_iSup bddAbove_of_small,
        sup_pow (one_lt_opow.mpr ⟨one_lt_omega0, j.pos.ne'⟩) (fun m => 2 ^ (m + 1)) two_big, ← opow_mul]
    rw [hsup] at hclose
    have hpat : closeAt A (TD (slot A)) =
        Product.layer (A.length + 1) U D ++ [nodeRow (slot A) ((stem ++ Product.layer (A.length + 1) U D).length + 1)] := by
      have hp : slot A - 3 = A.length + 1 := by rw [slot_eq]; omega
      have hcat : A ++ TD (slot A) = Product.layer (A.length + 1) U D := by
        simp [TD, U, Product.layer, hUlen, hp, List.append_assoc]
      unfold closeAt
      rw [hcat, slot_eq', slot_eq']
    rw [hpat] at hclose
    exact hclose.rank
  · obtain ⟨_, j, _⟩ := k.prefix
    obtain ⟨z, g⟩ := node_tags (pivot := A.length + 1) (U := U) (D := D) lo big
    obtain ⟨f, q, rfl, e, r⟩ := rank_lim z k.rank
    have H' : ∀ m, ∃ R, E (lay (A.length + 1) U (D ++ [nodeRow r0 ((stem ++ D).length + 1)])) (m + 1) = some R ∧
        HasRankRaw R (a ^ ((ω : O) ^ (f m))) := by
      intro m
      obtain ⟨W, w, o, l'⟩ := @later U D (a ^ (ω : O)) (A.length + 1) r0 hU j.valid j.linked l fit _ big (m + 1) _ (e m)
      have step : rawStep (stem ++ (D ++ [nodeRow r0 ((stem ++ D).length + 1)])) m = some (stem ++ W) := by
        simp only [rawStep, z]; rw [← w]; exact e m
      exact ⟨_, o, ih _ (.single ⟨_, step⟩) W _ rfl (k.child l' step (w ▸ r m)) hA ha lA⟩
    choose w step ranked using H'
    rw [(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small, (isNormal_opow ha).map_iSup bddAbove_of_small]
    exact .lim _ w g step ranked

/-! ### `Triv` Criterion for `fiveAt`, `WStep` Laws, and Groups 1a & 2a (6 tapes) -/

/-- Whenever `B` begins with a row `r0` satisfying `fromEnd r0.1 3 ≤ 4`, the appended `fiveAt` row
is `Triv` in every extension (since `slot A - 1 = (stem ++ A).length` indexes `r0`). -/
theorem triv_fiveAt_of_head {A B : Pat} (hA : 0 < A.length) {r0 : Row × ℕ} {B' : Pat}
    (hB : B = r0 :: B') (hfe : fromEnd r0.1 3 ≤ 4) (tail : Pat) :
    Triv (stem ++ (A ++ B) ++ [fiveAt (slot A) (slot (A ++ B))] ++ tail)
      (fiveAt (slot A) (slot (A ++ B))) := by
  have hj : 4 < slot A := slot_gt hA
  unfold Triv
  have h1 : (fiveAt (slot A) (slot (A ++ B))).1.getD ((fiveAt (slot A) (slot (A ++ B))).2 - 1) 0 = 4 := rfl
  have h2 : (fiveAt (slot A) (slot (A ++ B))).1.getD (fiveAt (slot A) (slot (A ++ B))).2 0 = slot A := rfl
  rw [h1, h2]
  have hidx : slot A - 1 = (stem ++ A).length := by
    rw [slot_eq, List.length_append]
    have : stem.length = 3 := rfl
    omega
  have hget : (stem ++ (A ++ B) ++ [fiveAt (slot A) (slot (A ++ B))] ++ tail).getD (slot A - 1) ([], 0) = r0 := by
    rw [hB, hidx]
    have heq : stem ++ (A ++ r0 :: B') ++ [fiveAt (slot A) (slot (A ++ r0 :: B'))] ++ tail =
        (stem ++ A) ++ (r0 :: (B' ++ [fiveAt (slot A) (slot (A ++ r0 :: B'))] ++ tail)) := by
      simp [List.append_assoc]
    rw [heq, List.getD_eq_getElem _ _ (by simp)]
    simp
  cases hslot : slot A with
  | zero => omega
  | succ k =>
    unfold chainXs
    rw [if_pos (by omega), show k + 1 - 1 = slot A - 1 by omega, ← hslot, hget]
    cases k with
    | zero => rfl
    | succ k' =>
      unfold chainXs
      rw [if_neg (by omega)]
      rfl

theorem step_five3 : WStep (fun j => [nodeRow 3 j, fiveAt j (j + 1)]) (fun x => x * (ω : O) ^ x) where
  shift j hj d := by
    have h1 := lift_node_low (c := j) (p := 3) (q := j) hj (by omega) (by omega) le_rfl d
    have h2 := shift_fiveAt (c := j) (j := j) (i := j + 1) hj le_rfl (by omega) d
    simp only [liftAt, List.map_cons, List.map_nil] at h1 ⊢
    rw [List.cons.injEq] at h1
    rw [h1.1, h2, show j + 1 + d = j + d + 1 by omega]
  pos _ _ := by simp
  act U x H _ l := by
    have hL := weak_layer_mul_omega H H l
    have hS := fiveAt_step (A := U) (B := [nodeRow 3 (slot U)]) l (by simp) H.first hL
      (triv_fiveAt_of_head l rfl (by show 3 ≤ 4; omega))
    simpa [slot_add, List.append_assoc] using hS
  infl x _ := le_mul_left x (opow_pos x omega0_pos)

theorem step_five4 : WStep (fun j => [nodeRow 4 j, fiveAt j (j + 1)]) (fun x => x ^ ((ω : O) ^ x)) where
  shift j hj d := by
    have h1 := lift_node_low (c := j) (p := 4) (q := j) hj (by omega) hj le_rfl d
    have h2 := shift_fiveAt (c := j) (j := j) (i := j + 1) hj le_rfl (by omega) d
    simp only [liftAt, List.map_cons, List.map_nil] at h1 ⊢
    rw [List.cons.injEq] at h1
    rw [h1.1, h2, show j + 1 + d = j + d + 1 by omega]
  pos _ _ := by simp
  act U x H hx l := by
    have hL := weak_layer_pow_omega H H hx l
    have hS := fiveAt_step (A := U) (B := [nodeRow 4 (slot U)]) l (by simp) (H.omega hx l) hL
      (triv_fiveAt_of_head l rfl (by show 4 ≤ 4; omega))
    simpa [slot_add, List.append_assoc] using hS
  infl x _ := left_le_opow x (opow_pos x omega0_pos)

theorem lim_five3_omega : lim (fun x : O => x * (ω : O) ^ x) ω = ε_ 0 := by
  refine le_antisymm (Ordinal.iSup_le fun n => ?_) ?_
  · have hlt : (fun x : O => x * (ω : O) ^ x)^[n] ω < ε_ 0 := by
      induction n with
      | zero => exact omega0_lt_epsilon 0
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact eps_mul_lt ih (eps_opow_lt (omega0_lt_epsilon 0) ih)
    exact hlt.le
  · refine epsilon_zero_le_of_omega0_opow_le ?_
    unfold lim
    rw [(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
    refine Ordinal.iSup_le fun n => ?_
    have hpos : 0 < (fun x : O => x * (ω : O) ^ x)^[n] ω := by
      induction n with
      | zero => exact omega0_pos
      | succ n ih => rw [Function.iterate_succ_apply']; exact mul_pos ih (opow_pos _ omega0_pos)
    have hle : (ω : O) ^ ((fun x : O => x * (ω : O) ^ x)^[n] ω) ≤ (fun x : O => x * (ω : O) ^ x)^[n + 1] ω := by
      rw [Function.iterate_succ_apply']
      exact le_mul_right _ hpos
    exact hle.trans (Ordinal.le_iSup (fun m => (fun x : O => x * (ω : O) ^ x)^[m] ω) (n + 1))

theorem lim_five4_omega : lim (fun x : O => x ^ ((ω : O) ^ x)) ω = ε_ 0 := by
  refine le_antisymm (Ordinal.iSup_le fun n => ?_) ?_
  · have hlt : (fun x : O => x ^ ((ω : O) ^ x))^[n] ω < ε_ 0 := by
      induction n with
      | zero => exact omega0_lt_epsilon 0
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact eps_opow_lt ih (eps_opow_lt (omega0_lt_epsilon 0) ih)
    exact hlt.le
  · refine epsilon_zero_le_of_omega0_opow_le ?_
    unfold lim
    rw [(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
    refine Ordinal.iSup_le fun n => ?_
    have hgt : 1 < (fun x : O => x ^ ((ω : O) ^ x))^[n] ω := by
      induction n with
      | zero => exact one_lt_omega0
      | succ n ih => rw [Function.iterate_succ_apply']; exact one_lt_opow.mpr ⟨ih, (opow_pos _ omega0_pos).ne'⟩
    have hle : (ω : O) ^ ((fun x : O => x ^ ((ω : O) ^ x))^[n] ω) ≤ (fun x : O => x ^ ((ω : O) ^ x))^[n + 1] ω := by
      rw [Function.iterate_succ_apply']
      exact right_le_opow _ hgt
    exact hle.trans (Ordinal.le_iSup (fun m => (fun x : O => x ^ ((ω : O) ^ x))^[m] ω) (n + 1))

/-- Explicit `OrdE` stand-in of rank `ε_ 0`: `head1 [stub 5, nodeRow 5 6]`. -/
def standInEps0 : Pat := head1 [BOGainMultiplication.stub 5, nodeRow 5 6]

theorem standInEps0_inE : OrdE standInEps0 :=
  BlkE.ordE (.app one_in (.cap .self) (by decide))

theorem standInEps0_rank : HasRankRaw standInEps0 (ε_ 0) := by
  have h := (law_self.cap.act one_block (by decide)).rank
  rw [lim_self le_rfl, end_omega] at h
  have hpat : stem ++ (oneRow ++ OutsideFour.cap (fun j => [BOGainMultiplication.stub j]) (slot oneRow)) = standInEps0 := by decide
  rwa [hpat] at h

/-- Group 1a limit tape `L2` has exact rank `ε_ 0`. -/
def L2 : Pat := head1 [nodeRow 3 5, fiveAt 5 6, nodeRow 5 7]

theorem L2_rank : HasRankRaw L2 (ε_ 0) := by
  have h := (step_five3.close one_weak one_lt_omega0 (by decide)).rank
  rw [lim_five3_omega] at h
  have hpat : stem ++ closeAt oneRow [nodeRow 3 (slot oneRow), fiveAt (slot oneRow) (slot oneRow + 1)] = L2 := by decide
  rwa [hpat] at h

/-- Group 2a limit tape `L6` has exact rank `ε_ 0`. -/
def L6 : Pat := head1 [nodeRow 4 5, fiveAt 5 6, nodeRow 5 7]

theorem L6_rank : HasRankRaw L6 (ε_ 0) := by
  have h := (step_five4.close one_weak one_lt_omega0 (by decide)).rank
  rw [lim_five4_omega] at h
  have hpat : stem ++ closeAt oneRow [nodeRow 4 (slot oneRow), fiveAt (slot oneRow) (slot oneRow + 1)] = L6 := by decide
  rwa [hpat] at h

/-! ## Section 3: Relational `WBound` Layer Theorem & Veblen Tower (Groups 1b & 2b — 7 tapes) -/

/-- A step `T` whose rank action on any nonempty weak block `U` of rank `x > 1` is inflationary,
bounded by `f (α + 1)` whenever `x ≤ f α`, and whose first row has `fromEnd _ 3 ≤ 4`. -/
structure WBound (T : ℕ → Pat) (f : O → O) : Prop where
  shift : ∀ j, 4 < j → ∀ d, liftAt j d (T j) = T (j + d)
  pos : ∀ j, 4 < j → 0 < (T j).length
  head_low : ∀ j, 4 < j → ∃ r0 B', T j = r0 :: B' ∧ fromEnd r0.1 3 ≤ 4
  act : ∀ ⦃U x⦄, Weak U x → 1 < x → 0 < U.length →
    ∃ y, Weak (U ++ T (slot U)) y ∧ x ≤ y ∧ ∀ α, x ≤ f α → y ≤ f (α + 1)

theorem WStep.toWBound {T : ℕ → Pat} {F f : O → O} (s : WStep T F)
    (hhead : ∀ j, 4 < j → ∃ r0 B', T j = r0 :: B' ∧ fromEnd r0.1 3 ≤ 4)
    (hFb : ∀ α x, x ≤ f α → F x ≤ f (α + 1)) : WBound T f where
  shift := s.shift
  pos := s.pos
  head_low := hhead
  act _ x hU hx lU := ⟨F x, s.act hU hx lU, s.infl x hx, fun α hα => hFb α x hα⟩

/-- **General `WBound` layer theorem**: given `WBound T f` (`f` monotone) and `Weak V b`,
placing `V` at pivot `A.length + 1` after `A ++ T (slot A)` produces a weak block whose rank `y`
satisfies `a ≤ y` and `∀ α, a ≤ f α → y ≤ f (α + b)`. -/
theorem wbound_layer {T : ℕ → Pat} {f : O → O} (s : WBound T f) (hf : Monotone f)
    {V : Pat} {b : O} (k : Weak V b) :
    ∀ ⦃A : Pat⦄ ⦃a : O⦄, Weak A a → 1 < a → 0 < A.length →
      ∃ y, Weak (Product.layer (A.length + 1) (A ++ T (slot A)) V) y ∧
        a ≤ y ∧ ∀ α, a ≤ f α → y ≤ f (α + b) := by
  suffices H : ∀ P, Acc (Relation.TransGen (StepR rawStep)) P → ∀ V b, P = stem ++ V → Weak V b →
      ∀ ⦃A : Pat⦄ ⦃a : O⦄, Weak A a → 1 < a → 0 < A.length →
        ∃ y, HasRankRaw (lay (A.length + 1) (A ++ T (slot A)) V) y ∧
          a ≤ y ∧ ∀ α, a ≤ f α → y ≤ f (α + b) by
    intro A a hA ha lA
    obtain ⟨u, hU, _, _⟩ := s.act hA ha lA
    obtain ⟨y, hy, hay, hbd⟩ := H _ (raw_calls_accessible k.rank).transGen V b rfl k hA ha lA
    exact ⟨y, hU.layer k hy, hay, hbd⟩
  intro P acc
  induction acc with
  | intro P _ ih =>
  rintro V b rfl k A a hA ha lA
  obtain ⟨u, hU, hau, hUbd⟩ := s.act hA ha lA
  set U := A ++ T (slot A)
  rcases V.eq_nil_or_concat with rfl | ⟨D, t, rfl⟩
  · rw [hasRankRaw_unique k.rank StandIns.stem_rank]
    exact ⟨u, by simpa [lay, relabel] using hU.rank, hau, hUbd⟩
  simp only [List.concat_eq_append] at *
  have v := k.valid
  rw [← List.append_assoc] at v
  rcases Form.view (rowAt_last v) (k.linked t (by simp)) with hi | ⟨r0, lo, fit, rfl⟩
  · obtain ⟨hs, g⟩ := active_tags (pivot := A.length + 1) hU.valid v hi
    rw [List.append_assoc] at hs
    by_cases n : (body D t).isNone = true
    · rw [if_pos n] at hs g
      have kr := k.rank
      have r : HasRankRaw (stem ++ D) b := by
        cases kr with
        | del _ r => rwa [← List.append_assoc, List.dropLast_concat] at r
        | _ => simp [hs] at *
      obtain ⟨c, j, e⟩ := k.prefix
      have := hasRankRaw_unique j.rank r; subst this
      obtain ⟨y, hy, hay, hbd⟩ := ih _ e D _ rfl j hA ha lA
      exact ⟨y, .del g (by rw [lay_snoc, List.dropLast_concat]; exact hy), hay, hbd⟩
    · rw [if_neg n] at hs g
      obtain ⟨out, l, r, fW⟩ := active_moves_at_cut (pivot := A.length + 1) hU.valid hU.stable v (Linked.cat.mp k.linked).1 hi
      obtain ⟨Q, j, q⟩ := rank_m hs k.rank
      rw [← List.append_assoc, l] at j
      obtain ⟨W, o, rfl⟩ := Option.map_eq_some_iff.mp j
      have step : rawStep (stem ++ (D ++ [t])) 0 = some (stem ++ W) := by
        simp only [rawStep, hs, if_true]; rw [← List.append_assoc, l, o]; rfl
      obtain ⟨y, hy, hay, hbd⟩ := ih _ (.single ⟨_, step⟩) W b rfl (k.child (fW W o) step q) hA ha lA
      exact ⟨y, .trans g (by rw [r, o]; rfl) hy, hay, hbd⟩
  have big : 4 ≤ (stem ++ D).length + 1 := by simp
  rcases lo.eq_or_lt with e | l
  · subst e
    obtain ⟨c, j, e⟩ := k.prefix
    have jf := j.first
    rw [slot_eq'] at jf
    rw [hasRankRaw_unique k.rank jf.rank]
    have hTpos : 0 < (T (slot A)).length := s.pos _ (slot_gt lA)
    have hjump : jump (A.length + 1) U.length 3 = slot A := by
      rw [jump, if_pos rfl, show min (A.length + 1) U.length = A.length + 1 by simp [U]; omega, slot_eq]; omega
    let TD : ℕ → Pat := fun j0 => T j0 ++ relabel (j0 - 3) (j0 - 4 + (T j0).length) D
    have hshift : ∀ j0, 4 < j0 → ∀ δ, liftAt j0 δ (TD j0) = TD (j0 + δ) := fun j0 hj0 δ => by
      have h1 := s.shift j0 hj0 δ
      have hlen : (T (j0 + δ)).length = (T j0).length := by rw [← h1, Above.lift_len]
      have hTpos0 : 0 < (T j0).length := s.pos j0 hj0
      simp only [TD, lift_append, h1, hlen]
      congr 1
      have h2 := lift_relabel_pivot (p := j0 - 3) (d := j0 - 4 + (T j0).length) (j := j0)
        rfl (by omega) hj0 (by omega) D δ
      rw [h2]; congr 1 <;> omega
    have hTD : ∀ ⦃A' : Pat⦄ ⦃a' : O⦄, Weak A' a' → 1 < a' → 0 < A'.length →
        ∃ y, Weak (A' ++ TD (slot A')) y ∧ a' ≤ y ∧ ∀ α, a' ≤ f α → y ≤ f (α + c) := fun A' a' hA' ha' lA' => by
      obtain ⟨u', hU', _, _⟩ := s.act hA' ha' lA'
      obtain ⟨y, hy, hay, hbd⟩ := ih _ e D c rfl j hA' ha' lA'
      have hU'len : (A' ++ T (slot A')).length = slot A' - 4 + (T (slot A')).length := by
        rw [List.length_append, slot_eq]; omega
      have hp' : slot A' - 3 = A'.length + 1 := by rw [slot_eq]; omega
      have heq : A' ++ TD (slot A') = Product.layer (A'.length + 1) (A' ++ T (slot A')) D := by
        simp [TD, Product.layer, hU'len, hp', List.append_assoc]
      rw [heq]
      exact ⟨y, hU'.layer j hy, hay, hbd⟩
    have hseq : ∀ n : ℕ, ∃ y, Weak (Product.sequence A (TD (slot A)) n) y ∧
        a ≤ y ∧ ∀ α, a ≤ f α → y ≤ f (α + c * (n : O)) := fun n => by
      induction n with
      | zero =>
        exact ⟨a, by rw [sequence_zero]; exact hA, le_rfl, fun α hα => by simpa using hα⟩
      | succ n ihn =>
        obtain ⟨yn, hyn, hayn, hbdn⟩ := ihn
        obtain ⟨yn1, hyn1, hyyn, hbdn1⟩ := hTD hyn (ha.trans_le hayn) (by simp only [Product.sequence, List.length_append]; omega)
        refine ⟨yn1, ?_, hayn.trans hyyn, fun α hα => ?_⟩
        · rw [sequence_step, hshift _ (slot_gt lA), ← sequence_slot A (TD (slot A)) n]
          exact hyn1
        · rw [Nat.cast_succ, mul_add_one, ← add_assoc]
          exact hbdn1 (α + c * (n : O)) (hbdn α hα)
    choose seqY hseqW hseqGe hseqBd using hseq
    have h1 : A ++ TD (slot A) = Product.sequence A (TD (slot A)) 1 := by
      rw [sequence_step, sequence_zero, Nat.mul_zero]
      have h0 : liftAt (slot A) 0 (TD (slot A)) = TD (slot A) := by
        simpa using hshift (slot A) (slot_gt lA) 0
      rw [h0]
    have hclose := Weak.close (U := A) (V := TD (slot A)) (h1 ▸ hseqW 1)
      (by simp only [TD, List.length_append]; omega) (g := fun m => seqY (2 ^ (m + 1))) (fun m => hseqW (2 ^ (m + 1)))
    have hpat : closeAt A (TD (slot A)) =
        Product.layer (A.length + 1) U D ++ [nodeRow (slot A) ((stem ++ Product.layer (A.length + 1) U D).length + 1)] := by
      have hUlen : U.length = slot A - 4 + (T (slot A)).length := by
        simp [U, List.length_append, slot_eq]
      have hp : slot A - 3 = A.length + 1 := by rw [slot_eq]; omega
      have hcat : A ++ TD (slot A) = Product.layer (A.length + 1) U D := by
        simp [TD, U, Product.layer, hUlen, hp, List.append_assoc]
      unfold closeAt
      rw [hcat, slot_eq', slot_eq']
    rw [hpat] at hclose
    refine ⟨⨆ m : ℕ, seqY (2 ^ (m + 1)), ?_,
      (hseqGe (2 ^ 1)).trans (Ordinal.le_iSup (fun m => seqY (2 ^ (m + 1))) 0),
      fun α hα => Ordinal.iSup_le fun m =>
        (hseqBd (2 ^ (m + 1)) α hα).trans (hf (add_le_add_right (mul_le_mul_right (natCast_lt_omega0 _).le c) α))⟩
    rw [← as_layer, layer_node big le_rfl, hjump]
    exact hclose.rank
  · obtain ⟨_, j, _⟩ := k.prefix
    obtain ⟨z, g⟩ := node_tags (pivot := A.length + 1) (U := U) (D := D) lo big
    obtain ⟨fn, q, rfl, e, r⟩ := rank_lim z k.rank
    have H' : ∀ m, ∃ R y, E (lay (A.length + 1) U (D ++ [nodeRow r0 ((stem ++ D).length + 1)])) (m + 1) = some R ∧
        HasRankRaw R y ∧ a ≤ y ∧ ∀ α, a ≤ f α → y ≤ f (α + fn m) := by
      intro m
      obtain ⟨W, w, o, l'⟩ := @later U D u (A.length + 1) r0 hU j.valid j.linked l fit _ big (m + 1) _ (e m)
      have step : rawStep (stem ++ (D ++ [nodeRow r0 ((stem ++ D).length + 1)])) m = some (stem ++ W) := by
        simp only [rawStep, z]; rw [← w]; exact e m
      obtain ⟨y, hy, hay, hbd⟩ := ih _ (.single ⟨_, step⟩) W _ rfl (k.child l' step (w ▸ r m)) hA ha lA
      exact ⟨_, y, o, hy, hay, hbd⟩
    choose Rm ym step ranked hge hbd using H'
    exact ⟨⨆ m : ℕ, ym m, .lim _ Rm g step ranked,
      (hge 0).trans (Ordinal.le_iSup ym 0),
      fun α hα => Ordinal.iSup_le fun m => (hbd m α hα).trans (hf (add_le_add_right (Ordinal.le_iSup fn m) α))⟩

/-! ### Finite Veblen Sections Below `Γ_0 = stage εF 1 0 < height εF` -/

/-- The `k`-th finite Veblen section over `εF`. -/
noncomputable def phi (k : ℕ) : O → O := Sec 0 εF (k : O)

theorem phi_zero : phi 0 = εF := by
  ext a
  simp [phi, sec_zero_coef]

theorem phi_normal (k : ℕ) : IsNormal (phi k) :=
  sec_normal 0 epsilon_jump.normal (epsilon_pos 0) (k : O)

theorem phi_fix (k : ℕ) (α : O) : phi k (phi (k + 1) α) = phi (k + 1) α := by
  have h := sec_fix 0 epsilon_jump.normal (epsilon_pos 0)
    (a := ((k + 1 : ℕ) : O)) (b := (k : O)) (by exact_mod_cast Nat.lt_succ_self k) ⟨α, rfl⟩
  exact h.1

theorem phi_add_lt (k : ℕ) (α x y : O) (hx : x < phi k α) (hy : y < phi k α) : x + y < phi k α := by
  unfold phi at hx hy ⊢
  obtain ⟨c, hc⟩ := range_sec_base 0 epsilon_jump.normal (epsilon_pos 0) (a := (k : O)) ⟨α, rfl⟩
  rw [← hc] at hx hy ⊢
  have p := isPrincipal_add_omega0_opow (ε_ c)
  rw [omega0_opow_epsilon] at p
  exact p hx hy

/-- `Γ_0 = stage εF 1 0` lies strictly below `height εF` and fixes every finite section `phi k`. -/
noncomputable def gamma0 : O := stage εF 1 0

theorem gamma0_lt_height : gamma0 < height εF := by
  have h0 : (0 : O) < height εF := zero_lt_one.trans one_low
  have hfix : stage εF 1 (height εF) = height εF := height_fixes epsilon_jump 1
  exact ((support epsilon_jump 1).normal.strictMono h0).trans_eq hfix

theorem phi_lt_gamma0 (k : ℕ) (α : O) (hα : α < gamma0) : phi k α < gamma0 := by
  have hmem : gamma0 ∈ Set.range (largeOn εF) := ⟨0, rfl⟩
  have hfa : FixAll gamma0 εF gamma0 := (large_mem epsilon_jump.normal epsilon_jump.eps).mp hmem
  have hpos : 0 < gamma0 := (epsilon_pos 0).trans_le (stage_mono epsilon_jump (show 0 ≤ 1 by omega) 0)
  have hdiag : Diag 0 εF gamma0 = gamma0 := hfa.2 0 hpos
  have hsec : gamma0 ∈ Set.range (Sec 0 εF gamma0) :=
    (diag_eq_self_iff 0 epsilon_jump.normal (epsilon_pos 0) hpos).mp hdiag
  have hkg : (k : O) < gamma0 := by
    have hω : (ω : O) < gamma0 := (omega0_lt_epsilon 0).trans_le (stage_mono epsilon_jump (show 0 ≤ 1 by omega) 0)
    exact (natCast_lt_omega0 k).trans hω
  have hfix : phi k gamma0 = gamma0 := (sec_fix 0 epsilon_jump.normal (epsilon_pos 0) hkg hsec).1
  exact ((phi_normal k).strictMono hα).trans_eq hfix

/-- **Inductive step for `fiveAt`**: appending `fiveAt j (j + (T j).length)` advances the Veblen bound
from `phi k` to `phi (k + 1)`. -/
theorem WBound.fiveSucc {k : ℕ} {T : ℕ → Pat} (s : WBound T (phi k)) :
    WBound (fun j => T j ++ [fiveAt j (j + (T j).length)]) (phi (k + 1)) where
  shift j hj d := by
    have h1 := s.shift j hj d
    have hlen : (T (j + d)).length = (T j).length := by rw [← h1, Above.lift_len]
    have hpos := s.pos j hj
    rw [lift_append, h1, hlen]
    simp only [liftAt, List.map_cons, List.map_nil]
    rw [shift_fiveAt hj le_rfl (by omega) d, show j + (T j).length + d = j + d + (T j).length by omega]
  pos _ _ := by simp
  head_low j hj := by
    obtain ⟨r0, B', hT, hfe⟩ := s.head_low j hj
    exact ⟨r0, B' ++ [fiveAt j (j + (T j).length)], by rw [hT, List.cons_append], hfe⟩
  act A a hA ha lA := by
    obtain ⟨u, hU, _, _⟩ := s.act hA ha lA
    obtain ⟨y, hL, hay, hbd⟩ := wbound_layer s (phi_normal k).monotone hA hA ha lA
    obtain ⟨r0, B', hT, hfe⟩ := s.head_low _ (slot_gt lA)
    have hS := fiveAt_step (A := A) (B := T (slot A)) lA (s.pos _ (slot_gt lA)) hU hL
      (triv_fiveAt_of_head lA hT hfe)
    refine ⟨y, by simpa [slot_add, List.append_assoc] using hS, hay, fun α hα => ?_⟩
    have hlt : a < phi (k + 1) (α + 1) := hα.trans_lt ((phi_normal (k + 1)).strictMono (lt_add_one α))
    have h1 : y ≤ phi k (a + a) := hbd a (phi_normal k).strictMono.le_apply
    have h2 : a + a < phi (k + 1) (α + 1) := phi_add_lt (k + 1) (α + 1) a a hlt hlt
    exact h1.trans (((phi_normal k).strictMono h2).trans_eq (phi_fix k (α + 1))).le

/-! ### Closing `L3` (Group 1b, 3 tapes) and `L7` (Group 2b, 4 tapes) Below `gamma0 < height εF` -/

/-- `T` followed by `k` copies of `fiveAt` anchored at `j`. -/
def fiveTower (T : ℕ → Pat) : ℕ → ℕ → Pat
  | 0, j => T j
  | k + 1, j => fiveTower T k j ++ [fiveAt j (j + (fiveTower T k j).length)]

theorem WBound.fiveTower {T : ℕ → Pat} (s : WBound T (phi 0)) :
    ∀ k : ℕ, WBound (GeminiCrossRootStandIns19.fiveTower T k) (phi k)
  | 0 => s
  | k + 1 => (s.fiveTower k).fiveSucc

theorem step_five3_bound : WBound (fun j => [nodeRow 3 j, fiveAt j (j + 1)]) (phi 0) :=
  WStep.toWBound step_five3
    (fun j _ => ⟨nodeRow 3 j, [fiveAt j (j + 1)], rfl, by show 3 ≤ 4; omega⟩)
    fun α x hx => by
      rw [phi_zero] at hx ⊢
      have hlt : x < ε_ (α + 1) := hx.trans_lt (eps_mono (lt_add_one α))
      exact (eps_mul_lt hlt (eps_opow_lt (omega0_lt_epsilon _) hlt)).le

theorem step_five4_bound : WBound (fun j => [nodeRow 4 j, fiveAt j (j + 1)]) (phi 0) :=
  WStep.toWBound step_five4
    (fun j _ => ⟨nodeRow 4 j, [fiveAt j (j + 1)], rfl, by show 4 ≤ 4; omega⟩)
    fun α x hx => by
      rw [phi_zero] at hx ⊢
      have hlt : x < ε_ (α + 1) := hx.trans_lt (eps_mono (lt_add_one α))
      exact (eps_opow_lt hlt (eps_opow_lt (omega0_lt_epsilon _) hlt)).le

theorem fiveTower_seq (p : ℕ) (n : ℕ) :
    Product.sequence (oneRow ++ [nodeRow p 5]) [fiveAt 5 6] (n + 1) =
      oneRow ++ fiveTower (fun j => [nodeRow p j, fiveAt j (j + 1)]) n 5 := by
  induction n with
  | zero =>
    rw [sequence_step, sequence_zero]
    have hslot : slot (oneRow ++ [nodeRow p 5]) = 6 := rfl
    rw [hslot, Nat.mul_zero]
    simp only [fiveTower, liftAt, List.map_cons, List.map_nil, List.append_assoc]
    rw [shift_fiveAt_low (c := 6) (j := 5) (i := 6) (by omega) (by omega) le_rfl 0]
    rfl
  | succ n ih =>
    rw [sequence_step, ih]
    have hlen : (fiveTower (fun j => [nodeRow p j, fiveAt j (j + 1)]) n 5).length = n + 2 := by
      clear ih
      induction n with
      | zero => rfl
      | succ m ihm => simp [fiveTower, ihm]
    have hslot : slot (oneRow ++ [nodeRow p 5]) = 6 := rfl
    rw [hslot, List.length_singleton, Nat.one_mul]
    simp only [fiveTower, hlen, liftAt, List.map_cons, List.map_nil, List.append_assoc]
    rw [shift_fiveAt_low (c := 6) (j := 5) (i := 6) (by omega) (by omega) le_rfl (n + 1),
      show 6 + (n + 1) = 5 + (n + 2) by omega]

/-- Group 1b limit tape `L3` is weak-ranked with rank `≤ gamma0 < height εF`. -/
def L3 : Pat := head1 [nodeRow 3 5, fiveAt 5 6, nodeRow 6 7]

theorem L3_low : ∃ x, HasRankRaw L3 x ∧ x < height εF := by
  have h1 : ∀ n : ℕ, ∃ y, Weak (Product.sequence (oneRow ++ [nodeRow 3 5]) [fiveAt 5 6] (n + 1)) y ∧ y < gamma0 := by
    intro n
    rw [fiveTower_seq 3 n]
    obtain ⟨y, hy, _, hbd⟩ := (step_five3_bound.fiveTower n).act one_weak one_lt_omega0 (by decide)
    refine ⟨y, hy, ?_⟩
    have hω : (ω : O) ≤ phi n 0 := by
      unfold phi
      obtain ⟨c, hc⟩ := range_sec_base 0 epsilon_jump.normal (epsilon_pos 0) (a := (n : O)) ⟨0, rfl⟩
      rw [← hc]; exact (omega0_lt_epsilon c).le
    have h1lt : (1 : O) < gamma0 := one_lt_omega0.trans ((omega0_lt_epsilon 0).trans_le (stage_mono epsilon_jump (show 0 ≤ 1 by omega) 0))
    exact (hbd 0 hω).trans_lt (by simpa using phi_lt_gamma0 n 1 h1lt)
  choose yn hyn hlt using h1
  have hbase : Weak (oneRow ++ [nodeRow 3 5] ++ [fiveAt 5 6]) (yn 0) := by
    simpa [fiveTower_seq 3 0, fiveTower, List.append_assoc] using hyn 0
  have hclose := Weak.close (U := oneRow ++ [nodeRow 3 5]) (V := [fiveAt 5 6]) hbase (by simp)
    (g := fun m => yn (2 ^ (m + 1) - 1))
    (fun m => by
      have hpos : 2 ^ (m + 1) - 1 + 1 = 2 ^ (m + 1) := Nat.sub_add_cancel (Nat.one_le_two_pow)
      simpa [hpos] using hyn (2 ^ (m + 1) - 1))
  have hle : (⨆ m : ℕ, yn (2 ^ (m + 1) - 1)) ≤ gamma0 := Ordinal.iSup_le fun m => (hlt _).le
  have hpat : stem ++ closeAt (oneRow ++ [nodeRow 3 5]) [fiveAt 5 6] = L3 := by decide
  exact ⟨_, hpat ▸ hclose.rank, hle.trans_lt gamma0_lt_height⟩

/-- Group 2b limit tape `L7` is weak-ranked with rank `≤ gamma0 < height εF`. -/
def L7 : Pat := head1 [nodeRow 4 5, fiveAt 5 6, nodeRow 6 7]

theorem L7_low : ∃ x, HasRankRaw L7 x ∧ x < height εF := by
  have h1 : ∀ n : ℕ, ∃ y, Weak (Product.sequence (oneRow ++ [nodeRow 4 5]) [fiveAt 5 6] (n + 1)) y ∧ y < gamma0 := by
    intro n
    rw [fiveTower_seq 4 n]
    obtain ⟨y, hy, _, hbd⟩ := (step_five4_bound.fiveTower n).act one_weak one_lt_omega0 (by decide)
    refine ⟨y, hy, ?_⟩
    have hω : (ω : O) ≤ phi n 0 := by
      unfold phi
      obtain ⟨c, hc⟩ := range_sec_base 0 epsilon_jump.normal (epsilon_pos 0) (a := (n : O)) ⟨0, rfl⟩
      rw [← hc]; exact (omega0_lt_epsilon c).le
    have h1lt : (1 : O) < gamma0 := one_lt_omega0.trans ((omega0_lt_epsilon 0).trans_le (stage_mono epsilon_jump (show 0 ≤ 1 by omega) 0))
    exact (hbd 0 hω).trans_lt (by simpa using phi_lt_gamma0 n 1 h1lt)
  choose yn hyn hlt using h1
  have hbase : Weak (oneRow ++ [nodeRow 4 5] ++ [fiveAt 5 6]) (yn 0) := by
    simpa [fiveTower_seq 4 0, fiveTower, List.append_assoc] using hyn 0
  have hclose := Weak.close (U := oneRow ++ [nodeRow 4 5]) (V := [fiveAt 5 6]) hbase (by simp)
    (g := fun m => yn (2 ^ (m + 1) - 1))
    (fun m => by
      have hpos : 2 ^ (m + 1) - 1 + 1 = 2 ^ (m + 1) := Nat.sub_add_cancel (Nat.one_le_two_pow)
      simpa [hpos] using hyn (2 ^ (m + 1) - 1))
  have hle : (⨆ m : ℕ, yn (2 ^ (m + 1) - 1)) ≤ gamma0 := Ordinal.iSup_le fun m => (hlt _).le
  have hpat : stem ++ closeAt (oneRow ++ [nodeRow 4 5]) [fiveAt 5 6] = L7 := by decide
  exact ⟨_, hpat ▸ hclose.rank, hle.trans_lt gamma0_lt_height⟩

/-! ## Section 4: Master Theorems for 14 of the 19 Open 7-Row Tapes -/

theorem via_eps0 {P L : Pat} (n : ℕ) (e : fives n P = L) (h : HasRankRaw L (ε_ 0)) :
    HasRankRaw P (ε_ 0) :=
  fives_rank n P (e ▸ h)

theorem via_low {P L : Pat} (n : ℕ) (e : fives n P = L) (h : ∃ x, HasRankRaw L x ∧ x < height εF) :
    ∃ Q x, OrdE Q ∧ HasRankRaw P x ∧ HasRankRaw Q x := by
  obtain ⟨x, rL, hx⟩ := h
  obtain ⟨Q, hQ, rQ⟩ := ordE_ranks.mpr hx
  exact ⟨Q, x, hQ, fives_rank n P (e ▸ rL), rQ⟩

/-- The 6 open 7-row tapes of Groups 1a and 2a, all with exact rank `ε_ 0` and explicit stand-in `standInEps0`. -/
def eps0Tapes : List Pat :=
  [([0, 1, 2, 5, 7, 8], 3), ([3, 4, 5, 7, 8], 2), ([3, 4, 5, 6, 7, 8], 2)].map
    (fun r => head1 [nodeRow 3 5, fiveAt 5 6, r]) ++
  [([0, 1, 2, 5, 7, 8], 3), ([4, 5, 7, 8], 1), ([3, 4, 5, 7, 8], 2)].map
    (fun r => head1 [nodeRow 4 5, fiveAt 5 6, r])

/-- All 6 tapes of Groups 1a & 2a have 7 rows, are valid, lie outside `OrdE`, and have exact rank `ε_ 0`
(matching `standInEps0 ∈ OrdE`). -/
theorem same_rank_eps0_6 :
    eps0Tapes.length = 6 ∧
    ∀ P ∈ eps0Tapes, P.length = 7 ∧ Valid P ∧ ¬ OrdE P ∧
      OrdE standInEps0 ∧ HasRankRaw P (ε_ 0) ∧ HasRankRaw standInEps0 (ε_ 0) := by
  refine ⟨by decide, fun P m => ⟨?_, ?_, ?_, standInEps0_inE, ?_, standInEps0_rank⟩⟩
  · exact (by decide : ∀ P ∈ eps0Tapes, P.length = 7) P m
  · exact valid_iff_syntax.mpr ((by decide +kernel : ∀ P ∈ eps0Tapes, OmegaLinedSeeds.patternSyntax P = true) P m)
  · obtain ⟨k, _, h⟩ := (by decide +kernel : ∀ P ∈ eps0Tapes, ∃ k ∈ [6, 8, 10], OrdETest.inET k P = some false) P m
    exact OrdETest.noE h
  · simp only [eps0Tapes, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    · exact L2_rank
    · exact via_eps0 60 (by decide +kernel) L2_rank
    · exact via_eps0 60 (by decide +kernel) L2_rank
    · exact L6_rank
    · exact via_eps0 60 (by decide +kernel) L6_rank
    · exact via_eps0 60 (by decide +kernel) L6_rank

/-- All 14 resolved open 7-row tapes (Group 0A: 1; Group 1a: 3; Group 2a: 3; Group 1b: 3; Group 2b: 4). -/
def resolved14 : List Pat :=
  [tape0A] ++
  eps0Tapes ++
  [([0, 1, 2, 6, 7, 8], 3), ([3, 5, 6, 7, 8], 2), ([3, 4, 5, 6, 7, 8], 3)].map
    (fun r => head1 [nodeRow 3 5, fiveAt 5 6, r]) ++
  [([0, 1, 2, 6, 7, 8], 3), ([4, 5, 6, 7, 8], 2), ([3, 4, 5, 6, 7, 8], 2), ([3, 4, 5, 6, 7, 8], 3)].map
    (fun r => head1 [nodeRow 4 5, fiveAt 5 6, r])

/-- **Fourteen of the 19 open 7-row linked tapes outside `OrdG` are valid, lie outside `OrdE`,
and have the rank of a tape in `OrdE`.** -/
theorem same_rank_14 :
    resolved14.length = 14 ∧
    ∀ P ∈ resolved14, P.length = 7 ∧ Valid P ∧ ¬ OrdE P ∧
      ∃ Q x, OrdE Q ∧ HasRankRaw P x ∧ HasRankRaw Q x := by
  refine ⟨by decide, fun P m => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (by decide : ∀ P ∈ resolved14, P.length = 7) P m
  · exact valid_iff_syntax.mpr ((by decide +kernel : ∀ P ∈ resolved14, OmegaLinedSeeds.patternSyntax P = true) P m)
  · obtain ⟨k, _, h⟩ := (by decide +kernel : ∀ P ∈ resolved14, ∃ k ∈ [6, 8, 10], OrdETest.inET k P = some false) P m
    exact OrdETest.noE h
  · simp only [resolved14, eps0Tapes, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨Q, hQ, rP, rQ⟩ := tape0A_spec
      exact ⟨Q, _, hQ, rP, rQ⟩
    · exact ⟨standInEps0, ε_ 0, standInEps0_inE, L2_rank, standInEps0_rank⟩
    · exact ⟨standInEps0, ε_ 0, standInEps0_inE, via_eps0 60 (by decide +kernel) L2_rank, standInEps0_rank⟩
    · exact ⟨standInEps0, ε_ 0, standInEps0_inE, via_eps0 60 (by decide +kernel) L2_rank, standInEps0_rank⟩
    · exact ⟨standInEps0, ε_ 0, standInEps0_inE, L6_rank, standInEps0_rank⟩
    · exact ⟨standInEps0, ε_ 0, standInEps0_inE, via_eps0 60 (by decide +kernel) L6_rank, standInEps0_rank⟩
    · exact ⟨standInEps0, ε_ 0, standInEps0_inE, via_eps0 60 (by decide +kernel) L6_rank, standInEps0_rank⟩
    · exact via_low 0 rfl L3_low
    · exact via_low 60 (by decide +kernel) L3_low
    · exact via_low 60 (by decide +kernel) L3_low
    · exact via_low 0 rfl L7_low
    · exact via_low 60 (by decide +kernel) L7_low
    · exact via_low 60 (by decide +kernel) L7_low
    · exact via_low 60 (by decide +kernel) L7_low

end LogicUnity.CrossRepo.GeminiCrossRootStandIns19
#print axioms LogicUnity.CrossRepo.GeminiCrossRootStandIns19.tape0A_spec
#print axioms LogicUnity.CrossRepo.GeminiCrossRootStandIns19.weak_layer_mul_omega
#print axioms LogicUnity.CrossRepo.GeminiCrossRootStandIns19.weak_layer_pow_omega
#print axioms LogicUnity.CrossRepo.GeminiCrossRootStandIns19.wbound_layer
#print axioms LogicUnity.CrossRepo.GeminiCrossRootStandIns19.same_rank_eps0_6
#print axioms LogicUnity.CrossRepo.GeminiCrossRootStandIns19.same_rank_14

