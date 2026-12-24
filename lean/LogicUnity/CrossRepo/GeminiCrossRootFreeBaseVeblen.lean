import LogicUnity.CrossRepo.RoadCrossRootWqoOpen

/-!
# CROSS-ROOT: higher Veblen bases, fixed-point laws, and `φ(ω, 0)` below `coreBound`

Advances `RoadCrossRootWqoOpen` (`BasesBelow`, `FixedBelow`, `SuccAll`, `core_entries`)
past every finite Veblen level `φ(k + 1, ·)` up to `phiOmega = ⨆ k, φ(k + 1, 0) = φ(ω, 0)`,
using the 2-hop witness `phiOmegaTape = [nodeRow 3 4, stub 5, back 5 6, nodeRow 6 7]`
reached from `stem ++ factorRows` (and from its 0-th child).
-/

set_option maxHeartbeats 2000000

namespace LogicUnity.CrossRepo.GeminiCrossRootFreeBaseVeblen

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawPointerWords RawStableFrontier RawCallOrder RawLiteralReach
open RawRankCutCertificates RawAffineTransient RawTransientClosure
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot.Calc RoadCrossRoot.Compose
open RoadCrossRoot.Walk RoadCrossRoot.Calc.Gen RoadCrossRoot.Open
open DotCrossRootGapScalar DotCrossRootGapLift DotCrossRootGapEmit
open Alexander313.Carlson (coreBound)
open BOGainMultiplication (stub)
open Order (IsNormal IsSuccLimit)
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-! ## Part 1: Finite Veblen hierarchy `fVeb` and `phiOmega` -/

/-- Finite Veblen functions: `fVeb 0 = ε`, `fVeb 1 = ζ`, `fVeb (k + 1) = deriv (fVeb k)`. -/
noncomputable def fVeb : ℕ → O → O
  | 0 => εF
  | k + 1 => deriv (fVeb k)

/-- `φ(ω, 0) = ⨆ k : ℕ, fVeb k 0`. -/
noncomputable def phiOmega : O := ⨆ k : ℕ, fVeb k 0

theorem fVeb_zero_eq : fVeb 0 = εF := rfl
theorem fVeb_one_eq : fVeb 1 = zet := rfl

theorem fVeb_normal : ∀ k : ℕ, IsNormal (fVeb k)
  | 0 => epsilon_jump.normal
  | k + 1 => isNormal_deriv (fVeb k)

theorem fVeb_fix (k : ℕ) (a : O) : fVeb k (fVeb (k + 1) a) = fVeb (k + 1) a :=
  deriv_fp (fVeb_normal k) a

theorem fVeb_eps_fix : ∀ (k : ℕ) (a : O), ε_ (fVeb (k + 1) a) = fVeb (k + 1) a
  | 0, a => fVeb_fix 0 a
  | k + 1, a => by rw [← fVeb_fix (k + 1) a, fVeb_eps_fix k]

theorem fVeb_le_succ (k : ℕ) (a : O) : fVeb k a ≤ fVeb (k + 1) a := by
  have h1 : a ≤ fVeb (k + 1) a := (fVeb_normal (k + 1)).strictMono.le_apply
  calc fVeb k a ≤ fVeb k (fVeb (k + 1) a) := (fVeb_normal k).monotone h1
    _ = fVeb (k + 1) a := fVeb_fix k a

theorem fVeb_mono_level {k m : ℕ} (h : k ≤ m) (a : O) : fVeb k a ≤ fVeb m a := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (fVeb_le_succ _ a)

theorem fVeb_zero_lt_succ (k : ℕ) : fVeb k 0 < fVeb (k + 1) 0 := by
  have h0 : (0 : O) < fVeb (k + 1) 0 :=
    (epsilon_pos 0).trans_le (fVeb_mono_level (Nat.zero_le (k + 1)) 0)
  calc fVeb k 0 < fVeb k (fVeb (k + 1) 0) := (fVeb_normal k).strictMono h0
    _ = fVeb (k + 1) 0 := fVeb_fix k 0

theorem fVeb_pos (k : ℕ) (a : O) : 0 < fVeb k a :=
  (epsilon_pos a).trans_le (fVeb_mono_level (Nat.zero_le k) a)

theorem omega0_lt_fVeb (k : ℕ) (a : O) : ω < fVeb k a :=
  (omega0_lt_epsilon a).trans_le (fVeb_mono_level (Nat.zero_le k) a)

theorem fVeb_is_eps : ∀ (k : ℕ) (a : O), ∃ b : O, fVeb k a = ε_ b
  | 0, a => ⟨a, rfl⟩
  | k + 1, a => ⟨fVeb (k + 1) a, (fVeb_eps_fix k a).symm⟩

theorem omega0_mul_fVeb (k : ℕ) (a : O) : ω * fVeb k a = fVeb k a := by
  obtain ⟨b, hb⟩ := fVeb_is_eps k a
  calc ω * fVeb k a = ω * ε_ b := by rw [hb]
    _ = ω ^ (1 : O) * ω ^ (ε_ b) := by rw [opow_one, eps_pow]
    _ = ω ^ (1 + ε_ b) := (opow_add ω 1 (ε_ b)).symm
    _ = ω ^ (ε_ b) := by rw [one_add_of_omega0_le (omega0_lt_epsilon b).le]
    _ = fVeb k a := by rw [eps_pow, hb]

theorem fVeb_isSuccLimit (k : ℕ) (a : O) : IsSuccLimit (fVeb k a) := by
  obtain ⟨b, hb⟩ := fVeb_is_eps k a
  rw [hb, ← eps_pow b]
  exact isSuccLimit_opow_left isSuccLimit_omega0 (epsilon_pos b).ne'

theorem fVeb_add_lt {k : ℕ} {a x y : O} (hx : x < fVeb k a) (hy : y < fVeb k a) :
    x + y < fVeb k a := by
  obtain ⟨b, hb⟩ := fVeb_is_eps k a
  rw [hb] at hx hy ⊢
  have p := isPrincipal_add_omega0_opow (ε_ b)
  rw [eps_pow] at p
  exact p hx hy

theorem fVeb_strictMono_level {k m : ℕ} (h : k < m) : fVeb k 0 < fVeb m 0 :=
  (fVeb_zero_lt_succ k).trans_le (fVeb_mono_level h 0)

/-! ## Part 2: Level-`k` staircases, `phiK`, `feed`, and `segK` -/

/-- Level-`k` additive staircase: `s_0 = z`, `s_(m+1) = s_m + fVeb k s_m`. -/
noncomputable def stairK (k : ℕ) (z : O) : ℕ → O
  | 0 => z
  | m + 1 => stairK k z m + fVeb k (stairK k z m)

theorem stairK_zero (k : ℕ) (z : O) : stairK k z 0 = z := rfl
theorem stairK_succ (k : ℕ) (z : O) (m : ℕ) :
    stairK k z (m + 1) = stairK k z m + fVeb k (stairK k z m) := rfl

theorem stairK_lt (k : ℕ) (z : O) (m : ℕ) : stairK k z m < stairK k z (m + 1) :=
  lt_add_of_pos_right _ (fVeb_pos k _)

theorem stairK_strictMono (k : ℕ) (z : O) : StrictMono (stairK k z) :=
  strictMono_nat_of_lt_succ (stairK_lt k z)

theorem stairK_below {k : ℕ} {z y : O} (fy : fVeb k y = y) (hz : z < y) :
    ∀ m : ℕ, stairK k z m < y
  | 0 => hz
  | m + 1 => by
    obtain ⟨ξ, rfl⟩ := (mem_range_deriv (fVeb_normal k)).mpr fy
    have hm : stairK k z m < fVeb (k + 1) ξ := stairK_below fy hz m
    have fy' : fVeb k (fVeb (k + 1) ξ) = fVeb (k + 1) ξ := fy
    rw [stairK_succ]
    exact fVeb_add_lt hm (((fVeb_normal k).strictMono hm).trans_eq fy')

theorem iSup_stairK_fix (k : ℕ) (z : O) (g : ℕ → ℕ) (hg : ∀ n, ∃ m, n ≤ g m) :
    fVeb k (⨆ m : ℕ, stairK k z (g m)) = ⨆ m : ℕ, stairK k z (g m) := by
  set s : O := ⨆ m : ℕ, stairK k z (g m)
  apply le_antisymm
  · rw [(fVeb_normal k).map_iSup bddAbove_of_small]
    refine Ordinal.iSup_le fun m => ?_
    obtain ⟨m', hm'⟩ := hg (g m + 1)
    have h1 : fVeb k (stairK k z (g m)) ≤ stairK k z (g m + 1) := by
      rw [stairK_succ]; exact le_add_self
    exact h1.trans (((stairK_strictMono k z).monotone hm').trans
      (Ordinal.le_iSup (fun j => stairK k z (g j)) m'))
  · exact (fVeb_normal k).strictMono.le_apply

theorem iSup_fVeb_stairK_eq (k : ℕ) (z : O) (g : ℕ → ℕ) (hg : ∀ n, ∃ m, n ≤ g m) :
    (⨆ m : ℕ, fVeb k (stairK k z (g m))) = ⨆ m : ℕ, stairK k z (g m) := by
  rw [← (fVeb_normal k).map_iSup bddAbove_of_small, iSup_stairK_fix k z g hg]

theorem iSup_fVeb_stairK_succ (k : ℕ) (a : O) :
    (⨆ m : ℕ, fVeb k (stairK k (fVeb (k + 1) a) (2 ^ (m + 1)))) = fVeb (k + 1) (a + 1) := by
  have hg : ∀ n : ℕ, ∃ m : ℕ, n ≤ 2 ^ (m + 1) := fun n =>
    ⟨n, (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))⟩
  rw [iSup_fVeb_stairK_eq k _ _ hg]
  set s : O := ⨆ m : ℕ, stairK k (fVeb (k + 1) a) (2 ^ (m + 1))
  apply le_antisymm
  · refine Ordinal.iSup_le fun m => (stairK_below (fVeb_fix k (a + 1))
      ((fVeb_normal (k + 1)).strictMono (lt_add_one a)) _).le
  · have fs : fVeb k s = s := iSup_stairK_fix k _ _ hg
    obtain ⟨ξ, hξ⟩ := (mem_range_deriv (fVeb_normal k)).mpr fs
    have hlt : fVeb (k + 1) a < s := by
      have h0 : 0 < 2 ^ (0 + 1) := by decide
      exact ((stairK_strictMono k _ h0)).trans_le (Ordinal.le_iSup (fun m => stairK k _ (2 ^ (m + 1))) 0)
    change fVeb (k + 1) ξ = s at hξ
    have ha : a < ξ := (fVeb_normal (k + 1)).strictMono.lt_iff_lt.mp (hξ ▸ hlt)
    rw [← hξ]
    exact (fVeb_normal (k + 1)).monotone (Order.add_one_le_of_lt ha)

theorem iSup_fVeb_stairK_zero (k : ℕ) :
    (⨆ m : ℕ, fVeb k (stairK k 0 (2 ^ (m + 1) - 1))) = fVeb (k + 1) 0 := by
  have hg : ∀ n : ℕ, ∃ m : ℕ, n ≤ 2 ^ (m + 1) - 1 := fun n => by
    refine ⟨n, ?_⟩
    have h1 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    omega
  rw [iSup_fVeb_stairK_eq k _ _ hg]
  set s : O := ⨆ m : ℕ, stairK k 0 (2 ^ (m + 1) - 1)
  apply le_antisymm
  · refine Ordinal.iSup_le fun m => (stairK_below (fVeb_fix k 0) (fVeb_pos (k + 1) 0) _).le
  · have fs : fVeb k s = s := iSup_stairK_fix k _ _ hg
    obtain ⟨ξ, hξ⟩ := (mem_range_deriv (fVeb_normal k)).mpr fs
    rw [← hξ]
    exact (fVeb_normal (k + 1)).monotone zero_le

/-- Empty-block rank for level-`k` lifting. -/
noncomputable def step1 : ℕ → O → O
  | 0, a => (ε_ a) ^ (ε_ a)
  | k + 1, a => fVeb k (fVeb (k + 1) a + fVeb (k + 1) a)

/-- Level-`k` scalar rank map for `segK k`. -/
noncomputable def phiK (k : ℕ) (a b : O) : O :=
  if b = 1 then step1 k a else fVeb k (a + b / ω)

theorem phiK_unit (k : ℕ) (a : O) : phiK k a 1 = step1 k a := by simp [phiK]

theorem phiK_mul {k : ℕ} {a q : O} (p : 0 < q) : phiK k a (ω * q) = fVeb k (a + q) := by
  have h : (1 : O) < ω * q := one_lt_omega0.trans_le (Ordinal.le_mul_left _ p)
  rw [phiK, if_neg h.ne', Ordinal.mul_div_cancel _ omega0_ne_zero]

theorem phiK_unit_low : ∀ (k : ℕ) (a : O), fVeb k a ≤ step1 k a
  | 0, a => by simpa [fVeb, step1, phi_unit] using phi_unit_low a
  | k + 1, a => by
    dsimp [step1]
    conv_lhs => rw [← fVeb_fix k a]
    exact (fVeb_normal k).monotone le_self_add

theorem phiK_unit_high : ∀ (k : ℕ) (a : O), step1 k a ≤ fVeb k (a + 1)
  | 0, a => by simpa [fVeb, step1, phi_unit] using phi_unit_high a
  | k + 1, a => by
    dsimp [step1]
    have hlt : fVeb (k + 1) a < fVeb (k + 1) (a + 1) :=
      (fVeb_normal (k + 1)).strictMono (lt_add_one a)
    have hsum : fVeb (k + 1) a + fVeb (k + 1) a < fVeb (k + 1) (a + 1) :=
      fVeb_add_lt hlt hlt
    exact ((fVeb_normal k).monotone hsum.le).trans_eq (fVeb_fix k (a + 1))

theorem phiK_sup (k : ℕ) (a : O) (g : ℕ → O)
    (h : ∀ n, g n = 1 ∨ ∃ q : O, 0 < q ∧ g n = ω * q)
    (l : 1 < ⨆ n, g n) :
    phiK k a (⨆ n, g n) = ⨆ n, phiK k a (g n) := by
  let q : ℕ → O := fun n => g n / ω
  have hq : ∀ n, g n = 1 ∧ q n = 0 ∨ 0 < q n ∧ g n = ω * q n := by
    intro n
    rcases h n with e | ⟨b, p, e⟩
    · exact .inl ⟨e, by dsimp [q]; rw [e, div_eq_zero_of_lt one_lt_omega0]⟩
    · have v : q n = b := by dsimp [q]; rw [e, Ordinal.mul_div_cancel _ omega0_ne_zero]
      exact .inr ⟨v.symm ▸ p, by rw [v, e]⟩
  obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp l
  have mp : 0 < q m := ((hq m).resolve_left (fun e => hm.ne' e.1)).1
  have Q : 0 < ⨆ n, q n := mp.trans_le (Ordinal.le_iSup _ m)
  have eq : (⨆ n, g n) = ω * (⨆ n, q n) := by
    rw [Ordinal.mul_iSup]
    apply le_antisymm
    · refine Ordinal.iSup_le fun n => ?_
      rcases hq n with e | e
      · rw [e.1]
        exact (one_lt_omega0.trans_le (Ordinal.le_mul_left _ mp)).le.trans (Ordinal.le_iSup _ m)
      · rw [e.2]; exact Ordinal.le_iSup _ n
    · refine Ordinal.iSup_le fun n => ?_
      rcases hq n with e | e
      · rw [e.2, mul_zero]; exact zero_le
      · rw [← e.2]; exact Ordinal.le_iSup _ n
  have map : fVeb k (⨆ n, a + q n) = ⨆ n, fVeb k (a + q n) :=
    (fVeb_normal k).map_iSup bddAbove_of_small
  rw [eq, phiK_mul Q, Ordinal.add_iSup, map]
  apply le_antisymm
  · refine Ordinal.iSup_le fun n => ?_
    have hn : fVeb k (a + q n) ≤ phiK k a (g n) := by
      rcases hq n with e | e
      · rw [e.1, e.2, add_zero, phiK_unit]; exact phiK_unit_low k a
      · rw [e.2, phiK_mul e.1]
    exact hn.trans (Ordinal.le_iSup _ n)
  · refine Ordinal.iSup_le fun n => ?_
    rcases hq n with e | e
    · rw [e.1, phiK_unit]
      calc step1 k a ≤ fVeb k (a + 1) := phiK_unit_high k a
        _ ≤ fVeb k (a + q m) := (fVeb_normal k).monotone
            ((isNormal_add_right a).monotone (Order.one_le_iff_pos.mpr mp))
        _ ≤ ⨆ n, fVeb k (a + q n) := Ordinal.le_iSup _ m
    · rw [e.2, phiK_mul e.1]; exact Ordinal.le_iSup _ n

/-- Level-`k` feed segment: `feed 0 j = [stub j]`, `feed (k+1) j = feed k j ++ [back j (j + k + 1)]`. -/
def feed : ℕ → ℕ → Pat
  | 0, j => [stub j]
  | k + 1, j => feed k j ++ [back j (j + k + 1)]

theorem feed_zero (j : ℕ) : feed 0 j = t0 j := rfl
theorem feed_one (j : ℕ) : feed 1 j = feedTwo j := rfl

theorem feed_len : ∀ (k j : ℕ), (feed k j).length = k + 1
  | 0, _ => rfl
  | k + 1, j => by simp [feed, feed_len k j]

theorem feed_pos (k j : ℕ) : 0 < (feed k j).length := by rw [feed_len]; omega

theorem feed_segment : ∀ k : ℕ, Segment (feed k)
  | 0 => t0_segment
  | k + 1 => by
    have ih := feed_segment k
    refine ⟨fun j g => ?_, fun j g c e l d => ?_⟩
    · obtain ⟨D, hD⟩ := ih.1 j g
      exact ⟨D ++ [back j (j + k + 1)], by simp [feed, hD]⟩
    · simp only [feed, liftAt, List.map_append, List.map_cons, List.map_nil]
      have h1 : (feed k j).map (mapRow (sh c d)) = feed k (j + d) := ih.2 j g c e l d
      rw [h1]
      congr 1
      simp [back, mapRow, sh,
        show 3 < c by omega, show 4 < c by omega,
        show ¬ j < c by omega, show ¬ j + k + 1 < c by omega, show ¬ j + k + 1 + 1 < c by omega]
      omega

/-- Level-`k` placed segment: `segK k V = placed (feed k) V`. -/
def segK (k : ℕ) (V : Pat) : ℕ → Pat := placed (feed k) V

theorem segK_segment (k : ℕ) (V : Pat) : Segment (segK k V) :=
  (feed_segment k).placed V

theorem shift_eqK (k : ℕ) (U V : Pat) :
    U ++ segK k V (slot U) = layer (slot U - 3) (U ++ feed k (slot U)) V := by
  rw [segK, place_at]

theorem segK_mono (k : ℕ) {B X : Pat} (j : ℕ) (h : X <+: B) : segK k X j <+: segK k B j := by
  obtain ⟨Y, rfl⟩ := h
  exact ⟨relabel (j - 3) (j - 4 + (feed k j).length) Y, by
    simp [segK, Product.placed, relabel, List.append_assoc]⟩

theorem segK_atom (k : ℕ) (U : Pat) (l : 0 < U.length) :
    U ++ segK k [nodeRow 3 4] (slot U) = closeAt U (feed k (slot U)) := by
  have hgt : 4 < slot U := slot_gt l
  have hlen : (feed k (slot U)).length = k + 1 := feed_len k (slot U)
  simp [segK, Product.placed, closeAt, relabel, mapRow, nodeRow, jump, sh, slot_add, hlen,
    show slot U ≠ 0 by omega, List.append_assoc]
  omega

/-! ## Part 3: Simultaneous Veblen lifting (`feed_rank`, `close_rank_step`, `lift_rankK`, `lift_actK`) -/

/-- Appending `back (slot U) (slot (U ++ D))` transfers the rank of `layer (slot U - 3) (U ++ D) U`. -/
theorem back_block {U D : Pat} {a b c : O}
    (h : Block U a) (w : Block (U ++ D) b) (l : 0 < U.length) (n : 0 < D.length)
    (hd : ∃ R, D = stub (slot U) :: R)
    (hc : Block (layer (slot U - 3) (U ++ D) U) c) :
    Block ((U ++ D) ++ [back (slot U) (slot (U ++ D))]) c := by
  have g : 4 < slot U := slot_gt l
  have e : slot U < slot (U ++ D) := by rw [slot_add]; omega
  have cp := copy_back h.root.valid w.root.valid l n
  rw [← as_layer] at cp
  exact transient_rank w (back_upper g e) (back_at g e)
    (back_stable l w.root.stable hd _) cp hc.root hc.rank

/-- General lift theorem parameterized by level `k`, given `feed_rank` and `close_rank_step` at `k`. -/
private def LiftSmallerK (k : ℕ) (P : Pat) : Prop :=
  ∀ ⦃W : Pat⦄ ⦃c : O⦄, Block W c → ∀ ⦃X⦄, StepR rawStep X P →
    Reaches X (stem ++ W) →
    ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVeb k a) → 0 < U.length →
      Block (U ++ segK k W (slot U)) (phiK k a c)

private theorem LiftSmallerK.short {k : ℕ} {P W : Pat} {c : O} (ih : LiftSmallerK k P)
    (hW : Block W c) (e : Reaches P (stem ++ W)) (ne : P ≠ stem ++ W)
    {U : Pat} {a : O} (h : Block U (fVeb k a)) (l : 0 < U.length) :
    Block (U ++ segK k W (slot U)) (phiK k a c) := by
  cases e with
  | refl => exact False.elim (ne rfl)
  | tail w r => exact ih hW r w h l

private theorem LiftSmallerK.prev {k : ℕ} {P U : Pat} {a : O} (ih : LiftSmallerK k P)
    (h : Block U (fVeb k a)) (l : 0 < U.length) :
    Prev (slot U - 3) (U ++ feed k (slot U)) (phiK k a) P := by
  intro W c hW X e z
  rw [← shift_eqK]
  exact ih hW e z h l

private theorem buildK {k : ℕ}
    (hfeed : ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVeb k a) → 0 < U.length →
      Block (U ++ feed k (slot U)) (step1 k a))
    (hclose : ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVeb k a) → 0 < U.length →
      Block (closeAt U (feed k (slot U))) (fVeb k (a + 1)))
    {V : Pat} {b : O} (hV : Block V b) (ih : LiftSmallerK k (stem ++ V))
    {U : Pat} {a : O} (h : Block U (fVeb k a)) (l : 0 < U.length) :
    Block (U ++ segK k V (slot U)) (phiK k a b) := by
  rcases nil_or_last V with rfl | ⟨D, t, rfl⟩
  · rw [hasRankRaw_unique hV.rank unit.rank, phiK_unit, shift_eqK]
    simpa [layer, relabel] using hfeed h l
  have v := hV.root.valid
  rw [← List.append_assoc] at v
  rcases Form.view (rowAt_last v) (hV.linked t (by simp)) with z | ⟨p, lo, fit, rfl⟩
  · rw [shift_eqK]
    exact transfer_m (hfeed h l) hV z (ih.prev h l)
  rcases lo.eq_or_lt with rfl | e
  · -- First node: `p = 3`
    have hsD : (stem ++ D).length + 1 = slot D := rfl
    rw [hsD] at hV ih ⊢
    obtain ⟨c, j, re⟩ := hV.prefix
    have ne : stem ++ (D ++ [nodeRow 3 (slot D)]) ≠ stem ++ D := by
      intro eq; have := congrArg List.length eq; simp at this
    have small : ∀ {X : Pat} {z : O}, Block X (fVeb k z) → 0 < X.length →
        Block (X ++ segK k D (slot X)) (phiK k z c) := fun f n => ih.short j re ne f n
    have bE := hasRankRaw_unique hV.rank j.first.rank
    rcases block_split j with cE | ⟨q, qp, cE⟩
    · have d : D = [] := by
        by_contra n
        exact (j.large (List.length_pos_iff.mpr n)).ne cE.symm
      subst D
      rw [bE, cE, one_mul, show (ω : O) = ω * 1 by rw [mul_one], phiK_mul zero_lt_one]
      change Block (U ++ segK k [nodeRow 3 4] (slot U)) (fVeb k (a + 1))
      rw [segK_atom k U l]
      exact hclose h l
    · have F : Acts (segK k D) (fVeb k) q := by
        intro X z f n
        change Block (X ++ segK k D (slot X)) (fVeb k (z + q))
        rw [← phiK_mul (k := k) (a := z) qp, ← cE]
        exact small f n
      rw [bE, cE, mul_assoc, phiK_mul (mul_pos qp omega0_pos)]
      rw [segK, Product.place_first (feed_segment k) l]
      exact (segK_segment k D).close_rank F (fVeb_normal k) h l
  · -- Later node: `4 ≤ p`
    have hsD : (stem ++ D).length + 1 = slot D := rfl
    rw [hsD] at hV ih fit ⊢
    have h4D : 4 ≤ slot D := by rw [slot_eq]; omega
    have base : Block (U ++ feed k (slot U)) (step1 k a) := hfeed h l
    have hist := ih.prev h l
    obtain ⟨_, j, _⟩ := hV.prefix
    obtain ⟨z, g⟩ := node_tags (pivot := slot U - 3) (U := U ++ feed k (slot U)) (D := D)
      (by omega : 3 ≤ p) h4D
    obtain ⟨f, q, rfl, eq, r⟩ := rank_lim z hV.rank
    have match' := fun m => later_calls (pivot := slot U - 3) base j.root.valid j.linked
      (by omega : 4 ≤ p) fit h4D (m + 1)
    have hf : ∀ m, f m = 1 ∨ ∃ y : O, 0 < y ∧ f m = ω * y := by
      intro m
      obtain ⟨W, eW, _, lk⟩ := match' m (q m) (eq m)
      have sw : rawStep (stem ++ (D ++ [nodeRow p (slot D)])) m = some (q m) := by
        simpa [rawStep, z] using eq m
      exact block_split (V := W) ⟨lk, eW ▸ hV.root.child sw, eW ▸ r m⟩
    choose w step safe ranked using fun m => hist.matched (m := m) hV.root (r m)
      (by simpa [rawStep, z] using eq m) (eq m) (match' m)
    rw [shift_eqK]
    apply assemble base hV (limit_free g fun m => ⟨_, step m, safe m⟩)
    rw [phiK_sup k a f hf (hV.large (by simp))]
    exact .lim _ w g step ranked

private theorem accessibleK {k : ℕ}
    (hfeed : ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVeb k a) → 0 < U.length →
      Block (U ++ feed k (slot U)) (step1 k a))
    (hclose : ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVeb k a) → 0 < U.length →
      Block (closeAt U (feed k (slot U))) (fVeb k (a + 1)))
    {P : Pat} (w : Acc (StepR rawStep) P) :
    ∀ ⦃V : Pat⦄ ⦃b : O⦄, Block V b → Reaches P (stem ++ V) →
      ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVeb k a) → 0 < U.length →
        Block (U ++ segK k V (slot U)) (phiK k a b) := by
  induction w with
  | intro P _ ih =>
    intro V b hV r
    cases r with
    | refl =>
      intro U a h l
      exact buildK hfeed hclose hV (fun W c q X e z => ih X e q z) h l
    | tail w e => exact ih _ e hV w

/-- The level-`k` bundle proved simultaneously by induction on `k`. -/
private structure LevelBundle (k : ℕ) : Prop where
  feed_rk : ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVeb k a) → 0 < U.length →
    Block (U ++ feed k (slot U)) (step1 k a)
  close_rk : ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVeb k a) → 0 < U.length →
    Block (closeAt U (feed k (slot U))) (fVeb k (a + 1))
  lift_rk : ∀ ⦃V : Pat⦄ ⦃b : O⦄, Block V b → ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVeb k a) → 0 < U.length →
    Block (U ++ segK k V (slot U)) (phiK k a b)

private theorem level_bundle : ∀ k : ℕ, LevelBundle k
  | 0 => by
    have hf : ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVeb 0 a) → 0 < U.length →
        Block (U ++ feed 0 (slot U)) (step1 0 a) := fun U a h l => h.diagonal_rank l
    have hc : ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVeb 0 a) → 0 < U.length →
        Block (closeAt U (feed 0 (slot U))) (fVeb 0 (a + 1)) := fun U a h l => by
      rw [← segK_atom 0 U l]
      change Block (U ++ seg [nodeRow 3 4] (slot U)) (ε_ (a + 1))
      rw [segment_atom _ (slot_gt l)]
      exact base_step.step h l
    exact ⟨hf, hc, fun V b hV U a h l => accessibleK hf hc (raw_calls_accessible hV.rank) hV (.refl _) h l⟩
  | k + 1 => by
    have ih := level_bundle k
    -- Helper: appending `feed (k + 1)` to any block of rank `fVeb k x` advances the index by `fVeb k x`.
    have step_feed : ∀ ⦃W : Pat⦄ ⦃x : O⦄, Block W (fVeb k x) → 0 < W.length →
        Block (W ++ feed (k + 1) (slot W)) (fVeb k (x + fVeb k x)) := by
      intro W x hW lW
      have h1 : Block (W ++ feed k (slot W)) (step1 k x) := ih.feed_rk hW lW
      have h2 : Block (W ++ segK k W (slot W)) (phiK k x (fVeb k x)) := ih.lift_rk hW hW lW
      have hphi : phiK k x (fVeb k x) = fVeb k (x + fVeb k x) := by
        conv_lhs => rw [← omega0_mul_fVeb k x]
        exact phiK_mul (fVeb_pos k x)
      rw [hphi, shift_eqK] at h2
      have hslot : slot (W ++ feed k (slot W)) = slot W + k + 1 := by
        rw [slot_add, feed_len]; omega
      have heq : W ++ feed (k + 1) (slot W) =
          (W ++ feed k (slot W)) ++ [back (slot W) (slot (W ++ feed k (slot W)))] := by
        rw [hslot]; simp [feed, List.append_assoc]
      rw [heq]
      exact back_block hW h1 lW (feed_pos k (slot W)) ((feed_segment k).head _ (slot_gt lW)) h2
    have hf : ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVeb (k + 1) a) → 0 < U.length →
        Block (U ++ feed (k + 1) (slot U)) (step1 (k + 1) a) := by
      intro U a h l
      have h' : Block U (fVeb k (fVeb (k + 1) a)) := (fVeb_fix k a).symm ▸ h
      have hs := step_feed h' l
      rwa [fVeb_fix k a] at hs
    have hc : ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVeb (k + 1) a) → 0 < U.length →
        Block (closeAt U (feed (k + 1) (slot U))) (fVeb (k + 1) (a + 1)) := by
      intro U a h l
      have seq_rk : ∀ m : ℕ, Block (Product.sequence U (feed (k + 1) (slot U)) m)
          (fVeb k (stairK k (fVeb (k + 1) a) m)) := by
        intro m
        induction m with
        | zero =>
          simp only [Product.sequence, RawTransientClosure.copies, List.append_nil, stairK_zero, fVeb_fix]
          exact h
        | succ m ihm =>
          rw [(feed_segment (k + 1)).repeat_step l m, stairK_succ]
          exact step_feed ihm (by simp only [Product.sequence, List.length_append]; omega)
      have h1 : Block (U ++ feed (k + 1) (slot U)) (fVeb k (stairK k (fVeb (k + 1) a) 1)) := by
        simpa [Product.sequence, RawTransientClosure.copies_one] using seq_rk 1
      rw [← iSup_fVeb_stairK_succ k a]
      exact Block.close h1 (feed_pos (k + 1) (slot U)) fun m => seq_rk (2 ^ (m + 1))
    exact ⟨hf, hc, fun V b hV U a h l => accessibleK hf hc (raw_calls_accessible hV.rank) hV (.refl _) h l⟩

theorem feed_rank (k : ℕ) {U : Pat} {a : O} (h : Block U (fVeb k a)) (l : 0 < U.length) :
    Block (U ++ feed k (slot U)) (step1 k a) := (level_bundle k).feed_rk h l

theorem close_rank_step (k : ℕ) {U : Pat} {a : O} (h : Block U (fVeb k a)) (l : 0 < U.length) :
    Block (closeAt U (feed k (slot U))) (fVeb k (a + 1)) := (level_bundle k).close_rk h l

theorem lift_rankK (k : ℕ) {V U : Pat} {b a : O} (hV : Block V b) (h : Block U (fVeb k a))
    (l : 0 < U.length) : Block (U ++ segK k V (slot U)) (phiK k a b) :=
  (level_bundle k).lift_rk hV h l

theorem lift_actK (k : ℕ) {V : Pat} {q : O} (qp : 0 < q) (hV : Block V (ω * q)) :
    Acts (segK k V) (fVeb k) q := by
  intro U a h l
  change Block (U ++ segK k V (slot U)) (fVeb k (a + q))
  rw [← phiK_mul (k := k) (a := a) qp]
  exact lift_rankK k hV h l

/-- Advancing a block of rank `fVeb k x` by `feed (k + 1)` adds `fVeb k x` to the index. -/
theorem step_feed_rank (k : ℕ) {W : Pat} {x : O} (hW : Block W (fVeb k x)) (lW : 0 < W.length) :
    Block (W ++ feed (k + 1) (slot W)) (fVeb k (x + fVeb k x)) := by
  have h1 : Block (W ++ feed k (slot W)) (step1 k x) := feed_rank k hW lW
  have h2 : Block (W ++ segK k W (slot W)) (phiK k x (fVeb k x)) := lift_rankK k hW hW lW
  have hphi : phiK k x (fVeb k x) = fVeb k (x + fVeb k x) := by
    conv_lhs => rw [← omega0_mul_fVeb k x]
    exact phiK_mul (fVeb_pos k x)
  rw [hphi, shift_eqK] at h2
  have hslot : slot (W ++ feed k (slot W)) = slot W + k + 1 := by
    rw [slot_add, feed_len]; omega
  have heq : W ++ feed (k + 1) (slot W) =
      (W ++ feed k (slot W)) ++ [back (slot W) (slot (W ++ feed k (slot W)))] := by
    rw [hslot]; simp [feed, List.append_assoc]
  rw [heq]
  exact back_block hW h1 lW (feed_pos k (slot W)) ((feed_segment k).head _ (slot_gt lW)) h2

theorem seq_feed_rank (k : ℕ) {U : Pat} {a : O} (h : Block U (fVeb (k + 1) a)) (l : 0 < U.length) :
    ∀ m : ℕ, Block (Product.sequence U (feed (k + 1) (slot U)) m)
      (fVeb k (stairK k (fVeb (k + 1) a) m))
  | 0 => by simp only [Product.sequence, RawTransientClosure.copies, List.append_nil, stairK_zero, fVeb_fix]; exact h
  | m + 1 => by
    rw [(feed_segment (k + 1)).repeat_step l m, stairK_succ]
    exact step_feed_rank k (seq_feed_rank k h l m)
      (by simp only [Product.sequence, List.length_append]; omega)

/-! ## Part 4: Level-`k` CNF descent and `veb_bases` -/

theorem segK_inplace (k : ℕ) {U B X : Pat} {a b : O}
    (h : Block U (fVeb k a)) (l : 0 < U.length) (r : Block B b) (d : InPlace B X) :
    InPlace (U ++ segK k B (slot U)) (U ++ segK k X (slot U)) := by
  rw [shift_eqK, shift_eqK]
  exact InPlace.layered (feed_rank k h l) d r

theorem digitK (k : ℕ) {U B X : Pat} {a b x : O}
    (h : Block U (fVeb k a)) (l : 0 < U.length) (r : Block B b) (xp : 0 < x)
    (v : Block X (ω * x)) (d : InPlace B (RoadCrossRoot.Calc.initial X)) (m : ℕ) :
    let W := Product.sequence U (segK k X (slot U)) m
    Block W (fVeb k (a + x * (m : O))) ∧ 0 < W.length ∧
      InPlace (U ++ segK k B (slot U)) (W ++ segK k X (slot W)) := by
  have s := segK_segment k X
  have act := lift_actK k xp v
  refine ⟨s.repeat_rank act h l m, by simp only [Product.sequence, List.length_append]; omega, ?_⟩
  have down := segK_inplace k h l r d
  change InPlace _ (U ++ placed (feed k) (RoadCrossRoot.Calc.initial X) (slot U)) at down
  rw [RoadCrossRoot.Calc.initial, Product.place_first (feed_segment k) l] at down
  refine down.trans (inplace_close (act h l) (s.pos (slot_gt l)) l m ?_)
  refine .pre ?_ (.refl _)
  have u : m + 1 ≤ 2 ^ (m + 1) := (Nat.lt_two_pow_self (n := m + 1)).le
  have w := sequence_mono (U := U) (V := segK k X (slot U)) u
  rw [s.repeat_step l m] at w
  exact w

theorem last_segK (k : ℕ) : ∀ (x : O), x ≠ 0 → ∀ {B : Pat} {b : O}, Block B (ω * b) → x ≤ b →
    ∀ {U : Pat} {a : O}, Block U (fVeb k a) → 0 < U.length →
    ∃ (U' X : Pat) (c e : O), Block U' (fVeb k (a + c)) ∧ 0 < U'.length ∧
      Block X (ω ^ (1 + e)) ∧ InPlace B X ∧ LastPow x c e ∧
      InPlace (U ++ segK k B (slot U)) (U' ++ segK k X (slot U')) := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro nz B b hB l U a hU lU
    have pw : ∀ y : O, ω * (ω : O) ^ y = ω ^ (1 + y) := fun y => by rw [opow_add, opow_one]
    rcases l.eq_or_lt with rfl | l
    · obtain ⟨s, hs⟩ := block_pow hB
      have s1 : 1 ≤ s := by
        refine Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr ?_)
        rintro rfl
        rw [opow_zero] at hs
        exact absurd hs (one_lt_omega0.trans_le (Ordinal.le_mul_left _ (pos_iff_ne_zero.mpr nz))).ne'
      obtain ⟨y, rfl⟩ : ∃ y, s = 1 + y := ⟨s - 1, (Ordinal.add_sub_cancel_of_le s1).symm⟩
      have xe : x = ω ^ y := by
        rw [← pw] at hs
        have := congrArg (· / ω) hs
        simpa only [quot_omega] using this
      exact ⟨U, B, 0, y, by rwa [add_zero], lU, hs ▸ hB, .refl _,
        ⟨by rw [zero_add]; exact xe, dvd_zero _⟩, .refl _⟩
    set q : O := (ω : O) ^ (Ordinal.log ω x) with hq
    have q0 : q ≠ 0 := (opow_pos _ omega0_pos).ne'
    have qx : q ≤ x := opow_log_le_self _ nz
    have qb : (ω : O) ^ (1 + Ordinal.log ω x) < ω * b := by
      rw [← pw]; exact (mul_lt_mul_iff_right₀ omega0_pos).mpr (qx.trans_lt l)
    obtain ⟨X, hX, dX⟩ := carries hB qb
    have hX' : Block X (ω * q) := pw _ ▸ hX
    obtain ⟨m, r⟩ := Ordinal.lt_omega0.mp (div_opow_log_lt x one_lt_omega0)
    have eq : q * (m : O) + x % q = x := by rw [← r]; exact Ordinal.div_add_mod x q
    by_cases z : x % q = 0
    · have m0 : m ≠ 0 := by rintro rfl; rw [z] at eq; exact nz (by rw [← eq]; simp)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0
      obtain ⟨p, hlen, d⟩ := digitK k hU lU hB (pos_iff_ne_zero.mpr q0) hX' dX j
      refine ⟨_, X, q * (j : O), _, p, hlen, hX, dX.forget, ⟨?_, dvd_mul_right _ _⟩, d⟩
      rw [z, add_zero] at eq
      rw [← hq, ← mul_add_one, ← Nat.cast_succ]; exact eq.symm
    · obtain ⟨p, hlen, d⟩ := digitK k hU lU hB (pos_iff_ne_zero.mpr q0) hX' dX m
      have lt : x % q < q := Ordinal.mod_lt x q0
      obtain ⟨U', Y, c, e, h1, h2, h3, h4, ⟨h5, h6⟩, h7⟩ :=
        ih (x % q) (lt.trans_le qx) z hX' lt.le p hlen
      refine ⟨U', Y, q * (m : O) + c, e, by rw [← add_assoc]; exact h1, h2, h3,
        dX.forget.trans h4, ⟨by rw [add_assoc, ← h5]; exact eq.symm, ?_⟩, d.trans h7⟩
      have le : (ω : O) ^ e ≤ q := (le_add_self.trans_eq h5.symm).trans lt.le
      have : (ω : O) ^ e ∣ q := opow_dvd_opow _ ((opow_le_opow_iff_right one_lt_omega0).mp le)
      exact dvd_add (this.mul_right _) h6

/-- From `InCone (stem ++ (U ++ segK k B (slot U)))` and `y + 1 ≤ b`, extract `U'` of rank
`fVeb k (a + y)` with `InCone (stem ++ closeAt U' (feed k (slot U')))`. -/
theorem segK_close_at (k : ℕ) {U B : Pat} {a b y : O}
    (hU : Block U (fVeb k a)) (lU : 0 < U.length) (hB : Block B (ω * b))
    (hy : y + 1 ≤ b) (hc : InCone (stem ++ (U ++ segK k B (slot U)))) :
    ∃ U' : Pat, Block U' (fVeb k (a + y)) ∧ 0 < U'.length ∧
      InCone (stem ++ closeAt U' (feed k (slot U'))) := by
  have hpos1 : (0 : O) < y + 1 := zero_lt_one.trans_le le_add_self
  have hnz : y + 1 ≠ 0 := hpos1.ne'
  have hb0 : 0 < b := lt_of_lt_of_le hpos1 hy
  obtain ⟨U', X, c, e, hU', lU', hX, _, hlp, d⟩ := last_segK k (y + 1) hnz hB hy hU lU
  have he0 : e = 0 := by
    by_contra ne0
    have hlim : IsSuccLimit (c + (ω : O) ^ e) :=
      isSuccLimit_add c (isSuccLimit_opow_left isSuccLimit_omega0 ne0)
    rw [← hlp.1] at hlim
    exact hlim.succ_ne y rfl
  subst he0
  have hc_eq : c = y := by
    have h1 := hlp.1
    rw [opow_zero] at h1
    exact Order.succ_injective (by simpa [Order.succ_eq_add_one] using h1.symm)
  subst hc_eq
  have hXlen : 0 < X.length := by
    by_contra! h0
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)
    have hr := hasRankRaw_unique hX.rank unit.rank
    rw [add_zero, opow_one] at hr
    exact one_lt_omega0.ne' hr
  have hfront : [nodeRow 3 4] <+: X := block_fronted hX hXlen
  have hpre : closeAt U' (feed k (slot U')) <+: U' ++ segK k X (slot U') := by
    rw [← segK_atom k U' lU']
    exact (List.prefix_append_right_inj _).mpr (segK_mono k (slot U') hfront)
  have htop : Block (U ++ segK k B (slot U)) (fVeb k (a + b)) := lift_actK k hb0 hB hU lU
  exact ⟨U', hU', lU', hc.place htop (d.trans (.pre hpre (.refl _)))⟩

/-- In-place reduction of `W ++ feed (k + 1) (slot W)` to `W ++ segK k W (slot W)`. -/
theorem inplace_feed_succ (k : ℕ) {W : Pat} {x : O} (hW : Block W (fVeb k x)) (lW : 0 < W.length) :
    InPlace (W ++ feed (k + 1) (slot W)) (W ++ segK k W (slot W)) := by
  have h1 : Block (W ++ feed k (slot W)) (step1 k x) := feed_rank k hW lW
  have hslot : slot (W ++ feed k (slot W)) = slot W + k + 1 := by
    rw [slot_add, feed_len]; omega
  have heq : W ++ feed (k + 1) (slot W) =
      (W ++ feed k (slot W)) ++ [back (slot W) (slot (W ++ feed k (slot W)))] := by
    rw [hslot]; simp [feed, List.append_assoc]
  rw [heq, shift_eqK]
  exact inplace_back hW h1 lW (feed_pos k (slot W)) (.refl _)

/-- Extracting a level-`k` index interval from a normal function `fVeb k`. -/
theorem veb_interval (k : ℕ) {c b z : O} (hlo : fVeb k c ≤ z) (hhi : z < fVeb k (c + b))
    (_hb : IsSuccLimit b) :
    ∃ y : O, y + 1 ≤ b ∧ fVeb k (c + y) ≤ z ∧ z < fVeb k (c + (y + 1)) := by
  have hn : IsNormal (fun i => fVeb k (c + i)) := (fVeb_normal k).comp (isNormal_add_right c)
  have hne : {i | z < fVeb k (c + i)}.Nonempty := ⟨b, hhi⟩
  set s := sInf {i | z < fVeb k (c + i)} with hs
  have hs_mem : z < fVeb k (c + s) := csInf_mem hne
  have hs_le : s ≤ b := csInf_le' hhi
  have hbelow : ∀ i < s, fVeb k (c + i) ≤ z := fun i hi =>
    not_lt.mp fun hlt => absurd (csInf_le' (s := {i | z < fVeb k (c + i)}) hlt) (not_le.mpr (hs ▸ hi))
  rcases Ordinal.zero_or_succ_or_isSuccLimit s with h0 | ⟨y, hy⟩ | hlim
  · rw [h0, add_zero] at hs_mem; exact absurd hlo (not_le.mpr hs_mem)
  · have hys : y < s := by rw [← hy]; exact Order.lt_succ y
    have hy1 : y + 1 = s := by rw [← Order.succ_eq_add_one, hy]
    exact ⟨y, hy1 ▸ hs_le, hbelow y hys, hy1 ▸ hs_mem⟩
  · exact absurd ((hn.le_iff_forall_le hlim).mpr hbelow) (not_le.mpr hs_mem)

/-- From `Block U (fVeb (k + 1) a)` and `InCone (stem ++ closeAt U (feed (k + 1) (slot U)))`,
every `ε`-fixed point `z ∈ [fVeb (k + 1) a, fVeb (k + 1) (a + 1))` has a `FreeBase` with its
`feedTwo`-closure in `InCone`. -/
theorem veb_bases : ∀ (k : ℕ) {U : Pat} {a z : O},
    Block U (fVeb (k + 1) a) → 0 < U.length →
    InCone (stem ++ closeAt U (feed (k + 1) (slot U))) →
    ε_ z = z → fVeb (k + 1) a ≤ z → z < fVeb (k + 1) (a + 1) →
    ∃ Z : Pat, FreeBase Z z ∧ InCone (stem ++ closeAt Z (feedTwo (slot Z)))
  | 0, U, a, z, hU, lU, hc, hfz, hlo, hhi => by
    have hz : z = zet a := by
      obtain ⟨ξ, rfl⟩ := (mem_range_deriv epsilon_jump.normal).mpr hfz
      have h1 : a ≤ ξ := zet_mono.le_iff_le.mp hlo
      have h2 : ξ < a + 1 := zet_mono.lt_iff_lt.mp hhi
      exact congrArg zet (le_antisymm (Order.lt_add_one_iff.mp h2) h1)
    subst hz
    refine ⟨U, ⟨?_, lU, fun m => ?_⟩, hc⟩
    · rw [zet_fix]; exact hU
    · have h1 : Block (U ++ feedTwo (slot U)) (step1 1 a) := feed_rank 1 hU lU
      have hclose : Block (closeAt U (feedTwo (slot U))) (zet (a + 1)) := close_rank_step 1 hU lU
      have hle : m ≤ 2 ^ (m + 1) :=
        (Nat.lt_two_pow_self (n := m)).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ m))
      refine hc.place hclose (inplace_close h1 (feed_pos 1 (slot U)) lU m ?_)
      exact .pre (sequence_mono hle) (.refl _)
  | k + 1, U, a, z, hU, lU, hc, hfz, hlo, hhi => by
    have hsup : (⨆ m : ℕ, fVeb (k + 1) (stairK (k + 1) (fVeb (k + 2) a) (2 ^ (m + 1)))) =
        fVeb (k + 2) (a + 1) := iSup_fVeb_stairK_succ (k + 1) a
    have hlt_sup : z < ⨆ m : ℕ, fVeb (k + 1) (stairK (k + 1) (fVeb (k + 2) a) m) := by
      rw [← hsup] at hhi
      obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hhi
      exact hm.trans_le (Ordinal.le_iSup (fun j => fVeb (k + 1) (stairK (k + 1) (fVeb (k + 2) a) j)) (2 ^ (m + 1)))
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hlt_sup
    have hex : ∃ m : ℕ, z < fVeb (k + 1) (stairK (k + 1) (fVeb (k + 2) a) m) := ⟨m, hm⟩
    let j0 := Nat.find hex
    have hj0_lt : z < fVeb (k + 1) (stairK (k + 1) (fVeb (k + 2) a) j0) := Nat.find_spec hex
    have hj0_pos : 0 < j0 := by
      by_contra h0
      have heq0 : j0 = 0 := by omega
      rw [heq0, stairK_zero, fVeb_fix] at hj0_lt
      exact absurd hlo (not_le.mpr hj0_lt)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj0_pos)
    have hj_lo : fVeb (k + 1) (stairK (k + 1) (fVeb (k + 2) a) j) ≤ z := by
      have hmin := Nat.find_min hex (m := j) (by omega)
      exact not_lt.mp hmin
    have hj_hi : z < fVeb (k + 1) (stairK (k + 1) (fVeb (k + 2) a) j +
        fVeb (k + 1) (stairK (k + 1) (fVeb (k + 2) a) j)) := by
      rwa [hj, stairK_succ] at hj0_lt
    set c : O := stairK (k + 1) (fVeb (k + 2) a) j
    set W : Pat := Product.sequence U (feed (k + 2) (slot U)) j
    have hW : Block W (fVeb (k + 1) c) := seq_feed_rank (k + 1) hU lU j
    have lW : 0 < W.length := by simp only [W, Product.sequence, List.length_append]; omega
    have hclose : Block (closeAt U (feed (k + 2) (slot U))) (fVeb (k + 2) (a + 1)) :=
      close_rank_step (k + 2) hU lU
    have hW1_cone : InCone (stem ++ (W ++ feed (k + 2) (slot W))) := by
      have hstep : W ++ feed (k + 2) (slot W) = Product.sequence U (feed (k + 2) (slot U)) (j + 1) :=
        ((feed_segment (k + 2)).repeat_step lU j).symm
      rw [hstep]
      have h1 : Block (U ++ feed (k + 2) (slot U)) (step1 (k + 2) a) := feed_rank (k + 2) hU lU
      refine hc.place hclose (inplace_close h1 (feed_pos (k + 2) (slot U)) lU j ?_)
      exact .pre (sequence_mono (Nat.lt_two_pow_self (n := j + 1)).le) (.refl _)
    have hWseg_cone : InCone (stem ++ (W ++ segK (k + 1) W (slot W))) :=
      hW1_cone.place (step_feed_rank (k + 1) hW lW) (inplace_feed_succ (k + 1) hW lW)
    obtain ⟨y, hy_le, hy_lo, hy_hi⟩ :=
      veb_interval (k + 1) hj_lo hj_hi (fVeb_isSuccLimit (k + 1) c)
    have hW_mul : Block W (ω * fVeb (k + 1) c) := by rwa [omega0_mul_fVeb]
    obtain ⟨U', hU', lU', hU'_cone⟩ :=
      segK_close_at (k + 1) hW lW hW_mul hy_le hWseg_cone
    rw [← add_assoc] at hy_hi
    exact veb_bases k hU' lU' hU'_cone hfz hy_lo hy_hi

/-! ## Part 5: The 2-hop witness `phiOmegaTape` and ranks of `zeroBase k` -/

/-- The 4-row witness tape of rank `φ(ω, 0)`, reached in 2 hops from `stem ++ factorRows`. -/
def phiOmegaTape : Pat := [nodeRow 3 4, stub 5, back 5 6, nodeRow 6 7]

/-- The base tape of rank `fVeb k 0`: `atomRows ++ feed (k + 1) 5`. -/
def zeroBase (k : ℕ) : Pat := atomRows ++ feed (k + 1) 5

theorem phiOmegaTape_eq_close :
    phiOmegaTape = closeAt [nodeRow 3 4, stub 5] [back 5 6] := by decide

theorem zeroBase_zero : zeroBase 0 = rootZero := by decide

theorem zeroBase_succ (k : ℕ) :
    zeroBase (k + 1) = zeroBase k ++ [back 5 (5 + (k + 1) + 1)] := by
  simp [zeroBase, feed, List.append_assoc]

theorem zeroBase_prefix (k : ℕ) : zeroBase k <+: zeroBase (k + 1) := by
  rw [zeroBase_succ]; exact List.prefix_append _ _

theorem zeroBase_mono {k m : ℕ} (h : k ≤ m) : zeroBase k <+: zeroBase m := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (zeroBase_prefix _)

theorem seq_phiOmega_eq : ∀ k : ℕ,
    Product.sequence [nodeRow 3 4, stub 5] [back 5 6] (k + 1) = zeroBase k
  | 0 => by decide
  | k + 1 => by
    have ih := seq_phiOmega_eq k
    have hstep : Product.sequence [nodeRow 3 4, stub 5] [back 5 6] (k + 2) =
        Product.sequence [nodeRow 3 4, stub 5] [back 5 6] (k + 1) ++
          [back 5 6].map (mapRow (sh 6 (k + 1))) := by
      simp [Product.sequence, RawTransientClosure.copies, slot_eq, List.append_assoc]
    rw [hstep, ih, zeroBase_succ]
    congr 1
    simp [back, mapRow, sh]
    omega

theorem atomRows_block : Block atomRows ω := by
  simpa [atomRows] using unit.first

theorem zeroBase_and_close_rank : ∀ k : ℕ,
    Block (zeroBase k) (fVeb k 0) ∧ Block (closeAt atomRows (feed (k + 1) 5)) (fVeb (k + 1) 0)
  | 0 => by
    have h0 : Block (zeroBase 0) (fVeb 0 0) := by
      rw [zeroBase_zero]; exact rootZero_block
    have hseq : ∀ m : ℕ, Block (Product.sequence atomRows (feed 1 5) (m + 1))
        (fVeb 0 (stairK 0 0 m)) := by
      intro m
      induction m with
      | zero => simpa [Product.sequence, RawTransientClosure.copies_one, zeroBase, stairK_zero] using h0
      | succ m ihm =>
        change Block (Product.sequence atomRows (feed 1 (slot atomRows)) (m + 1 + 1)) _
        rw [(feed_segment 1).repeat_step (U := atomRows) (by decide) (m + 1), stairK_succ]
        exact step_feed_rank 0 ihm (by simp only [Product.sequence, List.length_append, atomRows, List.length_singleton]; omega)
    have hclose : Block (closeAt atomRows (feed 1 5)) (fVeb 1 0) := by
      rw [← iSup_fVeb_stairK_zero 0]
      refine Block.close h0 (feed_pos 1 5) fun m => ?_
      have hpos : 0 < 2 ^ (m + 1) := Nat.one_le_two_pow
      have heq : 2 ^ (m + 1) = (2 ^ (m + 1) - 1) + 1 := by omega
      rw [heq]
      exact hseq (2 ^ (m + 1) - 1)
    exact ⟨h0, hclose⟩
  | k + 1 => by
    obtain ⟨hk, hck⟩ := zeroBase_and_close_rank k
    have hslot : slot (atomRows ++ feed (k + 1) 5) = 5 + (k + 1) + 1 := by
      rw [slot_add, feed_len]; simp [atomRows, slot_eq]; omega
    have hlayer : layer (slot atomRows - 3) (atomRows ++ feed (k + 1) 5) atomRows =
        closeAt atomRows (feed (k + 1) 5) := by
      change layer (slot atomRows - 3) (atomRows ++ feed (k + 1) (slot atomRows)) atomRows =
        closeAt atomRows (feed (k + 1) (slot atomRows))
      rw [← shift_eqK (k + 1) atomRows atomRows]
      exact segK_atom (k + 1) atomRows (by decide)
    have hnext : Block (zeroBase (k + 1)) (fVeb (k + 1) 0) := by
      rw [zeroBase_succ]
      change Block ((atomRows ++ feed (k + 1) 5) ++ [back (slot atomRows) (5 + (k + 1) + 1)]) _
      rw [← hslot]
      exact back_block atomRows_block hk (by decide) (feed_pos (k + 1) 5)
        ((feed_segment (k + 1)).head _ (by decide)) (hlayer ▸ hck)
    have hseq : ∀ m : ℕ, Block (Product.sequence atomRows (feed (k + 2) 5) (m + 1))
        (fVeb (k + 1) (stairK (k + 1) 0 m)) := by
      intro m
      induction m with
      | zero => simpa [Product.sequence, RawTransientClosure.copies_one, zeroBase, stairK_zero] using hnext
      | succ m ihm =>
        change Block (Product.sequence atomRows (feed (k + 2) (slot atomRows)) (m + 1 + 1)) _
        rw [(feed_segment (k + 2)).repeat_step (U := atomRows) (by decide) (m + 1), stairK_succ]
        exact step_feed_rank (k + 1) ihm (by simp only [Product.sequence, List.length_append, atomRows, List.length_singleton]; omega)
    have hclose : Block (closeAt atomRows (feed (k + 2) 5)) (fVeb (k + 2) 0) := by
      rw [← iSup_fVeb_stairK_zero (k + 1)]
      refine Block.close hnext (feed_pos (k + 2) 5) fun m => ?_
      have hpos : 0 < 2 ^ (m + 1) := Nat.one_le_two_pow
      have heq : 2 ^ (m + 1) = (2 ^ (m + 1) - 1) + 1 := by omega
      rw [heq]
      exact hseq (2 ^ (m + 1) - 1)
    exact ⟨hnext, hclose⟩

theorem zeroBase_rank (k : ℕ) : Block (zeroBase k) (fVeb k 0) :=
  (zeroBase_and_close_rank k).1

theorem close_atom_rank (k : ℕ) : Block (closeAt atomRows (feed (k + 1) 5)) (fVeb (k + 1) 0) :=
  (zeroBase_and_close_rank k).2

theorem seq_atom_rank (k : ℕ) : ∀ m : ℕ,
    Block (Product.sequence atomRows (feed (k + 1) 5) (m + 1)) (fVeb k (stairK k 0 m))
  | 0 => by simpa [Product.sequence, RawTransientClosure.copies_one, zeroBase, stairK_zero] using zeroBase_rank k
  | m + 1 => by
    change Block (Product.sequence atomRows (feed (k + 1) (slot atomRows)) (m + 1 + 1)) _
    rw [(feed_segment (k + 1)).repeat_step (U := atomRows) (by decide) (m + 1), stairK_succ]
    exact step_feed_rank k (seq_atom_rank k m)
      (by simp only [Product.sequence, List.length_append, atomRows, List.length_singleton]; omega)

theorem iSup_fVeb_pow : (⨆ n : ℕ, fVeb (2 ^ (n + 1) - 1) 0) = phiOmega := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun n => Ordinal.le_iSup (fun k => fVeb k 0) (2 ^ (n + 1) - 1)
  · refine Ordinal.iSup_le fun k => ?_
    have hk : k ≤ 2 ^ (k + 1) - 1 := by
      have h := Nat.lt_two_pow_self (n := k + 1)
      omega
    exact (fVeb_mono_level hk 0).trans (Ordinal.le_iSup (fun n => fVeb (2 ^ (n + 1) - 1) 0) k)

theorem phiOmegaTape_rank : Block phiOmegaTape phiOmega := by
  rw [phiOmegaTape_eq_close, ← iSup_fVeb_pow]
  refine Block.close (zeroBase_rank 0) (by decide) fun m => ?_
  have hpos : 0 < 2 ^ (m + 1) := Nat.one_le_two_pow
  have heq : 2 ^ (m + 1) = (2 ^ (m + 1) - 1) + 1 := by omega
  rw [heq, seq_phiOmega_eq]
  exact zeroBase_rank (2 ^ (m + 1) - 1)

set_option maxRecDepth 8000 in
theorem phiOmegaTape_walk :
    hops (stem ++ factorRows) [(7, 0), (7, 0)] = some (stem ++ phiOmegaTape) := by decide +kernel

theorem phiOmegaTape_cone : InCone (stem ++ phiOmegaTape) := by
  obtain ⟨_, _, hc⟩ := reached_block phiOmegaTape_walk (by decide +kernel)
  exact hc

theorem zeroBase_cone (k : ℕ) : InCone (stem ++ zeroBase k) := by
  have hk : k ≤ 2 ^ (k + 1) - 1 := by
    have h := Nat.lt_two_pow_self (n := k + 1)
    omega
  have heq : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := by
    have h := Nat.one_le_two_pow (n := k + 1); omega
  have hpre : zeroBase k <+: Product.sequence [nodeRow 3 4, stub 5] [back 5 6] (2 ^ (k + 1)) := by
    rw [heq, seq_phiOmega_eq]
    exact zeroBase_mono hk
  have hc : InCone (stem ++ closeAt [nodeRow 3 4, stub 5] [back 5 6]) :=
    phiOmegaTape_eq_close ▸ phiOmegaTape_cone
  have hr : Block (closeAt [nodeRow 3 4, stub 5] [back 5 6]) phiOmega :=
    phiOmegaTape_eq_close ▸ phiOmegaTape_rank
  exact hc.place hr (inplace_close (zeroBase_rank 0) (by decide) (by decide) k (.pre hpre (.refl _)))

theorem close_atom_cone (k : ℕ) : InCone (stem ++ closeAt atomRows (feed (k + 1) 5)) := by
  have hc := zeroBase_cone (k + 1)
  have hslot : slot (atomRows ++ feed (k + 1) 5) = 5 + (k + 1) + 1 := by
    rw [slot_add, feed_len]; simp [atomRows, slot_eq]; omega
  have hlayer : layer (slot atomRows - 3) (atomRows ++ feed (k + 1) 5) atomRows =
      closeAt atomRows (feed (k + 1) 5) := by
    change layer (slot atomRows - 3) (atomRows ++ feed (k + 1) (slot atomRows)) atomRows =
      closeAt atomRows (feed (k + 1) (slot atomRows))
    rw [← shift_eqK (k + 1) atomRows atomRows]
    exact segK_atom (k + 1) atomRows (by decide)
  have hd : InPlace (zeroBase (k + 1)) (closeAt atomRows (feed (k + 1) 5)) := by
    rw [zeroBase_succ]
    change InPlace ((atomRows ++ feed (k + 1) 5) ++ [back (slot atomRows) (5 + (k + 1) + 1)]) _
    rw [← hslot, ← hlayer]
    exact inplace_back atomRows_block (zeroBase_rank k) (by decide) (feed_pos (k + 1) 5) (.refl _)
  exact hc.place (zeroBase_rank (k + 1)) hd

/-! ## Part 6: Main results — bases, fixed-point laws, successor laws, and `core_entries` up to `φ(ω, 0)` -/

/-- **Main Theorem 1**: Every `ε`-fixed point `z < φ(ω, 0)` admits a `FreeBase Z z`
with `InCone (stem ++ closeAt Z (feedTwo (slot Z)))`. -/
theorem bases_below_phi_omega : ∀ z : O, ε_ z = z → z < phiOmega →
    ∃ Z : Pat, FreeBase Z z ∧ InCone (stem ++ closeAt Z (feedTwo (slot Z))) := by
  intro z hfz hz
  have hge1 : fVeb 1 0 ≤ z := by
    obtain ⟨ξ, rfl⟩ := (mem_range_deriv epsilon_jump.normal).mpr hfz
    exact zet_mono.monotone zero_le
  obtain ⟨k0, hk0⟩ := Ordinal.lt_iSup_iff.mp hz
  have hex : ∃ k : ℕ, z < fVeb k 0 := ⟨k0, hk0⟩
  let m := Nat.find hex
  have hm_lt : z < fVeb m 0 := Nat.find_spec hex
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have : m = 0 ∨ m = 1 := by omega
    rcases this with h0 | h1
    · rw [h0] at hm_lt
      exact absurd ((fVeb_zero_lt_succ 0).trans_le hge1) (not_lt.mpr hm_lt.le)
    · rw [h1] at hm_lt
      exact absurd hge1 (not_le.mpr hm_lt)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
  have hlo : fVeb (k + 1) 0 ≤ z := not_lt.mp (Nat.find_min hex (m := k + 1) (by omega))
  have hhi : z < fVeb (k + 2) 0 := hk ▸ hm_lt
  have hsup : (⨆ n : ℕ, fVeb (k + 1) (stairK (k + 1) 0 (2 ^ (n + 1) - 1))) = fVeb (k + 2) 0 :=
    iSup_fVeb_stairK_zero (k + 1)
  have hlt_s : z < ⨆ j : ℕ, fVeb (k + 1) (stairK (k + 1) 0 j) := by
    rw [← hsup] at hhi
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hhi
    exact hn.trans_le (Ordinal.le_iSup (fun j => fVeb (k + 1) (stairK (k + 1) 0 j)) (2 ^ (n + 1) - 1))
  obtain ⟨j0, hj0⟩ := Ordinal.lt_iSup_iff.mp hlt_s
  have hexj : ∃ j : ℕ, z < fVeb (k + 1) (stairK (k + 1) 0 j) := ⟨j0, hj0⟩
  let r0 := Nat.find hexj
  have hr0_lt : z < fVeb (k + 1) (stairK (k + 1) 0 r0) := Nat.find_spec hexj
  have hr0_pos : 0 < r0 := by
    by_contra h0
    have heq0 : r0 = 0 := by omega
    rw [heq0, stairK_zero] at hr0_lt
    exact absurd hlo (not_le.mpr hr0_lt)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr0_pos)
  have hr_lo : fVeb (k + 1) (stairK (k + 1) 0 r) ≤ z :=
    not_lt.mp (Nat.find_min hexj (m := r) (by omega))
  have hr_hi : z < fVeb (k + 1) (stairK (k + 1) 0 r + fVeb (k + 1) (stairK (k + 1) 0 r)) := by
    rwa [hr, stairK_succ] at hr0_lt
  set c : O := stairK (k + 1) 0 r
  set W : Pat := Product.sequence atomRows (feed (k + 2) 5) (r + 1)
  have hW : Block W (fVeb (k + 1) c) := seq_atom_rank (k + 1) r
  have lW : 0 < W.length := by
    simp only [W, Product.sequence, List.length_append, atomRows, List.length_singleton]; omega
  have hW1_cone : InCone (stem ++ (W ++ feed (k + 2) (slot W))) := by
    have hstep : W ++ feed (k + 2) (slot W) =
        Product.sequence atomRows (feed (k + 2) 5) (r + 2) :=
      ((feed_segment (k + 2)).repeat_step (U := atomRows) (by decide) (r + 1)).symm
    rw [hstep]
    refine (close_atom_cone (k + 1)).place (close_atom_rank (k + 1))
      (inplace_close (zeroBase_rank (k + 1)) (feed_pos (k + 2) 5) (by decide) (r + 1) ?_)
    exact .pre (sequence_mono (Nat.lt_two_pow_self (n := r + 2)).le) (.refl _)
  have hWseg_cone : InCone (stem ++ (W ++ segK (k + 1) W (slot W))) :=
    hW1_cone.place (step_feed_rank (k + 1) hW lW) (inplace_feed_succ (k + 1) hW lW)
  obtain ⟨y, hy_le, hy_lo, hy_hi⟩ :=
    veb_interval (k + 1) hr_lo hr_hi (fVeb_isSuccLimit (k + 1) c)
  have hW_mul : Block W (ω * fVeb (k + 1) c) := by rwa [omega0_mul_fVeb]
  obtain ⟨U', hU', lU', hU'_cone⟩ :=
    segK_close_at (k + 1) hW lW hW_mul hy_le hWseg_cone
  rw [← add_assoc] at hy_hi
  exact veb_bases k hU' lU' hU'_cone hfz hy_lo hy_hi

/-- **Main Theorem 2**: `FixedRule` holds for all `ζ_(i + 1) < φ(ω, 0)`. -/
theorem fixed_rule_below_phi_omega : FixedRule fun i => zet (i + 1) < phiOmega := by
  intro i hi u n eu
  have hlt : zet i < phiOmega := (zet_mono (lt_add_one i)).trans hi
  obtain ⟨Z, hZ, hZc⟩ := bases_below_phi_omega (zet i) (zet_fix i) hlt
  refine fs_next hZ (zet_mono (lt_add_one i)) (zet_fix (i + 1)) (fun r a b => ?_) hZc eu n
  exact zet_between b r a le_rfl

/-- **Main Theorem 3**: `SuccRule` holds for all `y < φ(ω, 0)`. -/
theorem succ_rule_below_phi_omega : SuccRule fun y => y < phiOmega := by
  intro y hy u n eu
  obtain ⟨z, zz, le, nf⟩ := last_fixed y
  obtain ⟨Z, hZ⟩ : ∃ Z, FreeBase Z z :=
    zz.elim (fun e => e ▸ ⟨_, free_zero⟩) fun f =>
      let ⟨Z, hZ, _⟩ := bases_below_phi_omega z f (le.trans_lt hy); ⟨Z, hZ⟩
  refine hZ.succ le (fun r g t f => ?_) eu n
  rcases t.lt_or_eq with t | t
  · exact nf r g (Order.lt_add_one_iff.mp t) f
  · have hlim : IsSuccLimit r := by
      rw [← f, ← eps_pow]
      exact isSuccLimit_opow_left isSuccLimit_omega0 (epsilon_pos r).ne'
    exact hlim.succ_ne y (by rw [t]; rfl)

/-- **Main Theorem 4**: Fundamental sequence of `fVeb (k + 1) 0 = φ(k + 2, 0)` for all `k : ℕ`. -/
theorem fs_fVeb_zero (k : ℕ) {u : CNam} (eu : u.ord = fVeb (k + 1) 0) (n : ℕ) :
    (CNam.fs u n).ord = fVeb k (stairK k 0 (2 ^ (n + 1) - 1)) := by
  have hl : Later (closeAt atomRows (feed (k + 1) 5))
      (fun m => fVeb k (stairK k 0 (2 ^ (m + 1) - 1))) :=
    closed_calls (U := atomRows) (V := feed (k + 1) 5) (zeroBase_rank k) (by decide)
      (feed_pos (k + 1) 5) fun m => by
        have hpos : 0 < 2 ^ (m + 1) := Nat.one_le_two_pow
        have heq : 2 ^ (m + 1) = (2 ^ (m + 1) - 1) + 1 := by omega
        rw [heq]
        exact seq_atom_rank k (2 ^ (m + 1) - 1)
  exact (Call.callAt ⟨_, hl, rfl⟩).name (close_atom_cone k) (eu ▸ (close_atom_rank k).rank)

/-- **Main Theorem 5**: Fundamental sequence of `phiOmega = φ(ω, 0)`:
`φ(ω, 0)[n] = fVeb (2^(n + 1) - 1) 0`. -/
theorem fs_phi_omega {u : CNam} (eu : u.ord = phiOmega) (n : ℕ) :
    (CNam.fs u n).ord = fVeb (2 ^ (n + 1) - 1) 0 := by
  have hl : Later phiOmegaTape (fun m => fVeb (2 ^ (m + 1) - 1) 0) := by
    rw [phiOmegaTape_eq_close]
    exact closed_calls (U := [nodeRow 3 4, stub 5]) (V := [back 5 6]) (zeroBase_rank 0)
      (by decide) (by decide) fun m => by
        have hpos : 0 < 2 ^ (m + 1) := Nat.one_le_two_pow
        have heq : 2 ^ (m + 1) = (2 ^ (m + 1) - 1) + 1 := by omega
        rw [heq, seq_phiOmega_eq]
        exact zeroBase_rank (2 ^ (m + 1) - 1)
  exact (Call.callAt ⟨_, hl, rfl⟩).name phiOmegaTape_cone (eu ▸ phiOmegaTape_rank.rank)

/-- **Main Theorem 6**: `φ(ω, 0) < coreBound`, and every entry of `coreBound`'s fundamental
sequence satisfies `φ(ω, 0) ≤ C[n] < C` (strengthening `RoadCrossRootWqoOpen.core_entries`). -/
theorem core_entries_phi_omega {u : CNam} (eu : u.ord = coreBound) (n : ℕ) :
    phiOmega ≤ (CNam.fs u n).ord ∧ (CNam.fs u n).ord < coreBound ∧ ¬ Wide.RankW (CNam.fs u n).ord := by
  obtain ⟨Q, q⟩ : ∃ Q, rawStep (stem ++ factorRows) 0 = some Q :=
    Option.isSome_iff_exists.mp (by decide +kernel)
  have r : HasRankRaw (stem ++ factorRows) u.ord := eu ▸ factor_block.rank
  have rQ := CNam.fs_any factor_cone (by decide +kernel) r q
  have w : hops Q [(7, 0), (7, 0)] = some (stem ++ phiOmegaTape) := by
    have k : (rawStep (stem ++ factorRows) 0).bind (fun Q => hops Q [(7, 0), (7, 0)]) =
        some (stem ++ phiOmegaTape) := by decide +kernel
    rwa [q] at k
  obtain ⟨y, l, s⟩ := reach_rank (hops_reach (factor_block.root.reached (.call ⟨0, q⟩)) w) rQ
  obtain rfl := hasRankRaw_unique s phiOmegaTape_rank.rank
  have hlim : u.kindC = .limit := (u.kindC_spec _).mpr (by
    rw [eu, ← core_epsilon, ← eps_pow]
    exact isSuccLimit_opow_left isSuccLimit_omega0 (epsilon_pos _).ne')
  have a : phiOmega ≤ (CNam.fs u n).ord :=
    l.trans (CNam.le_ord.mp (CNam.fs_mono u (Nat.zero_le n)))
  have b : (CNam.fs u n).ord < coreBound :=
    eu ▸ CNam.lt_ord.mp (CNam.fs_lt (CNam.limit_iff.mp hlim).1 n)
  refine ⟨a, b, fun hr => absurd (gap_core hr b) (not_lt.mpr (le_trans ?_ a))⟩
  have hz0 : zet 0 ≤ phiOmega := Ordinal.le_iSup (fun k => fVeb k 0) 1
  exact (below_zet le_rfl).le.trans hz0

theorem phi_omega_lt_coreBound : phiOmega < coreBound := by
  obtain ⟨u, eu⟩ := CNam.ord_onto (x := coreBound) (Wide.rankW_height Wide.rankW_clo.seed)
  obtain ⟨a, b, _⟩ := core_entries_phi_omega eu 0
  exact a.trans_lt b

end LogicUnity.CrossRepo.GeminiCrossRootFreeBaseVeblen

#print axioms LogicUnity.CrossRepo.GeminiCrossRootFreeBaseVeblen.bases_below_phi_omega
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFreeBaseVeblen.fixed_rule_below_phi_omega
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFreeBaseVeblen.succ_rule_below_phi_omega
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFreeBaseVeblen.fs_fVeb_zero
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFreeBaseVeblen.fs_phi_omega
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFreeBaseVeblen.core_entries_phi_omega
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFreeBaseVeblen.phi_omega_lt_coreBound
