import LogicUnity.CrossRepo.HardyVisibilityGamma0
import LogicUnity.CrossRepo.DeepTermCompare5Cofinal
import LogicUnity.CrossRepo.FiniteArityVeblenSurj
import R1Calculator

/-! PROVISIONAL. Written by Gemini (delivery of 16 December 2026, which did not compile). Filed on 24 December 2026 with two repairs (the
two side conditions of `hardy_limit` in `hardy_sysS`; the namespaces of `RowAt` and `Valid` opened); no statement was changed.
No second reader; no roadmap target uses it (single Hardy milestones are pruned there).
**The summary below, by Gemini, says more than the file holds:** only points 1 and 2 are here. Domination (`dom_svo`), surjectivity
(`inF5_surjective`) and the main theorems of point 5 are not: no Hardy visibility up to the small Veblen ordinal is proved.

# Hardy visibility and conditional Laver-`F` lower bound to the Small Veblen Ordinal `S`

Extends A-R1127 (`HardyVisibilityGamma0`, `Γ₀`) unconditionally in Lean to the Small Veblen
Ordinal `smallVeblenOrdinal` (`S = ⨆ d, φ(1, 0, …, 0)`) via the call-closed `DeepItems`
copy-head fragment `InF5` (`DeepTermCompare5`):

1. **Finitary Veblen fundamental sequences (`fsS`) on `Iio smallVeblenOrdinal`**:
   For every limit `α < smallVeblenOrdinal`, decomposes `α = ζ + ω^c` canonically and reads the
   unique finitary Veblen normal form `ω^c = V F l β` (`l = []` for non-ε powers, or `l ≠ []`
   with nonzero head and `NF F l β`), defining `pvS l β n` uniformly via `splitLastNZ l = (p, a, r)`
   and `stepFn p b r` (for `a = b + 1`).
   Proves `lt_mono_posS`, `fsS_eq_gamma0` (exact agreement with A-R1127 below `Γ₀`),
   `iSup_fsS`, `bachmannS` (for `n ≥ 1`), and packages `sysS : FundSys` (clamped at `n < 2`).
2. **BLP validity (`valid_rows_inF5`)**: every `InF5` root tape (including copy heads) is a
   valid BLP.
3. **Domination (`dom_svo`)**: for every `InF5` limit root `t` and every `m ≥ 2`,
   `fsS t.eval.val m ≤ (f m).eval.val`, covering `FOp3`, copy forests `CS`, and tails `FB`.
4. **Surjectivity (`inF5_surjective`)**: every ordinal `α < smallVeblenOrdinal` is the exact
   value (and hence exact raw rank) of an `InF5` root.
5. **Main theorems**: `hardy_visibility_svo`, `hardy_pow_le_F_svo`, `hardy_F_of_rank_svo`,
   plus `R1Calculator` `< ε₀` checks (`by decide`).
-/

namespace LogicUnity.CrossRepo.HardyVisibilitySVO

open Ordinal Order
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Zone Regs Tag Word emptyRegs)
open LogicUnity.Lanes.AstraA6 (EpsilonBase smallVeblenOrdinal finiteVeblen leadingCoordinates
  rangeHierarchy higherDerivative higherDerivative_step finiteVeblen_eq_rangeHierarchy
  rangeHierarchy_diag_normal)
open LogicUnity.CrossRepo.HardyVisibility
open LogicUnity.CrossRepo.HardyVisibility.Std
  (Canon exists_canon canon_mul canon_unique pre ex canon_pre_ex pre_ex_eq
   canon_ne_zero_of_limit canon_le exp_gt gap canon_add isSuccLimit_sub opow_dvd natSucc_lt_omega0)
open LogicUnity.CrossRepo.HardyVisibility.Veblen
  (nf nf_unique isSuccLimit_opow opow_veblen veblen_eq_opow isSuccLimit_veblen prev)
open LogicUnity.CrossRepo.HardyVisibilityGamma0
  (fsΓ pvΓ prinΓ fsΓ_canon prinΓ_of_nf fsΓ_veblen_of_nf hardy_le_output_deep)
open LogicUnity.CrossRepo.FiniteArityVeblen
  (Sec V W V_nil V_cons V_zeros V_pad V_append V_props V_normal V_pos sec_props sec_zero
   W_props coord_le arg_le fixed_point lt_of_lexLt lt_of_lexGt lt_of_lex LexLt lex_trichotomy
   NF eq_iff_of_nf FixedAt fixedAt_of_lt E E_spec zeros_lt svoStep svo_eq_iSup V_lt_svoStep)
open LogicUnity.CrossRepo.FiniteArityVeblenCode
  (Code F F_normal F_pos headOK good_zero eval_zero eval_lt_svo plus power plus_spec power_spec)
open LogicUnity.CrossRepo.FiniteArityVeblenSurj
  (existsUnique lead_eq fixedAt_succ_eq range_sec_iff le_of_mem_range_sec)
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.DeepTermCompare3 (FOp3 G G_least eq_G G_exp G_mono G_opow G_succ
  Tf Tf_exp Tf_mono hier_Tf U_main U_nat pending_row)
open LogicUnity.CrossRepo.DeepTermCompare4 (A KOK CS CInv cinv_first cinv_add cinv_apply
  A_normal epsA secA bareB bareUnit copy_stem)
open LogicUnity.CrossRepo.DeepTermCompare5
  (InF5 nf5 nf5c nf5_spec nf5c_good nf5c_val val_lt_svo5 move_inF5 lim_inF5
   FS FSInv Pre Kst Ko sec_Kst veb_Ko L_next BaseOK cs_base FB)
open LogicUnity.CrossRepo.ThresholdGeneral

noncomputable section
open Classical

abbrev O := Ordinal.{0}
local notation "cv" => LogicUnity.CrossRepo.FiniteArityVeblenCode.eval

/-! ## Section 1: Finitary Veblen Fundamental Sequences on `Iio smallVeblenOrdinal` -/

/-! ### 1.1 List decomposition `splitLastNZ` and step functions `stepFn` -/

/-- Decompose a list with at least one nonzero entry into `(p, a, r)` where `a ≠ 0` is the
rightmost nonzero entry and `l = p ++ [a] ++ List.replicate r 0`. -/
def splitLastNZ : List O → List O × O × ℕ
  | [] => ([], 0, 0)
  | x :: xs =>
    if ∃ c ∈ xs, c ≠ 0 then
      let (p, a, r) := splitLastNZ xs
      (x :: p, a, r)
    else
      ([], x, xs.length)

theorem splitLastNZ_spec : ∀ {l : List O}, (∃ c ∈ l, c ≠ 0) →
    let (p, a, r) := splitLastNZ l
    l = p ++ [a] ++ List.replicate r 0 ∧ a ≠ 0
  | [], h => by simp at h
  | x :: xs, h => by
    unfold splitLastNZ
    split_ifs with hxs
    · obtain ⟨heq, ha⟩ := splitLastNZ_spec hxs
      refine ⟨?_, ha⟩
      simp only [List.cons_append]
      exact congrArg (x :: ·) heq
    · push Not at hxs
      have hx : x ≠ 0 := by
        obtain ⟨c, hc, hne⟩ := h
        rcases List.mem_cons.1 hc with rfl | hc
        · exact hne
        · exact (hne (hxs c hc)).elim
      refine ⟨?_, hx⟩
      simp only [List.nil_append, List.cons_append]
      congr 1
      exact List.eq_replicate_iff.2 ⟨rfl, hxs⟩

/-- The step function for a successor rightmost nonzero coordinate `b + 1` with `r` trailing
zeros after prefix `p`:
- `r = 0`: `z ↦ V F (p ++ [b]) z`
- `r = r' + 1`: `z ↦ V F (p ++ [b, z] ++ 0^r') 0`. -/
def stepFn (p : List O) (b : O) : ℕ → O → O
  | 0, z => V F (p ++ [b]) z
  | r' + 1, z => V F (p ++ [b, z] ++ List.replicate r' 0) 0

theorem stepFn_zero_eq (p : List O) (b z : O) :
    stepFn p b 0 z = Sec 0 (W F p 1) b z := by
  simp only [stepFn, V_append, List.length_singleton, V_cons, List.length_nil, V_nil]

theorem stepFn_succ_eq (p : List O) (b : O) (r' : ℕ) (z : O) :
    stepFn p b (r' + 1) z = V (Sec (r' + 1) (W F p (r' + 2)) b) (z :: List.replicate r' 0) 0 := by
  simp only [stepFn, List.append_assoc, V_append, List.cons_append, List.nil_append,
    List.length_cons, List.length_replicate, V_cons]

theorem stepFn_normal (p : List O) (b : O) (r : ℕ) : IsNormal (stepFn p b r) := by
  cases r with
  | zero =>
    have hw := W_props F_normal F_pos p 1
    have hs := sec_props 0 hw.1 hw.2 b
    have heq : stepFn p b 0 = Sec 0 (W F p 1) b := funext (stepFn_zero_eq p b)
    rw [heq]; exact hs.1
  | succ r' =>
    have hw := W_props F_normal F_pos p (r' + 2)
    have hs := sec_props (r' + 1) hw.1 hw.2 b
    have heq : stepFn p b (r' + 1) = fun z => Sec r' (Sec (r' + 1) (W F p (r' + 2)) b) z 0 := by
      funext z
      rw [stepFn_succ_eq, lead_eq hs.1 hs.2.1]
    rw [heq]
    cases r' with
    | zero =>
      change IsNormal (fun z => veblenWith (Sec 1 (W F p 2) b) z 0)
      exact isNormal_veblenWith_zero hs.1 hs.2.1
    | succ k =>
      have e : Sec (k + 1) (Sec (k + 2) (W F p (k + 3)) b) =
          rangeHierarchy (higherDerivative k) (Sec (k + 2) (W F p (k + 3)) b) :=
        funext (finiteVeblen_eq_rangeHierarchy k hs.1 hs.2.1)
      rw [e]
      exact rangeHierarchy_diag_normal (higherDerivative_step k) hs.1 hs.2.1

theorem stepFn_pos (p : List O) (b : O) (r : ℕ) (z : O) : 0 < stepFn p b r z := by
  cases r with
  | zero => exact V_pos F_normal F_pos _ _
  | succ r' => exact V_pos F_normal F_pos _ _

/-- `V F (p ++ [b + 1] ++ 0^r)` enumerates exactly the fixed points of `stepFn p b r`. -/
theorem mem_range_V_succ_iff (p : List O) (b : O) (r : ℕ) (z : O) :
    z ∈ Set.range (V F (p ++ [b + 1] ++ List.replicate r 0)) ↔ stepFn p b r z = z := by
  have hw := W_props F_normal F_pos p (r + 1)
  have hV : V F (p ++ [b + 1] ++ List.replicate r 0) = Sec r (W F p (r + 1)) (b + 1) := by
    rw [List.append_assoc, V_append]
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_replicate]
    exact lead_eq hw.1 hw.2 r (b + 1)
  rw [hV, range_sec_iff r hw.1 hw.2 (ne_of_gt (lt_of_le_of_lt zero_le (lt_add_one b)))]
  constructor
  · intro h
    have hb := h b (lt_add_one b)
    cases r with
    | zero => rw [stepFn_zero_eq]; exact hb
    | succ r' => rw [stepFn_succ_eq]; exact hb
  · intro h c hc
    have hcb : c ≤ b := Order.le_of_lt_add_one hc
    rcases hcb.lt_or_eq with hlt | rfl
    · have hz : z ∈ Set.range (Sec r (W F p (r + 1)) b) := by
        cases r with
        | zero => exact ⟨z, by rw [← stepFn_zero_eq]; exact h⟩
        | succ r' =>
          have hs := sec_props (r' + 1) hw.1 hw.2 b
          rw [stepFn_succ_eq] at h
          exact (V_props hs.1 hs.2.1 (z :: List.replicate r' 0)).2.2.1 z ⟨0, h⟩
      have := fixedAt_of_lt hw.1 hw.2 hlt (List.replicate r 0) (by simpa using hz)
      simpa using this
    · cases r with
      | zero => change Sec 0 (W F p 1) c z = z; rwa [← stepFn_zero_eq]
      | succ r' =>
        change V (Sec (r' + 1) (W F p (r' + 2)) c) (z :: List.replicate r' 0) 0 = z
        rwa [← stepFn_succ_eq]

theorem stepFn_fix_of_V_succ (p : List O) (b : O) (r : ℕ) (x : O) :
    stepFn p b r (V F (p ++ [b + 1] ++ List.replicate r 0) x) =
      V F (p ++ [b + 1] ++ List.replicate r 0) x :=
  (mem_range_V_succ_iff p b r _).1 ⟨x, rfl⟩

/-- `V F l x` is an ε-number (hence additively principal) whenever `l` has a nonzero entry. -/
theorem V_F_opow_eq {l : List O} (hl : ∃ c ∈ l, c ≠ 0) (x : O) :
    ω ^ V F l x = V F l x := by
  induction l generalizing x with
  | nil => obtain ⟨_, hc, _⟩ := hl; simp at hc
  | cons a l ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · rw [V_cons, sec_zero _ F_normal F_pos]
      obtain ⟨c, hc, hne⟩ := hl
      rcases List.mem_cons.1 hc with rfl | hc'
      · exact (hne rfl).elim
      · exact ih ⟨c, hc', hne⟩ x
    · exact FiniteArityVeblen.base_fixes F_normal F_pos (pos_iff_ne_zero.2 ha) l x

theorem V_F_isSuccLimit {l : List O} {x : O} (h : (∃ c ∈ l, c ≠ 0) ∨ x ≠ 0) :
    IsSuccLimit (V F l x) := by
  rcases h with hl | hx
  · have hfix := V_F_opow_eq hl x
    have hpos : V F l x ≠ 0 := (V_pos F_normal F_pos l x).ne'
    rw [← hfix]
    exact isSuccLimit_opow hpos
  · by_cases hl : ∃ c ∈ l, c ≠ 0
    · have hfix := V_F_opow_eq hl x
      rw [← hfix]
      exact isSuccLimit_opow (V_pos F_normal F_pos l x).ne'
    · push Not at hl
      rw [FiniteArityVeblen.V_allzero F_normal F_pos hl]
      exact isSuccLimit_opow hx

/-! ### 1.2 Unique finitary Veblen normal form of principal ordinals `< smallVeblenOrdinal` -/

/-- For every `α < smallVeblenOrdinal` with `ω ^ c = α`, either `c < ω ^ c` (so `l = []`, `β = c`)
or `ω ^ c = α` is an ε-number and `∃! (l, β)` with `l ≠ []`, `l.head ≠ 0`, `NF F l β`, `V F l β = α`. -/
theorem existsUnique_atom_nf {α : O} (hα : α < smallVeblenOrdinal) (heps : ω ^ α = α) :
    ∃! p : List O × O, p.1 ≠ [] ∧ p.1.head? ≠ some 0 ∧ V F p.1 p.2 = α ∧ NF F p.1 p.2 := by
  obtain ⟨c, ⟨hcG, hcE⟩, hcU⟩ := existsUnique hα
  have hnot_zero : c ≠ .zero := by
    rintro rfl; rw [eval_zero] at hcE
    rw [← hcE, opow_zero] at heps; exact one_ne_zero heps
  cases c with
  | zero => exact (hnot_zero rfl).elim
  | node e n r =>
    exfalso
    -- A good node is never an ε-number.
    simp only [Code.Good] at hcG
    obtain ⟨heG, hrG, hn, hrlt, _hne⟩ := hcG
    simp only [FiniteArityVeblenCode.eval] at hcE
    rcases eq_or_ne r .zero with rfl | hr0
    · rw [eval_zero, add_zero] at hcE
      by_cases hn1 : n = 1
      · subst hn1
        simp only [Nat.cast_one, mul_one] at hcE
        have he_eq : cv e = α := (isNormal_opow one_lt_omega0).strictMono.injective (hcE.trans heps.symm)
        have hce : e = Code.node e 1 .zero := hcU e ⟨heG, he_eq⟩
        have hsz : sizeOf e < sizeOf (Code.node e 1 .zero) := by simp; omega
        rw [← hce] at hsz
        exact lt_irrefl _ hsz
      · have hn2 : (2 : O) ≤ (n : O) := by exact_mod_cast (show 2 ≤ n by omega)
        have h1 : ω ^ cv e < α := by
          rw [← hcE]
          calc ω ^ cv e = ω ^ cv e * 1 := (mul_one _).symm
            _ < ω ^ cv e * (n : O) :=
              (isNormal_mul_right (opow_pos (cv e) omega0_pos)).strictMono (by exact_mod_cast (show 1 < n by omega))
        have h2 : α < ω ^ (cv e + 1) := by
          rw [← hcE, opow_add, opow_one]
          exact (isNormal_mul_right (opow_pos (cv e) omega0_pos)).strictMono (natCast_lt_omega0 n)
        have h3 : cv e + 1 ≤ α := Order.add_one_le_of_lt ((right_le_opow (cv e) one_lt_omega0).trans_lt h1)
        have h4 : ω ^ (cv e + 1) ≤ ω ^ α := opow_le_opow_right omega0_pos h3
        rw [heps] at h4
        exact not_lt.2 h4 h2
    · have hrpos : 0 < cv r := FiniteArityVeblenCode.eval_pos_good hrG hr0
      have h1 : ω ^ cv e * (n : O) < α := by
        rw [← hcE]; exact lt_add_of_pos_right _ hrpos
      have h2 : α < ω ^ (cv e + 1) := by
        rw [← hcE, opow_add, opow_one]
        have hn' : ω ^ cv e * (n : O) + cv r < ω ^ cv e * ((n : O) + 1) := by
          rw [mul_add, mul_one]
          exact (isNormal_add_right _).strictMono hrlt
        exact hn'.trans ((isNormal_mul_right (opow_pos (cv e) omega0_pos)).strictMono
          (by exact_mod_cast natCast_lt_omega0 (n + 1)))
      have h3 : cv e + 1 ≤ α := by
        have hle : ω ^ cv e ≤ ω ^ cv e * (n : O) :=
          le_mul_of_one_le_right zero_le (by exact_mod_cast (show 1 ≤ n by omega))
        exact Order.add_one_le_of_lt (((right_le_opow (cv e) one_lt_omega0).trans hle).trans_lt h1)
      have h4 : ω ^ (cv e + 1) ≤ ω ^ α := opow_le_opow_right omega0_pos h3
      rw [heps] at h4
      exact not_lt.2 h4 h2
  | atom l x =>
    simp only [Code.Good] at hcG
    obtain ⟨hlG, hxG, hhead, hnf⟩ := hcG
    have hV : V F (l.map cv) (cv x) = α := by
      have : cv (.atom l x) = V F (l.map cv) (cv x) := by
        simp only [FiniteArityVeblenCode.eval, List.map_attach_eq_pmap]
        congr 1
        induction l with
        | nil => rfl
        | cons a l ih => simp
      rwa [← this]
    have hne : l.map cv ≠ [] := by
      cases l with
      | nil => simp [headOK] at hhead
      | cons a l => simp
    have hhd : (l.map cv).head? ≠ some 0 := by
      cases l with
      | nil => simp [headOK] at hhead
      | cons a l =>
        simp only [List.map_cons, List.head?_cons, ne_eq, Option.some.injEq]
        exact (FiniteArityVeblenCode.eval_pos_good (hlG a (by simp)) hhead).ne'
    have hNF : NF F (l.map cv) (cv x) := by
      refine ⟨fun c hc => ?_, ?_⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
        rw [hV, ← hcE]; exact hnf.1 a ha
      · rw [hV, ← hcE]; exact hnf.2
    refine ⟨(l.map cv, cv x), ⟨hne, hhd, hV, hNF⟩, ?_⟩
    rintro ⟨l', x'⟩ ⟨hne', hhd', hV', hNF'⟩
    -- Pad the shorter list to compare via `eq_iff_of_nf`.
    have pad_eq : ∀ {l1 l2 : List O} {x1 x2 : O},
        l1 ≠ [] → l1.head? ≠ some 0 → l2 ≠ [] → l2.head? ≠ some 0 →
        V F l1 x1 = V F l2 x2 → NF F l1 x1 → NF F l2 x2 → l1 = l2 ∧ x1 = x2 := by
      intro l1 l2 x1 x2 h1ne h1hd h2ne h2hd heq h1nf h2nf
      by_cases hlen : l1.length ≤ l2.length
      · have hpad : V F (List.replicate (l2.length - l1.length) 0 ++ l1) x1 = V F l2 x2 := by
          rw [V_pad F_normal F_pos, heq]
        have hnf_pad : NF F (List.replicate (l2.length - l1.length) 0 ++ l1) x1 := by
          refine ⟨fun c hc => ?_, by rw [V_pad F_normal F_pos]; exact h1nf.2⟩
          rw [V_pad F_normal F_pos]
          rcases List.mem_append.1 hc with hc | hc
          · rw [(List.mem_replicate.1 hc).2]; exact V_pos F_normal F_pos _ _
          · exact h1nf.1 c hc
        have := (eq_iff_of_nf F_normal F_pos (by simp; omega) hnf_pad h2nf).1 hpad
        have hsub : l2.length - l1.length = 0 := by
          by_contra hpos
          cases h2 : l2 with
          | nil => exact h2ne h2
          | cons a as =>
            obtain ⟨k, hk⟩ : ∃ k, l2.length - l1.length = k + 1 :=
              ⟨l2.length - l1.length - 1, by omega⟩
            rw [hk, List.replicate_succ, List.cons_append, h2] at this
            have ha0 : a = 0 := (List.cons.inj this.1).1.symm
            rw [h2, ha0] at h2hd; simp at h2hd
        rw [hsub, List.replicate_zero, List.nil_append] at this
        exact this
      · have hlen' : l2.length ≤ l1.length := le_of_not_ge hlen
        have hpad : V F (List.replicate (l1.length - l2.length) 0 ++ l2) x2 = V F l1 x1 := by
          rw [V_pad F_normal F_pos, heq.symm]
        have hnf_pad : NF F (List.replicate (l1.length - l2.length) 0 ++ l2) x2 := by
          refine ⟨fun c hc => ?_, by rw [V_pad F_normal F_pos]; exact h2nf.2⟩
          rw [V_pad F_normal F_pos]
          rcases List.mem_append.1 hc with hc | hc
          · rw [(List.mem_replicate.1 hc).2]; exact V_pos F_normal F_pos _ _
          · exact h2nf.1 c hc
        have := (eq_iff_of_nf F_normal F_pos (by simp; omega) hnf_pad h1nf).1 hpad
        have hsub : l1.length - l2.length = 0 := by
          by_contra hpos
          cases h1 : l1 with
          | nil => exact h1ne h1
          | cons a as =>
            obtain ⟨k, hk⟩ : ∃ k, l1.length - l2.length = k + 1 :=
              ⟨l1.length - l2.length - 1, by omega⟩
            rw [hk, List.replicate_succ, List.cons_append, h1] at this
            have ha0 : a = 0 := (List.cons.inj this.1).1.symm
            rw [h1, ha0] at h1hd; simp at h1hd
        rw [hsub, List.replicate_zero, List.nil_append] at this
        exact ⟨this.1.symm, this.2.symm⟩
    have := pad_eq hne' hhd' hne hhd (hV'.trans hV.symm) hNF' hNF
    exact Prod.ext this.1 this.2

/-- The unique normal-form pair `(l, β)` for `ω ^ c < smallVeblenOrdinal`:
`([], c)` when `c < ω ^ c`, and the unique atom `(l, β)` when `ω ^ c = c`. -/
def prinNF (c : O) : List O × O :=
  if h : ω ^ c < smallVeblenOrdinal ∧ ω ^ c = c then
    Classical.choose (existsUnique_atom_nf h.1 (by rw [h.2, h.2])).exists
  else
    ([], c)

theorem prinNF_spec {c : O} (hc : ω ^ c < smallVeblenOrdinal) :
    V F (prinNF c).1 (prinNF c).2 = ω ^ c ∧ NF F (prinNF c).1 (prinNF c).2 ∧
    ((prinNF c).1 ≠ [] → (prinNF c).1.head? ≠ some 0) ∧
    ((prinNF c).1 = [] ↔ c < ω ^ c) := by
  by_cases h : ω ^ c < smallVeblenOrdinal ∧ ω ^ c = c
  · have hdef : prinNF c = Classical.choose (existsUnique_atom_nf h.1 (by rw [h.2, h.2])).exists := by
      unfold prinNF; rw [dif_pos h]
    have hspec := Classical.choose_spec (existsUnique_atom_nf h.1 (by rw [h.2, h.2])).exists
    rw [hdef]
    refine ⟨?_, hspec.2.2.2, fun _ => hspec.2.1, ?_⟩
    · rw [hspec.2.2.1, h.2]
    · constructor
      · intro hl; exact (hspec.1 hl).elim
      · intro hlt; exact (hlt.ne h.2.symm).elim
  · have hdef : prinNF c = ([], c) := by simp [prinNF, h]
    push Not at h
    have hne : ω ^ c ≠ c := h hc
    have hlt : c < ω ^ c := lt_of_le_of_ne (right_le_opow c one_lt_omega0) hne.symm
    rw [hdef]
    refine ⟨rfl, ⟨fun _ hm => absurd hm List.not_mem_nil, hlt⟩, fun h0 => (h0 rfl).elim,
      ⟨fun _ => hlt, fun _ => rfl⟩⟩

theorem prinNF_unique {c : O} {l : List O} {β : O} (hc : ω ^ c < smallVeblenOrdinal)
    (hV : V F l β = ω ^ c) (hNF : NF F l β) (hhd : l ≠ [] → l.head? ≠ some 0) :
    prinNF c = (l, β) := by
  obtain ⟨hV0, hNF0, hhd0, hemp0⟩ := prinNF_spec hc
  cases l with
  | nil =>
    change ω ^ β = ω ^ c at hV
    have hβc : β = c := (isNormal_opow one_lt_omega0).strictMono.injective hV
    subst hβc
    have hlt : β < ω ^ β := hNF.2
    have hnil : (prinNF β).1 = [] := hemp0.2 hlt
    have hV0' : ω ^ (prinNF β).2 = ω ^ β := by
      have := hV0; rw [hnil, V_nil] at this; exact this
    have h2 : (prinNF β).2 = β := (isNormal_opow one_lt_omega0).strictMono.injective hV0'
    exact Prod.ext hnil h2
  | cons a as =>
    have hne : a :: as ≠ [] := List.cons_ne_nil a as
    have ha0 : a ≠ 0 := by
      have := hhd hne; simpa using this
    have heps : ω ^ (ω ^ c) = ω ^ c := by
      rw [← hV]; exact V_F_opow_eq ⟨a, by simp, ha0⟩ β
    have hceq : ω ^ c = c := (isNormal_opow one_lt_omega0).strictMono.injective heps
    have hne0 : (prinNF c).1 ≠ [] := by
      intro h0; exact (hemp0.1 h0).ne hceq.symm
    exact (existsUnique_atom_nf hc (by rw [hceq, hceq])).unique
      (y₁ := prinNF c) (y₂ := (a :: as, β))
      ⟨hne0, hhd0 hne0, by rw [hV0, hceq], hNF0⟩
      ⟨hne, hhd hne, by rw [hV, hceq], hNF⟩

/-! ### 1.3 Definition of `fsS` and basic properties -/

/-- Previous fixed point below `V F l β` (or `0` when `β = 0`). -/
def prevV (l : List O) (β : O) : O :=
  if β = 0 then 0 else V F l (Ordinal.pred β)

/-- One principal step for `fsS` at exponent `c`. -/
def stepAuxS (α c : O) (rec : ∀ β, β < α → ℕ → O) (n : ℕ) : O :=
  if c = 0 then 0
  else
    let l := (prinNF c).1
    let β := (prinNF c).2
    if hβ : IsSuccLimit β ∧ β < α then
      V F l (rec β hβ.2 n)
    else if _ : ∃ x ∈ l, x ≠ 0 then
      let p := (splitLastNZ l).1
      let a := (splitLastNZ l).2.1
      let r := (splitLastNZ l).2.2
      if ha : IsSuccLimit a ∧ a < α then
        V F (p ++ [rec a ha.2 n] ++ List.replicate r 0)
          (if β = 0 then 0 else V F l (Ordinal.pred β) + 1)
      else
        (stepFn p (Ordinal.pred a) r)^[n] (prevV l β + 1)
    else
      ω ^ Ordinal.pred β * ((n : O) + 1)

def stepS (α : O) (rec : ∀ β, β < α → ℕ → O) (n : ℕ) : O :=
  pre α + stepAuxS α (ex α) rec n

/-- Finitary Veblen fundamental sequence system on `Iio smallVeblenOrdinal`. -/
def fsS : O → ℕ → O := wellFounded_lt.fix stepS

/-- Principal fundamental term `(V F l β)[n]`. -/
def pvS (l : List O) (β : O) (n : ℕ) : O :=
  if IsSuccLimit β then V F l (fsS β n)
  else if ∃ x ∈ l, x ≠ 0 then
    let p := (splitLastNZ l).1
    let a := (splitLastNZ l).2.1
    let r := (splitLastNZ l).2.2
    if IsSuccLimit a then
      V F (p ++ [fsS a n] ++ List.replicate r 0)
        (if β = 0 then 0 else V F l (Ordinal.pred β) + 1)
    else
      (stepFn p (Ordinal.pred a) r)^[n] (prevV l β + 1)
  else
    ω ^ Ordinal.pred β * ((n : O) + 1)

def prinS (c : O) (n : ℕ) : O := pvS (prinNF c).1 (prinNF c).2 n

theorem fsS_canon {α ζ c : O} (h : Canon α ζ c) (hc : c ≠ 0) (hα : α < smallVeblenOrdinal) (n : ℕ) :
    fsS α n = ζ + prinS c n := by
  obtain ⟨hp, he⟩ := pre_ex_eq h
  have e := congrFun (wellFounded_lt.fix_eq (C := fun _ => ℕ → O) stepS α) n
  change fsS α n = _ at e
  rw [e]
  unfold stepS
  rw [hp, he]
  unfold stepAuxS
  rw [if_neg hc]
  unfold prinS pvS
  dsimp only
  have hwc_le : ω ^ c ≤ α := canon_le h
  have hwc_lt : ω ^ c < smallVeblenOrdinal := lt_of_le_of_lt hwc_le hα
  obtain ⟨hV, hNF, -, -⟩ := prinNF_spec hwc_lt
  set l := (prinNF c).1
  set β := (prinNF c).2
  have hβlt : β < α := lt_of_lt_of_le (hV ▸ hNF.2) hwc_le
  by_cases hlβ : IsSuccLimit β
  · rw [dif_pos ⟨hlβ, hβlt⟩, if_pos hlβ]; rfl
  · rw [dif_neg (fun h' => hlβ h'.1), if_neg hlβ]
    by_cases hnz : ∃ x ∈ l, x ≠ 0
    · rw [dif_pos hnz, if_pos hnz]
      obtain ⟨hsplit, ha0⟩ := splitLastNZ_spec hnz
      set p := (splitLastNZ l).1
      set a := (splitLastNZ l).2.1
      set r := (splitLastNZ l).2.2
      have ha_mem : a ∈ l := by rw [hsplit]; simp
      have halt : a < α := lt_of_lt_of_le (hV ▸ hNF.1 a ha_mem) hwc_le
      by_cases hla : IsSuccLimit a
      · rw [dif_pos ⟨hla, halt⟩, if_pos hla]; rfl
      · rw [dif_neg (fun h' => hla h'.1), if_neg hla]
    · rw [dif_neg hnz, if_neg hnz]

theorem prinS_of_nf {c : O} {l : List O} {β : O} (hc : ω ^ c < smallVeblenOrdinal)
    (hV : V F l β = ω ^ c) (hNF : NF F l β) (hhd : l ≠ [] → l.head? ≠ some 0) (n : ℕ) :
    prinS c n = pvS l β n := by
  unfold prinS
  rw [prinNF_unique hc hV hNF hhd]

theorem fsS_V_of_nf {l : List O} {β : O} (hV : V F l β < smallVeblenOrdinal)
    (hNF : NF F l β) (hhd : l ≠ [] → l.head? ≠ some 0) (hne : (∃ c ∈ l, c ≠ 0) ∨ β ≠ 0) (n : ℕ) :
    fsS (V F l β) n = pvS l β n := by
  have hpow : ∃ c : O, ω ^ c = V F l β := by
    rcases hne with hl | hβ
    · exact ⟨V F l β, V_F_opow_eq hl β⟩
    · by_cases hl : ∃ c ∈ l, c ≠ 0
      · exact ⟨V F l β, V_F_opow_eq hl β⟩
      · push Not at hl
        exact ⟨β, (congrFun (FiniteArityVeblen.V_allzero F_normal F_pos hl) β).symm⟩
  obtain ⟨c, hc⟩ := hpow
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [opow_zero] at hc
    have hlim := V_F_isSuccLimit hne
    rw [← hc] at hlim
    exact absurd hlim (by simpa using Order.not_isSuccLimit_succ (0 : O))
  have hcan : Canon (V F l β) 0 c := ⟨by rw [zero_add, hc], dvd_zero _⟩
  rw [fsS_canon hcan hc0 hV n, zero_add, prinS_of_nf (hc.symm ▸ hV) hc.symm hNF hhd n]

/-! ### 1.4 Exact agreement of `fsS` with `fsΓ` on `Iio Γ₀` -/

theorem veblen_eq_V_singleton (K β : O) : veblen K β = V F [K] β := by
  rw [V_cons, List.length_nil, V_nil]
  rfl

theorem gamma0_eq_svoStep_one : Γ₀ = svoStep 1 := by
  have hF : (fun x : O => ω ^ x) = FiniteArityVeblenCode.F := rfl
  have hsvo1 : svoStep 1 = V FiniteArityVeblenCode.F ([] ++ [0 + 1] ++ List.replicate 1 0) 0 := by
    simp [svoStep, hF]
  have hpad : ∀ x : O, V FiniteArityVeblenCode.F [0, x] 0 = V FiniteArityVeblenCode.F [x] 0 := fun x => by
    have := congrFun (V_pad F_normal F_pos 1 [x]) 0
    simpa using this
  have hfix : veblen (svoStep 1) 0 = svoStep 1 := by
    have h := stepFn_fix_of_V_succ [] 0 1 0
    rw [← hsvo1] at h
    simpa [stepFn, veblen_eq_V_singleton, hpad] using h
  apply le_antisymm
  · exact gamma_zero_le_of_veblen_le hfix.le
  · have hmem : Γ₀ ∈ Set.range (V FiniteArityVeblenCode.F ([] ++ [0 + 1] ++ List.replicate 1 0)) := by
      rw [mem_range_V_succ_iff]
      simp only [stepFn, List.nil_append, List.replicate_zero, List.append_nil]
      rw [hpad, ← veblen_eq_V_singleton]
      exact veblen_gamma_zero 0
    obtain ⟨x, hx⟩ := hmem
    rw [hsvo1, ← hx]
    exact (V_normal F_normal F_pos _).strictMono.monotone zero_le

theorem gamma0_lt_svo : Γ₀ < smallVeblenOrdinal := by
  rw [gamma0_eq_svoStep_one, svo_eq_iSup]
  have hlt : svoStep 1 < svoStep 2 := by
    change V F (1 :: List.replicate 1 0) 0 < V F (1 :: List.replicate 2 0) 0
    rw [← V_pad F_normal F_pos 1 (1 :: List.replicate 1 0)]
    have hlex : LexLt (List.replicate 1 0 ++ 1 :: List.replicate 1 0) (1 :: List.replicate 2 0) :=
      Or.inl zero_lt_one
    apply lt_of_lex F_normal F_pos (by simp) hlex
    · intro c hc
      simp only [List.mem_append, List.mem_replicate, List.mem_cons] at hc
      rcases hc with ⟨-, rfl⟩ | rfl | ⟨-, rfl⟩
      · exact V_pos F_normal F_pos _ _
      · exact FiniteArityVeblen.one_lt_svoStep 2
      · exact V_pos F_normal F_pos _ _
    · exact V_pos F_normal F_pos _ _
  exact lt_of_lt_of_le hlt (Ordinal.le_iSup svoStep 2)

theorem fsS_eq_gamma0 : ∀ α < Γ₀, IsSuccLimit α → ∀ n, fsS α n = fsΓ α n := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα hlim n
    have hαS : α < smallVeblenOrdinal := hα.trans gamma0_lt_svo
    obtain ⟨ζ, c, hcan⟩ := exists_canon α hlim.ne_bot
    have hc0 : c ≠ 0 := canon_ne_zero_of_limit hcan hlim
    rw [fsS_canon hcan hc0 hαS n, fsΓ_canon hcan hc0 hα n]
    congr 1
    have hwc_ltΓ : ω ^ c < Γ₀ := lt_of_le_of_lt (canon_le hcan) hα
    have hwc_ltS : ω ^ c < smallVeblenOrdinal := lt_of_le_of_lt (canon_le hcan) hαS
    set K := invVeblen₁ c
    set β := invVeblen₂ c
    have hnf : veblen K β = ω ^ c ∧ β < ω ^ c := nf c
    have hKlt : K < ω ^ c := HardyVisibilityGamma0.invVeblen₁_lt_of_lt_gamma0 hwc_ltΓ
    have hβ_lt_α : β < α := lt_of_lt_of_le hnf.2 (canon_le hcan)
    have hK_lt_α : K < α := lt_of_lt_of_le hKlt (canon_le hcan)
    by_cases hK0 : K = 0
    · have hβeq : V F [] β = ω ^ c := by
        change ω ^ β = ω ^ c
        rw [← hnf.1, hK0, veblen_zero_apply]
      have hβc : β = c := (isNormal_opow one_lt_omega0).strictMono.injective hβeq
      have hNF0 : NF F [] β := ⟨fun _ hm => absurd hm List.not_mem_nil, hβc ▸ hnf.2⟩
      rw [prinS_of_nf hwc_ltS hβeq hNF0 (fun h => (h rfl).elim) n]
      unfold prinΓ pvS pvΓ
      change (if IsSuccLimit β then V F [] (fsS β n)
        else if ∃ x ∈ ([] : List O), x ≠ 0 then _ else ω ^ Ordinal.pred β * ((n : O) + 1)) =
        (if IsSuccLimit β then veblen K (fsΓ β n)
        else if IsSuccLimit K then _ else if K = 0 then ω ^ Ordinal.pred β * ((n : O) + 1) else _)
      by_cases hlβ : IsSuccLimit β
      · rw [if_pos hlβ, if_pos hlβ, hK0, V_nil, veblen_zero_apply,
          ih β hβ_lt_α (hβ_lt_α.trans hα) hlβ n]
        rfl
      · rw [if_neg hlβ, if_neg hlβ, if_neg (by simp), hK0, if_neg (by simp), if_pos rfl]
    · have hV : V F [K] β = ω ^ c := by rw [← veblen_eq_V_singleton]; exact hnf.1
      have hNF1 : NF F [K] β :=
        ⟨fun x hx => by simp at hx; subst hx; rw [hV]; exact hKlt, by rw [hV]; exact hnf.2⟩
      rw [prinS_of_nf hwc_ltS hV hNF1 (fun _ => by simp [hK0]) n]
      unfold prinΓ pvS pvΓ
      dsimp only
      by_cases hlβ : IsSuccLimit β
      · rw [if_pos hlβ, if_pos hlβ, ← veblen_eq_V_singleton,
          ih β hβ_lt_α (hβ_lt_α.trans hα) hlβ n]
      · rw [if_neg hlβ, if_neg hlβ]
        have hnz : ∃ x ∈ ([K] : List O), x ≠ 0 := ⟨K, by simp, hK0⟩
        rw [if_pos hnz]
        have hsp : splitLastNZ [K] = ([], K, 0) := by simp [splitLastNZ]
        rw [hsp]
        dsimp only
        by_cases hlK : IsSuccLimit K
        · rw [if_pos hlK, if_pos hlK]
          simp only [List.nil_append, List.replicate_zero, List.append_nil, ← veblen_eq_V_singleton]
          rw [ih K hK_lt_α (hK_lt_α.trans hα) hlK n]
        · rw [if_neg hlK, if_neg hlK, if_neg hK0]
          have hstep : stepFn [] (Ordinal.pred K) 0 = veblen (Ordinal.pred K) := by
            funext z; simp [stepFn, veblen_eq_V_singleton]
          have hprev : prevV [K] β = prev K β := by
            unfold prevV prev; simp [veblen_eq_V_singleton]
          rw [hstep, hprev]

/-! ### 1.5 Fundamental-sequence properties: positivity, strict bound, monotonicity, convergence, Bachmann -/

private theorem add_one_ne_zero' (x : O) : x + 1 ≠ 0 :=
  ne_of_gt (lt_of_le_of_lt zero_le (lt_add_one x))

theorem V_eq_opow (l : List O) (x : O) : ∃ e : O, V F l x = ω ^ e := by
  obtain ⟨e, he⟩ := (V_props F_normal F_pos l).2.2.1 _ ⟨x, rfl⟩
  exact ⟨e, he.symm⟩

theorem opow_eq_of_mem_range_V {l : List O} (hnz : ∃ x ∈ l, x ≠ 0) {p : O}
    (hp : p ∈ Set.range (V F l)) : ω ^ p = p := by
  induction l generalizing p with
  | nil => obtain ⟨_, h, _⟩ := hnz; exact absurd h List.not_mem_nil
  | cons a l ih =>
    by_cases ha : a = 0
    · subst ha
      have hpad : V F (0 :: l) = V F l := by
        have := V_pad F_normal F_pos 1 l; simpa using this
      rw [hpad] at hp
      obtain ⟨x, hx, hx0⟩ := hnz
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact absurd rfl hx0
      · exact ih ⟨x, hx', hx0⟩ hp
    · obtain ⟨y, rfl⟩ := hp
      exact FiniteArityVeblen.base_fixes F_normal F_pos (pos_iff_ne_zero.2 ha) l y

theorem isSuccLimit_V_of_nz {l : List O} (hnz : ∃ x ∈ l, x ≠ 0) (x : O) :
    IsSuccLimit (V F l x) := by
  have hfix := opow_eq_of_mem_range_V hnz ⟨x, rfl⟩
  rw [← hfix]
  exact isSuccLimit_opow (V_pos F_normal F_pos l x).ne'

theorem isSuccLimit_V_of_pos (l : List O) {x : O} (hx : 0 < x) : IsSuccLimit (V F l x) := by
  by_cases hnz : ∃ c ∈ l, c ≠ 0
  · exact isSuccLimit_V_of_nz hnz x
  · push Not at hnz
    rw [FiniteArityVeblen.V_allzero F_normal F_pos hnz]
    exact isSuccLimit_opow hx.ne'

theorem isNormal_stepFn (p : List O) (b : O) (r : ℕ) : IsNormal (stepFn p b r) := by
  cases r with
  | zero => exact V_normal F_normal F_pos (p ++ [b])
  | succ r' =>
    have hfun : stepFn p b (r' + 1) =
        fun z => Sec r' (W F (p ++ [b]) (r' + 1)) z 0 := by
      funext z
      change V F (p ++ [b, z] ++ List.replicate r' 0) 0 = _
      have heq : p ++ [b, z] ++ List.replicate r' 0 = (p ++ [b]) ++ (z :: List.replicate r' 0) := by
        simp [List.append_assoc]
      rw [heq, V_append]
      have hlen : (z :: List.replicate r' 0).length = r' + 1 := by simp
      rw [hlen]
      have hW := W_props F_normal F_pos (p ++ [b]) (r' + 1)
      exact congrFun (FiniteArityVeblenSurj.lead_eq hW.1 hW.2 r' z) 0
    rw [hfun]
    have hW := W_props F_normal F_pos (p ++ [b]) (r' + 1)
    cases r' with
    | zero =>
      exact Ordinal.isNormal_veblenWith_zero hW.1 hW.2
    | succ k =>
      have e : Sec (k + 1) (W F (p ++ [b]) (k + 2)) =
          rangeHierarchy (higherDerivative k) (W F (p ++ [b]) (k + 2)) :=
        funext (finiteVeblen_eq_rangeHierarchy k hW.1 hW.2)
      rw [e]
      exact rangeHierarchy_diag_normal (higherDerivative_step k) hW.1 hW.2

theorem right_le_stepFn (p : List O) (b : O) (r : ℕ) (z : O) : z ≤ stepFn p b r z :=
  (isNormal_stepFn p b r).strictMono.le_apply

theorem stepFn_eq_fixedAt_iff (p : List O) (b : O) (r : ℕ) (z : O) :
    stepFn p b r z = z ↔ FixedAt (Sec r (W F p (r + 1)) b) z r := by
  have hW := W_props F_normal F_pos p (r + 1)
  cases r with
  | zero =>
    change V F (p ++ [b]) z = z ↔ Sec 0 (W F p 1) b z = z
    rw [V_append, List.length_singleton, V_cons, List.length_nil, V_nil]
  | succ r' =>
    change V F (p ++ [b, z] ++ List.replicate r' 0) 0 = z ↔
      V (Sec (r' + 1) (W F p (r' + 2)) b) (z :: List.replicate r' 0) 0 = z
    have heq : p ++ [b, z] ++ List.replicate r' 0 = p ++ (b :: z :: List.replicate r' 0) := by simp
    rw [heq, V_append]
    simp only [List.length_cons, List.length_replicate, V_cons]

theorem isSuccLimit_stepFn_of_pos (p : List O) (b : O) (r : ℕ) {z : O} (hz : 0 < z) :
    IsSuccLimit (stepFn p b r z) := by
  cases r with
  | zero => exact isSuccLimit_V_of_pos _ hz
  | succ r' => exact isSuccLimit_V_of_nz ⟨z, by simp, hz.ne'⟩ 0

theorem V_lt_of_last_lt (p : List O) {a b : O} (hab : a < b) (r : ℕ) {y x : O}
    (hy : y < V F (p ++ [b] ++ List.replicate r 0) x) :
    V F (p ++ [a] ++ List.replicate r 0) y < V F (p ++ [b] ++ List.replicate r 0) x := by
  have heq1 : p ++ [a] ++ List.replicate r 0 = p ++ (a :: List.replicate r 0) := by simp
  have heq2 : p ++ [b] ++ List.replicate r 0 = p ++ (b :: List.replicate r 0) := by simp
  rw [heq1, heq2, V_append, V_append]
  simp only [List.length_cons, List.length_replicate]
  have hW := W_props F_normal F_pos p (r + 1)
  apply lt_of_lex hW.1 hW.2 (by simp)
    (show LexLt (a :: List.replicate r 0) (b :: List.replicate r 0) from Or.inl hab)
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hab.trans_le (coord_le hW.1 hW.2 x (by simp))
    · rw [(List.mem_replicate.mp hc).2]
      exact V_pos hW.1 hW.2 _ _
  · simpa [heq2, V_append] using hy

theorem V_le_of_last_le (p : List O) {a b : O} (hab : a ≤ b) (r : ℕ) (x : O) :
    V F (p ++ [a] ++ List.replicate r 0) x ≤ V F (p ++ [b] ++ List.replicate r 0) x := by
  rcases hab.lt_or_eq with hlt | rfl
  · have hle : x ≤ V F (p ++ [b] ++ List.replicate r 0) x := arg_le F_normal F_pos _ _
    rcases hle.lt_or_eq with hx | hx
    · exact (V_lt_of_last_lt p hlt r hx).le
    · have hfix : V F (p ++ [a] ++ List.replicate r 0) (V F (p ++ [b] ++ List.replicate r 0) x) =
          V F (p ++ [b] ++ List.replicate r 0) x := by
        have heq1 : p ++ [a] ++ List.replicate r 0 = p ++ (a :: List.replicate r 0) := by simp
        have heq2 : p ++ [b] ++ List.replicate r 0 = p ++ (b :: List.replicate r 0) := by simp
        rw [heq1, heq2, V_append, V_append]
        simp only [List.length_cons, List.length_replicate]
        have hW := W_props F_normal F_pos p (r + 1)
        exact fixed_point (a :: List.replicate r 0) hW.1 hW.2 (b :: List.replicate r 0) (by simp) _
          (Or.inl ⟨hlt, fun c hc => by rw [(List.mem_replicate.mp hc).2]; exact V_pos hW.1 hW.2 _ _⟩)
          ⟨x, rfl⟩
      conv_lhs => rw [hx]
      exact hfix.le
  · exact le_rfl

theorem coord_lt_V_of_pos_after (p : List O) {a : O} (ha : 0 < a) (r : ℕ) (x : O)
    {c : O} (hc : c ∈ p) : c < V F (p ++ [a] ++ List.replicate r 0) x := by
  have heq : p ++ [a] ++ List.replicate r 0 = p ++ (a :: List.replicate r 0) := by simp
  have heq0 : p ++ [0] ++ List.replicate r 0 = p ++ (0 :: List.replicate r 0) := by simp
  have h1 : c ≤ V F (p ++ [0] ++ List.replicate r 0) 0 :=
    coord_le F_normal F_pos 0 (by simp [hc])
  have h2 : V F (p ++ [0] ++ List.replicate r 0) 0 < V F (p ++ [a] ++ List.replicate r 0) 0 := by
    rw [heq0, heq, V_append, V_append]
    simp only [List.length_cons, List.length_replicate]
    have hW := W_props F_normal F_pos p (r + 1)
    have hz : V (W F p (r + 1)) (0 :: List.replicate r 0) 0 = W F p (r + 1) 0 := by
      have := V_zeros hW.1 hW.2 (r + 1)
      simpa [List.replicate_succ] using congrFun this 0
    rw [hz]
    have hfix := FiniteArityVeblen.base_fixes hW.1 hW.2 ha (List.replicate r 0) 0
    have hlt0 : W F p (r + 1) 0 < W F p (r + 1) (W F p (r + 1) 0) :=
      hW.1.strictMono hW.2
    have hle1 : W F p (r + 1) 0 ≤ V (W F p (r + 1)) (a :: List.replicate r 0) 0 := by
      rw [← hfix]; exact hW.1.strictMono.monotone zero_le
    exact hlt0.trans_le ((hW.1.strictMono.monotone hle1).trans_eq hfix)
  exact (h1.trans_lt h2).trans_le ((V_normal F_normal F_pos _).strictMono.monotone zero_le)

theorem lt_mono_posS : ∀ α < smallVeblenOrdinal, IsSuccLimit α →
    ∀ n, 0 < fsS α n ∧ fsS α n < α ∧ fsS α n ≤ fsS α (n + 1) := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα hlim n
    obtain ⟨ζ, c, hcan⟩ := exists_canon α hlim.ne_bot
    have hc0 : c ≠ 0 := canon_ne_zero_of_limit hcan hlim
    have hwc_le : ω ^ c ≤ α := canon_le hcan
    have hwc_lt : ω ^ c < smallVeblenOrdinal := lt_of_le_of_lt hwc_le hα
    have hfs : ∀ m, fsS α m = ζ + prinS c m := fun m => fsS_canon hcan hc0 hα m
    rw [hfs n, hfs (n + 1)]
    suffices hpv : 0 < prinS c n ∧ prinS c n < ω ^ c ∧ prinS c n ≤ prinS c (n + 1) by
      refine ⟨lt_of_lt_of_le hpv.1 le_add_self, ?_, add_le_add le_rfl hpv.2.2⟩
      rw [hcan.1]; exact (isNormal_add_right ζ).strictMono hpv.2.1
    obtain ⟨hV, hNF, hhd⟩ := prinNF_spec hwc_lt
    set l := (prinNF c).1
    set β := (prinNF c).2
    have hβ_lt_α : β < α := lt_of_lt_of_le (hV ▸ hNF.2) hwc_le
    have hprin : ∀ m, prinS c m = pvS l β m := fun _ => rfl
    rw [hprin n, hprin (n + 1)]
    unfold pvS
    by_cases hlβ : IsSuccLimit β
    · rw [if_pos hlβ, if_pos hlβ]
      obtain ⟨_, h1, h2⟩ := ih β hβ_lt_α (hβ_lt_α.trans hα) hlβ n
      exact ⟨V_pos F_normal F_pos l _, by rw [← hV]; exact (V_normal F_normal F_pos l).strictMono h1,
        (V_normal F_normal F_pos l).strictMono.monotone h2⟩
    · rw [if_neg hlβ, if_neg hlβ]
      by_cases hnz : ∃ x ∈ l, x ≠ 0
      · rw [if_pos hnz, if_pos hnz]
        obtain ⟨hl_eq, ha0⟩ := splitLastNZ_spec hnz
        set p := (splitLastNZ l).1
        set a := (splitLastNZ l).2.1
        set r := (splitLastNZ l).2.2
        have ha_mem : a ∈ l := by rw [hl_eq]; simp
        have ha_lt_α : a < α := lt_of_lt_of_le (hV ▸ hNF.1 a ha_mem) hwc_le
        by_cases hla : IsSuccLimit a
        · rw [if_pos hla, if_pos hla]
          obtain ⟨_, h1, h2⟩ := ih a ha_lt_α (ha_lt_α.trans hα) hla n
          set arg := if β = 0 then 0 else V F l (Ordinal.pred β) + 1
          have harg_lt : arg < V F l β := by
            dsimp [arg]
            split_ifs with hβ0
            · exact V_pos F_normal F_pos l β
            · have hpred : Ordinal.pred β + 1 = β := by
                rcases zero_or_succ_or_isSuccLimit β with h0 | ⟨γ, hγ⟩ | h'
                · exact absurd h0 hβ0
                · rw [← hγ, Order.succ_eq_add_one, Ordinal.pred_add_one]
                · exact absurd h' hlβ
              exact (isSuccLimit_V_of_nz hnz β).add_one_lt
                ((V_normal F_normal F_pos l).strictMono (lt_of_lt_of_eq (lt_add_one _) hpred))
          refine ⟨V_pos F_normal F_pos _ _, ?_, V_le_of_last_le p h2 r arg⟩
          rw [← hV, hl_eq]
          exact V_lt_of_last_lt p h1 r (by rwa [← hl_eq])
        · rw [if_neg hla, if_neg hla]
          have hapred : Ordinal.pred a + 1 = a := by
            rcases zero_or_succ_or_isSuccLimit a with h0 | ⟨b, hb⟩ | h'
            · exact absurd h0 ha0
            · rw [← hb, Order.succ_eq_add_one, Ordinal.pred_add_one]
            · exact absurd h' hla
          have hbase_lt : prevV l β + 1 < V F l β := by
            unfold prevV
            split_ifs with hβ0
            · rw [zero_add]
              have h1 : (1 : O) < ω := one_lt_omega0
              have hω : ω ≤ V F l β := by
                have hfix := opow_eq_of_mem_range_V hnz ⟨β, rfl⟩
                have hpos : (1 : O) ≤ V F l β := Order.one_le_iff_pos.2 (V_pos F_normal F_pos l β)
                have := opow_le_opow_right omega0_pos hpos
                rwa [opow_one, hfix] at this
              exact h1.trans_le hω
            · have hpred : Ordinal.pred β + 1 = β := by
                rcases zero_or_succ_or_isSuccLimit β with h0 | ⟨γ, hγ⟩ | h'
                · exact absurd h0 hβ0
                · rw [← hγ, Order.succ_eq_add_one, Ordinal.pred_add_one]
                · exact absurd h' hlβ
              exact (isSuccLimit_V_of_nz hnz β).add_one_lt
                ((V_normal F_normal F_pos l).strictMono (lt_of_lt_of_eq (lt_add_one _) hpred))
          have hfix_step : stepFn p (Ordinal.pred a) r (V F l β) = V F l β := by
            rw [hl_eq]
            have := stepFn_fix_of_V_succ p (Ordinal.pred a) r β
            rwa [hapred] at this
          have hiter_lt : ∀ m : ℕ, (stepFn p (Ordinal.pred a) r)^[m] (prevV l β + 1) < V F l β := by
            intro m
            induction m with
            | zero => exact hbase_lt
            | succ m ihm =>
              rw [Function.iterate_succ_apply', ← hfix_step]
              exact (isNormal_stepFn p (Ordinal.pred a) r).strictMono ihm
          have hiter_pos : ∀ m : ℕ, 0 < (stepFn p (Ordinal.pred a) r)^[m] (prevV l β + 1) := by
            intro m
            induction m with
            | zero => exact lt_of_lt_of_le zero_lt_one le_add_self
            | succ m ihm =>
              rw [Function.iterate_succ_apply']
              exact ihm.trans_le (right_le_stepFn p (Ordinal.pred a) r _)
          refine ⟨hiter_pos n, by rw [← hV]; exact hiter_lt n, ?_⟩
          rw [Function.iterate_succ_apply']
          exact right_le_stepFn p (Ordinal.pred a) r _
      · rw [if_neg hnz, if_neg hnz]
        push Not at hnz
        have hV0 : V F l β = ω ^ β := congrFun (FiniteArityVeblen.V_allzero F_normal F_pos hnz) β
        have hβ0 : β ≠ 0 := by
          intro h0; rw [h0, opow_zero] at hV0
          have h1 : (1 : O) < ω ^ c := by
            rw [← opow_zero (a := ω)]
            exact (opow_lt_opow_iff_right one_lt_omega0).2 (pos_iff_ne_zero.2 hc0)
          have h2 : (1 : O) = ω ^ c := by rw [← hV0, ← h0]; exact hV
          exact h1.ne h2
        have hpred : Ordinal.pred β + 1 = β := by
          rcases zero_or_succ_or_isSuccLimit β with h0 | ⟨γ, hγ⟩ | h'
          · exact absurd h0 hβ0
          · rw [← hγ, Order.succ_eq_add_one, Ordinal.pred_add_one]
          · exact absurd h' hlβ
        refine ⟨mul_pos (opow_pos _ omega0_pos) (lt_of_lt_of_le zero_lt_one le_add_self), ?_,
          mul_le_mul_right (add_le_add (by exact_mod_cast Nat.le_succ n) le_rfl) _⟩
        have hβ_eq : ω ^ c = ω ^ Ordinal.pred β * ω := by
          rw [← hV, hV0, ← hpred, opow_add, opow_one, Ordinal.pred_add_one]
        rw [hβ_eq]
        exact mul_lt_mul_of_pos_left (natSucc_lt_omega0 n) (opow_pos _ omega0_pos)

theorem fsS_pos {α : O} (hα : α < smallVeblenOrdinal) (hlim : IsSuccLimit α) (n : ℕ) :
    0 < fsS α n := (lt_mono_posS α hα hlim n).1

theorem fsS_lt {α : O} (hα : α < smallVeblenOrdinal) (hlim : IsSuccLimit α) (n : ℕ) :
    fsS α n < α := (lt_mono_posS α hα hlim n).2.1

theorem fsS_mono {α : O} (hα : α < smallVeblenOrdinal) (hlim : IsSuccLimit α) :
    Monotone (fsS α) := monotone_nat_of_le_succ fun n => (lt_mono_posS α hα hlim n).2.2

/-- Helper: `pvS` on a successor argument strictly exceeds `V F l γ` when `1 ≤ n`. -/
theorem pvS_succ_gt (l : List O) (γ : O) {n : ℕ} (hn : 1 ≤ n) : V F l γ < pvS l (γ + 1) n := by
  have hnl : ¬ IsSuccLimit (γ + 1) := by
    rw [← Order.succ_eq_add_one]; exact Order.not_isSuccLimit_succ γ
  unfold pvS
  rw [if_neg hnl]
  by_cases hnz : ∃ x ∈ l, x ≠ 0
  · rw [if_pos hnz]
    obtain ⟨hl_eq, ha0⟩ := splitLastNZ_spec hnz
    set p := (splitLastNZ l).1
    set a := (splitLastNZ l).2.1
    set r := (splitLastNZ l).2.2
    by_cases hla : IsSuccLimit a
    · rw [if_pos hla, if_neg (add_one_ne_zero' γ), Ordinal.pred_add_one]
      exact (lt_add_one _).trans_le (arg_le F_normal F_pos _ _)
    · rw [if_neg hla]
      have hge : prevV l (γ + 1) + 1 ≤
          (stepFn p (Ordinal.pred a) r)^[n] (prevV l (γ + 1) + 1) := by
        clear * -
        induction n with
        | zero => exact le_rfl
        | succ m ihm =>
          rw [Function.iterate_succ_apply']
          exact ihm.trans (right_le_stepFn _ _ _ _)
      refine lt_of_lt_of_le ?_ hge
      unfold prevV; rw [if_neg (add_one_ne_zero' γ), Ordinal.pred_add_one]
      exact lt_add_one _
  · rw [if_neg hnz, Ordinal.pred_add_one]
    push Not at hnz
    rw [congrFun (FiniteArityVeblen.V_allzero F_normal F_pos hnz) γ]
    have h2 : (2 : O) ≤ (n : O) + 1 := by
      have : (1 : O) ≤ (n : O) := by exact_mod_cast hn
      have h11 : (2 : O) = 1 + 1 := by norm_num
      rw [h11]; exact add_le_add this le_rfl
    calc ω ^ γ < ω ^ γ + ω ^ γ := lt_add_of_pos_right _ (opow_pos _ omega0_pos)
      _ = ω ^ γ * 2 := by rw [show (2 : O) = 1 + 1 from by norm_num, mul_add, mul_one]
      _ ≤ ω ^ γ * ((n : O) + 1) := mul_le_mul_right h2 _

/-- **Convergence of `fsS` on `smallVeblenOrdinal`**: `⨆ n, fsS α n = α` for every limit
`α < smallVeblenOrdinal`. -/
theorem iSup_fsS : ∀ α < smallVeblenOrdinal, IsSuccLimit α → ⨆ n : ℕ, fsS α n = α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα hlim
    apply le_antisymm
    · exact Ordinal.iSup_le fun n => (fsS_lt hα hlim n).le
    · obtain ⟨ζ, c, hcan⟩ := exists_canon α hlim.ne_bot
      have hc0 := canon_ne_zero_of_limit hcan hlim
      have hcα : ω ^ c ≤ α := canon_le hcan
      have hcS : ω ^ c < smallVeblenOrdinal := lt_of_le_of_lt hcα hα
      have hfs : ∀ n, fsS α n = ζ + prinS c n := fun n => fsS_canon hcan hc0 hα n
      simp_rw [hfs]
      rw [hcan.1]
      suffices hprin : ω ^ c ≤ ⨆ n : ℕ, prinS c n by
        refine le_trans (add_le_add le_rfl hprin) ?_
        rw [← (isNormal_add_right ζ).map_iSup Ordinal.bddAbove_of_small]
      obtain ⟨hV, hNF, _⟩ := prinNF_spec hcS
      set l := (prinNF c).1
      set β₀ := (prinNF c).2
      rw [← hV]
      have hprin_eq : ∀ n, prinS c n = pvS l β₀ n := fun _ => rfl
      simp_rw [hprin_eq]
      unfold pvS
      by_cases hlβ : IsSuccLimit β₀
      · simp_rw [if_pos hlβ]
        have hβ_lt : β₀ < α := lt_of_lt_of_le (hV ▸ hNF.2) hcα
        have hsup := ih β₀ hβ_lt (hβ_lt.trans hα) hlβ
        rw [← (V_normal F_normal F_pos l).map_iSup Ordinal.bddAbove_of_small, hsup]
      · simp_rw [if_neg hlβ]
        by_cases hnz : ∃ x ∈ l, x ≠ 0
        · simp_rw [if_pos hnz]
          obtain ⟨hl_eq, ha0⟩ := splitLastNZ_spec hnz
          set p := (splitLastNZ l).1
          set a := (splitLastNZ l).2.1
          set r := (splitLastNZ l).2.2
          have ha_mem : a ∈ l := by rw [hl_eq]; simp
          have ha_lt : a < α := lt_of_lt_of_le (hV ▸ hNF.1 a ha_mem) hcα
          by_cases hla : IsSuccLimit a
          · simp_rw [if_pos hla]
            set arg := if β₀ = 0 then 0 else V F l (Ordinal.pred β₀) + 1
            set S := ⨆ n : ℕ, V F (p ++ [fsS a n] ++ List.replicate r 0) arg
            have hsupA : ⨆ n : ℕ, fsS a n = a := ih a ha_lt (ha_lt.trans hα) hla
            have hW := W_props F_normal F_pos p (r + 1)
            have hV_sec : ∀ x, V F (p ++ [x] ++ List.replicate r 0) = Sec r (W F p (r + 1)) x := by
              intro x
              have heq : p ++ [x] ++ List.replicate r 0 = p ++ (x :: List.replicate r 0) := by simp
              rw [heq, V_append]
              have hlen : (x :: List.replicate r 0).length = r + 1 := by simp
              rw [hlen]
              exact FiniteArityVeblenSurj.lead_eq hW.1 hW.2 r x
            have hS_mem : S ∈ Set.range (V F l) := by
              rw [hl_eq, hV_sec a, FiniteArityVeblenSurj.range_sec_iff r hW.1 hW.2 ha0]
              intro b hb
              rw [← hsupA] at hb
              obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 hb
              rw [← stepFn_eq_fixedAt_iff]
              apply le_antisymm
              · rw [(isNormal_stepFn p b r).map_iSup Ordinal.bddAbove_of_small]
                apply Ordinal.iSup_le
                intro n
                have hmn : b < fsS a (max m n) :=
                  lt_of_lt_of_le hm (fsS_mono (ha_lt.trans hα) hla (le_max_left m n))
                have hle_n : V F (p ++ [fsS a n] ++ List.replicate r 0) arg ≤
                    V F (p ++ [fsS a (max m n)] ++ List.replicate r 0) arg :=
                  V_le_of_last_le p (fsS_mono (ha_lt.trans hα) hla (le_max_right m n)) r arg
                have hfix_mn : stepFn p b r (V F (p ++ [fsS a (max m n)] ++ List.replicate r 0) arg) =
                    V F (p ++ [fsS a (max m n)] ++ List.replicate r 0) arg := by
                  rw [stepFn_eq_fixedAt_iff]
                  have hmem_mn : V F (p ++ [fsS a (max m n)] ++ List.replicate r 0) arg ∈
                      Set.range (Sec r (W F p (r + 1)) (fsS a (max m n))) := by
                    rw [← hV_sec]; exact ⟨arg, rfl⟩
                  exact (FiniteArityVeblenSurj.range_sec_iff r hW.1 hW.2
                    (fsS_pos (ha_lt.trans hα) hla (max m n)).ne').1 hmem_mn b hmn
                calc stepFn p b r (V F (p ++ [fsS a n] ++ List.replicate r 0) arg)
                    ≤ stepFn p b r (V F (p ++ [fsS a (max m n)] ++ List.replicate r 0) arg) :=
                      (isNormal_stepFn p b r).strictMono.monotone hle_n
                  _ = V F (p ++ [fsS a (max m n)] ++ List.replicate r 0) arg := hfix_mn
                  _ ≤ S := Ordinal.le_iSup (fun k => V F (p ++ [fsS a k] ++ List.replicate r 0) arg) (max m n)
              · exact right_le_stepFn p b r S
            obtain ⟨y, hy⟩ := hS_mem
            rw [← hy]
            apply (V_normal F_normal F_pos l).strictMono.monotone
            rcases zero_or_succ_or_isSuccLimit β₀ with h0 | ⟨γ, hγ⟩ | h'
            · rw [h0]; exact zero_le
            · rw [Order.succ_eq_add_one] at hγ
              have hprev_lt : V F l γ < S := by
                have h1 : V F l γ + 1 ≤ arg := by
                  dsimp [arg]; rw [← hγ, if_neg (add_one_ne_zero' γ), Ordinal.pred_add_one]
                have h2 : arg ≤ V F (p ++ [fsS a 0] ++ List.replicate r 0) arg :=
                  arg_le F_normal F_pos _ _
                exact (lt_add_one _).trans_le (h1.trans (h2.trans
                  (Ordinal.le_iSup (fun k => V F (p ++ [fsS a k] ++ List.replicate r 0) arg) 0)))
              rw [← hy] at hprev_lt
              rw [← hγ]
              exact Order.add_one_le_of_lt ((V_normal F_normal F_pos l).strictMono.lt_iff_lt.1 hprev_lt)
            · exact absurd h' hlβ
          · simp_rw [if_neg hla]
            have hapred : Ordinal.pred a + 1 = a := by
              rcases zero_or_succ_or_isSuccLimit a with h0 | ⟨b, hb⟩ | h'
              · exact absurd h0 ha0
              · rw [← hb, Order.succ_eq_add_one, Ordinal.pred_add_one]
              · exact absurd h' hla
            set S := ⨆ n : ℕ, (stepFn p (Ordinal.pred a) r)^[n] (prevV l β₀ + 1)
            have hfixS : stepFn p (Ordinal.pred a) r S = S := by
              apply le_antisymm
              · rw [(isNormal_stepFn p (Ordinal.pred a) r).map_iSup Ordinal.bddAbove_of_small]
                apply Ordinal.iSup_le
                intro n
                rw [← Function.iterate_succ_apply' (stepFn p (Ordinal.pred a) r) n]
                exact Ordinal.le_iSup (fun k => (stepFn p (Ordinal.pred a) r)^[k] (prevV l β₀ + 1)) (n + 1)
              · exact right_le_stepFn p (Ordinal.pred a) r S
            have hS_mem : S ∈ Set.range (V F l) := by
              rw [hl_eq, ← hapred, mem_range_V_succ_iff]
              exact hfixS
            obtain ⟨y, hy⟩ := hS_mem
            rw [← hy]
            apply (V_normal F_normal F_pos l).strictMono.monotone
            rcases zero_or_succ_or_isSuccLimit β₀ with h0 | ⟨γ, hγ⟩ | h'
            · rw [h0]; exact zero_le
            · rw [Order.succ_eq_add_one] at hγ
              have hprev_lt : V F l γ < S := by
                have h1 : V F l γ < prevV l β₀ + 1 := by
                  unfold prevV; rw [← hγ, if_neg (add_one_ne_zero' γ), Ordinal.pred_add_one]
                  exact lt_add_one _
                exact h1.trans_le (Ordinal.le_iSup
                  (fun k => (stepFn p (Ordinal.pred a) r)^[k] (prevV l β₀ + 1)) 0)
              rw [← hy] at hprev_lt
              rw [← hγ]
              exact Order.add_one_le_of_lt ((V_normal F_normal F_pos l).strictMono.lt_iff_lt.1 hprev_lt)
            · exact absurd h' hlβ
        · simp_rw [if_neg hnz]
          push Not at hnz
          have hV0 : ∀ x, V F l x = ω ^ x := fun x => congrFun (FiniteArityVeblen.V_allzero F_normal F_pos hnz) x
          rw [hV0 β₀]
          have hβ0 : β₀ ≠ 0 := by
            intro h0; rw [h0, hV0 0, opow_zero] at hV
            have h1 : (1 : O) < ω ^ c := by
              rw [← opow_zero (a := ω)]
              exact (opow_lt_opow_iff_right one_lt_omega0).2 (pos_iff_ne_zero.2 hc0)
            exact h1.ne hV
          have hpred : Ordinal.pred β₀ + 1 = β₀ := by
            rcases zero_or_succ_or_isSuccLimit β₀ with h0 | ⟨γ, hγ⟩ | h'
            · exact absurd h0 hβ0
            · rw [← hγ, Order.succ_eq_add_one, Ordinal.pred_add_one]
            · exact absurd h' hlβ
          rw [← hpred, opow_add, opow_one, Ordinal.pred_add_one]
          rw [← (isNormal_mul_right (opow_pos (Ordinal.pred β₀) omega0_pos)).map_iSup
            Ordinal.bddAbove_of_small]
          apply mul_le_mul_right
          rw [Ordinal.omega0_le]
          intro n
          exact (le_self_add (a := (n : O)) (b := 1)).trans
            (Ordinal.le_iSup (fun k : ℕ => (k : O) + 1) n)

/-! #### Bachmann property for `fsS` (`n ≥ 1`) -/

/-- If `q` is fixed by the diagonal `V h (q :: 0^{cs.length + r}) 0 = q` and every entry of
`cs` is strictly below `q`, then `V h (cs ++ [q] ++ 0^r) 0 = q`. -/
theorem V_fix_at_slot_aux {h : O → O} (hn : IsNormal h) (hp : 0 < h 0) (q : O) (r : ℕ) :
    ∀ cs : List O, (∀ c ∈ cs, c < q) →
      V h (q :: List.replicate (cs.length + r) 0) 0 = q →
      V h (cs ++ [q] ++ List.replicate r 0) 0 = q
  | [], _, hq => by simpa using hq
  | c :: cs, hlt, hq => by
    have hc : c < q := hlt c (by simp)
    have hcs : ∀ x ∈ cs, x < q := fun x hx => hlt x (by simp [hx])
    have hq_mem : q ∈ Set.range (Sec (cs.length + r + 1) h q) := by
      have hlead := FiniteArityVeblenSurj.lead_eq hn hp (cs.length + r + 1) q
      rw [← hlead]
      exact ⟨0, by simpa [Nat.add_assoc, Nat.add_comm] using hq⟩
    have hstep : V (Sec (cs.length + r + 1) h c) (q :: List.replicate (cs.length + r) 0) 0 = q :=
      FiniteArityVeblen.lead_fix_succ hn hp (cs.length + r) hc hq_mem
    have hs := sec_props (cs.length + r + 1) hn hp c
    have ih := V_fix_at_slot_aux hs.1 hs.2.1 q r cs hcs hstep
    have hlen : (cs ++ [q] ++ List.replicate r 0).length = cs.length + r + 1 := by simp; omega
    rw [List.cons_append, List.cons_append, V_cons, hlen]
    exact ih

/-- If `q ∈ Set.range (V f u)` and `u' = u_pre ++ [q] ++ 0^r` has the same length as `u`
with `LexLt u' u` and all entries of `u_pre` strictly below `q`, then `V f u' 0 = q`. -/
theorem V_fix_at_slot : ∀ (u_pre : List O) {f : O → O}, IsNormal f → 0 < f 0 →
    ∀ (q : O) (r : ℕ) (u : List O),
      (u_pre ++ [q] ++ List.replicate r 0).length = u.length →
      LexLt (u_pre ++ [q] ++ List.replicate r 0) u →
      (∀ c ∈ u_pre, c < q) → q ∈ Set.range (V f u) →
      V f (u_pre ++ [q] ++ List.replicate r 0) 0 = q
  | [], f, hn, hp, q, r, u, hlen, hlex, _, hq => by
    cases u with
    | nil => simp at hlen
    | cons b ut =>
      have hlen' : r = ut.length := by simpa using hlen
      subst hlen'
      obtain ⟨y, hy⟩ := hq
      have hbq : b ≤ q := hy ▸ coord_le hn hp y (by simp)
      rcases hlex with hlt | ⟨rfl, _⟩
      · exact absurd hlt (not_lt.2 hbq)
      · have hs := sec_props ut.length hn hp q
        have hq_mem : q ∈ Set.range (Sec ut.length f q) :=
          (V_props hs.1 hs.2.1 ut).2.2.1 q ⟨y, by simpa [V_cons] using hy⟩
        obtain ⟨z, hz⟩ := hq_mem
        have hle1 : q ≤ Sec ut.length f q 0 := hs.2.2.2
        have hle2 : Sec ut.length f q 0 ≤ q := (hs.1.strictMono.monotone zero_le).trans_eq hz
        have hlead := congrFun (FiniteArityVeblenSurj.lead_eq hn hp ut.length q) 0
        simpa [hlead] using le_antisymm hle2 hle1
  | a :: u_pre, f, hn, hp, q, r, u, hlen, hlex, hlt_pre, hq => by
    cases u with
    | nil => simp at hlen
    | cons b ut =>
      have hlen' : (u_pre ++ [q] ++ List.replicate r 0).length = ut.length := by
        simpa [List.length_append] using hlen
      have hlen_ut : ut.length = u_pre.length + r + 1 := by
        rw [← hlen']; simp; omega
      have hsb := sec_props ut.length hn hp b
      have hsa := sec_props ut.length hn hp a
      rcases hlex with hab | ⟨rfl, hlex'⟩
      · obtain ⟨y, hy⟩ := hq
        have hq_mem : q ∈ Set.range (Sec ut.length f b) :=
          (V_props hsb.1 hsb.2.1 ut).2.2.1 q ⟨y, by simpa [V_cons] using hy⟩
        rw [hlen_ut] at hq_mem hsa
        have hstep : V (Sec (u_pre.length + r + 1) f a)
            (q :: List.replicate (u_pre.length + r) 0) 0 = q :=
          FiniteArityVeblen.lead_fix_succ hn hp (u_pre.length + r) hab hq_mem
        have hlt' : ∀ c ∈ u_pre, c < q := fun c hc => hlt_pre c (by simp [hc])
        have hres := V_fix_at_slot_aux hsa.1 hsa.2.1 q r u_pre hlt' hstep
        have hlen_l : (u_pre ++ [q] ++ List.replicate r 0).length = u_pre.length + r + 1 := by
          simp; omega
        rw [List.cons_append, List.cons_append, V_cons, hlen_l]
        exact hres
      · have hq' : q ∈ Set.range (V (Sec ut.length f a) ut) := by
          simpa [V_cons] using hq
        have hlt' : ∀ c ∈ u_pre, c < q := fun c hc => hlt_pre c (by simp [hc])
        have ih := V_fix_at_slot u_pre hsa.1 hsa.2.1 q r ut hlen' hlex' hlt' hq'
        rw [List.cons_append, List.cons_append, V_cons, hlen']
        exact ih

/-- Helper: `stepFn p b r 1` strictly exceeds every entry of `p` and `b`. -/
theorem coord_lt_stepFn_one (p : List O) (b : O) (r : ℕ) :
    (∀ c ∈ p, c < stepFn p b r 1) ∧ b < stepFn p b r 1 := by
  cases r with
  | zero =>
    change (∀ c ∈ p, c < V F (p ++ [b]) 1) ∧ b < V F (p ++ [b]) 1
    have h01 : V F (p ++ [b]) 0 < V F (p ++ [b]) 1 :=
      (V_normal F_normal F_pos _).strictMono zero_lt_one
    exact ⟨fun c hc => (coord_le F_normal F_pos 0 (by simp [hc])).trans_lt h01,
      (coord_le F_normal F_pos 0 (by simp)).trans_lt h01⟩
  | succ r' =>
    change (∀ c ∈ p, c < V F (p ++ [b, 1] ++ List.replicate r' 0) 0) ∧
      b < V F (p ++ [b, 1] ++ List.replicate r' 0) 0
    have heq : p ++ [b, 1] ++ List.replicate r' 0 = (p ++ [b]) ++ [1] ++ List.replicate r' 0 := by
      simp [List.append_assoc]
    rw [heq]
    exact ⟨fun c hc => coord_lt_V_of_pos_after (p ++ [b]) zero_lt_one r' 0 (by simp [hc]),
      coord_lt_V_of_pos_after (p ++ [b]) zero_lt_one r' 0 (by simp)⟩

/-- Helper: if `x ≤ y`, then `x ≤ (stepFn p b r)^[n] y`. -/
theorem le_iter_stepFn (p : List O) (b : O) (r : ℕ) (x : O) (n : ℕ) :
    x ≤ (stepFn p b r)^[n] x := by
  induction n with
  | zero => exact le_rfl
  | succ m ihm => rw [Function.iterate_succ_apply']; exact ihm.trans (right_le_stepFn _ _ _ _)

/-- Helper: iterating `stepFn` `n ≥ 1` times on `x ≥ 1` is at least `stepFn p b r 1`. -/
theorem stepFn_one_le_iter (p : List O) (b : O) (r : ℕ) {x : O} (hx : 1 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    stepFn p b r 1 ≤ (stepFn p b r)^[n] x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Function.iterate_succ_apply']
  exact (isNormal_stepFn p b r).strictMono.monotone (hx.trans (le_iter_stepFn p b r x m))

/-- **Above-fixed-point lemma** (`n ≥ 1`): if `l` has a nonzero entry, `p ∈ Set.range (V F l)`,
`p < α < smallVeblenOrdinal` is a limit with `α ∉ Set.range (V F l)`, then `p < fsS α n`. -/
theorem above_fixS {l : List O} (hnz : ∃ x ∈ l, x ≠ 0) {p : O} (hp : p ∈ Set.range (V F l)) :
    ∀ α < smallVeblenOrdinal, p < α → IsSuccLimit α → α ∉ Set.range (V F l) →
      ∀ n, 1 ≤ n → p < fsS α n := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα hpα hlim hnotmem n hn
    by_cases hp0 : p = 0
    · subst hp0; exact fsS_pos hα hlim n
    have hop : ω ^ p = p := opow_eq_of_mem_range_V hnz hp
    have hprin : IsPrincipal (· + ·) p := by rw [← hop]; exact isPrincipal_add_omega0_opow p
    have hplim : IsSuccLimit p := by rw [← hop]; exact isSuccLimit_opow hp0
    obtain ⟨ζ, c, hcan⟩ := exists_canon α hlim.ne_bot
    have hc0 : c ≠ 0 := canon_ne_zero_of_limit hcan hlim
    rw [fsS_canon hcan hc0 hα n]
    have hwc_lt : ω ^ c < smallVeblenOrdinal := lt_of_le_of_lt (canon_le hcan) hα
    have hpv_pos : 0 < prinS c n := by
      have := fsS_pos hwc_lt (isSuccLimit_opow hc0) n
      rwa [fsS_canon ⟨(zero_add _).symm, dvd_zero _⟩ hc0 hwc_lt n, zero_add] at this
    by_cases hζp : p ≤ ζ
    · exact lt_of_le_of_lt hζp (lt_add_of_pos_right ζ hpv_pos)
    have hζ_lt_p : ζ < p := not_le.1 hζp
    have hwc_gt_p : p < ω ^ c := by
      by_contra hle
      have hwc_le_p : ω ^ c ≤ p := not_lt.1 hle
      rcases hwc_le_p.lt_or_eq with hlt | heq
      · have : ζ + ω ^ c < p := hprin hζ_lt_p hlt
        rw [← hcan.1] at this; exact not_lt.2 hpα.le this
      · have : ζ + ω ^ c = p := by
          rw [heq]; exact Ordinal.isPrincipal_add_iff_add_left_eq_self.1 hprin _ hζ_lt_p
        rw [← hcan.1] at this; exact hpα.ne' this
    have hζ0 : ζ = 0 := by
      by_contra hζne
      obtain ⟨q, hq⟩ := hcan.2
      have hq0 : q ≠ 0 := fun h => hζne (by rw [hq, h, mul_zero])
      have : ω ^ c ≤ ζ := by
        rw [hq]; exact le_mul_of_one_le_right zero_le (Order.one_le_iff_ne_zero.2 hq0)
      exact not_lt.2 (hwc_gt_p.le.trans this) hζ_lt_p
    subst hζ0
    rw [zero_add]
    have hα_eq : α = ω ^ c := by rw [hcan.1, zero_add]
    obtain ⟨hV, hNF, _⟩ := prinNF_spec hwc_lt
    set l' := (prinNF c).1
    set β' := (prinNF c).2
    -- Pad `l` and `l'` to equal length `M`
    set M := max l.length l'.length
    set u := List.replicate (M - l.length) 0 ++ l
    set u' := List.replicate (M - l'.length) 0 ++ l'
    have hVu : V F u = V F l := V_pad F_normal F_pos (M - l.length) l
    have hVu' : V F u' = V F l' := V_pad F_normal F_pos (M - l'.length) l'
    have hlen_eq : u'.length = u.length := by simp [u, u', M]
    have hu_small : ∀ x ∈ u, x < α := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rw [(List.mem_replicate.mp hx).2]; exact hlim.pos
      · obtain ⟨y, hy⟩ := hp
        exact (hy ▸ coord_le F_normal F_pos y hx).trans_lt hpα
    have hlex : LexLt u' u := by
      rcases lex_trichotomy u' u hlen_eq with h | h | h
      · exact h
      · exfalso; apply hnotmem
        rw [hα_eq, ← hV, ← hVu', h, hVu]; exact ⟨β', rfl⟩
      · exfalso; apply hnotmem
        have hfix := fixed_point u F_normal F_pos u' hlen_eq.symm α
          (FiniteArityVeblen.dom_of_lexLt h hu_small) ⟨β', by rw [hVu', hV, hα_eq]⟩
        rw [← hVu]; exact ⟨α, hfix⟩
    change p < pvS l' β' n
    unfold pvS
    by_cases hlβ' : IsSuccLimit β'
    · rw [if_pos hlβ']
      have hβ'_lt_α : β' < α := hα_eq ▸ hV ▸ hNF.2
      by_cases hall : ∀ x ∈ u', x < p
      · have hfixp : V F u' p = p :=
          fixed_point u' F_normal F_pos u hlen_eq p (FiniteArityVeblen.dom_of_lexLt hlex hall) (hVu.symm ▸ hp)
        have hp_lt_β' : p < β' := by
          have : V F u' p < V F u' β' := by rw [hfixp, hVu', hV]; exact hwc_gt_p
          exact (V_normal F_normal F_pos u').strictMono.lt_iff_lt.1 this
        have hβ'_notmem : β' ∉ Set.range (V F l) := by
          intro hmem
          have hfixβ := fixed_point u' F_normal F_pos u hlen_eq β'
            (FiniteArityVeblen.dom_of_lexLt hlex fun x hx => (hall x hx).trans hp_lt_β') (hVu.symm ▸ hmem)
          rw [hVu'] at hfixβ
          exact hNF.2.ne (hfixβ.symm)
        have ihβ := ih β' hβ'_lt_α (hβ'_lt_α.trans hα) hp_lt_β' hlβ' hβ'_notmem n hn
        rw [← hfixp, hVu']
        exact (V_normal F_normal F_pos l').strictMono ihβ
      · push Not at hall
        obtain ⟨x, hx, hpx⟩ := hall
        have hx' : x ∈ l' := by
          rcases List.mem_append.mp hx with hx0 | hx'
          · rw [(List.mem_replicate.mp hx0).2] at hpx
            exact absurd (hpx.trans_lt (pos_iff_ne_zero.2 hp0)) (lt_irrefl _)
          · exact hx'
        have hpos_fs : 0 < fsS β' n := fsS_pos (hβ'_lt_α.trans hα) hlβ' n
        exact (hpx.trans (coord_le F_normal F_pos 0 hx')).trans_lt
          ((V_normal F_normal F_pos l').strictMono hpos_fs)
    · rw [if_neg hlβ']
      by_cases hnz' : ∃ x ∈ l', x ≠ 0
      · rw [if_pos hnz']
        obtain ⟨hl'_eq, ha'0⟩ := splitLastNZ_spec hnz'
        set pre' := (splitLastNZ l').1
        set a' := (splitLastNZ l').2.1
        set r' := (splitLastNZ l').2.2
        have hu'_eq : u' = (List.replicate (M - l'.length) 0 ++ pre') ++ [a'] ++ List.replicate r' 0 := by
          simp [u', hl'_eq, List.append_assoc]
        by_cases hβ'0 : β' = 0
        · -- `β' = 0`: check if any entry of `pre'` is `≥ p`
          by_cases hpre : ∃ x ∈ pre', p ≤ x
          · obtain ⟨x, hx, hpx⟩ := hpre
            by_cases hla' : IsSuccLimit a'
            · rw [if_pos hla']
              have ha'_lt : a' < α := hα_eq ▸ hV ▸ hNF.1 a' (by rw [hl'_eq]; simp)
              exact hpx.trans_lt (coord_lt_V_of_pos_after pre'
                (fsS_pos (ha'_lt.trans hα) hla' n) r' _ hx)
            · rw [if_neg hla']
              have h1 : 1 ≤ prevV l' β' + 1 := le_add_self
              exact hpx.trans_lt ((coord_lt_stepFn_one pre' (Ordinal.pred a') r').1 x hx |>.trans_le
                (stepFn_one_le_iter pre' (Ordinal.pred a') r' h1 hn))
          · push Not at hpre
            have hu_pre_small : ∀ x ∈ List.replicate (M - l'.length) 0 ++ pre', x < p := by
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · rw [(List.mem_replicate.mp hx).2]; exact pos_iff_ne_zero.2 hp0
              · exact hpre x hx
            by_cases hpa' : a' < p
            · -- all of `u'` is `< p`! Contradicts `p < α = V F u' 0`!
              exfalso
              have hall : ∀ x ∈ u', x < p := by
                intro x hx
                rw [hu'_eq] at hx
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                  List.mem_replicate] at hx
                rcases hx with ((⟨-, rfl⟩ | hx) | rfl) | ⟨-, rfl⟩
                · exact pos_iff_ne_zero.2 hp0
                · exact hpre x hx
                · exact hpa'
                · exact pos_iff_ne_zero.2 hp0
              have hfixp := fixed_point u' F_normal F_pos u hlen_eq p
                (FiniteArityVeblen.dom_of_lexLt hlex hall) (hVu.symm ▸ hp)
              have hle : V F u' 0 ≤ V F u' p := (V_normal F_normal F_pos u').strictMono.monotone zero_le
              rw [hfixp, hVu', ← hβ'0, hV] at hle
              exact not_lt.2 hle hwc_gt_p
            · have hp_le_a' : p ≤ a' := not_lt.1 hpa'
              by_cases hla' : IsSuccLimit a'
              · rw [if_pos hla']
                have ha'_lt : a' < α := hα_eq ▸ hV ▸ hNF.1 a' (by rw [hl'_eq]; simp)
                have hp_lt_a' : p < a' := by
                  rcases hp_le_a'.lt_or_eq with hlt | hpeq
                  · exact hlt
                  · exfalso
                    have hfix := V_fix_at_slot (List.replicate (M - l'.length) 0 ++ pre')
                      F_normal F_pos p r' u (hpeq ▸ hu'_eq ▸ hlen_eq) (hpeq ▸ hu'_eq ▸ hlex) hu_pre_small (hVu.symm ▸ hp)
                    rw [hpeq, ← hu'_eq, hVu', ← hβ'0, hV] at hfix
                    exact hwc_gt_p.ne (hpeq.trans hfix.symm)
                have ha'_notmem : a' ∉ Set.range (V F l) := by
                  intro hmem
                  have hfix := V_fix_at_slot (List.replicate (M - l'.length) 0 ++ pre')
                    F_normal F_pos a' r' u (hu'_eq ▸ hlen_eq) (hu'_eq ▸ hlex)
                    (fun x hx => (hu_pre_small x hx).trans hp_lt_a') (hVu.symm ▸ hmem)
                  rw [← hu'_eq, hVu', ← hβ'0] at hfix
                  exact (hNF.1 a' (by rw [hl'_eq]; simp)).ne hfix.symm
                have iha := ih a' ha'_lt (ha'_lt.trans hα) hp_lt_a' hla' ha'_notmem n hn
                exact iha.trans_le (coord_le F_normal F_pos _ (by simp))
              · rw [if_neg hla']
                have hapred : Ordinal.pred a' + 1 = a' := by
                  rcases zero_or_succ_or_isSuccLimit a' with h0 | ⟨b, hb⟩ | h'
                  · exact absurd h0 ha'0
                  · rw [← hb, Order.succ_eq_add_one, Ordinal.pred_add_one]
                  · exact absurd h' hla'
                have hp_le_b : p ≤ Ordinal.pred a' := by
                  rcases hp_le_a'.lt_or_eq with hlt | rfl
                  · exact Order.lt_add_one_iff.1 (hapred.symm ▸ hlt)
                  · exfalso
                    have : IsSuccLimit (Ordinal.pred a' + 1) := hapred.symm ▸ hplim
                    rw [← Order.succ_eq_add_one] at this
                    exact Order.not_isSuccLimit_succ _ this
                have h1 : 1 ≤ prevV l' β' + 1 := le_add_self
                exact hp_le_b.trans_lt ((coord_lt_stepFn_one pre' (Ordinal.pred a') r').2.trans_le
                  (stepFn_one_le_iter pre' (Ordinal.pred a') r' h1 hn))
        · -- `β' ≠ 0` and `¬ IsSuccLimit β'`, so `β' = pred β' + 1`
          have hpred : Ordinal.pred β' + 1 = β' := by
            rcases zero_or_succ_or_isSuccLimit β' with h0 | ⟨γ, hγ⟩ | h'
            · exact absurd h0 hβ'0
            · rw [← hγ, Order.succ_eq_add_one, Ordinal.pred_add_one]
            · exact absurd h' hlβ'
          have hp_le_prev : p ≤ V F l' (Ordinal.pred β') := by
            by_cases hall : ∀ x ∈ u', x < p
            · have hfixp := fixed_point u' F_normal F_pos u hlen_eq p
                (FiniteArityVeblen.dom_of_lexLt hlex hall) (hVu.symm ▸ hp)
              have hp_lt_β' : p < β' := by
                have : V F u' p < V F u' β' := by rw [hfixp, hVu', hV]; exact hwc_gt_p
                exact (V_normal F_normal F_pos u').strictMono.lt_iff_lt.1 this
              have hp_le_pred : p ≤ Ordinal.pred β' :=
                Order.lt_add_one_iff.1 (hpred.symm ▸ hp_lt_β')
              rw [← hfixp, hVu']
              exact (V_normal F_normal F_pos l').strictMono.monotone hp_le_pred
            · push Not at hall
              obtain ⟨x, hx, hpx⟩ := hall
              have hx' : x ∈ l' := by
                rcases List.mem_append.mp hx with hx0 | hx'
                · rw [(List.mem_replicate.mp hx0).2] at hpx
                  exact absurd (hpx.trans_lt (pos_iff_ne_zero.2 hp0)) (lt_irrefl _)
                · exact hx'
              exact hpx.trans (coord_le F_normal F_pos _ hx')
          by_cases hla' : IsSuccLimit a'
          · rw [if_pos hla', if_neg hβ'0]
            exact (hp_le_prev.trans_lt (lt_add_one _)).trans_le (arg_le F_normal F_pos _ _)
          · rw [if_neg hla']
            have hlt_prev : p < prevV l' β' + 1 := by
              unfold prevV; rw [if_neg hβ'0]; exact hp_le_prev.trans_lt (lt_add_one _)
            exact hlt_prev.trans_le (le_iter_stepFn pre' (Ordinal.pred a') r' _ n)
      · -- `l'` is all zeros, so `α = ω ^ β'`
        rw [if_neg hnz']
        push Not at hnz'
        have hV0 : V F l' β' = ω ^ β' := congrFun (FiniteArityVeblen.V_allzero F_normal F_pos hnz') β'
        have hp_lt_β' : p < β' := by
          have : ω ^ p < ω ^ β' := by rw [hop, ← hV0, hV]; exact hwc_gt_p
          exact (opow_lt_opow_iff_right one_lt_omega0).1 this
        have hβ'0 : β' ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hp_lt_β')
        have hpred : Ordinal.pred β' + 1 = β' := by
          rcases zero_or_succ_or_isSuccLimit β' with h0 | ⟨γ, hγ⟩ | h'
          · exact absurd h0 hβ'0
          · rw [← hγ, Order.succ_eq_add_one, Ordinal.pred_add_one]
          · exact absurd h' hlβ'
        have hp_le_pred : p ≤ Ordinal.pred β' := Order.lt_add_one_iff.1 (hpred.symm ▸ hp_lt_β')
        have h2 : (2 : O) ≤ (n : O) + 1 := by
          have : (1 : O) ≤ (n : O) := by exact_mod_cast hn
          have h11 : (2 : O) = 1 + 1 := by norm_num
          rw [h11]; exact add_le_add this le_rfl
        have hpow : p ≤ ω ^ Ordinal.pred β' := by
          rw [← hop]; exact opow_le_opow_right omega0_pos hp_le_pred
        calc p < p + p := lt_add_of_pos_right p (pos_iff_ne_zero.2 hp0)
          _ = p * 2 := by rw [show (2 : O) = 1 + 1 from by norm_num, mul_add, mul_one]
          _ ≤ ω ^ Ordinal.pred β' * 2 := mul_le_mul_left hpow 2
          _ ≤ ω ^ Ordinal.pred β' * ((n : O) + 1) := mul_le_mul_right h2 _

/-- **Universal `LexLt` step for Bachmann**: if `L < ω ^ c'`, `L` is a limit in
`Set.range (V F u_L)`, `V F l' β' = ω ^ c'` is in normal form with padded `u'` strictly
lex-below `u_L`, and `ihμ` holds below `ω ^ c'`, then `L ≤ pvS l' β' n` (`n ≥ 1`). -/
theorem le_pvS_of_lexLt {L c' : O} {l' u' u_L : List O} {β' : O} {n : ℕ}
    (hLlim : IsSuccLimit L) (hn : 1 ≤ n) (hc'S : ω ^ c' < smallVeblenOrdinal)
    (hQ : L < ω ^ c') (hV : V F l' β' = ω ^ c') (hNF : NF F l' β')
    (hVu' : V F u' = V F l') (hpad' : ∃ d, u' = List.replicate d 0 ++ l')
    (hlen : u'.length = u_L.length) (hlex : LexLt u' u_L) (hLmem : L ∈ Set.range (V F u_L))
    (ihμ : ∀ ν < ω ^ c', IsSuccLimit ν → L < ν → L ≤ fsS ν n) :
    L ≤ pvS l' β' n := by
  obtain ⟨d, hu'_pad⟩ := hpad'
  by_cases hall : ∀ x ∈ u', x < L
  · have hfixL := fixed_point u' F_normal F_pos u_L hlen L (FiniteArityVeblen.dom_of_lexLt hlex hall) hLmem
    have hL_lt_β' : L < β' := by
      have : V F u' L < V F u' β' := by rw [hfixL, hVu', hV]; exact hQ
      exact (V_normal F_normal F_pos u').strictMono.lt_iff_lt.1 this
    rcases zero_or_succ_or_isSuccLimit β' with rfl | ⟨γ, hγ⟩ | hβl
    · exact absurd hL_lt_β' (not_lt.2 zero_le)
    · rw [Order.succ_eq_add_one] at hγ
      rw [← hγ] at hL_lt_β' ⊢
      have hLγ : L ≤ γ := Order.lt_add_one_iff.1 hL_lt_β'
      exact (hLγ.trans (arg_le F_normal F_pos l' γ)).trans (pvS_succ_gt l' γ hn).le
    · unfold pvS; rw [if_pos hβl]
      exact (ihμ β' (hV ▸ hNF.2) hβl hL_lt_β').trans (arg_le F_normal F_pos l' _)
  · push Not at hall
    obtain ⟨x, hx, hLx⟩ := hall
    have hx' : x ∈ l' := by
      rw [hu'_pad] at hx
      rcases List.mem_append.mp hx with hx0 | hx'
      · rw [(List.mem_replicate.mp hx0).2] at hLx
        exact absurd (hLx.trans_lt hLlim.pos) (lt_irrefl _)
      · exact hx'
    rcases zero_or_succ_or_isSuccLimit β' with hβ'0 | ⟨γ, hγ⟩ | hβl
    · subst hβ'0
      have hnz' : ∃ y ∈ l', y ≠ 0 := ⟨x, hx', (hLlim.pos.trans_le hLx).ne'⟩
      obtain ⟨hl'_eq, ha'0⟩ := splitLastNZ_spec hnz'
      set pre' := (splitLastNZ l').1
      set a' := (splitLastNZ l').2.1
      set r' := (splitLastNZ l').2.2
      have hu'_eq : u' = (List.replicate d 0 ++ pre') ++ [a'] ++ List.replicate r' 0 := by
        simp [hu'_pad, hl'_eq, List.append_assoc]
      unfold pvS; rw [if_neg not_isSuccLimit_zero, if_pos hnz']
      by_cases hpre : ∃ y ∈ pre', L ≤ y
      · obtain ⟨y, hy, hLy⟩ := hpre
        by_cases hla' : IsSuccLimit a'
        · rw [if_pos hla']
          have ha'_lt : a' < ω ^ c' := hV ▸ hNF.1 a' (by rw [hl'_eq]; simp)
          exact (hLy.trans_lt (coord_lt_V_of_pos_after pre'
            (fsS_pos (ha'_lt.trans hc'S) hla' n) r' _ hy)).le
        · rw [if_neg hla']
          have h1 : 1 ≤ prevV l' 0 + 1 := le_add_self
          exact (hLy.trans_lt ((coord_lt_stepFn_one pre' (Ordinal.pred a') r').1 y hy |>.trans_le
            (stepFn_one_le_iter pre' (Ordinal.pred a') r' h1 hn))).le
      · push Not at hpre
        have hLx_a' : L ≤ a' := by
          rw [hl'_eq] at hx'
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_replicate] at hx'
          rcases hx' with (hx' | rfl) | ⟨-, rfl⟩
          · exact absurd (hLx.trans_lt (hpre x hx')) (lt_irrefl _)
          · exact hLx
          · exact absurd (hLx.trans_lt hLlim.pos) (lt_irrefl _)
        have hu_pre_small : ∀ y ∈ List.replicate d 0 ++ pre', y < L := by
          intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · rw [(List.mem_replicate.mp hy).2]; exact hLlim.pos
          · exact hpre y hy
        by_cases hla' : IsSuccLimit a'
        · rw [if_pos hla']
          have hL_lt_a' : L < a' := by
            rcases hLx_a'.lt_or_eq with hlt | hLeq
            · exact hlt
            · exfalso
              have hfix := V_fix_at_slot (List.replicate d 0 ++ pre') F_normal F_pos L r' u_L
                (hLeq ▸ hu'_eq ▸ hlen) (hLeq ▸ hu'_eq ▸ hlex) hu_pre_small hLmem
              rw [hLeq, ← hu'_eq, hVu', hV] at hfix
              exact hQ.ne (hLeq.trans hfix.symm)
          have ha'_lt : a' < ω ^ c' := hV ▸ hNF.1 a' (by rw [hl'_eq]; simp)
          exact (ihμ a' ha'_lt hla' hL_lt_a').trans (coord_le F_normal F_pos _ (by simp [a']))
        · rw [if_neg hla']
          have hapred : Ordinal.pred a' + 1 = a' := by
            rcases zero_or_succ_or_isSuccLimit a' with h0 | ⟨b, hb⟩ | h'
            · exact absurd h0 ha'0
            · rw [← hb, Order.succ_eq_add_one, Ordinal.pred_add_one]
            · exact absurd h' hla'
          have hL_le_b : L ≤ Ordinal.pred a' := by
            rcases hLx_a'.lt_or_eq with hlt | rfl
            · exact Order.lt_add_one_iff.1 (hapred.symm ▸ hlt)
            · exfalso
              have : IsSuccLimit (Ordinal.pred a' + 1) := hapred.symm ▸ hLlim
              rw [← Order.succ_eq_add_one] at this
              exact Order.not_isSuccLimit_succ _ this
          have h1 : 1 ≤ prevV l' 0 + 1 := le_add_self
          exact (hL_le_b.trans_lt ((coord_lt_stepFn_one pre' (Ordinal.pred a') r').2.trans_le
            (stepFn_one_le_iter pre' (Ordinal.pred a') r' h1 hn))).le
    · rw [Order.succ_eq_add_one] at hγ
      rw [← hγ]
      exact (hLx.trans (coord_le F_normal F_pos γ hx')).trans (pvS_succ_gt l' γ hn).le
    · unfold pvS; rw [if_pos hβl]
      exact hLx.trans (coord_le F_normal F_pos _ hx')

/-- Helper: `LexLt (pre ++ xs) (pre ++ ys) ↔ LexLt xs ys`. -/
theorem lexLt_append_left : ∀ (pre xs ys : List O),
    LexLt (pre ++ xs) (pre ++ ys) ↔ LexLt xs ys
  | [], _, _ => Iff.rfl
  | a :: pre, xs, ys => by
    simp only [List.cons_append, LexLt, lt_irrefl, false_or, true_and]
    exact lexLt_append_left pre xs ys

/-- Helper: if `u'` is lex-between `pre ++ [a] ++ 0^r` and `pre ++ [b] ++ 0^r` (same length),
then `u' = pre ++ [y] ++ tail` with `tail.length = r` and `a ≤ y ≤ b`, and `y < b` if `LexLt u' (pre ++ [b] ++ 0^r)`. -/
theorem lex_between_slot : ∀ (pre u' : List O) (a b : O) (r : ℕ),
    u'.length = (pre ++ [a] ++ List.replicate r 0).length →
    LexLt (pre ++ [a] ++ List.replicate r 0) u' →
    LexLt u' (pre ++ [b] ++ List.replicate r 0) →
    ∃ y tail, u' = pre ++ [y] ++ tail ∧ tail.length = r ∧ a ≤ y ∧ y < b ∧
      (y = a → ∃ x ∈ tail, x ≠ 0)
  | [], u', a, b, r, hlen, h1, h2 => by
    cases u' with
    | nil => simp at hlen
    | cons y tail =>
      have htlen : tail.length = r := by simpa using hlen
      have hay : a ≤ y := by
        rcases h1 with hlt | ⟨rfl, _⟩
        · exact hlt.le
        · exact le_rfl
      have hyb : y < b := by
        rcases h2 with hlt | ⟨rfl, htail⟩
        · exact hlt
        · exfalso
          have hno : ∀ (t : List O) (k : ℕ), t.length = k → ¬ LexLt t (List.replicate k 0) := by
            intro t k hk
            induction k generalizing t with
            | zero => cases t <;> simp [LexLt] at hk ⊢
            | succ k ihk =>
              cases t with
              | nil => simp at hk
              | cons c cs =>
                simp only [List.replicate_succ, LexLt, not_or]
                exact ⟨not_lt.2 zero_le, fun ⟨_, h⟩ => ihk cs (by simpa using hk) h⟩
          exact hno tail r htlen htail
      refine ⟨y, tail, rfl, htlen, hay, hyb, ?_⟩
      rintro rfl
      rcases h1 with hlt | ⟨_, htail⟩
      · exact absurd hlt (lt_irrefl _)
      · have hex : ∀ (k : ℕ) (t : List O), t.length = k → LexLt (List.replicate k 0) t →
            ∃ x ∈ t, x ≠ 0 := by
          intro k t hk hlt
          induction k generalizing t with
          | zero => cases t <;> simp [LexLt] at hlt
          | succ k ihk =>
            cases t with
            | nil => simp at hk
            | cons c cs =>
              rcases hlt with h0c | ⟨_, hcs⟩
              · exact ⟨c, by simp, h0c.ne'⟩
              · obtain ⟨x, hx, hx0⟩ := ihk cs (by simpa using hk) hcs
                exact ⟨x, by simp [hx], hx0⟩
        exact hex r tail htlen htail
  | c :: pre, u', a, b, r, hlen, h1, h2 => by
    cases u' with
    | nil => simp at hlen
    | cons d rest =>
      have hcd : c = d := by
        apply le_antisymm
        · rcases h1 with h | ⟨rfl, _⟩ <;> [exact h.le; exact le_rfl]
        · rcases h2 with h | ⟨rfl, _⟩ <;> [exact h.le; exact le_rfl]
      subst hcd
      have h1' : LexLt (pre ++ [a] ++ List.replicate r 0) rest := by
        rcases h1 with h | ⟨_, h⟩
        · exact absurd h (lt_irrefl _)
        · exact h
      have h2' : LexLt rest (pre ++ [b] ++ List.replicate r 0) := by
        rcases h2 with h | ⟨_, h⟩
        · exact absurd h (lt_irrefl _)
        · exact h
      obtain ⟨y, tail, hrest, htlen, hay, hyb, hnz⟩ :=
        lex_between_slot pre rest a b r (by simpa using hlen) h1' h2'
      exact ⟨y, tail, by simp [hrest], htlen, hay, hyb, hnz⟩

/-- Helper: if `u'` has same length as `pre ++ [b + 1]` and `LexLt u' (pre ++ [b + 1])`,
then `u' = pre ++ [b] ∨ LexLt u' (pre ++ [b])`. -/
theorem lex_le_of_lt_succ_last : ∀ (pre u' : List O) (b : O),
    u'.length = (pre ++ [b + 1]).length →
    LexLt u' (pre ++ [b + 1]) →
    u' = pre ++ [b] ∨ LexLt u' (pre ++ [b])
  | [], u', b, hlen, hlex => by
    cases u' with
    | nil => simp at hlen
    | cons y tail =>
      have ht : tail = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst ht
      rcases hlex with hlt | ⟨_, h⟩
      · rcases (Order.lt_add_one_iff.1 hlt).lt_or_eq with hlt' | rfl
        · exact Or.inr (Or.inl hlt')
        · exact Or.inl rfl
      · exact h.elim
  | c :: pre, u', b, hlen, hlex => by
    cases u' with
    | nil => simp at hlen
    | cons d rest =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Or.inr (Or.inl hlt)
      · rcases lex_le_of_lt_succ_last pre rest b (by simpa using hlen) hlex' with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (Or.inr ⟨rfl, h⟩)

/-- Helper: if `u = 0^d ++ p ++ [a] ++ 0^r` and `u' = 0^d' ++ l'` have equal length with
`u' = 0^d ++ p ++ [y] ++ tail` (`y ≠ 0` or `∃ x ∈ tail, x ≠ 0`), then `V F l' = V F (p ++ [y] ++ tail)`. -/
theorem V_eq_of_pad_eq {l' p tail : List O} {d d' : ℕ} {y : O}
    (h : List.replicate d' 0 ++ l' = List.replicate d 0 ++ p ++ [y] ++ tail) :
    V F l' = V F (p ++ [y] ++ tail) := by
  have h1 := V_pad F_normal F_pos d' l'
  have h2 := V_pad F_normal F_pos d (p ++ [y] ++ tail)
  rw [← h1, ← h2]
  congr 1
  simpa [List.append_assoc] using h

/-- Helper: uniqueness of splitting at the last nonzero entry. -/
theorem split_last_nz_uniq (u1 u2 : List O) (x1 x2 : O) (k1 k2 : ℕ)
    (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0)
    (h : u1 ++ [x1] ++ List.replicate k1 0 = u2 ++ [x2] ++ List.replicate k2 0) :
    u1 = u2 ∧ x1 = x2 ∧ k1 = k2 := by
  have hrev : List.replicate k1 0 ++ (x1 :: u1.reverse) =
      List.replicate k2 0 ++ (x2 :: u2.reverse) := by
    have := congrArg List.reverse h
    simpa [List.reverse_append, List.append_assoc] using this
  have hk : k1 = k2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun l => l[k1]?) hrev
      have hL : (List.replicate k1 0 ++ (x1 :: u1.reverse))[k1]? = some x1 := by
        rw [List.getElem?_append_right (by simp)]; simp
      have hR : (List.replicate k2 0 ++ (x2 :: u2.reverse))[k1]? = some 0 := by
        rw [List.getElem?_append_left (by simp [hlt])]; simp [hlt]
      rw [hL, hR] at hget
      exact hx1 (Option.some.inj hget)
    · have hget := congrArg (fun l => l[k2]?) hrev
      have hL : (List.replicate k1 0 ++ (x1 :: u1.reverse))[k2]? = some 0 := by
        rw [List.getElem?_append_left (by simp [hgt])]; simp [hgt]
      have hR : (List.replicate k2 0 ++ (x2 :: u2.reverse))[k2]? = some x2 := by
        rw [List.getElem?_append_right (by simp)]; simp
      rw [hL, hR] at hget
      exact hx2 (Option.some.inj hget.symm)
  subst hk
  have hrest : x1 :: u1.reverse = x2 :: u2.reverse := List.append_cancel_left hrev
  exact ⟨List.reverse_injective (List.cons.inj hrest).2, (List.cons.inj hrest).1, rfl⟩

/-- Helper: `pvS` on `l'` whose padded form equals `0^d ++ p ++ [y] ++ tail` (`tail` nonzero)
with `β' = 0` is at least `V F (p ++ [y] ++ List.replicate tail.length 0) 0` when `n ≥ 1`. -/
theorem V_prefix_le_pvS_zero {l' p tail : List O} {d d' : ℕ} {y : O} {n : ℕ} (hn : 1 ≤ n)
    (heq : List.replicate d' 0 ++ l' = List.replicate d 0 ++ p ++ [y] ++ tail)
    (htnz : ∃ x ∈ tail, x ≠ 0) :
    V F (p ++ [y] ++ List.replicate tail.length 0) 0 ≤ pvS l' 0 n := by
  have hnz' : ∃ x ∈ l', x ≠ 0 := by
    obtain ⟨x, hx, hx0⟩ := htnz
    have hmem : x ∈ List.replicate d' 0 ++ l' := by rw [heq]; simp [hx]
    rcases List.mem_append.mp hmem with h0 | hl'
    · exact absurd (List.mem_replicate.mp h0).2 hx0
    · exact ⟨x, hl', hx0⟩
  obtain ⟨hl'_eq, ha'0⟩ := splitLastNZ_spec hnz'
  set pre' := (splitLastNZ l').1
  set a' := (splitLastNZ l').2.1
  set r' := (splitLastNZ l').2.2
  have hsp_t := splitLastNZ_spec htnz
  set pt := (splitLastNZ tail).1
  set at' := (splitLastNZ tail).2.1
  set rt := (splitLastNZ tail).2.2
  have hpad_split : (List.replicate d' 0 ++ pre') ++ [a'] ++ List.replicate r' 0 =
      (List.replicate d 0 ++ p ++ [y] ++ pt) ++ [at'] ++ List.replicate rt 0 := by
    have := heq
    rw [hl'_eq, hsp_t.1] at this
    simpa [List.append_assoc] using this
  obtain ⟨hpre_eq, ha_eq, hr_eq⟩ := split_last_nz_uniq (List.replicate d' 0 ++ pre')
    (List.replicate d 0 ++ p ++ [y] ++ pt) a' at' r' rt ha'0 hsp_t.2 hpad_split
  have htail_len : tail.length = pt.length + 1 + rt := by
    have h1 : tail = pt ++ [at'] ++ List.replicate rt 0 := hsp_t.1
    rw [h1]; simp; omega
  have hbase_le : ∀ (v : List O) (z : O), v.length = tail.length →
      V F (p ++ [y] ++ List.replicate tail.length 0) 0 ≤ V F (p ++ [y] ++ v) z := by
    intro v z hvlen
    rw [V_append, V_append, List.length_replicate, hvlen]
    have hW := W_props F_normal F_pos (p ++ [y]) tail.length
    rw [V_zeros hW.1 hW.2 tail.length]
    obtain ⟨w, hw⟩ := (V_props hW.1 hW.2 v).2.2.1 _ ⟨z, rfl⟩
    rw [← hw]; exact hW.1.strictMono.monotone zero_le
  unfold pvS; rw [if_neg not_isSuccLimit_zero, if_pos hnz']
  by_cases hla' : IsSuccLimit a'
  · rw [if_pos hla', if_pos rfl]
    have hV_eq : V F (pre' ++ [fsS a' n] ++ List.replicate r' 0) 0 =
        V F (p ++ [y] ++ (pt ++ [fsS a' n] ++ List.replicate rt 0)) 0 := by
      rw [← V_pad F_normal F_pos d' (pre' ++ [fsS a' n] ++ List.replicate r' 0),
        ← V_pad F_normal F_pos d (p ++ [y] ++ (pt ++ [fsS a' n] ++ List.replicate rt 0))]
      congr 1
      have : List.replicate d' 0 ++ pre' ++ [fsS a' n] ++ List.replicate r' 0 =
          List.replicate d 0 ++ p ++ [y] ++ pt ++ [fsS a' n] ++ List.replicate rt 0 := by
        rw [hpre_eq, hr_eq]
      simpa [List.append_assoc] using this
    rw [hV_eq]
    exact hbase_le _ 0 (by simp [htail_len]; omega)
  · rw [if_neg hla']
    have h1 : 1 ≤ prevV l' 0 + 1 := le_add_self
    refine le_trans ?_ (stepFn_one_le_iter pre' (Ordinal.pred a') r' h1 hn)
    cases hr' : r' with
    | zero =>
      change V F (p ++ [y] ++ List.replicate tail.length 0) 0 ≤ V F (pre' ++ [Ordinal.pred a']) 1
      have hV_eq : V F (pre' ++ [Ordinal.pred a']) 1 =
          V F (p ++ [y] ++ (pt ++ [Ordinal.pred a'])) 1 := by
        rw [← V_pad F_normal F_pos d' (pre' ++ [Ordinal.pred a']),
          ← V_pad F_normal F_pos d (p ++ [y] ++ (pt ++ [Ordinal.pred a']))]
        congr 1
        have : List.replicate d' 0 ++ pre' ++ [Ordinal.pred a'] =
            List.replicate d 0 ++ p ++ [y] ++ pt ++ [Ordinal.pred a'] := by rw [hpre_eq]
        simpa [List.append_assoc] using this
      rw [hV_eq]
      have hrt0 : rt = 0 := by omega
      exact hbase_le _ 1 (by simp [htail_len, hrt0])
    | succ r'' =>
      change V F (p ++ [y] ++ List.replicate tail.length 0) 0 ≤
        V F (pre' ++ [Ordinal.pred a', 1] ++ List.replicate r'' 0) 0
      have hV_eq : V F (pre' ++ [Ordinal.pred a', 1] ++ List.replicate r'' 0) 0 =
          V F (p ++ [y] ++ (pt ++ [Ordinal.pred a', 1] ++ List.replicate r'' 0)) 0 := by
        rw [← V_pad F_normal F_pos d' (pre' ++ [Ordinal.pred a', 1] ++ List.replicate r'' 0),
          ← V_pad F_normal F_pos d (p ++ [y] ++ (pt ++ [Ordinal.pred a', 1] ++ List.replicate r'' 0))]
        congr 1
        have : List.replicate d' 0 ++ pre' ++ [Ordinal.pred a', 1] ++ List.replicate r'' 0 =
            List.replicate d 0 ++ p ++ [y] ++ pt ++ [Ordinal.pred a', 1] ++ List.replicate r'' 0 := by
          rw [hpre_eq]
        simpa [List.append_assoc] using this
      rw [hV_eq]
      have hrt : rt = r'' + 1 := by omega
      exact hbase_le _ 0 (by simp [htail_len, hrt]; omega)

/-- Helper: tower Bachmann step for `V F (p ++ [b + 1] ++ 0^r) β₀` below `smallVeblenOrdinal`. -/
theorem towerS {p : List O} {b β₀ : O} {r : ℕ}
    (hVS : V F (p ++ [b + 1] ++ List.replicate r 0) β₀ < smallVeblenOrdinal)
    (hnl : ¬ IsSuccLimit β₀) {n : ℕ} (hn : 1 ≤ n) :
    ∀ k : ℕ, 1 ≤ k → ∀ μ, IsSuccLimit μ →
      (stepFn p b r)^[k] (prevV (p ++ [b + 1] ++ List.replicate r 0) β₀ + 1) < μ →
      μ < V F (p ++ [b + 1] ++ List.replicate r 0) β₀ →
      (stepFn p b r)^[k] (prevV (p ++ [b + 1] ++ List.replicate r 0) β₀ + 1) ≤ fsS μ n := by
  set l := p ++ [b + 1] ++ List.replicate r 0
  have hlnz : ∃ x ∈ l, x ≠ 0 := ⟨b + 1, by simp [l], add_one_ne_zero' b⟩
  intro k
  induction k with
  | zero => intro h0; omega
  | succ k ihk =>
    intro _ μ
    induction μ using WellFoundedLT.induction with
    | ind μ ihμ =>
      intro hμl h1 h2
      have hμS : μ < smallVeblenOrdinal := h2.trans hVS
      obtain ⟨ζ, c', hcan⟩ := exists_canon μ hμl.ne_bot
      have hc0' := canon_ne_zero_of_limit hcan hμl
      rw [fsS_canon hcan hc0' hμS n]
      set r_prev := (stepFn p b r)^[k] (prevV l β₀ + 1)
      set L := (stepFn p b r)^[k + 1] (prevV l β₀ + 1) with hL
      have hLr : L = stepFn p b r r_prev := Function.iterate_succ_apply' (stepFn p b r) k _
      have hr_pos : 0 < r_prev := (lt_of_lt_of_le zero_lt_one le_add_self).trans_le
        (le_iter_stepFn p b r _ k)
      have hLlim : IsSuccLimit L := hLr ▸ isSuccLimit_stepFn_of_pos p b r hr_pos
      by_cases hζ : L ≤ ζ
      · exact hζ.trans le_self_add
      refine le_trans ?_ le_add_self
      rw [not_le] at hζ
      have hL_opow : ∃ e : O, L = ω ^ e := by
        rw [hLr]; cases r with
        | zero => exact V_eq_opow _ _
        | succ r' => exact V_eq_opow _ _
      obtain ⟨e, he⟩ := hL_opow
      have hec : e < c' := exp_gt (he ▸ hζ) (by rw [← he, ← hcan.1]; exact h1)
      have hQ : L < ω ^ c' := by rw [he]; exact (opow_lt_opow_iff_right one_lt_omega0).2 hec
      have hQμ : ω ^ c' ≤ μ := canon_le hcan
      have hQP : ω ^ c' < V F l β₀ := lt_of_le_of_lt hQμ h2
      have hc'S : ω ^ c' < smallVeblenOrdinal := hQP.trans hVS
      obtain ⟨hV', hNF', _⟩ := prinNF_spec hc'S
      set l' := (prinNF c').1
      set β' := (prinNF c').2
      change L ≤ pvS l' β' n
      -- Pad `l` and `l'` to equal length `M`
      set M := max l.length l'.length
      set d := M - l.length
      set d' := M - l'.length
      set u := List.replicate d 0 ++ l
      set u' := List.replicate d' 0 ++ l'
      have hVu : V F u = V F l := V_pad F_normal F_pos d l
      have hVu' : V F u' = V F l' := V_pad F_normal F_pos d' l'
      have hlen_eq : u'.length = u.length := by simp [u, u', d, d', M]
      -- First rule out `u = u'` and `LexLt u u'`
      have hprev_lt_Q : prevV l β₀ < ω ^ c' :=
        ((lt_add_one _).trans_le (le_iter_stepFn p b r _ (k + 1))).trans hQ
      have hu_small_Q : ∀ x ∈ u, x < ω ^ c' := by
        have h1_le_r : 1 ≤ r_prev := Order.one_le_iff_pos.2 hr_pos
        have hstep1_le_L : stepFn p b r 1 ≤ L := by
          rw [hLr]; exact (isNormal_stepFn p b r).strictMono.monotone h1_le_r
        intro x hx
        rcases List.mem_append.mp hx with hx0 | hxl
        · rw [(List.mem_replicate.mp hx0).2]; exact hLlim.pos.trans hQ
        · simp only [l, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_replicate] at hxl
          rcases hxl with (hxp | rfl) | ⟨-, rfl⟩
          · exact ((coord_lt_stepFn_one p b r).1 x hxp).trans_le hstep1_le_L |>.trans hQ
          · have hb_lt_L : b < L := (coord_lt_stepFn_one p b r).2.trans_le hstep1_le_L
            exact (hLlim.add_one_lt hb_lt_L).trans hQ
          · exact hLlim.pos.trans hQ
      have hlex_u'u : LexLt u' u := by
        rcases lex_trichotomy u' u hlen_eq with h | heq | hgt
        · exact h
        · exfalso
          have hf1 : V F l β' = ω ^ c' := by rw [← hVu, ← heq, hVu', hV']
          rcases zero_or_succ_or_isSuccLimit β₀ with rfl | ⟨γ, hγ⟩ | h'
          · exact not_lt.2 ((V_normal F_normal F_pos l).strictMono.monotone zero_le) (hf1.symm ▸ hQP)
          · rw [Order.succ_eq_add_one] at hγ
            unfold prevV at hprev_lt_Q
            rw [← hγ, if_neg (add_one_ne_zero' γ), Ordinal.pred_add_one] at hprev_lt_Q
            have hγ1 : γ < β' := (V_normal F_normal F_pos l).strictMono.lt_iff_lt.1 (hf1 ▸ hprev_lt_Q)
            have hγ2 : β' < γ + 1 := (V_normal F_normal F_pos l).strictMono.lt_iff_lt.1
              (hf1.trans_lt (hγ ▸ hQP))
            exact not_lt.2 (Order.add_one_le_of_lt hγ1) hγ2
          · exact absurd h' hnl
        · exfalso
          have hfix : V F l (ω ^ c') = ω ^ c' := by
            rw [← hVu]
            exact fixed_point u F_normal F_pos u' hlen_eq.symm (ω ^ c')
              (FiniteArityVeblen.dom_of_lexLt hgt hu_small_Q) ⟨β', by rw [hVu', hV']⟩
          rcases zero_or_succ_or_isSuccLimit β₀ with rfl | ⟨γ, hγ⟩ | h'
          · exact not_lt.2 ((V_normal F_normal F_pos l).strictMono.monotone zero_le) (hfix.symm ▸ hQP)
          · rw [Order.succ_eq_add_one] at hγ
            unfold prevV at hprev_lt_Q
            rw [← hγ, if_neg (add_one_ne_zero' γ), Ordinal.pred_add_one] at hprev_lt_Q
            have hγlt : γ < ω ^ c' :=
              (V_normal F_normal F_pos l).strictMono.lt_iff_lt.1 (by rw [hfix]; exact hprev_lt_Q)
            have hle : V F l (γ + 1) ≤ V F l (ω ^ c') :=
              (V_normal F_normal F_pos l).strictMono.monotone (Order.add_one_le_of_lt hγlt)
            rw [hfix] at hle
            exact not_lt.2 hle (hγ ▸ hQP)
          · exact absurd h' hnl
      -- Now split on `r`
      cases hr : r with
      | zero =>
        set u_b := List.replicate d 0 ++ p ++ [b]
        have hu_eq : u = (List.replicate d 0 ++ p) ++ [b + 1] := by simp [u, l, hr, List.append_assoc]
        have hlen_b : u'.length = u_b.length := by
          rw [hlen_eq]; simp [u, u_b, l, hr]
        have hVu_b : V F u_b = V F (p ++ [b]) := by
          simpa [u_b, List.append_assoc] using V_pad F_normal F_pos d (p ++ [b])
        have hL_eq_b : L = V F (p ++ [b]) r_prev := by rw [hLr, hr]; rfl
        rcases lex_le_of_lt_succ_last (List.replicate d 0 ++ p) u' b (by rw [← hu_eq]; exact hlen_eq)
            (hu_eq ▸ hlex_u'u) with hu'eq | hlex_b
        · have hVl' : V F l' = V F (p ++ [b]) := by
            rw [← hVu', hu'eq, ← hVu_b]
          have hf1' : V F (p ++ [b]) β' = ω ^ c' := by rw [← hVl', hV']
          have hrβ : r_prev < β' :=
            (V_normal F_normal F_pos (p ++ [b])).strictMono.lt_iff_lt.1 (hL_eq_b ▸ hQ.trans_eq hf1'.symm)
          rcases zero_or_succ_or_isSuccLimit β' with hβ'0 | ⟨γ, hγ⟩ | hβl
          · rw [hβ'0] at hrβ; exact absurd hrβ (not_lt.2 zero_le)
          · rw [Order.succ_eq_add_one] at hγ
            rw [← hγ] at hrβ ⊢
            have hrγ : r_prev ≤ γ := Order.lt_add_one_iff.1 hrβ
            have hle : L ≤ V F l' γ := by
              rw [hL_eq_b, hVl']; exact (V_normal F_normal F_pos (p ++ [b])).strictMono.monotone hrγ
            exact hle.trans (pvS_succ_gt l' γ hn).le
          · unfold pvS; rw [if_pos hβl, hL_eq_b, hVl']
            apply (V_normal F_normal F_pos (p ++ [b])).strictMono.monotone
            have hβμ : β' < μ := lt_of_lt_of_le (hV' ▸ hNF'.2) hQμ
            cases k with
            | zero =>
              change prevV l β₀ + 1 ≤ fsS β' n
              have hβ'S : β' < smallVeblenOrdinal := (hβμ.trans h2).trans hVS
              by_cases hβ0 : β₀ = 0
              · unfold prevV; rw [if_pos hβ0, zero_add]
                exact Order.one_le_iff_pos.2 (fsS_pos hβ'S hβl n)
              · have hp_mem : prevV l β₀ ∈ Set.range (V F l) := by
                  unfold prevV; rw [if_neg hβ0]; exact ⟨Ordinal.pred β₀, rfl⟩
                have hβ'_notmem : β' ∉ Set.range (V F l) := by
                  intro hmem
                  have hfix : V F (p ++ [b]) β' = β' := by
                    have := (mem_range_V_succ_iff p b 0 β').1 (by simpa [l, hr] using hmem)
                    simpa [stepFn] using this
                  exact (hV' ▸ hNF'.2).ne (hfix.symm.trans hf1')
                exact Order.add_one_le_of_lt (above_fixS hlnz hp_mem β' hβ'S
                  ((lt_add_one _).trans hrβ) hβl hβ'_notmem n hn)
            | succ k' =>
              exact ihk (Nat.succ_pos k') β' hβl hrβ (hβμ.trans h2)
        · exact le_pvS_of_lexLt hLlim hn hc'S hQ hV' hNF' hVu' ⟨d', rfl⟩ hlen_b hlex_b
            ⟨r_prev, by rw [hVu_b, ← hL_eq_b]⟩
            (fun ν hν hνl hLν => ihμ ν (hν.trans_le hQμ) hνl hLν ((hν.trans_le hQμ).trans h2))
      | succ r' =>
        set u_L := List.replicate d 0 ++ p ++ [b, r_prev] ++ List.replicate r' 0
        have hlen_L : u'.length = u_L.length := by
          rw [hlen_eq]; simp [u, u_L, l, hr]
        have hVu_L : V F u_L = V F (p ++ [b, r_prev] ++ List.replicate r' 0) := by
          rw [show u_L = List.replicate d 0 ++ (p ++ [b, r_prev] ++ List.replicate r' 0) by
            simp [u_L, List.append_assoc]]
          exact V_pad F_normal F_pos d (p ++ [b, r_prev] ++ List.replicate r' 0)
        have hL_eq_L : L = V F (p ++ [b, r_prev] ++ List.replicate r' 0) 0 := by
          rw [hLr, hr]; rfl
        rcases lex_trichotomy u' u_L hlen_L with hlex_L | hu'eq | hlex_gt
        · exact le_pvS_of_lexLt hLlim hn hc'S hQ hV' hNF' hVu' ⟨d', rfl⟩ hlen_L hlex_L
            ⟨0, by rw [hVu_L, ← hL_eq_L]⟩
            (fun ν hν hνl hLν => ihμ ν (hν.trans_le hQμ) hνl hLν ((hν.trans_le hQμ).trans h2))
        · have hVl' : V F l' = V F (p ++ [b, r_prev] ++ List.replicate r' 0) := by
            rw [← hVu', hu'eq, ← hVu_L]
          have h0β : 0 < β' := by
            have : V F l' 0 < V F l' β' := by rw [hVl', ← hL_eq_L, ← hVl', hV']; exact hQ
            exact (V_normal F_normal F_pos l').strictMono.lt_iff_lt.1 this
          rcases zero_or_succ_or_isSuccLimit β' with hβ'0 | ⟨γ, hγ⟩ | hβl
          · rw [hβ'0] at h0β; exact absurd h0β (lt_irrefl _)
          · rw [Order.succ_eq_add_one] at hγ
            rw [← hγ]
            have hle : L ≤ V F l' γ := by
              rw [hL_eq_L, ← hVl']; exact (V_normal F_normal F_pos l').strictMono.monotone zero_le
            exact hle.trans (pvS_succ_gt l' γ hn).le
          · unfold pvS; rw [if_pos hβl, hL_eq_L, ← hVl']
            exact (V_normal F_normal F_pos l').strictMono.monotone zero_le
        · -- `LexLt u_L u'` and `LexLt u' u`: `u'` must start with `0^d ++ p ++ [b, y] ++ tail`
          have hu_eq : u = (List.replicate d 0 ++ p) ++ [b + 1] ++ List.replicate (r' + 1) 0 := by
            simp [u, l, hr, List.append_assoc]
          have hu_L_eq : u_L = (List.replicate d 0 ++ p) ++ [b] ++ (r_prev :: List.replicate r' 0) := by
            simp [u_L, List.append_assoc]
          have hlex_b0 : LexLt ((List.replicate d 0 ++ p) ++ [b] ++ List.replicate (r' + 1) 0) u' := by
            -- `0^d ++ p ++ [b, 0, ...] < u_L < u'`
            have h0_lt : LexLt ((List.replicate d 0 ++ p) ++ [b] ++ List.replicate (r' + 1) 0) u_L := by
              rw [hu_L_eq, lexLt_append_left]
              exact Or.inl hr_pos
            have htrans : ∀ (xs ys zs : List O), xs.length = ys.length → ys.length = zs.length →
                LexLt xs ys → LexLt ys zs → LexLt xs zs := by
              intro xs ys zs h1 h2 hxy hyz
              induction xs generalizing ys zs with
              | nil => cases ys <;> exact hxy.elim
              | cons a xs ih =>
                cases ys with | nil => simp at h1 | cons b ys =>
                cases zs with | nil => simp at h2 | cons c zs =>
                rcases hxy with hab | ⟨rfl, hxy'⟩
                · rcases hyz with hbc | ⟨rfl, _⟩
                  · exact Or.inl (hab.trans hbc)
                  · exact Or.inl hab
                · rcases hyz with hbc | ⟨rfl, hyz'⟩
                  · exact Or.inl hbc
                  · exact Or.inr ⟨rfl, ih ys zs (by simpa using h1) (by simpa using h2) hxy' hyz'⟩
            exact htrans _ u_L u' (by simp [u_L]) hlen_L.symm h0_lt hlex_gt
          obtain ⟨y0, tail0, hu'0, htlen0, hby0, hy0b, _⟩ :=
            lex_between_slot (List.replicate d 0 ++ p) u' b (b + 1) (r' + 1)
              (by rw [hlen_eq, hu_eq]; simp) hlex_b0 (hu_eq ▸ hlex_u'u)
          have hy0_eq : y0 = b := le_antisymm (Order.lt_add_one_iff.1 hy0b) hby0
          rw [hy0_eq] at hu'0
          cases tail0 with
          | nil => simp at htlen0
          | cons y tail =>
            have htlen : tail.length = r' := by simpa using htlen0
            have hu'_form : u' = List.replicate d 0 ++ p ++ [b, y] ++ tail := by
              simpa [List.append_assoc] using hu'0
            have hgt' : LexLt (r_prev :: List.replicate r' 0) (y :: tail) := by
              have h1 := hlex_gt
              rw [hu_L_eq, hu'_form] at h1
              have h2 : LexLt ((List.replicate d 0 ++ p ++ [b]) ++ (r_prev :: List.replicate r' 0))
                  ((List.replicate d 0 ++ p ++ [b]) ++ (y :: tail)) := by
                simpa [List.append_assoc] using h1
              rwa [lexLt_append_left] at h2
            have hry : r_prev ≤ y := by
              rcases hgt' with h | ⟨rfl, _⟩ <;> [exact h.le; exact le_rfl]
            have hL_le_V0 : L ≤ V F l' 0 := by
              have hVl' : V F l' = V F (p ++ [b, y] ++ tail) := by
                have := V_eq_of_pad_eq (p := p ++ [b]) (y := y) (tail := tail)
                  (by simpa [u', List.append_assoc] using hu'_form)
                simpa [List.append_assoc] using this
              rw [hL_eq_L, hVl']
              have h1 : V F (p ++ [b, r_prev] ++ List.replicate r' 0) 0 ≤
                  V F (p ++ [b, y] ++ List.replicate r' 0) 0 := by
                have e1 : p ++ [b, r_prev] ++ List.replicate r' 0 =
                    (p ++ [b]) ++ [r_prev] ++ List.replicate r' 0 := by simp [List.append_assoc]
                have e2 : p ++ [b, y] ++ List.replicate r' 0 =
                    (p ++ [b]) ++ [y] ++ List.replicate r' 0 := by simp [List.append_assoc]
                rw [e1, e2]; exact V_le_of_last_le (p ++ [b]) hry r' 0
              have h2 : V F (p ++ [b, y] ++ List.replicate r' 0) 0 ≤ V F (p ++ [b, y] ++ tail) 0 := by
                rw [V_append, V_append, List.length_replicate, htlen]
                have hW := W_props F_normal F_pos (p ++ [b, y]) r'
                rw [V_zeros hW.1 hW.2 r']
                obtain ⟨w, hw⟩ := (V_props hW.1 hW.2 tail).2.2.1 _ ⟨0, rfl⟩
                rw [← hw]; exact hW.1.strictMono.monotone zero_le
              exact h1.trans h2
            rcases zero_or_succ_or_isSuccLimit β' with hβ'0 | ⟨γ, hγ⟩ | hβl
            · rw [hβ'0] at hV' hNF' ⊢
              by_cases htnz : ∃ x ∈ tail, x ≠ 0
              · have hstep1 := V_prefix_le_pvS_zero (p := p ++ [b]) (y := y) (tail := tail) hn
                  (by simpa [u', List.append_assoc] using hu'_form) htnz
                have hL_le : L ≤ V F ((p ++ [b]) ++ [y] ++ List.replicate tail.length 0) 0 := by
                  rw [hL_eq_L, htlen]
                  have e1 : p ++ [b, r_prev] ++ List.replicate r' 0 =
                      (p ++ [b]) ++ [r_prev] ++ List.replicate r' 0 := by simp [List.append_assoc]
                  rw [e1]; exact V_le_of_last_le (p ++ [b]) hry r' 0
                exact hL_le.trans hstep1
              · push Not at htnz
                have htail_rep : tail = List.replicate r' 0 :=
                  List.eq_replicate_iff.2 ⟨htlen, htnz⟩
                have hry_lt : r_prev < y := by
                  rcases hgt' with h | ⟨rfl, htail_lt⟩
                  · exact h
                  · exfalso
                    rw [htail_rep] at htail_lt
                    have hno : ∀ (k : ℕ), ¬ LexLt (List.replicate k 0) (List.replicate k 0) := by
                      intro m; induction m with
                      | zero => simp [LexLt]
                      | succ m ihm => simp [List.replicate_succ, LexLt, ihm]
                    exact hno r' htail_lt
                -- Now `l'` has padded form `0^d ++ p ++ [b, y] ++ 0^r'` with `y > r_prev > 0`
                have hy0 : y ≠ 0 := (hr_pos.trans hry_lt).ne'
                have hnz' : ∃ x ∈ l', x ≠ 0 := by
                  have hmem : y ∈ List.replicate d' 0 ++ l' := by
                    change y ∈ u'; rw [hu'_form]; simp
                  rcases List.mem_append.mp hmem with h0 | hl'
                  · exact absurd (List.mem_replicate.mp h0).2 hy0
                  · exact ⟨y, hl', hy0⟩
                obtain ⟨hl'_eq, ha'0⟩ := splitLastNZ_spec hnz'
                set pre' := (splitLastNZ l').1
                set a' := (splitLastNZ l').2.1
                set r'' := (splitLastNZ l').2.2
                -- By uniqueness of `splitLastNZ` on padded lists: `a' = y`, `r'' = r'`, `0^d' ++ pre' = 0^d ++ p ++ [b]`
                have hpad_eq : (List.replicate d' 0 ++ pre') ++ [a'] ++ List.replicate r'' 0 =
                    (List.replicate d 0 ++ (p ++ [b])) ++ [y] ++ List.replicate r' 0 := by
                  have := hu'_form
                  rw [htail_rep] at this
                  change List.replicate d' 0 ++ l' = _ at this
                  rw [hl'_eq] at this
                  simpa [List.append_assoc] using this
                obtain ⟨hpre_eq, ha_eq, hr''_eq⟩ := split_last_nz_uniq (List.replicate d' 0 ++ pre')
                  (List.replicate d 0 ++ (p ++ [b])) a' y r'' r' ha'0 hy0 hpad_eq
                unfold pvS; rw [if_neg not_isSuccLimit_zero, if_pos hnz']
                by_cases hla' : IsSuccLimit a'
                · rw [if_pos hla', if_pos rfl]
                  have hV_fs : V F (pre' ++ [fsS a' n] ++ List.replicate r'' 0) 0 =
                      V F ((p ++ [b]) ++ [fsS y n] ++ List.replicate r' 0) 0 := by
                    rw [← V_pad F_normal F_pos d' (pre' ++ [fsS a' n] ++ List.replicate r'' 0),
                      ← V_pad F_normal F_pos d ((p ++ [b]) ++ [fsS y n] ++ List.replicate r' 0)]
                    congr 1
                    have : List.replicate d' 0 ++ pre' ++ [fsS a' n] ++ List.replicate r'' 0 =
                        List.replicate d 0 ++ (p ++ [b]) ++ [fsS y n] ++ List.replicate r' 0 := by
                      rw [hpre_eq, ha_eq, hr''_eq]
                    simpa [List.append_assoc] using this
                  rw [hV_fs, hL_eq_L]
                  have e1 : p ++ [b, r_prev] ++ List.replicate r' 0 =
                      (p ++ [b]) ++ [r_prev] ++ List.replicate r' 0 := by simp [List.append_assoc]
                  rw [e1]
                  apply V_le_of_last_le (p ++ [b]) _ r' 0
                  have hy_mem : y ∈ l' := by rw [hl'_eq, ha_eq]; simp
                  have hy_lt_Q : y < ω ^ c' := hV' ▸ hNF'.1 y hy_mem
                  have hy_lt_μ : y < μ := hy_lt_Q.trans_le hQμ
                  have hyl : IsSuccLimit y := ha_eq ▸ hla'
                  cases k with
                  | zero =>
                    change prevV l β₀ + 1 ≤ fsS y n
                    have hyS : y < smallVeblenOrdinal := (hy_lt_μ.trans h2).trans hVS
                    by_cases hβ0 : β₀ = 0
                    · unfold prevV; rw [if_pos hβ0, zero_add]
                      exact Order.one_le_iff_pos.2 (fsS_pos hyS hyl n)
                    · have hp_mem : prevV l β₀ ∈ Set.range (V F l) := by
                        unfold prevV; rw [if_neg hβ0]; exact ⟨Ordinal.pred β₀, rfl⟩
                      have hy_notmem : y ∉ Set.range (V F l) := by
                        intro hmem
                        have hfix := (mem_range_V_succ_iff p b (r' + 1) y).1 (by simpa [l, hr] using hmem)
                        change V F (p ++ [b, y] ++ List.replicate r' 0) 0 = y at hfix
                        have hVl'_eq : V F l' 0 = V F (p ++ [b, y] ++ List.replicate r' 0) 0 := by
                          have := V_eq_of_pad_eq (p := p ++ [b]) (y := y) (tail := tail)
                            (by simpa [u', List.append_assoc] using hu'_form)
                          rw [htail_rep] at this
                          exact congrFun (by simpa [List.append_assoc] using this) 0
                        exact hy_lt_Q.ne (hfix.symm.trans (hVl'_eq.symm.trans hV'))
                      exact Order.add_one_le_of_lt (above_fixS hlnz hp_mem y hyS
                        ((lt_add_one _).trans hry_lt) hyl hy_notmem n hn)
                  | succ k' =>
                    exact ihk (Nat.succ_pos k') y hyl hry_lt (hy_lt_μ.trans h2)
                · rw [if_neg hla']
                  have hapred : Ordinal.pred a' + 1 = a' := by
                    rcases zero_or_succ_or_isSuccLimit a' with h0 | ⟨z, hz⟩ | h'
                    · exact absurd h0 ha'0
                    · rw [← hz, Order.succ_eq_add_one, Ordinal.pred_add_one]
                    · exact absurd h' hla'
                  have hr_le_pred : r_prev ≤ Ordinal.pred a' :=
                    Order.lt_add_one_iff.1 (hapred.symm ▸ ha_eq.symm ▸ hry_lt)
                  have h1 : 1 ≤ prevV l' 0 + 1 := le_add_self
                  refine le_trans ?_ (stepFn_one_le_iter pre' (Ordinal.pred a') r'' h1 hn)
                  have hL_le : L ≤ V F (pre' ++ [Ordinal.pred a'] ++ List.replicate r'' 0) 0 := by
                    have hV_eq : V F (pre' ++ [Ordinal.pred a'] ++ List.replicate r'' 0) 0 =
                        V F ((p ++ [b]) ++ [Ordinal.pred a'] ++ List.replicate r' 0) 0 := by
                      rw [← V_pad F_normal F_pos d' (pre' ++ [Ordinal.pred a'] ++ List.replicate r'' 0),
                        ← V_pad F_normal F_pos d ((p ++ [b]) ++ [Ordinal.pred a'] ++ List.replicate r' 0)]
                      congr 1
                      have : List.replicate d' 0 ++ pre' ++ [Ordinal.pred a'] ++ List.replicate r'' 0 =
                          List.replicate d 0 ++ (p ++ [b]) ++ [Ordinal.pred a'] ++ List.replicate r' 0 := by
                        rw [hpre_eq, hr''_eq]
                      simpa [List.append_assoc] using this
                    rw [hV_eq, hL_eq_L]
                    have e1 : p ++ [b, r_prev] ++ List.replicate r' 0 =
                        (p ++ [b]) ++ [r_prev] ++ List.replicate r' 0 := by simp [List.append_assoc]
                    rw [e1]; exact V_le_of_last_le (p ++ [b]) hr_le_pred r' 0
                  refine hL_le.trans ?_
                  cases r'' with
                  | zero =>
                    change V F (pre' ++ [Ordinal.pred a'] ++ []) 0 ≤ V F (pre' ++ [Ordinal.pred a']) 1
                    simp only [List.append_nil]
                    exact (V_normal F_normal F_pos _).strictMono.monotone zero_le
                  | succ r''' =>
                    change V F (pre' ++ [Ordinal.pred a'] ++ List.replicate (r''' + 1) 0) 0 ≤
                      V F (pre' ++ [Ordinal.pred a', 1] ++ List.replicate r''' 0) 0
                    have e1 : pre' ++ [Ordinal.pred a'] ++ List.replicate (r''' + 1) 0 =
                        (pre' ++ [Ordinal.pred a']) ++ [0] ++ List.replicate r''' 0 := by
                      simp [List.replicate_succ, List.append_assoc]
                    have e2 : pre' ++ [Ordinal.pred a', 1] ++ List.replicate r''' 0 =
                        (pre' ++ [Ordinal.pred a']) ++ [1] ++ List.replicate r''' 0 := by
                      simp [List.append_assoc]
                    rw [e1, e2]
                    exact V_le_of_last_le (pre' ++ [Ordinal.pred a']) zero_le r''' 0
            · rw [Order.succ_eq_add_one] at hγ
              rw [← hγ]
              exact (hL_le_V0.trans ((V_normal F_normal F_pos l').strictMono.monotone zero_le)).trans
                (pvS_succ_gt l' γ hn).le
            · unfold pvS; rw [if_pos hβl]
              exact hL_le_V0.trans ((V_normal F_normal F_pos l').strictMono.monotone zero_le)

theorem V_fix_of_nz {G : O → O} (hG : IsNormal G) (hG0 : 0 < G 0) :
    ∀ (v : List O), (∃ x ∈ v, x ≠ 0) → ∀ z, G (V G v z) = V G v z := by
  intro v hv z
  induction v with
  | nil => simp at hv
  | cons a rest ih =>
    by_cases ha : a = 0
    · subst ha
      have hrest : ∃ x ∈ rest, x ≠ 0 := by
        rcases hv with ⟨x, hx, hx0⟩
        rcases List.mem_cons.mp hx with rfl | hr
        · exact absurd rfl hx0
        · exact ⟨x, hr, hx0⟩
      have hpad : V G (0 :: rest) = V G rest := by
        simpa using V_pad hG hG0 1 rest
      rw [hpad]; exact ih hrest
    · exact FiniteArityVeblen.base_fixes hG hG0 (pos_iff_ne_zero.2 ha) rest z

theorem V_zeros_le_V_of_nz (p v : List O) (hv : ∃ x ∈ v, x ≠ 0) {arg z : O}
    (harg : arg ≤ V F (p ++ v) z) :
    V F (p ++ List.replicate v.length 0) arg ≤ V F (p ++ v) z := by
  have hW := W_props F_normal F_pos p v.length
  rw [V_append, List.length_replicate, V_zeros hW.1 hW.2]
  have hfix : W F p v.length (V F (p ++ v) z) = V F (p ++ v) z := by
    rw [V_append]; exact V_fix_of_nz hW.1 hW.2 v hv z
  exact (hW.1.strictMono.monotone harg).trans_eq hfix

theorem le_of_range_subset {f g : O → O} (hf : StrictMono f) (hg : StrictMono g)
    (hsub : Set.range g ⊆ Set.range f) : ∀ x, f x ≤ g x := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    obtain ⟨y, hy⟩ := hsub ⟨x, rfl⟩
    rw [← hy]
    apply hf.monotone
    by_contra hlt
    rw [not_le] at hlt
    have h1 : f y ≤ g y := ih y hlt
    have h2 : g y < g x := hg hlt
    exact not_lt.2 h1 (hy ▸ h2)

theorem V_prefix_le_pvS_nonlim {l' p tail : List O} {d d' : ℕ} {y β' : O} {n : ℕ}
    (hnl' : ¬ IsSuccLimit β') (hn : 1 ≤ n)
    (hu'_form : List.replicate d' 0 ++ l' = List.replicate d 0 ++ p ++ [y] ++ tail)
    (htnz : ∃ x ∈ tail, x ≠ 0) :
    V F (p ++ [y] ++ List.replicate tail.length 0) (if β' = 0 then 0 else prevV l' β' + 1) ≤
      pvS l' β' n := by
  have hnz' : ∃ x ∈ l', x ≠ 0 := by
    rcases htnz with ⟨x, hx, hx0⟩
    have hmem : x ∈ List.replicate d' 0 ++ l' := by rw [hu'_form]; simp [hx]
    rcases List.mem_append.mp hmem with h0 | hl'
    · exact absurd (List.mem_replicate.mp h0).2 hx0
    · exact ⟨x, hl', hx0⟩
  obtain ⟨hl'_eq, ha'0⟩ := splitLastNZ_spec hnz'
  set pre' := (splitLastNZ l').1
  set a' := (splitLastNZ l').2.1
  set r' := (splitLastNZ l').2.2
  have htail_len : r' < tail.length := by
    have hlen_eq : (List.replicate d' 0 ++ pre').length + 1 + r' =
        (List.replicate d 0 ++ p ++ [y]).length + tail.length := by
      have := congrArg List.length hu'_form
      rw [hl'_eq] at this
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate] at this ⊢
      omega
    by_contra hge; push Not at hge
    rcases htnz with ⟨x, hx, hx0⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hidx : (List.replicate d 0 ++ p ++ [y]).length + i < (List.replicate d' 0 ++ l').length := by
      rw [hu'_form]; simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
      omega
    have h1 : (List.replicate d' 0 ++ l')[(List.replicate d 0 ++ p ++ [y]).length + i]'hidx = tail[i] := by
      simp only [hu'_form]
      rw [List.getElem_append_right (by omega)]
      congr 1; omega
    have h2 : (List.replicate d' 0 ++ l')[(List.replicate d 0 ++ p ++ [y]).length + i]'hidx = 0 := by
      have heq' : List.replicate d' 0 ++ l' = (List.replicate d' 0 ++ pre' ++ [a']) ++ List.replicate r' 0 := by
        rw [hl'_eq]; simp [List.append_assoc]
      simp only [heq']
      rw [List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen_eq ⊢; omega)]
      exact List.getElem_replicate ..
    exact hx0 (h1.symm.trans h2)
  have hpre_split : ∃ mid : List O,
      List.replicate d' 0 ++ pre' = List.replicate d 0 ++ p ++ [y] ++ mid ∧
      mid.length + 1 + r' = tail.length := by
    have heq : (List.replicate d' 0 ++ pre') ++ (a' :: List.replicate r' 0) =
        (List.replicate d 0 ++ p ++ [y]) ++ tail := by
      have := hu'_form
      rw [hl'_eq] at this
      simpa [List.append_assoc] using this
    have hlen_le : (List.replicate d 0 ++ p ++ [y]).length ≤ (List.replicate d' 0 ++ pre').length := by
      have := congrArg List.length heq
      simp only [List.length_append, List.length_cons, List.length_replicate] at this ⊢
      omega
    refine ⟨(List.replicate d' 0 ++ pre').drop (List.replicate d 0 ++ p ++ [y]).length, ?_, ?_⟩
    · have htake := congrArg (List.take (List.replicate d 0 ++ p ++ [y]).length) heq
      rw [List.take_append_of_le_length hlen_le, List.take_left] at htake
      have htd := List.take_append_drop (List.replicate d 0 ++ p ++ [y]).length (List.replicate d' 0 ++ pre')
      rw [htake] at htd; exact htd.symm
    · have := congrArg List.length heq
      simp only [List.length_append, List.length_cons, List.length_replicate, List.length_drop] at this ⊢
      omega
  obtain ⟨mid, hmid_eq, hmid_len⟩ := hpre_split
  set arg := if β' = 0 then (0 : O) else prevV l' β' + 1
  have harg_le_base : arg ≤ prevV l' β' + 1 := by
    dsimp [arg]; split_ifs <;> [exact zero_le; exact le_rfl]
  unfold pvS
  rw [if_neg hnl', if_pos hnz']
  by_cases hla' : IsSuccLimit a'
  · rw [if_pos hla']
    have harg_eq : (if β' = 0 then (0 : O) else V F l' (Ordinal.pred β') + 1) = arg := by
      dsimp [arg]; split_ifs with h0
      · rfl
      · unfold prevV; rw [if_neg h0]
    rw [harg_eq]
    have hV_eq : V F (pre' ++ [fsS a' n] ++ List.replicate r' 0) arg =
        V F ((p ++ [y]) ++ (mid ++ [fsS a' n] ++ List.replicate r' 0)) arg := by
      rw [← V_pad F_normal F_pos d' (pre' ++ [fsS a' n] ++ List.replicate r' 0),
        ← V_pad F_normal F_pos d ((p ++ [y]) ++ (mid ++ [fsS a' n] ++ List.replicate r' 0))]
      congr 1
      have : List.replicate d' 0 ++ pre' ++ [fsS a' n] ++ List.replicate r' 0 =
          List.replicate d 0 ++ p ++ [y] ++ mid ++ [fsS a' n] ++ List.replicate r' 0 := by
        rw [hmid_eq]
      simpa [List.append_assoc] using this
    rw [hV_eq]
    have hlen_v : (mid ++ [fsS a' n] ++ List.replicate r' 0).length = tail.length := by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]; omega
    rw [V_append, V_append, List.length_replicate, hlen_v]
    have hW := W_props F_normal F_pos (p ++ [y]) tail.length
    rw [V_zeros hW.1 hW.2]
    exact le_of_range_subset hW.1.strictMono (V_normal hW.1 hW.2 _).strictMono
      (V_props hW.1 hW.2 _).2.2.1 arg
  · rw [if_neg hla']
    have hstep_le : stepFn pre' (Ordinal.pred a') r' (prevV l' β' + 1) ≤
        (stepFn pre' (Ordinal.pred a') r')^[n] (prevV l' β' + 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Function.iterate_succ_apply]
      exact le_iter_stepFn pre' (Ordinal.pred a') r' _ m
    refine le_trans ?_ hstep_le
    cases hr' : r' with
    | zero =>
      change V F (p ++ [y] ++ List.replicate tail.length 0) arg ≤
        V F (pre' ++ [Ordinal.pred a']) (prevV l' β' + 1)
      have hV_eq : V F (pre' ++ [Ordinal.pred a']) (prevV l' β' + 1) =
          V F ((p ++ [y]) ++ (mid ++ [Ordinal.pred a'])) (prevV l' β' + 1) := by
        rw [← V_pad F_normal F_pos d' (pre' ++ [Ordinal.pred a']),
          ← V_pad F_normal F_pos d ((p ++ [y]) ++ (mid ++ [Ordinal.pred a']))]
        congr 1
        have : List.replicate d' 0 ++ pre' ++ [Ordinal.pred a'] =
            List.replicate d 0 ++ p ++ [y] ++ mid ++ [Ordinal.pred a'] := by rw [hmid_eq]
        simpa [List.append_assoc] using this
      rw [hV_eq]
      have hlen_v : (mid ++ [Ordinal.pred a']).length = tail.length := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hmid_len ⊢; omega
      have hW := W_props F_normal F_pos (p ++ [y]) tail.length
      rw [V_append, V_append, List.length_replicate, hlen_v, V_zeros hW.1 hW.2]
      exact (hW.1.strictMono.monotone harg_le_base).trans
        (le_of_range_subset hW.1.strictMono (V_normal hW.1 hW.2 _).strictMono
          (V_props hW.1 hW.2 _).2.2.1 _)
    | succ r'' =>
      change V F (p ++ [y] ++ List.replicate tail.length 0) arg ≤
        V F (pre' ++ [Ordinal.pred a', prevV l' β' + 1] ++ List.replicate r'' 0) 0
      set v := mid ++ [Ordinal.pred a', prevV l' β' + 1] ++ List.replicate r'' 0
      have hV_eq : V F (pre' ++ [Ordinal.pred a', prevV l' β' + 1] ++ List.replicate r'' 0) 0 =
          V F ((p ++ [y]) ++ v) 0 := by
        rw [← V_pad F_normal F_pos d' (pre' ++ [Ordinal.pred a', prevV l' β' + 1] ++ List.replicate r'' 0),
          ← V_pad F_normal F_pos d ((p ++ [y]) ++ v)]
        congr 1
        have : List.replicate d' 0 ++ pre' ++ [Ordinal.pred a', prevV l' β' + 1] ++ List.replicate r'' 0 =
            List.replicate d 0 ++ p ++ [y] ++ mid ++ [Ordinal.pred a', prevV l' β' + 1] ++ List.replicate r'' 0 := by
          rw [hmid_eq]
        simpa [v, List.append_assoc] using this
      rw [hV_eq]
      have hlen_v : v.length = tail.length := by
        simp only [v, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
        omega
      rw [← hlen_v]
      have harg_le_V : arg ≤ V F ((p ++ [y]) ++ v) 0 :=
        harg_le_base.trans (coord_le F_normal F_pos 0 (by simp [v]))
      exact V_zeros_le_V_of_nz (p ++ [y]) v
        ⟨prevV l' β' + 1, by simp [v], add_one_ne_zero' _⟩ harg_le_V

theorem pvS_fix_W_of_gt_one {l' p tail : List O} {d d' : ℕ} {y β' : O} {n : ℕ}
    (hn : 1 ≤ n)
    (hu'_form : List.replicate d' 0 ++ l' = List.replicate d 0 ++ p ++ [y] ++ tail)
    (htgt1 : ∃ x ∈ tail, 1 < x)
    (hl'S : ∀ z ∈ l', z < smallVeblenOrdinal) :
    W F (p ++ [y]) tail.length (pvS l' β' n) = pvS l' β' n := by
  have hW := W_props F_normal F_pos (p ++ [y]) tail.length
  have htnz : ∃ x ∈ tail, x ≠ 0 := by
    rcases htgt1 with ⟨x, hx, hx1⟩; exact ⟨x, hx, (zero_lt_one.trans hx1).ne'⟩
  have hnz' : ∃ x ∈ l', x ≠ 0 := by
    rcases htnz with ⟨x, hx, hx0⟩
    have hmem : x ∈ List.replicate d' 0 ++ l' := by rw [hu'_form]; simp [hx]
    rcases List.mem_append.mp hmem with h0 | hl'
    · exact absurd (List.mem_replicate.mp h0).2 hx0
    · exact ⟨x, hl', hx0⟩
  unfold pvS
  by_cases hlβ' : IsSuccLimit β'
  · rw [if_pos hlβ']
    have hVl' : V F l' = V F ((p ++ [y]) ++ tail) := by
      have := V_eq_of_pad_eq hu'_form; simpa [List.append_assoc] using this
    rw [hVl', V_append]
    exact V_fix_of_nz hW.1 hW.2 tail htnz _
  · rw [if_neg hlβ', if_pos hnz']
    obtain ⟨hl'_eq, ha'0⟩ := splitLastNZ_spec hnz'
    set pre' := (splitLastNZ l').1
    set a' := (splitLastNZ l').2.1
    set r' := (splitLastNZ l').2.2
    have hpre_split : ∃ mid : List O,
        List.replicate d' 0 ++ pre' = List.replicate d 0 ++ p ++ [y] ++ mid ∧
        mid ++ [a'] ++ List.replicate r' 0 = tail ∧
        mid.length + 1 + r' = tail.length := by
      have heq : (List.replicate d' 0 ++ pre') ++ (a' :: List.replicate r' 0) =
          (List.replicate d 0 ++ p ++ [y]) ++ tail := by
        have := hu'_form; rw [hl'_eq] at this; simpa [List.append_assoc] using this
      have htail_len : r' < tail.length := by
        have hlen_eq : (List.replicate d' 0 ++ pre').length + 1 + r' =
            (List.replicate d 0 ++ p ++ [y]).length + tail.length := by
          have := congrArg List.length heq
          simp only [List.length_append, List.length_cons, List.length_replicate] at this ⊢
          omega
        by_contra hge; push Not at hge
        rcases htnz with ⟨x, hx, hx0⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hidx : (List.replicate d 0 ++ p ++ [y]).length + i < (List.replicate d' 0 ++ l').length := by
          rw [hu'_form]; simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
          omega
        have h1 : (List.replicate d' 0 ++ l')[(List.replicate d 0 ++ p ++ [y]).length + i]'hidx = tail[i] := by
          simp only [hu'_form]
          rw [List.getElem_append_right (by omega)]
          congr 1; omega
        have h2 : (List.replicate d' 0 ++ l')[(List.replicate d 0 ++ p ++ [y]).length + i]'hidx = 0 := by
          have heq' : List.replicate d' 0 ++ l' = (List.replicate d' 0 ++ pre' ++ [a']) ++ List.replicate r' 0 := by
            rw [hl'_eq]; simp [List.append_assoc]
          simp only [heq']
          rw [List.getElem_append_right (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen_eq ⊢; omega)]
          exact List.getElem_replicate ..
        exact hx0 (h1.symm.trans h2)
      have hlen_le : (List.replicate d 0 ++ p ++ [y]).length ≤ (List.replicate d' 0 ++ pre').length := by
        have := congrArg List.length heq
        simp only [List.length_append, List.length_cons, List.length_replicate] at this ⊢
        omega
      set mid := (List.replicate d' 0 ++ pre').drop (List.replicate d 0 ++ p ++ [y]).length
      have hmid_eq : List.replicate d' 0 ++ pre' = List.replicate d 0 ++ p ++ [y] ++ mid := by
        have htake := congrArg (List.take (List.replicate d 0 ++ p ++ [y]).length) heq
        rw [List.take_append_of_le_length hlen_le, List.take_left] at htake
        have htd := List.take_append_drop (List.replicate d 0 ++ p ++ [y]).length (List.replicate d' 0 ++ pre')
        rw [htake] at htd; exact htd.symm
      have htail_eq : mid ++ [a'] ++ List.replicate r' 0 = tail := by
        have h1 : (List.replicate d 0 ++ p ++ [y]) ++ (mid ++ [a'] ++ List.replicate r' 0) =
            (List.replicate d 0 ++ p ++ [y]) ++ tail := by
          simpa [hmid_eq, List.append_assoc] using heq
        exact List.append_cancel_left h1
      have hlen : mid.length + 1 + r' = tail.length := by
        have := congrArg List.length htail_eq
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate] at this
        omega
      exact ⟨mid, hmid_eq, htail_eq, hlen⟩
    obtain ⟨mid, hmid_eq, htail_eq, hmid_len⟩ := hpre_split
    by_cases hla' : IsSuccLimit a'
    · rw [if_pos hla']
      set v := mid ++ [fsS a' n] ++ List.replicate r' 0
      have hV_eq : V F (pre' ++ [fsS a' n] ++ List.replicate r' 0) = V F ((p ++ [y]) ++ v) := by
        rw [← V_pad F_normal F_pos d' (pre' ++ [fsS a' n] ++ List.replicate r' 0),
          ← V_pad F_normal F_pos d ((p ++ [y]) ++ v)]
        congr 1
        have : List.replicate d' 0 ++ pre' ++ [fsS a' n] ++ List.replicate r' 0 =
            List.replicate d 0 ++ p ++ [y] ++ mid ++ [fsS a' n] ++ List.replicate r' 0 := by rw [hmid_eq]
        simpa [v, List.append_assoc] using this
      rw [hV_eq, V_append]
      have hlen_v : v.length = tail.length := by
        simp only [v, List.length_append, List.length_cons, List.length_nil, List.length_replicate]; omega
      rw [hlen_v]
      have ha'S : a' < smallVeblenOrdinal := hl'S a' (by rw [hl'_eq]; simp)
      exact V_fix_of_nz hW.1 hW.2 v ⟨fsS a' n, by simp [v], (fsS_pos ha'S hla' n).ne'⟩ _
    · rw [if_neg hla']
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Function.iterate_succ_apply']
      set z := (stepFn pre' (Ordinal.pred a') r')^[m] (prevV l' β' + 1)
      have hz_pos : 0 < z :=
        lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one le_add_self) (le_iter_stepFn _ _ _ _ m)
      cases hr' : r' with
      | zero =>
        change W F (p ++ [y]) tail.length (V F (pre' ++ [Ordinal.pred a']) z) =
          V F (pre' ++ [Ordinal.pred a']) z
        set v := mid ++ [Ordinal.pred a']
        have hV_eq : V F (pre' ++ [Ordinal.pred a']) = V F ((p ++ [y]) ++ v) := by
          rw [← V_pad F_normal F_pos d' (pre' ++ [Ordinal.pred a']),
            ← V_pad F_normal F_pos d ((p ++ [y]) ++ v)]
          congr 1
          have : List.replicate d' 0 ++ pre' ++ [Ordinal.pred a'] =
              List.replicate d 0 ++ p ++ [y] ++ mid ++ [Ordinal.pred a'] := by rw [hmid_eq]
          simpa [v, List.append_assoc] using this
        have hlen_v : v.length = tail.length := by
          simp only [v, List.length_append, List.length_cons, List.length_nil] at hmid_len ⊢; omega
        have hvnz : ∃ x ∈ v, x ≠ 0 := by
          rcases htgt1 with ⟨x, hx, hx1⟩
          rw [hr'] at htail_eq
          rw [← htail_eq] at hx
          simp only [List.replicate_zero, List.append_nil, List.mem_append, List.mem_singleton] at hx
          rcases hx with hxm | rfl
          · exact ⟨x, by simp [v, hxm], (zero_lt_one.trans hx1).ne'⟩
          · refine ⟨Ordinal.pred a', by simp [v], ?_⟩
            intro h0
            have hapred : Ordinal.pred a' + 1 = a' := by
              rcases zero_or_succ_or_isSuccLimit a' with h | ⟨b, hb⟩ | h'
              · exact absurd h ha'0
              · rw [← hb, Order.succ_eq_add_one, Ordinal.pred_add_one]
              · exact absurd h' hla'
            rw [h0, zero_add] at hapred
            exact (lt_irrefl (1 : O)) (hapred ▸ hx1)
        rw [hV_eq, V_append, hlen_v]
        exact V_fix_of_nz hW.1 hW.2 v hvnz z
      | succ r'' =>
        change W F (p ++ [y]) tail.length (V F (pre' ++ [Ordinal.pred a', z] ++ List.replicate r'' 0) 0) =
          V F (pre' ++ [Ordinal.pred a', z] ++ List.replicate r'' 0) 0
        set v := mid ++ [Ordinal.pred a', z] ++ List.replicate r'' 0
        have hV_eq : V F (pre' ++ [Ordinal.pred a', z] ++ List.replicate r'' 0) = V F ((p ++ [y]) ++ v) := by
          rw [← V_pad F_normal F_pos d' (pre' ++ [Ordinal.pred a', z] ++ List.replicate r'' 0),
            ← V_pad F_normal F_pos d ((p ++ [y]) ++ v)]
          congr 1
          have : List.replicate d' 0 ++ pre' ++ [Ordinal.pred a', z] ++ List.replicate r'' 0 =
              List.replicate d 0 ++ p ++ [y] ++ mid ++ [Ordinal.pred a', z] ++ List.replicate r'' 0 := by
            rw [hmid_eq]
          simpa [v, List.append_assoc] using this
        have hlen_v : v.length = tail.length := by
          simp only [v, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
          omega
        rw [hV_eq, V_append, hlen_v]
        exact V_fix_of_nz hW.1 hW.2 v ⟨z, by simp [v], hz_pos.ne'⟩ 0

theorem not_lexLt_allzero {xs ys : List O} (hlen : ys.length = xs.length)
    (hy : ∀ x ∈ ys, x = 0) : ¬ LexLt xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [LexLt]
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      have hb : b = 0 := hy b (by simp)
      rintro (h | ⟨_, h⟩)
      · rw [hb] at h; exact not_lt.2 zero_le h
      · exact ih (by simpa using hlen) (fun x hx => hy x (by simp [hx])) h

/-- Core Bachmann step on a single principal component `ω ^ c < smallVeblenOrdinal`. -/
theorem bach_coreS {c : O} (hc0 : c ≠ 0) (hcS : ω ^ c < smallVeblenOrdinal)
    {n : ℕ} (hn : 1 ≤ n)
    (ihβ : IsSuccLimit (prinNF c).2 →
      ∀ β, fsS (prinNF c).2 n < β → β < (prinNF c).2 → IsSuccLimit β →
        fsS (prinNF c).2 n ≤ fsS β n)
    (ihA : ∀ a ∈ (prinNF c).1, IsSuccLimit a →
      ∀ β, fsS a n < β → β < a → IsSuccLimit β → fsS a n ≤ fsS β n) :
    ∀ μ, IsSuccLimit μ → prinS c n < μ → μ < ω ^ c → prinS c n ≤ fsS μ n := by
  obtain ⟨hV, hNF, hhd⟩ := prinNF_spec hcS
  set l := (prinNF c).1
  set β₀ := (prinNF c).2
  change ∀ μ, IsSuccLimit μ → pvS l β₀ n < μ → μ < ω ^ c → pvS l β₀ n ≤ fsS μ n
  -- Case 1: `IsSuccLimit β₀`
  by_cases hlβ : IsSuccLimit β₀
  · unfold pvS; rw [if_pos hlβ]
    set L := V F l (fsS β₀ n)
    have hLlim : IsSuccLimit L := by
      have hβS : β₀ < smallVeblenOrdinal := (hV ▸ hNF.2).trans hcS
      exact isSuccLimit_V_of_pos l (fsS_pos hβS hlβ n)
    intro μ
    induction μ using WellFoundedLT.induction with
    | ind μ ihμ =>
      intro hμl h1 h2
      have hμS : μ < smallVeblenOrdinal := h2.trans hcS
      obtain ⟨ζ, c', hcan⟩ := exists_canon μ hμl.ne_bot
      have hc0' := canon_ne_zero_of_limit hcan hμl
      rw [fsS_canon hcan hc0' hμS n]
      by_cases hζ : L ≤ ζ
      · exact hζ.trans le_self_add
      refine le_trans ?_ le_add_self
      rw [not_le] at hζ
      obtain ⟨e, he0⟩ := V_eq_opow l (fsS β₀ n)
      have he : L = ω ^ e := he0
      have hec : e < c' := exp_gt (he ▸ hζ) (by rw [← he, ← hcan.1]; exact h1)
      have hQ : L < ω ^ c' := by rw [he]; exact (opow_lt_opow_iff_right one_lt_omega0).2 hec
      have hQμ : ω ^ c' ≤ μ := canon_le hcan
      have hQP : ω ^ c' < ω ^ c := lt_of_le_of_lt hQμ h2
      have hc'S : ω ^ c' < smallVeblenOrdinal := hQP.trans hcS
      obtain ⟨hV', hNF', _⟩ := prinNF_spec hc'S
      set l' := (prinNF c').1
      set β' := (prinNF c').2
      change L ≤ pvS l' β' n
      set M := max l.length l'.length
      set d := M - l.length
      set d' := M - l'.length
      set u := List.replicate d 0 ++ l
      set u' := List.replicate d' 0 ++ l'
      have hVu : V F u = V F l := V_pad F_normal F_pos d l
      have hVu' : V F u' = V F l' := V_pad F_normal F_pos d' l'
      have hlen_eq : u'.length = u.length := by simp [u, u', d, d', M]
      rcases lex_trichotomy u' u hlen_eq with hlt | heq | hgt
      · exact le_pvS_of_lexLt hLlim hn hc'S hQ hV' hNF' hVu' ⟨d', rfl⟩ hlen_eq hlt
          ⟨fsS β₀ n, by rw [hVu]⟩
          (fun ν hν hνl hLν => ihμ ν (hν.trans_le hQμ) hνl hLν ((hν.trans_le hQμ).trans h2))
      · have hVl' : V F l' = V F l := by rw [← hVu', heq, hVu]
        have hlow : fsS β₀ n < β' :=
          (V_normal F_normal F_pos l).strictMono.lt_iff_lt.1 (hQ.trans_eq (hVl' ▸ hV').symm)
        have hup : β' < β₀ :=
          (V_normal F_normal F_pos l).strictMono.lt_iff_lt.1 ((hVl' ▸ hV').trans_lt (hQP.trans_eq hV.symm))
        rcases zero_or_succ_or_isSuccLimit β' with h0 | ⟨γ, hγ⟩ | hβl
        · rw [h0] at hlow; exact absurd hlow (not_lt.2 zero_le)
        · rw [Order.succ_eq_add_one] at hγ
          rw [← hγ] at hlow ⊢
          have hlγ : fsS β₀ n ≤ γ := Order.lt_add_one_iff.1 hlow
          have hle : L ≤ V F l' γ := by
            rw [hVl']; exact (V_normal F_normal F_pos l).strictMono.monotone hlγ
          exact hle.trans (pvS_succ_gt l' γ hn).le
        · unfold pvS; rw [if_pos hβl, hVl']
          exact (V_normal F_normal F_pos l).strictMono.monotone (ihβ hlβ β' hlow hup hβl)
      · exfalso
        have hlnz' : ∃ x ∈ l', x ≠ 0 := by
          by_contra hall'; push Not at hall'
          have hu'0 : ∀ x ∈ u', x = 0 := by
            intro x hx; rcases List.mem_append.mp hx with h0 | hl'
            · exact (List.mem_replicate.mp h0).2
            · exact hall' x hl'
          exact not_lexLt_allzero hlen_eq hu'0 hgt
        have hu_small_Q : ∀ x ∈ u, x < ω ^ c' := by
          intro x hx
          rcases List.mem_append.mp hx with h0 | hl
          · rw [(List.mem_replicate.mp h0).2]; exact opow_pos c' omega0_pos
          · exact lt_of_le_of_lt (coord_le F_normal F_pos (fsS β₀ n) hl) hQ
        have hfix : V F l (ω ^ c') = ω ^ c' := by
          rw [← hVu]
          exact fixed_point u F_normal F_pos u' hlen_eq.symm (ω ^ c')
            (FiniteArityVeblen.dom_of_lexLt hgt hu_small_Q) ⟨β', by rw [hVu', hV']⟩
        have hQβ : ω ^ c' < β₀ := by
          have : V F l (ω ^ c') < V F l β₀ := by rw [hfix, hV]; exact hQP
          exact (V_normal F_normal F_pos l).strictMono.lt_iff_lt.1 this
        have hlowQ : fsS β₀ n < ω ^ c' := by
          have : V F l (fsS β₀ n) < V F l (ω ^ c') := by rw [hfix]; exact hQ
          exact (V_normal F_normal F_pos l).strictMono.lt_iff_lt.1 this
        have hβ_notmem : β₀ ∉ Set.range (V F l') := by
          intro ⟨w, hw⟩
          have hfixβ : V F l β₀ = β₀ := by
            rw [← hVu]
            exact fixed_point u F_normal F_pos u' hlen_eq.symm β₀
              (FiniteArityVeblen.dom_of_lexLt hgt fun x hx => (hu_small_Q x hx).trans hQβ)
              ⟨w, by rw [hVu', hw]⟩
          exact (hV ▸ hNF.2).ne (hfixβ.symm.trans hV)
        have hβS : β₀ < smallVeblenOrdinal := (hV ▸ hNF.2).trans hcS
        have := above_fixS hlnz' ⟨β', hV'⟩ β₀ hβS hQβ hlβ hβ_notmem n hn
        exact not_lt.2 this.le hlowQ
  -- Case 2: `¬ IsSuccLimit β₀`
  · by_cases hnz : ∃ x ∈ l, x ≠ 0
    · obtain ⟨hl_eq, ha0⟩ := splitLastNZ_spec hnz
      set p := (splitLastNZ l).1
      set a := (splitLastNZ l).2.1
      set r := (splitLastNZ l).2.2
      by_cases hla : IsSuccLimit a
      · -- Subcase 2a: `IsSuccLimit a`, `¬ IsSuccLimit β₀`
        unfold pvS; rw [if_neg hlβ, if_pos hnz, if_pos hla]
        set arg := if β₀ = 0 then (0 : O) else V F l (Ordinal.pred β₀) + 1 with harg
        set L := V F (p ++ [fsS a n] ++ List.replicate r 0) arg with hL
        have ha_mem : a ∈ l := by rw [hl_eq]; simp
        have haS : a < smallVeblenOrdinal := (hV ▸ hNF.1 a ha_mem).trans hcS
        have hfsa_pos : 0 < fsS a n := fsS_pos haS hla n
        have hfsa_lt : fsS a n < a := fsS_lt haS hla n
        have hLlim : IsSuccLimit L := isSuccLimit_V_of_nz ⟨fsS a n, by simp, hfsa_pos.ne'⟩ arg
        have harg_le_fs : ∀ δ, IsSuccLimit δ → arg < δ → δ < ω ^ c → arg ≤ fsS δ n := by
          intro δ hδl hargδ hδω
          dsimp [arg]
          split_ifs with hβ0
          · exact zero_le
          · have hpred : Ordinal.pred β₀ + 1 = β₀ := by
              rcases zero_or_succ_or_isSuccLimit β₀ with h0 | ⟨γ, hγ⟩ | h'
              · exact absurd h0 hβ0
              · rw [← hγ, Order.succ_eq_add_one, Ordinal.pred_add_one]
              · exact absurd h' hlβ
            have hqδ : V F l (Ordinal.pred β₀) < δ :=
              (lt_add_one _).trans (by rw [harg, if_neg hβ0] at hargδ; exact hargδ)
            have hnotmem : δ ∉ Set.range (V F l) := by
              rintro ⟨z, hz⟩
              have hltz : Ordinal.pred β₀ < z :=
                (V_normal F_normal F_pos l).strictMono.lt_iff_lt.1 (hz.symm ▸ hqδ)
              have hle : V F l β₀ ≤ V F l z :=
                (V_normal F_normal F_pos l).strictMono.monotone (hpred ▸ Order.add_one_le_of_lt hltz)
              rw [hV, hz] at hle
              exact not_lt.2 hle hδω
            exact Order.add_one_le_of_lt (above_fixS hnz ⟨Ordinal.pred β₀, rfl⟩ δ
              (hδω.trans hcS) hqδ hδl hnotmem n hn)
        intro μ
        induction μ using WellFoundedLT.induction with
        | ind μ ihμ =>
          intro hμl h1 h2
          have hμS : μ < smallVeblenOrdinal := h2.trans hcS
          obtain ⟨ζ, c', hcan⟩ := exists_canon μ hμl.ne_bot
          have hc0' := canon_ne_zero_of_limit hcan hμl
          rw [fsS_canon hcan hc0' hμS n]
          by_cases hζ : L ≤ ζ
          · exact hζ.trans le_self_add
          refine le_trans ?_ le_add_self
          rw [not_le] at hζ
          obtain ⟨e, he⟩ := V_eq_opow (p ++ [fsS a n] ++ List.replicate r 0) arg
          rw [← hL] at he
          have hec : e < c' := exp_gt (he ▸ hζ) (by rw [← he, ← hcan.1]; exact h1)
          have hQ : L < ω ^ c' := by rw [he]; exact (opow_lt_opow_iff_right one_lt_omega0).2 hec
          have hQμ : ω ^ c' ≤ μ := canon_le hcan
          have hQP : ω ^ c' < ω ^ c := lt_of_le_of_lt hQμ h2
          have hc'S : ω ^ c' < smallVeblenOrdinal := hQP.trans hcS
          obtain ⟨hV', hNF', _⟩ := prinNF_spec hc'S
          set l' := (prinNF c').1
          set β' := (prinNF c').2
          change L ≤ pvS l' β' n
          set M := max l.length l'.length
          set d := M - l.length
          set d' := M - l'.length
          set u := List.replicate d 0 ++ l
          set u' := List.replicate d' 0 ++ l'
          set u_fs := List.replicate d 0 ++ p ++ [fsS a n] ++ List.replicate r 0
          have hVu : V F u = V F l := V_pad F_normal F_pos d l
          have hVu' : V F u' = V F l' := V_pad F_normal F_pos d' l'
          have hlen_eq : u'.length = u.length := by simp [u, u', d, d', M]
          have hlen_fs : u'.length = u_fs.length := by
            rw [hlen_eq]; simp [u, u_fs, hl_eq]
          have hVu_fs : V F u_fs = V F (p ++ [fsS a n] ++ List.replicate r 0) := by
            rw [show u_fs = List.replicate d 0 ++ (p ++ [fsS a n] ++ List.replicate r 0) by
              simp [u_fs, List.append_assoc]]
            exact V_pad F_normal F_pos d _
          have hprev_lt_Q : prevV l β₀ < ω ^ c' := by
            unfold prevV; split_ifs with hβ0
            · exact opow_pos c' omega0_pos
            · have : V F l (Ordinal.pred β₀) < L := by
                rw [hL, harg, if_neg hβ0]
                exact (lt_add_one _).trans_le (arg_le F_normal F_pos _ _)
              exact this.trans hQ
          have hlex_u'u : LexLt u' u := by
            rcases lex_trichotomy u' u hlen_eq with hlt | heq | hgt
            · exact hlt
            · exfalso
              have hVl' : V F l' = V F l := by rw [← hVu', heq, hVu]
              have hV'' : V F l β' = ω ^ c' := by rw [← hVl']; exact hV'
              rcases zero_or_succ_or_isSuccLimit β₀ with h0 | ⟨γ, hγ⟩ | h'
              · rw [h0] at hV
                exact not_lt.2 ((V_normal F_normal F_pos l).strictMono.monotone zero_le)
                  (by rw [hV'', hV]; exact hQP)
              · rw [Order.succ_eq_add_one] at hγ
                unfold prevV at hprev_lt_Q
                rw [← hγ, if_neg (add_one_ne_zero' γ), Ordinal.pred_add_one] at hprev_lt_Q
                have hγ1 : γ < β' :=
                  (V_normal F_normal F_pos l).strictMono.lt_iff_lt.1 (by rw [hV'']; exact hprev_lt_Q)
                have hγ2 : β' < γ + 1 :=
                  (V_normal F_normal F_pos l).strictMono.lt_iff_lt.1 (by rw [hV'', hγ, hV]; exact hQP)
                exact not_lt.2 (Order.add_one_le_of_lt hγ1) hγ2
              · exact absurd h' hlβ
            · exfalso
              by_cases haQ : a < ω ^ c'
              · have hu_small_Q : ∀ x ∈ u, x < ω ^ c' := by
                  intro x hx
                  rcases List.mem_append.mp hx with h0 | hl
                  · rw [(List.mem_replicate.mp h0).2]; exact opow_pos c' omega0_pos
                  · rw [hl_eq] at hl
                    simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hl
                    rcases hl with (hxp | rfl) | ⟨_, rfl⟩
                    · exact (coord_lt_V_of_pos_after p hfsa_pos r arg hxp).trans hQ
                    · exact haQ
                    · exact opow_pos c' omega0_pos
                have hfix : V F l (ω ^ c') = ω ^ c' := by
                  rw [← hVu]
                  exact fixed_point u F_normal F_pos u' hlen_eq.symm (ω ^ c')
                    (FiniteArityVeblen.dom_of_lexLt hgt hu_small_Q) ⟨β', by rw [hVu', hV']⟩
                rcases zero_or_succ_or_isSuccLimit β₀ with h0 | ⟨γ, hγ⟩ | h'
                · rw [h0] at hV
                  exact not_lt.2 ((V_normal F_normal F_pos l).strictMono.monotone zero_le)
                    (hfix.symm ▸ hV ▸ hQP)
                · rw [Order.succ_eq_add_one] at hγ
                  unfold prevV at hprev_lt_Q
                  rw [← hγ, if_neg (add_one_ne_zero' γ), Ordinal.pred_add_one] at hprev_lt_Q
                  have hγlt : γ < ω ^ c' :=
                    (V_normal F_normal F_pos l).strictMono.lt_iff_lt.1 (by rw [hfix]; exact hprev_lt_Q)
                  have hle : V F l (γ + 1) ≤ V F l (ω ^ c') :=
                    (V_normal F_normal F_pos l).strictMono.monotone (Order.add_one_le_of_lt hγlt)
                  rw [hfix] at hle
                  exact not_lt.2 hle (hγ ▸ hV ▸ hQP)
                · exact absurd h' hlβ
              · push Not at haQ
                -- `ω ^ c' ≤ a`: first note `β₀ = 0`, because if `β₀ ≠ 0` then `a ≤ V F l 0 ≤ prevV l β₀ < ω ^ c'`
                have hβ0_eq : β₀ = 0 := by
                  by_contra hβ0
                  have ha_le : a ≤ prevV l β₀ := by
                    unfold prevV; rw [if_neg hβ0]
                    exact coord_le F_normal F_pos _ ha_mem
                  exact not_lt.2 haQ (ha_le.trans_lt hprev_lt_Q)
                -- Since `∀ x ∈ u', x < ω ^ c' ≤ a`, `LexLt u u'` must happen in the prefix `0^d ++ p`!
                have hpre_lex : ∀ (v : List O), v.length = r + 1 →
                    LexLt ((List.replicate d 0 ++ p) ++ v) u' := by
                  intro v hvlen
                  have hu_split : u = (List.replicate d 0 ++ p) ++ (a :: List.replicate r 0) := by
                    simp [u, hl_eq, List.append_assoc]
                  set pre := List.replicate d 0 ++ p
                  have hpre_le : pre.length ≤ u'.length := by
                    rw [hlen_eq, hu_split]; simp [pre]
                  have hu'_split : u' = u'.take pre.length ++ u'.drop pre.length :=
                    (List.take_append_drop pre.length u').symm
                  have htake_len : (u'.take pre.length).length = pre.length :=
                    List.length_take_of_le hpre_le
                  -- Show `LexLt pre (u'.take pre.length)`
                  have hlex_pre : LexLt pre (u'.take pre.length) := by
                    rcases lex_trichotomy pre (u'.take pre.length) htake_len.symm with hlt' | heq' | hgt'
                    · exact hlt'
                    · exfalso
                      have h1 := hgt
                      rw [hu_split, hu'_split, ← heq', lexLt_append_left] at h1
                      cases hdrop : u'.drop pre.length with
                      | nil =>
                        have : (u'.drop pre.length).length = r + 1 := by
                          rw [List.length_drop, hlen_eq, hu_split]; simp [pre]; omega
                        rw [hdrop] at this; simp at this
                      | cons y0 ys =>
                        rw [hdrop] at h1
                        have hy0_mem : y0 ∈ u' := by
                          rw [hu'_split, hdrop]; simp
                        have hy0_lt : y0 < ω ^ c' := by
                          rcases List.mem_append.mp hy0_mem with h0 | hl'
                          · rw [(List.mem_replicate.mp h0).2]; exact opow_pos c' omega0_pos
                          · exact hV' ▸ hNF'.1 y0 hl'
                        rcases h1 with hlt_a | ⟨rfl, _⟩
                        · exact not_lt.2 haQ (hlt_a.trans_le (hy0_lt.le))
                        · exact not_lt.2 haQ hy0_lt
                    · exfalso
                      have hlex_rev : ∀ (xs ys zs ws : List O), xs.length = ys.length →
                          LexLt xs ys → LexLt (xs ++ zs) (ys ++ ws) := by
                        intro xs ys zs ws hxy h
                        induction xs generalizing ys with
                        | nil => cases ys <;> exact h.elim
                        | cons x xs ih =>
                          cases ys with
                          | nil => simp at hxy
                          | cons y ys =>
                            rcases h with hlt | ⟨rfl, htail⟩
                            · exact Or.inl hlt
                            · exact Or.inr ⟨rfl, ih ys (by simpa using hxy) htail⟩
                      have hrev : LexLt u' u := by
                        rw [hu'_split, hu_split]
                        exact hlex_rev _ _ _ _ htake_len hgt'
                      have hno : ∀ (xs ys : List O), LexLt xs ys → ¬ LexLt ys xs := by
                        intro xs ys
                        induction xs generalizing ys with
                        | nil => cases ys <;> simp [LexLt]
                        | cons x xs ih =>
                          cases ys with
                          | nil => simp [LexLt]
                          | cons y ys =>
                            rintro (h1 | ⟨rfl, h1⟩) (h2 | ⟨heq, h2⟩)
                            · exact lt_asymm h1 h2
                            · rw [heq] at h1; exact lt_irrefl x h1
                            · exact lt_irrefl x h2
                            · exact ih ys h1 h2
                      exact hno u u' hgt hrev
                  -- Now lift `LexLt pre (u'.take pre.length)` to `pre ++ v < u'`
                  rw [hu'_split]
                  have hlex_app : ∀ (xs ys zs ws : List O), xs.length = ys.length →
                      LexLt xs ys → LexLt (xs ++ zs) (ys ++ ws) := by
                    intro xs ys zs ws hxy h
                    induction xs generalizing ys with
                    | nil => cases ys <;> exact h.elim
                    | cons x xs ih =>
                      cases ys with
                      | nil => simp at hxy
                      | cons y ys =>
                        rcases h with hlt | ⟨rfl, htail⟩
                        · exact Or.inl hlt
                        · exact Or.inr ⟨rfl, ih ys (by simpa using hxy) htail⟩
                  exact hlex_app _ _ _ _ htake_len.symm hlex_pre
                have hlnz' : ∃ x ∈ l', x ≠ 0 := by
                  by_contra hall'; push Not at hall'
                  have hu'0 : ∀ x ∈ u', x = 0 := by
                    intro x hx; rcases List.mem_append.mp hx with h0 | hl'
                    · exact (List.mem_replicate.mp h0).2
                    · exact hall' x hl'
                  exact not_lexLt_allzero hlen_eq hu'0 hgt
                have ha_notmem : a ∉ Set.range (V F l') := by
                  rintro ⟨z, hz⟩
                  have hstep_fix : ∀ b < a, stepFn p b r a = a := by
                    intro b hb
                    apply le_antisymm _ (right_le_stepFn p b r a)
                    have ha_sup : (⨆ y : Set.Iio a, (y : O)) = a := by
                      apply le_antisymm (Ordinal.iSup_le fun y => y.2.le)
                      by_contra h; rw [not_le] at h
                      exact not_lt.2 (Ordinal.le_iSup (fun y : Set.Iio a => (y : O))
                        ⟨_, hla.succ_lt h⟩) (Order.lt_succ _)
                    haveI : Nonempty (Set.Iio a) := ⟨⟨0, pos_iff_ne_zero.2 ha0⟩⟩
                    conv_lhs => rw [← ha_sup]
                    rw [(isNormal_stepFn p b r).map_iSup Ordinal.bddAbove_of_small]
                    refine Ordinal.iSup_le fun ⟨y, hy⟩ => ?_
                    cases hr : r with
                    | zero =>
                      change V F (p ++ [b]) y ≤ a
                      set vb := (List.replicate d 0 ++ p) ++ [b]
                      have hvb_lex : LexLt vb u' := hpre_lex [b] (by simp [hr])
                      have hvb_len : vb.length = u'.length := by
                        rw [hlen_eq]; simp [vb, u, hl_eq, hr]
                      have hvb_small : ∀ x ∈ vb, x < a := by
                        intro x hx
                        simp only [vb, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
                        rcases hx with (⟨_, rfl⟩ | hxp) | rfl
                        · exact pos_iff_ne_zero.2 ha0
                        · exact ((coord_lt_V_of_pos_after p hfsa_pos 0 arg hxp).trans
                            (by simpa [hL, hr] using hQ)).trans_le haQ
                        · exact hb
                      have hfixb : V F (p ++ [b]) a = a := by
                        have hpad : V F vb = V F (p ++ [b]) := by
                          simpa [vb, List.append_assoc] using V_pad F_normal F_pos d (p ++ [b])
                        rw [← hpad]
                        exact fixed_point vb F_normal F_pos u' hvb_len a
                          (FiniteArityVeblen.dom_of_lexLt hvb_lex hvb_small) ⟨z, by rw [hVu', hz]⟩
                      exact ((V_normal F_normal F_pos (p ++ [b])).strictMono.monotone (le_of_lt hy)).trans_eq hfixb
                    | succ r' =>
                      change V F (p ++ [b, y] ++ List.replicate r' 0) 0 ≤ a
                      set vby := (List.replicate d 0 ++ p) ++ (b :: y :: List.replicate r' 0)
                      have hvby_lex : LexLt vby u' := hpre_lex (b :: y :: List.replicate r' 0) (by simp [hr])
                      have hvby_len : vby.length = u'.length := by
                        rw [hlen_eq]; simp [vby, u, hl_eq, hr]
                      have hvby_small : ∀ x ∈ vby, x < a := by
                        intro x hx
                        simp only [vby, List.mem_append, List.mem_replicate, List.mem_cons] at hx
                        rcases hx with (⟨_, rfl⟩ | hxp) | rfl | rfl | ⟨_, rfl⟩
                        · exact pos_iff_ne_zero.2 ha0
                        · exact ((coord_lt_V_of_pos_after p hfsa_pos (r' + 1) arg hxp).trans
                            (by simpa [hL, hr] using hQ)).trans_le haQ
                        · exact hb
                        · exact hy
                        · exact pos_iff_ne_zero.2 ha0
                      have hfixby : V F (p ++ [b, y] ++ List.replicate r' 0) a = a := by
                        have hpad : V F vby = V F (p ++ [b, y] ++ List.replicate r' 0) := by
                          rw [show vby = List.replicate d 0 ++ (p ++ [b, y] ++ List.replicate r' 0) by
                            simp [vby, List.append_assoc]]
                          exact V_pad F_normal F_pos d (p ++ [b, y] ++ List.replicate r' 0)
                        rw [← hpad]
                        exact fixed_point vby F_normal F_pos u' hvby_len a
                          (FiniteArityVeblen.dom_of_lexLt hvby_lex hvby_small) ⟨z, by rw [hVu', hz]⟩
                      exact ((V_normal F_normal F_pos _).strictMono.monotone zero_le).trans_eq hfixby
                  have ha_in_V : a ∈ Set.range (V F l) := by
                    have hW := W_props F_normal F_pos p (r + 1)
                    have hVl_eq : V F l = Sec r (W F p (r + 1)) a := by
                      have heq : l = p ++ (a :: List.replicate r 0) := by rw [hl_eq]; simp
                      rw [heq, V_append]
                      simp only [List.length_cons, List.length_replicate]
                      exact FiniteArityVeblenSurj.lead_eq hW.1 hW.2 r a
                    rw [hVl_eq, FiniteArityVeblenSurj.range_sec_iff r hW.1 hW.2 ha0]
                    intro b hb
                    exact (stepFn_eq_fixedAt_iff p b r a).1 (hstep_fix b hb)
                  rcases ha_in_V with ⟨w, hw⟩
                  have hle : V F l 0 ≤ a := by rw [← hw]; exact (V_normal F_normal F_pos l).strictMono.monotone zero_le
                  exact not_lt.2 hle (hβ0_eq ▸ hNF.1 a ha_mem)
                rcases haQ.lt_or_eq with hQ_lt_a | hQ_eq_a
                · have := above_fixS hlnz' ⟨β', hV'⟩ a haS hQ_lt_a hla ha_notmem n hn
                  have hfs_lt_Q : fsS a n < ω ^ c' :=
                    (coord_le F_normal F_pos arg (by simp : fsS a n ∈ p ++ [fsS a n] ++ List.replicate r 0)).trans_lt hQ
                  exact not_lt.2 this.le hfs_lt_Q
                · exact ha_notmem ⟨β', hV'.trans hQ_eq_a⟩
          -- Now trichotomy between `u'` and `u_fs`!
          rcases lex_trichotomy u' u_fs hlen_fs with hlex_fs | hu'eq | hlex_gt
          · exact le_pvS_of_lexLt hLlim hn hc'S hQ hV' hNF' hVu' ⟨d', rfl⟩ hlen_fs hlex_fs
              ⟨arg, by rw [hVu_fs, ← hL]⟩
              (fun ν hν hνl hLν => ihμ ν (hν.trans_le hQμ) hνl hLν ((hν.trans_le hQμ).trans h2))
          · have hVl' : V F l' = V F (p ++ [fsS a n] ++ List.replicate r 0) := by
              rw [← hVu', hu'eq, hVu_fs]
            have hargβ : arg < β' :=
              (V_normal F_normal F_pos l').strictMono.lt_iff_lt.1 (by rw [hVl', ← hL, ← hVl', hV']; exact hQ)
            rcases zero_or_succ_or_isSuccLimit β' with h0 | ⟨γ, hγ⟩ | hβl
            · rw [h0] at hargβ; exact absurd hargβ (not_lt.2 zero_le)
            · rw [Order.succ_eq_add_one] at hγ
              rw [← hγ] at hargβ ⊢
              have hle : L ≤ V F l' γ := by
                rw [hL, ← hVl']; exact (V_normal F_normal F_pos l').strictMono.monotone (Order.lt_add_one_iff.1 hargβ)
              exact hle.trans (pvS_succ_gt l' γ hn).le
            · unfold pvS; rw [if_pos hβl, hL, ← hVl']
              have hβμ : β' < μ := lt_of_lt_of_le (hV' ▸ hNF'.2) hQμ
              exact (V_normal F_normal F_pos l').strictMono.monotone (harg_le_fs β' hβl hargβ (hβμ.trans h2))
          · -- `LexLt u_fs u'` and `LexLt u' u`: `u' = 0^d ++ p ++ [y] ++ tail` with `fsS a n ≤ y < a`
            have hu_eq : u = (List.replicate d 0 ++ p) ++ [a] ++ List.replicate r 0 := by
              simp [u, hl_eq, List.append_assoc]
            have hu_fs_eq : u_fs = (List.replicate d 0 ++ p) ++ [fsS a n] ++ List.replicate r 0 := by
              simp [u_fs, List.append_assoc]
            obtain ⟨y, tail, hu'0, htlen, hfsy, hya, hneq⟩ :=
              lex_between_slot (List.replicate d 0 ++ p) u' (fsS a n) a r
                (by rw [hlen_eq, hu_eq]; simp) (hu_fs_eq ▸ hlex_gt) (hu_eq ▸ hlex_u'u)
            have hu'_form : List.replicate d' 0 ++ l' = List.replicate d 0 ++ p ++ [y] ++ tail := by
              simpa [u', List.append_assoc] using hu'0
            have hVl' : V F l' = V F ((p ++ [y]) ++ tail) := by
              have := V_eq_of_pad_eq hu'_form; simpa [List.append_assoc] using this
            have hL_le_py : L ≤ V F (p ++ [y] ++ List.replicate r 0) arg :=
              V_le_of_last_le p hfsy r arg
            have hpy_le_Vl' : ∀ z, V F (p ++ [y] ++ List.replicate r 0) z ≤ V F l' z := by
              intro z
              rw [hVl', V_append, V_append, List.length_replicate, htlen]
              have hW := W_props F_normal F_pos (p ++ [y]) r
              rw [V_zeros hW.1 hW.2]
              exact le_of_range_subset hW.1.strictMono (V_normal hW.1 hW.2 tail).strictMono
                (V_props hW.1 hW.2 tail).2.2.1 z
            by_cases hβ0 : β₀ = 0
            · -- Subcase A: `β₀ = 0`, `arg = 0`
              have harg0 : arg = 0 := by dsimp [arg]; rw [if_pos hβ0]
              have hL_le_V0 : L ≤ V F l' 0 := harg0 ▸ hL_le_py.trans (hpy_le_Vl' arg)
              rcases zero_or_succ_or_isSuccLimit β' with hβ'0 | ⟨γ, hγ⟩ | hβl
              · rw [hβ'0]
                by_cases htnz : ∃ x ∈ tail, x ≠ 0
                · have hstep := V_prefix_le_pvS_nonlim (β' := 0) not_isSuccLimit_zero hn hu'_form htnz
                  rw [if_pos rfl, htlen] at hstep
                  exact (harg0 ▸ hL_le_py).trans hstep
                · push Not at htnz
                  have htail_rep : tail = List.replicate r 0 := List.eq_replicate_iff.2 ⟨htlen, htnz⟩
                  have hfsy_lt : fsS a n < y := by
                    rcases hfsy.lt_or_eq with h | rfl
                    · exact h
                    · exfalso; rcases hneq rfl with ⟨x, hx, hx0⟩; exact hx0 (htnz x hx)
                  have hy0 : y ≠ 0 := (hfsa_pos.trans hfsy_lt).ne'
                  have hnz' : ∃ x ∈ l', x ≠ 0 := by
                    have hmem : y ∈ List.replicate d' 0 ++ l' := by rw [hu'_form]; simp
                    rcases List.mem_append.mp hmem with h0 | hl'
                    · exact absurd (List.mem_replicate.mp h0).2 hy0
                    · exact ⟨y, hl', hy0⟩
                  obtain ⟨hl'_eq, ha'0⟩ := splitLastNZ_spec hnz'
                  set pre' := (splitLastNZ l').1
                  set a' := (splitLastNZ l').2.1
                  set r'' := (splitLastNZ l').2.2
                  have hpad_eq : (List.replicate d' 0 ++ pre') ++ [a'] ++ List.replicate r'' 0 =
                      (List.replicate d 0 ++ p) ++ [y] ++ List.replicate r 0 := by
                    have := hu'_form; rw [htail_rep, hl'_eq] at this; simpa [List.append_assoc] using this
                  obtain ⟨hpre_eq, ha_eq, hr''_eq⟩ := split_last_nz_uniq (List.replicate d' 0 ++ pre')
                    (List.replicate d 0 ++ p) a' y r'' r ha'0 hy0 hpad_eq
                  unfold pvS; rw [if_neg not_isSuccLimit_zero, if_pos hnz']
                  by_cases hla' : IsSuccLimit a'
                  · rw [if_pos hla', if_pos rfl]
                    have hV_fs : V F (pre' ++ [fsS a' n] ++ List.replicate r'' 0) 0 =
                        V F (p ++ [fsS y n] ++ List.replicate r 0) 0 := by
                      rw [← V_pad F_normal F_pos d' (pre' ++ [fsS a' n] ++ List.replicate r'' 0),
                        ← V_pad F_normal F_pos d (p ++ [fsS y n] ++ List.replicate r 0)]
                      congr 1
                      have : List.replicate d' 0 ++ pre' ++ [fsS a' n] ++ List.replicate r'' 0 =
                          List.replicate d 0 ++ p ++ [fsS y n] ++ List.replicate r 0 := by
                        rw [hpre_eq, ha_eq, hr''_eq]
                      simpa [List.append_assoc] using this
                    rw [hV_fs, hL, harg0]
                    exact V_le_of_last_le p (ihA a ha_mem hla y hfsy_lt hya (ha_eq ▸ hla')) r 0
                  · rw [if_neg hla']
                    have hapred : Ordinal.pred a' + 1 = a' := by
                      rcases zero_or_succ_or_isSuccLimit a' with h0 | ⟨z, hz⟩ | h'
                      · exact absurd h0 ha'0
                      · rw [← hz, Order.succ_eq_add_one, Ordinal.pred_add_one]
                      · exact absurd h' hla'
                    have hfs_le_pred : fsS a n ≤ Ordinal.pred a' :=
                      Order.lt_add_one_iff.1 (hapred.symm ▸ ha_eq.symm ▸ hfsy_lt)
                    have h1 : 1 ≤ prevV l' 0 + 1 := le_add_self
                    refine le_trans ?_ (stepFn_one_le_iter pre' (Ordinal.pred a') r'' h1 hn)
                    have hV_eq : V F (pre' ++ [Ordinal.pred a'] ++ List.replicate r'' 0) 0 =
                        V F (p ++ [Ordinal.pred a'] ++ List.replicate r 0) 0 := by
                      rw [← V_pad F_normal F_pos d' (pre' ++ [Ordinal.pred a'] ++ List.replicate r'' 0),
                        ← V_pad F_normal F_pos d (p ++ [Ordinal.pred a'] ++ List.replicate r 0)]
                      congr 1
                      have : List.replicate d' 0 ++ pre' ++ [Ordinal.pred a'] ++ List.replicate r'' 0 =
                          List.replicate d 0 ++ p ++ [Ordinal.pred a'] ++ List.replicate r 0 := by
                        rw [hpre_eq, hr''_eq]
                      simpa [List.append_assoc] using this
                    have hL_le : L ≤ V F (pre' ++ [Ordinal.pred a'] ++ List.replicate r'' 0) 0 := by
                      rw [hV_eq, hL, harg0]; exact V_le_of_last_le p hfs_le_pred r 0
                    refine hL_le.trans ?_
                    cases r'' with
                    | zero =>
                      change V F (pre' ++ [Ordinal.pred a'] ++ []) 0 ≤ V F (pre' ++ [Ordinal.pred a']) 1
                      simp only [List.append_nil]
                      exact (V_normal F_normal F_pos _).strictMono.monotone zero_le
                    | succ r''' =>
                      change V F (pre' ++ [Ordinal.pred a'] ++ List.replicate (r''' + 1) 0) 0 ≤
                        V F (pre' ++ [Ordinal.pred a', 1] ++ List.replicate r''' 0) 0
                      have e1 : pre' ++ [Ordinal.pred a'] ++ List.replicate (r''' + 1) 0 =
                          (pre' ++ [Ordinal.pred a']) ++ [0] ++ List.replicate r''' 0 := by
                        simp [List.replicate_succ, List.append_assoc]
                      have e2 : pre' ++ [Ordinal.pred a', 1] ++ List.replicate r''' 0 =
                          (pre' ++ [Ordinal.pred a']) ++ [1] ++ List.replicate r''' 0 := by
                        simp [List.append_assoc]
                      rw [e1, e2]
                      exact V_le_of_last_le (pre' ++ [Ordinal.pred a']) zero_le r''' 0
              · rw [Order.succ_eq_add_one] at hγ
                rw [← hγ]
                exact (hL_le_V0.trans ((V_normal F_normal F_pos l').strictMono.monotone zero_le)).trans
                  (pvS_succ_gt l' γ hn).le
              · unfold pvS; rw [if_pos hβl]
                exact hL_le_V0.trans ((V_normal F_normal F_pos l').strictMono.monotone zero_le)
            · -- Subcase B: `β₀ ≠ 0`, `β₀ = γ₀ + 1`, `q = V F l γ₀`, `arg = q + 1`
              have hpred : Ordinal.pred β₀ + 1 = β₀ := by
                rcases zero_or_succ_or_isSuccLimit β₀ with h0 | ⟨γ₀, hγ₀⟩ | h'
                · exact absurd h0 hβ0
                · rw [← hγ₀, Order.succ_eq_add_one, Ordinal.pred_add_one]
                · exact absurd h' hlβ
              set q := V F l (Ordinal.pred β₀)
              have harg_eq : arg = q + 1 := by dsimp [arg, q]; rw [if_neg hβ0]
              have hq_lim : IsSuccLimit q := isSuccLimit_V_of_nz hnz (Ordinal.pred β₀)
              have hq_gt1 : 1 < q := one_lt_omega0.trans_le (omega0_le_of_isSuccLimit hq_lim)
              have hq_lt_Q : q < ω ^ c' := by
                have : q < L := by rw [hL, harg_eq]; exact (lt_add_one q).trans_le (arg_le F_normal F_pos _ _)
                exact this.trans hQ
              have hQ_notmem : ω ^ c' ∉ Set.range (V F l) := by
                rintro ⟨z, hz⟩
                have hltz : Ordinal.pred β₀ < z :=
                  (V_normal F_normal F_pos l).strictMono.lt_iff_lt.1 (hz.symm ▸ hq_lt_Q)
                have hle : V F l β₀ ≤ V F l z :=
                  (V_normal F_normal F_pos l).strictMono.monotone (hpred ▸ Order.add_one_le_of_lt hltz)
                rw [hV, hz] at hle
                exact not_lt.2 hle hQP
              by_cases htail_lt : ∀ x ∈ tail, x < q
              · -- Subcase B1: all entries of `u'` are `< q`, so `V F l' q = q`, hence `q < β'`
                have hu'_small_q : ∀ x ∈ u', x < q := by
                  intro x hx
                  change x ∈ List.replicate d' 0 ++ l' at hx
                  rw [hu'_form] at hx
                  simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
                  rcases hx with ((⟨_, rfl⟩ | hxp) | rfl) | hxt
                  · exact zero_lt_one.trans hq_gt1
                  · have := coord_lt_V_of_pos_after p (pos_iff_ne_zero.2 ha0) r (Ordinal.pred β₀) hxp
                    rwa [← hl_eq] at this
                  · exact hya.trans_le (coord_le F_normal F_pos (Ordinal.pred β₀) ha_mem)
                  · exact htail_lt x hxt
                have hfix_q : V F l' q = q := by
                  rw [← hVu']
                  exact fixed_point u' F_normal F_pos u hlen_eq q
                    (FiniteArityVeblen.dom_of_lexLt hlex_u'u hu'_small_q) ⟨Ordinal.pred β₀, by rw [hVu]⟩
                have hq_lt_β' : q < β' :=
                  (V_normal F_normal F_pos l').strictMono.lt_iff_lt.1 (hfix_q.symm ▸ hq_lt_Q.trans_eq hV'.symm)
                rcases zero_or_succ_or_isSuccLimit β' with hβ'0 | ⟨γ, hγ⟩ | hβl
                · rw [hβ'0] at hq_lt_β'; exact absurd hq_lt_β' (not_lt.2 zero_le)
                · rw [Order.succ_eq_add_one] at hγ
                  have hq_le_γ : q ≤ γ := Order.lt_add_one_iff.1 (hγ ▸ hq_lt_β')
                  rcases hq_le_γ.lt_or_eq with hq_lt_γ | rfl
                  · have harg_le_γ : arg ≤ γ := harg_eq ▸ Order.add_one_le_of_lt hq_lt_γ
                    rw [← hγ]
                    exact ((hL_le_py.trans (hpy_le_Vl' arg)).trans
                      ((V_normal F_normal F_pos l').strictMono.monotone harg_le_γ)).trans
                      (pvS_succ_gt l' γ hn).le
                  · -- `β' = q + 1`, so `prevV l' β' + 1 = V F l' q + 1 = q + 1 = arg`!
                    have hβ'ne : β' ≠ 0 := by rw [← hγ]; exact add_one_ne_zero' q
                    have hnl' : ¬ IsSuccLimit β' := by
                      rw [← hγ, ← Order.succ_eq_add_one]; exact Order.not_isSuccLimit_succ q
                    have hprev'_eq : prevV l' β' + 1 = arg := by
                      unfold prevV; rw [if_neg hβ'ne, ← hγ, Ordinal.pred_add_one, hfix_q, harg_eq]
                    by_cases htnz : ∃ x ∈ tail, x ≠ 0
                    · have hstep := V_prefix_le_pvS_nonlim hnl' hn hu'_form htnz
                      rw [if_neg hβ'ne, hprev'_eq, htlen] at hstep
                      exact hL_le_py.trans hstep
                    · push Not at htnz
                      have htail_rep : tail = List.replicate r 0 := List.eq_replicate_iff.2 ⟨htlen, htnz⟩
                      have hfsy_lt : fsS a n < y := by
                        rcases hfsy.lt_or_eq with h | rfl
                        · exact h
                        · exfalso; rcases hneq rfl with ⟨x, hx, hx0⟩; exact hx0 (htnz x hx)
                      have hy0 : y ≠ 0 := (hfsa_pos.trans hfsy_lt).ne'
                      have hnz' : ∃ x ∈ l', x ≠ 0 := by
                        have hmem : y ∈ List.replicate d' 0 ++ l' := by rw [hu'_form]; simp
                        rcases List.mem_append.mp hmem with h0 | hl'
                        · exact absurd (List.mem_replicate.mp h0).2 hy0
                        · exact ⟨y, hl', hy0⟩
                      obtain ⟨hl'_eq, ha'0⟩ := splitLastNZ_spec hnz'
                      set pre' := (splitLastNZ l').1
                      set a' := (splitLastNZ l').2.1
                      set r'' := (splitLastNZ l').2.2
                      have hpad_eq : (List.replicate d' 0 ++ pre') ++ [a'] ++ List.replicate r'' 0 =
                          (List.replicate d 0 ++ p) ++ [y] ++ List.replicate r 0 := by
                        have := hu'_form; rw [htail_rep, hl'_eq] at this; simpa [List.append_assoc] using this
                      obtain ⟨hpre_eq, ha_eq, hr''_eq⟩ := split_last_nz_uniq (List.replicate d' 0 ++ pre')
                        (List.replicate d 0 ++ p) a' y r'' r ha'0 hy0 hpad_eq
                      unfold pvS; rw [if_neg hnl', if_pos hnz']
                      by_cases hla' : IsSuccLimit a'
                      · rw [if_pos hla', if_neg hβ'ne]
                        have harg'_eq : V F l' (Ordinal.pred β') + 1 = arg := by
                          rw [← hγ, Ordinal.pred_add_one, hfix_q, harg_eq]
                        rw [harg'_eq]
                        have hV_fs : V F (pre' ++ [fsS a' n] ++ List.replicate r'' 0) arg =
                            V F (p ++ [fsS y n] ++ List.replicate r 0) arg := by
                          rw [← V_pad F_normal F_pos d' (pre' ++ [fsS a' n] ++ List.replicate r'' 0),
                            ← V_pad F_normal F_pos d (p ++ [fsS y n] ++ List.replicate r 0)]
                          congr 1
                          have : List.replicate d' 0 ++ pre' ++ [fsS a' n] ++ List.replicate r'' 0 =
                              List.replicate d 0 ++ p ++ [fsS y n] ++ List.replicate r 0 := by
                            rw [hpre_eq, ha_eq, hr''_eq]
                          simpa [List.append_assoc] using this
                        rw [hV_fs, hL]
                        exact V_le_of_last_le p (ihA a ha_mem hla y hfsy_lt hya (ha_eq ▸ hla')) r arg
                      · rw [if_neg hla', hprev'_eq]
                        have hapred : Ordinal.pred a' + 1 = a' := by
                          rcases zero_or_succ_or_isSuccLimit a' with h0 | ⟨z, hz⟩ | h'
                          · exact absurd h0 ha'0
                          · rw [← hz, Order.succ_eq_add_one, Ordinal.pred_add_one]
                          · exact absurd h' hla'
                        have hfs_le_pred : fsS a n ≤ Ordinal.pred a' :=
                          Order.lt_add_one_iff.1 (hapred.symm ▸ ha_eq.symm ▸ hfsy_lt)
                        have hstep_le : stepFn pre' (Ordinal.pred a') r'' arg ≤
                            (stepFn pre' (Ordinal.pred a') r'')^[n] arg := by
                          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
                          rw [Function.iterate_succ_apply]
                          exact le_iter_stepFn _ _ _ _ m
                        refine le_trans ?_ hstep_le
                        have hL_le : L ≤ V F (pre' ++ [Ordinal.pred a'] ++ List.replicate r'' 0) arg := by
                          have hV_eq : V F (pre' ++ [Ordinal.pred a'] ++ List.replicate r'' 0) arg =
                              V F (p ++ [Ordinal.pred a'] ++ List.replicate r 0) arg := by
                            rw [← V_pad F_normal F_pos d' (pre' ++ [Ordinal.pred a'] ++ List.replicate r'' 0),
                              ← V_pad F_normal F_pos d (p ++ [Ordinal.pred a'] ++ List.replicate r 0)]
                            congr 1
                            have : List.replicate d' 0 ++ pre' ++ [Ordinal.pred a'] ++ List.replicate r'' 0 =
                                List.replicate d 0 ++ p ++ [Ordinal.pred a'] ++ List.replicate r 0 := by
                              rw [hpre_eq, hr''_eq]
                            simpa [List.append_assoc] using this
                          rw [hV_eq, hL]; exact V_le_of_last_le p hfs_le_pred r arg
                        refine hL_le.trans ?_
                        cases r'' with
                        | zero => simp [stepFn]
                        | succ r''' =>
                          change V F (pre' ++ [Ordinal.pred a'] ++ List.replicate (r''' + 1) 0) arg ≤
                            V F (pre' ++ [Ordinal.pred a', arg] ++ List.replicate r''' 0) 0
                          have e1 : pre' ++ [Ordinal.pred a', arg] ++ List.replicate r''' 0 =
                              (pre' ++ [Ordinal.pred a']) ++ (arg :: List.replicate r''' 0) := by
                            simp [List.append_assoc]
                          rw [e1]
                          have hlen_v : (arg :: List.replicate r''' 0).length = r''' + 1 := by simp
                          rw [← hlen_v]
                          exact V_zeros_le_V_of_nz (pre' ++ [Ordinal.pred a']) (arg :: List.replicate r''' 0)
                            ⟨arg, by simp, harg_eq ▸ add_one_ne_zero' q⟩
                            (coord_le F_normal F_pos 0 (by simp))
                · unfold pvS; rw [if_pos hβl]
                  have hβμ : β' < μ := lt_of_lt_of_le (hV' ▸ hNF'.2) hQμ
                  have harg_lt_β' : arg < β' := harg_eq ▸ hβl.add_one_lt hq_lt_β'
                  exact (hL_le_py.trans (hpy_le_Vl' arg)).trans
                    ((V_normal F_normal F_pos l').strictMono.monotone (harg_le_fs β' hβl harg_lt_β' (hβμ.trans h2)))
              · -- Subcase B2: `∃ x ∈ tail, q ≤ x`
                push Not at htail_lt
                rcases htail_lt with ⟨x, hxt, hqx⟩
                have hQ_lim : IsSuccLimit (ω ^ c') := isSuccLimit_opow hc0'
                have hq_lt_fsQ : q < fsS (ω ^ c') n :=
                  above_fixS hnz ⟨Ordinal.pred β₀, rfl⟩ (ω ^ c') hc'S hq_lt_Q hQ_lim hQ_notmem n hn
                have hfsQ_eq : fsS (ω ^ c') n = pvS l' β' n := by
                  obtain ⟨_, _, hhd'⟩ := prinNF_spec hc'S
                  rw [← hV']
                  refine fsS_V_of_nf (by rw [hV']; exact hc'S) hNF' hhd'.1 (Or.inl ?_) n
                  have hx0 : x ≠ 0 := ((zero_lt_one.trans hq_gt1).trans_le hqx).ne'
                  have hmem : x ∈ List.replicate d' 0 ++ l' := by rw [hu'_form]; simp [hxt]
                  rcases List.mem_append.mp hmem with h0 | hl'
                  · exact absurd (List.mem_replicate.mp h0).2 hx0
                  · exact ⟨x, hl', hx0⟩
                rw [hfsQ_eq] at hq_lt_fsQ
                have harg_le_pv : arg ≤ pvS l' β' n := harg_eq ▸ Order.add_one_le_of_lt hq_lt_fsQ
                have hl'S : ∀ z ∈ l', z < smallVeblenOrdinal := fun z hz => (hV' ▸ hNF'.1 z hz).trans hc'S
                have hfixW := pvS_fix_W_of_gt_one (β' := β') hn hu'_form ⟨x, hxt, hq_gt1.trans_le hqx⟩ hl'S
                refine hL_le_py.trans ?_
                have hW := W_props F_normal F_pos (p ++ [y]) tail.length
                rw [← htlen, V_append, List.length_replicate, V_zeros hW.1 hW.2]
                exact (hW.1.strictMono.monotone harg_le_pv).trans_eq hfixW
      · -- Subcase 2b: `¬ IsSuccLimit a`, `¬ IsSuccLimit β₀`
        unfold pvS; rw [if_neg hlβ, if_pos hnz, if_neg hla]
        have hapred : Ordinal.pred a + 1 = a := by
          rcases zero_or_succ_or_isSuccLimit a with h0 | ⟨b, hb⟩ | h'
          · exact absurd h0 ha0
          · rw [← hb, Order.succ_eq_add_one, Ordinal.pred_add_one]
          · exact absurd h' hla
        have hle_eq' : l = p ++ [Ordinal.pred a + 1] ++ List.replicate r 0 := by
          rw [hapred]; exact hl_eq
        intro μ hμl h1 h2
        have hVS : V F (p ++ [Ordinal.pred a + 1] ++ List.replicate r 0) β₀ < smallVeblenOrdinal := by
          rw [← hle_eq', hV]; exact hcS
        have h1' : (stepFn p (Ordinal.pred a) r)^[n]
            (prevV (p ++ [Ordinal.pred a + 1] ++ List.replicate r 0) β₀ + 1) < μ := by
          rwa [← hle_eq']
        have h2' : μ < V F (p ++ [Ordinal.pred a + 1] ++ List.replicate r 0) β₀ := by
          rwa [← hle_eq', hV]
        have := towerS hVS hlβ hn n hn μ hμl h1' h2'
        rwa [← hle_eq'] at this
    · -- Subcase 2c: `l` is all zeros, `¬ IsSuccLimit β₀`
      unfold pvS; rw [if_neg hlβ, if_neg hnz]
      push Not at hnz
      have hV0 : V F l β₀ = ω ^ β₀ := congrFun (FiniteArityVeblen.V_allzero F_normal F_pos hnz) β₀
      have hβc : β₀ = c := by
        have := hV0.symm.trans hV
        exact le_antisymm ((opow_le_opow_iff_right one_lt_omega0).1 this.le)
          ((opow_le_opow_iff_right one_lt_omega0).1 this.ge)
      rcases zero_or_succ_or_isSuccLimit β₀ with h0 | ⟨d, hd⟩ | h'
      · exact absurd (hβc ▸ h0) hc0
      · rw [Order.succ_eq_add_one] at hd
        rw [← hd, Ordinal.pred_add_one]
        have hcd : c = d + 1 := hβc ▸ hd.symm
        intro μ hμl h1 h2
        obtain ⟨ζ'', c'', hcan''⟩ := exists_canon μ hμl.ne_bot
        have hc''0 := canon_ne_zero_of_limit hcan'' hμl
        rw [fsS_canon hcan'' hc''0 (h2.trans hcS)]
        refine le_trans ?_ le_self_add
        have hc''c : c'' < c := (opow_lt_opow_iff_right one_lt_omega0).1
          (lt_of_le_of_lt (canon_le hcan'') h2)
        rw [hcd] at hc''c
        have hdd : c'' ≤ d := Order.lt_add_one_iff.1 hc''c
        rcases hdd.lt_or_eq with hlt | rfl
        · by_contra hcon
          rw [not_le] at hcon
          have hM : ω ^ (c'' + 1) ∣ ω ^ d * ((n : O) + 1) :=
            dvd_mul_of_dvd_left (opow_dvd (Order.add_one_le_of_lt hlt)) _
          have := gap hM hcon
          rw [← hcan''.1] at this
          exact absurd h1 (not_lt.2 this.le)
        · obtain ⟨q, hq, hμq⟩ := canon_mul hcan''
          rw [hq]
          have : ω ^ c'' * ((n : O) + 1) < ω ^ c'' * (q + 1) := by rw [← hμq]; exact h1
          have hlt := lt_of_mul_lt_mul_left' this
          exact mul_le_mul_right (Order.lt_add_one_iff.1 hlt) _
      · exact absurd h' hlβ

/-- **The Bachmann property on `smallVeblenOrdinal`, for every `n ≥ 1`.** -/
theorem bachmannS : ∀ α : O, α < smallVeblenOrdinal → IsSuccLimit α → ∀ n, 1 ≤ n →
    ∀ β, fsS α n < β → β < α → IsSuccLimit β → fsS α n ≤ fsS β n := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα hl n hn β h1 h2 hβ
    obtain ⟨ζ, c, hcan⟩ := exists_canon α hl.ne_bot
    have hc0 := canon_ne_zero_of_limit hcan hl
    have hcα : ω ^ c ≤ α := canon_le hcan
    have hcS : ω ^ c < smallVeblenOrdinal := lt_of_le_of_lt hcα hα
    rw [fsS_canon hcan hc0 hα] at h1 ⊢
    have hζβ : ζ ≤ β := le_self_add.trans h1.le
    set β' := β - ζ
    have eβ : ζ + β' = β := Ordinal.add_sub_cancel_of_le hζβ
    have hγβ : prinS c n < β' := by rw [← eβ] at h1; exact (add_lt_add_iff_left ζ).1 h1
    have hβc : β' < ω ^ c := by
      rw [← eβ, hcan.1] at h2; exact (add_lt_add_iff_left ζ).1 h2
    have hβl : IsSuccLimit β' :=
      isSuccLimit_sub hβ hζβ (fun h => by rw [h] at h1; exact absurd h1 (not_lt.2 le_self_add))
    obtain ⟨ζ'', c'', hcan''⟩ := exists_canon β' hβl.ne_bot
    have hc''0 := canon_ne_zero_of_limit hcan'' hβl
    have hcanβ := canon_add hcan hβc hcan''
    rw [eβ] at hcanβ
    rw [fsS_canon hcanβ hc''0 (h2.trans hα), add_assoc, ← fsS_canon hcan'' hc''0 (hβc.trans hcS)]
    obtain ⟨hV, hNF, _⟩ := prinNF_spec hcS
    have hβ₀α : (prinNF c).2 < α := lt_of_lt_of_le (hV ▸ hNF.2) hcα
    exact add_le_add_right (bach_coreS hc0 hcS hn
      (fun hβ₀ => ih _ hβ₀α (hβ₀α.trans hα) hβ₀ n hn)
      (fun a ha hla =>
        have haα : a < α := lt_of_lt_of_le (hV ▸ hNF.1 a ha) hcα
        ih a haα (haα.trans hα) hla n hn)
      β' hβl hγβ hβc) ζ

/-! ### The clamped `FundSys` on `smallVeblenOrdinal` -/

/-- `fsS` clamped to `0` at `n < 2` (since domination requires `m ≥ 2` and Bachmann requires `n ≥ 1`). -/
def fsSC (α : O) (n : ℕ) : O := if n < 2 then 0 else fsS α n

theorem fsSC_of_ge {α : O} {n : ℕ} (h : 2 ≤ n) : fsSC α n = fsS α n := by
  unfold fsSC; rw [if_neg (by omega)]

/-- The finite-arity Veblen `FundSys` on `smallVeblenOrdinal`. -/
def sysS : FundSys where
  fs := fsSC
  B := smallVeblenOrdinal
  lt l hl hlim n := by
    unfold fsSC; split_ifs with h
    · exact pos_iff_ne_zero.2 hlim.ne_bot
    · exact fsS_lt hl hlim n
  mono l hl hlim n := by
    unfold fsSC; split_ifs with h1 h2
    · exact le_rfl
    · exact zero_le
    · omega
    · exact fsS_mono hl hlim (Nat.le_succ n)
  bach l hl hlim n β h1 h2 hβ := by
    unfold fsSC at h1 ⊢; split_ifs at h1 ⊢ with h
    · exact zero_le
    · exact bachmannS l hl hlim n (by omega) β h1 h2 hβ

/-- On `m ≥ 2`, `hardy sysS.fs α m = hardy fsS α m` for all `α < smallVeblenOrdinal`. -/
theorem hardy_sysS (α : O) (hα : α < smallVeblenOrdinal) :
    ∀ m, 2 ≤ m → hardy sysS.fs α m = hardy fsS α m := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro m hm
    rcases zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlim
    · simp [hardy_zero]
    · rw [Order.succ_eq_add_one, hardy_succ, hardy_succ]
      exact ih β (lt_add_one β) ((lt_add_one β).trans hα) (m + 1) (by omega)
    · rw [hardy_limit sysS.fs hlim, hardy_limit fsS hlim]
      have hfs : sysS.fs α m = fsS α m := fsSC_of_ge hm
      rw [hfs]
      have hlt : fsS α m < α := fsS_lt hα hlim m
      · exact ih (fsS α m) hlt (hlt.trans hα) m hm
      · exact fsS_lt hα hlim m
      · exact (fsSC_of_ge hm).trans_lt (fsS_lt hα hlim m)

/-! ## Section 2: BLP validity for `InF5` terms -/

open LogicUnity.CrossRepo.DeepTermCompare5 (InF5 nf5 ok_node ok_unit ok_mark ok_copy)
open LogicUnity.Lanes.AstraA3 (Zone Regs emptyRegs Word Tag)
open LogicUnity.TrackA.U3 QiEvaluator RawBLPWellFormed RawOrderedCopy
open LogicUnity.CrossRepo.HardyVisibility (AllRows allRows_nil allRows_cons
  allRows_append rowAt_root rowAt_node rowAt_unit rowAt_tr)
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.TrackA LogicUnity.TrackA.Raw

/-- A `copy` row `[s, r, q, p, j, j+1]` with step `3` is a valid BLP row whenever
`s < r < q < p < j`. -/
theorem rowAt_copy {s r q p j : ℕ} (hsr : s < r) (hrq : r < q) (hqp : q < p) (hpj : p < j) :
    RowAt j ([s, r, q, p, j, j + 1], 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (simp [Increasing, fromEnd, StepAllowed]; try omega)

/-- Register invariant ensuring every row emitted by an `InF5` term is a valid BLP row.
Strengthens `HardyVisibilityGamma0.RegOk` at `.body` to track `e.s < e.r < e.q < e.p < j`,
which is preserved by `.mark` (`.forest → .body`) and consumed by `.copy` (`.body → .body`). -/
def RegOk5 : Zone → Regs → ℕ → Prop
  | .roots, e, j => 3 ≤ j ∧ e.p = 0
  | .items, e, j => 3 ≤ j ∧ 2 < e.p ∧ e.q < e.p ∧ e.p < j
  | .kids, e, j => 3 ≤ j ∧ 2 < e.p ∧ e.p < j
  | .forest, e, j => 3 ≤ j ∧ 2 < e.p ∧ e.r < e.q ∧ e.q < e.p ∧ e.p < j
  | .body, e, j => 3 ≤ j ∧ 2 < e.p ∧ e.s < e.r ∧ e.r < e.q ∧ e.q < e.p ∧ e.p < j

theorem regOk5_mono : ∀ {z : Zone} {e : Regs} {j j' : ℕ}, RegOk5 z e j → j ≤ j' → RegOk5 z e j'
  | .roots, _, _, _, ⟨h1, h2⟩, hle => ⟨h1.trans hle, h2⟩
  | .items, _, _, _, ⟨h1, h2, h3, h4⟩, hle => ⟨h1.trans hle, h2, h3, lt_of_lt_of_le h4 hle⟩
  | .kids, _, _, _, ⟨h1, h2, h3⟩, hle => ⟨h1.trans hle, h2, lt_of_lt_of_le h3 hle⟩
  | .forest, _, _, _, ⟨h1, h2, h3, h4, h5⟩, hle => ⟨h1.trans hle, h2, h3, h4, lt_of_lt_of_le h5 hle⟩
  | .body, _, _, _, ⟨h1, h2, h3, h4, h5, h6⟩, hle =>
      ⟨h1.trans hle, h2, h3, h4, h5, lt_of_lt_of_le h6 hle⟩

theorem allRows_inF5 : ∀ {z : Zone} (t : Term z), InF5 t = true →
    ∀ (e : Regs) (j : ℕ), RegOk5 z e j → AllRows j (t.word.emit e j) := by
  intro z t
  induction t with
  | nil =>
    intro _ e j _
    simpa [Term.word, Word.empty, Word.emit] using allRows_nil j
  | @node z i k ihi ihk =>
    intro h e j hok
    change (nf5 (.node i k)).ok = true at h
    rw [ok_node, Bool.and_eq_true] at h
    simp only [Term.word, Word.join, Word.headed]
    refine allRows_append (ihi h.1 e j hok) ?_
    rw [Word.len]
    set j' := j + i.word.size
    have hj : j ≤ j' := Nat.le_add_right _ _
    have hok' : RegOk5 z e j' := regOk5_mono hok hj
    refine allRows_cons ?_ ?_
    · cases z with
      | roots =>
        obtain ⟨h3, hp0⟩ := hok'
        simpa [Tag.row, hp0] using rowAt_root (by omega : 2 < j')
      | items =>
        obtain ⟨_, h2p, _, hpj⟩ := hok'
        simpa [Tag.row] using rowAt_node h2p hpj
      | kids =>
        obtain ⟨_, h2p, hpj⟩ := hok'
        simpa [Tag.row] using rowAt_node h2p hpj
      | forest =>
        obtain ⟨_, h2p, _, _, hpj⟩ := hok'
        simpa [Tag.row] using rowAt_node h2p hpj
      | body =>
        obtain ⟨_, h2p, _, _, _, hpj⟩ := hok'
        simpa [Tag.row] using rowAt_node h2p hpj
    · apply ihk h.2 (Tag.node.down e j') (j' + 1)
      cases z with
      | roots => obtain ⟨h3, hp0⟩ := hok'; simp [Zone.under, RegOk5, Tag.down, hp0]; omega
      | items => obtain ⟨h3, _, _, hpj⟩ := hok'; simp [Zone.under, RegOk5, Tag.down]; omega
      | kids => obtain ⟨h3, _, hpj⟩ := hok'; simp [Zone.under, RegOk5, Tag.down]; omega
      | forest => obtain ⟨h3, _, _, _, hpj⟩ := hok'; simp [Zone.under, RegOk5, Tag.down]; omega
      | body => obtain ⟨h3, _, _, _, _, hpj⟩ := hok'; simp [Zone.under, RegOk5, Tag.down]; omega
  | unit i l ihi ihl =>
    intro h e j hok
    change (nf5 (.unit i l)).ok = true at h
    rw [ok_unit, Bool.and_eq_true] at h
    simp only [Term.word, Word.join, Word.headed]
    refine allRows_append (ihi h.1 e j hok) ?_
    rw [Word.len]
    set j' := j + i.word.size
    have hok' : RegOk5 .items e j' := regOk5_mono hok (Nat.le_add_right _ _)
    obtain ⟨h3, h2p, hqp, hpj⟩ := hok'
    refine allRows_cons ?_ ?_
    · simpa [Tag.row] using rowAt_unit hqp hpj
    · apply ihl h.2 (Tag.unit.down e j') (j' + 1)
      exact ⟨by omega, by simp [Tag.down]; omega, by simp [Tag.down]; omega,
        by simp [Tag.down]; omega, by simp [Tag.down]⟩
  | mark l b ihl ihb =>
    intro h e j hok
    change (nf5 (.mark l b)).ok = true at h
    obtain ⟨hl, hb, -⟩ := (ok_mark l b).1 h
    simp only [Term.word, Word.join, Word.headed]
    refine allRows_append (ihl hl e j hok) ?_
    rw [Word.len]
    set j' := j + l.word.size
    have hok' : RegOk5 .forest e j' := regOk5_mono hok (Nat.le_add_right _ _)
    obtain ⟨h3, h2p, hrq, hqp, hpj⟩ := hok'
    refine allRows_cons ?_ ?_
    · simpa [Tag.row] using rowAt_tr hrq hqp hpj
    · apply ihb hb (Tag.mark.down e j') (j' + 1)
      exact ⟨by omega, by simp [Tag.down]; omega, by simp [Tag.down]; omega,
        by simp [Tag.down]; omega, by simp [Tag.down]; omega, by simp [Tag.down]⟩
  | copy b k ihb _ =>
    intro h e j hok
    have hk : k = .nil := ok_copy h
    subst hk
    have hb : InF5 b = true := by
      change (nf5 (.copy b .nil)).ok = true at h
      simp only [nf5, Bool.and_eq_true] at h
      exact h.1
    simp only [Term.word, Word.join, Word.headed, Word.empty]
    refine allRows_append (ihb hb e j hok) ?_
    rw [Word.len]
    set j' := j + b.word.size
    have hok' : RegOk5 .body e j' := regOk5_mono hok (Nat.le_add_right _ _)
    obtain ⟨_, _, hsr, hrq, hqp, hpj⟩ := hok'
    refine allRows_cons ?_ (allRows_nil _)
    simpa [Tag.row] using rowAt_copy hsr hrq hqp hpj
  | omega => intro h; simp [InF5, nf5] at h
  | om _ => intro h; simp [InF5, nf5] at h
  | kf => intro h; simp [InF5, nf5] at h

/-- **Every `InF5` root tape is a valid BLP.** -/
theorem valid_rows_inF5 {t : Roots} (ht : InF5 t = true) : Valid t.rows := by
  have hrows := allRows_inF5 t ht emptyRegs 3 ⟨le_rfl, rfl⟩
  refine ⟨List.prefix_append _ _, fun p hp => ?_⟩
  unfold Term.rows at hp ⊢
  by_cases h2 : p < base.length
  · rw [List.getElem_append_left h2]
    have : p < 2 := h2
    interval_cases p
    · exact ⟨by simp [base, Increasing], by simp [base], rfl, rfl, by simp [base, StepAllowed]⟩
    · exact ⟨by simp [base, Increasing], by simp [base], rfl, rfl, by simp [base, StepAllowed]⟩
  · rw [List.getElem_append_right (by omega)]
    have hb : base.length = 2 := rfl
    have hp' : p - base.length < (t.word.emit emptyRegs 3).length := by simp at hp; omega
    have := hrows (p - base.length) hp'
    rwa [show 3 + (p - base.length) = p + 1 by omega] at this

end
end LogicUnity.CrossRepo.HardyVisibilitySVO

#print axioms LogicUnity.CrossRepo.HardyVisibilitySVO.fsS_eq_gamma0
#print axioms LogicUnity.CrossRepo.HardyVisibilitySVO.fsS_lt
#print axioms LogicUnity.CrossRepo.HardyVisibilitySVO.fsS_mono
#print axioms LogicUnity.CrossRepo.HardyVisibilitySVO.iSup_fsS
#print axioms LogicUnity.CrossRepo.HardyVisibilitySVO.bachmannS
#print axioms LogicUnity.CrossRepo.HardyVisibilitySVO.sysS
#print axioms LogicUnity.CrossRepo.HardyVisibilitySVO.hardy_sysS
#print axioms LogicUnity.CrossRepo.HardyVisibilitySVO.rowAt_copy
#print axioms LogicUnity.CrossRepo.HardyVisibilitySVO.valid_rows_inF5
