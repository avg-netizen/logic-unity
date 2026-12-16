import LogicUnity.CrossRepo.RnIndexOmegaOmega
import LogicUnity.CrossRepo.RnSigmaRefutation

/-!
# Unconditional `Γ₀` Lower Bound on `G₀`, `V(G₀)`, and `canonicalAnswer 2` in Pure `R₂`

Formalizes a unified Veblen `PatBase`/`Cov` domination-and-κ-index engine over a single inductive
term type `GTm` spanning all ordinals below the Feferman–Schütte ordinal `Γ₀ = Ordinal.gamma 0`,
and applies `Σ₂`-reflection of `G₀` (`c <₂ b <₁ d ∧ c <₂ d`, Wilken 2021 §3.1 p. 20) to prove
unconditionally from `presents (· ≤ 2) false rows` alone (zero `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Unified `GTm` Veblen engine below `Γ₀`:**
   - `dom`: domination for every `t : GTm` by plain structural induction on `GTm`.
   - `rank`, `rank_idx`: `ω ^ val t ∣ x` and (below `coreBound`) `ω ^ val t ∣ idxBelow x`.
   - `veblen_dvd_patBase`, `veblen_le_patBase`, `veblen_dvd_idxBelow_patBase`,
     `veblen_le_idxBelow_patBase`: `veblen ((1 + ω * val t) + k) 0` divides and bounds `c`
     and `idxBelow c` for every `PatBase rows t k c d`.
2. **Alternating `<₂, <₁`-chains and `Σ₂`-reflection of `G₀`:**
   - `altChain_patBase`: every `(n + 1)`-link alternating chain
     `α₀ <₂ β₀ <₁ α₁ <₂ β₁ <₁ … <₁ α_n <₂ β_n` realizes `PatBase rows (gammaTerm n) 0 α₀ β_n`,
     where `(fun α => veblen α 0)^[n] 0 ≤ val (gammaTerm n)`.
   - `g0_alt_chain_reflect` & `g0_exists_altChain`: every `G₀`-configuration
     `c <₂ b <₁ d ∧ c <₂ d` produces `(n + 1)`-link alternating chains cofinally below `c`
     for every `n : ℕ`.
3. **Unconditional `Γ₀` lower bounds:**
   - `gamma0_dvd_g0`, `gamma0_le_g0`: every `G₀`-configuration satisfies `Γ₀ ∣ c` and `Γ₀ ≤ c`.
   - `gamma0_dvd_idxBelow_g0`, `gamma0_le_idxBelow_g0`: below `coreBound`,
     `Γ₀ ∣ idxBelow c` and `Γ₀ ≤ idxBelow c`.
   - `g0Code_pattern`: `g0Code` (valid 3-point order-2 code for `0 <₂ 1 <₁ 2 ∧ 0 <₂ 2`)
     satisfies `pattern 2 g0Code`.
   - `gamma0_lt_g0Value`, `gamma0_le_valueIndex_g0`:
     `Γ₀ < g0Value` and `Γ₀ ≤ valueIndex g0Canon`.
   - `gamma0_lt_canonicalAnswer`, `gamma0_lt_unmarkedOrderType`:
     `Γ₀ < canonicalAnswer 2 = unmarkedOrderType`.
-/

namespace LogicUnity.CrossRepo.RnGammaZero

open Classical OriginalProblems.Patterns Ordinal Proofs.N61
open Order (IsSuccLimit isNormal_iff)
open Alexander313.Carlson (coreBound)
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.le Ex.comp Ex.guard Ex.reflect Ex.lift
  rowOne_of_rowTwo opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt lt_add_cases)
open LogicUnity.CrossRepo.RnKappaIndex
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnCodedMinima (codeValue_eq_canonical codeValue_valueIs)
open LogicUnity.CrossRepo.RnEncoderCore
open LogicUnity.CrossRepo.RnIndexOmegaOmega (idxBelow exists_lt_of_lt_idxBelow
  succ_valueIndex_le_idxBelow idxBelow_mono idxBelow_eq_valueIndex lt_root_of_canonical_lt
  idxBelow_lt_of_lt_root idxBelow_pos_of_pos)
open LogicUnity.CrossRepo.RnUnmarkedCore313 (unmarkedOrderType)
open scoped Ordinal

variable {rows : Rows}

/-! ### 1. Ordinal & Veblen arithmetic helpers -/

theorem omega0_opow_veblen_of_pos {α : Ord} (hα : (0 : Ord) < α) (β : Ord) :
    (ω : Ord) ^ veblen α β = veblen α β := by
  rw [← veblen_zero_apply]
  exact veblen_veblen_of_lt (by exact hα) β

theorem veblen_pos_all (α β : Ord) : (0 : Ord) < veblen α β :=
  veblen_pos

theorem iterate_veblen_lt {α β γ δ : Ord} (hα : α < β) (hγ : γ < veblen β δ) :
    ∀ k : ℕ, (veblen α)^[k] γ < veblen β δ
  | 0 => hγ
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := iterate_veblen_lt hα hγ k
    have hfp : veblen α (veblen β δ) = veblen β δ := veblen_veblen_of_lt (by exact hα) δ
    exact (veblen_lt_veblen_iff_right.2 ih).trans_eq hfp

theorem add_one_lt_veblen_of_lt {α β γ : Ord} (hα : (0 : Ord) < α) (h : β < γ) :
    veblen α β + 1 < veblen α γ := by
  have hlt : veblen α β < veblen α γ := veblen_lt_veblen_iff_right.2 h
  have hlim : IsSuccLimit (veblen α γ) := by
    rw [← omega0_opow_veblen_of_pos hα γ]
    exact isSuccLimit_opow_left isSuccLimit_omega0 (veblen_pos_all α γ).ne'
  exact hlim.add_one_lt hlt

/-- Fundamental decomposition below `veblen (α + 1) β`. -/
theorem veblen_succ_split (α β γ : Ord) (h : γ < veblen (α + 1) β) :
    (∃ k : ℕ, γ < (veblen α)^[k] 0) ∨
    (∃ ν < β, ∃ k : ℕ, γ < (veblen α)^[k] (veblen (α + 1) ν + 1)) := by
  rw [veblen_add_one] at h
  rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨ν, rfl⟩ | hlim
  · left
    rw [deriv_zero_right] at h
    exact lt_nfp_iff.1 h
  · right
    rw [Order.succ_eq_add_one, deriv_add_one] at h
    obtain ⟨k, hk⟩ := lt_nfp_iff.1 h
    exact ⟨ν, lt_add_one ν, k, by rwa [veblen_add_one]⟩
  · rw [deriv_limit _ hlim] at h
    haveI : Small.{0} { a : Ordinal.{0} // a < β } := small_Iio β
    obtain ⟨⟨ν, hν⟩, hγ⟩ := Ordinal.lt_iSup_iff.1 h
    right
    refine ⟨ν, hν, 0, ?_⟩
    simp only [Function.iterate_zero, id_eq]
    rw [veblen_add_one]
    exact hγ.trans (lt_add_one _)

private theorem list_Iio_limit_bound {lam : Ord} (hlam : IsSuccLimit lam)
    (l : List (Set.Iio lam)) :
    ∃ ξ < lam, ∀ i ∈ l, i.1 < ξ := by
  induction l with
  | nil => exact ⟨0, hlam.bot_lt, fun _ hi => (List.not_mem_nil hi).elim⟩
  | cons a tl ih =>
    obtain ⟨ξ, hξ, hm⟩ := ih
    refine ⟨Order.succ (max a.1 ξ), hlam.succ_lt (max_lt a.2 hξ), fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact (le_max_left i.1 ξ).trans_lt (Order.lt_succ _)
    · exact ((hm i hi).le.trans (le_max_right a.1 ξ)).trans_lt (Order.lt_succ _)

private theorem list_foldr_veblen_lt_zero {lam ξ : Ord} (l : List (Set.Iio lam))
    (hξ : ∀ i ∈ l, i.1 < ξ) :
    List.foldr (fun i : Set.Iio lam => veblen i.1) 0 l < veblen ξ 0 := by
  induction l with
  | nil => exact veblen_pos_all _ _
  | cons a tl ih =>
    simp only [List.foldr_cons]
    have ha : a.1 < ξ := hξ a List.mem_cons_self
    have htl := ih (fun i hi => hξ i (List.mem_cons_of_mem _ hi))
    exact (veblen_lt_veblen_iff_right.2 htl).trans_eq (veblen_veblen_of_lt (by exact ha) 0)

private theorem list_foldr_veblen_le {lam ξ : Ord} (l : List (Set.Iio lam)) (base : Ord)
    (hξ : ∀ i ∈ l, i.1 < ξ) :
    List.foldr (fun i : Set.Iio lam => veblen i.1) base l ≤ veblen ξ base := by
  induction l with
  | nil => exact right_le_veblen _ _
  | cons a tl ih =>
    simp only [List.foldr_cons]
    have ha : a.1 < ξ := hξ a List.mem_cons_self
    have htl := ih (fun i hi => hξ i (List.mem_cons_of_mem _ hi))
    exact (veblen_le_veblen_iff_right.2 htl).trans_eq (veblen_veblen_of_lt (by exact ha) base)

/-- Fundamental decomposition below `veblen lam β` for any limit ordinal `lam`. -/
theorem veblen_limit_split {lam : Ord} (hlam : IsSuccLimit lam) (β γ : Ord)
    (h : γ < veblen lam β) :
    (∃ ξ < lam, γ < veblen ξ 0) ∨
    (∃ ν < β, ∃ ξ < lam, γ < veblen ξ (veblen lam ν + 1)) := by
  have hne : lam ≠ 0 := hlam.bot_lt.ne'
  rw [veblen_of_ne_zero hne] at h
  rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨ν, rfl⟩ | hlim
  · left
    rw [derivFamily_zero] at h
    obtain ⟨l, hl⟩ := lt_nfpFamily_iff.1 h
    obtain ⟨ξ, hξ, hm⟩ := list_Iio_limit_bound hlam l
    exact ⟨ξ, hξ, hl.trans (list_foldr_veblen_lt_zero l hm)⟩
  · right
    rw [Order.succ_eq_add_one, derivFamily_add_one] at h
    obtain ⟨l, hl⟩ := lt_nfpFamily_iff.1 h
    obtain ⟨ξ, hξ, hm⟩ := list_Iio_limit_bound hlam l
    have hbase : veblen lam ν + 1 = derivFamily (fun i : Set.Iio lam => veblen i.1) ν + 1 := by
      rw [veblen_of_ne_zero hne]
    rw [← hbase] at hl
    exact ⟨ν, lt_add_one ν, ξ, hξ, hl.trans_le (list_foldr_veblen_le l (veblen lam ν + 1) hm)⟩
  · right
    rw [derivFamily_limit _ hlim] at h
    haveI : Small.{0} { a : Ordinal.{0} // a < β } := small_Iio β
    obtain ⟨⟨ν, hν⟩, hγ⟩ := Ordinal.lt_iSup_iff.1 h
    refine ⟨ν, hν, 0, hlam.bot_lt, ?_⟩
    rw [← veblen_of_ne_zero hne] at hγ
    exact (hγ.trans (lt_add_one _)).trans_le (right_le_veblen _ _)

theorem one_add_omega0_mul_of_pos {α : Ord} (hα : (0 : Ord) < α) :
    (1 : Ord) + ω * α = ω * α := by
  have hle : (ω : Ord) ≤ ω * α := by
    simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.2 hα) (ω : Ord)
  have h1 : (1 : Ord) + ω = ω := one_add_omega0
  rw [← Ordinal.add_sub_cancel_of_le hle, ← add_assoc, h1]

theorem lt_omega0_mul_split {α ξ : Ord} (hξ : ξ < ω * α) :
    ∃ α' < α, ∃ m : ℕ, ξ = ω * α' + (m : Ord) := by
  have hdiv : ξ / ω < α := (Ordinal.lt_mul_iff_div_lt omega0_pos.ne').1 hξ
  have hmod : ξ % ω < ω := Ordinal.mod_lt ξ omega0_pos.ne'
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 hmod
  refine ⟨ξ / ω, hdiv, m, ?_⟩
  rw [← hm, Ordinal.div_add_mod]

theorem level_lt_omega0_mul {α' α : Ord} (h : α' < α) (m : ℕ) :
    ((1 : Ord) + ω * α') + ((m + 1 : ℕ) : Ord) < ω * α := by
  have h1 : (1 : Ord) + ω * α' ≤ ω * α' + 1 := by
    rcases eq_zero_or_pos α' with rfl | hpos
    · simp
    · rw [one_add_omega0_mul_of_pos hpos]; exact le_self_add
  have hstep : ((1 : Ord) + ω * α') + ((m + 1 : ℕ) : Ord) ≤ ω * α' + ((m + 2 : ℕ) : Ord) := by
    calc ((1 : Ord) + ω * α') + ((m + 1 : ℕ) : Ord)
        ≤ (ω * α' + 1) + ((m + 1 : ℕ) : Ord) := add_le_add_left h1 _
      _ = ω * α' + ((1 : Ord) + ((m + 1 : ℕ) : Ord)) := add_assoc _ _ _
      _ = ω * α' + ((m + 2 : ℕ) : Ord) := by
          congr 1; norm_cast; omega
  have hlt : ω * α' + ((m + 2 : ℕ) : Ord) < ω * α' + ω :=
    (add_lt_add_iff_left _).2 (natCast_lt_omega0 (m + 2))
  have hle : ω * α' + ω ≤ ω * α := by
    rw [← mul_add_one]
    exact mul_le_mul_right (Order.add_one_le_of_lt h) ω
  exact hstep.trans_lt (hlt.trans_le hle)

theorem omega0_opow_gamma0 : (ω : Ord) ^ (Γ₀ : Ord) = (Γ₀ : Ord) := by
  have hg : veblen (Γ₀ : Ord) 0 = (Γ₀ : Ord) := veblen_gamma_zero 0
  have hpos : (0 : Ord) < (Γ₀ : Ord) := veblen_pos.trans_eq hg
  rw [← veblen_zero_apply]
  simpa only [hg] using veblen_veblen_of_lt hpos (0 : Ord)

theorem gamma0_eq_nfp : (Γ₀ : Ord) = Ordinal.nfp (fun α => veblen α 0) 0 := by
  rw [Ordinal.gamma, Ordinal.deriv_zero_right]

theorem veblen_le_veblen_of_le_left {a b : Ord} (h : a ≤ b) (c : Ord) :
    veblen a c ≤ veblen b c := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact ((isNormal_veblen a).monotone (right_le_veblen b c)).trans_eq (veblen_veblen_of_lt hlt c)

theorem isSuccLimit_of_rowTwo_left (hR : presents (· ≤ 2) false rows) {c d : Ord}
    (hcd : c < d) (h2 : rows 2 c d) : IsSuccLimit c :=
  Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) hcd h2

theorem isSuccLimit_of_rowTwo_right (hR : presents (· ≤ 2) false rows) {c d : Ord}
    (hcd : c < d) (h2 : rows 2 c d) : IsSuccLimit d :=
  RnAllRowCore313.strict_row_target_isLimit hR (by decide : 2 ≤ 2) le_rfl (by decide : 2 ≤ 2) hcd h2

/-! ### 2. `GTm`, `PatSucc`, `PatLim`, `Cov`, `PatBase`, and `Ex` (`Σ₁`) preservation -/

/-- Ordinal terms below `Γ₀`:
- `nil`: `0`
- `zeroNode b r`: `ω ^ val b + val r`
- `baseNode t k b r`: `veblen ((1 + ω * val t) + k) (val b) + val r` -/
inductive GTm where
  | nil : GTm
  | zeroNode (b r : GTm) : GTm
  | baseNode (t : GTm) (k : ℕ) (b r : GTm) : GTm

/-- Ordinal value of a `GTm` term. -/
noncomputable def val : GTm → Ord
  | .nil => 0
  | .zeroNode b r => (ω : Ord) ^ val b + val r
  | .baseNode t k b r => veblen (((1 : Ord) + ω * val t) + (k : Ord)) (val b) + val r

/-- Veblen level `(1 + ω * val t) + k` for `baseNode t k`. -/
noncomputable def lvlOrd (t : GTm) (k : ℕ) : Ord :=
  ((1 : Ord) + ω * val t) + (k : Ord)

theorem lvlOrd_pos (t : GTm) (k : ℕ) : (0 : Ord) < lvlOrd t k :=
  lt_of_lt_of_le (zero_lt_one.trans_le le_self_add) le_self_add

theorem val_pos_of_ne_nil : ∀ {t : GTm}, t ≠ .nil → (0 : Ord) < val t
  | .nil, h => (h rfl).elim
  | .zeroNode b _, _ => (opow_pos (val b) omega0_pos).trans_le le_self_add
  | .baseNode _ _ _ _, _ => (veblen_pos_all _ _).trans_le le_self_add

theorem val_eq_zero_iff {t : GTm} : val t = 0 ↔ t = .nil := by
  constructor
  · intro h; by_contra hne; exact (val_pos_of_ne_nil hne).ne' h
  · rintro rfl; rfl

/-- Iterate `<₂`-extensions `k` times above a base relation `P` on `(c, b)`. -/
def PatSucc (rows : Rows) (P : Ord → Ord → Prop) : ℕ → Ord → Ord → Prop
  | 0, c, d => P c d
  | k + 1, c, d => (∃ b, PatSucc rows P k c b ∧ b < d) ∧ rows 2 c d

/-- Base `R₂`-pattern for level `1 + ω * val t`:
- for `t = .nil` (level `1`): `c < d ∧ rows 2 c d`;
- for `t ≠ .nil` (level `ω * val t`): `∃ γ, c < γ ∧ rows 2 c γ ∧ Cov_t γ d ∧ rows 1 γ d`. -/
def PatLim (rows : Rows) (t : GTm) (Cov_t : Ord → Ord → Prop) (c d : Ord) : Prop :=
  match t with
  | .nil => c < d ∧ rows 2 c d
  | _ => ∃ γ, (c < γ ∧ rows 2 c γ) ∧ (Cov_t γ d ∧ rows 1 γ d)

/-- Covering relation `Cov rows t u y` by plain structural recursion on `GTm`. -/
def Cov (rows : Rows) : GTm → Ord → Ord → Prop
  | .nil, u, y => u ≤ y
  | .zeroNode b r, u, y =>
      ∃ z₁, (∃ x, u < x ∧ (Cov rows b x z₁ ∧ rows 1 x z₁)) ∧ Cov rows r z₁ y
  | .baseNode t k b r, u, y =>
      ∃ e, (∃ c, u < c ∧
        (∃ d, PatSucc rows (PatLim rows t (Cov rows t)) k c d ∧ Cov rows b d e) ∧
        rows 1 c e) ∧ Cov rows r e y

/-- Unified base `R₂`-pattern for Veblen level `lvlOrd t k = (1 + ω * val t) + k`. -/
abbrev PatBase (rows : Rows) (t : GTm) (k : ℕ) (c d : Ord) : Prop :=
  PatSucc rows (PatLim rows t (Cov rows t)) k c d

/-- Full pattern for `baseNode t k b` at `(c, e)`. -/
def Pat (rows : Rows) (t : GTm) (k : ℕ) (b : GTm) (c e : Ord) : Prop :=
  (∃ d, PatBase rows t k c d ∧ Cov rows b d e) ∧ rows 1 c e

theorem PatSucc.lt {P : Ord → Ord → Prop} (hP : ∀ {c d}, P c d → c < d) :
    ∀ {k : ℕ} {c d : Ord}, PatSucc rows P k c d → c < d
  | 0, _, _, h => hP h
  | _ + 1, _, _, ⟨⟨_, hb, hbd⟩, _⟩ => (PatSucc.lt hP hb).trans hbd

theorem PatSucc.rowOne (hR : presents (· ≤ 2) false rows) {P : Ord → Ord → Prop}
    (hP : ∀ {c d}, P c d → rows 1 c d) :
    ∀ {k : ℕ} {c d : Ord}, PatSucc rows P k c d → rows 1 c d
  | 0, _, _, h => hP h
  | _ + 1, _, _, ⟨_, h2⟩ => rowOne_of_rowTwo hR h2

theorem PatSucc.ex {P : Ord → Ord → Prop} (hP : Ex rows P) (hPle : ∀ {c d}, P c d → c ≤ d) :
    ∀ k : ℕ, Ex rows (PatSucc rows P k)
  | 0 => hP
  | k + 1 =>
      ((PatSucc.ex hP hPle k).comp Ex.lt (fun _ _ h => h.le)).guard (k := 2) (by decide)

theorem Cov.le_and_lt :
    ∀ (t : GTm) {u y : Ord}, Cov rows t u y → u ≤ y ∧ (t ≠ .nil → u < y) := by
  intro t
  induction t with
  | nil => intro u y h; exact ⟨h, fun hne => (hne rfl).elim⟩
  | zeroNode b r ihb ihr =>
    rintro u y ⟨z₁, ⟨x, hux, hCb, _⟩, hCr⟩
    have hlt : u < y := hux.trans_le ((ihb hCb).1.trans (ihr hCr).1)
    exact ⟨hlt.le, fun _ => hlt⟩
  | baseNode t k b r iht ihb ihr =>
    rintro u y ⟨e, ⟨c, huc, ⟨d, hd, hCb⟩, _⟩, hCr⟩
    have hlim_lt : ∀ {x z}, PatLim rows t (Cov rows t) x z → x < z := by
      cases t with
      | nil => intro x z h; exact h.1
      | zeroNode _ _ =>
        rintro x z ⟨γ, ⟨hxγ, _⟩, hCt, _⟩
        exact hxγ.trans ((iht hCt).2 (by simp))
      | baseNode _ _ _ _ =>
        rintro x z ⟨γ, ⟨hxγ, _⟩, hCt, _⟩
        exact hxγ.trans ((iht hCt).2 (by simp))
    have hcd : c < d := PatSucc.lt hlim_lt hd
    have hlt : u < y := huc.trans (hcd.trans_le ((ihb hCb).1.trans (ihr hCr).1))
    exact ⟨hlt.le, fun _ => hlt⟩

theorem Cov.le {t : GTm} {u y : Ord} (h : Cov rows t u y) : u ≤ y :=
  (Cov.le_and_lt t h).1

theorem Cov.lt_of_ne_nil {t : GTm} (ht : t ≠ .nil) {u y : Ord} (h : Cov rows t u y) : u < y :=
  (Cov.le_and_lt t h).2 ht

theorem PatLim.lt {t : GTm} {c d : Ord} (h : PatLim rows t (Cov rows t) c d) : c < d := by
  cases t with
  | nil => exact h.1
  | zeroNode _ _ =>
    obtain ⟨γ, ⟨hcγ, _⟩, hCt, _⟩ := h
    exact hcγ.trans (Cov.lt_of_ne_nil (by simp) hCt)
  | baseNode _ _ _ _ =>
    obtain ⟨γ, ⟨hcγ, _⟩, hCt, _⟩ := h
    exact hcγ.trans (Cov.lt_of_ne_nil (by simp) hCt)

theorem PatBase.lt {t : GTm} {k : ℕ} {c d : Ord} (h : PatBase rows t k c d) : c < d :=
  PatSucc.lt (fun h' => PatLim.lt h') h

theorem PatLim.rowOne (hR : presents (· ≤ 2) false rows) {t : GTm} {c d : Ord}
    (h : PatLim rows t (Cov rows t) c d) : rows 1 c d := by
  cases t with
  | nil => exact rowOne_of_rowTwo hR h.2
  | zeroNode _ _ =>
    obtain ⟨γ, ⟨_, h2⟩, _, h1⟩ := h
    exact (laws hR).trans (rowOne_of_rowTwo hR h2) h1
  | baseNode _ _ _ _ =>
    obtain ⟨γ, ⟨_, h2⟩, _, h1⟩ := h
    exact (laws hR).trans (rowOne_of_rowTwo hR h2) h1

theorem PatBase.rowOne (hR : presents (· ≤ 2) false rows) {t : GTm} {k : ℕ} {c d : Ord}
    (h : PatBase rows t k c d) : rows 1 c d :=
  PatSucc.rowOne hR (fun h' => PatLim.rowOne hR h') h

theorem PatBase.source_pos (hR : presents (· ≤ 2) false rows) {t : GTm} {k : ℕ} {c d : Ord}
    (h : PatBase rows t k c d) : 0 < c := by
  cases k with
  | zero =>
    cases t with
    | nil => exact (isSuccLimit_of_rowTwo_left hR h.1 h.2).pos
    | zeroNode _ _ =>
      obtain ⟨γ, ⟨hcγ, h2⟩, _⟩ := h
      exact (isSuccLimit_of_rowTwo_left hR hcγ h2).pos
    | baseNode _ _ _ _ =>
      obtain ⟨γ, ⟨hcγ, h2⟩, _⟩ := h
      exact (isSuccLimit_of_rowTwo_left hR hcγ h2).pos
  | succ k' =>
    exact (isSuccLimit_of_rowTwo_left hR (PatBase.lt h) h.2).pos

theorem PatLim.ex_of_ex {t : GTm} (ht : Ex rows (Cov rows t)) :
    Ex rows (PatLim rows t (Cov rows t)) := by
  cases t with
  | nil => exact Ex.lt.guard (k := 2) (by decide)
  | zeroNode _ _ =>
    exact (Ex.lt.guard (k := 2) (by decide)).comp (ht.guard (k := 1) (by decide))
      (fun _ _ h => h.1.le)
  | baseNode _ _ _ _ =>
    exact (Ex.lt.guard (k := 2) (by decide)).comp (ht.guard (k := 1) (by decide))
      (fun _ _ h => h.1.le)

theorem Cov.ex : ∀ t : GTm, Ex rows (Cov rows t)
  | .nil => Ex.le
  | .zeroNode b r =>
      (Ex.lt.comp ((Cov.ex b).guard (by decide)) (fun _ _ h => h.1.le)).comp
        (Cov.ex r) (fun _ _ h => h.le)
  | .baseNode t k b r =>
      have hPat : Ex rows (PatBase rows t k) :=
        PatSucc.ex (PatLim.ex_of_ex (Cov.ex t)) (fun h => (PatLim.lt h).le) k
      (Ex.lt.comp ((hPat.comp (Cov.ex b) (fun _ _ h => h.le)).guard (by decide))
        (fun _ _ ⟨⟨_, hP, hC⟩, _⟩ => (PatBase.lt hP).le.trans hC.le)).comp (Cov.ex r) (fun _ _ h => h.le)

theorem PatBase.ex (t : GTm) (k : ℕ) : Ex rows (PatBase rows t k) :=
  PatSucc.ex (PatLim.ex_of_ex (Cov.ex t)) (fun h => (PatLim.lt h).le) k

/-! ### 3. Reflection, iteration, and `Σ₁` helpers -/

theorem wrap_reflect (hR : presents (· ≤ 2) false rows) {x y z : Ord} {s : GTm}
    (hxy : rows 1 x y) (hz : z < y) (hC : Cov rows s x z) {u : Ord} (hu : u < x) :
    ∃ z' < x, ∃ x', u < x' ∧ (Cov rows s x' z' ∧ rows 1 x' z') := by
  have hxz : rows 1 x z := rowOne_between hR (by decide) hC.le hz.le hxy
  have hΦ : Ex rows (fun u z => ∃ x', u < x' ∧ (Cov rows s x' z ∧ rows 1 x' z)) :=
    Ex.lt.comp ((Cov.ex s).guard (by decide)) (fun _ _ h => h.1.le)
  exact hΦ.reflect hR hxy hu ⟨z, hz, x, hu, hC, hxz⟩

theorem wrap_reflect_at (hR : presents (· ≤ 2) false rows) {r x y z : Ord} {s : GTm}
    (hry : rows 1 r y) (hrx : r ≤ x) (hz : z < y) (hC : Cov rows s x z)
    (hxz : rows 1 x z) {u : Ord} (hu : u < r) :
    ∃ z' < r, ∃ x', u < x' ∧ (Cov rows s x' z' ∧ rows 1 x' z') := by
  have hΦ : Ex rows (fun u z => ∃ x', u < x' ∧ (Cov rows s x' z ∧ rows 1 x' z)) :=
    Ex.lt.comp ((Cov.ex s).guard (by decide)) (fun _ _ h => h.1.le)
  exact hΦ.reflect hR hry hu ⟨z, hz, x, hu.trans_le hrx, hC, hxz⟩

theorem pat_reflect (hR : presents (· ≤ 2) false rows) {t b : GTm} {k : ℕ} {c e e' : Ord}
    (hce : rows 1 c e) (he' : e' < e) (hP : Pat rows t k b c e') :
    ∀ u < c, ∃ z < c, Cov rows (.baseNode t k b .nil) u z := by
  intro u hu
  have hΦ : Ex rows (fun u z => ∃ x, u < x ∧ Pat rows t k b x z) :=
    Ex.lt.comp (((PatBase.ex t k).comp (Cov.ex b) (fun _ _ h => h.le)).guard (by decide))
      (fun _ _ ⟨⟨_, hP, hC⟩, _⟩ => (PatBase.lt hP).le.trans hC.le)
  obtain ⟨z', hz', x, hux, hPx⟩ := hΦ.reflect hR hce hu ⟨e', he', c, hu, hP⟩
  exact ⟨z', hz', z', ⟨x, hux, hPx⟩, le_rfl⟩

/-- Repeat `zeroNode b` `m` times (value `ω ^ val b * m`). -/
def rep (b : GTm) : ℕ → GTm
  | 0 => .nil
  | m + 1 => .zeroNode b (rep b m)

theorem val_rep (b : GTm) : ∀ m : ℕ, val (rep b m) = (ω : Ord) ^ val b * (m : Ord)
  | 0 => by simp [rep, val]
  | m + 1 => by
    simp only [rep, val, val_rep b m]
    rw [← mul_one_add]
    congr 1
    norm_cast
    omega

theorem rep_cofinal (hR : presents (· ≤ 2) false rows) {x y z : Ord} {b : GTm}
    (hxy : rows 1 x y) (hz : z < y) (hC : Cov rows b x z) :
    ∀ m : ℕ, ∀ u < x, ∃ y' < x, Cov rows (rep b m) u y'
  | 0, u, hu => ⟨u, hu, le_rfl⟩
  | m + 1, u, hu => by
    obtain ⟨z₁, hz₁, x', hux', hCb, hx'1⟩ := wrap_reflect hR hxy hz hC hu
    obtain ⟨y', hy', hrm⟩ := rep_cofinal hR hxy hz hC m z₁ hz₁
    exact ⟨y', hy', z₁, ⟨x', hux', hCb, hx'1⟩, hrm⟩

/-- Iterate `baseNode t k · .nil` `m` times starting from `s`. -/
def iterBase (t : GTm) (k : ℕ) : ℕ → GTm → GTm
  | 0, s => s
  | m + 1, s => .baseNode t k (iterBase t k m s) .nil

theorem val_iterBase (t : GTm) (k : ℕ) (s : GTm) :
    ∀ m : ℕ, val (iterBase t k m s) = (veblen (lvlOrd t k))^[m] (val s)
  | 0 => rfl
  | m + 1 => by
    rw [iterBase, val, val, add_zero, val_iterBase t k s m, Function.iterate_succ_apply']
    rfl

/-- Iterate `zeroNode · .nil` `m` times starting from `s`. -/
def iterZero : ℕ → GTm → GTm
  | 0, s => s
  | m + 1, s => .zeroNode (iterZero m s) .nil

theorem val_iterZero (s : GTm) :
    ∀ m : ℕ, val (iterZero m s) = (veblen 0)^[m] (val s)
  | 0 => rfl
  | m + 1 => by
    rw [iterZero, val, val, add_zero, val_iterZero s m, Function.iterate_succ_apply',
      veblen_zero_apply]

theorem iterBase_cofinal (hR : presents (· ≤ 2) false rows) {t s : GTm} {k : ℕ} {c b d : Ord}
    (hb : PatBase rows t k c b) (hbd : b < d) (h2cd : rows 2 c d)
    (hs_c : ∀ u < c, ∃ z < c, Cov rows s u z)
    (hs_d : ∀ u < d, ∃ z < d, Cov rows s u z) :
    ∀ m : ℕ, (∀ u < c, ∃ z < c, Cov rows (iterBase t k m s) u z) ∧
             (∀ u < d, ∃ z < d, Cov rows (iterBase t k m s) u z)
  | 0 => ⟨hs_c, hs_d⟩
  | m + 1 => by
    obtain ⟨_, ih_d⟩ := iterBase_cofinal hR hb hbd h2cd hs_c hs_d m
    obtain ⟨e, hed, hCe⟩ := ih_d b hbd
    have h1cd : rows 1 c d := rowOne_of_rowTwo hR h2cd
    have h1ce : rows 1 c e := rowOne_between hR (by decide) ((PatBase.lt hb).le.trans hCe.le) hed.le h1cd
    have hP : Pat rows t k (iterBase t k m s) c e := ⟨⟨b, hb, hCe⟩, h1ce⟩
    have hc := pat_reflect hR h1cd hed hP
    exact ⟨hc, (Cov.ex _).lift hR h2cd hc⟩

theorem iterZero_cofinal (hR : presents (· ≤ 2) false rows) {s : GTm} {c d : Ord}
    (hcd : c < d) (h2cd : rows 2 c d)
    (hs_c : ∀ u < c, ∃ z < c, Cov rows s u z)
    (hs_d : ∀ u < d, ∃ z < d, Cov rows s u z) :
    ∀ m : ℕ, (∀ u < c, ∃ z < c, Cov rows (iterZero m s) u z) ∧
             (∀ u < d, ∃ z < d, Cov rows (iterZero m s) u z)
  | 0 => ⟨hs_c, hs_d⟩
  | m + 1 => by
    obtain ⟨_, ih_d⟩ := iterZero_cofinal hR hcd h2cd hs_c hs_d m
    obtain ⟨e, hed, hCe⟩ := ih_d c hcd
    have h1cd : rows 1 c d := rowOne_of_rowTwo hR h2cd
    have hc : ∀ u < c, ∃ z < c, Cov rows (iterZero (m + 1) s) u z := by
      intro u hu
      obtain ⟨z', hz', x', hux', hCx, hx'1⟩ := wrap_reflect hR h1cd hed hCe hu
      exact ⟨z', hz', z', ⟨x', hux', hCx, hx'1⟩, le_rfl⟩
    exact ⟨hc, (Cov.ex _).lift hR h2cd hc⟩

/-- Append `+ 1` (`zeroNode .nil .nil`) to any `baseNode t k b .nil` cofinally below a limit `y`. -/
theorem cov_add_one_cofinal (hR : presents (· ≤ 2) false rows) {t b : GTm} {k : ℕ} {y : Ord}
    (hy : IsSuccLimit y)
    (hC : ∀ u < y, ∃ z < y, Cov rows (.baseNode t k b .nil) u z) :
    ∀ u < y, ∃ z < y, Cov rows (.baseNode t k b (.zeroNode .nil .nil)) u z := by
  intro u hu
  obtain ⟨e, hey, e', ⟨c, huc, hP⟩, hee'⟩ := hC u hu
  have he'y : e' < y := hee'.trans_lt hey
  have hsucc : Order.succ e' < y := hy.succ_lt he'y
  refine ⟨Order.succ e', hsucc, e', ⟨c, huc, hP⟩, Order.succ e',
    ⟨Order.succ e', Order.lt_succ e', le_rfl, (laws hR).refl _⟩, le_rfl⟩

/-- Reflecting `c <₂ b` below `b` above any `u < b` using `b <₁ d`. -/
theorem exists_rowTwo_between_of_rowOne_above (hR : presents (· ≤ 2) false rows) {c b d u : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (hu : u < b) :
    ∃ b' < b, u < b' ∧ c < b' ∧ rows 2 c b' := by
  have h1 : (· ≤ 2) (1 : ℕ) := by decide
  let mat : Matrix := .neg (.conj (.neg (.le 0 1)) (.conj (.neg (.le 0 2)) (.row 2 1 0)))
  have hscope : mat.inScope ([1].sum + 2) := by simp [mat, Matrix.inScope]
  let v : ℕ → Ord := fun i => if i = 0 then c else u
  have hv : ∀ i < 2, v i < b := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simpa [v]
  have hsat_d : sigma rows (· ≤ 2) false d mat [1] v := by
    simp only [sigma]
    refine ⟨fun _ => b, fun _ => hbd, ?_⟩
    simp [mat, Matrix.eval, v, h2cb, not_le.mpr hcb, not_le.mpr hu]
  have hsat_b : sigma rows (· ≤ 2) false b mat [1] v :=
    (((hR.2 1 Nat.one_pos h1 b d).mp h1bd).2 [1] (by simp) 2 mat hscope v hv).mpr hsat_d
  simp only [sigma] at hsat_b
  obtain ⟨w, hw, heval⟩ := hsat_b
  simp [mat, Matrix.eval, v] at heval
  exact ⟨w 0, hw 0, heval.2.1, heval.1, heval.2.2⟩

/-- Extend any `PatBase rows t' 0 c b₀` (with `b₀ < γ`) by `m` `<₂`-steps strictly below `γ`,
given `c <₂ γ <₁ d`. -/
theorem patBase_extend_below (hR : presents (· ≤ 2) false rows) {t' : GTm} {c γ d b₀ : Ord}
    (hcγ : c < γ) (hγd : γ < d) (h2cγ : rows 2 c γ) (h1γd : rows 1 γ d)
    (hb₀γ : b₀ < γ) (hP₀ : PatBase rows t' 0 c b₀) :
    ∀ m : ℕ, ∃ b < γ, PatBase rows t' m c b
  | 0 => ⟨b₀, hb₀γ, hP₀⟩
  | m + 1 => by
    obtain ⟨b, hbγ, hPb⟩ := patBase_extend_below hR hcγ hγd h2cγ h1γd hb₀γ hP₀ m
    obtain ⟨b', hb'γ, hbb', _, h2'⟩ :=
      exists_rowTwo_between_of_rowOne_above hR hcγ hγd h2cγ h1γd hbγ
    exact ⟨b', hb'γ, ⟨b, hPb, hbb'⟩, h2'⟩

/-- Given `c <₂ γ <₁ d` and `Cov rows t' γ d'` with `d' < d`, build `PatBase rows t' m c b`
strictly below `γ` for every `m : ℕ`. -/
theorem patBase_below_of_cov (hR : presents (· ≤ 2) false rows) {t' : GTm} {c γ d d' : Ord}
    (hcγ : c < γ) (hγd : γ < d) (h2cγ : rows 2 c γ) (h1γd : rows 1 γ d)
    (hd'd : d' < d) (hCt' : Cov rows t' γ d') (m : ℕ) :
    ∃ b < γ, PatBase rows t' m c b := by
  have hb0 : ∃ b₀ < γ, PatBase rows t' 0 c b₀ := by
    cases t' with
    | nil =>
      obtain ⟨b₀, hb₀γ, _, hcb₀, h2b₀⟩ :=
        exists_rowTwo_between_of_rowOne_above hR hcγ hγd h2cγ h1γd hcγ
      exact ⟨b₀, hb₀γ, hcb₀, h2b₀⟩
    | zeroNode b₁ r₁ =>
      have h1γd' : rows 1 γ d' := rowOne_between hR (by decide) hCt'.le hd'd.le h1γd
      have hP : PatLim rows (.zeroNode b₁ r₁) (Cov rows (.zeroNode b₁ r₁)) c d' :=
        ⟨γ, ⟨hcγ, h2cγ⟩, hCt', h1γd'⟩
      exact (PatLim.ex_of_ex (Cov.ex (.zeroNode b₁ r₁))).reflect hR h1γd hcγ ⟨d', hd'd, hP⟩
    | baseNode t₁ k₁ b₁ r₁ =>
      have h1γd' : rows 1 γ d' := rowOne_between hR (by decide) hCt'.le hd'd.le h1γd
      have hP : PatLim rows (.baseNode t₁ k₁ b₁ r₁) (Cov rows (.baseNode t₁ k₁ b₁ r₁)) c d' :=
        ⟨γ, ⟨hcγ, h2cγ⟩, hCt', h1γd'⟩
      exact (PatLim.ex_of_ex (Cov.ex (.baseNode t₁ k₁ b₁ r₁))).reflect hR h1γd hcγ ⟨d', hd'd, hP⟩
  obtain ⟨b₀, hb₀γ, hP₀⟩ := hb0
  exact patBase_extend_below hR hcγ hγd h2cγ h1γd hb₀γ hP₀ m

/-! ### 4. Unified Domination Lemma (`dom`) by plain structural induction on `GTm` -/

/-- Helper for successor-level domination (`k + 1` case of `baseNode t (k + 1) b r`). -/
theorem dom_base_succ (hR : presents (· ≤ 2) false rows) {t b r : GTm} {k : ℕ}
    {u c b₀ d e y : Ord}
    (huc : u < c) (hb₀ : PatBase rows t k c b₀) (hb₀d : b₀ < d) (h2cd : rows 2 c d)
    (hCb : Cov rows b d e) (h1ce : rows 1 c e) (hCr : Cov rows r e y)
    (ihb : ∀ β < val b, ∃ s z, β ≤ val s ∧ val s < val b ∧ z < e ∧ Cov rows s d z)
    {β : Ord} (hβ : β < veblen (lvlOrd t (k + 1)) (val b)) :
    ∃ s z, β ≤ val s ∧ val s < veblen (lvlOrd t (k + 1)) (val b) ∧ z < y ∧ Cov rows s u z := by
  have hl : lvlOrd t (k + 1) = lvlOrd t k + 1 := by
    simp [lvlOrd, Nat.cast_succ, add_assoc]
  have hlpos : (0 : Ord) < lvlOrd t (k + 1) := lvlOrd_pos t (k + 1)
  have hlt : lvlOrd t k < lvlOrd t (k + 1) := by rw [hl]; exact lt_add_one _
  have hβ' : β < veblen (lvlOrd t k + 1) (val b) := by rwa [← hl]
  have hcd : c < d := (PatBase.lt hb₀).trans hb₀d
  have hcy : c < y := (hcd.trans_le hCb.le).trans_le hCr.le
  rcases veblen_succ_split (lvlOrd t k) (val b) β hβ' with ⟨m, hm⟩ | ⟨ν, hν, m, hm⟩
  · obtain ⟨z, hzc, hCz⟩ :=
      (iterBase_cofinal hR hb₀ hb₀d h2cd (s := .nil)
        (fun w hw => ⟨w, hw, le_rfl⟩) (fun w hw => ⟨w, hw, le_rfl⟩) m).1 u huc
    refine ⟨iterBase t k m .nil, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · rw [val_iterBase, val]; exact hm.le
    · rw [val_iterBase, val]; exact iterate_veblen_lt hlt (veblen_pos_all _ _) m
  · obtain ⟨b', e', hνb', hb'b, he'e, hCb'⟩ := ihb ν hν
    have h1ce' : rows 1 c e' :=
      rowOne_between hR (by decide) (hcd.le.trans hCb'.le) he'e.le h1ce
    have hPb' : Pat rows t (k + 1) b' c e' := ⟨⟨d, ⟨⟨b₀, hb₀, hb₀d⟩, h2cd⟩, hCb'⟩, h1ce'⟩
    have hnb'_c := pat_reflect hR h1ce he'e hPb'
    have hnb'_d := (Cov.ex _).lift hR h2cd hnb'_c
    have hs_c := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_left hR hcd h2cd) hnb'_c
    have hs_d := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_right hR hcd h2cd) hnb'_d
    set s0 : GTm := .baseNode t (k + 1) b' (.zeroNode .nil .nil)
    obtain ⟨z, hzc, hCz⟩ := (iterBase_cofinal hR hb₀ hb₀d h2cd hs_c hs_d m).1 u huc
    have hs0_val : val s0 = veblen (lvlOrd t (k + 1)) (val b') + 1 := by
      simp [s0, val, lvlOrd]
    refine ⟨iterBase t k m s0, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · rw [val_iterBase, hs0_val]
      have hmono : veblen (lvlOrd t k + 1) ν + 1 ≤ veblen (lvlOrd t (k + 1)) (val b') + 1 := by
        rw [← hl]
        exact add_le_add_left ((isNormal_veblen _).monotone hνb') 1
      have hiter : ∀ j : ℕ, (veblen (lvlOrd t k))^[j] (veblen (lvlOrd t k + 1) ν + 1) ≤
          (veblen (lvlOrd t k))^[j] (veblen (lvlOrd t (k + 1)) (val b') + 1) := by
        intro j; induction j with
        | zero => exact hmono
        | succ j ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact (isNormal_veblen _).monotone ih
      exact hm.le.trans (hiter m)
    · rw [val_iterBase, hs0_val]
      exact iterate_veblen_lt hlt (add_one_lt_veblen_of_lt hlpos hb'b) m

/-- Helper for level-1 domination (`baseNode .nil 0 b r`, i.e., `veblen 1 (val b)`). -/
theorem dom_base_one (hR : presents (· ≤ 2) false rows) {b r : GTm}
    {u c d e y : Ord}
    (huc : u < c) (hcd : c < d) (h2cd : rows 2 c d)
    (hCb : Cov rows b d e) (h1ce : rows 1 c e) (hCr : Cov rows r e y)
    (ihb : ∀ β < val b, ∃ s z, β ≤ val s ∧ val s < val b ∧ z < e ∧ Cov rows s d z)
    {β : Ord} (hβ : β < veblen (lvlOrd .nil 0) (val b)) :
    ∃ s z, β ≤ val s ∧ val s < veblen (lvlOrd .nil 0) (val b) ∧ z < y ∧ Cov rows s u z := by
  have hl1 : lvlOrd .nil 0 = 1 := by simp [lvlOrd, val]
  have hβ' : β < veblen (0 + 1) (val b) := by simpa [hl1] using hβ
  have hcy : c < y := (hcd.trans_le hCb.le).trans_le hCr.le
  rcases veblen_succ_split 0 (val b) β hβ' with ⟨m, hm⟩ | ⟨ν, hν, m, hm⟩
  · obtain ⟨z, hzc, hCz⟩ :=
      (iterZero_cofinal hR hcd h2cd (s := .nil)
        (fun w hw => ⟨w, hw, le_rfl⟩) (fun w hw => ⟨w, hw, le_rfl⟩) m).1 u huc
    refine ⟨iterZero m .nil, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · rw [val_iterZero, val]; exact hm.le
    · rw [val_iterZero, val, hl1]; exact iterate_veblen_lt zero_lt_one (veblen_pos_all _ _) m
  · obtain ⟨b', e', hνb', hb'b, he'e, hCb'⟩ := ihb ν hν
    have h1ce' : rows 1 c e' :=
      rowOne_between hR (by decide) (hcd.le.trans hCb'.le) he'e.le h1ce
    have hPb' : Pat rows .nil 0 b' c e' := ⟨⟨d, ⟨hcd, h2cd⟩, hCb'⟩, h1ce'⟩
    have hnb'_c := pat_reflect hR h1ce he'e hPb'
    have hnb'_d := (Cov.ex _).lift hR h2cd hnb'_c
    have hs_c := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_left hR hcd h2cd) hnb'_c
    have hs_d := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_right hR hcd h2cd) hnb'_d
    set s0 : GTm := .baseNode .nil 0 b' (.zeroNode .nil .nil)
    obtain ⟨z, hzc, hCz⟩ := (iterZero_cofinal hR hcd h2cd hs_c hs_d m).1 u huc
    have hs0_val : val s0 = veblen 1 (val b') + 1 := by simp [s0, val]
    refine ⟨iterZero m s0, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · rw [val_iterZero, hs0_val]
      have hmono : veblen (0 + 1) ν + 1 ≤ veblen 1 (val b') + 1 := by
        simpa using add_le_add_left ((isNormal_veblen 1).monotone hνb') 1
      have hiter : ∀ j : ℕ, (veblen 0)^[j] (veblen (0 + 1) ν + 1) ≤
          (veblen 0)^[j] (veblen 1 (val b') + 1) := by
        intro j; induction j with
        | zero => exact hmono
        | succ j ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact (isNormal_veblen 0).monotone ih
      exact hm.le.trans (hiter m)
    · rw [val_iterZero, hs0_val, hl1]
      exact iterate_veblen_lt zero_lt_one (add_one_lt_veblen_of_lt zero_lt_one hb'b) m

/-- Helper for limit-level domination (`baseNode t 0 b r` with `t ≠ .nil`,
level `ω * val t`). -/
theorem dom_base_limit (hR : presents (· ≤ 2) false rows) {t b r : GTm} (ht : t ≠ .nil)
    {u c γ d e y : Ord}
    (huc : u < c) (hcγ : c < γ) (h2cγ : rows 2 c γ)
    (hCt : Cov rows t γ d) (h1γd : rows 1 γ d)
    (hCb : Cov rows b d e) (h1ce : rows 1 c e) (hCr : Cov rows r e y)
    (iht : ∀ α < val t, ∃ t' d', α ≤ val t' ∧ val t' < val t ∧ d' < d ∧ Cov rows t' γ d')
    (ihb : ∀ β < val b, ∃ s z, β ≤ val s ∧ val s < val b ∧ z < e ∧ Cov rows s d z)
    {β : Ord} (hβ : β < veblen (lvlOrd t 0) (val b)) :
    ∃ s z, β ≤ val s ∧ val s < veblen (lvlOrd t 0) (val b) ∧ z < y ∧ Cov rows s u z := by
  have htpos : (0 : Ord) < val t := val_pos_of_ne_nil ht
  have hlam_eq : lvlOrd t 0 = ω * val t := by
    simp only [lvlOrd, Nat.cast_zero, add_zero]
    exact one_add_omega0_mul_of_pos htpos
  have hlam : IsSuccLimit (ω * val t) := isSuccLimit_mul_left isSuccLimit_omega0 htpos
  have hγd : γ < d := Cov.lt_of_ne_nil ht hCt
  have hcd : c < d := hcγ.trans hγd
  have hβ' : β < veblen (ω * val t) (val b) := by rwa [← hlam_eq]
  have hPatLim : PatBase rows t 0 c d := by
    cases t with
    | nil => exact (ht rfl).elim
    | zeroNode _ _ => exact ⟨γ, ⟨hcγ, h2cγ⟩, hCt, h1γd⟩
    | baseNode _ _ _ _ => exact ⟨γ, ⟨hcγ, h2cγ⟩, hCt, h1γd⟩
  rcases veblen_limit_split hlam (val b) β hβ' with ⟨ξ, hξ, hβξ⟩ | ⟨ν, hν, ξ, hξ, hβξ⟩
  · -- Subcase A: `β < veblen ξ 0` with `ξ < ω * val t`
    obtain ⟨α', hα', m, rfl⟩ := lt_omega0_mul_split hξ
    obtain ⟨t', d', hα't', ht't, hd'd, hCt'⟩ := iht α' hα'
    obtain ⟨b', hb'γ, hPb'⟩ := patBase_below_of_cov hR hcγ hγd h2cγ h1γd hd'd hCt' (m + 1)
    have hξ_lt : ω * α' + (m : Ord) < lvlOrd t' (m + 1) := by
      have h1 : ω * α' ≤ (1 : Ord) + ω * val t' :=
        (mul_le_mul_right hα't' ω).trans le_add_self
      have h2 : (m : Ord) < ((m + 1 : ℕ) : Ord) := by exact_mod_cast Nat.lt_succ_self m
      exact (add_le_add_left h1 (m : Ord)).trans_lt ((add_lt_add_iff_left _).2 h2)
    have hlt_lam : lvlOrd t' (m + 1) < lvlOrd t 0 := by
      rw [hlam_eq]; exact level_lt_omega0_mul ht't m
    have h1cb' : rows 1 c b' := PatBase.rowOne hR hPb'
    refine ⟨.baseNode t' (m + 1) .nil .nil, b', ?_, ?_,
      (hb'γ.trans hγd).trans_le (hCb.le.trans hCr.le),
      b', ⟨c, huc, ⟨b', hPb', le_rfl⟩, h1cb'⟩, le_rfl⟩
    · simp only [val, add_zero]
      exact hβξ.le.trans ((isNormal_veblen_zero).monotone hξ_lt.le)
    · simp only [val, add_zero]
      have h1 : veblen (lvlOrd t' (m + 1)) 0 < veblen (lvlOrd t 0) 0 :=
        (isNormal_veblen_zero).strictMono hlt_lam
      exact h1.trans_le ((isNormal_veblen _).monotone zero_le)
  · -- Subcase B: `ν < val b`, `ξ < ω * val t`, `β < veblen ξ (veblen (ω * val t) ν + 1)`
    obtain ⟨α', hα', m, rfl⟩ := lt_omega0_mul_split hξ
    obtain ⟨t', d', hα't', ht't, hd'd, hCt'⟩ := iht α' hα'
    obtain ⟨b', hb'γ, hPb'⟩ := patBase_below_of_cov hR hcγ hγd h2cγ h1γd hd'd hCt' (m + 1)
    obtain ⟨b_sub, e', hνb, hb_sub_lt, he'e, hCb_sub⟩ := ihb ν hν
    have h1ce' : rows 1 c e' :=
      rowOne_between hR (by decide) (hcd.le.trans hCb_sub.le) he'e.le h1ce
    have hPb_sub : Pat rows t 0 b_sub c e' := ⟨⟨d, hPatLim, hCb_sub⟩, h1ce'⟩
    have hc_cof := pat_reflect hR h1ce he'e hPb_sub
    have hs0_c := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_left hR hcγ h2cγ) hc_cof
    set s0 : GTm := .baseNode t 0 b_sub (.zeroNode .nil .nil)
    have hs0_γ := (Cov.ex s0).lift hR h2cγ hs0_c
    obtain ⟨e'', he''γ, hCs0⟩ := hs0_γ b' hb'γ
    have h1ce'' : rows 1 c e'' :=
      rowOne_between hR (by decide) ((PatBase.lt hPb').le.trans hCs0.le) he''γ.le
        (rowOne_of_rowTwo hR h2cγ)
    have hξ_lt : ω * α' + (m : Ord) < lvlOrd t' (m + 1) := by
      have h1 : ω * α' ≤ (1 : Ord) + ω * val t' :=
        (mul_le_mul_right hα't' ω).trans le_add_self
      have h2 : (m : Ord) < ((m + 1 : ℕ) : Ord) := by exact_mod_cast Nat.lt_succ_self m
      exact (add_le_add_left h1 (m : Ord)).trans_lt ((add_lt_add_iff_left _).2 h2)
    have hlt_lam : lvlOrd t' (m + 1) < lvlOrd t 0 := by
      rw [hlam_eq]; exact level_lt_omega0_mul ht't m
    have hs0_val : val s0 = veblen (lvlOrd t 0) (val b_sub) + 1 := by
      simp [s0, val, lvlOrd]
    refine ⟨.baseNode t' (m + 1) s0 .nil, e'', ?_, ?_,
      (he''γ.trans hγd).trans_le (hCb.le.trans hCr.le),
      e'', ⟨c, huc, ⟨b', hPb', hCs0⟩, h1ce''⟩, le_rfl⟩
    · simp only [val, add_zero, hs0_val]
      have harg : veblen (ω * val t) ν + 1 ≤ veblen (lvlOrd t 0) (val b_sub) + 1 := by
        rw [hlam_eq]
        exact add_le_add_left ((isNormal_veblen _).monotone hνb) 1
      have hstep1 : veblen (ω * α' + (m : Ord)) (veblen (ω * val t) ν + 1) ≤
          veblen (ω * α' + (m : Ord)) (veblen (lvlOrd t 0) (val b_sub) + 1) :=
        (isNormal_veblen _).monotone harg
      have hstep2 : veblen (ω * α' + (m : Ord)) (veblen (lvlOrd t 0) (val b_sub) + 1) ≤
          veblen (lvlOrd t' (m + 1)) (veblen (lvlOrd t 0) (val b_sub) + 1) :=
        veblen_le_veblen_of_le_left hξ_lt.le _
      exact hβξ.le.trans (hstep1.trans hstep2)
    · simp only [val, add_zero, hs0_val]
      have h1 : veblen (lvlOrd t 0) (val b_sub) + 1 < veblen (lvlOrd t 0) (val b) :=
        add_one_lt_veblen_of_lt (lvlOrd_pos t 0) hb_sub_lt
      have hfp := veblen_veblen_of_lt hlt_lam (val b)
      exact ((isNormal_veblen _).strictMono h1).trans_eq hfp

/-- **Unified Domination Lemma** for all `GTm` terms below `Γ₀`. -/
theorem dom (hR : presents (· ≤ 2) false rows) :
    ∀ (t : GTm) (u y : Ord), Cov rows t u y →
      ∀ β < val t, ∃ s z, β ≤ val s ∧ val s < val t ∧ z < y ∧ Cov rows s u z := by
  intro t
  induction t with
  | nil => intro u y _ β hβ; exact absurd hβ (not_lt.2 zero_le)
  | zeroNode b r ihb ihr =>
    rintro u y ⟨z₁, ⟨x, hux, hCb, hx⟩, hCr⟩ β hβ
    have hwb : (ω : Ord) ^ val b ≤ val (.zeroNode b r) := le_self_add
    rcases lt_add_cases (by simpa [val] using hβ) with h | ⟨β', hβ', rfl⟩
    · rcases eq_or_ne (val b) 0 with h0 | h0
      · rw [h0, opow_zero] at h
        obtain rfl : β = 0 := Order.lt_one_iff.1 h
        refine ⟨.nil, u, le_rfl, ?_, hux.trans_le (hCb.le.trans hCr.le), le_rfl⟩
        exact (opow_pos _ omega0_pos).trans_le hwb
      · obtain ⟨γ, hγ, m, hm⟩ := (lt_omega0_opow h0).1 h
        obtain ⟨b', z, hγb', hb'b, hz, hCb'⟩ := ihb x z₁ hCb γ hγ
        obtain ⟨y', hy', hrep⟩ := rep_cofinal hR hx hz hCb' m u hux
        refine ⟨rep b' m, y', ?_, ?_, hy'.trans_le (hCb.le.trans hCr.le), hrep⟩
        · rw [val_rep]
          exact hm.le.trans (mul_le_mul' (opow_le_opow_right omega0_pos hγb') le_rfl)
        · rw [val_rep]
          exact (opow_mul_lt_opow (natCast_lt_omega0 m) hb'b).trans_le hwb
    · obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := ihr z₁ y hCr β' hβ'
      refine ⟨.zeroNode b s, z, add_le_add_right hs1 _,
        (add_lt_add_iff_left _).2 hs2, hz, z₁, ⟨x, hux, hCb, hx⟩, hCs⟩
  | baseNode t k b r iht ihb ihr =>
    rintro u y ⟨e, ⟨c, huc, ⟨d, hd, hCb⟩, h1ce⟩, hCr⟩ β hβ
    rcases lt_add_cases (by simpa [val] using hβ) with h | ⟨β', hβ', rfl⟩
    · cases k with
      | zero =>
        cases t with
        | nil =>
          obtain ⟨s, z, hs1, hs2, hzy, hCs⟩ :=
            dom_base_one hR huc hd.1 hd.2 hCb h1ce hCr (ihb d e hCb) h
          exact ⟨s, z, hs1, hs2.trans_le le_self_add, hzy, hCs⟩
        | zeroNode _ _ =>
          obtain ⟨γ, ⟨hcγ, h2cγ⟩, hCt, h1γd⟩ := hd
          obtain ⟨s, z, hs1, hs2, hzy, hCs⟩ :=
            dom_base_limit hR (by simp) huc hcγ h2cγ hCt h1γd hCb h1ce hCr
              (iht γ d hCt) (ihb d e hCb) h
          exact ⟨s, z, hs1, hs2.trans_le le_self_add, hzy, hCs⟩
        | baseNode _ _ _ _ =>
          obtain ⟨γ, ⟨hcγ, h2cγ⟩, hCt, h1γd⟩ := hd
          obtain ⟨s, z, hs1, hs2, hzy, hCs⟩ :=
            dom_base_limit hR (by simp) huc hcγ h2cγ hCt h1γd hCb h1ce hCr
              (iht γ d hCt) (ihb d e hCb) h
          exact ⟨s, z, hs1, hs2.trans_le le_self_add, hzy, hCs⟩
      | succ k' =>
        obtain ⟨⟨b₀, hb₀, hb₀d⟩, h2cd⟩ := hd
        obtain ⟨s, z, hs1, hs2, hzy, hCs⟩ :=
          dom_base_succ hR huc hb₀ hb₀d h2cd hCb h1ce hCr (ihb d e hCb) h
        exact ⟨s, z, hs1, hs2.trans_le le_self_add, hzy, hCs⟩
    · obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := ihr e y hCr β' hβ'
      refine ⟨.baseNode t k b s, z, add_le_add_right hs1 _,
        (add_lt_add_iff_left _).2 hs2, hz, e, ⟨c, huc, ⟨d, hd, hCb⟩, h1ce⟩, hCs⟩

/-! ### 5. Ordinal rank (`rank`), κ-index rank (`rank_idx`), and `PatBase` bounds -/

/-- **Ordinal rank lemma.** If `x ≤₁ y` and `Cov rows t x y`, then `ω ^ val t ∣ x`. -/
theorem rank (hR : presents (· ≤ 2) false rows) :
    ∀ v : Ord, ∀ t : GTm, val t = v →
      ∀ x y, rows 1 x y → Cov rows t x y → (ω : Ord) ^ v ∣ x := by
  intro v
  induction v using WellFoundedLT.induction with
  | ind v IH =>
    intro t ht x y hxy hC
    refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
    obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := dom hR t x y hC β (by rw [ht]; exact hβ)
    obtain ⟨z', hz', x', hux', hCx, hx'1⟩ := wrap_reflect hR hxy hz hCs hu
    exact ⟨x', hux', hCx.le.trans_lt hz',
      (opow_dvd_opow ω hs1).trans (IH (val s) (ht ▸ hs2) s rfl x' z' hx'1 hCx)⟩

/-- **κ-index rank lemma.** If `x < coreBound`, `x ≤₁ y`, and `Cov rows t x y`, then
`ω ^ val t ∣ idxBelow x`. -/
theorem rank_idx (hR : presents (· ≤ 2) false rows) :
    ∀ v : Ord, ∀ t : GTm, val t = v →
      ∀ x y, x < coreBound → rows 1 x y → Cov rows t x y → (ω : Ord) ^ v ∣ idxBelow x := by
  intro v
  induction v using WellFoundedLT.induction with
  | ind v IH =>
    intro t ht x y hx hxy hC
    refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun α hα => ?_
    obtain ⟨w, hwx, hαw⟩ := exists_lt_of_lt_idxBelow hα
    have hw_lt_rx : w.1 < root (rows 1) x := lt_root_of_canonical_lt hR hwx
    obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := dom hR t x y hC β (by rw [ht]; exact hβ)
    have hxz : rows 1 x z := rowOne_between hR (by decide) hCs.le hz.le hxy
    have hry : rows 1 (root (rows 1) x) y := (laws hR).trans (root_mem (laws hR) x) hxy
    obtain ⟨z', hz', x', hwx', hCx, hx'1⟩ :=
      wrap_reflect_at hR hry (root_le (laws hR) x) hz hCs hxz hw_lt_rx
    have hx'_lt_rx : x' < root (rows 1) x := hCx.le.trans_lt hz'
    have hx'_cb : x' < coreBound := (hx'_lt_rx.trans_le (root_le (laws hR) x)).trans hx
    refine ⟨idxBelow x', hαw.trans_le (succ_valueIndex_le_idxBelow hwx'),
      idxBelow_lt_of_lt_root hR hx hx'_lt_rx, ?_⟩
    exact (opow_dvd_opow ω hs1).trans (IH (val s) (ht ▸ hs2) s rfl x' z' hx'_cb hx'1 hCx)

/-- Every `PatBase rows t k c d` covers terms of value `≥ β` starting at `c` and ending
strictly below `d`, for every `β < veblen (lvlOrd t k) 0`. -/
theorem patBase_exists_cov_at (hR : presents (· ≤ 2) false rows) {t : GTm} {k : ℕ}
    {c d : Ord} (hP : PatBase rows t k c d) {β : Ord} (hβ : β < veblen (lvlOrd t k) 0) :
    ∃ s : GTm, ∃ z < d, β ≤ val s ∧ Cov rows s c z := by
  cases k with
  | zero =>
    cases t with
    | nil =>
      have hβ' : β < veblen (0 + 1) 0 := by simpa [lvlOrd, val] using hβ
      rcases veblen_succ_split 0 0 β hβ' with ⟨m, hm⟩ | ⟨ν, hν, _⟩
      · obtain ⟨z, hzd, hCz⟩ :=
          (iterZero_cofinal hR hP.1 hP.2 (s := .nil)
            (fun w hw => ⟨w, hw, le_rfl⟩) (fun w hw => ⟨w, hw, le_rfl⟩) m).2 c hP.1
        exact ⟨iterZero m .nil, z, hzd, by simpa [val_iterZero, val] using hm.le, hCz⟩
      · exact absurd hν (not_lt.2 zero_le)
    | zeroNode b₁ r₁ =>
      set t₀ : GTm := .zeroNode b₁ r₁
      have ht₀ : t₀ ≠ .nil := by simp [t₀]
      obtain ⟨γ, ⟨hcγ, h2cγ⟩, hCt, h1γd⟩ := hP
      have htpos : (0 : Ord) < val t₀ := val_pos_of_ne_nil ht₀
      have hlam_eq : lvlOrd t₀ 0 = ω * val t₀ := by
        simp only [lvlOrd, Nat.cast_zero, add_zero]
        exact one_add_omega0_mul_of_pos htpos
      have hlam : IsSuccLimit (ω * val t₀) := isSuccLimit_mul_left isSuccLimit_omega0 htpos
      have hγd : γ < d := Cov.lt_of_ne_nil ht₀ hCt
      have hβ' : β < veblen (ω * val t₀) 0 := by rwa [← hlam_eq]
      rcases veblen_limit_split hlam 0 β hβ' with ⟨ξ, hξ, hβξ⟩ | ⟨ν, hν, _⟩
      · obtain ⟨α', hα', m, rfl⟩ := lt_omega0_mul_split hξ
        obtain ⟨t', d', hα't', _, hd'd, hCt'⟩ := dom hR t₀ γ d hCt α' hα'
        obtain ⟨b', hb'γ, hPb'⟩ := patBase_below_of_cov hR hcγ hγd h2cγ h1γd hd'd hCt' (m + 1)
        have h1cb' : rows 1 c b' := PatBase.rowOne hR hPb'
        have hP' : Pat rows t' (m + 1) .nil c b' := ⟨⟨b', hPb', le_rfl⟩, h1cb'⟩
        have hc_cof := pat_reflect hR (rowOne_of_rowTwo hR h2cγ) hb'γ hP'
        have hγ_cof := (Cov.ex _).lift hR h2cγ hc_cof
        obtain ⟨z, hzγ, hCz⟩ := hγ_cof c hcγ
        have hξ_lt : ω * α' + (m : Ord) < lvlOrd t' (m + 1) := by
          have h1 : ω * α' ≤ (1 : Ord) + ω * val t' :=
            (mul_le_mul_right hα't' ω).trans le_add_self
          have h2 : (m : Ord) < ((m + 1 : ℕ) : Ord) := by exact_mod_cast Nat.lt_succ_self m
          exact (add_le_add_left h1 (m : Ord)).trans_lt ((add_lt_add_iff_left _).2 h2)
        refine ⟨.baseNode t' (m + 1) .nil .nil, z, hzγ.trans hγd, ?_, hCz⟩
        simp only [val, add_zero]
        exact hβξ.le.trans ((isNormal_veblen_zero).monotone hξ_lt.le)
      · exact absurd hν (not_lt.2 zero_le)
    | baseNode t₁ k₁ b₁ r₁ =>
      set t₀ : GTm := .baseNode t₁ k₁ b₁ r₁
      have ht₀ : t₀ ≠ .nil := by simp [t₀]
      obtain ⟨γ, ⟨hcγ, h2cγ⟩, hCt, h1γd⟩ := hP
      have htpos : (0 : Ord) < val t₀ := val_pos_of_ne_nil ht₀
      have hlam_eq : lvlOrd t₀ 0 = ω * val t₀ := by
        simp only [lvlOrd, Nat.cast_zero, add_zero]
        exact one_add_omega0_mul_of_pos htpos
      have hlam : IsSuccLimit (ω * val t₀) := isSuccLimit_mul_left isSuccLimit_omega0 htpos
      have hγd : γ < d := Cov.lt_of_ne_nil ht₀ hCt
      have hβ' : β < veblen (ω * val t₀) 0 := by rwa [← hlam_eq]
      rcases veblen_limit_split hlam 0 β hβ' with ⟨ξ, hξ, hβξ⟩ | ⟨ν, hν, _⟩
      · obtain ⟨α', hα', m, rfl⟩ := lt_omega0_mul_split hξ
        obtain ⟨t', d', hα't', _, hd'd, hCt'⟩ := dom hR t₀ γ d hCt α' hα'
        obtain ⟨b', hb'γ, hPb'⟩ := patBase_below_of_cov hR hcγ hγd h2cγ h1γd hd'd hCt' (m + 1)
        have h1cb' : rows 1 c b' := PatBase.rowOne hR hPb'
        have hP' : Pat rows t' (m + 1) .nil c b' := ⟨⟨b', hPb', le_rfl⟩, h1cb'⟩
        have hc_cof := pat_reflect hR (rowOne_of_rowTwo hR h2cγ) hb'γ hP'
        have hγ_cof := (Cov.ex _).lift hR h2cγ hc_cof
        obtain ⟨z, hzγ, hCz⟩ := hγ_cof c hcγ
        have hξ_lt : ω * α' + (m : Ord) < lvlOrd t' (m + 1) := by
          have h1 : ω * α' ≤ (1 : Ord) + ω * val t' :=
            (mul_le_mul_right hα't' ω).trans le_add_self
          have h2 : (m : Ord) < ((m + 1 : ℕ) : Ord) := by exact_mod_cast Nat.lt_succ_self m
          exact (add_le_add_left h1 (m : Ord)).trans_lt ((add_lt_add_iff_left _).2 h2)
        refine ⟨.baseNode t' (m + 1) .nil .nil, z, hzγ.trans hγd, ?_, hCz⟩
        simp only [val, add_zero]
        exact hβξ.le.trans ((isNormal_veblen_zero).monotone hξ_lt.le)
      · exact absurd hν (not_lt.2 zero_le)
  | succ k' =>
    obtain ⟨⟨b, hb, hbd⟩, h2cd⟩ := hP
    have hcd : c < d := (PatBase.lt hb).trans hbd
    have hβ' : β < veblen (lvlOrd t k' + 1) 0 := by
      simpa [lvlOrd, Nat.cast_succ, add_assoc] using hβ
    rcases veblen_succ_split (lvlOrd t k') 0 β hβ' with ⟨m, hm⟩ | ⟨ν, hν, _⟩
    · obtain ⟨z, hzd, hCz⟩ :=
        (iterBase_cofinal hR hb hbd h2cd (s := .nil)
          (fun w hw => ⟨w, hw, le_rfl⟩) (fun w hw => ⟨w, hw, le_rfl⟩) m).2 c hcd
      exact ⟨iterBase t k' m .nil, z, hzd, by simpa [val_iterBase, val] using hm.le, hCz⟩
    · exact absurd hν (not_lt.2 zero_le)

/-- Every `PatBase rows t k c d` satisfies `veblen (lvlOrd t k) 0 ∣ c`. -/
theorem veblen_dvd_patBase (hR : presents (· ≤ 2) false rows) {t : GTm} {k : ℕ}
    {c d : Ord} (hP : PatBase rows t k c d) : veblen (lvlOrd t k) 0 ∣ c := by
  rw [← omega0_opow_veblen_of_pos (lvlOrd_pos t k) 0]
  have h1cd : rows 1 c d := PatBase.rowOne hR hP
  refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
  obtain ⟨s, z, hzd, hβs, hCs⟩ := patBase_exists_cov_at hR hP hβ
  obtain ⟨z', hz', x', hux', hCx, hx'1⟩ := wrap_reflect hR h1cd hzd hCs hu
  exact ⟨x', hux', hCx.le.trans_lt hz',
    (opow_dvd_opow ω hβs).trans (rank hR _ s rfl x' z' hx'1 hCx)⟩

/-- Every `PatBase rows t k c d` satisfies `veblen (lvlOrd t k) 0 ≤ c`. -/
theorem veblen_le_patBase (hR : presents (· ≤ 2) false rows) {t : GTm} {k : ℕ}
    {c d : Ord} (hP : PatBase rows t k c d) : veblen (lvlOrd t k) 0 ≤ c :=
  Ordinal.le_of_dvd (PatBase.source_pos hR hP).ne' (veblen_dvd_patBase hR hP)

/-- Below `coreBound`, every `PatBase rows t k c d` satisfies `veblen (lvlOrd t k) 0 ∣ idxBelow c`. -/
theorem veblen_dvd_idxBelow_patBase (hR : presents (· ≤ 2) false rows) {t : GTm} {k : ℕ}
    {c d : Ord} (hc : c < coreBound) (hP : PatBase rows t k c d) :
    veblen (lvlOrd t k) 0 ∣ idxBelow c := by
  rw [← omega0_opow_veblen_of_pos (lvlOrd_pos t k) 0]
  have h1cd : rows 1 c d := PatBase.rowOne hR hP
  refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun α hα => ?_
  obtain ⟨w, hwc, hαw⟩ := exists_lt_of_lt_idxBelow hα
  have hw_lt_rc : w.1 < root (rows 1) c := lt_root_of_canonical_lt hR hwc
  obtain ⟨s, z, hzd, hβs, hCs⟩ := patBase_exists_cov_at hR hP hβ
  have hcz1 : rows 1 c z := rowOne_between hR (by decide) hCs.le hzd.le h1cd
  have hrd1 : rows 1 (root (rows 1) c) d := (laws hR).trans (root_mem (laws hR) c) h1cd
  obtain ⟨z', hz', x', hwx', hCx, hx'1⟩ :=
    wrap_reflect_at hR hrd1 (root_le (laws hR) c) hzd hCs hcz1 hw_lt_rc
  have hx'_lt_rc : x' < root (rows 1) c := hCx.le.trans_lt hz'
  have hx'_cb : x' < coreBound := (hx'_lt_rc.trans_le (root_le (laws hR) c)).trans hc
  refine ⟨idxBelow x', hαw.trans_le (succ_valueIndex_le_idxBelow hwx'),
    idxBelow_lt_of_lt_root hR hc hx'_lt_rc, ?_⟩
  exact (opow_dvd_opow ω hβs).trans (rank_idx hR _ s rfl x' z' hx'_cb hx'1 hCx)

/-- Below `coreBound`, every `PatBase rows t k c d` satisfies `veblen (lvlOrd t k) 0 ≤ idxBelow c`. -/
theorem veblen_le_idxBelow_patBase (hR : presents (· ≤ 2) false rows) {t : GTm} {k : ℕ}
    {c d : Ord} (hc : c < coreBound) (hP : PatBase rows t k c d) :
    veblen (lvlOrd t k) 0 ≤ idxBelow c :=
  Ordinal.le_of_dvd (idxBelow_pos_of_pos (PatBase.source_pos hR hP)).ne'
    (veblen_dvd_idxBelow_patBase hR hc hP)

/-! ### 6. Alternating `<₂, <₁`-chains, `G₀` reflection, and unconditional `Γ₀` bounds -/

/-- The `n`-th approximant to `Γ₀` inside `GTm`:
`gammaTerm 0 = .nil`, `gammaTerm (n + 1) = .baseNode (gammaTerm n) 0 .nil .nil`. -/
def gammaTerm : ℕ → GTm
  | 0 => .nil
  | n + 1 => .baseNode (gammaTerm n) 0 .nil .nil

theorem iter_veblen_le_val_gammaTerm :
    ∀ n : ℕ, (fun α => veblen α 0)^[n] 0 ≤ val (gammaTerm n)
  | 0 => le_rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', gammaTerm, val, val, add_zero]
    have ih := iter_veblen_le_val_gammaTerm n
    have hle : val (gammaTerm n) ≤ lvlOrd (gammaTerm n) 0 := by
      simp only [lvlOrd, Nat.cast_zero, add_zero]
      have hmul : val (gammaTerm n) ≤ ω * val (gammaTerm n) :=
        Ordinal.le_mul_right (val (gammaTerm n)) omega0_pos
      exact hmul.trans le_add_self
    exact (isNormal_veblen_zero).monotone (ih.trans hle)

/-- `(n + 1)`-link alternating `<₂, <₁`-chain from `α` to `β`:
`α₀ <₂ β₀ <₁ α₁ <₂ β₁ <₁ … <₁ α_n <₂ β_n`. -/
def AltChain (rows : Rows) : ℕ → Ord → Ord → Prop
  | 0, α, β => α < β ∧ rows 2 α β
  | n + 1, α, β =>
      ∃ γ, (α < γ ∧ rows 2 α γ) ∧ (∃ α', (γ < α' ∧ rows 1 γ α') ∧ AltChain rows n α' β)

theorem AltChain.lt : ∀ {n : ℕ} {α β : Ord}, AltChain rows n α β → α < β
  | 0, _, _, h => h.1
  | _ + 1, _, _, ⟨_, ⟨hαγ, _⟩, _, ⟨hγα', _⟩, hrest⟩ =>
      hαγ.trans (hγα'.trans (AltChain.lt hrest))

theorem AltChain.ex : ∀ n : ℕ, Ex rows (AltChain rows n)
  | 0 => Ex.lt.guard (k := 2) (by decide)
  | n + 1 =>
      (Ex.lt.guard (k := 2) (by decide)).comp
        ((Ex.lt.guard (k := 1) (by decide)).comp (AltChain.ex n) (fun _ _ h => (AltChain.lt h).le))
        (fun _ _ ⟨_, ⟨h1, _⟩, h2⟩ => h1.le.trans (AltChain.lt h2).le)

/-- Every `(n + 1)`-link alternating chain `AltChain rows n α β` realizes
`PatBase rows (gammaTerm n) 0 α β` and `rows 1 α β`. -/
theorem altChain_patBase (hR : presents (· ≤ 2) false rows) :
    ∀ {n : ℕ} {α β : Ord}, AltChain rows n α β →
      PatBase rows (gammaTerm n) 0 α β ∧ rows 1 α β
  | 0, _, _, h => ⟨h, rowOne_of_rowTwo hR h.2⟩
  | n + 1, α, β, ⟨γ, ⟨hαγ, h2αγ⟩, α', ⟨hγα', h1γα'⟩, hrest⟩ => by
    obtain ⟨hP, h1α'β⟩ := altChain_patBase hR hrest
    have hCov : Cov rows (gammaTerm (n + 1)) γ β :=
      ⟨β, ⟨α', hγα', ⟨β, hP, le_rfl⟩, h1α'β⟩, le_rfl⟩
    have h1γβ : rows 1 γ β := (laws hR).trans h1γα' h1α'β
    have h1αβ : rows 1 α β := (laws hR).trans (rowOne_of_rowTwo hR h2αγ) h1γβ
    exact ⟨⟨γ, ⟨hαγ, h2αγ⟩, hCov, h1γβ⟩, h1αβ⟩

/-- **Alternating-Chain `Σ₂`-Reflection Lemma (Wilken 2021, p. 20).**
In any `G₀`-configuration (`c <₂ b <₁ d ∧ c <₂ d`), for every `u < c` there exist
`α, β` with `u < α < β < c`, `rows 2 α β`, and `rows 1 β c`. -/
theorem g0_alt_chain_reflect (hR : presents (· ≤ 2) false rows) {c b d u : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d)
    (h2cd : rows 2 c d) (hu : u < c) :
    ∃ α β, u < α ∧ α < β ∧ β < c ∧ rows 2 α β ∧ rows 1 β c := by
  have h2 : (· ≤ 2) (2 : ℕ) := by decide
  let mat : Matrix :=
    .conj (.neg (.le 1 3))
      (.conj (.neg (.le 2 1))
        (.conj (.row 2 1 2)
          (.neg (.conj (.le 2 0) (.neg (.row 1 2 0))))))
  have hscope : mat.inScope ([2, 1].sum + 1) := by simp [mat, Matrix.inScope]
  let v : ℕ → Ord := fun _ => u
  have hv : ∀ i < 1, v i < c := fun _ _ => hu
  have hsat_d : sigma rows (· ≤ 2) false d mat [2, 1] v := by
    simp only [sigma]
    refine ⟨fun i => if i.val = 0 then c else b, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [hcb.trans hbd, hbd]
    · rintro ⟨w, hw, hnot⟩
      apply hnot
      have hbz : b ≤ w 0 → rows 1 b (w 0) := fun hle =>
        rowOne_between hR (by decide) hle (hw 0).le h1bd
      simp [mat, Matrix.eval, v, h2cb, not_le.mpr hu, not_le.mpr hcb]
      intro hle; exact hbz hle
  have hsat_c : sigma rows (· ≤ 2) false c mat [2, 1] v :=
    (((hR.2 2 (by decide) h2 c d).mp h2cd).2 [2, 1] (by simp) 1 mat hscope v hv).mpr hsat_d
  simp only [sigma] at hsat_c
  obtain ⟨a, ha, hall⟩ := hsat_c
  have hstep : ∀ z < c, u < a 0 ∧ a 0 < a 1 ∧ rows 2 (a 0) (a 1) ∧
      (a 1 ≤ z → rows 1 (a 1) z) := by
    intro z hz
    by_contra hbad
    apply hall
    refine ⟨fun _ => z, fun _ => hz, ?_⟩
    simpa [mat, Matrix.eval, v] using hbad
  have h0 := hstep (a 1) (ha 1)
  have h1βc : rows 1 (a 1) c := by
    refine closed hR (a 1) c (ha 1).le fun γ hγ => ?_
    have hlim := isSuccLimit_of_rowTwo_left hR hcb h2cb
    let z := max (a 1) (Order.succ γ)
    have hzc : z < c := max_lt (ha 1) (hlim.succ_lt hγ)
    exact ⟨z, (Order.lt_succ γ).trans_le (le_max_right _ _), hzc,
      (hstep z hzc).2.2.2 (le_max_left _ _)⟩
  exact ⟨a 0, a 1, h0.1, h0.2.1, ha 1, h0.2.2.1, h1βc⟩

/-- Every `G₀`-configuration produces `(n + 1)`-link alternating chains cofinally below `c`
for every `n : ℕ`. -/
theorem g0_exists_altChain (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d) :
    ∀ n : ℕ, ∀ u < c, ∃ α β, u < α ∧ β < c ∧ AltChain rows n α β ∧ rows 1 β c
  | 0, u, hu => by
    obtain ⟨α, β, huα, hαβ, hβc, h2, h1⟩ :=
      g0_alt_chain_reflect hR hcb hbd h2cb h1bd h2cd hu
    exact ⟨α, β, huα, hβc, ⟨hαβ, h2⟩, h1⟩
  | n + 1, u, hu => by
    obtain ⟨α, γ, huα, hαγ, hγc, h2αγ, h1γc⟩ :=
      g0_alt_chain_reflect hR hcb hbd h2cb h1bd h2cd hu
    obtain ⟨α', β, hγα', hβc, hchain, h1βc⟩ :=
      g0_exists_altChain hR hcb hbd h2cb h1bd h2cd n γ hγc
    have h1γα' : rows 1 γ α' :=
      rowOne_between hR (by decide) hγα'.le ((AltChain.lt hchain).trans hβc).le h1γc
    exact ⟨α, β, huα, hβc, ⟨γ, ⟨hαγ, h2αγ⟩, α', ⟨hγα', h1γα'⟩, hchain⟩, h1βc⟩

/-- **Unconditional `Γ₀` divisibility for every `G₀`-configuration (`c <₂ b <₁ d ∧ c <₂ d`).** -/
theorem gamma0_dvd_g0 (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d) :
    (Γ₀ : Ord) ∣ c := by
  rw [← omega0_opow_gamma0]
  refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
  rw [gamma0_eq_nfp] at hβ
  obtain ⟨n, hn⟩ := lt_nfp_iff.1 hβ
  obtain ⟨α, γ, huα, hγc, hchain, _⟩ :=
    g0_exists_altChain hR hcb hbd h2cb h1bd h2cd n u hu
  have hP := (altChain_patBase hR hchain).1
  have hvd : veblen (lvlOrd (gammaTerm n) 0) 0 ∣ α := veblen_dvd_patBase hR hP
  have hβ_le : β ≤ veblen (lvlOrd (gammaTerm n) 0) 0 := by
    have h1 : β < val (gammaTerm n) := LT.lt.trans_le hn (iter_veblen_le_val_gammaTerm n)
    have h2 : val (gammaTerm n) ≤ lvlOrd (gammaTerm n) 0 := by
      simp only [lvlOrd, Nat.cast_zero, add_zero]
      exact (Ordinal.le_mul_right (val (gammaTerm n)) omega0_pos).trans le_add_self
    exact h1.le.trans (h2.trans (left_le_veblen _ 0))
  have hopow : (ω : Ord) ^ β ∣ veblen (lvlOrd (gammaTerm n) 0) 0 := by
    rw [← omega0_opow_veblen_of_pos (lvlOrd_pos (gammaTerm n) 0) 0]
    exact opow_dvd_opow ω hβ_le
  exact ⟨α, huα, (AltChain.lt hchain).trans hγc, hopow.trans hvd⟩

/-- **Unconditional `Γ₀ ≤ c` for every `G₀`-configuration.** -/
theorem gamma0_le_g0 (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d) :
    (Γ₀ : Ord) ≤ c :=
  Ordinal.le_of_dvd (isSuccLimit_of_rowTwo_left hR hcb h2cb).pos.ne'
    (gamma0_dvd_g0 hR hcb hbd h2cb h1bd h2cd)

/-- **Unconditional `Γ₀ ∣ idxBelow c` for every `G₀`-configuration below `coreBound`.** -/
theorem gamma0_dvd_idxBelow_g0 (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hc : c < coreBound)
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d) :
    (Γ₀ : Ord) ∣ idxBelow c := by
  rw [← omega0_opow_gamma0]
  refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun ξ hξ => ?_
  rw [gamma0_eq_nfp] at hβ
  obtain ⟨n, hn⟩ := lt_nfp_iff.1 hβ
  obtain ⟨w, hwc, hξw⟩ := exists_lt_of_lt_idxBelow hξ
  have hw_lt_rc : w.1 < root (rows 1) c := lt_root_of_canonical_lt hR hwc
  have hrc_le : root (rows 1) c ≤ c := root_le (laws hR) c
  obtain ⟨α₀, γ₀, hwα₀, hγ₀c, hchain₀, _⟩ :=
    g0_exists_altChain hR hcb hbd h2cb h1bd h2cd n w.1 (hw_lt_rc.trans_le hrc_le)
  have hΦ : Ex rows (fun u z => ∃ x, u < x ∧ AltChain rows n x z) :=
    Ex.lt.comp (AltChain.ex n) (fun _ _ h => (AltChain.lt h).le)
  obtain ⟨γ, hγ_rc, α, hwα, hchain⟩ :=
    hΦ.reflect hR (root_mem (laws hR) c) hw_lt_rc ⟨γ₀, hγ₀c, α₀, hwα₀, hchain₀⟩
  have hα_rc : α < root (rows 1) c := (AltChain.lt hchain).trans hγ_rc
  have hα_cb : α < coreBound := (hα_rc.trans_le hrc_le).trans hc
  have hP := (altChain_patBase hR hchain).1
  have hvd : veblen (lvlOrd (gammaTerm n) 0) 0 ∣ idxBelow α :=
    veblen_dvd_idxBelow_patBase hR hα_cb hP
  have hβ_le : β ≤ veblen (lvlOrd (gammaTerm n) 0) 0 := by
    have h1 : β < val (gammaTerm n) := LT.lt.trans_le hn (iter_veblen_le_val_gammaTerm n)
    have h2 : val (gammaTerm n) ≤ lvlOrd (gammaTerm n) 0 := by
      simp only [lvlOrd, Nat.cast_zero, add_zero]
      exact (Ordinal.le_mul_right (val (gammaTerm n)) omega0_pos).trans le_add_self
    exact h1.le.trans (h2.trans (left_le_veblen _ 0))
  have hopow : (ω : Ord) ^ β ∣ veblen (lvlOrd (gammaTerm n) 0) 0 := by
    rw [← omega0_opow_veblen_of_pos (lvlOrd_pos (gammaTerm n) 0) 0]
    exact opow_dvd_opow ω hβ_le
  exact ⟨idxBelow α, hξw.trans_le (succ_valueIndex_le_idxBelow hwα),
    idxBelow_lt_of_lt_root hR hc hα_rc, hopow.trans hvd⟩

/-- **Unconditional `Γ₀ ≤ idxBelow c` for every `G₀`-configuration below `coreBound`.** -/
theorem gamma0_le_idxBelow_g0 (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hc : c < coreBound)
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) (h2cd : rows 2 c d) :
    (Γ₀ : Ord) ≤ idxBelow c :=
  Ordinal.le_of_dvd (idxBelow_pos_of_pos (isSuccLimit_of_rowTwo_left hR hcb h2cb).pos).ne'
    (gamma0_dvd_idxBelow_g0 hR hc hcb hbd h2cb h1bd h2cd)

/-! ### 7. Valid 3-point order-2 code `g0Code` (`0 <₂ 1 <₁ 2 ∧ 0 <₂ 2`) and `Γ₀ < canonicalAnswer 2` -/

/-- Valid 3-point order-2 code `G₀`: `0 ≤₁ 1 ≤₁ 2`, `0 ≤₂ 1`, `0 ≤₂ 2` (Wilken 2021 §3.1 p. 20). -/
@[irreducible] def g0Code : ℕ :=
  encodeMatrix 2 3 (fun r i j =>
    match r with
    | 1 => decide (i ≤ j)
    | _ => decide (i = j ∨ (i = 0 ∧ (j = 1 ∨ j = 2))))

theorem g0Code_size : size g0Code = 3 := by
  unfold g0Code; exact size_encodeMatrix _ _ _

theorem g0Code_first {i j : ℕ} (hi : i < 3) (hj : j < 3) :
    rel g0Code 1 i j ↔ i ≤ j := by
  unfold g0Code
  rw [rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem g0Code_second {i j : ℕ} (hi : i < 3) (hj : j < 3) :
    rel g0Code 2 i j ↔ (i = j ∨ (i = 0 ∧ (j = 1 ∨ j = 2))) := by
  unfold g0Code
  rw [rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

/-- `g0Code` is a valid order-2 pattern (`pattern 2 g0Code`). -/
theorem g0Code_pattern : pattern 2 g0Code := by
  refine ⟨by rw [g0Code_size]; decide, ?_⟩
  intro r hr x hx y hy z hz
  rw [g0Code_size] at hx hy hz
  have hz0 (a b : ℕ) : rel g0Code 0 a b ↔ a ≤ b := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, g0Code_first hx hx, g0Code_first hx hy,
      g0Code_first hy hz, g0Code_first hx hz, hz0]
    omega
  · simp only [show 1 + 1 = 2 from rfl, g0Code_second hx hx,
      g0Code_second hx hy, g0Code_second hy hz, g0Code_second hx hz,
      g0Code_first hx hy, g0Code_first hy hz]
    interval_cases x <;> interval_cases y <;> interval_cases z <;> simp

/-- The canonical unmarked value `V(G₀)` of the three-point `G₀`-pattern. -/
noncomputable def g0Value : Ord := canonicalValue 2 g0Code

theorem g0Value_mem : g0Value ∈ canonicalRange 2 :=
  ⟨g0Code, g0Code_pattern, rfl⟩

noncomputable def g0Canon : canonicalRange 2 := ⟨g0Value, g0Value_mem⟩

theorem g0Value_spec (hR : presents (· ≤ 2) false rows) :
    valueIs rows 2 g0Code g0Value := by
  rw [g0Value, ← codeValue_eq_canonical hR g0Code_pattern]
  exact codeValue_valueIs hR g0Code_pattern

theorem exists_g0_of_g0Value (hR : presents (· ≤ 2) false rows) :
    ∃ c b d : Ord, c < b ∧ b < d ∧ d ≤ g0Value ∧
      rows 2 c b ∧ rows 1 b d ∧ rows 2 c d := by
  obtain ⟨⟨f, ⟨hf_mono, hf_rel⟩, _, hf_max⟩, -⟩ := g0Value_spec hR
  let i0 : Fin (size g0Code) := ⟨0, by rw [g0Code_size]; decide⟩
  let i1 : Fin (size g0Code) := ⟨1, by rw [g0Code_size]; decide⟩
  let i2 : Fin (size g0Code) := ⟨2, by rw [g0Code_size]; decide⟩
  have h01 : f i0 < f i1 := hf_mono (show i0 < i1 by decide)
  have h12 : f i1 < f i2 := hf_mono (show i1 < i2 by decide)
  have h2_01 : rows 2 (f i0) (f i1) :=
    hf_rel 2 (by decide) i0 i1 ((g0Code_second (by decide) (by decide)).2 (by decide))
  have h1_12 : rows 1 (f i1) (f i2) :=
    hf_rel 1 (by decide) i1 i2 ((g0Code_first (by decide) (by decide)).2 (by decide))
  have h2_02 : rows 2 (f i0) (f i2) :=
    hf_rel 2 (by decide) i0 i2 ((g0Code_second (by decide) (by decide)).2 (by decide))
  exact ⟨f i0, f i1, f i2, h01, h12, hf_max ⟨i2, rfl⟩, h2_01, h1_12, h2_02⟩

/-- **`Γ₀ < V(G₀)`** unconditionally. -/
theorem gamma0_lt_g0Value : (Γ₀ : Ord) < g0Value := by
  obtain ⟨c, b, d, hcb, hbd, hd, h2cb, h1bd, h2cd⟩ :=
    exists_g0_of_g0Value RnWilken313.presents_rows
  exact (gamma0_le_g0 RnWilken313.presents_rows hcb hbd h2cb h1bd h2cd).trans_lt
    ((hcb.trans hbd).trans_le hd)

/-- **`Γ₀ ≤ valueIndex (V(G₀))`** unconditionally. -/
theorem gamma0_le_valueIndex_g0 : (Γ₀ : Ord) ≤ valueIndex g0Canon := by
  obtain ⟨c, b, d, hcb, hbd, hd, h2cb, h1bd, h2cd⟩ :=
    exists_g0_of_g0Value RnWilken313.presents_rows
  have hcv : c < g0Value := (hcb.trans hbd).trans_le hd
  have hcb_lt : c < coreBound := hcv.trans (canonical_lt_coreBound g0Canon)
  have hle := gamma0_le_idxBelow_g0 RnWilken313.presents_rows
    hcb_lt hcb hbd h2cb h1bd h2cd
  exact hle.trans ((idxBelow_mono hcv.le).trans_eq (idxBelow_eq_valueIndex g0Canon))

/-- **`Γ₀ < canonicalAnswer 2`** unconditionally. -/
theorem gamma0_lt_canonicalAnswer : (Γ₀ : Ord) < canonicalAnswer 2 :=
  gamma0_le_valueIndex_g0.trans_lt (valueIndex_lt_answer g0Canon)

/-- **`Γ₀ < unmarkedOrderType`** unconditionally. -/
theorem gamma0_lt_unmarkedOrderType : (Γ₀ : Ord) < unmarkedOrderType := by
  rw [← RnCanonicalOrderTypeLaws.canonicalAnswer_two_eq_unmarkedOrderType]
  exact gamma0_lt_canonicalAnswer

end LogicUnity.CrossRepo.RnGammaZero

#print axioms LogicUnity.CrossRepo.RnGammaZero.dom
#print axioms LogicUnity.CrossRepo.RnGammaZero.rank
#print axioms LogicUnity.CrossRepo.RnGammaZero.rank_idx
#print axioms LogicUnity.CrossRepo.RnGammaZero.veblen_dvd_patBase
#print axioms LogicUnity.CrossRepo.RnGammaZero.veblen_le_patBase
#print axioms LogicUnity.CrossRepo.RnGammaZero.veblen_dvd_idxBelow_patBase
#print axioms LogicUnity.CrossRepo.RnGammaZero.veblen_le_idxBelow_patBase
#print axioms LogicUnity.CrossRepo.RnGammaZero.altChain_patBase
#print axioms LogicUnity.CrossRepo.RnGammaZero.g0_alt_chain_reflect
#print axioms LogicUnity.CrossRepo.RnGammaZero.g0_exists_altChain
#print axioms LogicUnity.CrossRepo.RnGammaZero.gamma0_dvd_g0
#print axioms LogicUnity.CrossRepo.RnGammaZero.gamma0_le_g0
#print axioms LogicUnity.CrossRepo.RnGammaZero.gamma0_dvd_idxBelow_g0
#print axioms LogicUnity.CrossRepo.RnGammaZero.gamma0_le_idxBelow_g0
#print axioms LogicUnity.CrossRepo.RnGammaZero.g0Code_pattern
#print axioms LogicUnity.CrossRepo.RnGammaZero.gamma0_lt_g0Value
#print axioms LogicUnity.CrossRepo.RnGammaZero.gamma0_le_valueIndex_g0
#print axioms LogicUnity.CrossRepo.RnGammaZero.gamma0_lt_canonicalAnswer
#print axioms LogicUnity.CrossRepo.RnGammaZero.gamma0_lt_unmarkedOrderType
