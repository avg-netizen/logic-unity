-- Origin: logic-unity, module LogicUnity.CrossRepo.RnChainVeblenCube; 1061 of 1577 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-15.
import LogicUnity.CrossRepo.RnDepthTwoBound
import LogicUnity.CrossRepo.RnDepthTwoPatterns
import LogicUnity.CrossRepo.RnKappaIndex
import Proofs.N61.II3Reduction

/-! # RnChainVeblenCube

85 of the 112 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnChainVeblenCube:
`isSuccLimit_of_rowTwo_left`, `isSuccLimit_of_rowTwo_right`, `chainCode`, `chainCode_size`, `chainCode_first`,
`chainCode_second`, `chainCode_pattern`, `chainValue`, `chainCanon`, `chainValue_spec`.
-/

namespace LogicUnity.CrossRepo.RnChainVeblenCube

open Classical OriginalProblems.Patterns Ordinal Proofs.N61

open Order (IsSuccLimit isNormal_iff)

open LogicUnity.TrackA

open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.le Ex.comp Ex.guard Ex.reflect Ex.lift ren ren_eval ren_scope eval_congr rowOne_of_rowTwo opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt lt_add_cases)

open LogicUnity.CrossRepo.RnKappaIndex

open LogicUnity.CrossRepo.RnCodedMinima (codeValue_eq_canonical codeValue_valueIs)

open scoped Ordinal

variable {rows : Rows}

theorem ex_congr {Φ Ψ : Ord → Ord → Prop} (h : Ex rows Φ) (e : ∀ u y, Φ u y ↔ Ψ u y) :
    Ex rows Ψ := by
  obtain ⟨n, p, hs, hp⟩ := h
  exact ⟨n, p, hs, fun u y => (e u y).symm.trans (hp u y)⟩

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

private theorem list_Iio_bound {α : Ord} {f : ℕ → Ord}
    (hf_mono : Monotone f) (hf_cof : ∀ i < α, ∃ n : ℕ, i < f n)
    (l : List (Set.Iio α)) : ∃ m : ℕ, ∀ i ∈ l, i.1 < f m := by
  induction l with
  | nil => exact ⟨0, fun _ hi => (List.not_mem_nil hi).elim⟩
  | cons a tl ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨k, hk⟩ := hf_cof a.1 a.2
    refine ⟨max m k, fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact hk.trans_le (hf_mono (le_max_right m k))
    · exact (hm i hi).trans_le (hf_mono (le_max_left m k))

private theorem list_foldr_veblen_lt_zero {α : Ord} {f : ℕ → Ord}
    (l : List (Set.Iio α)) {m : ℕ} (hm : ∀ i ∈ l, i.1 < f m) :
    List.foldr (fun i : Set.Iio α => veblen i.1) 0 l < veblen (f m) 0 := by
  induction l with
  | nil => exact veblen_pos_all _ _
  | cons a tl ih =>
    simp only [List.foldr_cons]
    have ha : a.1 < f m := hm a List.mem_cons_self
    have htl := ih (fun i hi => hm i (List.mem_cons_of_mem _ hi))
    exact (veblen_lt_veblen_iff_right.2 htl).trans_eq (veblen_veblen_of_lt (by exact ha) 0)

private theorem list_foldr_veblen_le {α : Ord} {f : ℕ → Ord}
    (l : List (Set.Iio α)) {m : ℕ} (base : Ord) (hm : ∀ i ∈ l, i.1 < f m) :
    List.foldr (fun i : Set.Iio α => veblen i.1) base l ≤ veblen (f m) base := by
  induction l with
  | nil => exact right_le_veblen _ _
  | cons a tl ih =>
    simp only [List.foldr_cons]
    have ha : a.1 < f m := hm a List.mem_cons_self
    have htl := ih (fun i hi => hm i (List.mem_cons_of_mem _ hi))
    exact (veblen_le_veblen_iff_right.2 htl).trans_eq (veblen_veblen_of_lt (by exact ha) base)

/-- General fundamental decomposition below `veblen α β` for any limit ordinal `α` with a
monotone cofinal sequence `f : ℕ → Ord`. -/
theorem veblen_limit_split {α : Ord} (hα0 : α ≠ 0) {f : ℕ → Ord}
    (hf_mono : Monotone f) (hf_cof : ∀ i < α, ∃ n : ℕ, i < f n)
    (β γ : Ord) (h : γ < veblen α β) :
    (∃ n : ℕ, γ < veblen (f n) 0) ∨
    (∃ ν < β, ∃ n : ℕ, γ < veblen (f n) (veblen α ν + 1)) := by
  rw [veblen_of_ne_zero hα0] at h
  rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨ν, rfl⟩ | hlim
  · left
    rw [derivFamily_zero] at h
    obtain ⟨l, hl⟩ := lt_nfpFamily_iff.1 h
    obtain ⟨m, hm⟩ := list_Iio_bound hf_mono hf_cof l
    exact ⟨m, hl.trans (list_foldr_veblen_lt_zero l hm)⟩
  · right
    rw [Order.succ_eq_add_one, derivFamily_add_one] at h
    obtain ⟨l, hl⟩ := lt_nfpFamily_iff.1 h
    obtain ⟨m, hm⟩ := list_Iio_bound hf_mono hf_cof l
    have hbase : veblen α ν + 1 = derivFamily (fun i : Set.Iio α => veblen i.1) ν + 1 := by
      rw [veblen_of_ne_zero hα0]
    rw [← hbase] at hl
    exact ⟨ν, lt_add_one ν, m, hl.trans_le (list_foldr_veblen_le l (veblen α ν + 1) hm)⟩
  · right
    rw [derivFamily_limit _ hlim] at h
    haveI : Small.{0} { a : Ordinal.{0} // a < β } := small_Iio β
    obtain ⟨⟨ν, hν⟩, hγ⟩ := Ordinal.lt_iSup_iff.1 h
    refine ⟨ν, hν, 0, ?_⟩
    rw [← veblen_of_ne_zero hα0] at hγ
    exact (hγ.trans (lt_add_one _)).trans_le (right_le_veblen _ _)

/-! ### 2. General `Σ₁`/`Σ₂` parametric reflection for arbitrary `Ex` predicates -/

/-- Any `c <₂ b` has `IsSuccLimit c` and `IsSuccLimit b`. -/
theorem isSuccLimit_of_rowTwo_left (hR : presents (· ≤ 2) false rows) {c b : Ord}
    (hcb : c < b) (h2 : rows 2 c b) : IsSuccLimit c := by
  have h1 := rowOne_of_rowTwo hR h2
  have hc0 : 0 < c := by
    by_contra h0
    have rfl0 : c = 0 := le_antisymm (not_lt.1 h0) zero_le
    subst rfl0
    have h1' : (· ≤ 2) (1 : ℕ) := by decide
    let mat : Matrix := .neg (.le 0 0)
    have hscope : mat.inScope ([1].sum + 0) := by simp [mat, Matrix.inScope]
    have hsat_b : sigma rows (· ≤ 2) false b mat [1] (fun _ => 0) := by
      simp only [sigma]
      exact ⟨fun _ => 0, fun _ => hcb, by simp [mat, Matrix.eval]⟩
    have hsat_0 : sigma rows (· ≤ 2) false 0 mat [1] (fun _ => 0) :=
      (((hR.2 1 Nat.one_pos h1' 0 b).mp h1).2 [1] (by simp) 0 mat hscope _
        (fun _ hi => (Nat.not_lt_zero _ hi).elim)).mpr hsat_b
    simp only [sigma] at hsat_0
    obtain ⟨w, hw, _⟩ := hsat_0
    exact not_lt_of_ge zero_le (hw 0)
  refine Ordinal.isSuccLimit_iff.2 ⟨hc0.ne', fun α hα => ?_⟩
  obtain ⟨u, huc, hαu⟩ := Ex.lt.reflect hR h1 hα.lt ⟨c, hcb, hα.lt⟩
  exact hα.2 hαu huc

theorem isSuccLimit_of_rowTwo_right (hR : presents (· ≤ 2) false rows) {c b : Ord}
    (hcb : c < b) (h2 : rows 2 c b) : IsSuccLimit b := by
  have hc := isSuccLimit_of_rowTwo_left hR hcb h2
  have hb0 : 0 < b := zero_le.trans_lt hcb
  refine Ordinal.isSuccLimit_iff.2 ⟨hb0.ne', fun α hα => ?_⟩
  have hΦ : Ex rows (fun u y => u < y) := Ex.lt
  have hc_cof : ∀ u < c, ∃ y < c, u < y :=
    fun u hu => ⟨Order.succ u, hc.succ_lt hu, Order.lt_succ u⟩
  obtain ⟨y, hyb, hαy⟩ := hΦ.lift hR h2 hc_cof α hα.lt
  exact hα.2 hαy hyb

/-- Conjunction of `var (offset + i) ≤ var target` for `i < count`. -/
private def leRange (offset target : ℕ) : ℕ → Matrix
  | 0 => .le target target
  | k + 1 => .conj (.le (offset + k) target) (leRange offset target k)

private theorem leRange_scope (offset target m : ℕ) (ht : target < m) :
    ∀ k : ℕ, offset + k ≤ m → (leRange offset target k).inScope m
  | 0, _ => ⟨ht, ht⟩
  | k + 1, hk => ⟨⟨by omega, ht⟩, leRange_scope offset target m ht k (by omega)⟩

private theorem leRange_eval (offset target : ℕ) (v : ℕ → Ord) :
    ∀ k : ℕ, (leRange offset target k).eval rows (· ≤ 2) false v ↔
      ∀ i < k, v (offset + i) ≤ v target
  | 0 => by simp [leRange, Matrix.eval]
  | k + 1 => by
      simp only [leRange, Matrix.eval, leRange_eval offset target v k]
      constructor
      · intro ⟨hk, hlt⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact hlt i h
        · exact hk
      · intro h
        exact ⟨h k (Nat.lt_succ_self k), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- **General `Σ₁` Parametric Reflection for `Ex` Predicates.**
If `P` is `Ex`, `c < b < d`, `b <₁ d`, `P c b`, and `u < b`, then there exists `b' < b`
with `u < b'` and `P c b'`. -/
theorem ex_reflect_param_above (hR : presents (· ≤ 2) false rows)
    {P : Ord → Ord → Prop} (hP : Ex rows P)
    {c b d u : Ord} (hcb : c < b) (hbd : b < d) (h1bd : rows 1 b d)
    (hPcb : P c b) (hu : u < b) :
    ∃ b' < b, u < b' ∧ P c b' := by
  obtain ⟨n, p, hps, hPiff⟩ := hP
  obtain ⟨vw, hvw_le, hvw_n, hvw_u, hvw_p⟩ := (hPiff c b).1 hPcb
  have h1 : (· ≤ 2) (1 : ℕ) := by decide
  -- `blocks = [n + 1]`: `0..n-1 ↦ w_i`, `n ↦ b'`, `n+1 ↦ c`, `n+2 ↦ u`.
  let body : Matrix :=
    .conj (leRange 0 n n)
      (.conj (.neg (.le n (n + 2))) p)
  let mat : Matrix := .neg body
  have hscope : mat.inScope ([n + 1].sum + 2) := by
    have hsum : [n + 1].sum + 2 = n + 3 := by simp
    rw [hsum]
    have hp3 : p.inScope (n + 3) := by
      have hr := ren_scope (m := n + 2) (n := n + 3) (f := id) (fun i hi => by dsimp; omega) p hps
      have hid : ∀ r : Matrix, ren id r = r := by
        intro r; induction r with
        | eqn _ _ => rfl | le _ _ => rfl | row _ _ _ => rfl | add _ _ _ => rfl
        | neg _ ih => simp [ren, ih] | conj _ _ ih1 ih2 => simp [ren, ih1, ih2]
      rwa [hid] at hr
    exact ⟨leRange_scope 0 n (n + 3) (by omega) n (by omega), ⟨⟨by omega, by omega⟩, hp3⟩⟩
  let v0 : ℕ → Ord := fun i => if i = 0 then c else u
  have hv0 : ∀ i < 2, v0 i < b := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simpa [v0]
  have hsat_d : sigma rows (· ≤ 2) false d mat [n + 1] v0 := by
    simp only [sigma]
    refine ⟨fun i => if i.val < n then vw i.val else b, ?_, ?_⟩
    · intro i
      by_cases hi : i.val < n
      · simp [hi]; exact (hvw_le i.val hi).trans_lt hbd
      · simp [hi, hbd]
    · simp only [mat, Matrix.eval, not_not, body, leRange_eval]
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        have h1 : 0 + i < n + 1 := by omega
        have h2 : n < n + 1 := Nat.lt_succ_self n
        rw [dif_pos h1, dif_pos h2]
        simpa [hi] using hvw_le i hi
      · have h2 : n < n + 1 := Nat.lt_succ_self n
        have h3 : ¬ (n + 2 < n + 1) := by omega
        rw [dif_pos h2, dif_neg h3]
        have hsub : n + 2 - (n + 1) = 1 := by omega
        simp [hsub, v0, not_le.mpr hu]
      · refine (eval_congr (m := n + 2) (v := vw) ?_ p hps).1 hvw_p
        intro i hi
        by_cases hin : i < n
        · have h1 : i < n + 1 := by omega
          rw [dif_pos h1]; simp [hin]
        · by_cases hieq : i = n
          · rw [hieq, dif_pos (Nat.lt_succ_self n)]; simp [hvw_n]
          · have h1eq : i = n + 1 := by omega
            rw [h1eq, dif_neg (Nat.lt_irrefl (n + 1))]
            simp [v0, hvw_u]
  have hsat_b : sigma rows (· ≤ 2) false b mat [n + 1] v0 :=
    (((hR.2 1 Nat.one_pos h1 b d).mp h1bd).2 [n + 1] (by simp) 2 mat hscope v0 hv0).mpr hsat_d
  simp only [sigma] at hsat_b
  obtain ⟨a, ha, heval⟩ := hsat_b
  simp only [mat, Matrix.eval, not_not, body, leRange_eval] at heval
  obtain ⟨hale, hub', hp_eval⟩ := heval
  have ha_lt : a ⟨n, Nat.lt_succ_self n⟩ < b := ha ⟨n, Nat.lt_succ_self n⟩
  have hu_lt : u < a ⟨n, Nat.lt_succ_self n⟩ := by
    have h2 : n < n + 1 := Nat.lt_succ_self n
    have h3 : ¬ (n + 2 < n + 1) := by omega
    rw [dif_pos h2, dif_neg h3] at hub'
    have hsub : n + 2 - (n + 1) = 1 := by omega
    simpa [hsub, v0] using hub'
  refine ⟨a ⟨n, Nat.lt_succ_self n⟩, ha_lt, hu_lt, (hPiff c _).2 ?_⟩
  let w : ℕ → Ord := fun i =>
    if hi : i < n then a ⟨i, Nat.lt_succ_of_lt hi⟩
    else if i = n then a ⟨n, Nat.lt_succ_self n⟩
    else c
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h1 := hale i hi
    rw [dif_pos (by omega : 0 + i < n + 1), dif_pos (Nat.lt_succ_self n)] at h1
    simpa [w, hi] using h1
  · simp [w]
  · simp [w]
  · refine (eval_congr (m := n + 2) ?_ p hps).1 hp_eval
    intro i hi
    by_cases hin : i < n
    · rw [dif_pos (by omega : i < n + 1)]; simp [w, hin]
    · by_cases hieq : i = n
      · rw [hieq, dif_pos (Nat.lt_succ_self n)]; simp [w]
      · have h1eq : i = n + 1 := by omega
        rw [h1eq, dif_neg (Nat.lt_irrefl (n + 1))]; simp [w, v0]

/-- **General `Σ₂` Parametric Reflection for `Ex` Predicates.**
If `P` is `Ex`, `c < b < d`, `rows 2 b d`, `P c b`, and `u < b`, then there exists `β < b`
with `u < β`, `P c β`, and `rows 1 β b`. -/
theorem param_reflect_ex (hR : presents (· ≤ 2) false rows)
    {P : Ord → Ord → Prop} (hP : Ex rows P)
    {c b d u : Ord} (hcb : c < b) (hbd : b < d) (h2bd : rows 2 b d)
    (hPcb : P c b) (hu : u < b) :
    ∃ β, u < β ∧ β < b ∧ P c β ∧ rows 1 β b := by
  obtain ⟨n, p, hps, hPiff⟩ := hP
  obtain ⟨vw, hvw_le, hvw_n, hvw_u, hvw_p⟩ := (hPiff c b).1 hPcb
  have h2 : (· ≤ 2) (2 : ℕ) := by decide
  have h1bd : rows 1 b d := rowOne_of_rowTwo hR h2bd
  -- `blocks = [n + 1, 1]`:
  -- `0 ↦ z`, `1..n ↦ w_0..w_{n-1}`, `n+1 ↦ β`, `n+2 ↦ c`, `n+3 ↦ u`.
  let f : ℕ → ℕ := fun i => i + 1
  let mat : Matrix :=
    .conj (leRange 1 (n + 1) n)
      (.conj (.neg (.le (n + 1) (n + 3)))
        (.conj (ren f p)
          (.neg (.conj (.le (n + 1) 0) (.neg (.row 1 (n + 1) 0))))))
  have hscope : mat.inScope ([n + 1, 1].sum + 2) := by
    have hsum : [n + 1, 1].sum + 2 = n + 4 := by simp
    rw [hsum]
    refine ⟨leRange_scope 1 (n + 1) (n + 4) (by omega) n (by omega),
      ⟨⟨by omega, by omega⟩,
        ⟨ren_scope (m := n + 2) (n := n + 4) (f := f) (fun i hi => by simp [f]; omega) p hps,
          ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩⟩⟩
  let v0 : ℕ → Ord := fun i => if i = 0 then c else u
  have hv0 : ∀ i < 2, v0 i < b := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simpa [v0]
  have hsat_d : sigma rows (· ≤ 2) false d mat [n + 1, 1] v0 := by
    simp only [sigma]
    refine ⟨fun i => if i.val < n then vw i.val else b, ?_, ?_⟩
    · intro i
      by_cases hi : i.val < n
      · simp [hi]; exact (hvw_le i.val hi).trans_lt hbd
      · simp [hi, hbd]
    · rintro ⟨w, hw, hnot⟩
      apply hnot
      simp only [mat, Matrix.eval, leRange_eval, ren_eval]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [dif_neg (by omega : ¬ 1 + i < 1), dif_pos (by omega : 1 + i - 1 < n + 1),
          dif_neg (by omega : ¬ n + 1 < 1), dif_pos (by omega : n + 1 - 1 < n + 1)]
        have h1 : 1 + i - 1 = i := by omega
        have h2 : n + 1 - 1 = n := by omega
        simpa [h1, h2, hi] using hvw_le i hi
      · rw [dif_neg (by omega : ¬ n + 1 < 1), dif_pos (by omega : n + 1 - 1 < n + 1),
          dif_neg (by omega : ¬ n + 3 < 1), dif_neg (by omega : ¬ n + 3 - 1 < n + 1)]
        have hsub : n + 3 - 1 - (n + 1) = 1 := by omega
        simp [v0, not_le.mpr hu]
      · refine (eval_congr (m := n + 2) (v := vw) ?_ p hps).1 hvw_p
        intro i hi
        by_cases hin : i < n
        · rw [dif_neg (by dsimp [f]; omega : ¬ f i < 1),
            dif_pos (by dsimp [f]; omega : f i - 1 < n + 1)]
          simp [f, hin]
        · by_cases hieq : i = n
          · rw [hieq, dif_neg (by dsimp [f]; omega : ¬ f n < 1),
              dif_pos (by dsimp [f]; omega : f n - 1 < n + 1)]
            simp [f, hvw_n]
          · have h1eq : i = n + 1 := by omega
            rw [h1eq, dif_neg (by dsimp [f]; omega : ¬ f (n + 1) < 1),
              dif_neg (by dsimp [f]; omega : ¬ f (n + 1) - 1 < n + 1)]
            have hsub : f (n + 1) - 1 - (n + 1) = 0 := by simp [f]
            simp [hsub, v0, hvw_u]
      · rw [dif_neg (by omega : ¬ n + 1 < 1), dif_pos (by omega : n + 1 - 1 < n + 1),
          dif_pos (by omega : 0 < 1)]
        have hbz : b ≤ w 0 → rows 1 b (w 0) := fun hle =>
          rowOne_between hR (by decide) hle (hw 0).le h1bd
        simpa using hbz
  have hsat_b : sigma rows (· ≤ 2) false b mat [n + 1, 1] v0 :=
    (((hR.2 2 (by decide) h2 b d).mp h2bd).2 [n + 1, 1] (by simp) 2 mat hscope v0 hv0).mpr hsat_d
  simp only [sigma] at hsat_b
  obtain ⟨a, ha, hall⟩ := hsat_b
  have hstep : ∀ z < b,
      (∀ i (hi : i < n), a ⟨i, Nat.lt_succ_of_lt hi⟩ ≤ a ⟨n, Nat.lt_succ_self n⟩) ∧
      u < a ⟨n, Nat.lt_succ_self n⟩ ∧
      p.eval rows (· ≤ 2) false
        (fun i => if hi : i < n then a ⟨i, Nat.lt_succ_of_lt hi⟩
          else if i = n then a ⟨n, Nat.lt_succ_self n⟩ else c) ∧
      (a ⟨n, Nat.lt_succ_self n⟩ ≤ z → rows 1 (a ⟨n, Nat.lt_succ_self n⟩) z) := by
    intro z hz
    by_contra hbad
    apply hall
    refine ⟨fun _ => z, fun _ => hz, ?_⟩
    intro hev
    apply hbad
    simp only [mat, Matrix.eval, leRange_eval, ren_eval] at hev
    obtain ⟨h1, h2', h3, h4⟩ := hev
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      have h1i := h1 i hi
      rw [dif_neg (by omega : ¬ 1 + i < 1), dif_pos (by omega : 1 + i - 1 < n + 1),
        dif_neg (by omega : ¬ n + 1 < 1), dif_pos (by omega : n + 1 - 1 < n + 1)] at h1i
      simpa using h1i
    · rw [dif_neg (by omega : ¬ n + 1 < 1), dif_pos (by omega : n + 1 - 1 < n + 1),
        dif_neg (by omega : ¬ n + 3 < 1), dif_neg (by omega : ¬ n + 3 - 1 < n + 1)] at h2'
      have hsub : n + 3 - 1 - (n + 1) = 1 := by omega
      simpa [hsub, v0] using h2'
    · refine (eval_congr (m := n + 2) ?_ p hps).1 h3
      intro i hi
      by_cases hin : i < n
      · rw [dif_neg (by dsimp [f]; omega : ¬ f i < 1),
          dif_pos (by dsimp [f]; omega : f i - 1 < n + 1)]
        simp [f, hin]
      · by_cases hieq : i = n
        · rw [hieq, dif_neg (by dsimp [f]; omega : ¬ f n < 1),
            dif_pos (by dsimp [f]; omega : f n - 1 < n + 1)]
          simp [f]
        · have h1eq : i = n + 1 := by omega
          rw [h1eq, dif_neg (by dsimp [f]; omega : ¬ f (n + 1) < 1),
            dif_neg (by dsimp [f]; omega : ¬ f (n + 1) - 1 < n + 1)]
          have hsub : f (n + 1) - 1 - (n + 1) = 0 := by simp [f]
          simp [hsub, v0]
    · rw [dif_neg (by omega : ¬ n + 1 < 1), dif_pos (by omega : n + 1 - 1 < n + 1),
        dif_pos (by omega : 0 < 1)] at h4
      simpa using h4
  set β := a ⟨n, Nat.lt_succ_self n⟩
  have hβb : β < b := ha ⟨n, Nat.lt_succ_self n⟩
  have h0 := hstep β hβb
  have hPβ : P c β := by
    refine (hPiff c β).2 ⟨fun i => if hi : i < n then a ⟨i, Nat.lt_succ_of_lt hi⟩
      else if i = n then β else c, ?_, ?_, ?_, h0.2.2.1⟩
    · intro i hi; simp [hi]; exact h0.1 i hi
    · simp
    · simp
  have h1βb : rows 1 β b := by
    refine closed hR β b hβb.le fun γ hγ => ?_
    have hlim := isSuccLimit_of_rowTwo_left hR hbd h2bd
    let z := max β (Order.succ γ)
    have hzb : z < b := max_lt hβb (hlim.succ_lt hγ)
    exact ⟨z, (Order.lt_succ γ).trans_le (le_max_right _ _), hzb,
      (hstep z hzb).2.2.2 (le_max_left _ _)⟩
  exact ⟨β, h0.2.1, hβb, hPβ, h1βb⟩

/-! ### 3. Veblen levels `< ω³` (`ω² · m + ω · k + n`), `PatBase`, `VTm`, `Cov`, and `Pat` -/

/-- Veblen levels `ω² · m + ω · k + n` (`m, k, n : ℕ`), cofinal in `ω³`. -/
inductive Lvl where
  | mk (m k n : ℕ)
  deriving DecidableEq

/-- Ordinal value of a level `ω² · m + ω · k + n`. -/
noncomputable def Lvl.toOrd : Lvl → Ord
  | .mk m k n => (ω : Ord) ^ (2 : Ord) * (m : Ord) + ω * (k : Ord) + (n : Ord)

theorem Lvl.toOrd_zero : (Lvl.mk 0 0 0).toOrd = 0 := by
  simp [Lvl.toOrd]

theorem Lvl.toOrd_succ (m k n : ℕ) :
    (Lvl.mk m k (n + 1)).toOrd = (Lvl.mk m k n).toOrd + 1 := by
  simp [Lvl.toOrd, Nat.cast_succ, add_assoc]

theorem Lvl.toOrd_pos_of_ne_zero : ∀ {l : Lvl}, l ≠ .mk 0 0 0 → (0 : Ord) < l.toOrd
  | .mk 0 0 0, h => (h rfl).elim
  | .mk 0 0 (n + 1), _ => by
      simp only [Lvl.toOrd, Nat.cast_zero, mul_zero, zero_add]
      exact_mod_cast Nat.succ_pos n
  | .mk 0 (k + 1) n, _ => by
      simp only [Lvl.toOrd, Nat.cast_zero, mul_zero, zero_add]
      have h1 : (0 : Ord) < ω * ((k + 1 : ℕ) : Ord) :=
        mul_pos omega0_pos (by exact_mod_cast Nat.succ_pos k)
      exact h1.trans_le le_self_add
  | .mk (m + 1) k n, _ => by
      simp only [Lvl.toOrd]
      have h1 : (0 : Ord) < (ω : Ord) ^ (2 : Ord) * ((m + 1 : ℕ) : Ord) :=
        mul_pos (opow_pos _ omega0_pos) (by exact_mod_cast Nat.succ_pos m)
      exact h1.trans_le (le_self_add.trans le_self_add)

/-- Successor step over an arbitrary base pattern `base`:
`0 ↦ base`, `n + 1 ↦ (∃ b, PatSucc n c b ∧ b < d) ∧ rows 2 c d`. -/
def PatSucc (rows : Rows) (base : Ord → Ord → Prop) : ℕ → Ord → Ord → Prop
  | 0, c, d => base c d
  | n + 1, c, d => (∃ b, PatSucc rows base n c b ∧ b < d) ∧ rows 2 c d

/-- `ω`-limit step over a base pattern `base` (at `ω² · m`):
`0 ↦ base`, `k + 1 ↦ ∃ b, PatSucc (PatLim1 base k) 1 c b ∧ b < d ∧ rows 1 b d`. -/
def PatLim1 (rows : Rows) (base : Ord → Ord → Prop) : ℕ → Ord → Ord → Prop
  | 0, c, d => base c d
  | k + 1, c, d => ∃ b, PatSucc rows (PatLim1 rows base k) 1 c b ∧ (b < d ∧ rows 1 b d)

/-- `ω²`-limit step (`ω² · m`):
`0 ↦ (· = ·)`, `m + 1 ↦ ∃ b, PatSucc (PatLim2 m) 1 c b ∧ b < d ∧ rows 2 b d`. -/
def PatLim2 (rows : Rows) : ℕ → Ord → Ord → Prop
  | 0, c, d => c = d
  | m + 1, c, d => ∃ b, PatSucc rows (PatLim2 rows m) 1 c b ∧ (b < d ∧ rows 2 b d)

/-- Unified base `R₂`-pattern for Veblen level `l = (m, k, n)` on `(c, d)`. -/
def PatBase (rows : Rows) : Lvl → Ord → Ord → Prop
  | .mk m k n => PatSucc rows (PatLim1 rows (PatLim2 rows m) k) n

theorem PatSucc.le_of_base {base : Ord → Ord → Prop} (hb : ∀ {c d}, base c d → c ≤ d) :
    ∀ {n : ℕ} {c d : Ord}, PatSucc rows base n c d → c ≤ d
  | 0, _, _, h => hb h
  | _ + 1, _, _, ⟨⟨_, h1, h2⟩, _⟩ => (PatSucc.le_of_base hb h1).trans h2.le

theorem PatSucc.lt_of_succ {base : Ord → Ord → Prop} (hb : ∀ {c d}, base c d → c ≤ d)
    {n : ℕ} {c d : Ord} (h : PatSucc rows base (n + 1) c d) : c < d := by
  obtain ⟨⟨_, h1, h2⟩, _⟩ := h
  exact (PatSucc.le_of_base hb h1).trans_lt h2

theorem PatLim2.le : ∀ {m : ℕ} {c d : Ord}, PatLim2 rows m c d → c ≤ d
  | 0, _, _, h => le_of_eq h
  | m + 1, _, _, ⟨_, h1, h2, _⟩ => (PatSucc.le_of_base (PatLim2.le (m := m)) h1).trans h2.le

theorem PatLim2.lt_of_succ {m : ℕ} {c d : Ord} (h : PatLim2 rows (m + 1) c d) : c < d := by
  obtain ⟨_, h1, h2, _⟩ := h
  exact (PatSucc.le_of_base (PatLim2.le (m := m)) h1).trans_lt h2

theorem PatLim1.le {base : Ord → Ord → Prop} (hb : ∀ {c d}, base c d → c ≤ d) :
    ∀ {k : ℕ} {c d : Ord}, PatLim1 rows base k c d → c ≤ d
  | 0, _, _, h => hb h
  | k + 1, _, _, ⟨_, h1, h2, _⟩ => (PatSucc.le_of_base (PatLim1.le hb (k := k)) h1).trans h2.le

theorem PatLim1.lt_of_succ {base : Ord → Ord → Prop} (hb : ∀ {c d}, base c d → c ≤ d)
    {k : ℕ} {c d : Ord} (h : PatLim1 rows base (k + 1) c d) : c < d := by
  obtain ⟨_, h1, h2, _⟩ := h
  exact (PatSucc.le_of_base (PatLim1.le hb (k := k)) h1).trans_lt h2

theorem PatBase.le : ∀ {l : Lvl} {c d : Ord}, PatBase rows l c d → c ≤ d
  | .mk m k _, _, _, h => PatSucc.le_of_base (PatLim1.le (PatLim2.le (m := m)) (k := k)) h

theorem PatBase.lt : ∀ {l : Lvl}, l ≠ .mk 0 0 0 → ∀ {c d : Ord}, PatBase rows l c d → c < d
  | .mk 0 0 0, h, _, _, _ => (h rfl).elim
  | .mk m k (_ + 1), _, _, _, h =>
      PatSucc.lt_of_succ (PatLim1.le (PatLim2.le (m := m)) (k := k)) h
  | .mk m (_ + 1) 0, _, _, _, h =>
      PatLim1.lt_of_succ (PatLim2.le (m := m)) h
  | .mk (_ + 1) 0 0, _, _, _, h =>
      PatLim2.lt_of_succ h

theorem PatSucc.rowOne (hR : presents (· ≤ 2) false rows) {base : Ord → Ord → Prop}
    (hb : ∀ {c d}, base c d → rows 1 c d) :
    ∀ {n : ℕ} {c d : Ord}, PatSucc rows base n c d → rows 1 c d
  | 0, _, _, h => hb h
  | _ + 1, _, _, h => rowOne_of_rowTwo hR h.2

theorem PatLim2.rowOne (hR : presents (· ≤ 2) false rows) :
    ∀ {m : ℕ} {c d : Ord}, PatLim2 rows m c d → rows 1 c d
  | 0, _, _, h => h ▸ (laws hR).refl _
  | _ + 1, _, _, ⟨_, h1, _, h2⟩ => (laws hR).trans (rowOne_of_rowTwo hR h1.2) (rowOne_of_rowTwo hR h2)

theorem PatLim1.rowOne (hR : presents (· ≤ 2) false rows) {base : Ord → Ord → Prop}
    (hb : ∀ {c d}, base c d → rows 1 c d) :
    ∀ {k : ℕ} {c d : Ord}, PatLim1 rows base k c d → rows 1 c d
  | 0, _, _, h => hb h
  | _ + 1, _, _, ⟨_, h1, _, h2⟩ => (laws hR).trans (rowOne_of_rowTwo hR h1.2) h2

theorem PatBase.rowOne (hR : presents (· ≤ 2) false rows) :
    ∀ {l : Lvl} {c d : Ord}, PatBase rows l c d → rows 1 c d
  | .mk _ _ _, _, _, h => PatSucc.rowOne hR (PatLim1.rowOne hR (PatLim2.rowOne hR)) h

theorem PatSucc.ex_of_eq : ∀ n : ℕ, Ex rows (PatSucc rows (fun c d => c = d) (n + 1))
  | 0 => ex_congr (Ex.lt.guard (k := 2) (by decide)) fun c d => by
      simp [PatSucc]
  | n + 1 =>
      ((PatSucc.ex_of_eq n).comp Ex.lt (fun _ _ h => h.le)).guard (k := 2) (by decide)

theorem PatSucc.ex_of_base {base : Ord → Ord → Prop} (hE : Ex rows base) :
    ∀ n : ℕ, Ex rows (PatSucc rows base n)
  | 0 => hE
  | n + 1 => ((PatSucc.ex_of_base hE n).comp Ex.lt (fun _ _ h => h.le)).guard (k := 2) (by decide)

theorem PatLim2.ex : ∀ m : ℕ, Ex rows (PatLim2 rows (m + 1))
  | 0 => (PatSucc.ex_of_eq 0).comp (Ex.lt.guard (k := 2) (by decide)) (fun _ _ h => h.1.le)
  | m + 1 =>
      (PatSucc.ex_of_base (PatLim2.ex m) 1).comp (Ex.lt.guard (k := 2) (by decide))
        (fun _ _ h => h.1.le)

theorem PatLim1.ex_of_eq : ∀ k : ℕ, Ex rows (PatLim1 rows (fun c d => c = d) (k + 1))
  | 0 => (PatSucc.ex_of_eq 0).comp (Ex.lt.guard (k := 1) (by decide)) (fun _ _ h => h.1.le)
  | k + 1 =>
      (PatSucc.ex_of_base (PatLim1.ex_of_eq k) 1).comp (Ex.lt.guard (k := 1) (by decide))
        (fun _ _ h => h.1.le)

theorem PatLim1.ex_of_base {base : Ord → Ord → Prop} (hE : Ex rows base) :
    ∀ k : ℕ, Ex rows (PatLim1 rows base k)
  | 0 => hE
  | k + 1 =>
      (PatSucc.ex_of_base (PatLim1.ex_of_base hE k) 1).comp (Ex.lt.guard (k := 1) (by decide))
        (fun _ _ h => h.1.le)

theorem PatBase.ex : ∀ {l : Lvl}, l ≠ .mk 0 0 0 → Ex rows (PatBase rows l)
  | .mk 0 0 0, h => (h rfl).elim
  | .mk 0 0 (n + 1), _ => PatSucc.ex_of_eq n
  | .mk 0 (k + 1) n, _ => PatSucc.ex_of_base (PatLim1.ex_of_eq k) n
  | .mk (m + 1) k n, _ => PatSucc.ex_of_base (PatLim1.ex_of_base (PatLim2.ex m) k) n

/-- From `PatBase (.mk m (k + 1) 0) c d`, obtain `b < d` with `rows 2 c b` and
`PatBase (.mk m k (n + 1)) c b'` for every `n : ℕ` strictly below `b`. -/
theorem exists_patSucc_below_of_lim1 (hR : presents (· ≤ 2) false rows) {m k : ℕ} {c d : Ord}
    (hP : PatBase rows (.mk m (k + 1) 0) c d) :
    ∃ b < d, c < b ∧ rows 2 c b ∧ ∀ n : ℕ, ∃ b' < b, PatBase rows (.mk m k (n + 1)) c b' := by
  obtain ⟨b, hP1, hbd, h1bd⟩ := hP
  have hcb : c < b := PatBase.lt (l := .mk m k 1) (by intro e; cases e) hP1
  have hEx1 : Ex rows (PatBase rows (.mk m k 1)) := PatBase.ex (l := .mk m k 1) (by intro e; cases e)
  refine ⟨b, hbd, hcb, hP1.2, ?_⟩
  intro n
  induction n with
  | zero =>
    obtain ⟨b', hb'b, _, hP'⟩ := ex_reflect_param_above hR hEx1 hcb hbd h1bd hP1 hcb
    exact ⟨b', hb'b, hP'⟩
  | succ n ih =>
    obtain ⟨b₁, hb₁b, hP₁⟩ := ih
    obtain ⟨b₂, hb₂b, hb₁b₂, hP₂⟩ := ex_reflect_param_above hR hEx1 hcb hbd h1bd hP1 hb₁b
    exact ⟨b₂, hb₂b, ⟨b₁, hP₁, hb₁b₂⟩, hP₂.2⟩

/-- Transitivity of `rows 2` from `presents (· ≤ 2) false rows`. -/
theorem rowTwo_trans (hR : presents (· ≤ 2) false rows) {a b c : Ord}
    (h1 : rows 2 a b) (h2 : rows 2 b c) : rows 2 a c := by
  have h1' := (hR.2 2 (by decide) (by decide) a b).mp h1
  have h2' := (hR.2 2 (by decide) (by decide) b c).mp h2
  refine (hR.2 2 (by decide) (by decide) a c).mpr ⟨h1'.1.trans h2'.1, fun blocks hlen m mat hscope v hv => ?_⟩
  exact (h1'.2 blocks hlen m mat hscope v hv).trans
    (h2'.2 blocks hlen m mat hscope v fun i hi => (hv i hi).trans_le h1'.1)

/-- From `PatBase (.mk (m + 1) 0 0) c d`, obtain `b < d` with `rows 2 c d` and
`PatBase (.mk m k 1) c b` for every `k : ℕ`. -/
theorem exists_patLim1_below_of_lim2 (hR : presents (· ≤ 2) false rows) {m : ℕ} {c d : Ord}
    (hP : PatBase rows (.mk (m + 1) 0 0) c d) :
    ∃ b < d, c < d ∧ rows 2 c d ∧ ∀ k : ℕ, PatBase rows (.mk m k 1) c b := by
  obtain ⟨b, hP1, hbd, h2bd⟩ := hP
  have hcb : c < b := PatBase.lt (l := .mk m 0 1) (by intro e; cases e) hP1
  have h2cd : rows 2 c d := rowTwo_trans hR hP1.2 h2bd
  refine ⟨b, hbd, hcb.trans hbd, h2cd, ?_⟩
  intro k
  induction k with
  | zero => exact hP1
  | succ k ih =>
    have hEx1 : Ex rows (PatBase rows (.mk m k 1)) :=
      PatBase.ex (l := .mk m k 1) (by intro e; cases e)
    obtain ⟨β, _, hβb, hPβ, h1βb⟩ := param_reflect_ex hR hEx1 hcb hbd h2bd ih hcb
    have hLim : PatBase rows (.mk m (k + 1) 0) c b := ⟨β, hPβ, hβb, h1βb⟩
    have hExL : Ex rows (PatBase rows (.mk m (k + 1) 0)) :=
      PatBase.ex (l := .mk m (k + 1) 0) (by intro e; cases e)
    obtain ⟨γ, _, hγb, hPγ, _⟩ := param_reflect_ex hR hExL hcb hbd h2bd hLim hcb
    exact ⟨⟨γ, hPγ, hγb⟩, hP1.2⟩

/-- Veblen terms below level `ω³`: `nil` (`0`) and `node l a r` (`veblen l.toOrd (val a) + val r`). -/
inductive VTm where
  | nil
  | node (l : Lvl) (a r : VTm)

/-- Ordinal value of a Veblen term. -/
noncomputable def val : VTm → Ord
  | .nil => 0
  | .node l a r => veblen l.toOrd (val a) + val r

/-- Cover predicate for `VTm` in `(u, y]`. -/
def Cov (rows : Rows) : VTm → Ord → Ord → Prop
  | .nil => fun u y => u ≤ y
  | .node (.mk 0 0 0) a r => fun u y =>
      ∃ z, (∃ x, u < x ∧ (Cov rows a x z ∧ rows 1 x z)) ∧ Cov rows r z y
  | .node l a r => fun u y =>
      ∃ e, (∃ c, u < c ∧ ((∃ d, PatBase rows l c d ∧ Cov rows a d e) ∧ rows 1 c e)) ∧
        Cov rows r e y

/-- A level-`l`, argument-`a` pattern on `(c, e)`. -/
def Pat (rows : Rows) (l : Lvl) (a : VTm) (c e : Ord) : Prop :=
  match l with
  | .mk 0 0 0 => Cov rows a c e ∧ rows 1 c e
  | _ => (∃ d, PatBase rows l c d ∧ Cov rows a d e) ∧ rows 1 c e

theorem Cov.le : ∀ {t : VTm} {u y : Ord}, Cov rows t u y → u ≤ y
  | .nil, _, _, h => h
  | .node (.mk 0 0 0) _ _, _, _, ⟨_, ⟨_, h1, h2, _⟩, h3⟩ =>
      (h1.le.trans (Cov.le h2)).trans (Cov.le h3)
  | .node (.mk 0 0 (_ + 1)) _ _, _, _, ⟨_, ⟨_, h1, ⟨_, hd, h2⟩, _⟩, h3⟩ =>
      (h1.le.trans ((PatBase.le hd).trans (Cov.le h2))).trans (Cov.le h3)
  | .node (.mk 0 (_ + 1) _) _ _, _, _, ⟨_, ⟨_, h1, ⟨_, hd, h2⟩, _⟩, h3⟩ =>
      (h1.le.trans ((PatBase.le hd).trans (Cov.le h2))).trans (Cov.le h3)
  | .node (.mk (_ + 1) _ _) _ _, _, _, ⟨_, ⟨_, h1, ⟨_, hd, h2⟩, _⟩, h3⟩ =>
      (h1.le.trans ((PatBase.le hd).trans (Cov.le h2))).trans (Cov.le h3)

theorem Pat.le {l : Lvl} {a : VTm} {c e : Ord} (h : Pat rows l a c e) : c ≤ e := by
  cases l with
  | mk m k n =>
    match m, k, n with
    | 0, 0, 0 => exact Cov.le h.1
    | 0, 0, _ + 1 => obtain ⟨⟨_, hd, hC⟩, _⟩ := h; exact (PatBase.le hd).trans (Cov.le hC)
    | 0, _ + 1, _ => obtain ⟨⟨_, hd, hC⟩, _⟩ := h; exact (PatBase.le hd).trans (Cov.le hC)
    | _ + 1, _, _ => obtain ⟨⟨_, hd, hC⟩, _⟩ := h; exact (PatBase.le hd).trans (Cov.le hC)

theorem Pat.of_patBase {l : Lvl} {a : VTm} {c d e : Ord}
    (hd : PatBase rows l c d) (hC : Cov rows a d e) (h1 : rows 1 c e) :
    Pat rows l a c e := by
  cases l with
  | mk m k n =>
    match m, k, n with
    | 0, 0, 0 =>
      have heq : c = d := hd
      subst heq
      exact ⟨hC, h1⟩
    | 0, 0, _ + 1 => exact ⟨⟨d, hd, hC⟩, h1⟩
    | 0, _ + 1, _ => exact ⟨⟨d, hd, hC⟩, h1⟩
    | _ + 1, _, _ => exact ⟨⟨d, hd, hC⟩, h1⟩

theorem Cov.ex : ∀ t : VTm, Ex rows (Cov rows t)
  | .nil => Ex.le
  | .node (.mk 0 0 0) a r =>
      (Ex.lt.comp ((Cov.ex a).guard (k := 1) (by decide)) (fun _ _ h => h.1.le)).comp
        (Cov.ex r) (fun _ _ h => Cov.le h)
  | .node (.mk 0 0 (n + 1)) a r =>
      (Ex.lt.comp
        (((PatBase.ex (l := .mk 0 0 (n + 1)) (by intro e; cases e)).comp (Cov.ex a)
          (fun _ _ h => Cov.le h)).guard (k := 1) (by decide))
        (fun _ _ h => h.1.elim fun _ hd => (PatBase.le hd.1).trans (Cov.le hd.2))).comp
        (Cov.ex r) (fun _ _ h => Cov.le h)
  | .node (.mk 0 (k + 1) n) a r =>
      (Ex.lt.comp
        (((PatBase.ex (l := .mk 0 (k + 1) n) (by intro e; cases e)).comp (Cov.ex a)
          (fun _ _ h => Cov.le h)).guard (k := 1) (by decide))
        (fun _ _ h => h.1.elim fun _ hd => (PatBase.le hd.1).trans (Cov.le hd.2))).comp
        (Cov.ex r) (fun _ _ h => Cov.le h)
  | .node (.mk (m + 1) k n) a r =>
      (Ex.lt.comp
        (((PatBase.ex (l := .mk (m + 1) k n) (by intro e; cases e)).comp (Cov.ex a)
          (fun _ _ h => Cov.le h)).guard (k := 1) (by decide))
        (fun _ _ h => h.1.elim fun _ hd => (PatBase.le hd.1).trans (Cov.le hd.2))).comp
        (Cov.ex r) (fun _ _ h => Cov.le h)

theorem Pat.ex (l : Lvl) (a : VTm) : Ex rows (Pat rows l a) := by
  cases l with
  | mk m k n =>
    match m, k, n with
    | 0, 0, 0 => exact (Cov.ex a).guard (k := 1) (by decide)
    | 0, 0, n + 1 =>
      exact ((PatBase.ex (l := .mk 0 0 (n + 1)) (by intro e; cases e)).comp (Cov.ex a)
        (fun _ _ h => Cov.le h)).guard (k := 1) (by decide)
    | 0, k + 1, n =>
      exact ((PatBase.ex (l := .mk 0 (k + 1) n) (by intro e; cases e)).comp (Cov.ex a)
        (fun _ _ h => Cov.le h)).guard (k := 1) (by decide)
    | m + 1, k, n =>
      exact ((PatBase.ex (l := .mk (m + 1) k n) (by intro e; cases e)).comp (Cov.ex a)
        (fun _ _ h => Cov.le h)).guard (k := 1) (by decide)

theorem cov_node_of_pat {l : Lvl} {a r : VTm} {u c e y : Ord}
    (huc : u < c) (hP : Pat rows l a c e) (hCr : Cov rows r e y) :
    Cov rows (.node l a r) u y := by
  cases l with
  | mk m k n =>
    match m, k, n with
    | 0, 0, 0 => exact ⟨e, ⟨c, huc, hP⟩, hCr⟩
    | 0, 0, _ + 1 => exact ⟨e, ⟨c, huc, hP⟩, hCr⟩
    | 0, _ + 1, _ => exact ⟨e, ⟨c, huc, hP⟩, hCr⟩
    | _ + 1, _, _ => exact ⟨e, ⟨c, huc, hP⟩, hCr⟩

/-! ### 4. Cofinality, `step_down`, `dom_succ_level`, `dom_limit_level`, and `dom` -/

/-- `n`-fold addition of `ω ^ val c` (`rep c n`). -/
def rep (c : VTm) : ℕ → VTm
  | 0 => .nil
  | n + 1 => .node (.mk 0 0 0) c (rep c n)

theorem val_rep (c : VTm) : ∀ n : ℕ, val (rep c n) = ω ^ val c * (n : Ord)
  | 0 => by simp [rep, val]
  | n + 1 => by
      simp only [rep, val, Lvl.toOrd_zero, veblen_zero_apply, val_rep c n,
        Nat.cast_succ, mul_add_one]
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, mul_add_one, ← add_assoc, ih]

/-- `k`-fold nesting of `node l · nil` starting from `s`. -/
def iterNode (l : Lvl) : ℕ → VTm → VTm
  | 0, s => s
  | k + 1, s => .node l (iterNode l k s) .nil

theorem val_iterNode (l : Lvl) (s : VTm) :
    ∀ k : ℕ, val (iterNode l k s) = (veblen l.toOrd)^[k] (val s)
  | 0 => rfl
  | k + 1 => by
      rw [iterNode, val, val, add_zero, val_iterNode l s k, Function.iterate_succ_apply']

theorem wrap_reflect (hR : presents (· ≤ 2) false rows) {x y z : Ord} {c : VTm}
    (hxy : rows 1 x y) (hz : z < y) (hC : Cov rows c x z) {u : Ord} (hu : u < x) :
    ∃ z' < x, ∃ x', u < x' ∧ (Cov rows c x' z' ∧ rows 1 x' z') := by
  have hΦ : Ex rows (fun u z => ∃ x', u < x' ∧ (Cov rows c x' z ∧ rows 1 x' z)) :=
    Ex.lt.comp ((Cov.ex c).guard (by decide)) (fun _ _ h => h.1.le)
  exact hΦ.reflect hR hxy hu
    ⟨z, hz, x, hu, hC, rowOne_between hR (by decide) hC.le hz.le hxy⟩

theorem rep_cofinal (hR : presents (· ≤ 2) false rows) {x y z : Ord} {c : VTm}
    (hxy : rows 1 x y) (hz : z < y) (hC : Cov rows c x z) :
    ∀ n : ℕ, ∀ u < x, ∃ y' < x, Cov rows (rep c n) u y'
  | 0, u, hu => ⟨u, hu, le_rfl⟩
  | n + 1, u, hu => by
    obtain ⟨z', hz', hx'⟩ := wrap_reflect hR hxy hz hC hu
    obtain ⟨y', hy', h⟩ := rep_cofinal hR hxy hz hC n z' hz'
    exact ⟨y', hy', z', hx', h⟩

/-- Reflect any `Pat l a` occurring at `(c, e')` below `c` using `rows 1 c e` (`e' < e`). -/
theorem pat_reflect (hR : presents (· ≤ 2) false rows) {l : Lvl} {a : VTm} {c e' e : Ord}
    (h1 : rows 1 c e) (he' : e' < e) (hP : Pat rows l a c e') :
    ∀ u < c, ∃ z < c, Cov rows (.node l a .nil) u z := by
  intro u hu
  have hΦ : Ex rows (fun u z => ∃ x, u < x ∧ Pat rows l a x z) :=
    Ex.lt.comp (Pat.ex l a) (fun _ _ h => Pat.le h)
  obtain ⟨z, hz, x, hux, hPx⟩ := hΦ.reflect hR h1 hu ⟨e', he', c, hu, hP⟩
  exact ⟨z, hz, cov_node_of_pat hux hPx le_rfl⟩

/-- **Successor step-down.** If `PatBase l' c b` holds with `b < d` and `rows 2 c d`, and `s`
is cofinally covered below `d`, then `.node l' s .nil` is cofinally covered below both `c`
and `d`. -/
theorem step_down (hR : presents (· ≤ 2) false rows) {l' : Lvl} {c b d : Ord}
    (hb : PatBase rows l' c b) (hbd : b < d) (h2 : rows 2 c d) {s : VTm}
    (hs : ∀ u < d, ∃ y < d, Cov rows s u y) :
    (∀ u < c, ∃ y < c, Cov rows (.node l' s .nil) u y) ∧
    (∀ u < d, ∃ y < d, Cov rows (.node l' s .nil) u y) := by
  have h1 : rows 1 c d := rowOne_of_rowTwo hR h2
  obtain ⟨e', he'd, hCs⟩ := hs b hbd
  have h1ce' : rows 1 c e' :=
    rowOne_between hR (by decide) ((PatBase.le hb).trans hCs.le) he'd.le h1
  have hP : Pat rows l' s c e' := Pat.of_patBase hb hCs h1ce'
  have hc := pat_reflect hR h1 he'd hP
  exact ⟨hc, (Cov.ex _).lift hR h2 hc⟩

/-- Iterated `step_down`: `iterNode l' k s` is cofinally covered below `c` and `d`. -/
theorem iterNode_cofinal (hR : presents (· ≤ 2) false rows) {l' : Lvl} {c b d : Ord}
    (hb : PatBase rows l' c b) (hbd : b < d) (h2 : rows 2 c d) {s : VTm}
    (hsc : ∀ u < c, ∃ y < c, Cov rows s u y)
    (hsd : ∀ u < d, ∃ y < d, Cov rows s u y) :
    ∀ k : ℕ, (∀ u < c, ∃ y < c, Cov rows (iterNode l' k s) u y) ∧
      (∀ u < d, ∃ y < d, Cov rows (iterNode l' k s) u y)
  | 0 => ⟨hsc, hsd⟩
  | k + 1 => step_down hR hb hbd h2 (iterNode_cofinal hR hb hbd h2 hsc hsd k).2

/-- Adding a `+ 1` tail (`node (.mk 0 0 0) .nil .nil`) preserves cofinality below any limit. -/
theorem cov_add_one_cofinal (hR : presents (· ≤ 2) false rows) {l : Lvl} {a : VTm} {x : Ord}
    (hx : IsSuccLimit x)
    (h : ∀ u < x, ∃ z < x, Cov rows (.node l a .nil) u z) :
    ∀ u < x, ∃ y < x, Cov rows (.node l a (.node (.mk 0 0 0) .nil .nil)) u y := by
  intro u hu
  obtain ⟨z, hzx, hCz⟩ := h u hu
  have h1z : z + 1 < x := hx.add_one_lt hzx
  refine ⟨z + 1, h1z, ?_⟩
  cases l with
  | mk m k n =>
    match m, k, n with
    | 0, 0, 0 =>
      obtain ⟨e, he, hle⟩ := hCz
      exact ⟨e, he, z + 1, ⟨z + 1, hle.trans_lt (lt_add_one z), le_rfl, (laws hR).refl _⟩, le_rfl⟩
    | 0, 0, _ + 1 =>
      obtain ⟨e, he, hle⟩ := hCz
      exact ⟨e, he, z + 1, ⟨z + 1, hle.trans_lt (lt_add_one z), le_rfl, (laws hR).refl _⟩, le_rfl⟩
    | 0, _ + 1, _ =>
      obtain ⟨e, he, hle⟩ := hCz
      exact ⟨e, he, z + 1, ⟨z + 1, hle.trans_lt (lt_add_one z), le_rfl, (laws hR).refl _⟩, le_rfl⟩
    | _ + 1, _, _ =>
      obtain ⟨e, he, hle⟩ := hCz
      exact ⟨e, he, z + 1, ⟨z + 1, hle.trans_lt (lt_add_one z), le_rfl, (laws hR).refl _⟩, le_rfl⟩

/-- Helper for successor-level domination (covers all `(m, k, n + 1)` uniformly). -/
theorem dom_succ_level (hR : presents (· ≤ 2) false rows) {l' l : Lvl}
    (hl : l.toOrd = l'.toOrd + 1)
    {a : VTm} {u c b d e y : Ord}
    (huc : u < c) (hb : PatBase rows l' c b) (hbd : b < d) (h2cd : rows 2 c d)
    (hCa : Cov rows a d e) (h1ce : rows 1 c e) (hey : e ≤ y)
    (hPl : ∀ {a' : VTm} {e' : Ord}, Cov rows a' d e' → rows 1 c e' → Pat rows l a' c e')
    (iha : ∀ β < val a, ∃ s z, β ≤ val s ∧ val s < val a ∧ z < e ∧ Cov rows s d z)
    {β : Ord} (hβ : β < veblen l.toOrd (val a)) :
    ∃ s z, β ≤ val s ∧ val s < veblen l.toOrd (val a) ∧ z < y ∧ Cov rows s u z := by
  have hlpos : (0 : Ord) < l.toOrd := by rw [hl]; exact zero_lt_one.trans_le le_add_self
  have hl'lt : l'.toOrd < l.toOrd := by rw [hl]; exact lt_add_one _
  have hβ' : β < veblen (l'.toOrd + 1) (val a) := by rwa [← hl]
  have hcb_lt : c < d := (PatBase.le hb).trans_lt hbd
  have hcy : c < y := (hcb_lt.trans_le hCa.le).trans_le hey
  rcases veblen_succ_split l'.toOrd (val a) β hβ' with ⟨k, hk⟩ | ⟨ν, hν, k, hk⟩
  · obtain ⟨z, hzc, hCz⟩ :=
      (iterNode_cofinal hR hb hbd h2cd (s := .nil)
        (fun w hw => ⟨w, hw, le_rfl⟩) (fun w hw => ⟨w, hw, le_rfl⟩) k).1 u huc
    refine ⟨iterNode l' k .nil, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · rw [val_iterNode, val]; exact hk.le
    · rw [val_iterNode, val]
      exact iterate_veblen_lt hl'lt (veblen_pos_all _ _) k
  · obtain ⟨a', e', hνa', ha'a, he'e, hCa'⟩ := iha ν hν
    have h1ce' : rows 1 c e' :=
      rowOne_between hR (by decide) ((hcb_lt.le).trans hCa'.le) he'e.le h1ce
    have hPa' : Pat rows l a' c e' := hPl hCa' h1ce'
    have hna'_c := pat_reflect hR h1ce he'e hPa'
    have hna'_d := (Cov.ex _).lift hR h2cd hna'_c
    have hs_c := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_left hR hcb_lt h2cd) hna'_c
    have hs_d := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_right hR hcb_lt h2cd) hna'_d
    set s0 : VTm := .node l a' (.node (.mk 0 0 0) .nil .nil)
    obtain ⟨z, hzc, hCz⟩ := (iterNode_cofinal hR hb hbd h2cd hs_c hs_d k).1 u huc
    have hs0_val : val s0 = veblen l.toOrd (val a') + 1 := by
      simp [s0, val, Lvl.toOrd_zero]
    refine ⟨iterNode l' k s0, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · rw [val_iterNode, hs0_val]
      have hmono : veblen (l'.toOrd + 1) ν + 1 ≤ veblen l.toOrd (val a') + 1 := by
        rw [← hl]
        exact add_le_add_left ((isNormal_veblen l.toOrd).monotone hνa') 1
      have hiter : ∀ m : ℕ, (veblen l'.toOrd)^[m] (veblen (l'.toOrd + 1) ν + 1) ≤
          (veblen l'.toOrd)^[m] (veblen l.toOrd (val a') + 1) := by
        intro m; induction m with
        | zero => exact hmono
        | succ m ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact (isNormal_veblen l'.toOrd).monotone ih
      exact hk.le.trans (hiter k)
    · rw [val_iterNode, hs0_val]
      exact iterate_veblen_lt hl'lt (add_one_lt_veblen_of_lt hlpos ha'a) k

/-- Helper for limit-level domination (covers both `(m, k + 1, 0)` and `(m + 1, 0, 0)` uniformly). -/
theorem dom_limit_level (hR : presents (· ≤ 2) false rows) {l : Lvl}
    (hlpos : (0 : Ord) < l.toOrd) {f : ℕ → Lvl}
    (hf_mono : Monotone (fun n => (f n).toOrd))
    (hf_lt : ∀ n : ℕ, (f n).toOrd < l.toOrd)
    (hf_cof : ∀ i < l.toOrd, ∃ n : ℕ, i < (f n).toOrd)
    {a : VTm} {u c top d e y : Ord}
    (huc : u < c) (hct : c < top) (h2ct : rows 2 c top) (htd : top ≤ d)
    (hCa : Cov rows a d e) (h1ce : rows 1 c e) (hey : e ≤ y)
    (hPl : ∀ {a' : VTm} {e' : Ord}, Cov rows a' d e' → rows 1 c e' → Pat rows l a' c e')
    (hstep : ∀ n : ℕ, ∃ b' < top, PatBase rows (f n) c b')
    (iha : ∀ β < val a, ∃ s z, β ≤ val s ∧ val s < val a ∧ z < e ∧ Cov rows s d z)
    {β : Ord} (hβ : β < veblen l.toOrd (val a)) :
    ∃ s z, β ≤ val s ∧ val s < veblen l.toOrd (val a) ∧ z < y ∧ Cov rows s u z := by
  have h1ct : rows 1 c top := rowOne_of_rowTwo hR h2ct
  have hcy : c < y := ((hct.trans_le htd).trans_le hCa.le).trans_le hey
  rcases veblen_limit_split hlpos.ne' hf_mono hf_cof (val a) β hβ with ⟨n, hn⟩ | ⟨ν, hν, n, hn⟩
  · obtain ⟨b', hb't, hP'⟩ := hstep n
    have h1cb' : rows 1 c b' := PatBase.rowOne hR hP'
    have hPfn : Pat rows (f n) .nil c b' := Pat.of_patBase hP' le_rfl h1cb'
    obtain ⟨z, hzc, hCz⟩ := pat_reflect hR h1ct hb't hPfn u huc
    refine ⟨.node (f n) .nil .nil, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · simpa [val] using hn.le
    · simp only [val, add_zero]
      have h1 : veblen (f n).toOrd 0 < veblen l.toOrd 0 :=
        veblen_zero_lt_veblen_zero.2 (hf_lt n)
      exact h1.trans_le ((isNormal_veblen l.toOrd).monotone zero_le)
  · obtain ⟨a', e', hνa', ha'a, he'e, hCa'⟩ := iha ν hν
    have h1ce' : rows 1 c e' :=
      rowOne_between hR (by decide) ((hct.trans_le htd).le.trans hCa'.le) he'e.le h1ce
    have hPa' : Pat rows l a' c e' := hPl hCa' h1ce'
    have hna'_c := pat_reflect hR h1ce he'e hPa'
    have hna'_t := (Cov.ex _).lift hR h2ct hna'_c
    have hs_t := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_right hR hct h2ct) hna'_t
    set s0 : VTm := .node l a' (.node (.mk 0 0 0) .nil .nil)
    obtain ⟨b', hb't, hP'⟩ := hstep n
    obtain ⟨e'', he''t, hCs0⟩ := hs_t b' hb't
    have h1ce'' : rows 1 c e'' :=
      rowOne_between hR (by decide) ((PatBase.le hP').trans hCs0.le) he''t.le h1ct
    have hPfn : Pat rows (f n) s0 c e'' := Pat.of_patBase hP' hCs0 h1ce''
    obtain ⟨z, hzc, hCz⟩ := pat_reflect hR h1ct he''t hPfn u huc
    have hs0_val : val s0 = veblen l.toOrd (val a') + 1 := by
      simp [s0, val, Lvl.toOrd_zero]
    refine ⟨.node (f n) s0 .nil, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · simp only [val, add_zero, hs0_val]
      exact hn.le.trans ((isNormal_veblen _).monotone
        (add_le_add_left ((isNormal_veblen l.toOrd).monotone hνa') 1))
    · simp only [val, add_zero, hs0_val]
      have h1 : veblen l.toOrd (val a') + 1 < veblen l.toOrd (val a) :=
        add_one_lt_veblen_of_lt hlpos ha'a
      have hfp := veblen_veblen_of_lt (hf_lt n) (val a)
      exact ((isNormal_veblen _).strictMono h1).trans_eq hfp

private theorem lim1_seq_mono (m k : ℕ) :
    Monotone (fun n : ℕ => (Lvl.mk m k (n + 1)).toOrd) := by
  intro a b hab
  simp only [Lvl.toOrd]
  exact add_le_add le_rfl (by exact_mod_cast Nat.succ_le_succ hab)

private theorem lim1_seq_lt (m k n : ℕ) :
    (Lvl.mk m k (n + 1)).toOrd < (Lvl.mk m (k + 1) 0).toOrd := by
  simp only [Lvl.toOrd, Nat.cast_zero, add_zero, Nat.cast_succ, mul_add_one, add_assoc]
  exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 (natCast_lt_omega0 (n + 1)))

private theorem lim1_seq_cof (m k : ℕ) :
    ∀ i < (Lvl.mk m (k + 1) 0).toOrd, ∃ n : ℕ, i < (Lvl.mk m k (n + 1)).toOrd := by
  intro i hi
  simp only [Lvl.toOrd, Nat.cast_zero, add_zero, Nat.cast_succ, mul_add_one] at hi
  set base := (ω : Ord) ^ (2 : Ord) * (m : Ord) + ω * (k : Ord)
  rcases lt_or_ge i base with hlt | hge
  · refine ⟨0, hlt.trans ?_⟩
    simp only [Lvl.toOrd]
    exact lt_add_of_pos_right _ (by exact_mod_cast Nat.succ_pos 0)
  · have hsub : i - base < ω := by
      have : base + (i - base) < base + ω := by
        rw [Ordinal.add_sub_cancel_of_le hge]
        simpa [base, add_assoc] using hi
      exact (add_lt_add_iff_left base).1 this
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hsub
    refine ⟨n, ?_⟩
    simp only [Lvl.toOrd]
    rw [← Ordinal.add_sub_cancel_of_le hge, hn]
    exact (add_lt_add_iff_left base).2 (by exact_mod_cast Nat.lt_succ_self n)

private theorem lim2_seq_mono (m : ℕ) :
    Monotone (fun k : ℕ => (Lvl.mk m k 1).toOrd) := by
  intro a b hab
  simp only [Lvl.toOrd]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_right (by exact_mod_cast hab) _)) le_rfl

private theorem lim2_seq_lt (m k : ℕ) :
    (Lvl.mk m k 1).toOrd < (Lvl.mk (m + 1) 0 0).toOrd := by
  simp only [Lvl.toOrd, Nat.cast_zero, mul_zero, add_zero, Nat.cast_succ, mul_add_one]
  rw [add_assoc]
  apply (add_lt_add_iff_left _).2
  have h2 : (ω : Ord) ^ (2 : Ord) = ω * ω := by
    rw [show (2 : Ord) = 1 + 1 by norm_num, opow_add, opow_one]
  rw [h2]
  have hlt1 : ω * (k : Ord) + 1 < ω * ((k + 1 : ℕ) : Ord) := by
    rw [Nat.cast_succ, mul_add_one]
    exact (add_lt_add_iff_left _).2 one_lt_omega0
  simpa using hlt1.trans (mul_lt_mul_of_pos_left (natCast_lt_omega0 (k + 1)) omega0_pos)

private theorem lim2_seq_cof (m : ℕ) :
    ∀ i < (Lvl.mk (m + 1) 0 0).toOrd, ∃ k : ℕ, i < (Lvl.mk m k 1).toOrd := by
  intro i hi
  simp only [Lvl.toOrd, Nat.cast_zero, mul_zero, add_zero, Nat.cast_succ, mul_add_one] at hi
  set base := (ω : Ord) ^ (2 : Ord) * (m : Ord)
  rcases lt_or_ge i base with hlt | hge
  · refine ⟨0, hlt.trans ?_⟩
    simp only [Lvl.toOrd, Nat.cast_zero, mul_zero, add_zero]
    exact lt_add_of_pos_right _ (by exact_mod_cast Nat.succ_pos 0)
  · have hsub : i - base < (ω : Ord) ^ (2 : Ord) := by
      have : base + (i - base) < base + (ω : Ord) ^ (2 : Ord) := by
        rwa [Ordinal.add_sub_cancel_of_le hge]
      exact (add_lt_add_iff_left base).1 this
    have h2 : (ω : Ord) ^ (2 : Ord) = ω * ω := by
      rw [show (2 : Ord) = 1 + 1 by norm_num, opow_add, opow_one]
    rw [h2] at hsub
    have hdiv : (i - base) / ω < ω := (Ordinal.lt_mul_iff_div_lt omega0_pos.ne').1 hsub
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 hdiv
    refine ⟨k + 1, ?_⟩
    simp only [Lvl.toOrd]
    rw [← Ordinal.add_sub_cancel_of_le hge, add_assoc]
    apply (add_lt_add_iff_left base).2
    have hlt : i - base < ω * ((k + 1 : ℕ) : Ord) := by
      rw [Nat.cast_succ, mul_add_one]
      calc i - base = ω * ((i - base) / ω) + (i - base) % ω := (Ordinal.div_add_mod _ _).symm
        _ = ω * (k : Ord) + (i - base) % ω := by rw [hk]
        _ < ω * (k : Ord) + ω := (add_lt_add_iff_left _).2 (Ordinal.mod_lt _ omega0_pos.ne')
    exact hlt.trans (lt_add_of_pos_right _ (by exact_mod_cast Nat.succ_pos 0))

/-- **Domination (by plain structural induction on `VTm`).** -/
theorem dom (hR : presents (· ≤ 2) false rows) :
    ∀ (t : VTm) (u y : Ord), Cov rows t u y →
      ∀ β < val t, ∃ s z, β ≤ val s ∧ val s < val t ∧ z < y ∧ Cov rows s u z := by
  intro t
  induction t with
  | nil => intro u y _ β hβ; exact absurd hβ (not_lt.2 zero_le)
  | node l a r iha ihr =>
    cases l with
    | mk m k n =>
      match m, k, n with
      | 0, 0, 0 =>
        rintro u y ⟨z₁, ⟨x, hux, hCa, hx⟩, hCr⟩ β hβ
        have hwa : ω ^ val a ≤ val (.node (.mk 0 0 0) a r) := by
          simp [val, Lvl.toOrd_zero]
        rcases lt_add_cases (by simpa [val, Lvl.toOrd_zero] using hβ) with h | ⟨β', hβ', rfl⟩
        · rcases eq_or_ne (val a) 0 with h0 | h0
          · rw [h0, opow_zero] at h
            obtain rfl : β = 0 := Order.lt_one_iff.1 h
            refine ⟨.nil, u, le_rfl, ?_, hux.trans_le (hCa.le.trans hCr.le), le_rfl⟩
            exact (opow_pos _ omega0_pos).trans_le hwa
          · obtain ⟨γ, hγ, q, hq⟩ := (lt_omega0_opow h0).1 h
            obtain ⟨c, z, hγc, hca, hz, hCc⟩ := iha x z₁ hCa γ hγ
            obtain ⟨y', hy', hrep⟩ := rep_cofinal hR hx hz hCc q u hux
            refine ⟨rep c q, y', ?_, ?_, hy'.trans_le (hCa.le.trans hCr.le), hrep⟩
            · rw [val_rep]
              exact hq.le.trans (mul_le_mul' (opow_le_opow_right omega0_pos hγc) le_rfl)
            · rw [val_rep]
              exact (opow_mul_lt_opow (natCast_lt_omega0 q) hca).trans_le hwa
        · obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := ihr z₁ y hCr β' hβ'
          refine ⟨.node (.mk 0 0 0) a s, z, ?_, ?_, hz, z₁, ⟨x, hux, hCa, hx⟩, hCs⟩
          · simp only [val, Lvl.toOrd_zero, veblen_zero_apply]
            exact add_le_add_right hs1 _
          · simp only [val, Lvl.toOrd_zero, veblen_zero_apply]
            exact (add_lt_add_iff_left _).2 hs2
      | m, k, n + 1 =>
        rintro u y hCov β hβ
        have ⟨e, ⟨c, huc, ⟨d, hd, hCa⟩, h1ce⟩, hCr⟩ :
            ∃ e, (∃ c, u < c ∧ ((∃ d, PatBase rows (.mk m k (n + 1)) c d ∧ Cov rows a d e) ∧
              rows 1 c e)) ∧ Cov rows r e y := by
          cases m <;> cases k <;> exact hCov
        rcases lt_add_cases (by simpa [val] using hβ) with h | ⟨β', hβ', rfl⟩
        · obtain ⟨⟨b, hb, hbd⟩, h2cd⟩ := hd
          have ⟨s, z, hs1, hs2, hzy, hCs⟩ :=
            dom_succ_level hR (l' := .mk m k n) (l := .mk m k (n + 1)) (Lvl.toOrd_succ m k n)
              huc hb hbd h2cd hCa h1ce hCr.le
              (fun hC' h1' => Pat.of_patBase ⟨⟨b, hb, hbd⟩, h2cd⟩ hC' h1')
              (iha d e hCa) h
          exact ⟨s, z, hs1, hs2.trans_le le_self_add, hzy, hCs⟩
        · obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := ihr e y hCr β' hβ'
          refine ⟨.node (.mk m k (n + 1)) a s, z, add_le_add_right hs1 _,
            (add_lt_add_iff_left _).2 hs2, hz,
            cov_node_of_pat huc (Pat.of_patBase hd hCa h1ce) hCs⟩
      | m, k + 1, 0 =>
        rintro u y hCov β hβ
        have ⟨e, ⟨c, huc, ⟨d, hd, hCa⟩, h1ce⟩, hCr⟩ :
            ∃ e, (∃ c, u < c ∧ ((∃ d, PatBase rows (.mk m (k + 1) 0) c d ∧ Cov rows a d e) ∧
              rows 1 c e)) ∧ Cov rows r e y := by
          cases m <;> exact hCov
        rcases lt_add_cases (by simpa [val] using hβ) with h | ⟨β', hβ', rfl⟩
        · obtain ⟨b, hbd, hcb, h2cb, hstep⟩ := exists_patSucc_below_of_lim1 hR hd
          have ⟨s, z, hs1, hs2, hzy, hCs⟩ :=
            dom_limit_level hR (l := .mk m (k + 1) 0)
              (Lvl.toOrd_pos_of_ne_zero (by intro e; cases e))
              (f := fun n => .mk m k (n + 1))
              (lim1_seq_mono m k) (lim1_seq_lt m k) (lim1_seq_cof m k)
              huc hcb h2cb hbd.le hCa h1ce hCr.le
              (fun hC' h1' => Pat.of_patBase hd hC' h1')
              hstep (iha d e hCa) h
          exact ⟨s, z, hs1, hs2.trans_le le_self_add, hzy, hCs⟩
        · obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := ihr e y hCr β' hβ'
          refine ⟨.node (.mk m (k + 1) 0) a s, z, add_le_add_right hs1 _,
            (add_lt_add_iff_left _).2 hs2, hz,
            cov_node_of_pat huc (Pat.of_patBase hd hCa h1ce) hCs⟩
      | m + 1, 0, 0 =>
        rintro u y hCov β hβ
        have ⟨e, ⟨c, huc, ⟨d, hd, hCa⟩, h1ce⟩, hCr⟩ :
            ∃ e, (∃ c, u < c ∧ ((∃ d, PatBase rows (.mk (m + 1) 0 0) c d ∧ Cov rows a d e) ∧
              rows 1 c e)) ∧ Cov rows r e y := hCov
        rcases lt_add_cases (by simpa [val] using hβ) with h | ⟨β', hβ', rfl⟩
        · obtain ⟨b, hbd, hcd, h2cd, hstep⟩ := exists_patLim1_below_of_lim2 hR hd
          have ⟨s, z, hs1, hs2, hzy, hCs⟩ :=
            dom_limit_level hR (l := .mk (m + 1) 0 0)
              (Lvl.toOrd_pos_of_ne_zero (by intro e; cases e))
              (f := fun k => .mk m k 1)
              (lim2_seq_mono m) (lim2_seq_lt m) (lim2_seq_cof m)
              huc hcd h2cd le_rfl hCa h1ce hCr.le
              (fun hC' h1' => Pat.of_patBase hd hC' h1')
              (fun k => ⟨b, hbd, hstep k⟩) (iha d e hCa) h
          exact ⟨s, z, hs1, hs2.trans_le le_self_add, hzy, hCs⟩
        · obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := ihr e y hCr β' hβ'
          refine ⟨.node (.mk (m + 1) 0 0) a s, z, add_le_add_right hs1 _,
            (add_lt_add_iff_left _).2 hs2, hz,
            cov_node_of_pat huc (Pat.of_patBase hd hCa h1ce) hCs⟩

/-- `N`-point order-two `<₂`-chain code `0 <₂ 1 <₂ ... <₂ (N - 1)`. -/
@[irreducible] def chainCode (N : ℕ) : ℕ :=
  encodeMatrix 2 N (fun _ i j => decide (i ≤ j))

theorem chainCode_size (N : ℕ) : size (chainCode N) = N := by
  unfold chainCode; exact size_encodeMatrix _ _ _

theorem chainCode_first {N i j : ℕ} (hi : i < N) (hj : j < N) :
    rel (chainCode N) 1 i j ↔ i ≤ j := by
  unfold chainCode
  rw [rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem chainCode_second {N i j : ℕ} (hi : i < N) (hj : j < N) :
    rel (chainCode N) 2 i j ↔ i ≤ j := by
  unfold chainCode
  rw [rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem chainCode_pattern {N : ℕ} (hN : 0 < N) : pattern 2 (chainCode N) := by
  refine ⟨by rw [chainCode_size]; exact hN, ?_⟩
  intro r hr x hx y hy z hz
  rw [chainCode_size] at hx hy hz
  have hz0 (a b : ℕ) : rel (chainCode N) 0 a b ↔ a ≤ b := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, chainCode_first hx hx, chainCode_first hx hy,
      chainCode_first hy hz, chainCode_first hx hz, hz0]
    omega
  · simp only [show 1 + 1 = 2 from rfl, chainCode_second hx hx,
      chainCode_second hx hy, chainCode_second hy hz, chainCode_second hx hz,
      chainCode_first hx hy, chainCode_first hy hz]
    omega

/-- Canonical unmarked value `V(chainCode N)` of the `N`-point `<₂`-chain. -/
noncomputable def chainValue (N : ℕ) : Ord := canonicalValue 2 (chainCode N)

theorem chainValue_mem {N : ℕ} (hN : 0 < N) : chainValue N ∈ canonicalRange 2 :=
  ⟨chainCode N, chainCode_pattern hN, rfl⟩

noncomputable def chainCanon {N : ℕ} (hN : 0 < N) : canonicalRange 2 :=
  ⟨chainValue N, chainValue_mem hN⟩

theorem chainValue_spec (hR : presents (· ≤ 2) false rows) {N : ℕ} (hN : 0 < N) :
    valueIs rows 2 (chainCode N) (chainValue N) := by
  rw [chainValue, ← codeValue_eq_canonical hR (chainCode_pattern hN)]
  exact codeValue_valueIs hR (chainCode_pattern hN)

end LogicUnity.CrossRepo.RnChainVeblenCube
