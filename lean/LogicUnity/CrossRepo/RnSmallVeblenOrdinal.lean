import LogicUnity.CrossRepo.RnTernaryVeblen
import LogicUnity.CrossRepo.FiniteArityVeblen

/-!
# Unconditional Small Veblen Ordinal Lower Bound `smallVeblenOrdinal ≤ canonicalAnswer 2` in Pure `R₂`

Generalizes the pure-`R₂` (`presents (· ≤ 2) false rows`) Veblen domination-and-κ-index engine
to arbitrary finite arity `d : ℕ`:
- Proves uniform section decomposition (`sec_succ_eq`, `sec_limit_split`) for `Sec m g α`
  at every finite arity `m : ℕ` and normal positive base `g`.
- Proves generic `Σ₂` reflection (`ex_alt_reflect`, `Refl_of_chainStep`, `Refl_iter_of_rowTwo`)
  and arbitrary-arity `<₂`-chain amplification (`Step_iter_of_chain`).
- Builds a single inductive finitary Veblen term system `FTm` with uniform `PatCoords` / `Cov` /
  `dom` / `rank` / `rank_idx` across all finite arities at once.
- Proves unconditionally that for every `d : ℕ`, every `(d + 2)`-point `<₂`-chain `Chain rows d c b`
  satisfies `svoStep d ∣ c`, `svoStep d ≤ c`, and (below `coreBound`) `svoStep d ∣ idxBelow c`
  and `svoStep d ≤ idxBelow c`.
- Instantiates at `chainCode (d + 2)` for every `d : ℕ` to prove unconditionally:
  `svoStep d < chainValue (d + 2)`, `svoStep d ≤ valueIndex (chainCanon (d + 2)) < canonicalAnswer 2`,
  and `smallVeblenOrdinal ≤ canonicalAnswer 2 = unmarkedOrderType`.
-/

namespace LogicUnity.CrossRepo.RnSmallVeblenOrdinal

open Classical OriginalProblems.Patterns Ordinal Proofs.N61
open Order (IsNormal IsSuccLimit isNormal_iff)
open Alexander313.Carlson (coreBound)
open LogicUnity.Lanes.AstraA (diagonal)
open LogicUnity.Lanes.AstraA6 (rangeHierarchy rangeHierarchy_zero rangeHierarchy_succ
  rangeHierarchy_limit rangeHierarchy_stages rangeHierarchy_diag_normal
  higherDerivative higherDerivative_step finiteVeblen_eq_rangeHierarchy
  smallVeblenOrdinal)
open LogicUnity.CrossRepo.FiniteArityVeblen (Sec V sec_props sec_zero base_fixes
  V_props V_normal V_pos V_zeros V_cons V_nil svoStep svo_eq_iSup one_lt_svoStep svoStep_mono)
open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.le Ex.comp Ex.guard Ex.reflect Ex.lift
  ren ren_eval ren_scope eval_congr
  rowOne_of_rowTwo opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt lt_add_cases)
open LogicUnity.CrossRepo.RnChainVeblenCube (ex_congr
  ex_reflect_param_above param_reflect_ex chainCode chainCode_size chainCode_first
  chainCode_second chainCode_pattern chainValue chainValue_mem chainCanon chainValue_spec
  rowTwo_trans)
open LogicUnity.CrossRepo.RnTernaryVeblen (F F_normal F_pos
  isSuccLimit_of_opow_eq omega0_mul_lt_of_opow_eq deriv_split veblenWith_succ_split
  veblenWith_limit_split iterate_veblenWith_lt iterate_deriv_lt
  lt_omega0_mul_split isSuccLimit_of_rowTwo_left isSuccLimit_of_rowTwo_right
  P P.lt P.rowTwo P.rowOne P.ex PatSucc PatSucc.lt PatSucc.ex)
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

/-! ### 1. Uniform arbitrary-arity Veblen section lemmas -/

theorem sec_normal (m : ℕ) {g : Ord → Ord} (hn : IsNormal g) (hp : 0 < g 0) (α : Ord) :
    IsNormal (Sec m g α) :=
  (sec_props m hn hp α).1

theorem sec_pos (m : ℕ) {g : Ord → Ord} (hn : IsNormal g) (hp : 0 < g 0) (α : Ord) :
    0 < Sec m g α 0 :=
  (sec_props m hn hp α).2.1

theorem sec_eq_rangeHierarchy (k : ℕ) {g : Ord → Ord} (hn : IsNormal g) (hp : 0 < g 0) (α : Ord) :
    Sec (k + 1) g α = rangeHierarchy (higherDerivative k) g α :=
  finiteVeblen_eq_rangeHierarchy k hn hp α

theorem higherDerivative_eq_deriv_sec (m : ℕ) {g : Ord → Ord} (hn : IsNormal g) (hp : 0 < g 0) :
    higherDerivative m g = deriv (fun a => Sec m g a 0) := by
  cases m with
  | zero => rfl
  | succ k =>
    unfold higherDerivative
    congr 1
    funext a
    exact congrFun (sec_eq_rangeHierarchy k hn hp a).symm 0

theorem sec_succ_eq (m : ℕ) {g : Ord → Ord} (hn : IsNormal g) (hp : 0 < g 0) (α : Ord) :
    Sec (m + 1) g (α + 1) = deriv (fun ξ => Sec m (Sec (m + 1) g α) ξ 0) := by
  rw [sec_eq_rangeHierarchy m hn hp, rangeHierarchy_succ, ← sec_eq_rangeHierarchy m hn hp]
  exact higherDerivative_eq_deriv_sec m (sec_normal (m + 1) hn hp α) (sec_pos (m + 1) hn hp α)

theorem sec_fix_of_lt (m : ℕ) {g : Ord → Ord} (hn : IsNormal g) (hp : 0 < g 0)
    {α β : Ord} (h : α < β) (x : Ord) :
    Sec m g α (Sec m g β x) = Sec m g β x := by
  cases m with
  | zero => exact veblenWith_veblenWith_of_lt hn h x
  | succ k =>
    have hstages := rangeHierarchy_stages (higherDerivative_step k) hn hp
    have := (hstages β).2.2 α h x
    simpa [sec_eq_rangeHierarchy k hn hp] using this

theorem sec_le_of_le (m : ℕ) {g : Ord → Ord} (hn : IsNormal g) (hp : 0 < g 0)
    {α β : Ord} (h : α ≤ β) (x : Ord) :
    Sec m g α x ≤ Sec m g β x := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · rw [← sec_fix_of_lt m hn hp hlt x]
    exact (sec_normal m hn hp α).monotone (sec_normal m hn hp β).strictMono.le_apply

theorem sec_diag_normal (m : ℕ) {g : Ord → Ord} (hn : IsNormal g) (hp : 0 < g 0) :
    IsNormal (fun α => Sec m g α 0) := by
  cases m with
  | zero => exact isNormal_veblenWith_zero hn hp
  | succ k =>
    have e : (fun α => Sec (k + 1) g α 0) = (fun α => rangeHierarchy (higherDerivative k) g α 0) := by
      funext α; exact congrFun (sec_eq_rangeHierarchy k hn hp α) 0
    rw [e]
    exact rangeHierarchy_diag_normal (higherDerivative_step k) hn hp

private theorem rangeHierarchy_limit_deriv {S : (Ord → Ord) → Ord → Ord} {f : Ord → Ord}
    {l : Ord} (hl : IsSuccLimit l)
    (hnorm_l : IsNormal (rangeHierarchy S f l))
    (hnorm : ∀ j < l, IsNormal (rangeHierarchy S f j))
    (hstep : ∀ j < l, ∀ x, rangeHierarchy S f j (rangeHierarchy S f (j + 1) x) =
      rangeHierarchy S f (j + 1) x) :
    rangeHierarchy S f l = derivFamily (fun j : Set.Iio l => rangeHierarchy S f j.1) := by
  let stages : Set.Iio l → Ord → Ord := fun j => rangeHierarchy S f j.1
  have hn : ∀ j : Set.Iio l, IsNormal (stages j) := fun j => hnorm j.1 j.2
  apply (hnorm_l.strictMono.range_inj (isNormal_derivFamily stages).strictMono).mp
  ext z
  rw [mem_range_derivFamily hn, rangeHierarchy_limit _ _ hl]
  have hub : ¬ BddAbove {z : Ord | ∀ j < l, z ∈ Set.range (rangeHierarchy S f j)} := by
    intro hbdd
    apply (isNormal_derivFamily stages).strictMono.not_bddAbove_range_of_wellFoundedLT
    apply hbdd.mono
    rintro _ ⟨x, rfl⟩ j hj
    exact Set.mem_range.mpr ⟨derivFamily stages x,
      derivFamily_fp (i := (⟨j, hj⟩ : Set.Iio l)) (hn ⟨j, hj⟩) x⟩
  rw [range_enumOrd hub]
  constructor
  · intro hz j
    obtain ⟨x, rfl⟩ := hz _ (hl.add_one_lt j.2)
    exact hstep _ j.2 x
  · intro hz j hj
    exact ⟨z, hz ⟨j, hj⟩⟩

private theorem list_Iio_limit_bound {lam : Ord} (hlam : IsSuccLimit lam)
    (l : List (Set.Iio lam)) : ∃ ξ < lam, ∀ i ∈ l, i.1 < ξ := by
  induction l with
  | nil => exact ⟨0, hlam.bot_lt, fun _ h => absurd h List.not_mem_nil⟩
  | cons a tl ih =>
    obtain ⟨ξ, hξ, htl⟩ := ih
    refine ⟨max a.1 ξ + 1, hlam.add_one_lt (max_lt a.2 hξ), fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with hia | hi
    · rw [hia]; exact (le_max_left a.1 ξ).trans_lt (lt_add_one _)
    · exact (htl i hi).trans ((le_max_right a.1 ξ).trans_lt (lt_add_one _))

private theorem list_foldr_sec_le (m : ℕ) {g : Ord → Ord} (hn : IsNormal g) (hp : 0 < g 0)
    {lam : Ord} {l : List (Set.Iio lam)} {ξ : Ord}
    (hbound : ∀ i ∈ l, i.1 < ξ) {a : Ord} (ha : a ≤ Sec m g ξ a) :
    l.foldr (fun i x => Sec m g i.1 x) a ≤ Sec m g ξ a := by
  induction l with
  | nil => exact ha
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    have hhd : hd.1 < ξ := hbound hd (List.mem_cons_self ..)
    have htl := ih (fun i hi => hbound i (List.mem_cons_of_mem hd hi))
    exact ((sec_normal m hn hp hd.1).monotone htl).trans_eq (sec_fix_of_lt m hn hp hhd a)

/-- Uniform fundamental decomposition below `Sec m g lam β` for any `m : ℕ`, normal positive `g`,
and limit ordinal `lam`. -/
theorem sec_limit_split (m : ℕ) {g : Ord → Ord} (hn : IsNormal g) (hp : 0 < g 0)
    {lam : Ord} (hlam : IsSuccLimit lam) (β γ : Ord) (h : γ < Sec m g lam β) :
    (∃ ξ < lam, γ < Sec m g ξ 0) ∨
    (∃ ν < β, ∃ ξ < lam, γ < Sec m g ξ (Sec m g lam ν + 1)) := by
  cases m with
  | zero => exact veblenWith_limit_split hn hlam β γ h
  | succ k =>
    have hstages := rangeHierarchy_stages (higherDerivative_step k) hn hp
    have heq : Sec (k + 1) g lam = derivFamily (fun i : Set.Iio lam => Sec (k + 1) g i.1) := by
      rw [sec_eq_rangeHierarchy k hn hp, rangeHierarchy_limit_deriv hlam (hstages lam).1
        (fun j _ => (hstages j).1)
        (fun j _ x => (hstages (j + 1)).2.2 j (lt_add_one j) x)]
      congr 1; funext i; exact (sec_eq_rangeHierarchy k hn hp i.1).symm
    rw [heq] at h
    rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨ν, rfl⟩ | hblim
    · left
      rw [derivFamily_zero] at h
      obtain ⟨l, hl⟩ := lt_nfpFamily_iff.1 h
      obtain ⟨ξ, hξ, hbound⟩ := list_Iio_limit_bound hlam l
      have hle := list_foldr_sec_le (k + 1) hn hp hbound (a := 0)
        (sec_normal (k + 1) hn hp ξ).strictMono.le_apply
      exact ⟨ξ, hξ, hl.trans_le hle⟩
    · right
      rw [Order.succ_eq_add_one, derivFamily_add_one] at h
      obtain ⟨l, hl⟩ := lt_nfpFamily_iff.1 h
      obtain ⟨ξ, hξ, hbound⟩ := list_Iio_limit_bound hlam l
      let a := derivFamily (fun i : Set.Iio lam => Sec (k + 1) g i.1) ν + 1
      have hle := list_foldr_sec_le (k + 1) hn hp hbound (a := a)
        (sec_normal (k + 1) hn hp ξ).strictMono.le_apply
      exact ⟨ν, lt_add_one ν, ξ, hξ, by simpa [a, heq] using hl.trans_le hle⟩
    · rw [derivFamily_limit _ hblim] at h
      haveI : Small.{0} { a : Ordinal.{0} // a < β } := small_Iio β
      obtain ⟨⟨ν, hν⟩, hγ⟩ := Ordinal.lt_iSup_iff.1 h
      right
      refine ⟨ν, hν, 0, hlam.bot_lt, ?_⟩
      rw [← heq] at hγ
      exact (hγ.trans (lt_add_one _)).trans_le (sec_normal (k + 1) hn hp 0).strictMono.le_apply

theorem svoStep_eq_sec (d : ℕ) : svoStep d = Sec d F 1 0 := by
  unfold svoStep
  have s := sec_props d F_normal F_pos 1
  rw [V_cons, List.length_replicate, V_zeros s.1 s.2.1]

theorem svoStep_succ_eq_deriv (d : ℕ) :
    svoStep (d + 1) = deriv (fun α => Sec d F α 0) 0 := by
  rw [svoStep_eq_sec, show (1 : Ord) = 0 + 1 by simp, sec_succ_eq d F_normal F_pos 0,
    sec_zero (d + 1) F_normal F_pos]

theorem svoStep_succ_eq_iSup (d : ℕ) :
    svoStep (d + 1) = ⨆ n : ℕ, (fun α => Sec d F α 0)^[n] 0 := by
  rw [svoStep_succ_eq_deriv, deriv_zero_right]
  exact le_antisymm (nfp_le fun n => le_ciSup bddAbove_of_small n)
    (ciSup_le fun n => le_of_forall_lt fun x hx => lt_nfp_iff.2 ⟨n, hx⟩)

theorem omega0_opow_svoStep (d : ℕ) : (ω : Ord) ^ svoStep d = svoStep d :=
  base_fixes F_normal F_pos zero_lt_one (List.replicate d 0) 0

theorem V_base_fixes_of_exists_pos :
    ∀ {g : Ord → Ord}, IsNormal g → 0 < g 0 →
      ∀ (l : List Ord), (∃ a ∈ l, 0 < a) → ∀ x, g (V g l x) = V g l x
  | _, _, _, [], ⟨_, h, _⟩, _ => absurd h List.not_mem_nil
  | g, hn, hp, a :: l, ⟨c, hc, hpos⟩, x => by
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [V_cons, sec_zero l.length hn hp]
      rcases List.mem_cons.mp hc with rfl | hcl
      · exact (lt_irrefl _ hpos).elim
      · exact V_base_fixes_of_exists_pos hn hp l ⟨c, hcl, hpos⟩ x
    · exact base_fixes hn hp (pos_iff_ne_zero.2 ha0) l x

/-- Base normal function obtained by peeling off a coordinate prefix `l₁` when `k`
remaining coordinates follow. -/
noncomputable def baseOf (g : Ord → Ord) : List Ord → ℕ → Ord → Ord
  | [], _ => g
  | a :: l, k => baseOf (Sec (l.length + k) g a) l k

theorem baseOf_props {g : Ord → Ord} (hn : IsNormal g) (hp : 0 < g 0) :
    ∀ (l : List Ord) (k : ℕ), IsNormal (baseOf g l k) ∧ 0 < baseOf g l k 0
  | [], _ => ⟨hn, hp⟩
  | a :: l, k =>
    baseOf_props (sec_normal (l.length + k) hn hp a) (sec_pos (l.length + k) hn hp a) l k

theorem baseOf_normal {g : Ord → Ord} (hn : IsNormal g) (hp : 0 < g 0) (l : List Ord) (k : ℕ) :
    IsNormal (baseOf g l k) := (baseOf_props hn hp l k).1

theorem baseOf_pos {g : Ord → Ord} (hn : IsNormal g) (hp : 0 < g 0) (l : List Ord) (k : ℕ) :
    0 < baseOf g l k 0 := (baseOf_props hn hp l k).2

theorem V_append_eq (g : Ord → Ord) :
    ∀ (l₁ l₂ : List Ord), V g (l₁ ++ l₂) = V (baseOf g l₁ l₂.length) l₂
  | [], _ => rfl
  | a :: l, l₂ => by
    rw [List.cons_append, V_cons, List.length_append, V_append_eq, baseOf]

theorem V_prefix_single_zeros {g : Ord → Ord} (hn : IsNormal g) (hp : 0 < g 0)
    (l₁ : List Ord) (a : Ord) (m : ℕ) :
    V g (l₁ ++ a :: List.replicate m 0) = Sec m (baseOf g l₁ (m + 1)) a := by
  rw [V_append_eq]
  simp only [List.length_cons, List.length_replicate, V_cons]
  have hbn := baseOf_normal hn hp l₁ (m + 1)
  have hbp := baseOf_pos hn hp l₁ (m + 1)
  exact V_zeros (sec_normal m hbn hbp a) (sec_pos m hbn hbp a) m

theorem baseOf_append_single (g : Ord → Ord) (l₁ : List Ord) (a : Ord) (k : ℕ) :
    baseOf g (l₁ ++ [a]) k = Sec k (baseOf g l₁ (k + 1)) a := by
  induction l₁ generalizing g with
  | nil => simp [baseOf]
  | cons x xs ih =>
    simp only [List.cons_append, baseOf, List.length_append, List.length_singleton]
    rw [Nat.add_assoc, Nat.add_comm 1 k]
    exact ih (Sec (xs.length + (k + 1)) g x)

/-! ### 2. Generic `Ex` reflection, `Refl`, `ChainStepN`, `Chain`, and `Step` -/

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

/-- Generic alternating-chain `Σ₂`-reflection for any `Ex` relation `Q`. -/
theorem ex_alt_reflect (hR : presents (· ≤ 2) false rows) {Q : Ord → Ord → Prop}
    (hQ : Ex rows Q) (hQle : ∀ {x y}, Q x y → x ≤ y)
    {c b d u : Ord} (hQcb : Q c b) (hbd : b < d) (h1bd : rows 1 b d)
    (h2cd : rows 2 c d) (hu : u < c) :
    ∃ α β, u < α ∧ α ≤ β ∧ β < c ∧ Q α β ∧ rows 1 β c := by
  have hcb : c ≤ b := hQle hQcb
  have h2 : (· ≤ 2) (2 : ℕ) := by decide
  obtain ⟨n, p, hps, hQiff⟩ := hQ
  obtain ⟨vw, hvw_le, hvw_n, hvw_u, hvw_p⟩ := (hQiff c b).1 hQcb
  let f : ℕ → ℕ := fun i => i + 1
  let mat : Matrix :=
    .conj (leRange 1 (n + 1) n)
      (.conj (.neg (.le (n + 2) (n + 3)))
        (.conj (ren f p)
          (.neg (.conj (.le (n + 1) 0) (.neg (.row 1 (n + 1) 0))))))
  have hscope : mat.inScope ([n + 2, 1].sum + 1) := by
    have hsum : [n + 2, 1].sum + 1 = n + 4 := by simp
    rw [hsum]
    refine ⟨leRange_scope 1 (n + 1) (n + 4) (by omega) n (by omega),
      ⟨⟨by omega, by omega⟩,
        ⟨ren_scope (m := n + 2) (n := n + 4) (f := f) (fun i hi => by simp [f]; omega) p hps,
          ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩⟩⟩
  let v0 : ℕ → Ord := fun _ => u
  have hv0 : ∀ i < 1, v0 i < c := fun _ _ => hu
  have hsat_d : sigma rows (· ≤ 2) false d mat [n + 2, 1] v0 := by
    simp only [sigma]
    let witness : Fin (n + 2) → Ord := fun i =>
      if i.val < n then vw i.val else if i.val = n then b else c
    refine ⟨witness, ?_, ?_⟩
    · intro i
      dsimp [witness]
      by_cases h1 : i.val < n
      · rw [if_pos h1]; exact (hvw_le i.val h1).trans_lt hbd
      · rw [if_neg h1]
        by_cases h2' : i.val = n
        · rw [if_pos h2']; exact hbd
        · rw [if_neg h2']; exact hcb.trans_lt hbd
    · rintro ⟨w, hw, hnot⟩
      apply hnot
      let env : ℕ → Ord := fun i =>
        if h0 : i < 1 then w ⟨i, h0⟩
        else if h1 : i - 1 < n + 2 then witness ⟨i - 1, h1⟩
        else v0 (i - 1 - (n + 2))
      change mat.eval rows (· ≤ 2) false env
      simp only [mat, Matrix.eval, leRange_eval, not_and, not_le]
      have h_b : env (n + 1) = b := by simp [env, witness]
      have h_c : env (n + 2) = c := by simp [env, witness]
      have h_u : env (n + 3) = u := by simp [env, v0]
      have h_z : env 0 = w 0 := by simp [env]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi
        have hi2 : i < n + 2 := by omega
        have h_i : env (1 + i) = vw i := by simp [env, witness, hi, hi2]
        rw [h_i, h_b]; exact hvw_le i hi
      · rw [h_c, h_u]; exact hu
      · rw [ren_eval]
        refine (eval_congr (m := n + 2) (v := vw) ?_ p hps).1 hvw_p
        intro i hi
        by_cases hin : i < n
        · have hi2 : i < n + 2 := by omega
          simp [f, env, witness, hin, hi2]
        · by_cases hieq : i = n
          · subst hieq; simp [f, env, witness, hvw_n]
          · have h1eq : i = n + 1 := by omega
            subst h1eq; simp [f, env, witness, hvw_u]
      · rw [h_b, h_z]
        intro hbw hbad
        exact hbad (by decide) (rowOne_between hR (by decide) hbw (hw 0).le h1bd)
  have hsat_c : sigma rows (· ≤ 2) false c mat [n + 2, 1] v0 :=
    (((hR.2 2 (by decide) h2 c d).mp h2cd).2 [n + 2, 1] (by simp) 1 mat hscope v0 hv0).mpr hsat_d
  simp only [sigma] at hsat_c
  obtain ⟨a, ha, hall⟩ := hsat_c
  let α : Ord := a ⟨n + 1, by omega⟩
  let β : Ord := a ⟨n, by omega⟩
  have hβc : β < c := ha ⟨n, by omega⟩
  have hstep : ∀ z < c,
      (∀ (i : ℕ) (hi : i < n), a ⟨i, by omega⟩ ≤ β) ∧ u < α ∧
      p.eval rows (· ≤ 2) false (fun i =>
        if hi : i < n then a ⟨i, by omega⟩ else if i = n then β else α) ∧
      (β ≤ z → rows 1 β z) := by
    intro z hz
    by_contra hbad
    apply hall
    refine ⟨fun _ => z, fun _ => hz, ?_⟩
    let env : ℕ → Ord := fun i =>
      if h0 : i < 1 then (fun _ : Fin 1 => z) ⟨i, h0⟩
      else if h1 : i - 1 < n + 2 then a ⟨i - 1, h1⟩
      else v0 (i - 1 - (n + 2))
    change ¬ mat.eval rows (· ≤ 2) false env
    intro heval
    apply hbad
    simp only [mat, Matrix.eval, leRange_eval, not_and, not_le] at heval
    obtain ⟨hale, huα, hpeval, hrow⟩ := heval
    have h_β : env (n + 1) = β := by simp [env, β]
    have h_α : env (n + 2) = α := by simp [env, α]
    have h_u : env (n + 3) = u := by simp [env, v0]
    have h_z : env 0 = z := by simp [env]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      have h1 := hale i hi
      have hi2 : i < n + 2 := by omega
      have h_i : env (1 + i) = a ⟨i, hi2⟩ := by simp [env, hi2]
      rw [h_i, h_β] at h1; exact h1
    · rw [h_α, h_u] at huα; exact huα
    · rw [ren_eval] at hpeval
      refine (eval_congr (m := n + 2) ?_ p hps).1 hpeval
      intro i hi
      by_cases hin : i < n
      · have hi2 : i < n + 2 := by omega
        simp [f, env, hin, hi2]
      · by_cases hieq : i = n
        · subst hieq; simp [f, env, β]
        · have h1eq : i = n + 1 := by omega
          subst h1eq; simp [f, env, α]
    · intro hβz
      rw [h_β, h_z] at hrow
      by_contra hno
      exact hrow hβz (fun _ => hno)
  have h0 := hstep β hβc
  have hQαβ : Q α β := by
    rw [hQiff]
    let vw' : ℕ → Ord := fun i =>
      if hi : i < n then a ⟨i, by omega⟩ else if i = n then β else α
    refine ⟨vw', ?_, ?_, ?_, ?_⟩
    · intro i hi; simp [vw', hi]; exact h0.1 i hi
    · simp [vw']
    · simp [vw']
    · exact h0.2.2.1
  have h1βc : rows 1 β c := by
    refine closed hR β c hβc.le fun γ hγ => ?_
    have hlim := isSuccLimit_of_rowTwo_left hR (hcb.trans_lt hbd) h2cd
    let z := max β (Order.succ γ)
    have hzc : z < c := max_lt hβc (hlim.succ_lt hγ)
    exact ⟨z, (le_max_right _ _).trans_lt' (Order.lt_succ γ), hzc,
      (hstep z hzc).2.2.2 (le_max_left _ _)⟩
  exact ⟨α, β, h0.2.1, hQle hQαβ, hβc, hQαβ, h1βc⟩

/-- Fixed-source `Σ₂`-reflection of `∃ γ < b, R c γ ∧ rows 1 γ b`:
if `c < b < d`, `rows 2 b d`, and `∃ γ < d, R c γ ∧ rows 1 γ d`, then
`∃ γ' < b, R c γ' ∧ rows 1 γ' b`. -/
theorem ex_refl_fixed_source (hR : presents (· ≤ 2) false rows) {R : Ord → Ord → Prop}
    (hR_ex : Ex rows R)
    {c b d γ : Ord} (hcb : c < b) (hbd : b < d) (h2bd : rows 2 b d)
    (hγd : γ < d) (hRcγ : R c γ) (h1γd : rows 1 γ d) :
    ∃ γ' < b, R c γ' ∧ rows 1 γ' b := by
  have h2 : (· ≤ 2) 2 := by decide
  obtain ⟨n, p, hps, hRiff⟩ := hR_ex
  obtain ⟨vw, hvw_le, hvw_n, hvw_u, hvw_p⟩ := (hRiff c γ).1 hRcγ
  -- Variables in `env` (for `[n + 1, 1]` with 1 parameter `v0 0 = c`):
  -- 0 = z (universal < b/d)
  -- 1 .. n = witness 0 .. n-1 (vw 0 .. n-1)
  -- n + 1 = witness n (γ)
  -- n + 2 = v0 0 (c)
  let f : ℕ → ℕ := fun i => i + 1
  let mat : Matrix :=
    .conj (leRange 1 (n + 1) n)
      (.conj (ren f p)
        (.neg (.conj (.le (n + 1) 0) (.neg (.row 1 (n + 1) 0)))))
  have hscope : mat.inScope ([n + 1, 1].sum + 1) := by
    have hsum : [n + 1, 1].sum + 1 = n + 3 := by simp
    rw [hsum]
    refine ⟨leRange_scope 1 (n + 1) (n + 3) (by omega) n (by omega),
      ⟨ren_scope (m := n + 2) (n := n + 3) (f := f) (fun i hi => by simp [f]; omega) p hps,
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩⟩
  let v0 : ℕ → Ord := fun _ => c
  have hv0 : ∀ i < 1, v0 i < b := fun _ _ => hcb
  have hsat_d : sigma rows (· ≤ 2) false d mat [n + 1, 1] v0 := by
    simp only [sigma]
    let witness : Fin (n + 1) → Ord := fun i =>
      if i.val < n then vw i.val else γ
    refine ⟨witness, ?_, ?_⟩
    · intro i
      dsimp [witness]
      by_cases h1 : i.val < n
      · rw [if_pos h1]; exact (hvw_le i.val h1).trans_lt hγd
      · rw [if_neg h1]; exact hγd
    · rintro ⟨w, hw, hnot⟩
      apply hnot
      let env : ℕ → Ord := fun i =>
        if h0 : i < 1 then w ⟨i, h0⟩
        else if h1 : i - 1 < n + 1 then witness ⟨i - 1, h1⟩
        else v0 (i - 1 - (n + 1))
      change mat.eval rows (· ≤ 2) false env
      simp only [mat, Matrix.eval, leRange_eval, not_and]
      have h_γ : env (n + 1) = γ := by simp [env, witness]
      have h_c : env (n + 2) = c := by simp [env, v0]
      have h_z : env 0 = w 0 := by simp [env]
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        have hi2 : 1 + i ≤ n + 1 := by omega
        have h_i : env (1 + i) = vw i := by simp [env, witness, hi, hi2]
        rw [h_i, h_γ]; exact hvw_le i hi
      · rw [ren_eval]
        refine (eval_congr (m := n + 2) (v := vw) ?_ p hps).1 hvw_p
        intro i hi
        by_cases hin : i < n
        · have hi2 : i ≤ n := by omega
          simp [f, env, witness, hin, hi2]
        · by_cases hieq : i = n
          · subst hieq; simp [f, env, witness, hvw_n]
          · have h1eq : i = n + 1 := by omega
            subst h1eq; simp [f, env, v0, hvw_u]
      · rw [h_γ, h_z]
        intro hγw hbad
        exact hbad (by decide) (rowOne_between hR (by decide) hγw (hw 0).le h1γd)
  have hsat_b : sigma rows (· ≤ 2) false b mat [n + 1, 1] v0 :=
    (((hR.2 2 (by decide) h2 b d).mp h2bd).2 [n + 1, 1] (by simp) 1 mat hscope v0 hv0).mpr hsat_d
  simp only [sigma] at hsat_b
  obtain ⟨a, ha, hall⟩ := hsat_b
  let γ' : Ord := a ⟨n, by omega⟩
  have hγ'b : γ' < b := ha ⟨n, by omega⟩
  have hstep : ∀ z < b,
      (∀ (i : ℕ) (hi : i < n), a ⟨i, by omega⟩ ≤ γ') ∧
      p.eval rows (· ≤ 2) false (fun i =>
        if hi : i < n then a ⟨i, by omega⟩ else if i = n then γ' else c) ∧
      (γ' ≤ z → rows 1 γ' z) := by
    intro z hz
    by_contra hbad
    apply hall
    refine ⟨fun _ => z, fun _ => hz, ?_⟩
    let env : ℕ → Ord := fun i =>
      if h0 : i < 1 then (fun _ : Fin 1 => z) ⟨i, h0⟩
      else if h1 : i - 1 < n + 1 then a ⟨i - 1, h1⟩
      else v0 (i - 1 - (n + 1))
    change ¬ mat.eval rows (· ≤ 2) false env
    intro heval
    apply hbad
    simp only [mat, Matrix.eval, leRange_eval, not_and] at heval
    obtain ⟨hale, hpeval, hrow⟩ := heval
    have h_γ' : env (n + 1) = γ' := by simp [env, γ']
    have h_c : env (n + 2) = c := by simp [env, v0]
    have h_z : env 0 = z := by simp [env]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have h1 := hale i hi
      have hi2 : 1 + i ≤ n + 1 := by omega
      have h_i : env (1 + i) = a ⟨i, by omega⟩ := by simp [env, hi2]
      rw [h_i, h_γ'] at h1; exact h1
    · rw [ren_eval] at hpeval
      refine (eval_congr (m := n + 2) ?_ p hps).1 hpeval
      intro i hi
      by_cases hin : i < n
      · have hi2 : i ≤ n := by omega
        simp [f, env, hin, hi2]
      · by_cases hieq : i = n
        · subst hieq; simp [f, env, γ']
        · have h1eq : i = n + 1 := by omega
          subst h1eq; simp [f, env, v0]
    · intro hγ'z
      rw [h_γ', h_z] at hrow
      by_contra hno
      exact hrow hγ'z (fun _ => hno)
  have h0 := hstep γ' hγ'b
  have hRcγ' : R c γ' := by
    rw [hRiff]
    let vw' : ℕ → Ord := fun i =>
      if hi : i < n then a ⟨i, by omega⟩ else if i = n then γ' else c
    refine ⟨vw', ?_, ?_, ?_, ?_⟩
    · intro i hi; simp [vw', hi]; exact h0.1 i hi
    · simp [vw']
    · simp [vw']
    · exact h0.2.1
  have h1γ'b : rows 1 γ' b := by
    refine closed hR γ' b hγ'b.le fun δ hδ => ?_
    have hlim := isSuccLimit_of_rowTwo_left hR hbd h2bd
    let z := max γ' (Order.succ δ)
    have hzb : z < b := max_lt hγ'b (hlim.succ_lt hδ)
    exact ⟨z, (le_max_right _ _).trans_lt' (Order.lt_succ δ), hzb,
      (hstep z hzb).2.2 (le_max_left _ _)⟩
  exact ⟨γ', hγ'b, hRcγ', h1γ'b⟩

/-- One step of `Σ₂` reflection with a `<₁`-bridge. -/
def Refl (rows : Rows) (Q : Ord → Ord → Prop) (c d : Ord) : Prop :=
  (∃ b, Q c b ∧ b < d ∧ rows 1 b d) ∧ rows 2 c d

theorem Refl.lt {Q : Ord → Ord → Prop} (hQlt : ∀ {x y}, Q x y → x < y)
    {c d : Ord} (h : Refl rows Q c d) : c < d :=
  let ⟨⟨_, hQ, hbd, _⟩, _⟩ := h; (hQlt hQ).trans hbd

theorem Refl.rowTwo {Q : Ord → Ord → Prop} {c d : Ord} (h : Refl rows Q c d) : rows 2 c d :=
  h.2

theorem Refl.ex {Q : Ord → Ord → Prop} (hQ : Ex rows Q) :
    Ex rows (Refl rows Q) :=
  (hQ.comp (Ex.lt.guard (k := 1) (by decide)) (fun _ _ h => h.1.le)).guard (k := 2) (by decide)

theorem Refl.alt_reflect (hR : presents (· ≤ 2) false rows) {Q : Ord → Ord → Prop}
    (hQ : Ex rows Q) (hQlt : ∀ {x y}, Q x y → x < y)
    {c d u : Ord} (h : Refl rows Q c d) (hu : u < c) :
    ∃ α β, u < α ∧ α < β ∧ β < c ∧ Q α β ∧ rows 1 β c := by
  obtain ⟨⟨b, hQcb, hbd, h1bd⟩, h2cd⟩ := h
  obtain ⟨α, β, huα, _, hβc, hQαβ, h1βc⟩ :=
    ex_alt_reflect hR hQ (fun hx => (hQlt hx).le) hQcb hbd h1bd h2cd hu
  exact ⟨α, β, huα, hQlt hQαβ, hβc, hQαβ, h1βc⟩

theorem Refl_iter_lt {Q : Ord → Ord → Prop} (hQlt : ∀ {x y}, Q x y → x < y) :
    ∀ (j : ℕ) {c d : Ord}, (Refl rows)^[j] Q c d → c < d
  | 0, _, _, h => hQlt h
  | j + 1, c, d, h => by
    rw [Function.iterate_succ_apply'] at h
    exact Refl.lt (Refl_iter_lt hQlt j) h

theorem Refl_iter_ex {Q : Ord → Ord → Prop} (hQ : Ex rows Q) :
    ∀ j : ℕ, Ex rows ((Refl rows)^[j] Q)
  | 0 => hQ
  | j + 1 => by
    have hfun : (Refl rows)^[j + 1] Q = Refl rows ((Refl rows)^[j] Q) :=
      Function.iterate_succ_apply' (Refl rows) j Q
    rw [hfun]
    exact Refl.ex (Refl_iter_ex hQ j)

theorem Refl_iter_rowTwo {Q : Ord → Ord → Prop} (hQr : ∀ {x y}, Q x y → rows 2 x y) :
    ∀ (j : ℕ) {c d : Ord}, (Refl rows)^[j] Q c d → rows 2 c d
  | 0, _, _, h => hQr h
  | j + 1, c, d, h => by
    rw [Function.iterate_succ_apply'] at h
    exact h.2

/-- Generic `<₂`-tower amplification: `Q c b`, `rows 2 c b`, `b < d`, `rows 2 b d`
imply `(Refl rows)^[j] Q c b` for every `j : ℕ`. -/
theorem Refl_iter_of_rowTwo (hR : presents (· ≤ 2) false rows) {Q : Ord → Ord → Prop}
    (hQ : Ex rows Q) (hQlt : ∀ {x y}, Q x y → x < y)
    {c b d : Ord} (hQcb : Q c b) (h2cb : rows 2 c b) (hbd : b < d) (h2bd : rows 2 b d) :
    ∀ j : ℕ, (Refl rows)^[j] Q c b
  | 0 => hQcb
  | j + 1 => by
    have hprev : (Refl rows)^[j] Q c b := Refl_iter_of_rowTwo hR hQ hQlt hQcb h2cb hbd h2bd j
    have hprev_ex : Ex rows ((Refl rows)^[j] Q) := Refl_iter_ex hQ j
    have hprev_lt : ∀ {x y}, (Refl rows)^[j] Q x y → x < y := Refl_iter_lt hQlt j
    have hcb : c < b := hprev_lt hprev
    have h1bd : rows 1 b d := rowOne_of_rowTwo hR h2bd
    obtain ⟨b', hb'b, hprev', h1b'b⟩ :=
      ex_refl_fixed_source hR hprev_ex hcb hbd h2bd hbd hprev h1bd
    rw [Function.iterate_succ_apply']
    exact ⟨⟨b', hprev', hb'b, h1b'b⟩, h2cb⟩

/-- One `<₂`-extension step on an `Ex` relation `Q`. -/
def ChainStep (rows : Rows) (Q : Ord → Ord → Prop) (c d : Ord) : Prop :=
  ∃ b, Q c b ∧ b < d ∧ rows 2 b d

theorem ChainStep.lt {Q : Ord → Ord → Prop} (hQlt : ∀ {x y}, Q x y → x < y)
    {c d : Ord} (h : ChainStep rows Q c d) : c < d :=
  let ⟨_, hQ, hbd, _⟩ := h; (hQlt hQ).trans hbd

theorem ChainStep.rowTwo (hR : presents (· ≤ 2) false rows) {Q : Ord → Ord → Prop}
    (hQr : ∀ {x y}, Q x y → rows 2 x y)
    {c d : Ord} (h : ChainStep rows Q c d) : rows 2 c d :=
  let ⟨_, hQ, _, h2bd⟩ := h; rowTwo_trans hR (hQr hQ) h2bd

theorem ChainStep.ex {Q : Ord → Ord → Prop} (hQ : Ex rows Q) :
    Ex rows (ChainStep rows Q) :=
  hQ.comp (Ex.lt.guard (k := 2) (by decide)) (fun _ _ h => h.1.le)

/-- `m` iterated `<₂`-extension steps on `Q`. -/
def ChainStepN (rows : Rows) : ℕ → (Ord → Ord → Prop) → Ord → Ord → Prop
  | 0, Q => Q
  | m + 1, Q => ChainStep rows (ChainStepN rows m Q)

theorem ChainStepN.lt {Q : Ord → Ord → Prop} (hQlt : ∀ {x y}, Q x y → x < y) :
    ∀ {m : ℕ} {c d : Ord}, ChainStepN rows m Q c d → c < d
  | 0, _, _, h => hQlt h
  | m + 1, _, _, h => ChainStep.lt (ChainStepN.lt hQlt (m := m)) h

theorem ChainStepN.rowTwo (hR : presents (· ≤ 2) false rows) {Q : Ord → Ord → Prop}
    (hQr : ∀ {x y}, Q x y → rows 2 x y) :
    ∀ {m : ℕ} {c d : Ord}, ChainStepN rows m Q c d → rows 2 c d
  | 0, _, _, h => hQr h
  | m + 1, _, _, h =>
    ChainStep.rowTwo hR (ChainStepN.rowTwo hR hQr (m := m)) h

theorem ChainStepN.ex {Q : Ord → Ord → Prop} (hQ : Ex rows Q) :
    ∀ m : ℕ, Ex rows (ChainStepN rows m Q)
  | 0 => hQ
  | m + 1 => ChainStep.ex (ChainStepN.ex hQ m)

/-- `(d + 2)`-point `<₂`-chain: `Chain rows 0 c b := c <₂ b`,
`Chain rows (d + 1) c b := ∃ m, Chain rows d c m ∧ m <₂ b`. -/
abbrev Chain (rows : Rows) (d : ℕ) : Ord → Ord → Prop :=
  ChainStepN rows d (P rows 0)

theorem Chain.lt {d : ℕ} {c b : Ord} (h : Chain rows d c b) : c < b :=
  ChainStepN.lt (P.lt (j := 0)) h

theorem Chain.rowTwo (hR : presents (· ≤ 2) false rows) {d : ℕ} {c b : Ord}
    (h : Chain rows d c b) : rows 2 c b :=
  ChainStepN.rowTwo hR (P.rowTwo (j := 0)) h

theorem Chain.ex (d : ℕ) : Ex rows (Chain rows d) :=
  ChainStepN.ex (P.ex 0) d

theorem ChainStepN_succ_iff {Q : Ord → Ord → Prop} :
    ∀ (m : ℕ) (c γ : Ord),
      ChainStepN rows (m + 1) Q c γ ↔ ∃ b, Q c b ∧ Chain rows m b γ
  | 0, _, _ => Iff.rfl
  | m + 1, c, γ => by
    constructor
    · rintro ⟨d', hCS, hd'γ, h2d'γ⟩
      obtain ⟨b, hQcb, hCh⟩ := (ChainStepN_succ_iff m c d').1 hCS
      exact ⟨b, hQcb, d', hCh, hd'γ, h2d'γ⟩
    · rintro ⟨b, hQcb, d', hCh, hd'γ, h2d'γ⟩
      exact ⟨d', (ChainStepN_succ_iff m c d').2 ⟨b, hQcb, hCh⟩, hd'γ, h2d'γ⟩

theorem ChainStepN_of_chain {Q : Ord → Ord → Prop} {c b γ : Ord} (hQ : Q c b) :
    ∀ {m : ℕ}, Chain rows m b γ → ChainStepN rows (m + 1) Q c γ :=
  fun {m} hCh => (ChainStepN_succ_iff m c γ).2 ⟨b, hQ, hCh⟩

/-- Level-`m` section successor operator on `Ex` patterns:
- `m = 0`: `PatSucc rows Q 1`
- `m = 1`: `Refl rows Q`
- `m = m' + 2`: `Refl rows (Refl rows (ChainStepN rows (m' + 1) Q))`. -/
def Step (rows : Rows) : ℕ → (Ord → Ord → Prop) → Ord → Ord → Prop
  | 0, Q => PatSucc rows Q 1
  | 1, Q => Refl rows Q
  | m' + 2, Q => Refl rows (Refl rows (ChainStepN rows (m' + 1) Q))

theorem Step.lt {m : ℕ} {Q : Ord → Ord → Prop} (hQlt : ∀ {x y}, Q x y → x < y)
    {c d : Ord} (h : Step rows m Q c d) : c < d := by
  cases m with
  | zero => exact PatSucc.lt hQlt h
  | succ m1 =>
    cases m1 with
    | zero => exact Refl.lt hQlt h
    | succ m' => exact Refl.lt (Refl.lt (ChainStepN.lt hQlt)) h

theorem Step.rowTwo {m : ℕ} {Q : Ord → Ord → Prop}
    {c d : Ord} (h : Step rows m Q c d) : rows 2 c d := by
  cases m with
  | zero => exact h.2
  | succ m1 =>
    cases m1 with
    | zero => exact h.2
    | succ m' => exact h.2

theorem Step.ex {m : ℕ} {Q : Ord → Ord → Prop} (hQ : Ex rows Q) (hQlt : ∀ {x y}, Q x y → x < y) :
    Ex rows (Step rows m Q) := by
  cases m with
  | zero => exact PatSucc.ex hQ (fun h => (hQlt h).le) 1
  | succ m1 =>
    cases m1 with
    | zero => exact Refl.ex hQ
    | succ m' => exact Refl.ex (Refl.ex (ChainStepN.ex hQ (m' + 1)))

theorem Step_iter_lt {m : ℕ} {Q : Ord → Ord → Prop} (hQlt : ∀ {x y}, Q x y → x < y) :
    ∀ (j : ℕ) {c d : Ord}, (Step rows m)^[j] Q c d → c < d
  | 0, _, _, h => hQlt h
  | j + 1, c, d, h => by
    rw [Function.iterate_succ_apply'] at h
    exact Step.lt (Step_iter_lt hQlt j) h

theorem Step_iter_rowTwo {m : ℕ} {Q : Ord → Ord → Prop} (hQr : ∀ {x y}, Q x y → rows 2 x y) :
    ∀ (j : ℕ) {c d : Ord}, (Step rows m)^[j] Q c d → rows 2 c d
  | 0, _, _, h => hQr h
  | j + 1, c, d, h => by
    rw [Function.iterate_succ_apply'] at h
    exact Step.rowTwo h

theorem Step_iter_ex {m : ℕ} {Q : Ord → Ord → Prop} (hQ : Ex rows Q) (hQlt : ∀ {x y}, Q x y → x < y) :
    ∀ j : ℕ, Ex rows ((Step rows m)^[j] Q)
  | 0 => hQ
  | j + 1 => by
    have hfun : (Step rows m)^[j + 1] Q = Step rows m ((Step rows m)^[j] Q) :=
      Function.iterate_succ_apply' (Step rows m) j Q
    rw [hfun]
    exact Step.ex (Step_iter_ex hQ hQlt j) (Step_iter_lt hQlt j)

/-- **Arbitrary-arity `<₂`-chain amplification:**
Given `Q c b`, `rows 2 c b`, and `Chain rows m b γ` (`m + 1` `<₂`-edges above `b`),
we obtain `(Step rows (m + 1))^[k] Q c b` for every `k : ℕ`. -/
theorem Step_iter_of_chain (hR : presents (· ≤ 2) false rows) {m : ℕ} {Q : Ord → Ord → Prop}
    (hQ : Ex rows Q) (hQlt : ∀ {x y}, Q x y → x < y)
    {c b γ : Ord} (hQcb : Q c b) (h2cb : rows 2 c b) (hCh : Chain rows m b γ) :
    ∀ k : ℕ, (Step rows (m + 1))^[k] Q c b := by
  intro k
  induction k with
  | zero => exact hQcb
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let Qk := (Step rows (m + 1))^[k] Q
    have hQk_ex : Ex rows Qk := Step_iter_ex hQ hQlt k
    have hQk_lt : ∀ {x y}, Qk x y → x < y := Step_iter_lt hQlt k
    have hcb : c < b := hQk_lt ih
    cases m with
    | zero =>
      -- `Step rows 1 Qk = Refl rows Qk`
      obtain ⟨hbγ, h2bγ⟩ := hCh
      have h1 : (Refl rows)^[1] Qk c b :=
        Refl_iter_of_rowTwo hR hQk_ex hQk_lt ih h2cb hbγ h2bγ 1
      exact h1
    | succ m' =>
      -- `Step rows (m' + 2) Qk = Refl (Refl (ChainStepN (m' + 1) Qk))`
      obtain ⟨d', hCh', hd'γ, h2d'γ⟩ := hCh
      have hbγ : b < γ := (Chain.lt hCh').trans hd'γ
      have h2bγ : rows 2 b γ := rowTwo_trans hR (Chain.rowTwo hR hCh') h2d'γ
      have hCS : ChainStepN rows (m' + 1) Qk c d' := ChainStepN_of_chain ih hCh'
      have h1d'γ : rows 1 d' γ := rowOne_of_rowTwo hR h2d'γ
      have hCS_ex : Ex rows (ChainStepN rows (m' + 1) Qk) := ChainStepN.ex hQk_ex (m' + 1)
      have hCS_lt : ∀ {x y}, ChainStepN rows (m' + 1) Qk x y → x < y := ChainStepN.lt hQk_lt
      obtain ⟨γ', hγ'b, hCS', h1γ'b⟩ :=
        ex_refl_fixed_source hR hCS_ex hcb hbγ h2bγ hd'γ hCS h1d'γ
      have hRefl1 : Refl rows (ChainStepN rows (m' + 1) Qk) c b := ⟨⟨γ', hCS', hγ'b, h1γ'b⟩, h2cb⟩
      have hRefl2 : (Refl rows)^[1] (Refl rows (ChainStepN rows (m' + 1) Qk)) c b :=
        Refl_iter_of_rowTwo hR (Refl.ex hCS_ex) (Refl.lt hCS_lt)
          hRefl1 h2cb hbγ h2bγ 1
      exact hRefl2

theorem Chain_refl2_prev (hR : presents (· ≤ 2) false rows) {d : ℕ} {c b : Ord}
    (h : Chain rows (d + 1) c b) :
    ∃ m < b, (Refl rows)^[2] (Chain rows d) c m := by
  obtain ⟨m, hCd, hmb, h2mb⟩ := h
  exact ⟨m, hmb, Refl_iter_of_rowTwo hR (Chain.ex d) Chain.lt hCd (Chain.rowTwo hR hCd) hmb h2mb 2⟩

/-! ### 3. Finitary Veblen term system `FTm`, `PatSec`, `PatCoords`, `Cov`, `Pat`, and `Ex` preservation -/

/-- Unified finitary Veblen ordinal terms below `smallVeblenOrdinal`:
- `nil`: `0`
- `zeroNode b r`: `ω ^ val b + val r`
- `node coords b r`: `V F (valCoords coords) (val b) + val r`
where each entry `(t, j)` in `coords` encodes the coordinate `ω * val t + j`. -/
inductive FTm : Type where
  | nil : FTm
  | zeroNode (b r : FTm) : FTm
  | node (coords : List (FTm × ℕ)) (b r : FTm) : FTm

mutual
  /-- Ordinal value of an `FTm` term. -/
  noncomputable def val : FTm → Ord
    | .nil => 0
    | .zeroNode b r => F (val b) + val r
    | .node coords b r => V F (valCoords coords) (val b) + val r

  /-- Ordinal coordinate list corresponding to `coords : List (FTm × ℕ)`. -/
  noncomputable def valCoords : List (FTm × ℕ) → List Ord
    | [] => []
    | (t, j) :: rest => (ω * val t + (j : Ord)) :: valCoords rest
end

theorem valCoords_length : ∀ l : List (FTm × ℕ), (valCoords l).length = l.length
  | [] => rfl
  | _ :: rest => by simp [valCoords, valCoords_length rest]

theorem valCoords_append : ∀ l₁ l₂ : List (FTm × ℕ),
    valCoords (l₁ ++ l₂) = valCoords l₁ ++ valCoords l₂
  | [], _ => rfl
  | _ :: rest, l₂ => by simp [valCoords, valCoords_append rest l₂]

theorem valCoords_replicate_zero : ∀ m : ℕ,
    valCoords (List.replicate m (.nil, 0)) = List.replicate m 0
  | 0 => rfl
  | m + 1 => by simp [List.replicate_succ, valCoords, val, valCoords_replicate_zero m]

theorem val_pos_of_ne_nil : ∀ {t : FTm}, t ≠ .nil → (0 : Ord) < val t
  | .nil, h => (h rfl).elim
  | .zeroNode b _, _ => (opow_pos (val b) omega0_pos).trans_le le_self_add
  | .node coords b _, _ => by
    simp only [val]
    exact (V_pos F_normal F_pos (valCoords coords) (val b)).trans_le le_self_add

/-- Limit-section pattern at level `m`: `∃ γ, ChainStepN rows m Q c γ ∧ Cov_t γ d ∧ rows 1 γ d`. -/
def PatSecLim (rows : Rows) (m : ℕ) (Q : Ord → Ord → Prop) (Cov_t : Ord → Ord → Prop)
    (c d : Ord) : Prop :=
  ∃ γ, ChainStepN rows m Q c γ ∧ (Cov_t γ d ∧ rows 1 γ d)

theorem PatSecLim.lt {m : ℕ} {Q Cov_t : Ord → Ord → Prop}
    (hQlt : ∀ {x y}, Q x y → x < y) (hCov_le : ∀ {x y}, Cov_t x y → x ≤ y)
    {c d : Ord} (h : PatSecLim rows m Q Cov_t c d) : c < d :=
  let ⟨_, hCS, hCov, _⟩ := h
  (ChainStepN.lt hQlt hCS).trans_le (hCov_le hCov)

theorem PatSecLim.ex {m : ℕ} {Q Cov_t : Ord → Ord → Prop}
    (hQ : Ex rows Q) (hCov : Ex rows Cov_t) (hCov_le : ∀ {x y}, Cov_t x y → x ≤ y) :
    Ex rows (PatSecLim rows m Q Cov_t) :=
  (ChainStepN.ex hQ m).comp (hCov.guard (k := 1) (by decide)) (fun _ _ h => hCov_le h.1)

/-- Section pattern at level `m` for coordinate `ω * val t + j` over base pattern `Q`:
- `t = .nil`: `(Step rows m)^[j] Q`
- `t ≠ .nil, m = 0`: `(Step rows 0)^[j] (PatSecLim rows 0 Q Cov_t)`
- `t ≠ .nil, m = m' + 1`: `(Step rows (m' + 1))^[j] (PatSucc rows (PatSecLim rows (m' + 1) Q Cov_t) 1)`. -/
def PatSec (rows : Rows) (m : ℕ) (Q : Ord → Ord → Prop)
    (t : FTm) (Cov_t : Ord → Ord → Prop) (j : ℕ) : Ord → Ord → Prop :=
  match t with
  | .nil => (Step rows m)^[j] Q
  | _ =>
    match m with
    | 0 => (Step rows 0)^[j] (PatSecLim rows 0 Q Cov_t)
    | m' + 1 => (Step rows (m' + 1))^[j] (PatSucc rows (PatSecLim rows (m' + 1) Q Cov_t) 1)

theorem PatSec_nil_zero (m : ℕ) (Q : Ord → Ord → Prop) (Cov_t : Ord → Ord → Prop) :
    PatSec rows m Q .nil Cov_t 0 = Q := rfl

theorem PatSec_succ_eq (m : ℕ) (Q : Ord → Ord → Prop) (t : FTm) (Cov_t : Ord → Ord → Prop)
    (j : ℕ) :
    PatSec rows m Q t Cov_t (j + 1) = Step rows m (PatSec rows m Q t Cov_t j) := by
  cases t with
  | nil => exact Function.iterate_succ_apply' (Step rows m) j Q
  | zeroNode _ _ =>
    cases m with
    | zero => exact Function.iterate_succ_apply' (Step rows 0) j _
    | succ m' => exact Function.iterate_succ_apply' (Step rows (m' + 1)) j _
  | node _ _ _ =>
    cases m with
    | zero => exact Function.iterate_succ_apply' (Step rows 0) j _
    | succ m' => exact Function.iterate_succ_apply' (Step rows (m' + 1)) j _

theorem PatSec.lt {m : ℕ} {Q Cov_t : Ord → Ord → Prop}
    (hQlt : ∀ {x y}, Q x y → x < y) (hCov_le : ∀ {x y}, Cov_t x y → x ≤ y)
    {t : FTm} {j : ℕ} {c d : Ord} (h : PatSec rows m Q t Cov_t j c d) : c < d := by
  cases t with
  | nil => exact Step_iter_lt hQlt j h
  | zeroNode _ _ =>
    cases m with
    | zero => exact Step_iter_lt (PatSecLim.lt hQlt hCov_le) j h
    | succ m' => exact Step_iter_lt (PatSucc.lt (PatSecLim.lt hQlt hCov_le) (k := 1)) j h
  | node _ _ _ =>
    cases m with
    | zero => exact Step_iter_lt (PatSecLim.lt hQlt hCov_le) j h
    | succ m' => exact Step_iter_lt (PatSucc.lt (PatSecLim.lt hQlt hCov_le) (k := 1)) j h

theorem PatSec.rowTwo {m : ℕ} {Q Cov_t : Ord → Ord → Prop}
    (hQr : ∀ {x y}, Q x y → rows 2 x y) {t : FTm} {j : ℕ}
    (hpos : 0 < m ∨ t = .nil ∨ 0 < j) {c d : Ord} (h : PatSec rows m Q t Cov_t j c d) :
    rows 2 c d := by
  cases t with
  | nil => exact Step_iter_rowTwo hQr j h
  | zeroNode _ _ =>
    cases m with
    | zero =>
      rcases hpos with hm | hnil | hj
      · omega
      · cases hnil
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hj)
        rw [PatSec_succ_eq] at h
        exact Step.rowTwo h
    | succ m' =>
      exact Step_iter_rowTwo (fun h0 => h0.2) j h
  | node _ _ _ =>
    cases m with
    | zero =>
      rcases hpos with hm | hnil | hj
      · omega
      · cases hnil
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hj)
        rw [PatSec_succ_eq] at h
        exact Step.rowTwo h
    | succ m' =>
      exact Step_iter_rowTwo (fun h0 => h0.2) j h

theorem PatSec.ex {m : ℕ} {Q Cov_t : Ord → Ord → Prop}
    (hQ : Ex rows Q) (hQlt : ∀ {x y}, Q x y → x < y)
    (hCov : Ex rows Cov_t) (hCov_le : ∀ {x y}, Cov_t x y → x ≤ y)
    (t : FTm) (j : ℕ) : Ex rows (PatSec rows m Q t Cov_t j) := by
  cases t with
  | nil => exact Step_iter_ex hQ hQlt j
  | zeroNode _ _ =>
    cases m with
    | zero =>
      exact Step_iter_ex (PatSecLim.ex hQ hCov hCov_le) (PatSecLim.lt hQlt hCov_le) j
    | succ m' =>
      exact Step_iter_ex
        (PatSucc.ex (PatSecLim.ex hQ hCov hCov_le) (fun h => (PatSecLim.lt hQlt hCov_le h).le) 1)
        (PatSucc.lt (PatSecLim.lt hQlt hCov_le) (k := 1)) j
  | node _ _ _ =>
    cases m with
    | zero =>
      exact Step_iter_ex (PatSecLim.ex hQ hCov hCov_le) (PatSecLim.lt hQlt hCov_le) j
    | succ m' =>
      exact Step_iter_ex
        (PatSucc.ex (PatSecLim.ex hQ hCov hCov_le) (fun h => (PatSecLim.lt hQlt hCov_le h).le) 1)
        (PatSucc.lt (PatSecLim.lt hQlt hCov_le) (k := 1)) j

mutual
  /-- Fold `PatSec` across a coordinate list `coords` when `k` trailing coordinates follow. -/
  def PatCoordsShift (rows : Rows) (k : ℕ) (Q : Ord → Ord → Prop) :
      List (FTm × ℕ) → Ord → Ord → Prop
    | [], c, d => Q c d
    | (t, j) :: rest, c, d =>
        PatCoordsShift rows k (PatSec rows (rest.length + k) Q t (Cov rows t) j) rest c d

  /-- Covering relation `Cov rows t u y` by structural recursion on `FTm`. -/
  def Cov (rows : Rows) : FTm → Ord → Ord → Prop
    | .nil, u, y => u ≤ y
    | .zeroNode b r, u, y =>
        ∃ z₁, (∃ x, u < x ∧ (Cov rows b x z₁ ∧ rows 1 x z₁)) ∧ Cov rows r z₁ y
    | .node coords b r, u, y =>
        ∃ e, (∃ c, u < c ∧
          (∃ d, PatCoordsShift rows 0 (P rows 0) coords c d ∧ Cov rows b d e) ∧
          rows 1 c e) ∧ Cov rows r e y
end

/-- Base `R₂`-pattern for coordinate list `coords`. -/
abbrev PatBase (rows : Rows) (coords : List (FTm × ℕ)) (c d : Ord) : Prop :=
  PatCoordsShift rows 0 (P rows 0) coords c d

/-- Full pattern for `node coords b` at `(c, e)`. -/
def Pat (rows : Rows) (coords : List (FTm × ℕ)) (b : FTm) (c e : Ord) : Prop :=
  (∃ d, PatBase rows coords c d ∧ Cov rows b d e) ∧ rows 1 c e

theorem PatCoordsShift_append (k : ℕ) (Q : Ord → Ord → Prop) :
    ∀ (l₁ l₂ : List (FTm × ℕ)),
      PatCoordsShift rows k Q (l₁ ++ l₂) =
        PatCoordsShift rows k (PatCoordsShift rows (l₂.length + k) Q l₁) l₂
  | [], _ => rfl
  | (t, j) :: rest, l₂ => by
    funext c d
    simp only [List.cons_append, PatCoordsShift, List.length_append, Nat.add_assoc]
    exact congrFun (congrFun (PatCoordsShift_append k _ rest l₂) c) d

theorem PatCoordsShift_replicate_zero (k : ℕ) (Q : Ord → Ord → Prop) :
    ∀ m : ℕ, PatCoordsShift rows k Q (List.replicate m (.nil, 0)) = Q
  | 0 => rfl
  | m + 1 => by
    funext c d
    rw [List.replicate_succ, PatCoordsShift, PatSec_nil_zero]
    exact congrFun (congrFun (PatCoordsShift_replicate_zero k Q m) c) d

theorem PatBase_split (pref : List (FTm × ℕ)) (t : FTm) (j m : ℕ) :
    PatBase rows (pref ++ (t, j) :: List.replicate m (.nil, 0)) =
      PatSec rows m (PatCoordsShift rows (m + 1) (P rows 0) pref) t (Cov rows t) j := by
  funext c d
  change PatCoordsShift rows 0 (P rows 0) (pref ++ (t, j) :: List.replicate m (.nil, 0)) c d = _
  rw [PatCoordsShift_append]
  simp only [List.length_cons, List.length_replicate, Nat.add_zero, PatCoordsShift]
  rw [PatCoordsShift_replicate_zero]

theorem PatBase_replicate_zero (m : ℕ) :
    PatBase rows (List.replicate m (.nil, 0)) = P rows 0 :=
  PatCoordsShift_replicate_zero 0 (P rows 0) m

mutual
  theorem PatCoordsShift.lt_aux : ∀ (l : List (FTm × ℕ)) (k : ℕ) (Q : Ord → Ord → Prop),
      (∀ {x y}, Q x y → x < y) → ∀ {c d : Ord}, PatCoordsShift rows k Q l c d → c < d
    | [], _, _, hQlt, _, _, h => hQlt h
    | (t, _) :: rest, k, _, hQlt, _, _, h =>
        PatCoordsShift.lt_aux rest k _
          (fun h' => PatSec.lt hQlt (fun hc => Cov.le t hc) h') h

  theorem Cov.le : ∀ (t : FTm) {u y : Ord}, Cov rows t u y → u ≤ y
    | .nil, _, _, h => h
    | .zeroNode b r, _, _, ⟨_, ⟨_, hux, hCb, _⟩, hCr⟩ =>
        (hux.le.trans (Cov.le b hCb)).trans (Cov.le r hCr)
    | .node coords b r, _, _, ⟨_, ⟨_, huc, ⟨_, hPB, hCb⟩, _⟩, hCr⟩ =>
        ((huc.le.trans (PatCoordsShift.lt_aux coords 0 (P rows 0) (P.lt (j := 0)) hPB).le).trans
          (Cov.le b hCb)).trans (Cov.le r hCr)
end

theorem PatCoordsShift.lt {k : ℕ} {Q : Ord → Ord → Prop} (hQlt : ∀ {x y}, Q x y → x < y)
    {l : List (FTm × ℕ)} {c d : Ord} (h : PatCoordsShift rows k Q l c d) : c < d :=
  PatCoordsShift.lt_aux l k Q hQlt h

theorem PatBase.lt {coords : List (FTm × ℕ)} {c d : Ord} (h : PatBase rows coords c d) : c < d :=
  PatCoordsShift.lt (P.lt (j := 0)) h

theorem PatCoordsShift.rowTwo {k : ℕ} (hk : 0 < k) {Q : Ord → Ord → Prop}
    (hQr : ∀ {x y}, Q x y → rows 2 x y) :
    ∀ {l : List (FTm × ℕ)} {c d : Ord}, PatCoordsShift rows k Q l c d → rows 2 c d
  | [], _, _, h => hQr h
  | (t, j) :: rest, _, _, h =>
      PatCoordsShift.rowTwo hk
        (fun h' => PatSec.rowTwo hQr (Or.inl (by omega)) h') h

mutual
  theorem PatCoordsShift.ex_aux : ∀ (l : List (FTm × ℕ)) (k : ℕ) (Q : Ord → Ord → Prop),
      Ex rows Q → (∀ {x y}, Q x y → x < y) → Ex rows (PatCoordsShift rows k Q l)
    | [], _, _, hQ, _ => hQ
    | (t, j) :: rest, k, _, hQ, hQlt =>
        PatCoordsShift.ex_aux rest k _
          (PatSec.ex hQ hQlt (Cov.ex t) (fun hc => Cov.le t hc) t j)
          (fun h' => PatSec.lt hQlt (fun hc => Cov.le t hc) h')

  theorem Cov.ex : ∀ t : FTm, Ex rows (Cov rows t)
    | .nil => Ex.le
    | .zeroNode b r =>
        (Ex.lt.comp ((Cov.ex b).guard (k := 1) (by decide)) (fun _ _ h => Cov.le b h.1)).comp
          (Cov.ex r) (fun _ _ h => Cov.le r h)
    | .node coords b r =>
        (Ex.lt.comp
          (((PatCoordsShift.ex_aux coords 0 (P rows 0) (P.ex 0) (P.lt (j := 0))).comp
            (Cov.ex b) (fun _ _ h => Cov.le b h)).guard (k := 1) (by decide))
          (fun _ _ h =>
            let ⟨_, hPB, hCb⟩ := h.1
            (PatBase.lt hPB).le.trans (Cov.le b hCb))).comp
          (Cov.ex r) (fun _ _ h => Cov.le r h)
end

theorem PatCoordsShift.ex {k : ℕ} {Q : Ord → Ord → Prop} (hQ : Ex rows Q)
    (hQlt : ∀ {x y}, Q x y → x < y) (l : List (FTm × ℕ)) :
    Ex rows (PatCoordsShift rows k Q l) :=
  PatCoordsShift.ex_aux l k Q hQ hQlt

theorem PatBase.ex (coords : List (FTm × ℕ)) : Ex rows (PatBase rows coords) :=
  PatCoordsShift.ex (P.ex 0) (P.lt (j := 0)) coords

theorem Pat.ex (coords : List (FTm × ℕ)) (b : FTm) : Ex rows (Pat rows coords b) :=
  ((PatBase.ex coords).comp (Cov.ex b) (fun _ _ h => Cov.le b h)).guard (k := 1) (by decide)

theorem Pat.lt {coords : List (FTm × ℕ)} {b : FTm} {c e : Ord} (h : Pat rows coords b c e) :
    c < e :=
  let ⟨⟨_, hPB, hCb⟩, _⟩ := h; (PatBase.lt hPB).trans_le (Cov.le b hCb)

theorem Cov.mono_left : ∀ {t : FTm} {u u' y : Ord}, u ≤ u' → Cov rows t u' y → Cov rows t u y
  | .nil, _, _, _, hu, h => hu.trans h
  | .zeroNode _ _, _, _, _, hu, ⟨z₁, ⟨x, hu'x, hCb, h1⟩, hCr⟩ =>
      ⟨z₁, ⟨x, hu.trans_lt hu'x, hCb, h1⟩, hCr⟩
  | .node _ _ _, _, _, _, hu, ⟨e, ⟨c, hu'c, hP, h1⟩, hCr⟩ =>
      ⟨e, ⟨c, hu.trans_lt hu'c, hP, h1⟩, hCr⟩


/-! ### 4. Term constructors (`appTm`, `repTm`, `iterBase`, `iterDiag`, `iterSvo`) and cofinality helpers -/

/-- Term-level addition (`val (appTm t₁ t₂) = val t₁ + val t₂`). -/
def appTm : FTm → FTm → FTm
  | .nil, t₂ => t₂
  | .zeroNode b r, t₂ => .zeroNode b (appTm r t₂)
  | .node coords b r, t₂ => .node coords b (appTm r t₂)

theorem val_appTm : ∀ t₁ t₂ : FTm, val (appTm t₁ t₂) = val t₁ + val t₂
  | .nil, _ => by simp [appTm, val]
  | .zeroNode b r, t₂ => by simp [appTm, val, val_appTm r t₂, add_assoc]
  | .node coords b r, t₂ => by simp [appTm, val, val_appTm r t₂, add_assoc]

theorem Cov.app : ∀ {t₁ t₂ : FTm} {u v y : Ord},
    Cov rows t₁ u v → Cov rows t₂ v y → Cov rows (appTm t₁ t₂) u y
  | .nil, _, _, _, _, h1, h2 => Cov.mono_left h1 h2
  | .zeroNode _ _, _, _, _, _, ⟨z₁, hx, hCr⟩, h2 => ⟨z₁, hx, Cov.app hCr h2⟩
  | .node _ _ _, _, _, _, _, ⟨e, hc, hCr⟩, h2 => ⟨e, hc, Cov.app hCr h2⟩

/-- Repeat a term `n` times (`val (repTm n t) = val t * n`). -/
def repTm : ℕ → FTm → FTm
  | 0, _ => .nil
  | n + 1, t => appTm (repTm n t) t

theorem val_repTm (t : FTm) : ∀ n : ℕ, val (repTm n t) = val t * (n : Ord)
  | 0 => by simp [repTm, val]
  | n + 1 => by rw [repTm, val_appTm, val_repTm t n, Nat.cast_succ, mul_add_one]

theorem Cov_repTm_cofinal {t : FTm} {c : Ord}
    (hC : ∀ u < c, ∃ z < c, Cov rows t u z) :
    ∀ (n : ℕ) {u : Ord}, u < c → ∃ z < c, Cov rows (repTm n t) u z
  | 0, u, hu => ⟨u, hu, le_rfl⟩
  | n + 1, u, hu => by
    obtain ⟨v, hvc, h1⟩ := Cov_repTm_cofinal hC n hu
    obtain ⟨z, hzc, h2⟩ := hC v hvc
    exact ⟨z, hzc, Cov.app h1 h2⟩

/-- Reflecting `Pat rows coords b c e` below `c` via `rows 1 c y` (`e < y`). -/
theorem pat_reflect (hR : presents (· ≤ 2) false rows) {coords : List (FTm × ℕ)} {b : FTm}
    {c e y : Ord} (h1cy : rows 1 c y) (hey : e < y) (hP : Pat rows coords b c e) :
    ∀ u < c, ∃ z < c, Cov rows (.node coords b .nil) u z := by
  intro u hu
  have hEx : Ex rows (fun a z => ∃ c', a < c' ∧ Pat rows coords b c' z) :=
    Ex.lt.comp (Pat.ex coords b) (fun _ _ h => (Pat.lt h).le)
  obtain ⟨z, hzc, c', huc', hP'⟩ := hEx.reflect hR h1cy hu ⟨e, hey, c, hu, hP⟩
  exact ⟨z, hzc, z, ⟨c', huc', hP'.1, hP'.2⟩, le_rfl⟩

/-- Cofinal `Cov s` below a limit ordinal `y` extends to `Cov (appTm s (.zeroNode .nil .nil))`. -/
theorem cov_add_one_cofinal (hR : presents (· ≤ 2) false rows) {s : FTm} {y : Ord}
    (hy : IsSuccLimit y) (hC : ∀ u < y, ∃ z < y, Cov rows s u z) :
    ∀ u < y, ∃ z < y, Cov rows (appTm s (.zeroNode .nil .nil)) u z := by
  intro u hu
  obtain ⟨e, hey, hCs⟩ := hC u hu
  have hsucc : Order.succ e < y := hy.succ_lt hey
  refine ⟨Order.succ e, hsucc, Cov.app hCs ?_⟩
  exact ⟨Order.succ e, ⟨Order.succ e, Order.lt_succ e, le_rfl, (laws hR).refl _⟩, le_rfl⟩

/-- Reflecting `Cov rows s c z` below `r` via `rows 1 r d` (`r ≤ c`, `z < d`). -/
theorem wrap_reflect_at (hR : presents (· ≤ 2) false rows) {s : FTm} {r c d z : Ord}
    (h1rd : rows 1 r d) (hrc : r ≤ c) (hzd : z < d) (hCs : Cov rows s c z)
    (h1cz : rows 1 c z) :
    ∀ u < r, ∃ z' < r, ∃ x', u < x' ∧ Cov rows s x' z' ∧ rows 1 x' z' := by
  intro u hu
  have hEx : Ex rows (fun a z => ∃ x, a < x ∧ Cov rows s x z ∧ rows 1 x z) :=
    Ex.lt.comp ((Cov.ex s).guard (k := 1) (by decide)) (fun _ _ h => Cov.le s h.1)
  obtain ⟨z', hz'r, x', hux', hCx, hx'1⟩ :=
    hEx.reflect hR h1rd hu ⟨z, hzd, c, hu.trans_le hrc, hCs, h1cz⟩
  exact ⟨z', hz'r, x', hux', hCx, hx'1⟩

/-- Iterating `.node coords · .nil` `m` times over a seed `s`. -/
def iterBase (coords : List (FTm × ℕ)) : ℕ → FTm → FTm
  | 0, s => s
  | m + 1, s => .node coords (iterBase coords m s) .nil

theorem val_iterBase (coords : List (FTm × ℕ)) (s : FTm) :
    ∀ m : ℕ, val (iterBase coords m s) = (V F (valCoords coords))^[m] (val s)
  | 0 => rfl
  | m + 1 => by
    rw [iterBase, val, val, add_zero, Function.iterate_succ_apply', val_iterBase coords s m]

theorem iterBase_cofinal (hR : presents (· ≤ 2) false rows) {coords : List (FTm × ℕ)}
    {c b d : Ord} (hPb : PatBase rows coords c b) (hbd : b < d) (h2cd : rows 2 c d)
    {s : FTm} (hC : ∀ u < c, ∃ z < c, Cov rows s u z) :
    ∀ (m : ℕ) (u : Ord), u < c → ∃ z < c, Cov rows (iterBase coords m s) u z
  | 0, u, hu => hC u hu
  | m + 1, u, hu => by
    have ih := iterBase_cofinal hR hPb hbd h2cd hC m
    have hcb : c < b := PatBase.lt hPb
    have h1cd : rows 1 c d := rowOne_of_rowTwo hR h2cd
    obtain ⟨z, hzd, hCz⟩ := (Cov.ex (iterBase coords m s)).lift hR h2cd ih b hbd
    have h1cz : rows 1 c z :=
      rowOne_between hR (by decide) (hcb.le.trans (Cov.le _ hCz)) hzd.le h1cd
    have hP : Pat rows coords (iterBase coords m s) c z := ⟨⟨b, hPb, hCz⟩, h1cz⟩
    exact pat_reflect hR h1cd hzd hP u hu

/-- Coordinate list for diagonal iteration at level `r + 1`:
`pref ++ (t, j') :: (s, 0) :: List.replicate r (.nil, 0)`. -/
def diagCoords (pref : List (FTm × ℕ)) (t : FTm) (j' r : ℕ) (s : FTm) : List (FTm × ℕ) :=
  pref ++ (t, j') :: (s, 0) :: List.replicate r (.nil, 0)

/-- Iterating `s ↦ .node (diagCoords pref t j' r s) .nil .nil` `m` times. -/
def iterDiag (pref : List (FTm × ℕ)) (t : FTm) (j' r : ℕ) : ℕ → FTm → FTm
  | 0, s => s
  | m + 1, s => .node (diagCoords pref t j' r (iterDiag pref t j' r m s)) .nil .nil

theorem val_node_diagCoords (pref : List (FTm × ℕ)) (t : FTm) (j' r : ℕ) (s : FTm) :
    val (.node (diagCoords pref t j' r s) .nil .nil) =
      Sec r (Sec (r + 1) (baseOf F (valCoords pref) (r + 2)) (ω * val t + (j' : Ord)))
        (ω * val s) 0 := by
  simp only [val, diagCoords, valCoords_append, valCoords, Nat.cast_zero, add_zero,
    valCoords_replicate_zero]
  rw [V_append_eq]
  simp only [List.length_cons, List.length_replicate]
  rw [V_cons, List.length_cons, List.length_replicate, V_cons, List.length_replicate]
  have h1 := sec_props (r + 1) (baseOf_normal F_normal F_pos (valCoords pref) (r + 2))
    (baseOf_pos F_normal F_pos (valCoords pref) (r + 2)) (ω * val t + (j' : Ord))
  have h2 := sec_props r h1.1 h1.2.1 (ω * val s)
  rw [V_zeros h2.1 h2.2.1]

theorem val_iterDiag_le (pref : List (FTm × ℕ)) (t : FTm) (j' r : ℕ) (s : FTm) :
    let h := Sec (r + 1) (baseOf F (valCoords pref) (r + 2)) (ω * val t + (j' : Ord))
    ∀ m : ℕ, (fun α => Sec r h α 0)^[m] (val s) ≤ val (iterDiag pref t j' r m s) := by
  intro h m
  have hn_g := baseOf_normal F_normal F_pos (valCoords pref) (r + 2)
  have hp_g := baseOf_pos F_normal F_pos (valCoords pref) (r + 2)
  have hh := sec_props (r + 1) hn_g hp_g (ω * val t + (j' : Ord))
  have hdiag := sec_diag_normal r hh.1 hh.2.1
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', iterDiag, val_node_diagCoords]
    have hle : val (iterDiag pref t j' r m s) ≤ ω * val (iterDiag pref t j' r m s) :=
      Ordinal.le_mul_right _ omega0_pos
    exact hdiag.monotone (ih.trans hle)

theorem val_iterDiag_lt (pref : List (FTm × ℕ)) (t : FTm) (j' r : ℕ) {s : FTm} {x : Ord}
    (hx_opow : (ω : Ord) ^ x = x)
    (hx_fix : Sec r (Sec (r + 1) (baseOf F (valCoords pref) (r + 2))
      (ω * val t + (j' : Ord))) x 0 = x)
    (hs : val s < x) :
    ∀ m : ℕ, val (iterDiag pref t j' r m s) < x := by
  have hn_g := baseOf_normal F_normal F_pos (valCoords pref) (r + 2)
  have hp_g := baseOf_pos F_normal F_pos (valCoords pref) (r + 2)
  have hh := sec_props (r + 1) hn_g hp_g (ω * val t + (j' : Ord))
  have hdiag := sec_diag_normal r hh.1 hh.2.1
  intro m
  induction m with
  | zero => exact hs
  | succ m ih =>
    rw [iterDiag, val_node_diagCoords]
    have hmul : ω * val (iterDiag pref t j' r m s) < x :=
      omega0_mul_lt_of_opow_eq hx_opow ih
    calc Sec r (Sec (r + 1) (baseOf F (valCoords pref) (r + 2)) (ω * val t + (j' : Ord)))
          (ω * val (iterDiag pref t j' r m s)) 0
        < Sec r (Sec (r + 1) (baseOf F (valCoords pref) (r + 2)) (ω * val t + (j' : Ord))) x 0 :=
          hdiag.strictMono hmul
      _ = x := hx_fix

/-- Uniform diagonal iteration cofinality at level `r + 1` (for all `r : ℕ`):
given `PatSec rows (r + 1) Q t (Cov rows t) (j' + 1) c d` where
`Q = PatCoordsShift rows (r + 2) (P rows 0) pref`, iterating `iterDiag pref t j' r`
from any cofinal seed `s` below `c` stays cofinal below `c`. -/
theorem iterDiag_cofinal (hR : presents (· ≤ 2) false rows)
    {pref : List (FTm × ℕ)} {t : FTm} {j' r : ℕ} {c d : Ord}
    (hSec : PatSec rows (r + 1) (PatCoordsShift rows (r + 2) (P rows 0) pref)
      t (Cov rows t) (j' + 1) c d)
    {s : FTm} (hC : ∀ u < c, ∃ z < c, Cov rows s u z) :
    ∀ (m : ℕ) (u : Ord), u < c → ∃ z < c, Cov rows (iterDiag pref t j' r m s) u z := by
  let Q := PatCoordsShift rows (r + 2) (P rows 0) pref
  let Q' := PatSec rows (r + 1) Q t (Cov rows t) j'
  have hQ_ex : Ex rows Q := PatCoordsShift.ex (P.ex 0) (P.lt (j := 0)) pref
  have hQ_lt : ∀ {x y}, Q x y → x < y := PatCoordsShift.lt (P.lt (j := 0))
  have hQ_r2 : ∀ {x y}, Q x y → rows 2 x y :=
    PatCoordsShift.rowTwo (by omega) (P.rowTwo (j := 0))
  have hQ'_ex : Ex rows Q' := PatSec.ex hQ_ex hQ_lt (Cov.ex t) (fun hc => Cov.le t hc) t j'
  have hQ'_lt : ∀ {x y}, Q' x y → x < y := PatSec.lt hQ_lt (fun hc => Cov.le t hc)
  have hQ'_r2 : ∀ {x y}, Q' x y → rows 2 x y := PatSec.rowTwo hQ_r2 (Or.inl (by omega))
  have hStep : Step rows (r + 1) Q' c d := by
    rwa [PatSec_succ_eq] at hSec
  have hPat_eq : ∀ s' : FTm,
      PatBase rows (diagCoords pref t j' r s') = PatSec rows r Q' s' (Cov rows s') 0 := by
    intro s'
    have h1 : diagCoords pref t j' r s' = (pref ++ [(t, j')]) ++ (s', 0) :: List.replicate r (.nil, 0) := by
      simp [diagCoords]
    rw [h1, PatBase_split]
    congr 1
    rw [PatCoordsShift_append]
    simp only [List.length_singleton, PatCoordsShift, List.length_nil, Nat.zero_add, Q, Q']
    rw [Nat.add_comm 1 (r + 1)]
  intro m
  induction m with
  | zero => exact hC
  | succ m ih =>
    intro u hu
    let sm := iterDiag pref t j' r m s
    cases r with
    | zero =>
      -- `Step rows 1 Q' = Refl rows Q'`
      obtain ⟨α, β, huα, hαβ, hβc, hQ'αβ, h1βc⟩ :=
        Refl.alt_reflect hR hQ'_ex hQ'_lt hStep hu
      obtain ⟨z, hzc, hCz⟩ := ih β hβc
      have h1βz : rows 1 β z := rowOne_between hR (by decide) (Cov.le sm hCz) hzc.le h1βc
      have h1αβ : rows 1 α β := rowOne_of_rowTwo hR (hQ'_r2 hQ'αβ)
      have h1αz : rows 1 α z := (laws hR).trans h1αβ h1βz
      cases hsm : sm with
      | nil =>
        refine ⟨β, hβc, β, ⟨α, huα, ⟨β, ?_, le_rfl⟩, h1αβ⟩, le_rfl⟩
        change PatBase rows (diagCoords pref t j' 0 sm) α β
        rw [hsm, hPat_eq .nil]; exact hQ'αβ
      | zeroNode _ _ =>
        refine ⟨z, hzc, z, ⟨α, huα, ⟨z, ?_, le_rfl⟩, h1αz⟩, le_rfl⟩
        change PatBase rows (diagCoords pref t j' 0 sm) α z
        rw [hsm, hPat_eq (.zeroNode _ _)]
        exact ⟨β, hQ'αβ, hsm ▸ hCz, h1βz⟩
      | node _ _ _ =>
        refine ⟨z, hzc, z, ⟨α, huα, ⟨z, ?_, le_rfl⟩, h1αz⟩, le_rfl⟩
        change PatBase rows (diagCoords pref t j' 0 sm) α z
        rw [hsm, hPat_eq (.node _ _ _)]
        exact ⟨β, hQ'αβ, hsm ▸ hCz, h1βz⟩
    | succ r' =>
      -- `Step rows (r' + 2) Q' = Refl (Refl (ChainStepN (r' + 1) Q'))`
      have hCS_ex : Ex rows (ChainStepN rows (r' + 1) Q') := ChainStepN.ex hQ'_ex (r' + 1)
      have hCS_lt : ∀ {x y}, ChainStepN rows (r' + 1) Q' x y → x < y := ChainStepN.lt hQ'_lt
      obtain ⟨α, β, huα, _, hβc, hRefl1, h1βc⟩ :=
        Refl.alt_reflect hR (Refl.ex hCS_ex) (Refl.lt hCS_lt) hStep hu
      obtain ⟨⟨γ, hCSαγ, hγβ, h1γβ⟩, h2αβ⟩ := hRefl1
      have h1αβ : rows 1 α β := rowOne_of_rowTwo hR h2αβ
      cases hsm : sm with
      | nil =>
        obtain ⟨b₁, hQ'αb₁, hCh⟩ := (ChainStepN_succ_iff r' α γ).1 hCSαγ
        have hb₁c : b₁ < c := ((Chain.lt hCh).trans hγβ).trans hβc
        have h1αb₁ : rows 1 α b₁ := rowOne_of_rowTwo hR (hQ'_r2 hQ'αb₁)
        refine ⟨b₁, hb₁c, b₁, ⟨α, huα, ⟨b₁, ?_, le_rfl⟩, h1αb₁⟩, le_rfl⟩
        change PatBase rows (diagCoords pref t j' (r' + 1) sm) α b₁
        rw [hsm, hPat_eq .nil]; exact hQ'αb₁
      | zeroNode _ _ =>
        obtain ⟨z, hzc, hCz⟩ := ih γ (hγβ.trans hβc)
        obtain ⟨z', hz'β, hCz'⟩ := (Cov.ex sm).reflect hR h1βc hγβ ⟨z, hzc, hCz⟩
        have h1γz' : rows 1 γ z' := rowOne_between hR (by decide) (Cov.le sm hCz') hz'β.le h1γβ
        have hLim : PatSecLim rows (r' + 1) Q' (Cov rows (.zeroNode _ _)) α z' :=
          ⟨γ, hCSαγ, hsm ▸ hCz', h1γz'⟩
        refine ⟨β, hβc, β, ⟨α, huα, ⟨β, ?_, le_rfl⟩, h1αβ⟩, le_rfl⟩
        change PatBase rows (diagCoords pref t j' (r' + 1) sm) α β
        rw [hsm, hPat_eq (.zeroNode _ _)]
        exact ⟨⟨z', hLim, hz'β⟩, h2αβ⟩
      | node _ _ _ =>
        obtain ⟨z, hzc, hCz⟩ := ih γ (hγβ.trans hβc)
        obtain ⟨z', hz'β, hCz'⟩ := (Cov.ex sm).reflect hR h1βc hγβ ⟨z, hzc, hCz⟩
        have h1γz' : rows 1 γ z' := rowOne_between hR (by decide) (Cov.le sm hCz') hz'β.le h1γβ
        have hLim : PatSecLim rows (r' + 1) Q' (Cov rows (.node _ _ _)) α z' :=
          ⟨γ, hCSαγ, hsm ▸ hCz', h1γz'⟩
        refine ⟨β, hβc, β, ⟨α, huα, ⟨β, ?_, le_rfl⟩, h1αβ⟩, le_rfl⟩
        change PatBase rows (diagCoords pref t j' (r' + 1) sm) α β
        rw [hsm, hPat_eq (.node _ _ _)]
        exact ⟨⟨z', hLim, hz'β⟩, h2αβ⟩

/-- Reflecting `PatSec rows 0 Q t' (Cov rows t') k` below `γ`, given `Q c γ`, `rows 2 c γ`,
`γ < d`, `rows 1 γ d`, `d' < d`, and `Cov rows t' γ d'`. -/
theorem patSec_zero_below_of_cov (hR : presents (· ≤ 2) false rows)
    {Q : Ord → Ord → Prop} (hQ : Ex rows Q) (hQlt : ∀ {x y}, Q x y → x < y)
    (hQr2 : ∀ {x y}, Q x y → rows 2 x y)
    {t' : FTm} {c γ d d' : Ord}
    (hQcγ : Q c γ) (hγd : γ < d) (h1γd : rows 1 γ d)
    (hd'd : d' < d) (hCt' : Cov rows t' γ d') :
    ∀ k : ℕ, ∃ b' < γ, PatSec rows 0 Q t' (Cov rows t') k c b'
  | 0 => by
    have hcγ : c < γ := hQlt hQcγ
    cases t' with
    | nil =>
      obtain ⟨b', hb'γ, _, hQ'⟩ := ex_reflect_param_above hR hQ hcγ hγd h1γd hQcγ hcγ
      exact ⟨b', hb'γ, hQ'⟩
    | zeroNode _ _ =>
      have h1γd' : rows 1 γ d' := rowOne_between hR (by decide) (Cov.le _ hCt') hd'd.le h1γd
      exact (PatSecLim.ex hQ (Cov.ex _) (fun hc => Cov.le _ hc)).reflect
        hR h1γd hcγ ⟨d', hd'd, γ, hQcγ, hCt', h1γd'⟩
    | node _ _ _ =>
      have h1γd' : rows 1 γ d' := rowOne_between hR (by decide) (Cov.le _ hCt') hd'd.le h1γd
      exact (PatSecLim.ex hQ (Cov.ex _) (fun hc => Cov.le _ hc)).reflect
        hR h1γd hcγ ⟨d', hd'd, γ, hQcγ, hCt', h1γd'⟩
  | k + 1 => by
    obtain ⟨b, hbγ, hPk⟩ := patSec_zero_below_of_cov hR hQ hQlt hQr2 hQcγ hγd h1γd hd'd hCt' k
    have hPk1 : PatSec rows 0 Q t' (Cov rows t') (k + 1) c γ := by
      rw [PatSec_succ_eq]
      exact ⟨⟨b, hPk, hbγ⟩, hQr2 hQcγ⟩
    have hcγ : c < γ := hQlt hQcγ
    obtain ⟨b', hb'γ, _, hP'⟩ :=
      ex_reflect_param_above hR
        (PatSec.ex hQ hQlt (Cov.ex t') (fun hc => Cov.le t' hc) t' (k + 1))
        hcγ hγd h1γd hPk1 hcγ
    exact ⟨b', hb'γ, hP'⟩

/-- Constructing `PatSec rows (m' + 1) Q t' (Cov rows t') k c b₁` for every `k : ℕ`,
given `Q c b₁`, `Chain rows m' b₁ γ`, `rows 1 γ x`, `x' < x`, and `Cov rows t' γ x'`. -/
theorem patSec_succ_at_base (hR : presents (· ≤ 2) false rows)
    {m' : ℕ} {Q : Ord → Ord → Prop} (hQ : Ex rows Q) (hQlt : ∀ {x y}, Q x y → x < y)
    (hQr2 : ∀ {x y}, Q x y → rows 2 x y)
    {t' : FTm} {c b₁ γ x x' : Ord}
    (hQb₁ : Q c b₁) (hCh : Chain rows m' b₁ γ) (h1γx : rows 1 γ x)
    (hx'x : x' < x) (hCt' : Cov rows t' γ x') (k : ℕ) :
    PatSec rows (m' + 1) Q t' (Cov rows t') k c b₁ := by
  have hcb₁ : c < b₁ := hQlt hQb₁
  have h2cb₁ : rows 2 c b₁ := hQr2 hQb₁
  have h1b₁x : rows 1 b₁ x := (laws hR).trans (rowOne_of_rowTwo hR (Chain.rowTwo hR hCh)) h1γx
  have hCS : ChainStepN rows (m' + 1) Q c γ := ChainStepN_of_chain hQb₁ hCh
  cases t' with
  | nil =>
    exact Step_iter_of_chain hR hQ hQlt hQb₁ h2cb₁ hCh k
  | zeroNode _ _ =>
    have h1γx' : rows 1 γ x' := rowOne_between hR (by decide) (Cov.le _ hCt') hx'x.le h1γx
    have hLim' : PatSecLim rows (m' + 1) Q (Cov rows (.zeroNode _ _)) c x' :=
      ⟨γ, hCS, hCt', h1γx'⟩
    obtain ⟨x'', hx''b₁, hLim''⟩ :=
      (PatSecLim.ex hQ (Cov.ex _) (fun hc => Cov.le _ hc)).reflect hR h1b₁x hcb₁ ⟨x', hx'x, hLim'⟩
    have h0 : PatSucc rows (PatSecLim rows (m' + 1) Q (Cov rows (.zeroNode _ _))) 1 c b₁ :=
      ⟨⟨x'', hLim'', hx''b₁⟩, h2cb₁⟩
    exact Step_iter_of_chain hR
      (PatSucc.ex (PatSecLim.ex hQ (Cov.ex _) (fun hc => Cov.le _ hc))
        (fun h => (PatSecLim.lt hQlt (fun hc => Cov.le _ hc) h).le) 1)
      (PatSucc.lt (PatSecLim.lt hQlt (fun hc => Cov.le _ hc)) (k := 1))
      h0 h2cb₁ hCh k
  | node _ _ _ =>
    have h1γx' : rows 1 γ x' := rowOne_between hR (by decide) (Cov.le _ hCt') hx'x.le h1γx
    have hLim' : PatSecLim rows (m' + 1) Q (Cov rows (.node _ _ _)) c x' :=
      ⟨γ, hCS, hCt', h1γx'⟩
    obtain ⟨x'', hx''b₁, hLim''⟩ :=
      (PatSecLim.ex hQ (Cov.ex _) (fun hc => Cov.le _ hc)).reflect hR h1b₁x hcb₁ ⟨x', hx'x, hLim'⟩
    have h0 : PatSucc rows (PatSecLim rows (m' + 1) Q (Cov rows (.node _ _ _))) 1 c b₁ :=
      ⟨⟨x'', hLim'', hx''b₁⟩, h2cb₁⟩
    exact Step_iter_of_chain hR
      (PatSucc.ex (PatSecLim.ex hQ (Cov.ex _) (fun hc => Cov.le _ hc))
        (fun h => (PatSecLim.lt hQlt (fun hc => Cov.le _ hc) h).le) 1)
      (PatSucc.lt (PatSecLim.lt hQlt (fun hc => Cov.le _ hc)) (k := 1))
      h0 h2cb₁ hCh k

/-! ### 5. Unified domination theorem `dom` across all finite arities -/

theorem coords_split : ∀ coords : List (FTm × ℕ),
    coords = List.replicate coords.length (.nil, 0) ∨
    ∃ (pref : List (FTm × ℕ)) (t : FTm) (j m : ℕ),
      (t ≠ .nil ∨ 0 < j) ∧
      coords = pref ++ (t, j) :: List.replicate m (.nil, 0)
  | [] => Or.inl rfl
  | (t, j) :: rest => by
    rcases coords_split rest with hzero | ⟨pref, t', j', m, hpos, hrest⟩
    · by_cases hnil : t = .nil
      · by_cases hj : j = 0
        · left; subst hnil; subst hj
          rw [List.length_cons, List.replicate_succ, ← hzero]
        · right; refine ⟨[], t, j, rest.length, Or.inr (Nat.pos_of_ne_zero hj), ?_⟩
          simp [← hzero]
      · right; refine ⟨[], t, j, rest.length, Or.inl hnil, ?_⟩
        simp [← hzero]
    · right; refine ⟨(t, j) :: pref, t', j', m, hpos, ?_⟩
      simp [hrest]

theorem val_node_split (pref : List (FTm × ℕ)) (t : FTm) (j m : ℕ) (b : FTm) :
    V F (valCoords (pref ++ (t, j) :: List.replicate m (.nil, 0))) (val b) =
      Sec m (baseOf F (valCoords pref) (m + 1)) (ω * val t + (j : Ord)) (val b) := by
  rw [valCoords_append, valCoords, valCoords_replicate_zero, V_append_eq]
  simp only [List.length_cons, List.length_replicate]
  rw [V_cons, List.length_replicate]
  have hs := sec_props m (baseOf_normal F_normal F_pos (valCoords pref) (m + 1))
    (baseOf_pos F_normal F_pos (valCoords pref) (m + 1)) (ω * val t + (j : Ord))
  exact congrFun (V_zeros hs.1 hs.2.1 m) (val b)

theorem omega0_opow_V_split (pref : List (FTm × ℕ)) {t : FTm} {j : ℕ} (hpos : t ≠ .nil ∨ 0 < j)
    (m : ℕ) (β : Ord) :
    (ω : Ord) ^ V F (valCoords (pref ++ (t, j) :: List.replicate m (.nil, 0))) β =
      V F (valCoords (pref ++ (t, j) :: List.replicate m (.nil, 0))) β := by
  refine V_base_fixes_of_exists_pos F_normal F_pos _ ⟨ω * val t + (j : Ord), ?_, ?_⟩ β
  · rw [valCoords_append, valCoords]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  · rcases hpos with ht | hj
    · exact (mul_pos omega0_pos (val_pos_of_ne_nil ht)).trans_le le_self_add
    · exact (show (0 : Ord) < (j : Ord) by exact_mod_cast hj).trans_le le_add_self

theorem add_one_lt_V_split (pref : List (FTm × ℕ)) {t : FTm} {j : ℕ} (hpos : t ≠ .nil ∨ 0 < j)
    (m : ℕ) {β γ : Ord} (h : β < γ) :
    V F (valCoords (pref ++ (t, j) :: List.replicate m (.nil, 0))) β + 1 <
      V F (valCoords (pref ++ (t, j) :: List.replicate m (.nil, 0))) γ := by
  have hlt := (V_normal F_normal F_pos
    (valCoords (pref ++ (t, j) :: List.replicate m (.nil, 0)))).strictMono h
  exact (isSuccLimit_of_opow_eq (omega0_opow_V_split pref hpos m γ)).add_one_lt hlt

/-- Helper for `zeroNode` domination (`ω ^ val b`). -/
theorem dom_zeroNode (hR : presents (· ≤ 2) false rows) {b r : FTm} {u x z₁ y : Ord}
    (hux : u < x) (hCb : Cov rows b x z₁) (h1xz₁ : rows 1 x z₁) (hCr : Cov rows r z₁ y)
    (ihb : ∀ α < val b, ∃ s z, α ≤ val s ∧ val s < val b ∧ z < z₁ ∧ Cov rows s x z)
    {β : Ord} (hβ : β < (ω : Ord) ^ val b) :
    ∃ s z, β ≤ val s ∧ val s < (ω : Ord) ^ val b ∧ z < y ∧ Cov rows s u z := by
  have hxy : x ≤ y := (Cov.le b hCb).trans (Cov.le r hCr)
  rcases Ordinal.zero_or_succ_or_isSuccLimit (val b) with hb0 | ⟨α, hα⟩ | hblim
  · rw [hb0, opow_zero] at hβ
    have hβ0 : β = 0 := Order.lt_one_iff.1 hβ
    subst hβ0
    exact ⟨.nil, u, le_rfl, by rw [hb0, opow_zero, val]; exact zero_lt_one, hux.trans_le hxy, le_rfl⟩
  · rw [← hα, opow_succ] at hβ
    have hα_lt : α < val b := by rw [← hα]; exact Order.lt_succ α
    obtain ⟨s, z, hαs, hsb, hzz₁, hCs⟩ := ihb α hα_lt
    have hs_eq : val s = α := le_antisymm (Order.le_of_lt_succ (by rwa [hα])) hαs
    have h1xz : rows 1 x z := rowOne_between hR (by decide) (Cov.le s hCs) hzz₁.le h1xz₁
    have hcof : ∀ w < x, ∃ z' < x, Cov rows (.zeroNode s .nil) w z' := by
      intro w hw
      obtain ⟨z', hz'x, x', hwx', hCx', h1x'z'⟩ :=
        wrap_reflect_at hR h1xz₁ le_rfl hzz₁ hCs h1xz w hw
      exact ⟨z', hz'x, z', ⟨x', hwx', hCx', h1x'z'⟩, le_rfl⟩
    have hβ_lt : β < (ω : Ord) ^ α * ω := hβ
    rw [(isNormal_mul_right (opow_pos α omega0_pos)).apply_of_isSuccLimit isSuccLimit_omega0] at hβ_lt
    obtain ⟨⟨n, hn⟩, hβn⟩ := Ordinal.lt_iSup_iff.1 hβ_lt
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 hn
    obtain ⟨z', hz'x, hCz'⟩ := Cov_repTm_cofinal hcof m hux
    refine ⟨repTm m (.zeroNode s .nil), z', ?_, ?_, hz'x.trans_le hxy, hCz'⟩
    · rw [val_repTm, val, val, add_zero, hs_eq]; exact hβn.le
    · rw [val_repTm, val, val, add_zero, hs_eq, ← hα, opow_succ]
      exact (isNormal_mul_right (opow_pos α omega0_pos)).strictMono (natCast_lt_omega0 m)
  · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hblim] at hβ
    obtain ⟨α, hβα⟩ := (Ordinal.lt_iSup_iff).1 hβ
    obtain ⟨s, z, hαs, hsb, hzz₁, hCs⟩ := ihb α.1 α.2
    have h1xz : rows 1 x z := rowOne_between hR (by decide) (Cov.le s hCs) hzz₁.le h1xz₁
    obtain ⟨z', hz'x, x', hux', hCx', h1x'z'⟩ :=
      wrap_reflect_at hR h1xz₁ le_rfl hzz₁ hCs h1xz u hux
    refine ⟨.zeroNode s .nil, z', ?_, ?_, hz'x.trans_le hxy, z', ⟨x', hux', hCx', h1x'z'⟩, le_rfl⟩
    · rw [val, val, add_zero]
      exact hβα.le.trans ((isNormal_opow one_lt_omega0).monotone hαs)
    · rw [val, val, add_zero]
      exact (isNormal_opow one_lt_omega0).strictMono hsb

/-- Case 1 (`m = 0, j = j' + 1`): successor at the innermost Veblen level. -/
theorem dom_m0_succ (hR : presents (· ≤ 2) false rows)
    {pref : List (FTm × ℕ)} {t : FTm} {j' : ℕ} {b r : FTm} {u c d e y : Ord}
    (huc : u < c)
    (hPB : PatBase rows (pref ++ [(t, j' + 1)]) c d)
    (hCb : Cov rows b d e) (h1ce : rows 1 c e) (hCr : Cov rows r e y)
    (ihb : ∀ β < val b, ∃ s z, β ≤ val s ∧ val s < val b ∧ z < e ∧ Cov rows s d z)
    {β : Ord} (hβ : β < V F (valCoords (pref ++ [(t, j' + 1)])) (val b)) :
    ∃ s z, β ≤ val s ∧ val s < V F (valCoords (pref ++ [(t, j' + 1)])) (val b) ∧
      z < y ∧ Cov rows s u z := by
  let coords := pref ++ [(t, j' + 1)]
  let coords' := pref ++ [(t, j')]
  let g := baseOf F (valCoords pref) 1
  have hgn : IsNormal g := baseOf_normal F_normal F_pos (valCoords pref) 1
  have hgp : 0 < g 0 := baseOf_pos F_normal F_pos (valCoords pref) 1
  have hval_c : ∀ x, V F (valCoords coords) x = veblenWith g (ω * val t + (j' : Ord) + 1) x := by
    intro x
    have h1 := val_node_split pref t (j' + 1) 0 (.nil)
    -- Direct calculation using `V_append_eq`:
    rw [valCoords_append, valCoords, valCoords, V_append_eq]
    simp only [List.length_singleton, V_cons, List.length_nil, V_nil, Nat.cast_succ, add_assoc]
    rfl
  have hval_c' : ∀ x, V F (valCoords coords') x = veblenWith g (ω * val t + (j' : Ord)) x := by
    intro x
    rw [valCoords_append, valCoords, valCoords, V_append_eq]
    simp only [List.length_singleton, V_cons, List.length_nil, V_nil]
    rfl
  have hPB_step : Step rows 0 (PatBase rows coords') c d := by
    have h1 : PatBase rows coords = PatSec rows 0 (PatCoordsShift rows 1 (P rows 0) pref) t (Cov rows t) (j' + 1) :=
      PatBase_split pref t (j' + 1) 0
    have h2 : PatBase rows coords' = PatSec rows 0 (PatCoordsShift rows 1 (P rows 0) pref) t (Cov rows t) j' :=
      PatBase_split pref t j' 0
    rw [h1, PatSec_succ_eq, ← h2] at hPB
    exact hPB
  obtain ⟨⟨b0, hPb0, hb0d⟩, h2cd⟩ := hPB_step
  have hcd : c < d := (PatBase.lt hPb0).trans hb0d
  have hcy : c < y := (hcd.trans_le (Cov.le b hCb)).trans_le (Cov.le r hCr)
  rw [hval_c] at hβ
  rcases veblenWith_succ_split hgn (ω * val t + (j' : Ord)) (val b) β hβ with
      ⟨m, hm⟩ | ⟨ν, hν, m, hm⟩
  · obtain ⟨z, hzc, hCz⟩ :=
      iterBase_cofinal hR hPb0 hb0d h2cd (s := .nil) (fun w hw => ⟨w, hw, le_rfl⟩) m u huc
    refine ⟨iterBase coords' m .nil, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · rw [val_iterBase, val]
      have hfun : V F (valCoords coords') = veblenWith g (ω * val t + (j' : Ord)) := funext hval_c'
      rw [hfun]; exact hm.le
    · rw [val_iterBase, val, hval_c]
      have hfun : V F (valCoords coords') = veblenWith g (ω * val t + (j' : Ord)) := funext hval_c'
      rw [hfun]
      exact iterate_veblenWith_lt hgn (lt_add_one _)
        ((sec_pos 0 hgn hgp _).trans_le ((sec_normal 0 hgn hgp _).monotone zero_le)) m
  · obtain ⟨b', e', hνb', hb'b, he'e, hCb'⟩ := ihb ν hν
    have h1ce' : rows 1 c e' :=
      rowOne_between hR (by decide) (hcd.le.trans (Cov.le b' hCb')) he'e.le h1ce
    have hPb' : Pat rows coords b' c e' := ⟨⟨d, hPB, hCb'⟩, h1ce'⟩
    have hnb'_c := pat_reflect hR h1ce he'e hPb'
    have hs_c := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_left hR hcd h2cd) hnb'_c
    set s0 : FTm := appTm (.node coords b' .nil) (.zeroNode .nil .nil)
    obtain ⟨z, hzc, hCz⟩ := iterBase_cofinal hR hPb0 hb0d h2cd hs_c m u huc
    have hs0_val : val s0 = veblenWith g (ω * val t + (j' : Ord) + 1) (val b') + 1 := by
      rw [val_appTm, val, val, val, val, F, opow_zero, add_zero, add_zero, hval_c]
    have hfun : V F (valCoords coords') = veblenWith g (ω * val t + (j' : Ord)) := funext hval_c'
    refine ⟨iterBase coords' m s0, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · rw [val_iterBase, hfun]
      have hmono : veblenWith g (ω * val t + (j' : Ord) + 1) ν + 1 ≤ val s0 := by
        rw [hs0_val]
        exact add_le_add_left ((isNormal_veblenWith hgn _).monotone hνb') 1
      have hiter : ∀ i : ℕ, (veblenWith g (ω * val t + (j' : Ord)))^[i]
            (veblenWith g (ω * val t + (j' : Ord) + 1) ν + 1) ≤
          (veblenWith g (ω * val t + (j' : Ord)))^[i] (val s0) := by
        intro i; induction i with
        | zero => exact hmono
        | succ i ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact (isNormal_veblenWith hgn _).monotone ih
      exact hm.le.trans (hiter m)
    · rw [val_iterBase, hfun, hval_c]
      have hs0_lt : val s0 < veblenWith g (ω * val t + (j' : Ord) + 1) (val b) := by
        rw [hs0_val, ← hval_c, ← hval_c]
        exact add_one_lt_V_split pref (Or.inr (Nat.succ_pos j')) 0 hb'b
      exact iterate_veblenWith_lt hgn (lt_add_one _) hs0_lt m

/-- Case 2 (`m = 0, j = 0, t ≠ .nil`): limit at the innermost Veblen level. -/
theorem dom_m0_lim (hR : presents (· ≤ 2) false rows)
    {pref : List (FTm × ℕ)} {t : FTm} (ht : t ≠ .nil) {b r : FTm} {u c d e y : Ord}
    (huc : u < c)
    (hPB : PatBase rows (pref ++ [(t, 0)]) c d)
    (hCb : Cov rows b d e) (h1ce : rows 1 c e) (hCr : Cov rows r e y)
    (iht : ∀ {x₀ y₀ : Ord}, Cov rows t x₀ y₀ →
      ∀ α < val t, ∃ s z, α ≤ val s ∧ val s < val t ∧ z < y₀ ∧ Cov rows s x₀ z)
    (ihb : ∀ β < val b, ∃ s z, β ≤ val s ∧ val s < val b ∧ z < e ∧ Cov rows s d z)
    {β : Ord} (hβ : β < V F (valCoords (pref ++ [(t, 0)])) (val b)) :
    ∃ s z, β ≤ val s ∧ val s < V F (valCoords (pref ++ [(t, 0)])) (val b) ∧
      z < y ∧ Cov rows s u z := by
  let coords := pref ++ [(t, 0)]
  let Q := PatCoordsShift rows 1 (P rows 0) pref
  let g := baseOf F (valCoords pref) 1
  have hgn : IsNormal g := baseOf_normal F_normal F_pos (valCoords pref) 1
  have hgp : 0 < g 0 := baseOf_pos F_normal F_pos (valCoords pref) 1
  have hQ_ex : Ex rows Q := PatCoordsShift.ex (P.ex 0) (P.lt (j := 0)) pref
  have hQ_lt : ∀ {x y}, Q x y → x < y := PatCoordsShift.lt (P.lt (j := 0))
  have hQ_r2 : ∀ {x y}, Q x y → rows 2 x y := PatCoordsShift.rowTwo (by omega) (P.rowTwo (j := 0))
  have hval_c : ∀ x, V F (valCoords coords) x = veblenWith g (ω * val t) x := by
    intro x
    rw [valCoords_append, valCoords, valCoords, V_append_eq]
    simp only [List.length_singleton, V_cons, List.length_nil, V_nil, Nat.cast_zero, add_zero]
    rfl
  have hval_sub : ∀ (t' : FTm) (k : ℕ) (x : Ord),
      V F (valCoords (pref ++ [(t', k)])) x = veblenWith g (ω * val t' + (k : Ord)) x := by
    intro t' k x
    rw [valCoords_append, valCoords, valCoords, V_append_eq]
    simp only [List.length_singleton, V_cons, List.length_nil, V_nil]
    rfl
  have hLim : PatSecLim rows 0 Q (Cov rows t) c d := by
    have h1 : PatBase rows coords = PatSec rows 0 Q t (Cov rows t) 0 := PatBase_split pref t 0 0
    rw [h1] at hPB
    cases t with
    | nil => exact (ht rfl).elim
    | zeroNode _ _ => exact hPB
    | node _ _ _ => exact hPB
  obtain ⟨γ, hQcγ, hCt, h1γd⟩ := hLim
  have hcγ : c < γ := hQ_lt hQcγ
  have hcd : c < d := hcγ.trans_le (Cov.le t hCt)
  have hcy : c < y := (hcd.trans_le (Cov.le b hCb)).trans_le (Cov.le r hCr)
  have hlam : IsSuccLimit (ω * val t) := isSuccLimit_mul_left isSuccLimit_omega0 (val_pos_of_ne_nil ht)
  rw [hval_c] at hβ
  have hξ_lt : ∀ {t' : FTm}, val t' < val t → ∀ k : ℕ, ω * val t' + (k : Ord) < ω * val t := by
    intro t' ht' k
    calc ω * val t' + (k : Ord) < ω * val t' + ω := (add_lt_add_iff_left _).2 (natCast_lt_omega0 k)
      _ = ω * (val t' + 1) := by rw [mul_add_one]
      _ ≤ ω * val t := mul_le_mul_right (Order.add_one_le_of_lt ht') ω
  rcases veblenWith_limit_split hgn hlam (val b) β hβ with
      ⟨ξ, hξ, hβξ⟩ | ⟨ν, hν, ξ, hξ, hβξ⟩
  · obtain ⟨α', hα', k, rfl⟩ := lt_omega0_mul_split hξ
    obtain ⟨t', d', hα't', ht't, hd'd, hCt'⟩ := iht hCt α' hα'
    have hγd : γ < d := (Cov.le t' hCt').trans_lt hd'd
    obtain ⟨b', hb'γ, hPk⟩ := patSec_zero_below_of_cov hR hQ_ex hQ_lt hQ_r2 hQcγ hγd h1γd hd'd hCt' k
    have hPB' : PatBase rows (pref ++ [(t', k)]) c b' := by
      change PatBase rows (pref ++ (t', k) :: List.replicate 0 (.nil, 0)) c b'
      rw [PatBase_split pref t' k 0]; exact hPk
    have h1cγ : rows 1 c γ := rowOne_of_rowTwo hR (hQ_r2 hQcγ)
    have h1cb' : rows 1 c b' := rowOne_between hR (by decide) (PatBase.lt hPB').le hb'γ.le h1cγ
    have hP' : Pat rows (pref ++ [(t', k)]) .nil c b' := ⟨⟨b', hPB', le_rfl⟩, h1cb'⟩
    obtain ⟨z, hzc, hCz⟩ := pat_reflect hR h1cγ hb'γ hP' u huc
    refine ⟨.node (pref ++ [(t', k)]) .nil .nil, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · simp only [val, add_zero, hval_sub]
      exact hβξ.le.trans (sec_le_of_le 0 hgn hgp
        (add_le_add_left (mul_le_mul_right hα't' ω) (k : Ord)) 0)
    · simp only [val, add_zero]
      rw [hval_sub, hval_c]
      calc veblenWith g (ω * val t' + (k : Ord)) 0
          < veblenWith g (ω * val t' + (k : Ord)) (veblenWith g (ω * val t) (val b)) :=
            (isNormal_veblenWith hgn _).strictMono
              ((sec_pos 0 hgn hgp _).trans_le ((sec_normal 0 hgn hgp _).monotone zero_le))
        _ = veblenWith g (ω * val t) (val b) :=
            veblenWith_veblenWith_of_lt hgn (hξ_lt ht't k) (val b)
  · obtain ⟨α', hα', k, rfl⟩ := lt_omega0_mul_split hξ
    obtain ⟨t', d', hα't', ht't, hd'd, hCt'⟩ := iht hCt α' hα'
    have hγd : γ < d := (Cov.le t' hCt').trans_lt hd'd
    obtain ⟨b', hb'γ, hPk⟩ := patSec_zero_below_of_cov hR hQ_ex hQ_lt hQ_r2 hQcγ hγd h1γd hd'd hCt' k
    have hPB' : PatBase rows (pref ++ [(t', k)]) c b' := by
      change PatBase rows (pref ++ (t', k) :: List.replicate 0 (.nil, 0)) c b'
      rw [PatBase_split pref t' k 0]; exact hPk
    obtain ⟨b₁, e₁, hνb₁, hb₁b, he₁e, hCb₁⟩ := ihb ν hν
    have h1ce₁ : rows 1 c e₁ :=
      rowOne_between hR (by decide) (hcd.le.trans (Cov.le b₁ hCb₁)) he₁e.le h1ce
    have hPb₁ : Pat rows coords b₁ c e₁ := ⟨⟨d, hPB, hCb₁⟩, h1ce₁⟩
    have hnb₁_c := pat_reflect hR h1ce he₁e hPb₁
    have hs_c := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_left hR hcγ (hQ_r2 hQcγ)) hnb₁_c
    set s0 : FTm := appTm (.node coords b₁ .nil) (.zeroNode .nil .nil)
    obtain ⟨z₁, hz₁γ, hCs0⟩ := (Cov.ex s0).lift hR (hQ_r2 hQcγ) hs_c b' hb'γ
    have h1cγ : rows 1 c γ := rowOne_of_rowTwo hR (hQ_r2 hQcγ)
    have h1cz₁ : rows 1 c z₁ :=
      rowOne_between hR (by decide) ((PatBase.lt hPB').le.trans (Cov.le s0 hCs0)) hz₁γ.le h1cγ
    have hP' : Pat rows (pref ++ [(t', k)]) s0 c z₁ := ⟨⟨b', hPB', hCs0⟩, h1cz₁⟩
    obtain ⟨z, hzc, hCz⟩ := pat_reflect hR h1cγ hz₁γ hP' u huc
    have hs0_val : val s0 = veblenWith g (ω * val t) (val b₁) + 1 := by
      rw [val_appTm, val, val, val, val, F, opow_zero, add_zero, add_zero, hval_c]
    refine ⟨.node (pref ++ [(t', k)]) s0 .nil, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · simp only [val, add_zero, hval_sub]
      have h1 : veblenWith g (ω * val t) ν + 1 ≤ val s0 := by
        rw [hs0_val]
        exact add_le_add_left ((isNormal_veblenWith hgn _).monotone hνb₁) 1
      calc β ≤ veblenWith g (ω * α' + (k : Ord)) (veblenWith g (ω * val t) ν + 1) := hβξ.le
        _ ≤ veblenWith g (ω * val t' + (k : Ord)) (veblenWith g (ω * val t) ν + 1) :=
            sec_le_of_le 0 hgn hgp (add_le_add_left (mul_le_mul_right hα't' ω) (k : Ord)) _
        _ ≤ veblenWith g (ω * val t' + (k : Ord)) (val s0) :=
            (isNormal_veblenWith hgn _).monotone h1
    · rw [val, val, add_zero, hval_sub, hval_c]
      have hs0_lt : val s0 < veblenWith g (ω * val t) (val b) := by
        rw [hs0_val, ← hval_c, ← hval_c]
        exact add_one_lt_V_split pref (Or.inl ht) 0 hb₁b
      calc veblenWith g (ω * val t' + (k : Ord)) (val s0)
          < veblenWith g (ω * val t' + (k : Ord)) (veblenWith g (ω * val t) (val b)) :=
            (isNormal_veblenWith hgn _).strictMono hs0_lt
        _ = veblenWith g (ω * val t) (val b) :=
            veblenWith_veblenWith_of_lt hgn (hξ_lt ht't k) (val b)

/-- Case 3 (`m = r' + 1, j = j' + 1`): successor section at higher arity `r' + 1 ≥ 1`. -/
theorem dom_msucc_succ (hR : presents (· ≤ 2) false rows)
    {pref : List (FTm × ℕ)} {t : FTm} {j' r' : ℕ} {b r : FTm} {u c d e y : Ord}
    (huc : u < c)
    (hPB : PatBase rows (pref ++ (t, j' + 1) :: List.replicate (r' + 1) (.nil, 0)) c d)
    (hCb : Cov rows b d e) (h1ce : rows 1 c e) (hCr : Cov rows r e y)
    (ihb : ∀ β < val b, ∃ s z, β ≤ val s ∧ val s < val b ∧ z < e ∧ Cov rows s d z)
    {β : Ord} (hβ : β < V F (valCoords (pref ++ (t, j' + 1) :: List.replicate (r' + 1) (.nil, 0))) (val b)) :
    ∃ s z, β ≤ val s ∧
      val s < V F (valCoords (pref ++ (t, j' + 1) :: List.replicate (r' + 1) (.nil, 0))) (val b) ∧
      z < y ∧ Cov rows s u z := by
  let coords := pref ++ (t, j' + 1) :: List.replicate (r' + 1) (.nil, 0)
  let g := baseOf F (valCoords pref) (r' + 2)
  have hgn : IsNormal g := baseOf_normal F_normal F_pos (valCoords pref) (r' + 2)
  have hgp : 0 < g 0 := baseOf_pos F_normal F_pos (valCoords pref) (r' + 2)
  let h := Sec (r' + 1) g (ω * val t + (j' : Ord))
  have hhn : IsNormal h := sec_normal (r' + 1) hgn hgp _
  have hhp : 0 < h 0 := sec_pos (r' + 1) hgn hgp _
  have hdiag : IsNormal (fun α => Sec r' h α 0) := sec_diag_normal r' hhn hhp
  have hval_c : ∀ x, V F (valCoords coords) x = deriv (fun α => Sec r' h α 0) x := by
    intro x
    rw [valCoords_append, valCoords, valCoords_replicate_zero, V_append_eq]
    simp only [List.length_cons, List.length_replicate, V_cons, Nat.cast_succ]
    have hadd : r' + (1 + 1) = r' + 2 := by omega
    rw [hadd, ← add_assoc]
    have hs := sec_props (r' + 1) hgn hgp (ω * val t + (j' : Ord) + 1)
    rw [V_zeros hs.1 hs.2.1, sec_succ_eq r' hgn hgp (ω * val t + (j' : Ord))]
  have hSec : PatSec rows (r' + 1) (PatCoordsShift rows (r' + 2) (P rows 0) pref)
      t (Cov rows t) (j' + 1) c d := by
    rwa [PatBase_split pref t (j' + 1) (r' + 1)] at hPB
  have hcd : c < d := PatBase.lt hPB
  have h2cd : rows 2 c d :=
    PatSec.rowTwo (PatCoordsShift.rowTwo (by omega) (P.rowTwo (j := 0))) (Or.inl (by omega)) hSec
  have hcy : c < y := (hcd.trans_le (Cov.le b hCb)).trans_le (Cov.le r hCr)
  have hx_opow : (ω : Ord) ^ V F (valCoords coords) (val b) = V F (valCoords coords) (val b) :=
    omega0_opow_V_split pref (Or.inr (Nat.succ_pos j')) (r' + 1) (val b)
  have hx_fix : Sec r' h (V F (valCoords coords) (val b)) 0 = V F (valCoords coords) (val b) := by
    rw [hval_c]; exact deriv_fp hdiag (val b)
  rw [hval_c] at hβ
  rcases deriv_split hdiag (val b) β hβ with ⟨m, hm⟩ | ⟨ν, hν, m, hm⟩
  · obtain ⟨z, hzc, hCz⟩ :=
      iterDiag_cofinal hR hSec (s := .nil) (fun w hw => ⟨w, hw, le_rfl⟩) m u huc
    refine ⟨iterDiag pref t j' r' m .nil, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · exact hm.le.trans (by simpa [val] using val_iterDiag_le pref t j' r' .nil m)
    · exact val_iterDiag_lt pref t j' r' hx_opow hx_fix
        (by rw [val]; exact (isSuccLimit_of_opow_eq hx_opow).bot_lt) m
  · obtain ⟨b', e', hνb', hb'b, he'e, hCb'⟩ := ihb ν hν
    have h1ce' : rows 1 c e' :=
      rowOne_between hR (by decide) (hcd.le.trans (Cov.le b' hCb')) he'e.le h1ce
    have hPb' : Pat rows coords b' c e' := ⟨⟨d, hPB, hCb'⟩, h1ce'⟩
    have hnb'_c := pat_reflect hR h1ce he'e hPb'
    have hs_c := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_left hR hcd h2cd) hnb'_c
    set s0 : FTm := appTm (.node coords b' .nil) (.zeroNode .nil .nil)
    obtain ⟨z, hzc, hCz⟩ := iterDiag_cofinal hR hSec hs_c m u huc
    have hs0_val : val s0 = deriv (fun α => Sec r' h α 0) (val b') + 1 := by
      rw [val_appTm, val, val, val, val, F, opow_zero, add_zero, add_zero, hval_c]
    refine ⟨iterDiag pref t j' r' m s0, z, ?_, ?_, hzc.trans hcy, hCz⟩
    · have hmono : deriv (fun α => Sec r' h α 0) ν + 1 ≤ val s0 := by
        rw [hs0_val]
        exact add_le_add_left ((isNormal_deriv (fun α => Sec r' h α 0)).monotone hνb') 1
      have hiter : ∀ i : ℕ, (fun α => Sec r' h α 0)^[i] (deriv (fun α => Sec r' h α 0) ν + 1) ≤
          (fun α => Sec r' h α 0)^[i] (val s0) := by
        intro i; induction i with
        | zero => exact hmono
        | succ i ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact hdiag.monotone ih
      exact hm.le.trans ((hiter m).trans (val_iterDiag_le pref t j' r' s0 m))
    · have hs0_lt : val s0 < V F (valCoords coords) (val b) := by
        rw [hs0_val, ← hval_c]
        exact add_one_lt_V_split pref (Or.inr (Nat.succ_pos j')) (r' + 1) hb'b
      exact val_iterDiag_lt pref t j' r' hx_opow hx_fix hs0_lt m

/-- Case 4 (`m = m' + 1, j = 0, t ≠ .nil`): limit section at higher arity `m' + 1 ≥ 1`. -/
theorem dom_msucc_lim (hR : presents (· ≤ 2) false rows)
    {pref : List (FTm × ℕ)} {t : FTm} (ht : t ≠ .nil) {m' : ℕ} {b r : FTm} {u c d e y : Ord}
    (huc : u < c)
    (hPB : PatBase rows (pref ++ (t, 0) :: List.replicate (m' + 1) (.nil, 0)) c d)
    (hCb : Cov rows b d e) (h1ce : rows 1 c e) (hCr : Cov rows r e y)
    (iht : ∀ {x₀ y₀ : Ord}, Cov rows t x₀ y₀ →
      ∀ α < val t, ∃ s z, α ≤ val s ∧ val s < val t ∧ z < y₀ ∧ Cov rows s x₀ z)
    (ihb : ∀ β < val b, ∃ s z, β ≤ val s ∧ val s < val b ∧ z < e ∧ Cov rows s d z)
    {β : Ord} (hβ : β < V F (valCoords (pref ++ (t, 0) :: List.replicate (m' + 1) (.nil, 0))) (val b)) :
    ∃ s z, β ≤ val s ∧
      val s < V F (valCoords (pref ++ (t, 0) :: List.replicate (m' + 1) (.nil, 0))) (val b) ∧
      z < y ∧ Cov rows s u z := by
  let coords := pref ++ (t, 0) :: List.replicate (m' + 1) (.nil, 0)
  let Q := PatCoordsShift rows (m' + 2) (P rows 0) pref
  let g := baseOf F (valCoords pref) (m' + 2)
  have hgn : IsNormal g := baseOf_normal F_normal F_pos (valCoords pref) (m' + 2)
  have hgp : 0 < g 0 := baseOf_pos F_normal F_pos (valCoords pref) (m' + 2)
  have hQ_ex : Ex rows Q := PatCoordsShift.ex (P.ex 0) (P.lt (j := 0)) pref
  have hQ_lt : ∀ {x y}, Q x y → x < y := PatCoordsShift.lt (P.lt (j := 0))
  have hQ_r2 : ∀ {x y}, Q x y → rows 2 x y := PatCoordsShift.rowTwo (by omega) (P.rowTwo (j := 0))
  have hval_c : ∀ x, V F (valCoords coords) x = Sec (m' + 1) g (ω * val t) x := by
    intro x
    rw [valCoords_append, valCoords, valCoords_replicate_zero, V_append_eq]
    simp only [List.length_cons, List.length_replicate, V_cons, Nat.cast_zero, add_zero]
    have hs := sec_props (m' + 1) hgn hgp (ω * val t)
    exact congrFun (V_zeros hs.1 hs.2.1 (m' + 1)) x
  have hval_sub : ∀ (t' : FTm) (k : ℕ) (x : Ord),
      V F (valCoords (pref ++ (t', k) :: List.replicate (m' + 1) (.nil, 0))) x =
        Sec (m' + 1) g (ω * val t' + (k : Ord)) x := by
    intro t' k x
    rw [valCoords_append, valCoords, valCoords_replicate_zero, V_append_eq]
    simp only [List.length_cons, List.length_replicate, V_cons]
    have hs := sec_props (m' + 1) hgn hgp (ω * val t' + (k : Ord))
    exact congrFun (V_zeros hs.1 hs.2.1 (m' + 1)) x
  have hPS1 : PatSucc rows (PatSecLim rows (m' + 1) Q (Cov rows t)) 1 c d := by
    have h1 : PatBase rows coords = PatSec rows (m' + 1) Q t (Cov rows t) 0 :=
      PatBase_split pref t 0 (m' + 1)
    rw [h1] at hPB
    cases t with
    | nil => exact (ht rfl).elim
    | zeroNode _ _ => exact hPB
    | node _ _ _ => exact hPB
  obtain ⟨⟨x, ⟨γ, hCS, hCt, h1γx⟩, hxd⟩, h2cd⟩ := hPS1
  obtain ⟨b₁, hQb₁, hCh⟩ := (ChainStepN_succ_iff m' c γ).1 hCS
  have hcb₁ : c < b₁ := hQ_lt hQb₁
  have hb₁x : b₁ < x := (Chain.lt hCh).trans_le (Cov.le t hCt)
  have hb₁d : b₁ < d := hb₁x.trans hxd
  have hcd : c < d := hcb₁.trans hb₁d
  have h1cd : rows 1 c d := rowOne_of_rowTwo hR h2cd
  have h1cb₁ : rows 1 c b₁ := rowOne_of_rowTwo hR (hQ_r2 hQb₁)
  have hcy : c < y := (hcd.trans_le (Cov.le b hCb)).trans_le (Cov.le r hCr)
  have hlam : IsSuccLimit (ω * val t) := isSuccLimit_mul_left isSuccLimit_omega0 (val_pos_of_ne_nil ht)
  rw [hval_c] at hβ
  have hξ_lt : ∀ {t' : FTm}, val t' < val t → ∀ k : ℕ, ω * val t' + (k : Ord) < ω * val t := by
    intro t' ht' k
    calc ω * val t' + (k : Ord) < ω * val t' + ω := (add_lt_add_iff_left _).2 (natCast_lt_omega0 k)
      _ = ω * (val t' + 1) := by rw [mul_add_one]
      _ ≤ ω * val t := mul_le_mul_right (Order.add_one_le_of_lt ht') ω
  rcases sec_limit_split (m' + 1) hgn hgp hlam (val b) β hβ with
      ⟨ξ, hξ, hβξ⟩ | ⟨ν, hν, ξ, hξ, hβξ⟩
  · obtain ⟨α', hα', k, rfl⟩ := lt_omega0_mul_split hξ
    obtain ⟨t', x', hα't', ht't, hx'x, hCt'⟩ := iht hCt α' hα'
    have hSec' := patSec_succ_at_base hR hQ_ex hQ_lt hQ_r2 hQb₁ hCh h1γx hx'x hCt' k
    have hPB' : PatBase rows (pref ++ (t', k) :: List.replicate (m' + 1) (.nil, 0)) c b₁ := by
      rw [PatBase_split pref t' k (m' + 1)]; exact hSec'
    have hP' : Pat rows (pref ++ (t', k) :: List.replicate (m' + 1) (.nil, 0)) .nil c b₁ :=
      ⟨⟨b₁, hPB', le_rfl⟩, h1cb₁⟩
    obtain ⟨z, hzc, hCz⟩ := pat_reflect hR h1cd hb₁d hP' u huc
    refine ⟨.node (pref ++ (t', k) :: List.replicate (m' + 1) (.nil, 0)) .nil .nil, z, ?_, ?_,
      hzc.trans hcy, hCz⟩
    · simp only [val, add_zero, hval_sub]
      exact hβξ.le.trans (sec_le_of_le (m' + 1) hgn hgp
        (add_le_add_left (mul_le_mul_right hα't' ω) (k : Ord)) 0)
    · simp only [val, add_zero]
      rw [hval_sub, hval_c]
      calc Sec (m' + 1) g (ω * val t' + (k : Ord)) 0
          < Sec (m' + 1) g (ω * val t' + (k : Ord)) (Sec (m' + 1) g (ω * val t) (val b)) :=
            (sec_normal (m' + 1) hgn hgp _).strictMono
              ((sec_pos (m' + 1) hgn hgp _).trans_le
                ((sec_normal (m' + 1) hgn hgp _).monotone zero_le))
        _ = Sec (m' + 1) g (ω * val t) (val b) :=
            sec_fix_of_lt (m' + 1) hgn hgp (hξ_lt ht't k) (val b)
  · obtain ⟨α', hα', k, rfl⟩ := lt_omega0_mul_split hξ
    obtain ⟨t', x', hα't', ht't, hx'x, hCt'⟩ := iht hCt α' hα'
    have hSec' := patSec_succ_at_base hR hQ_ex hQ_lt hQ_r2 hQb₁ hCh h1γx hx'x hCt' k
    have hPB' : PatBase rows (pref ++ (t', k) :: List.replicate (m' + 1) (.nil, 0)) c b₁ := by
      rw [PatBase_split pref t' k (m' + 1)]; exact hSec'
    obtain ⟨b₂, e₂, hνb₂, hb₂b, he₂e, hCb₂⟩ := ihb ν hν
    have h1ce₂ : rows 1 c e₂ :=
      rowOne_between hR (by decide) (hcd.le.trans (Cov.le b₂ hCb₂)) he₂e.le h1ce
    have hPb₂ : Pat rows coords b₂ c e₂ := ⟨⟨d, hPB, hCb₂⟩, h1ce₂⟩
    have hnb₂_c := pat_reflect hR h1ce he₂e hPb₂
    have hs_c := cov_add_one_cofinal hR (isSuccLimit_of_rowTwo_left hR hcd h2cd) hnb₂_c
    set s0 : FTm := appTm (.node coords b₂ .nil) (.zeroNode .nil .nil)
    obtain ⟨z₁, hz₁d, hCs0⟩ := (Cov.ex s0).lift hR h2cd hs_c b₁ hb₁d
    have h1cz₁ : rows 1 c z₁ :=
      rowOne_between hR (by decide) (hcb₁.le.trans (Cov.le s0 hCs0)) hz₁d.le h1cd
    have hP' : Pat rows (pref ++ (t', k) :: List.replicate (m' + 1) (.nil, 0)) s0 c z₁ :=
      ⟨⟨b₁, hPB', hCs0⟩, h1cz₁⟩
    obtain ⟨z, hzc, hCz⟩ := pat_reflect hR h1cd hz₁d hP' u huc
    have hs0_val : val s0 = Sec (m' + 1) g (ω * val t) (val b₂) + 1 := by
      rw [val_appTm, val, val, val, val, F, opow_zero, add_zero, add_zero, hval_c]
    refine ⟨.node (pref ++ (t', k) :: List.replicate (m' + 1) (.nil, 0)) s0 .nil, z, ?_, ?_,
      hzc.trans hcy, hCz⟩
    · rw [val, val, add_zero, hval_sub]
      have h1 : Sec (m' + 1) g (ω * val t) ν + 1 ≤ val s0 := by
        rw [hs0_val]
        exact add_le_add_left ((sec_normal (m' + 1) hgn hgp _).monotone hνb₂) 1
      calc β ≤ Sec (m' + 1) g (ω * α' + (k : Ord)) (Sec (m' + 1) g (ω * val t) ν + 1) := hβξ.le
        _ ≤ Sec (m' + 1) g (ω * val t' + (k : Ord)) (Sec (m' + 1) g (ω * val t) ν + 1) :=
            sec_le_of_le (m' + 1) hgn hgp (add_le_add_left (mul_le_mul_right hα't' ω) (k : Ord)) _
        _ ≤ Sec (m' + 1) g (ω * val t' + (k : Ord)) (val s0) :=
            (sec_normal (m' + 1) hgn hgp _).monotone h1
    · rw [val, val, add_zero, hval_sub, hval_c]
      have hs0_lt : val s0 < Sec (m' + 1) g (ω * val t) (val b) := by
        rw [hs0_val, ← hval_c, ← hval_c]
        exact add_one_lt_V_split pref (Or.inl ht) (m' + 1) hb₂b
      calc Sec (m' + 1) g (ω * val t' + (k : Ord)) (val s0)
          < Sec (m' + 1) g (ω * val t' + (k : Ord)) (Sec (m' + 1) g (ω * val t) (val b)) :=
            (sec_normal (m' + 1) hgn hgp _).strictMono hs0_lt
        _ = Sec (m' + 1) g (ω * val t) (val b) :=
            sec_fix_of_lt (m' + 1) hgn hgp (hξ_lt ht't k) (val b)

private theorem sizeOf_lt_list_of_mem {t : FTm} {j : ℕ} :
    ∀ {l : List (FTm × ℕ)}, (t, j) ∈ l → sizeOf t < sizeOf l
  | [], h => absurd h List.not_mem_nil
  | p :: rest, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; omega
    · have ih := sizeOf_lt_list_of_mem hmem
      simp only [List.cons.sizeOf_spec]; omega

/-- **Unified domination theorem for `FTm`:**
If `Cov rows t u y`, then for every `α < val t`, there exist `s : FTm` and
`z < y` with `α ≤ val s < val t` and `Cov rows s u z`. -/
theorem dom (hR : presents (· ≤ 2) false rows) :
    ∀ (t : FTm) {u y : Ord}, Cov rows t u y →
      ∀ α < val t, ∃ s z, α ≤ val s ∧ val s < val t ∧ z < y ∧ Cov rows s u z
  | .nil, _, _, _, α, hα => absurd hα (not_lt.2 zero_le)
  | .zeroNode b r, u, y, hCov, α, hα => by
    obtain ⟨z₁, ⟨x, hux, hCb, h1xz₁⟩, hCr⟩ := hCov
    rcases lt_add_cases hα with hβ | ⟨γ, hγ, rfl⟩
    · obtain ⟨s, z, hαs, hs, hzy, hCs⟩ :=
        dom_zeroNode hR hux hCb h1xz₁ hCr (fun β hβ => dom hR b hCb β hβ) hβ
      exact ⟨s, z, hαs, hs.trans_le le_self_add, hzy, hCs⟩
    · obtain ⟨s, z, hγs, hsr, hzy, hCs⟩ := dom hR r hCr γ hγ
      refine ⟨.zeroNode b s, z, ?_, ?_, hzy, z₁, ⟨x, hux, hCb, h1xz₁⟩, hCs⟩
      · simp only [val]; exact add_le_add_right hγs _
      · simp only [val]; exact (add_lt_add_iff_left _).2 hsr
  | .node coords b r, u, y, hCov, α, hα => by
    obtain ⟨e, ⟨c, huc, ⟨d, hPB, hCb⟩, h1ce⟩, hCr⟩ := hCov
    have hcd : c < d := PatBase.lt hPB
    have hcy : c ≤ y := (hcd.le.trans (Cov.le b hCb)).trans (Cov.le r hCr)
    have ihb : ∀ β < val b, ∃ s z, β ≤ val s ∧ val s < val b ∧ z < e ∧ Cov rows s d z :=
      fun β hβ => dom hR b hCb β hβ
    rcases lt_add_cases hα with hβ | ⟨γ, hγ, rfl⟩
    · rcases coords_split coords with hzero | ⟨pref, t, j, m, hpos, hcoords⟩
      · -- All coordinates are `(.nil, 0)`: `V F (replicate n 0) (val b) = F (val b) = ω ^ val b`
        have hval_eq : ∀ s : FTm, V F (valCoords coords) (val s) = (ω : Ord) ^ val s := fun s => by
          rw [hzero, valCoords_replicate_zero]
          exact congrFun (V_zeros F_normal F_pos coords.length) (val s)
        rw [hval_eq b] at hβ
        rcases Ordinal.zero_or_succ_or_isSuccLimit (val b) with hb0 | ⟨α₀, hα₀⟩ | hblim
        · rw [hb0, opow_zero] at hβ
          have hβ0 : α = 0 := Order.lt_one_iff.1 hβ
          subst hβ0
          refine ⟨.nil, u, le_rfl, ?_, huc.trans_le hcy, le_rfl⟩
          rw [val, val, hval_eq b, hb0, opow_zero]
          exact zero_lt_one.trans_le le_self_add
        · rw [← hα₀, opow_succ] at hβ
          have hα₀_lt : α₀ < val b := by rw [← hα₀]; exact Order.lt_succ α₀
          obtain ⟨s, z, hα₀s, hsb, hze, hCs⟩ := ihb α₀ hα₀_lt
          have hs_eq : val s = α₀ := le_antisymm (Order.le_of_lt_succ (by rwa [hα₀])) hα₀s
          have h1cz : rows 1 c z :=
            rowOne_between hR (by decide) (hcd.le.trans (Cov.le s hCs)) hze.le h1ce
          have hcof : ∀ w < c, ∃ z' < c, Cov rows (.node coords s .nil) w z' :=
            pat_reflect hR h1ce hze ⟨⟨d, hPB, hCs⟩, h1cz⟩
          have hβ_lt : α < (ω : Ord) ^ α₀ * ω := hβ
          rw [(isNormal_mul_right (opow_pos α₀ omega0_pos)).apply_of_isSuccLimit isSuccLimit_omega0] at hβ_lt
          obtain ⟨⟨n, hn⟩, hβn⟩ := Ordinal.lt_iSup_iff.1 hβ_lt
          obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hn
          obtain ⟨z', hz'c, hCz'⟩ := Cov_repTm_cofinal hcof k huc
          refine ⟨repTm k (.node coords s .nil), z', ?_, ?_, hz'c.trans_le hcy, hCz'⟩
          · rw [val_repTm, val, val, add_zero, hval_eq s, hs_eq]; exact hβn.le
          · rw [val_repTm, val, val, val, add_zero, hval_eq s, hval_eq b, hs_eq]
            calc (ω : Ord) ^ α₀ * (k : Ord) < (ω : Ord) ^ α₀ * ω :=
                  (isNormal_mul_right (opow_pos α₀ omega0_pos)).strictMono (natCast_lt_omega0 k)
              _ = (ω : Ord) ^ val b := by rw [← hα₀, opow_succ]
              _ ≤ (ω : Ord) ^ val b + val r := le_self_add
        · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hblim] at hβ
          obtain ⟨α₀, hβα₀⟩ := Ordinal.lt_iSup_iff.1 hβ
          obtain ⟨s, z, hα₀s, hsb, hze, hCs⟩ := ihb α₀.1 α₀.2
          have h1cz : rows 1 c z :=
            rowOne_between hR (by decide) (hcd.le.trans (Cov.le s hCs)) hze.le h1ce
          obtain ⟨z', hz'c, hCz'⟩ := pat_reflect hR h1ce hze ⟨⟨d, hPB, hCs⟩, h1cz⟩ u huc
          refine ⟨.node coords s .nil, z', ?_, ?_, hz'c.trans_le hcy, hCz'⟩
          · simp only [val, add_zero, hval_eq s]
            exact hβα₀.le.trans ((isNormal_opow one_lt_omega0).monotone hα₀s)
          · simp only [val, add_zero, hval_eq s, hval_eq b]
            exact ((isNormal_opow one_lt_omega0).strictMono hsb).trans_le le_self_add
      · have ht_lt : sizeOf t < 1 + sizeOf coords + sizeOf b + sizeOf r := by
          have hmem : (t, j) ∈ coords := by
            rw [hcoords]; exact List.mem_append_right _ (List.mem_cons_self ..)
          have h1 := sizeOf_lt_list_of_mem hmem
          omega
        have iht : ∀ {x₀ y₀ : Ord}, Cov rows t x₀ y₀ →
            ∀ α' < val t, ∃ s z, α' ≤ val s ∧ val s < val t ∧ z < y₀ ∧ Cov rows s x₀ z :=
          fun hCt α' hα' => dom hR t hCt α' hα'
        subst hcoords
        cases m with
        | zero =>
          cases j with
          | zero =>
            have ht : t ≠ .nil := hpos.resolve_right (by omega)
            obtain ⟨s, z, hβs, hs, hzy, hCs⟩ :=
              dom_m0_lim hR ht huc hPB hCb h1ce hCr iht ihb hβ
            exact ⟨s, z, hβs, hs.trans_le le_self_add, hzy, hCs⟩
          | succ j' =>
            obtain ⟨s, z, hβs, hs, hzy, hCs⟩ :=
              dom_m0_succ hR huc hPB hCb h1ce hCr ihb hβ
            exact ⟨s, z, hβs, hs.trans_le le_self_add, hzy, hCs⟩
        | succ m' =>
          cases j with
          | zero =>
            have ht : t ≠ .nil := hpos.resolve_right (by omega)
            obtain ⟨s, z, hβs, hs, hzy, hCs⟩ :=
              dom_msucc_lim hR ht huc hPB hCb h1ce hCr iht ihb hβ
            exact ⟨s, z, hβs, hs.trans_le le_self_add, hzy, hCs⟩
          | succ j' =>
            obtain ⟨s, z, hβs, hs, hzy, hCs⟩ :=
              dom_msucc_succ hR huc hPB hCb h1ce hCr ihb hβ
            exact ⟨s, z, hβs, hs.trans_le le_self_add, hzy, hCs⟩
    · obtain ⟨s, z, hγs, hsr, hzy, hCs⟩ := dom hR r hCr γ hγ
      refine ⟨.node coords b s, z, ?_, ?_, hzy, e, ⟨c, huc, ⟨d, hPB, hCb⟩, h1ce⟩, hCs⟩
      · simp only [val]; exact add_le_add_right hγs _
      · simp only [val]; exact (add_lt_add_iff_left _).2 hsr
termination_by t => sizeOf t

/-! ### 6. Rank divisibility, `iterSvo`, and unconditional `smallVeblenOrdinal ≤ canonicalAnswer 2` -/

/-- Ordinal-value rank theorem: if `Cov rows t x y` and `rows 1 x y`, then `ω ^ val t ∣ x`. -/
theorem rank (hR : presents (· ≤ 2) false rows) :
    ∀ (t : FTm) {x y : Ord}, Cov rows t x y → rows 1 x y → (ω : Ord) ^ val t ∣ x := by
  intro t
  induction hα : val t using WellFoundedLT.induction generalizing t with
  | _ α ih =>
    intro x y hCov h1xy
    refine opow_dvd_of_forall_lt fun β hβ => ?_
    rw [← hα] at hβ
    obtain ⟨s, z, hβs, hst, hzy, hCs⟩ := dom hR t hCov β hβ
    have h1xz : rows 1 x z := rowOne_between hR (by decide) (Cov.le s hCs) hzy.le h1xy
    have hdiv_step : ∀ u < x, ∃ v, u < v ∧ v < x ∧ (ω : Ord) ^ val s ∣ v := by
      intro u hu
      have hEx : Ex rows (fun a w => ∃ x', a < x' ∧ Cov rows s x' w ∧ rows 1 x' w) :=
        Ex.lt.comp ((Cov.ex s).guard (k := 1) (by decide)) (fun _ _ h => Cov.le s h.1)
      obtain ⟨w, hwx, x', hux', hCs', h1x'w⟩ :=
        hEx.reflect hR h1xy hu ⟨z, hzy, x, hu, hCs, h1xz⟩
      exact ⟨x', hux', (Cov.le s hCs').trans_lt hwx, ih (val s) (hα ▸ hst) s rfl hCs' h1x'w⟩
    have hsucc_dvd : (ω : Ord) ^ (val s + 1) ∣ x := opow_succ_dvd_of_cofinal hdiv_step
    exact (opow_dvd_opow ω (add_le_add_left hβs 1)).trans hsucc_dvd

/-- κ-index rank theorem: if `x < coreBound`, `Cov rows t x y`, and `rows 1 x y`, then
`ω ^ val t ∣ idxBelow x`. -/
theorem rank_idx (hR : presents (· ≤ 2) false rows) :
    ∀ (t : FTm) {x y : Ord}, x < coreBound → Cov rows t x y → rows 1 x y →
      (ω : Ord) ^ val t ∣ idxBelow x := by
  intro t
  induction hα : val t using WellFoundedLT.induction generalizing t with
  | _ α ih =>
    intro x y hx hC h1
    rw [← hα]
    refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun ξ hξ => ?_
    obtain ⟨w, hwx, hξw⟩ := exists_lt_of_lt_idxBelow hξ
    have hw_lt_rx : w.1 < root (rows 1) x := lt_root_of_canonical_lt hR hwx
    obtain ⟨s, z, hβs, hsα, hzy, hCs⟩ := dom hR t hC β hβ
    have h1xz : rows 1 x z := rowOne_between hR (by decide) (Cov.le s hCs) hzy.le h1
    have h1ry : rows 1 (root (rows 1) x) y := (laws hR).trans (root_mem (laws hR) x) h1
    obtain ⟨z', hz'r, x', hwx', hCx', h1x'z'⟩ :=
      wrap_reflect_at hR h1ry (root_le (laws hR) x) hzy hCs h1xz w.1 hw_lt_rx
    have hx'_lt_rx : x' < root (rows 1) x := (Cov.le s hCx').trans_lt hz'r
    have hx'_cb : x' < coreBound := (hx'_lt_rx.trans_le (root_le (laws hR) x)).trans hx
    refine ⟨idxBelow x', hξw.trans_le (succ_valueIndex_le_idxBelow hwx'),
      idxBelow_lt_of_lt_root hR hx hx'_lt_rx, ?_⟩
    exact (opow_dvd_opow ω hβs).trans (ih (val s) (hα ▸ hsα) s rfl hx'_cb hCx' h1x'z')

/-- Iterating `zeroNode · .nil` `n` times (for `d = 0`, `svoStep 0 = ε₀`). -/
def iterZero : ℕ → FTm
  | 0 => .nil
  | n + 1 => .zeroNode (iterZero n) .nil

theorem val_iterZero : ∀ n : ℕ, val (iterZero n) = F^[n] 0
  | 0 => rfl
  | n + 1 => by
    rw [iterZero, val, val, add_zero, Function.iterate_succ_apply', val_iterZero n]

theorem iterZero_cofinal (hR : presents (· ≤ 2) false rows) {c b : Ord}
    (hCh : Chain rows 0 c b) :
    ∀ (n : ℕ) (u : Ord), u < c → ∃ z < c, Cov rows (iterZero n) u z
  | 0, u, hu => ⟨u, hu, le_rfl⟩
  | n + 1, u, hu => by
    have ⟨hcb, h2cb⟩ := hCh
    have h1cb : rows 1 c b := rowOne_of_rowTwo hR h2cb
    have ih := iterZero_cofinal hR hCh n
    obtain ⟨z, hzb, hCz⟩ := (Cov.ex (iterZero n)).lift hR h2cb ih c hcb
    have h1cz : rows 1 c z := rowOne_between hR (by decide) (Cov.le _ hCz) hzb.le h1cb
    obtain ⟨z', hz'c, x', hux', hCx', h1x'z'⟩ :=
      wrap_reflect_at hR h1cb le_rfl hzb hCz h1cz u hu
    exact ⟨z', hz'c, z', ⟨x', hux', hCx', h1x'z'⟩, le_rfl⟩

/-- Iterating `s ↦ .node ((s, 0) :: List.replicate d (.nil, 0)) .nil .nil` `n` times
(for `d + 1`, reaching `svoStep (d + 1) = deriv (fun α => Sec d F α 0) 0`). -/
def iterSvo (d : ℕ) : ℕ → FTm
  | 0 => .nil
  | n + 1 => .node ((iterSvo d n, 0) :: List.replicate d (.nil, 0)) .nil .nil

theorem val_iterSvo_ge (d : ℕ) :
    ∀ n : ℕ, (fun α => Sec d F α 0)^[n] 0 ≤ val (iterSvo d n)
  | 0 => le_rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', iterSvo, val, val, add_zero]
    have hval : V F (valCoords ((iterSvo d n, 0) :: List.replicate d (.nil, 0))) 0 =
        Sec d F (ω * val (iterSvo d n)) 0 := by
      rw [valCoords, valCoords_replicate_zero, V_cons, List.length_replicate, Nat.cast_zero, add_zero]
      have hs := sec_props d F_normal F_pos (ω * val (iterSvo d n))
      exact congrFun (V_zeros hs.1 hs.2.1 d) 0
    rw [hval]
    have hle : val (iterSvo d n) ≤ ω * val (iterSvo d n) := Ordinal.le_mul_right _ omega0_pos
    exact (sec_diag_normal d F_normal F_pos).monotone ((val_iterSvo_ge d n).trans hle)

/-- **Arbitrary-arity cofinal SVO iteration:**
Given `(Refl rows)^[2] (Chain rows d) c m`, `iterSvo d n` is `Cov`-cofinal below `c`
for every `n : ℕ`. -/
theorem iterSvo_cofinal (hR : presents (· ≤ 2) false rows) {d : ℕ} {c m : Ord}
    (hR2 : (Refl rows)^[2] (Chain rows d) c m) :
    ∀ (n : ℕ) (u : Ord), u < c → ∃ z < c, Cov rows (iterSvo d n) u z := by
  have hPat_eq : ∀ s' : FTm,
      PatBase rows ((s', 0) :: List.replicate d (.nil, 0)) =
        PatSec rows d (P rows 0) s' (Cov rows s') 0 := fun s' => by
    have h1 := PatBase_split (rows := rows) [] s' 0 d
    simpa [PatCoordsShift] using h1
  intro n
  induction n with
  | zero => intro u hu; exact ⟨u, hu, le_rfl⟩
  | succ n ih =>
    intro u hu
    let sn := iterSvo d n
    have hR2' : Refl rows (Refl rows (Chain rows d)) c m := hR2
    obtain ⟨α, β, huα, _, hβc, hRefl1, h1βc⟩ :=
      Refl.alt_reflect hR (Refl.ex (Chain.ex d)) (Refl.lt Chain.lt) hR2' hu
    obtain ⟨⟨γ, hChαγ, hγβ, h1γβ⟩, h2αβ⟩ := hRefl1
    have h1αβ : rows 1 α β := rowOne_of_rowTwo hR h2αβ
    cases d with
    | zero =>
      cases hsn : sn with
      | nil =>
        have hγc : γ < c := hγβ.trans hβc
        refine ⟨γ, hγc, γ, ⟨α, huα, ⟨γ, ?_, le_rfl⟩, P.rowOne hR hChαγ⟩, le_rfl⟩
        change PatBase rows ((sn, 0) :: List.replicate 0 (.nil, 0)) α γ
        rw [hsn, hPat_eq .nil]; exact hChαγ
      | zeroNode _ _ =>
        obtain ⟨z, hzc, hCz⟩ := ih γ (hγβ.trans hβc)
        obtain ⟨z', hz'β, hCz'⟩ := (Cov.ex sn).reflect hR h1βc hγβ ⟨z, hzc, hCz⟩
        have h1γz' : rows 1 γ z' := rowOne_between hR (by decide) (Cov.le sn hCz') hz'β.le h1γβ
        have h1αz' : rows 1 α z' := (laws hR).trans (P.rowOne hR hChαγ) h1γz'
        refine ⟨z', hz'β.trans hβc, z', ⟨α, huα, ⟨z', ?_, le_rfl⟩, h1αz'⟩, le_rfl⟩
        change PatBase rows ((sn, 0) :: List.replicate 0 (.nil, 0)) α z'
        rw [hsn, hPat_eq (.zeroNode _ _)]
        exact ⟨γ, hChαγ, hsn ▸ hCz', h1γz'⟩
      | node _ _ _ =>
        obtain ⟨z, hzc, hCz⟩ := ih γ (hγβ.trans hβc)
        obtain ⟨z', hz'β, hCz'⟩ := (Cov.ex sn).reflect hR h1βc hγβ ⟨z, hzc, hCz⟩
        have h1γz' : rows 1 γ z' := rowOne_between hR (by decide) (Cov.le sn hCz') hz'β.le h1γβ
        have h1αz' : rows 1 α z' := (laws hR).trans (P.rowOne hR hChαγ) h1γz'
        refine ⟨z', hz'β.trans hβc, z', ⟨α, huα, ⟨z', ?_, le_rfl⟩, h1αz'⟩, le_rfl⟩
        change PatBase rows ((sn, 0) :: List.replicate 0 (.nil, 0)) α z'
        rw [hsn, hPat_eq (.node _ _ _)]
        exact ⟨γ, hChαγ, hsn ▸ hCz', h1γz'⟩
    | succ d' =>
      cases hsn : sn with
      | nil =>
        obtain ⟨b₁, hP0, hCh⟩ := (ChainStepN_succ_iff d' α γ).1 hChαγ
        have hb₁c : b₁ < c := ((Chain.lt hCh).trans hγβ).trans hβc
        refine ⟨b₁, hb₁c, b₁, ⟨α, huα, ⟨b₁, ?_, le_rfl⟩, P.rowOne hR hP0⟩, le_rfl⟩
        change PatBase rows ((sn, 0) :: List.replicate (d' + 1) (.nil, 0)) α b₁
        rw [hsn, hPat_eq .nil]; exact hP0
      | zeroNode _ _ =>
        obtain ⟨z, hzc, hCz⟩ := ih γ (hγβ.trans hβc)
        obtain ⟨z', hz'β, hCz'⟩ := (Cov.ex sn).reflect hR h1βc hγβ ⟨z, hzc, hCz⟩
        have h1γz' : rows 1 γ z' := rowOne_between hR (by decide) (Cov.le sn hCz') hz'β.le h1γβ
        have hLim : PatSecLim rows (d' + 1) (P rows 0) (Cov rows (.zeroNode _ _)) α z' :=
          ⟨γ, hChαγ, hsn ▸ hCz', h1γz'⟩
        refine ⟨β, hβc, β, ⟨α, huα, ⟨β, ?_, le_rfl⟩, h1αβ⟩, le_rfl⟩
        change PatBase rows ((sn, 0) :: List.replicate (d' + 1) (.nil, 0)) α β
        rw [hsn, hPat_eq (.zeroNode _ _)]
        exact ⟨⟨z', hLim, hz'β⟩, h2αβ⟩
      | node _ _ _ =>
        obtain ⟨z, hzc, hCz⟩ := ih γ (hγβ.trans hβc)
        obtain ⟨z', hz'β, hCz'⟩ := (Cov.ex sn).reflect hR h1βc hγβ ⟨z, hzc, hCz⟩
        have h1γz' : rows 1 γ z' := rowOne_between hR (by decide) (Cov.le sn hCz') hz'β.le h1γβ
        have hLim : PatSecLim rows (d' + 1) (P rows 0) (Cov rows (.node _ _ _)) α z' :=
          ⟨γ, hChαγ, hsn ▸ hCz', h1γz'⟩
        refine ⟨β, hβc, β, ⟨α, huα, ⟨β, ?_, le_rfl⟩, h1αβ⟩, le_rfl⟩
        change PatBase rows ((sn, 0) :: List.replicate (d' + 1) (.nil, 0)) α β
        rw [hsn, hPat_eq (.node _ _ _)]
        exact ⟨⟨z', hLim, hz'β⟩, h2αβ⟩

/-- **Unconditional `svoStep d ∣ c` for every `(d + 2)`-point `<₂`-chain `Chain rows d c b`.** -/
theorem svoStep_dvd_chain (hR : presents (· ≤ 2) false rows) :
    ∀ (d : ℕ) {c b : Ord}, Chain rows d c b → svoStep d ∣ c
  | 0, c, b, hCh => by
    rw [← omega0_opow_svoStep 0]
    refine opow_dvd_of_forall_lt fun β hβ => ?_
    have h0_eq : svoStep 0 = ⨆ n : ℕ, F^[n] 0 := by
      rw [svoStep_eq_sec 0]
      change veblenWith F 1 0 = ⨆ n : ℕ, F^[n] 0
      rw [show (1 : Ord) = 0 + 1 by simp, veblenWith_add_one F_normal, veblenWith_zero,
        deriv_zero_right]
      exact le_antisymm (nfp_le fun n => le_ciSup bddAbove_of_small n)
        (ciSup_le fun n => le_of_forall_lt fun x hx => lt_nfp_iff.2 ⟨n, hx⟩)
    rw [h0_eq] at hβ
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hβ
    have ⟨hcb, h2cb⟩ := hCh
    have h1cb : rows 1 c b := rowOne_of_rowTwo hR h2cb
    obtain ⟨z, hzb, hCz⟩ := (Cov.ex (iterZero n)).lift hR h2cb (iterZero_cofinal hR hCh n) c hcb
    have h1cz : rows 1 c z := rowOne_between hR (by decide) (Cov.le _ hCz) hzb.le h1cb
    have hdiv : (ω : Ord) ^ val (iterZero n) ∣ c := rank hR (iterZero n) hCz h1cz
    have hle : β + 1 ≤ val (iterZero n) := by
      rw [val_iterZero]; exact Order.add_one_le_of_lt hn
    exact (opow_dvd_opow ω hle).trans hdiv
  | d + 1, c, b, hCh => by
    obtain ⟨m, _, hR2⟩ := Chain_refl2_prev hR hCh
    rw [← omega0_opow_svoStep (d + 1)]
    refine opow_dvd_of_forall_lt fun β hβ => ?_
    rw [svoStep_succ_eq_iSup d] at hβ
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hβ
    have hcm : c < m := Refl_iter_lt Chain.lt 2 hR2
    have h2cm : rows 2 c m := hR2.2
    have h1cm : rows 1 c m := rowOne_of_rowTwo hR h2cm
    obtain ⟨z, hzm, hCz⟩ := (Cov.ex (iterSvo d n)).lift hR h2cm (iterSvo_cofinal hR hR2 n) c hcm
    have h1cz : rows 1 c z := rowOne_between hR (by decide) (Cov.le _ hCz) hzm.le h1cm
    have hdiv : (ω : Ord) ^ val (iterSvo d n) ∣ c := rank hR (iterSvo d n) hCz h1cz
    have hle : β + 1 ≤ val (iterSvo d n) :=
      (Order.add_one_le_of_lt hn).trans (val_iterSvo_ge d n)
    exact (opow_dvd_opow ω hle).trans hdiv

/-- **Unconditional `svoStep d ≤ c` for every `(d + 2)`-point `<₂`-chain `Chain rows d c b`.** -/
theorem svoStep_le_chain (hR : presents (· ≤ 2) false rows) {d : ℕ} {c b : Ord}
    (hCh : Chain rows d c b) : svoStep d ≤ c :=
  Ordinal.le_of_dvd
    (isSuccLimit_of_rowTwo_left hR (Chain.lt hCh) (Chain.rowTwo hR hCh)).pos.ne'
    (svoStep_dvd_chain hR d hCh)

/-- **Unconditional `svoStep d ∣ idxBelow c` for every `(d + 2)`-point `<₂`-chain below `coreBound`.** -/
theorem svoStep_dvd_idxBelow_chain (hR : presents (· ≤ 2) false rows) :
    ∀ (d : ℕ) {c b : Ord}, c < coreBound → Chain rows d c b → svoStep d ∣ idxBelow c
  | 0, c, b, hc, hCh => by
    rw [← omega0_opow_svoStep 0]
    refine opow_dvd_of_forall_lt fun β hβ => ?_
    have h0_eq : svoStep 0 = ⨆ n : ℕ, F^[n] 0 := by
      rw [svoStep_eq_sec 0]
      change veblenWith F 1 0 = ⨆ n : ℕ, F^[n] 0
      rw [show (1 : Ord) = 0 + 1 by simp, veblenWith_add_one F_normal, veblenWith_zero,
        deriv_zero_right]
      exact le_antisymm (nfp_le fun n => le_ciSup bddAbove_of_small n)
        (ciSup_le fun n => le_of_forall_lt fun x hx => lt_nfp_iff.2 ⟨n, hx⟩)
    rw [h0_eq] at hβ
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hβ
    have ⟨hcb, h2cb⟩ := hCh
    have h1cb : rows 1 c b := rowOne_of_rowTwo hR h2cb
    obtain ⟨z, hzb, hCz⟩ := (Cov.ex (iterZero n)).lift hR h2cb (iterZero_cofinal hR hCh n) c hcb
    have h1cz : rows 1 c z := rowOne_between hR (by decide) (Cov.le _ hCz) hzb.le h1cb
    have hdiv : (ω : Ord) ^ val (iterZero n) ∣ idxBelow c := rank_idx hR (iterZero n) hc hCz h1cz
    have hle : β + 1 ≤ val (iterZero n) := by
      rw [val_iterZero]; exact Order.add_one_le_of_lt hn
    exact (opow_dvd_opow ω hle).trans hdiv
  | d + 1, c, b, hc, hCh => by
    obtain ⟨m, _, hR2⟩ := Chain_refl2_prev hR hCh
    rw [← omega0_opow_svoStep (d + 1)]
    refine opow_dvd_of_forall_lt fun β hβ => ?_
    rw [svoStep_succ_eq_iSup d] at hβ
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hβ
    have hcm : c < m := Refl_iter_lt Chain.lt 2 hR2
    have h2cm : rows 2 c m := hR2.2
    have h1cm : rows 1 c m := rowOne_of_rowTwo hR h2cm
    obtain ⟨z, hzm, hCz⟩ := (Cov.ex (iterSvo d n)).lift hR h2cm (iterSvo_cofinal hR hR2 n) c hcm
    have h1cz : rows 1 c z := rowOne_between hR (by decide) (Cov.le _ hCz) hzm.le h1cm
    have hdiv : (ω : Ord) ^ val (iterSvo d n) ∣ idxBelow c := rank_idx hR (iterSvo d n) hc hCz h1cz
    have hle : β + 1 ≤ val (iterSvo d n) :=
      (Order.add_one_le_of_lt hn).trans (val_iterSvo_ge d n)
    exact (opow_dvd_opow ω hle).trans hdiv

/-- **Unconditional `svoStep d ≤ idxBelow c` for every `(d + 2)`-point `<₂`-chain below `coreBound`.** -/
theorem svoStep_le_idxBelow_chain (hR : presents (· ≤ 2) false rows) {d : ℕ} {c b : Ord}
    (hc : c < coreBound) (hCh : Chain rows d c b) : svoStep d ≤ idxBelow c :=
  Ordinal.le_of_dvd
    (idxBelow_pos_of_pos
      (isSuccLimit_of_rowTwo_left hR (Chain.lt hCh) (Chain.rowTwo hR hCh)).pos).ne'
    (svoStep_dvd_idxBelow_chain hR d hc hCh)

/-! ### 7. Instantiation at `chainCode (d + 2)` and `smallVeblenOrdinal ≤ canonicalAnswer 2` -/

theorem exists_chain_of_chainValue (hR : presents (· ≤ 2) false rows) (d : ℕ) :
    ∃ c b : Ord, c < b ∧ b ≤ chainValue (d + 2) ∧ Chain rows d c b := by
  obtain ⟨⟨f, ⟨hf_mono, hf_rel⟩, _, hf_max⟩, -⟩ :=
    chainValue_spec hR (N := d + 2) (by omega)
  have hsz : size (chainCode (d + 2)) = d + 2 := chainCode_size (d + 2)
  have hstep : ∀ k : ℕ, (hk : k + 1 < d + 2) →
      Chain rows k (f ⟨0, by omega⟩) (f ⟨k + 1, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨hf_mono (show (⟨0, by omega⟩ : Fin (size (chainCode (d + 2)))) < ⟨1, by omega⟩ from
        Fin.mk_lt_mk.2 (by decide)), ?_⟩
      exact hf_rel 2 (by decide) ⟨0, by omega⟩ ⟨1, by omega⟩
        ((chainCode_second (by dsimp; omega) (by dsimp; omega)).2 (by dsimp; omega))
    | succ k ih =>
      intro hk
      refine ⟨f ⟨k + 1, by omega⟩, ih (by omega),
        hf_mono (show (⟨k + 1, by omega⟩ : Fin (size (chainCode (d + 2)))) < ⟨k + 2, by omega⟩ from
          Fin.mk_lt_mk.2 (by omega)), ?_⟩
      exact hf_rel 2 (by decide) ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩
        ((chainCode_second (by dsimp; omega) (by dsimp; omega)).2 (by dsimp; omega))
  have hCh : Chain rows d (f ⟨0, by omega⟩) (f ⟨d + 1, by omega⟩) := hstep d (by omega)
  exact ⟨f ⟨0, by omega⟩, f ⟨d + 1, by omega⟩, Chain.lt hCh,
    hf_max ⟨⟨d + 1, by omega⟩, rfl⟩, hCh⟩

/-- **For every `d : ℕ`, `svoStep d < V(chainCode (d + 2))`** unconditionally. -/
theorem svoStep_lt_chainValue (d : ℕ) : svoStep d < chainValue (d + 2) := by
  obtain ⟨c, b, hcb, hb, hCh⟩ := exists_chain_of_chainValue RnWilken313.presents_rows d
  exact (svoStep_le_chain RnWilken313.presents_rows hCh).trans_lt (hcb.trans_le hb)

/-- **For every `d : ℕ`, `svoStep d ≤ valueIndex (V(chainCode (d + 2)))`** unconditionally. -/
theorem svoStep_le_valueIndex_chain (d : ℕ) :
    svoStep d ≤ valueIndex (chainCanon (N := d + 2) (by omega)) := by
  obtain ⟨c, b, hcb, hb, hCh⟩ := exists_chain_of_chainValue RnWilken313.presents_rows d
  have hcv : c < chainValue (d + 2) := hcb.trans_le hb
  have hcb_bound : c < coreBound :=
    hcv.trans (canonical_lt_coreBound (chainCanon (N := d + 2) (by omega)))
  have hle := svoStep_le_idxBelow_chain RnWilken313.presents_rows hcb_bound hCh
  exact hle.trans
    ((idxBelow_mono hcv.le).trans_eq (idxBelow_eq_valueIndex (chainCanon (N := d + 2) (by omega))))

/-- **For every `d : ℕ`, `svoStep d < canonicalAnswer 2`** unconditionally. -/
theorem svoStep_lt_canonicalAnswer (d : ℕ) : svoStep d < canonicalAnswer 2 :=
  (svoStep_le_valueIndex_chain d).trans_lt (valueIndex_lt_answer (chainCanon (N := d + 2) (by omega)))

/-- **Unconditional Small Veblen Ordinal lower bound for `canonicalAnswer 2`:**
`smallVeblenOrdinal ≤ canonicalAnswer 2`. -/
theorem smallVeblenOrdinal_le_canonicalAnswer : smallVeblenOrdinal ≤ canonicalAnswer 2 := by
  rw [svo_eq_iSup]
  exact ciSup_le fun d => (svoStep_lt_canonicalAnswer d).le

/-- **Unconditional Small Veblen Ordinal lower bound for `unmarkedOrderType`:**
`smallVeblenOrdinal ≤ unmarkedOrderType`. -/
theorem smallVeblenOrdinal_le_unmarkedOrderType : smallVeblenOrdinal ≤ unmarkedOrderType := by
  rw [← RnCanonicalOrderTypeLaws.canonicalAnswer_two_eq_unmarkedOrderType]
  exact smallVeblenOrdinal_le_canonicalAnswer

#print axioms ex_alt_reflect
#print axioms ex_refl_fixed_source
#print axioms Refl_iter_of_rowTwo
#print axioms Step_iter_of_chain
#print axioms dom
#print axioms rank
#print axioms rank_idx
#print axioms iterSvo_cofinal
#print axioms svoStep_dvd_chain
#print axioms svoStep_le_chain
#print axioms svoStep_dvd_idxBelow_chain
#print axioms svoStep_le_idxBelow_chain
#print axioms svoStep_lt_chainValue
#print axioms svoStep_le_valueIndex_chain
#print axioms svoStep_lt_canonicalAnswer
#print axioms smallVeblenOrdinal_le_canonicalAnswer
#print axioms smallVeblenOrdinal_le_unmarkedOrderType

end LogicUnity.CrossRepo.RnSmallVeblenOrdinal

