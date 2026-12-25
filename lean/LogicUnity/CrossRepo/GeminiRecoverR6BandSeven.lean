import LogicUnity.CrossRepo.GeminiRecoverAtlasBridge
import LogicUnity.CrossRepo.GeminiRecoverTwoPoints

/-!
# RECOVER: Unconditional Stage-7 Rigidity on the `[σ, γ 3)` (`R6`) Band

Advances Row 12 of `BLOCKED-OPUS56.md` (Queue target `RECOVER` in `ROADMAP.md`) at stage
`n = 7` (`128` numerals, strict ceiling `γ 7`) by settling the entire `[σ, γ 3)` (`R6`) band
unconditionally across arbitrary limit ranks `o, o'` (in arbitrary universes `u, v`) and
arbitrary unrelated strong movers `z : Self ho`, `z' : Self ho'`:

1. **Universal Supremum Equivariance & Stage-7 Shifted Thresholds**:
   - `act_sup_of_strict_sup` and `act_mu_eq_mu_app : g(mu h) = mu (app g h)`,
   - `act_num_fifteen_mu : 15(mu z) = mu (num z 16)`,
   - `act_num_fifteen_gamma : ∀ m, 15(γ m) = gamma (num z 16) m`,
   - `act_num_sixteen_lt_act_num_fifteen_sigma : ∀ w < mu (num z 16), 16(w) < 15(sigma z)`.
2. **Pure-Kernel Verified `A_7` (`N = 128`) and `A_8` (`N = 256`, `a ≥ 15`) Tables**:
   - `a7_table_ok : checkTable 128 1 a7Tbl = true := by decide`,
   - `a8_table_ok : checkTable 256 15 a8Tbl = true := by decide`,
   - yielding exact equality `act (app (num a) (num b)) x = act (num (a7 a b)) x` strictly below `γ 7`,
   - `act_num_fifteen_gamma_three : 15(γ 3) = γ 7` and `gamma_shifted_sixteen_three : gamma (num z 16) 3 = γ 7`,
   - `act_num_three_mu4_eq_mu16 : 3(mu4 z) = mu (num z 16)`,
   - `mu16_lt_act_num_two_sigma : mu (num z 16) < 2(sigma z)`,
   - `gamma_seven_lt_act_z_sigma : γ 7 < z(sigma z)` and `act_z_lt_gamma_seven_iff : z(x) < γ 7 ↔ x < sigma z`.
3. **Unconditional Stage-7 `[σ, γ 3)` (`R6`) Atlas Rigidity**:
   - Every `x ∈ [sigma z, γ 3)` realizes the exact same 10-rank, 41-live-letter stage-7 signature
     `sigOfRank 7 rk7_R6`: `sig_seven_eq_rk7_R6`.
   - `r6BandAtlas_seven_eq_singleton : R6BandAtlas z 7 = {sigOfRank 7 rk7_R6}`.
   - `r6BandAtlas_seven_eq : R6BandAtlas z 7 = R6BandAtlas z' 7`.
   - `not_separating_in_R6_stage_seven`: no stage-7 separating point can lie in `[sigma z, γ 3)`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverR6BandSeven

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables
open AppDyadicCritical hiding sig
open RoadRecover DotRecoverFullActualOrbitIff DotRecoverFullOrbitAtlas DotRecoverFullOrbitAgeIff
open GeminiRecoverUnrelatedMovers2 hiding Letters Signature sig output Atlas
open GeminiRecoverAtlasBridge
open scoped Classical

universe u v

/-! ## Section 1. Universal Supremum Equivariance and Shifted Thresholds -/

section SupremumEquivariance

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "H" => horizon ho

private noncomputable abbrev k0 (g : Self ho) : Set.Iio o := (Alg).crit g
private noncomputable abbrev k1 (g : Self ho) : Set.Iio o := (Alg).act g (k0 g)
private noncomputable abbrev k2 (g : Self ho) : Set.Iio o := (Alg).act g (k1 g)

private theorem form_sup_upper :
    Form (o := o) (I := Fin 3) (J := Unit)
      (fun p y => ∀ i : Space o, belongs (y ()) i → objMem i (p 1) →
        ∃ w : Space o, Hierarchy.read (p 0) i = w ∧ objMem w (p 2)) := by
  apply Form.allObj
  apply Form.imp (Form.hold () (Sum.inr ()))
  apply Form.imp (Form.member (Sum.inr ()) (Sum.inl 1))
  apply Form.exObj
  apply Form.conj (Form.value (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inr ())) (Sum.inr ()))
  exact Form.member (Sum.inr ()) (Sum.inl (Sum.inl 2))

private theorem form_sup_cofinal :
    Form (o := o) (I := Fin 3) (J := Unit)
      (fun p y => ∀ u : Space o, belongs (y ()) u → objMem u (p 2) →
        ∃ i : Space o, belongs (y ()) i ∧ objMem i (p 1) ∧
          ∃ w : Space o, Hierarchy.read (p 0) i = w ∧ objMem u w) := by
  apply Form.allObj
  apply Form.imp (Form.hold () (Sum.inr ()))
  apply Form.imp (Form.member (Sum.inr ()) (Sum.inl 2))
  apply Form.exObj
  apply Form.conj (Form.hold () (Sum.inr ()))
  apply Form.conj (Form.member (Sum.inr ()) (Sum.inl (Sum.inl 1)))
  apply Form.exObj
  apply Form.conj (Form.value (Sum.inl (Sum.inl (Sum.inl 0))) (Sum.inl (Sum.inr ())) (Sum.inr ()))
  exact Form.member (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ())

/-- **Universal Supremum Equivariance**:
    if `s = sup_{y < b} h(y)` strictly, then `g(s) = sup_{w < g(b)} (app g h)(w)` strictly. -/
theorem act_sup_of_strict_sup (g h : Self ho) {b s : Set.Iio o}
    (hupper : ∀ y : Set.Iio o, y < b → (Alg).act h y < s)
    (hcof : ∀ u : Set.Iio o, u < s → ∃ y : Set.Iio o, y < b ∧ u < (Alg).act h y) :
    (∀ w : Set.Iio o, w < (Alg).act g b → (Alg).act ((Alg).app g h) w < (Alg).act g s) ∧
    (∀ u : Set.Iio o, u < (Alg).act g s →
      ∃ w : Set.Iio o, w < (Alg).act g b ∧ u < (Alg).act ((Alg).app g h) w) := by
  obtain ⟨a, ha⟩ := Horizon.code h.val b
  have hrep := Horizon.represented g.val h.val b a ha
  have hgb : g.val.val (levels o b) = levels o ((Alg).act g b) := (Horizon.point_index g.val b).symm
  have hgs : g.val.val (levels o s) = levels o ((Alg).act g s) := (Horizon.point_index g.val s).symm
  have h1base : ∀ i : Space o, belongs (hierarchy o) i → objMem i (levels o b) →
      ∃ w : Space o, Hierarchy.read a i = w ∧ objMem w (levels o s) := by
    intro i hi hib
    obtain ⟨y, rfl⟩ := in_hierarchy.mp hi
    have hyb : y < b := level_lt.mp hib
    have hread : Hierarchy.read a (levels o y) = levels o ((Alg).act h y) := by
      have hr := ha (levels o y) hib
      exact hr.trans (Horizon.point_index h.val y).symm
    exact ⟨levels o ((Alg).act h y), hread, level_lt.mpr (hupper y hyb)⟩
  have h2base : ∀ u : Space o, belongs (hierarchy o) u → objMem u (levels o s) →
      ∃ i : Space o, belongs (hierarchy o) i ∧ objMem i (levels o b) ∧
        ∃ w : Space o, Hierarchy.read a i = w ∧ objMem u w := by
    intro u hu hus
    obtain ⟨ξ, rfl⟩ := in_hierarchy.mp hu
    obtain ⟨y, hyb, hξy⟩ := hcof ξ (level_lt.mp hus)
    have hread : Hierarchy.read a (levels o y) = levels o ((Alg).act h y) := by
      have hr := ha (levels o y) (level_lt.mpr hyb)
      exact hr.trans (Horizon.point_index h.val y).symm
    exact ⟨levels o y, in_hierarchy.mpr ⟨y, rfl⟩, level_lt.mpr hyb,
      levels o ((Alg).act h y), hread, level_lt.mpr hξy⟩
  have h1t := (Strong.form g.prop form_sup_upper ![a, levels o b, levels o s]).mp h1base
  have h2t := (Strong.form g.prop form_sup_cofinal ![a, levels o b, levels o s]).mp h2base
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1t h2t
  constructor
  · intro w hw
    have hmem : objMem (levels o w) (g.val.val (levels o b)) := by rw [hgb]; exact level_lt.mpr hw
    obtain ⟨v, hvread, hvlt⟩ := h1t (levels o w) (in_hierarchy.mpr ⟨w, rfl⟩) hmem
    have hrepw : Hierarchy.read (g.val.val a) (levels o w) =
        levels o ((Alg).act ((Alg).app g h) w) := by
      have hr := hrep (levels o w) (level_lt.mpr hw)
      exact hr.trans (Horizon.point_index ((Alg).app g h).val w).symm
    rw [← hvread, hrepw, hgs] at hvlt
    exact level_lt.mp hvlt
  · intro u hu
    have hmem : objMem (levels o u) (g.val.val (levels o s)) := by rw [hgs]; exact level_lt.mpr hu
    obtain ⟨i, hi, hib, v, hvread, huv⟩ := h2t (levels o u) (in_hierarchy.mpr ⟨u, rfl⟩) hmem
    obtain ⟨w, rfl⟩ := in_hierarchy.mp hi
    rw [hgb] at hib
    have hwb : w < (Alg).act g b := level_lt.mp hib
    have hrepw : Hierarchy.read (g.val.val a) (levels o w) =
        levels o ((Alg).act ((Alg).app g h) w) := by
      have hr := hrep (levels o w) (level_lt.mpr hwb)
      exact hr.trans (Horizon.point_index ((Alg).app g h).val w).symm
    rw [← hvread, hrepw] at huv
    exact ⟨w, hwb, level_lt.mp huv⟩

/-- **Exact `mu`-equivariance**: `g(mu h) = mu (app g h)` for all strong movers `g, h`. -/
theorem act_mu_eq_mu_app (g h : Self ho) :
    (Alg).act g (mu h) = mu ((Alg).app g h) := by
  have hk1 : (Alg).act g (k1 h) = k1 ((Alg).app g h) := by
    change (Alg).act g ((Alg).act h ((Alg).crit h)) =
      (Alg).act ((Alg).app g h) ((Alg).crit ((Alg).app g h))
    rw [(Alg).crit_app, (Alg).act_app]
  obtain ⟨hup, hcof⟩ := act_sup_of_strict_sup g h (b := k1 h) (s := mu h)
    (fun y hy => act_z_lt_mu h hy)
    (fun u hu => lt_mu_exists h hu)
  rw [hk1] at hup hcof
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    obtain ⟨w, hw, hlt'⟩ := hcof (mu ((Alg).app g h)) hlt
    exact hlt'.not_ge (act_z_le_mu ((Alg).app g h) hw)
  · by_contra! hlt
    obtain ⟨w, hw, hlt'⟩ := lt_mu_exists ((Alg).app g h) hlt
    exact hlt'.not_ge (hup w hw).le

theorem act_num_three_mu (z : Self ho) :
    (Alg).act (num (Alg) z 3) (mu z) = mu4 z :=
  act_mu_eq_mu_app (num (Alg) z 3) z

noncomputable abbrev mu3 (z : Self ho) : Set.Iio o := mu (num (Alg) z 3)

theorem act_num_two_mu (z : Self ho) :
    (Alg).act (num (Alg) z 2) (mu z) = mu3 z :=
  act_mu_eq_mu_app (num (Alg) z 2) z

noncomputable abbrev mu16 (z : Self ho) : Set.Iio o := mu (num (Alg) z 16)

/-- Exact identity `15(mu z) = mu (num z 16)`. -/
theorem act_num_fifteen_mu (z : Self ho) :
    (Alg).act (num (Alg) z 15) (mu z) = mu16 z :=
  act_mu_eq_mu_app (num (Alg) z 15) z

theorem mu4_lt_mu3 (z : Self ho) : mu4 z < mu3 z := by
  rw [← act_num_three_mu z]
  have hc2 : (Alg).crit (num (Alg) z 2) = k1 z := by
    change (Alg).crit ((Alg).app z z) = (Alg).act z ((Alg).crit z)
    exact (Alg).crit_app z z
  have hc3 : (Alg).crit (num (Alg) z 3) = k0 z := by
    change (Alg).crit ((Alg).app (num (Alg) z 2) z) = k0 z
    rw [(Alg).crit_app]
    exact (Alg).crit_fix (num (Alg) z 2) (k0 z) (by rw [hc2]; exact (Alg).crit_lt z)
  have hk1 : (Alg).act (num (Alg) z 3) ((Alg).crit (num (Alg) z 3)) = k2 z := by
    rw [hc3]
    change (Alg).act ((Alg).app (num (Alg) z 2) z) (k0 z) = k2 z
    have hfix : (Alg).act (num (Alg) z 2) (k0 z) = k0 z :=
      (Alg).crit_fix (num (Alg) z 2) (k0 z) (by rw [hc2]; exact (Alg).crit_lt z)
    conv_lhs => rw [← hfix]
    rw [(Alg).act_app]
    change (Alg).act ((Alg).app z z) ((Alg).act z (k0 z)) = k2 z
    rw [(Alg).act_app]
  exact act_z_lt_mu (num (Alg) z 3) (show mu z < (Alg).act (num (Alg) z 3) ((Alg).crit (num (Alg) z 3)) by
    rw [hk1]; exact mu_lt_k2 z)

theorem mu3_lt_act_z_mu (z : Self ho) : mu3 z < (Alg).act z (mu z) := by
  rw [← act_num_two_mu z]
  refine (self_app_lt_iff_not_mem_range z (mu z)).mpr ?_
  rintro ⟨u, hu⟩
  by_cases h : u < k1 z
  · exact (act_z_lt_mu z h).ne hu
  · push Not at h
    have hge : k2 z ≤ (Alg).act z u := ((Alg).act_strictMono z).monotone h
    rw [hu] at hge
    exact (mu_lt_k2 z).not_ge hge

theorem act_num_three_lt_act_num_two_sigma (z : Self ho) {w : Set.Iio o} (hw : w < mu3 z) :
    (Alg).act (num (Alg) z 3) w < (Alg).act (num (Alg) z 2) (sigma z) := by
  obtain ⟨hup, _⟩ := act_sup_of_strict_sup (num (Alg) z 2) z (b := mu z) (s := sigma z)
    (fun y hy => act_z_lt_sigma z hy)
    (fun u hu => lt_sigma_exists z hu)
  rw [act_num_two_mu z] at hup
  exact hup w hw

theorem act_num_two_lt_act_z_sigma (z : Self ho) {w : Set.Iio o} (hw : w < (Alg).act z (mu z)) :
    (Alg).act (num (Alg) z 2) w < (Alg).act z (sigma z) := by
  obtain ⟨hup, _⟩ := act_sup_of_strict_sup z z (b := mu z) (s := sigma z)
    (fun y hy => act_z_lt_sigma z hy)
    (fun u hu => lt_sigma_exists z hu)
  exact hup w hw

/-- `15(sigma z)` strictly dominates `16(w)` for every `w < mu (num z 16)`. -/
theorem act_num_sixteen_lt_act_num_fifteen_sigma (z : Self ho) {w : Set.Iio o} (hw : w < mu16 z) :
    (Alg).act (num (Alg) z 16) w < (Alg).act (num (Alg) z 15) (sigma z) := by
  obtain ⟨hup, _⟩ := act_sup_of_strict_sup (num (Alg) z 15) z (b := mu z) (s := sigma z)
    (fun y hy => act_z_lt_sigma z hy)
    (fun u hu => lt_sigma_exists z hu)
  rw [act_num_fifteen_mu z] at hup
  exact hup w hw

/-- Exact left-distributivity shift: `15 · num z k = num (num z 16) k` for all `k ≥ 1`. -/
theorem app_num_fifteen_num (z : Self ho) :
    ∀ k, 1 ≤ k → (Alg).app (num (Alg) z 15) (num (Alg) z k) = num (Alg) (num (Alg) z 16) k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change (Alg).app (num (Alg) z 15) ((Alg).app (num (Alg) z (k + 1)) z) =
        (Alg).app (num (Alg) (num (Alg) z 16) (k + 1)) (num (Alg) z 16)
      rw [(Alg).ld, ih (by omega)]
      rfl

/-- Exact critical shift: `15(γ m) = gamma (num z 16) m` for every `m : ℕ`. -/
theorem act_num_fifteen_gamma (z : Self ho) (m : ℕ) :
    (Alg).act (num (Alg) z 15) (gamma (Alg) z m) = gamma (Alg) (num (Alg) z 16) m := by
  change (Alg).act (num (Alg) z 15) ((Alg).crit (num (Alg) z (2 ^ m))) =
    (Alg).crit (num (Alg) (num (Alg) z 16) (2 ^ m))
  rw [← (Alg).crit_app, app_num_fifteen_num z (2 ^ m) (Nat.one_le_two_pow)]

end SupremumEquivariance

/-! ## Section 2. Pure-Kernel Verified Laver Tables `A_7` (`N = 128`) and `A_8` (`N = 256`, `a ≥ 15`) -/

section LaverTablesA7A8

private inductive BTree (α : Type) where
  | leaf : BTree α
  | node : α → BTree α → BTree α → BTree α

private abbrev L {α : Type} : BTree α := .leaf
private abbrev N {α : Type} : α → BTree α → BTree α → BTree α := .node

private def BTree.get {α : Type} (d : α) : BTree α → ℕ → α
  | .leaf, _ => d
  | .node v l r, n =>
    if n == 0 then v
    else if n % 2 == 0 then l.get d (n / 2)
    else r.get d (n / 2)

private def tblLookup (M : ℕ) (tbl : BTree (ℕ × BTree ℕ)) (a b : ℕ) : ℕ :=
  if a == M then b
  else
    let entry := tbl.get (0, .leaf) a
    entry.2.get 0 ((b - 1) % entry.1 + 1)

private def allRangeGo (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, k => p k && allRangeGo p n (k + 1)

private def allRange (lo hi : ℕ) (p : ℕ → Bool) : Bool :=
  allRangeGo p (hi - lo) lo

private theorem allRange_spec {lo hi : ℕ} {p : ℕ → Bool}
    (h : allRange lo hi p = true) {k : ℕ} (hlo : lo ≤ k) (hhi : k < hi) :
    p k = true := by
  unfold allRange at h
  have hgo : ∀ m start, allRangeGo p m start = true →
      ∀ j, start ≤ j → j < start + m → p j = true := by
    intro m
    induction m with
    | zero => intro start _ j h1 h2; omega
    | succ m ih =>
      intro start hm j h1 h2
      unfold allRangeGo at hm
      simp only [Bool.and_eq_true] at hm
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · exact hm.1
      · exact ih (start + 1) hm.2 j (by omega) (by omega)
  exact hgo (hi - lo) lo h k hlo (by omega)

private def checkRow (M : ℕ) (tbl : BTree (ℕ × BTree ℕ)) (a : ℕ) : Bool :=
  let entry := tbl.get (0, .leaf) a
  let len := entry.1
  let row := entry.2
  decide (0 < len) &&
  decide (len ≤ M) &&
  (row.get 0 1 == a + 1) &&
  (row.get 0 len == M) &&
  allRange 1 (len + 1) (fun b =>
    let v := row.get 0 b
    decide (a < v) && decide (v ≤ M)) &&
  allRange 1 len (fun b =>
    row.get 0 (b + 1) == tblLookup M tbl (row.get 0 b) (a + 1))

private def checkTable (M lo : ℕ) (tbl : BTree (ℕ × BTree ℕ)) : Bool :=
  allRange lo M (checkRow M tbl)

private theorem checkTable_spec {M lo : ℕ} {tbl : BTree (ℕ × BTree ℕ)}
    (hlo_pos : 1 ≤ lo) (hlo_le : lo ≤ M) (hok : checkTable M lo tbl = true) :
    ∀ a b, lo ≤ a → a ≤ M → 1 ≤ b → b ≤ M → value M a b = tblLookup M tbl a b := by
  intro a
  suffices h : ∀ d a, M - a = d → lo ≤ a → a ≤ M →
      ∀ b, 1 ≤ b → b ≤ M → value M a b = tblLookup M tbl a b from
    fun b ha1 ha2 hb1 hb2 => h (M - a) a rfl ha1 ha2 b hb1 hb2
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a hd ha_lo ha_le b hb1 hb2
    rcases eq_or_lt_of_le ha_le with rfl | ha_lt
    · rw [(value_source a).top hb1 hb2]
      simp [tblLookup]
    · have hrow := allRange_spec hok ha_lo ha_lt
      unfold checkRow at hrow
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrow
      rcases hrow with ⟨⟨⟨⟨⟨hlen_pos, hlen_le⟩, hfirst⟩, hlast⟩, hbounds⟩, hstep⟩
      set entry := tbl.get (0, .leaf) a
      set len := entry.1
      set row := entry.2
      have hlookup_a : ∀ c, tblLookup M tbl a c = row.get 0 ((c - 1) % len + 1) := by
        intro c
        simp only [tblLookup, beq_iff_eq, Nat.ne_of_lt ha_lt, ↓reduceIte]
        rfl
      rw [hlookup_a b]
      induction b with
      | zero => omega
      | succ k ihb =>
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · rw [(value_source M).first (by omega) ha_lt]
          simpa using hfirst.symm
        · rw [(value_source M).next (by omega) ha_lt hk_pos (by omega)]
          rw [ihb hk_pos (by omega)]
          set r := (k - 1) % len + 1
          have hr1 : 1 ≤ r := by omega
          have hr_le : r ≤ len := by
            have := Nat.mod_lt (k - 1) hlen_pos; omega
          have hrb := allRange_spec hbounds hr1 (by omega : r < len + 1)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrb
          have hv_gt : a < row.get 0 r := hrb.1
          have hv_le : row.get 0 r ≤ M := hrb.2
          rw [ih (M - row.get 0 r) (by omega) (row.get 0 r) rfl (by omega) hv_le
              (a + 1) (by omega) (by omega)]
          rcases eq_or_lt_of_le hr_le with hr_eq | hr_lt
          · have hmod : k % len = 0 := by
              have hdiv := Nat.div_add_mod (k - 1) len
              have hkl : k = len * ((k - 1) / len + 1) := by
                have : (k - 1) % len = len - 1 := by omega
                rw [Nat.mul_add, Nat.mul_one]; omega
              rw [hkl, Nat.mul_mod_right]
            simp only [Nat.add_sub_cancel, hmod, zero_add]
            rw [hr_eq, hlast]
            simp [tblLookup, hfirst]
          · have hmod : k % len = (k - 1) % len + 1 := by
              have hdiv := Nat.div_add_mod (k - 1) len
              have hk_eq : k = ((k - 1) % len + 1) + len * ((k - 1) / len) := by omega
              conv_lhs => rw [hk_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            simp only [Nat.add_sub_cancel, hmod]
            have hst := allRange_spec hstep hr1 hr_lt
            simp only [beq_iff_eq] at hst
            exact hst.symm

private def a7Tbl : BTree (ℕ × BTree ℕ) :=
  (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (64, (N 0 (N 0 (N 0 (N
  0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 80 L (N 112 L L))) (N 72 (N 0 L (N 104 L L)) (N 88
  L (N 120 L L)))) (N 68 (N 0 (N 0 L (N 100 L L)) (N 84 L (N 116 L L))) (N 76 (N 0 L (N 108 L L)) (N
  92 L (N 124 L L))))) (N 66 (N 0 (N 0 (N 0 L (N 98 L L)) (N 82 L (N 114 L L))) (N 74 (N 0 L (N 106
  L L)) (N 90 L (N 122 L L)))) (N 70 (N 0 (N 0 L (N 102 L L)) (N 86 L (N 118 L L))) (N 78 (N 0 L (N
  110 L L)) (N 94 L (N 126 L L)))))) (N 65 (N 0 (N 0 (N 0 (N 0 L (N 97 L L)) (N 81 L (N 113 L L)))
  (N 73 (N 0 L (N 105 L L)) (N 89 L (N 121 L L)))) (N 69 (N 0 (N 0 L (N 101 L L)) (N 85 L (N 117 L
  L))) (N 77 (N 0 L (N 109 L L)) (N 93 L (N 125 L L))))) (N 67 (N 0 (N 0 (N 0 L (N 99 L L)) (N 83 L
  (N 115 L L))) (N 75 (N 0 L (N 107 L L)) (N 91 L (N 123 L L)))) (N 71 (N 0 (N 0 L (N 103 L L)) (N
  87 L (N 119 L L))) (N 79 (N 0 L (N 111 L L)) (N 95 L (N 127 L L)))))))) L L)) (N (64, (N 0 (N 0 (N
  0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 48 L (N 112 L L))) (N 40 (N 0 L (N 104 L L))
  (N 56 L (N 120 L L)))) (N 36 (N 0 (N 0 L (N 100 L L)) (N 52 L (N 116 L L))) (N 44 (N 0 L (N 108 L
  L)) (N 60 L (N 124 L L))))) (N 34 (N 0 (N 0 (N 0 L (N 98 L L)) (N 50 L (N 114 L L))) (N 42 (N 0 L
  (N 106 L L)) (N 58 L (N 122 L L)))) (N 38 (N 0 (N 0 L (N 102 L L)) (N 54 L (N 118 L L))) (N 46 (N
  0 L (N 110 L L)) (N 62 L (N 126 L L)))))) (N 33 (N 0 (N 0 (N 0 (N 0 L (N 97 L L)) (N 49 L (N 113 L
  L))) (N 41 (N 0 L (N 105 L L)) (N 57 L (N 121 L L)))) (N 37 (N 0 (N 0 L (N 101 L L)) (N 53 L (N
  117 L L))) (N 45 (N 0 L (N 109 L L)) (N 61 L (N 125 L L))))) (N 35 (N 0 (N 0 (N 0 L (N 99 L L)) (N
  51 L (N 115 L L))) (N 43 (N 0 L (N 107 L L)) (N 59 L (N 123 L L)))) (N 39 (N 0 (N 0 L (N 103 L L))
  (N 55 L (N 119 L L))) (N 47 (N 0 L (N 111 L L)) (N 63 L (N 127 L L)))))))) L (N (32, (N 0 (N 0 (N
  0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 104 L (N 120 L L))) (N 100 (N 0 L (N 116 L L)) (N
  108 L (N 124 L L)))) (N 98 (N 0 (N 0 L (N 114 L L)) (N 106 L (N 122 L L))) (N 102 (N 0 L (N 118 L
  L)) (N 110 L (N 126 L L))))) (N 97 (N 0 (N 0 (N 0 L (N 113 L L)) (N 105 L (N 121 L L))) (N 101 (N
  0 L (N 117 L L)) (N 109 L (N 125 L L)))) (N 99 (N 0 (N 0 L (N 115 L L)) (N 107 L (N 123 L L))) (N
  103 (N 0 L (N 119 L L)) (N 111 L (N 127 L L))))))) L L))) (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N
  0 L (N 128 L L)) (N 64 L L)) (N 32 L (N 96 L L))) (N 24 (N 0 L (N 88 L L)) (N 56 L (N 120 L L))))
  (N 20 (N 0 (N 0 L (N 84 L L)) (N 52 L (N 116 L L))) (N 28 (N 0 L (N 92 L L)) (N 60 L (N 124 L
  L))))) (N 18 (N 0 (N 0 (N 0 L (N 82 L L)) (N 50 L (N 114 L L))) (N 26 (N 0 L (N 90 L L)) (N 58 L
  (N 122 L L)))) (N 22 (N 0 (N 0 L (N 86 L L)) (N 54 L (N 118 L L))) (N 30 (N 0 L (N 94 L L)) (N 62
  L (N 126 L L)))))) (N 17 (N 0 (N 0 (N 0 (N 0 L (N 81 L L)) (N 49 L (N 113 L L))) (N 25 (N 0 L (N
  89 L L)) (N 57 L (N 121 L L)))) (N 21 (N 0 (N 0 L (N 85 L L)) (N 53 L (N 117 L L))) (N 29 (N 0 L
  (N 93 L L)) (N 61 L (N 125 L L))))) (N 19 (N 0 (N 0 (N 0 L (N 83 L L)) (N 51 L (N 115 L L))) (N 27
  (N 0 L (N 91 L L)) (N 59 L (N 123 L L)))) (N 23 (N 0 (N 0 L (N 87 L L)) (N 55 L (N 119 L L))) (N
  31 (N 0 L (N 95 L L)) (N 63 L (N 127 L L)))))))) (N (0, L) L (N (32, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0
  L (N 128 L L)) (N 96 L L)) (N 88 L (N 120 L L))) (N 84 (N 0 L (N 116 L L)) (N 92 L (N 124 L L))))
  (N 82 (N 0 (N 0 L (N 114 L L)) (N 90 L (N 122 L L))) (N 86 (N 0 L (N 118 L L)) (N 94 L (N 126 L
  L))))) (N 81 (N 0 (N 0 (N 0 L (N 113 L L)) (N 89 L (N 121 L L))) (N 85 (N 0 L (N 117 L L)) (N 93 L
  (N 125 L L)))) (N 83 (N 0 (N 0 L (N 115 L L)) (N 91 L (N 123 L L))) (N 87 (N 0 L (N 119 L L)) (N
  95 L (N 127 L L))))))) L L)) (N (32, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N
  56 L (N 120 L L))) (N 52 (N 0 L (N 116 L L)) (N 60 L (N 124 L L)))) (N 50 (N 0 (N 0 L (N 114 L L))
  (N 58 L (N 122 L L))) (N 54 (N 0 L (N 118 L L)) (N 62 L (N 126 L L))))) (N 49 (N 0 (N 0 (N 0 L (N
  113 L L)) (N 57 L (N 121 L L))) (N 53 (N 0 L (N 117 L L)) (N 61 L (N 125 L L)))) (N 51 (N 0 (N 0 L
  (N 115 L L)) (N 59 L (N 123 L L))) (N 55 (N 0 L (N 119 L L)) (N 63 L (N 127 L L))))))) L (N (16,
  (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 116 L (N 124 L L))) (N 114 (N 0 L (N 122 L
  L)) (N 118 L (N 126 L L)))) (N 113 (N 0 (N 0 L (N 121 L L)) (N 117 L (N 125 L L))) (N 115 (N 0 L
  (N 123 L L)) (N 119 L (N 127 L L)))))) L L)))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N
  112 L L)) (N 12 L (N 124 L L))) (N 10 (N 0 L (N 122 L L)) (N 110 L (N 126 L L)))) (N 9 (N 0 (N 0 L
  (N 121 L L)) (N 109 L (N 125 L L))) (N 11 (N 0 L (N 123 L L)) (N 111 L (N 127 L L)))))) (N (0, L)
  (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 76 L (N 124 L L))) (N
  74 (N 0 L (N 122 L L)) (N 110 L (N 126 L L)))) (N 73 (N 0 (N 0 L (N 121 L L)) (N 109 L (N 125 L
  L))) (N 75 (N 0 L (N 123 L L)) (N 111 L (N 127 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L
  (N 128 L L)) (N 112 L L)) (N 44 L (N 124 L L))) (N 42 (N 0 L (N 122 L L)) (N 110 L (N 126 L L))))
  (N 41 (N 0 (N 0 L (N 121 L L)) (N 109 L (N 125 L L))) (N 43 (N 0 L (N 123 L L)) (N 111 L (N 127 L
  L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 108 L (N 124 L L))) (N
  106 (N 0 L (N 122 L L)) (N 110 L (N 126 L L)))) (N 105 (N 0 (N 0 L (N 121 L L)) (N 109 L (N 125 L
  L))) (N 107 (N 0 L (N 123 L L)) (N 111 L (N 127 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0
  L (N 128 L L)) (N 96 L L)) (N 28 L (N 124 L L))) (N 26 (N 0 L (N 122 L L)) (N 94 L (N 126 L L))))
  (N 25 (N 0 (N 0 L (N 121 L L)) (N 93 L (N 125 L L))) (N 27 (N 0 L (N 123 L L)) (N 95 L (N 127 L
  L)))))) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 92 L (N 124 L
  L))) (N 90 (N 0 L (N 122 L L)) (N 94 L (N 126 L L)))) (N 89 (N 0 (N 0 L (N 121 L L)) (N 93 L (N
  125 L L))) (N 91 (N 0 L (N 123 L L)) (N 95 L (N 127 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N
  0 L (N 128 L L)) (N 64 L L)) (N 60 L (N 124 L L))) (N 58 (N 0 L (N 122 L L)) (N 62 L (N 126 L
  L)))) (N 57 (N 0 (N 0 L (N 121 L L)) (N 61 L (N 125 L L))) (N 59 (N 0 L (N 123 L L)) (N 63 L (N
  127 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 122 L (N 126 L L))) (N
  121 (N 0 L (N 125 L L)) (N 123 L (N 127 L L))))) L L))))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N
  128 L L)) (N 112 L L)) (N 8 L (N 120 L L))) (N 6 (N 0 L (N 118 L L)) (N 110 L (N 126 L L)))) (N 5
  (N 0 (N 0 L (N 117 L L)) (N 109 L (N 125 L L))) (N 7 (N 0 L (N 119 L L)) (N 111 L (N 127 L L))))))
  (N (0, L) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 72
  L (N 120 L L))) (N 70 (N 0 L (N 118 L L)) (N 110 L (N 126 L L)))) (N 69 (N 0 (N 0 L (N 117 L L))
  (N 109 L (N 125 L L))) (N 71 (N 0 L (N 119 L L)) (N 111 L (N 127 L L)))))) L L)) (N (16, (N 0 (N 0
  (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 40 L (N 120 L L))) (N 38 (N 0 L (N 118 L L)) (N 110
  L (N 126 L L)))) (N 37 (N 0 (N 0 L (N 117 L L)) (N 109 L (N 125 L L))) (N 39 (N 0 L (N 119 L L))
  (N 111 L (N 127 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 104 L
  (N 120 L L))) (N 102 (N 0 L (N 118 L L)) (N 110 L (N 126 L L)))) (N 101 (N 0 (N 0 L (N 117 L L))
  (N 109 L (N 125 L L))) (N 103 (N 0 L (N 119 L L)) (N 111 L (N 127 L L)))))) L L))) (N (16, (N 0 (N
  0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 24 L (N 120 L L))) (N 22 (N 0 L (N 118 L L)) (N 94
  L (N 126 L L)))) (N 21 (N 0 (N 0 L (N 117 L L)) (N 93 L (N 125 L L))) (N 23 (N 0 L (N 119 L L)) (N
  95 L (N 127 L L)))))) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N
  88 L (N 120 L L))) (N 86 (N 0 L (N 118 L L)) (N 94 L (N 126 L L)))) (N 85 (N 0 (N 0 L (N 117 L L))
  (N 93 L (N 125 L L))) (N 87 (N 0 L (N 119 L L)) (N 95 L (N 127 L L)))))) L L)) (N (16, (N 0 (N 0
  (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 56 L (N 120 L L))) (N 54 (N 0 L (N 118 L L)) (N 62 L
  (N 126 L L)))) (N 53 (N 0 (N 0 L (N 117 L L)) (N 61 L (N 125 L L))) (N 55 (N 0 L (N 119 L L)) (N
  63 L (N 127 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 118 L (N 126 L
  L))) (N 117 (N 0 L (N 125 L L)) (N 119 L (N 127 L L))))) L L)))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0
  L (N 128 L L)) (N 96 L L)) (N 80 L (N 112 L L))) (N 14 (N 0 L (N 110 L L)) (N 94 L (N 126 L L))))
  (N 13 (N 0 (N 0 L (N 109 L L)) (N 93 L (N 125 L L))) (N 15 (N 0 L (N 111 L L)) (N 95 L (N 127 L
  L)))))) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 80 L
  (N 112 L L))) (N 78 (N 0 L (N 110 L L)) (N 94 L (N 126 L L)))) (N 77 (N 0 (N 0 L (N 109 L L)) (N
  93 L (N 125 L L))) (N 79 (N 0 L (N 111 L L)) (N 95 L (N 127 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0
  (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 48 L (N 112 L L))) (N 46 (N 0 L (N 110 L L)) (N 62 L (N
  126 L L)))) (N 45 (N 0 (N 0 L (N 109 L L)) (N 61 L (N 125 L L))) (N 47 (N 0 L (N 111 L L)) (N 63 L
  (N 127 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 110 L (N 126 L L)))
  (N 109 (N 0 L (N 125 L L)) (N 111 L (N 127 L L))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N
  128 L L)) (N 64 L L)) (N 32 L (N 96 L L))) (N 30 (N 0 L (N 94 L L)) (N 62 L (N 126 L L)))) (N 29
  (N 0 (N 0 L (N 93 L L)) (N 61 L (N 125 L L))) (N 31 (N 0 L (N 95 L L)) (N 63 L (N 127 L L)))))) (N
  (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 94 L (N 126 L L))) (N 93 (N 0 L
  (N 125 L L)) (N 95 L (N 127 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L))
  (N 62 L (N 126 L L))) (N 61 (N 0 L (N 125 L L)) (N 63 L (N 127 L L))))) L (N (4, (N 0 (N 0 (N 0 L
  (N 128 L L)) (N 126 L L)) (N 125 L (N 127 L L)))) L L)))))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N
  128 L L)) (N 64 L L)) (N 48 L (N 112 L L))) (N 12 (N 0 L (N 76 L L)) (N 60 L (N 124 L L)))) (N 3
  (N 0 (N 0 L (N 67 L L)) (N 51 L (N 115 L L))) (N 15 (N 0 L (N 79 L L)) (N 63 L (N 127 L L)))))) (N
  (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N
  76 L (N 124 L L))) (N 67 (N 0 L (N 115 L L)) (N 79 L (N 127 L L))))) L L)) (N (8, (N 0 (N 0 (N 0
  (N 0 L (N 128 L L)) (N 112 L L)) (N 44 L (N 124 L L))) (N 35 (N 0 L (N 115 L L)) (N 47 L (N 127 L
  L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 108 L (N 124 L L))) (N 99 (N 0
  L (N 115 L L)) (N 111 L (N 127 L L))))) L L))) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L
  L)) (N 28 L (N 124 L L))) (N 19 (N 0 L (N 115 L L)) (N 31 L (N 127 L L))))) (N (0, L) L (N (8, (N
  0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 92 L (N 124 L L))) (N 83 (N 0 L (N 115 L L)) (N 95
  L (N 127 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 60 L (N 124 L
  L))) (N 51 (N 0 L (N 115 L L)) (N 63 L (N 127 L L))))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N
  124 L L)) (N 115 L (N 127 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 11
  L (N 127 L L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 75 L
  (N 127 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 43 L (N 127 L L)))) L (N
  (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 107 L (N 127 L L)))) L L))) (N (4, (N 0 (N 0 (N
  0 L (N 128 L L)) (N 124 L L)) (N 27 L (N 127 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L
  L)) (N 124 L L)) (N 91 L (N 127 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N
  59 L (N 127 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 123 L (N 127 L L)))) L
  L))))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 7 L (N 127 L L)))) (N (0, L) (N (0, L)
  (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 71 L (N 127 L L)))) L L)) (N (4,
  (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 39 L (N 127 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128
  L L)) (N 120 L L)) (N 103 L (N 127 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L
  L)) (N 23 L (N 127 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 87 L
  (N 127 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 55 L (N 127 L L)))) L (N
  (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 119 L (N 127 L L)))) L L)))) (N (4, (N 0 (N 0 (N
  0 L (N 128 L L)) (N 112 L L)) (N 15 L (N 127 L L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L
  (N 128 L L)) (N 112 L L)) (N 79 L (N 127 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112
  L L)) (N 47 L (N 127 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 111 L (N 127 L
  L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 31 L (N 127 L L)))) (N (0, L) L
  (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 95 L (N 127 L L)))) L L)) (N (4, (N 0 (N 0 (N
  0 L (N 128 L L)) (N 64 L L)) (N 63 L (N 127 L L)))) L (N (2, (N 0 (N 0 L (N 128 L L)) (N 127 L
  L))) L L))))))) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 12 L (N 124 L L))) (N 2
  (N 0 L (N 114 L L)) (N 14 L (N 126 L L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N
  (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 76 L (N 124 L L))) (N 66 (N 0 L (N 114 L
  L)) (N 78 L (N 126 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 44 L
  (N 124 L L))) (N 34 (N 0 L (N 114 L L)) (N 46 L (N 126 L L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N
  128 L L)) (N 112 L L)) (N 108 L (N 124 L L))) (N 98 (N 0 L (N 114 L L)) (N 110 L (N 126 L L))))) L
  L))) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 28 L (N 124 L L))) (N 18 (N 0 L (N
  114 L L)) (N 30 L (N 126 L L))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L
  L)) (N 92 L (N 124 L L))) (N 82 (N 0 L (N 114 L L)) (N 94 L (N 126 L L))))) L L)) (N (8, (N 0 (N 0
  (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 60 L (N 124 L L))) (N 50 (N 0 L (N 114 L L)) (N 62 L (N
  126 L L))))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 114 L (N 126 L L)))) L L))))
  (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 10 L (N 126 L L)))) (N (0, L) (N (0, L) L (N
  (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 74 L (N 126 L L)))) L L)) (N (4, (N 0 (N 0 (N 0
  L (N 128 L L)) (N 124 L L)) (N 42 L (N 126 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L
  L)) (N 106 L (N 126 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 26 L (N
  126 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 90 L (N 126 L L)))) L
  L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 58 L (N 126 L L)))) L (N (4, (N 0 (N 0 (N
  0 L (N 128 L L)) (N 124 L L)) (N 122 L (N 126 L L)))) L L))))) (N (4, (N 0 (N 0 (N 0 L (N 128 L
  L)) (N 120 L L)) (N 6 L (N 126 L L)))) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N
  128 L L)) (N 120 L L)) (N 70 L (N 126 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L
  L)) (N 38 L (N 126 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 102 L (N 126 L
  L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 22 L (N 126 L L)))) (N (0, L) L
  (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 86 L (N 126 L L)))) L L)) (N (4, (N 0 (N 0 (N
  0 L (N 128 L L)) (N 120 L L)) (N 54 L (N 126 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120
  L L)) (N 118 L (N 126 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 14 L (N
  126 L L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 78 L (N 126
  L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 46 L (N 126 L L)))) L (N (4, (N
  0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 110 L (N 126 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N
  128 L L)) (N 96 L L)) (N 30 L (N 126 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N
  96 L L)) (N 94 L (N 126 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 62 L (N
  126 L L)))) L (N (2, (N 0 (N 0 L (N 128 L L)) (N 126 L L))) L L)))))) (N (16, (N 0 (N 0 (N 0 (N 0
  (N 0 L (N 128 L L)) (N 96 L L)) (N 80 L (N 112 L L))) (N 8 (N 0 L (N 104 L L)) (N 88 L (N 120 L
  L)))) (N 4 (N 0 (N 0 L (N 100 L L)) (N 84 L (N 116 L L))) (N 12 (N 0 L (N 108 L L)) (N 92 L (N 124
  L L)))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L
  L)) (N 96 L L)) (N 80 L (N 112 L L))) (N 72 (N 0 L (N 104 L L)) (N 88 L (N 120 L L)))) (N 68 (N 0
  (N 0 L (N 100 L L)) (N 84 L (N 116 L L))) (N 76 (N 0 L (N 108 L L)) (N 92 L (N 124 L L)))))) L L))
  (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 48 L (N 112 L L))) (N 40 (N 0 L (N
  104 L L)) (N 56 L (N 120 L L)))) (N 36 (N 0 (N 0 L (N 100 L L)) (N 52 L (N 116 L L))) (N 44 (N 0 L
  (N 108 L L)) (N 60 L (N 124 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N
  104 L (N 120 L L))) (N 100 (N 0 L (N 116 L L)) (N 108 L (N 124 L L))))) L L))) (N (16, (N 0 (N 0
  (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 32 L (N 96 L L))) (N 24 (N 0 L (N 88 L L)) (N 56 L (N
  120 L L)))) (N 20 (N 0 (N 0 L (N 84 L L)) (N 52 L (N 116 L L))) (N 28 (N 0 L (N 92 L L)) (N 60 L
  (N 124 L L)))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 88 L (N 120
  L L))) (N 84 (N 0 L (N 116 L L)) (N 92 L (N 124 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128
  L L)) (N 64 L L)) (N 56 L (N 120 L L))) (N 52 (N 0 L (N 116 L L)) (N 60 L (N 124 L L))))) L (N (4,
  (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 116 L (N 124 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L
  (N 128 L L)) (N 112 L L)) (N 12 L (N 124 L L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N
  128 L L)) (N 112 L L)) (N 76 L (N 124 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L
  L)) (N 44 L (N 124 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 108 L (N 124 L
  L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 28 L (N 124 L L)))) (N (0, L) L
  (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 92 L (N 124 L L)))) L L)) (N (4, (N 0 (N 0 (N
  0 L (N 128 L L)) (N 64 L L)) (N 60 L (N 124 L L)))) L (N (2, (N 0 (N 0 L (N 128 L L)) (N 124 L
  L))) L L))))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 8 L (N 120 L L)))) (N (0, L) (N
  (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 72 L (N 120 L L)))) L L))
  (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 40 L (N 120 L L)))) L (N (4, (N 0 (N 0 (N 0 L
  (N 128 L L)) (N 112 L L)) (N 104 L (N 120 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N
  96 L L)) (N 24 L (N 120 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 88
  L (N 120 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 56 L (N 120 L L)))) L
  (N (2, (N 0 (N 0 L (N 128 L L)) (N 120 L L))) L L)))) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N
  64 L L)) (N 32 L (N 96 L L))) (N 16 (N 0 L (N 80 L L)) (N 48 L (N 112 L L))))) (N (0, L) (N (0, L)
  L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 80 L (N 112 L L)))) L L)) (N (4, (N 0 (N 0
  (N 0 L (N 128 L L)) (N 64 L L)) (N 48 L (N 112 L L)))) L (N (2, (N 0 (N 0 L (N 128 L L)) (N 112 L
  L))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 32 L (N 96 L L)))) (N (0, L) L (N
  (2, (N 0 (N 0 L (N 128 L L)) (N 96 L L))) L L)) (N (2, (N 0 (N 0 L (N 128 L L)) (N 64 L L))) L (N
  (1, (N 0 L (N 128 L L))) L L))))))))

private def a8Tbl : BTree (ℕ × BTree ℕ) :=
  (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (128, (N 0 (N
  0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 160 L (N 224 L L))) (N 144 (N 0 L
  (N 208 L L)) (N 176 L (N 240 L L)))) (N 136 (N 0 (N 0 L (N 200 L L)) (N 168 L (N 232 L L))) (N 152
  (N 0 L (N 216 L L)) (N 184 L (N 248 L L))))) (N 132 (N 0 (N 0 (N 0 L (N 196 L L)) (N 164 L (N 228
  L L))) (N 148 (N 0 L (N 212 L L)) (N 180 L (N 244 L L)))) (N 140 (N 0 (N 0 L (N 204 L L)) (N 172 L
  (N 236 L L))) (N 156 (N 0 L (N 220 L L)) (N 188 L (N 252 L L)))))) (N 130 (N 0 (N 0 (N 0 (N 0 L (N
  194 L L)) (N 162 L (N 226 L L))) (N 146 (N 0 L (N 210 L L)) (N 178 L (N 242 L L)))) (N 138 (N 0 (N
  0 L (N 202 L L)) (N 170 L (N 234 L L))) (N 154 (N 0 L (N 218 L L)) (N 186 L (N 250 L L))))) (N 134
  (N 0 (N 0 (N 0 L (N 198 L L)) (N 166 L (N 230 L L))) (N 150 (N 0 L (N 214 L L)) (N 182 L (N 246 L
  L)))) (N 142 (N 0 (N 0 L (N 206 L L)) (N 174 L (N 238 L L))) (N 158 (N 0 L (N 222 L L)) (N 190 L
  (N 254 L L))))))) (N 129 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 193 L L)) (N 161 L (N 225 L L))) (N 145 (N
  0 L (N 209 L L)) (N 177 L (N 241 L L)))) (N 137 (N 0 (N 0 L (N 201 L L)) (N 169 L (N 233 L L))) (N
  153 (N 0 L (N 217 L L)) (N 185 L (N 249 L L))))) (N 133 (N 0 (N 0 (N 0 L (N 197 L L)) (N 165 L (N
  229 L L))) (N 149 (N 0 L (N 213 L L)) (N 181 L (N 245 L L)))) (N 141 (N 0 (N 0 L (N 205 L L)) (N
  173 L (N 237 L L))) (N 157 (N 0 L (N 221 L L)) (N 189 L (N 253 L L)))))) (N 131 (N 0 (N 0 (N 0 (N
  0 L (N 195 L L)) (N 163 L (N 227 L L))) (N 147 (N 0 L (N 211 L L)) (N 179 L (N 243 L L)))) (N 139
  (N 0 (N 0 L (N 203 L L)) (N 171 L (N 235 L L))) (N 155 (N 0 L (N 219 L L)) (N 187 L (N 251 L
  L))))) (N 135 (N 0 (N 0 (N 0 L (N 199 L L)) (N 167 L (N 231 L L))) (N 151 (N 0 L (N 215 L L)) (N
  183 L (N 247 L L)))) (N 143 (N 0 (N 0 L (N 207 L L)) (N 175 L (N 239 L L))) (N 159 (N 0 L (N 223 L
  L)) (N 191 L (N 255 L L))))))))) L L)) (N (128, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 128 L L)) (N 96 L (N 224 L L))) (N 80 (N 0 L (N 208 L L)) (N 112 L (N 240 L L)))) (N 72 (N
  0 (N 0 L (N 200 L L)) (N 104 L (N 232 L L))) (N 88 (N 0 L (N 216 L L)) (N 120 L (N 248 L L))))) (N
  68 (N 0 (N 0 (N 0 L (N 196 L L)) (N 100 L (N 228 L L))) (N 84 (N 0 L (N 212 L L)) (N 116 L (N 244
  L L)))) (N 76 (N 0 (N 0 L (N 204 L L)) (N 108 L (N 236 L L))) (N 92 (N 0 L (N 220 L L)) (N 124 L
  (N 252 L L)))))) (N 66 (N 0 (N 0 (N 0 (N 0 L (N 194 L L)) (N 98 L (N 226 L L))) (N 82 (N 0 L (N
  210 L L)) (N 114 L (N 242 L L)))) (N 74 (N 0 (N 0 L (N 202 L L)) (N 106 L (N 234 L L))) (N 90 (N 0
  L (N 218 L L)) (N 122 L (N 250 L L))))) (N 70 (N 0 (N 0 (N 0 L (N 198 L L)) (N 102 L (N 230 L L)))
  (N 86 (N 0 L (N 214 L L)) (N 118 L (N 246 L L)))) (N 78 (N 0 (N 0 L (N 206 L L)) (N 110 L (N 238 L
  L))) (N 94 (N 0 L (N 222 L L)) (N 126 L (N 254 L L))))))) (N 65 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 193
  L L)) (N 97 L (N 225 L L))) (N 81 (N 0 L (N 209 L L)) (N 113 L (N 241 L L)))) (N 73 (N 0 (N 0 L (N
  201 L L)) (N 105 L (N 233 L L))) (N 89 (N 0 L (N 217 L L)) (N 121 L (N 249 L L))))) (N 69 (N 0 (N
  0 (N 0 L (N 197 L L)) (N 101 L (N 229 L L))) (N 85 (N 0 L (N 213 L L)) (N 117 L (N 245 L L)))) (N
  77 (N 0 (N 0 L (N 205 L L)) (N 109 L (N 237 L L))) (N 93 (N 0 L (N 221 L L)) (N 125 L (N 253 L
  L)))))) (N 67 (N 0 (N 0 (N 0 (N 0 L (N 195 L L)) (N 99 L (N 227 L L))) (N 83 (N 0 L (N 211 L L))
  (N 115 L (N 243 L L)))) (N 75 (N 0 (N 0 L (N 203 L L)) (N 107 L (N 235 L L))) (N 91 (N 0 L (N 219
  L L)) (N 123 L (N 251 L L))))) (N 71 (N 0 (N 0 (N 0 L (N 199 L L)) (N 103 L (N 231 L L))) (N 87 (N
  0 L (N 215 L L)) (N 119 L (N 247 L L)))) (N 79 (N 0 (N 0 L (N 207 L L)) (N 111 L (N 239 L L))) (N
  95 (N 0 L (N 223 L L)) (N 127 L (N 255 L L))))))))) L (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 224 L L)) (N 208 L (N 240 L L))) (N 200 (N 0 L (N 232 L L)) (N 216 L (N 248 L
  L)))) (N 196 (N 0 (N 0 L (N 228 L L)) (N 212 L (N 244 L L))) (N 204 (N 0 L (N 236 L L)) (N 220 L
  (N 252 L L))))) (N 194 (N 0 (N 0 (N 0 L (N 226 L L)) (N 210 L (N 242 L L))) (N 202 (N 0 L (N 234 L
  L)) (N 218 L (N 250 L L)))) (N 198 (N 0 (N 0 L (N 230 L L)) (N 214 L (N 246 L L))) (N 206 (N 0 L
  (N 238 L L)) (N 222 L (N 254 L L)))))) (N 193 (N 0 (N 0 (N 0 (N 0 L (N 225 L L)) (N 209 L (N 241 L
  L))) (N 201 (N 0 L (N 233 L L)) (N 217 L (N 249 L L)))) (N 197 (N 0 (N 0 L (N 229 L L)) (N 213 L
  (N 245 L L))) (N 205 (N 0 L (N 237 L L)) (N 221 L (N 253 L L))))) (N 195 (N 0 (N 0 (N 0 L (N 227 L
  L)) (N 211 L (N 243 L L))) (N 203 (N 0 L (N 235 L L)) (N 219 L (N 251 L L)))) (N 199 (N 0 (N 0 L
  (N 231 L L)) (N 215 L (N 247 L L))) (N 207 (N 0 L (N 239 L L)) (N 223 L (N 255 L L)))))))) L L)))
  (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 48 L (N 240 L L))) (N 40
  (N 0 L (N 232 L L)) (N 184 L (N 248 L L)))) (N 36 (N 0 (N 0 L (N 228 L L)) (N 180 L (N 244 L L)))
  (N 44 (N 0 L (N 236 L L)) (N 188 L (N 252 L L))))) (N 34 (N 0 (N 0 (N 0 L (N 226 L L)) (N 178 L (N
  242 L L))) (N 42 (N 0 L (N 234 L L)) (N 186 L (N 250 L L)))) (N 38 (N 0 (N 0 L (N 230 L L)) (N 182
  L (N 246 L L))) (N 46 (N 0 L (N 238 L L)) (N 190 L (N 254 L L)))))) (N 33 (N 0 (N 0 (N 0 (N 0 L (N
  225 L L)) (N 177 L (N 241 L L))) (N 41 (N 0 L (N 233 L L)) (N 185 L (N 249 L L)))) (N 37 (N 0 (N 0
  L (N 229 L L)) (N 181 L (N 245 L L))) (N 45 (N 0 L (N 237 L L)) (N 189 L (N 253 L L))))) (N 35 (N
  0 (N 0 (N 0 L (N 227 L L)) (N 179 L (N 243 L L))) (N 43 (N 0 L (N 235 L L)) (N 187 L (N 251 L
  L)))) (N 39 (N 0 (N 0 L (N 231 L L)) (N 183 L (N 247 L L))) (N 47 (N 0 L (N 239 L L)) (N 191 L (N
  255 L L)))))))) (N (0, L) L (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L))
  (N 176 L (N 240 L L))) (N 168 (N 0 L (N 232 L L)) (N 184 L (N 248 L L)))) (N 164 (N 0 (N 0 L (N
  228 L L)) (N 180 L (N 244 L L))) (N 172 (N 0 L (N 236 L L)) (N 188 L (N 252 L L))))) (N 162 (N 0
  (N 0 (N 0 L (N 226 L L)) (N 178 L (N 242 L L))) (N 170 (N 0 L (N 234 L L)) (N 186 L (N 250 L L))))
  (N 166 (N 0 (N 0 L (N 230 L L)) (N 182 L (N 246 L L))) (N 174 (N 0 L (N 238 L L)) (N 190 L (N 254
  L L)))))) (N 161 (N 0 (N 0 (N 0 (N 0 L (N 225 L L)) (N 177 L (N 241 L L))) (N 169 (N 0 L (N 233 L
  L)) (N 185 L (N 249 L L)))) (N 165 (N 0 (N 0 L (N 229 L L)) (N 181 L (N 245 L L))) (N 173 (N 0 L
  (N 237 L L)) (N 189 L (N 253 L L))))) (N 163 (N 0 (N 0 (N 0 L (N 227 L L)) (N 179 L (N 243 L L)))
  (N 171 (N 0 L (N 235 L L)) (N 187 L (N 251 L L)))) (N 167 (N 0 (N 0 L (N 231 L L)) (N 183 L (N 247
  L L))) (N 175 (N 0 L (N 239 L L)) (N 191 L (N 255 L L)))))))) L L)) (N (64, (N 0 (N 0 (N 0 (N 0 (N
  0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 112 L (N 240 L L))) (N 104 (N 0 L (N 232 L L)) (N 120 L
  (N 248 L L)))) (N 100 (N 0 (N 0 L (N 228 L L)) (N 116 L (N 244 L L))) (N 108 (N 0 L (N 236 L L))
  (N 124 L (N 252 L L))))) (N 98 (N 0 (N 0 (N 0 L (N 226 L L)) (N 114 L (N 242 L L))) (N 106 (N 0 L
  (N 234 L L)) (N 122 L (N 250 L L)))) (N 102 (N 0 (N 0 L (N 230 L L)) (N 118 L (N 246 L L))) (N 110
  (N 0 L (N 238 L L)) (N 126 L (N 254 L L)))))) (N 97 (N 0 (N 0 (N 0 (N 0 L (N 225 L L)) (N 113 L (N
  241 L L))) (N 105 (N 0 L (N 233 L L)) (N 121 L (N 249 L L)))) (N 101 (N 0 (N 0 L (N 229 L L)) (N
  117 L (N 245 L L))) (N 109 (N 0 L (N 237 L L)) (N 125 L (N 253 L L))))) (N 99 (N 0 (N 0 (N 0 L (N
  227 L L)) (N 115 L (N 243 L L))) (N 107 (N 0 L (N 235 L L)) (N 123 L (N 251 L L)))) (N 103 (N 0 (N
  0 L (N 231 L L)) (N 119 L (N 247 L L))) (N 111 (N 0 L (N 239 L L)) (N 127 L (N 255 L L)))))))) L
  (N (32, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 232 L (N 248 L L))) (N 228 (N
  0 L (N 244 L L)) (N 236 L (N 252 L L)))) (N 226 (N 0 (N 0 L (N 242 L L)) (N 234 L (N 250 L L))) (N
  230 (N 0 L (N 246 L L)) (N 238 L (N 254 L L))))) (N 225 (N 0 (N 0 (N 0 L (N 241 L L)) (N 233 L (N
  249 L L))) (N 229 (N 0 L (N 245 L L)) (N 237 L (N 253 L L)))) (N 227 (N 0 (N 0 L (N 243 L L)) (N
  235 L (N 251 L L))) (N 231 (N 0 L (N 247 L L)) (N 239 L (N 255 L L))))))) L L)))) (N (64, (N 0 (N
  0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 32 L (N 224 L L))) (N 24 (N 0 L (N 216 L
  L)) (N 184 L (N 248 L L)))) (N 20 (N 0 (N 0 L (N 212 L L)) (N 180 L (N 244 L L))) (N 28 (N 0 L (N
  220 L L)) (N 188 L (N 252 L L))))) (N 18 (N 0 (N 0 (N 0 L (N 210 L L)) (N 178 L (N 242 L L))) (N
  26 (N 0 L (N 218 L L)) (N 186 L (N 250 L L)))) (N 22 (N 0 (N 0 L (N 214 L L)) (N 182 L (N 246 L
  L))) (N 30 (N 0 L (N 222 L L)) (N 190 L (N 254 L L)))))) (N 17 (N 0 (N 0 (N 0 (N 0 L (N 209 L L))
  (N 177 L (N 241 L L))) (N 25 (N 0 L (N 217 L L)) (N 185 L (N 249 L L)))) (N 21 (N 0 (N 0 L (N 213
  L L)) (N 181 L (N 245 L L))) (N 29 (N 0 L (N 221 L L)) (N 189 L (N 253 L L))))) (N 19 (N 0 (N 0 (N
  0 L (N 211 L L)) (N 179 L (N 243 L L))) (N 27 (N 0 L (N 219 L L)) (N 187 L (N 251 L L)))) (N 23 (N
  0 (N 0 L (N 215 L L)) (N 183 L (N 247 L L))) (N 31 (N 0 L (N 223 L L)) (N 191 L (N 255 L L))))))))
  (N (0, L) (N (0, L) L (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N
  160 L (N 224 L L))) (N 152 (N 0 L (N 216 L L)) (N 184 L (N 248 L L)))) (N 148 (N 0 (N 0 L (N 212 L
  L)) (N 180 L (N 244 L L))) (N 156 (N 0 L (N 220 L L)) (N 188 L (N 252 L L))))) (N 146 (N 0 (N 0 (N
  0 L (N 210 L L)) (N 178 L (N 242 L L))) (N 154 (N 0 L (N 218 L L)) (N 186 L (N 250 L L)))) (N 150
  (N 0 (N 0 L (N 214 L L)) (N 182 L (N 246 L L))) (N 158 (N 0 L (N 222 L L)) (N 190 L (N 254 L
  L)))))) (N 145 (N 0 (N 0 (N 0 (N 0 L (N 209 L L)) (N 177 L (N 241 L L))) (N 153 (N 0 L (N 217 L
  L)) (N 185 L (N 249 L L)))) (N 149 (N 0 (N 0 L (N 213 L L)) (N 181 L (N 245 L L))) (N 157 (N 0 L
  (N 221 L L)) (N 189 L (N 253 L L))))) (N 147 (N 0 (N 0 (N 0 L (N 211 L L)) (N 179 L (N 243 L L)))
  (N 155 (N 0 L (N 219 L L)) (N 187 L (N 251 L L)))) (N 151 (N 0 (N 0 L (N 215 L L)) (N 183 L (N 247
  L L))) (N 159 (N 0 L (N 223 L L)) (N 191 L (N 255 L L)))))))) L L)) (N (64, (N 0 (N 0 (N 0 (N 0 (N
  0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 96 L (N 224 L L))) (N 88 (N 0 L (N 216 L L)) (N 120 L
  (N 248 L L)))) (N 84 (N 0 (N 0 L (N 212 L L)) (N 116 L (N 244 L L))) (N 92 (N 0 L (N 220 L L)) (N
  124 L (N 252 L L))))) (N 82 (N 0 (N 0 (N 0 L (N 210 L L)) (N 114 L (N 242 L L))) (N 90 (N 0 L (N
  218 L L)) (N 122 L (N 250 L L)))) (N 86 (N 0 (N 0 L (N 214 L L)) (N 118 L (N 246 L L))) (N 94 (N 0
  L (N 222 L L)) (N 126 L (N 254 L L)))))) (N 81 (N 0 (N 0 (N 0 (N 0 L (N 209 L L)) (N 113 L (N 241
  L L))) (N 89 (N 0 L (N 217 L L)) (N 121 L (N 249 L L)))) (N 85 (N 0 (N 0 L (N 213 L L)) (N 117 L
  (N 245 L L))) (N 93 (N 0 L (N 221 L L)) (N 125 L (N 253 L L))))) (N 83 (N 0 (N 0 (N 0 L (N 211 L
  L)) (N 115 L (N 243 L L))) (N 91 (N 0 L (N 219 L L)) (N 123 L (N 251 L L)))) (N 87 (N 0 (N 0 L (N
  215 L L)) (N 119 L (N 247 L L))) (N 95 (N 0 L (N 223 L L)) (N 127 L (N 255 L L)))))))) L (N (32,
  (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 216 L (N 248 L L))) (N 212 (N 0 L (N
  244 L L)) (N 220 L (N 252 L L)))) (N 210 (N 0 (N 0 L (N 242 L L)) (N 218 L (N 250 L L))) (N 214 (N
  0 L (N 246 L L)) (N 222 L (N 254 L L))))) (N 209 (N 0 (N 0 (N 0 L (N 241 L L)) (N 217 L (N 249 L
  L))) (N 213 (N 0 L (N 245 L L)) (N 221 L (N 253 L L)))) (N 211 (N 0 (N 0 L (N 243 L L)) (N 219 L
  (N 251 L L))) (N 215 (N 0 L (N 247 L L)) (N 223 L (N 255 L L))))))) L L))) (N (64, (N 0 (N 0 (N 0
  (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 64 L (N 192 L L))) (N 56 (N 0 L (N 184 L L)) (N
  120 L (N 248 L L)))) (N 52 (N 0 (N 0 L (N 180 L L)) (N 116 L (N 244 L L))) (N 60 (N 0 L (N 188 L
  L)) (N 124 L (N 252 L L))))) (N 50 (N 0 (N 0 (N 0 L (N 178 L L)) (N 114 L (N 242 L L))) (N 58 (N 0
  L (N 186 L L)) (N 122 L (N 250 L L)))) (N 54 (N 0 (N 0 L (N 182 L L)) (N 118 L (N 246 L L))) (N 62
  (N 0 L (N 190 L L)) (N 126 L (N 254 L L)))))) (N 49 (N 0 (N 0 (N 0 (N 0 L (N 177 L L)) (N 113 L (N
  241 L L))) (N 57 (N 0 L (N 185 L L)) (N 121 L (N 249 L L)))) (N 53 (N 0 (N 0 L (N 181 L L)) (N 117
  L (N 245 L L))) (N 61 (N 0 L (N 189 L L)) (N 125 L (N 253 L L))))) (N 51 (N 0 (N 0 (N 0 L (N 179 L
  L)) (N 115 L (N 243 L L))) (N 59 (N 0 L (N 187 L L)) (N 123 L (N 251 L L)))) (N 55 (N 0 (N 0 L (N
  183 L L)) (N 119 L (N 247 L L))) (N 63 (N 0 L (N 191 L L)) (N 127 L (N 255 L L)))))))) (N (0, L) L
  (N (32, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 184 L (N 248 L L))) (N 180 (N
  0 L (N 244 L L)) (N 188 L (N 252 L L)))) (N 178 (N 0 (N 0 L (N 242 L L)) (N 186 L (N 250 L L))) (N
  182 (N 0 L (N 246 L L)) (N 190 L (N 254 L L))))) (N 177 (N 0 (N 0 (N 0 L (N 241 L L)) (N 185 L (N
  249 L L))) (N 181 (N 0 L (N 245 L L)) (N 189 L (N 253 L L)))) (N 179 (N 0 (N 0 L (N 243 L L)) (N
  187 L (N 251 L L))) (N 183 (N 0 L (N 247 L L)) (N 191 L (N 255 L L))))))) L L)) (N (32, (N 0 (N 0
  (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 120 L (N 248 L L))) (N 116 (N 0 L (N 244 L L))
  (N 124 L (N 252 L L)))) (N 114 (N 0 (N 0 L (N 242 L L)) (N 122 L (N 250 L L))) (N 118 (N 0 L (N
  246 L L)) (N 126 L (N 254 L L))))) (N 113 (N 0 (N 0 (N 0 L (N 241 L L)) (N 121 L (N 249 L L))) (N
  117 (N 0 L (N 245 L L)) (N 125 L (N 253 L L)))) (N 115 (N 0 (N 0 L (N 243 L L)) (N 123 L (N 251 L
  L))) (N 119 (N 0 L (N 247 L L)) (N 127 L (N 255 L L))))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N
  256 L L)) (N 248 L L)) (N 244 L (N 252 L L))) (N 242 (N 0 L (N 250 L L)) (N 246 L (N 254 L L))))
  (N 241 (N 0 (N 0 L (N 249 L L)) (N 245 L (N 253 L L))) (N 243 (N 0 L (N 251 L L)) (N 247 L (N 255
  L L)))))) L L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N
  256 L L)) (N 240 L L)) (N 140 L (N 252 L L))) (N 138 (N 0 L (N 250 L L)) (N 238 L (N 254 L L))))
  (N 137 (N 0 (N 0 L (N 249 L L)) (N 237 L (N 253 L L))) (N 139 (N 0 L (N 251 L L)) (N 239 L (N 255
  L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 76 L (N 252 L L)))
  (N 74 (N 0 L (N 250 L L)) (N 238 L (N 254 L L)))) (N 73 (N 0 (N 0 L (N 249 L L)) (N 237 L (N 253 L
  L))) (N 75 (N 0 L (N 251 L L)) (N 239 L (N 255 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N
  256 L L)) (N 240 L L)) (N 204 L (N 252 L L))) (N 202 (N 0 L (N 250 L L)) (N 238 L (N 254 L L))))
  (N 201 (N 0 (N 0 L (N 249 L L)) (N 237 L (N 253 L L))) (N 203 (N 0 L (N 251 L L)) (N 239 L (N 255
  L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 44 L (N 252 L
  L))) (N 42 (N 0 L (N 250 L L)) (N 238 L (N 254 L L)))) (N 41 (N 0 (N 0 L (N 249 L L)) (N 237 L (N
  253 L L))) (N 43 (N 0 L (N 251 L L)) (N 239 L (N 255 L L)))))) (N (0, L) L (N (16, (N 0 (N 0 (N 0
  (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 172 L (N 252 L L))) (N 170 (N 0 L (N 250 L L)) (N 238 L
  (N 254 L L)))) (N 169 (N 0 (N 0 L (N 249 L L)) (N 237 L (N 253 L L))) (N 171 (N 0 L (N 251 L L))
  (N 239 L (N 255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N
  108 L (N 252 L L))) (N 106 (N 0 L (N 250 L L)) (N 238 L (N 254 L L)))) (N 105 (N 0 (N 0 L (N 249 L
  L)) (N 237 L (N 253 L L))) (N 107 (N 0 L (N 251 L L)) (N 239 L (N 255 L L)))))) L (N (16, (N 0 (N
  0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 236 L (N 252 L L))) (N 234 (N 0 L (N 250 L L)) (N
  238 L (N 254 L L)))) (N 233 (N 0 (N 0 L (N 249 L L)) (N 237 L (N 253 L L))) (N 235 (N 0 L (N 251 L
  L)) (N 239 L (N 255 L L)))))) L L)))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L))
  (N 28 L (N 252 L L))) (N 26 (N 0 L (N 250 L L)) (N 222 L (N 254 L L)))) (N 25 (N 0 (N 0 L (N 249 L
  L)) (N 221 L (N 253 L L))) (N 27 (N 0 L (N 251 L L)) (N 223 L (N 255 L L)))))) (N (0, L) (N (0, L)
  L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 156 L (N 252 L L))) (N 154 (N 0
  L (N 250 L L)) (N 222 L (N 254 L L)))) (N 153 (N 0 (N 0 L (N 249 L L)) (N 221 L (N 253 L L))) (N
  155 (N 0 L (N 251 L L)) (N 223 L (N 255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256
  L L)) (N 224 L L)) (N 92 L (N 252 L L))) (N 90 (N 0 L (N 250 L L)) (N 222 L (N 254 L L)))) (N 89
  (N 0 (N 0 L (N 249 L L)) (N 221 L (N 253 L L))) (N 91 (N 0 L (N 251 L L)) (N 223 L (N 255 L
  L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 220 L (N 252 L L))) (N
  218 (N 0 L (N 250 L L)) (N 222 L (N 254 L L)))) (N 217 (N 0 (N 0 L (N 249 L L)) (N 221 L (N 253 L
  L))) (N 219 (N 0 L (N 251 L L)) (N 223 L (N 255 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0
  L (N 256 L L)) (N 192 L L)) (N 60 L (N 252 L L))) (N 58 (N 0 L (N 250 L L)) (N 190 L (N 254 L
  L)))) (N 57 (N 0 (N 0 L (N 249 L L)) (N 189 L (N 253 L L))) (N 59 (N 0 L (N 251 L L)) (N 191 L (N
  255 L L)))))) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 188 L (N
  252 L L))) (N 186 (N 0 L (N 250 L L)) (N 190 L (N 254 L L)))) (N 185 (N 0 (N 0 L (N 249 L L)) (N
  189 L (N 253 L L))) (N 187 (N 0 L (N 251 L L)) (N 191 L (N 255 L L)))))) L L)) (N (16, (N 0 (N 0
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 124 L (N 252 L L))) (N 122 (N 0 L (N 250 L L)) (N
  126 L (N 254 L L)))) (N 121 (N 0 (N 0 L (N 249 L L)) (N 125 L (N 253 L L))) (N 123 (N 0 L (N 251 L
  L)) (N 127 L (N 255 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 250 L (N
  254 L L))) (N 249 (N 0 L (N 253 L L)) (N 251 L (N 255 L L))))) L L)))))) (N (0, L) (N (0, L) (N
  (0, L) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 136 L
  (N 248 L L))) (N 134 (N 0 L (N 246 L L)) (N 238 L (N 254 L L)))) (N 133 (N 0 (N 0 L (N 245 L L))
  (N 237 L (N 253 L L))) (N 135 (N 0 L (N 247 L L)) (N 239 L (N 255 L L)))))) L L)) (N (16, (N 0 (N
  0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 72 L (N 248 L L))) (N 70 (N 0 L (N 246 L L)) (N
  238 L (N 254 L L)))) (N 69 (N 0 (N 0 L (N 245 L L)) (N 237 L (N 253 L L))) (N 71 (N 0 L (N 247 L
  L)) (N 239 L (N 255 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N
  200 L (N 248 L L))) (N 198 (N 0 L (N 246 L L)) (N 238 L (N 254 L L)))) (N 197 (N 0 (N 0 L (N 245 L
  L)) (N 237 L (N 253 L L))) (N 199 (N 0 L (N 247 L L)) (N 239 L (N 255 L L)))))) L L))) (N (16, (N
  0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 40 L (N 248 L L))) (N 38 (N 0 L (N 246 L L))
  (N 238 L (N 254 L L)))) (N 37 (N 0 (N 0 L (N 245 L L)) (N 237 L (N 253 L L))) (N 39 (N 0 L (N 247
  L L)) (N 239 L (N 255 L L)))))) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240
  L L)) (N 168 L (N 248 L L))) (N 166 (N 0 L (N 246 L L)) (N 238 L (N 254 L L)))) (N 165 (N 0 (N 0 L
  (N 245 L L)) (N 237 L (N 253 L L))) (N 167 (N 0 L (N 247 L L)) (N 239 L (N 255 L L)))))) L L)) (N
  (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 104 L (N 248 L L))) (N 102 (N 0 L (N
  246 L L)) (N 238 L (N 254 L L)))) (N 101 (N 0 (N 0 L (N 245 L L)) (N 237 L (N 253 L L))) (N 103 (N
  0 L (N 247 L L)) (N 239 L (N 255 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N
  240 L L)) (N 232 L (N 248 L L))) (N 230 (N 0 L (N 246 L L)) (N 238 L (N 254 L L)))) (N 229 (N 0 (N
  0 L (N 245 L L)) (N 237 L (N 253 L L))) (N 231 (N 0 L (N 247 L L)) (N 239 L (N 255 L L)))))) L
  L)))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 24 L (N 248 L L))) (N 22 (N
  0 L (N 246 L L)) (N 222 L (N 254 L L)))) (N 21 (N 0 (N 0 L (N 245 L L)) (N 221 L (N 253 L L))) (N
  23 (N 0 L (N 247 L L)) (N 223 L (N 255 L L)))))) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0
  (N 0 L (N 256 L L)) (N 224 L L)) (N 152 L (N 248 L L))) (N 150 (N 0 L (N 246 L L)) (N 222 L (N 254
  L L)))) (N 149 (N 0 (N 0 L (N 245 L L)) (N 221 L (N 253 L L))) (N 151 (N 0 L (N 247 L L)) (N 223 L
  (N 255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 88 L (N 248
  L L))) (N 86 (N 0 L (N 246 L L)) (N 222 L (N 254 L L)))) (N 85 (N 0 (N 0 L (N 245 L L)) (N 221 L
  (N 253 L L))) (N 87 (N 0 L (N 247 L L)) (N 223 L (N 255 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N
  0 L (N 256 L L)) (N 224 L L)) (N 216 L (N 248 L L))) (N 214 (N 0 L (N 246 L L)) (N 222 L (N 254 L
  L)))) (N 213 (N 0 (N 0 L (N 245 L L)) (N 221 L (N 253 L L))) (N 215 (N 0 L (N 247 L L)) (N 223 L
  (N 255 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 56 L (N
  248 L L))) (N 54 (N 0 L (N 246 L L)) (N 190 L (N 254 L L)))) (N 53 (N 0 (N 0 L (N 245 L L)) (N 189
  L (N 253 L L))) (N 55 (N 0 L (N 247 L L)) (N 191 L (N 255 L L)))))) (N (0, L) L (N (16, (N 0 (N 0
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 184 L (N 248 L L))) (N 182 (N 0 L (N 246 L L)) (N
  190 L (N 254 L L)))) (N 181 (N 0 (N 0 L (N 245 L L)) (N 189 L (N 253 L L))) (N 183 (N 0 L (N 247 L
  L)) (N 191 L (N 255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L))
  (N 120 L (N 248 L L))) (N 118 (N 0 L (N 246 L L)) (N 126 L (N 254 L L)))) (N 117 (N 0 (N 0 L (N
  245 L L)) (N 125 L (N 253 L L))) (N 119 (N 0 L (N 247 L L)) (N 127 L (N 255 L L)))))) L (N (8, (N
  0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 246 L (N 254 L L))) (N 245 (N 0 L (N 253 L L)) (N
  247 L (N 255 L L))))) L L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N
  0 (N 0 L (N 256 L L)) (N 224 L L)) (N 208 L (N 240 L L))) (N 142 (N 0 L (N 238 L L)) (N 222 L (N
  254 L L)))) (N 141 (N 0 (N 0 L (N 237 L L)) (N 221 L (N 253 L L))) (N 143 (N 0 L (N 239 L L)) (N
  223 L (N 255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 208 L
  (N 240 L L))) (N 78 (N 0 L (N 238 L L)) (N 222 L (N 254 L L)))) (N 77 (N 0 (N 0 L (N 237 L L)) (N
  221 L (N 253 L L))) (N 79 (N 0 L (N 239 L L)) (N 223 L (N 255 L L)))))) L (N (16, (N 0 (N 0 (N 0
  (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 208 L (N 240 L L))) (N 206 (N 0 L (N 238 L L)) (N 222 L
  (N 254 L L)))) (N 205 (N 0 (N 0 L (N 237 L L)) (N 221 L (N 253 L L))) (N 207 (N 0 L (N 239 L L))
  (N 223 L (N 255 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N
  48 L (N 240 L L))) (N 46 (N 0 L (N 238 L L)) (N 190 L (N 254 L L)))) (N 45 (N 0 (N 0 L (N 237 L
  L)) (N 189 L (N 253 L L))) (N 47 (N 0 L (N 239 L L)) (N 191 L (N 255 L L)))))) (N (0, L) L (N (16,
  (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 176 L (N 240 L L))) (N 174 (N 0 L (N 238 L
  L)) (N 190 L (N 254 L L)))) (N 173 (N 0 (N 0 L (N 237 L L)) (N 189 L (N 253 L L))) (N 175 (N 0 L
  (N 239 L L)) (N 191 L (N 255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N
  128 L L)) (N 112 L (N 240 L L))) (N 110 (N 0 L (N 238 L L)) (N 126 L (N 254 L L)))) (N 109 (N 0 (N
  0 L (N 237 L L)) (N 125 L (N 253 L L))) (N 111 (N 0 L (N 239 L L)) (N 127 L (N 255 L L)))))) L (N
  (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 238 L (N 254 L L))) (N 237 (N 0 L (N 253 L
  L)) (N 239 L (N 255 L L))))) L L)))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L))
  (N 32 L (N 224 L L))) (N 30 (N 0 L (N 222 L L)) (N 190 L (N 254 L L)))) (N 29 (N 0 (N 0 L (N 221 L
  L)) (N 189 L (N 253 L L))) (N 31 (N 0 L (N 223 L L)) (N 191 L (N 255 L L)))))) (N (0, L) (N (0, L)
  L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 160 L (N 224 L L))) (N 158 (N 0
  L (N 222 L L)) (N 190 L (N 254 L L)))) (N 157 (N 0 (N 0 L (N 221 L L)) (N 189 L (N 253 L L))) (N
  159 (N 0 L (N 223 L L)) (N 191 L (N 255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256
  L L)) (N 128 L L)) (N 96 L (N 224 L L))) (N 94 (N 0 L (N 222 L L)) (N 126 L (N 254 L L)))) (N 93
  (N 0 (N 0 L (N 221 L L)) (N 125 L (N 253 L L))) (N 95 (N 0 L (N 223 L L)) (N 127 L (N 255 L
  L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 222 L (N 254 L L))) (N 221 (N
  0 L (N 253 L L)) (N 223 L (N 255 L L))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L))
  (N 128 L L)) (N 64 L (N 192 L L))) (N 62 (N 0 L (N 190 L L)) (N 126 L (N 254 L L)))) (N 61 (N 0 (N
  0 L (N 189 L L)) (N 125 L (N 253 L L))) (N 63 (N 0 L (N 191 L L)) (N 127 L (N 255 L L)))))) (N (0,
  L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 190 L (N 254 L L))) (N 189 (N 0 L
  (N 253 L L)) (N 191 L (N 255 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L))
  (N 126 L (N 254 L L))) (N 125 (N 0 L (N 253 L L)) (N 127 L (N 255 L L))))) L (N (4, (N 0 (N 0 (N 0
  L (N 256 L L)) (N 254 L L)) (N 253 L (N 255 L L)))) L L))))))) (N (0, L) (N (0, L) (N (0, L) (N
  (0, L) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 176 L
  (N 240 L L))) (N 140 (N 0 L (N 204 L L)) (N 188 L (N 252 L L)))) (N 131 (N 0 (N 0 L (N 195 L L))
  (N 179 L (N 243 L L))) (N 143 (N 0 L (N 207 L L)) (N 191 L (N 255 L L)))))) L L)) (N (16, (N 0 (N
  0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 112 L (N 240 L L))) (N 76 (N 0 L (N 204 L L)) (N
  124 L (N 252 L L)))) (N 67 (N 0 (N 0 L (N 195 L L)) (N 115 L (N 243 L L))) (N 79 (N 0 L (N 207 L
  L)) (N 127 L (N 255 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 204 L (N
  252 L L))) (N 195 (N 0 L (N 243 L L)) (N 207 L (N 255 L L))))) L L))) (N (8, (N 0 (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 240 L L)) (N 44 L (N 252 L L))) (N 35 (N 0 L (N 243 L L)) (N 47 L (N 255 L L)))))
  (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 172 L (N 252 L L))) (N 163
  (N 0 L (N 243 L L)) (N 175 L (N 255 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N
  240 L L)) (N 108 L (N 252 L L))) (N 99 (N 0 L (N 243 L L)) (N 111 L (N 255 L L))))) L (N (8, (N 0
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 236 L (N 252 L L))) (N 227 (N 0 L (N 243 L L)) (N
  239 L (N 255 L L))))) L L)))) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 28 L (N
  252 L L))) (N 19 (N 0 L (N 243 L L)) (N 31 L (N 255 L L))))) (N (0, L) (N (0, L) L (N (8, (N 0 (N
  0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 156 L (N 252 L L))) (N 147 (N 0 L (N 243 L L)) (N 159 L
  (N 255 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 92 L (N 252 L L)))
  (N 83 (N 0 L (N 243 L L)) (N 95 L (N 255 L L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N
  224 L L)) (N 220 L (N 252 L L))) (N 211 (N 0 L (N 243 L L)) (N 223 L (N 255 L L))))) L L))) (N (8,
  (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 60 L (N 252 L L))) (N 51 (N 0 L (N 243 L L)) (N
  63 L (N 255 L L))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 188 L
  (N 252 L L))) (N 179 (N 0 L (N 243 L L)) (N 191 L (N 255 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0
  L (N 256 L L)) (N 128 L L)) (N 124 L (N 252 L L))) (N 115 (N 0 L (N 243 L L)) (N 127 L (N 255 L
  L))))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 243 L (N 255 L L)))) L L))))) (N (0,
  L) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 139 L (N
  255 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 75 L (N 255 L L)))) L (N
  (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 203 L (N 255 L L)))) L L))) (N (4, (N 0 (N 0 (N
  0 L (N 256 L L)) (N 252 L L)) (N 43 L (N 255 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 252 L L)) (N 171 L (N 255 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L))
  (N 107 L (N 255 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 235 L (N 255 L
  L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 27 L (N 255 L L)))) (N (0, L)
  (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 155 L (N 255 L L)))) L L)) (N (4,
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 91 L (N 255 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256
  L L)) (N 252 L L)) (N 219 L (N 255 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L
  L)) (N 59 L (N 255 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 187 L
  (N 255 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 123 L (N 255 L L)))) L
  (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 251 L (N 255 L L)))) L L)))))) (N (0, L) (N
  (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 135 L
  (N 255 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 71 L (N 255 L L)))) L (N
  (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 199 L (N 255 L L)))) L L))) (N (4, (N 0 (N 0 (N
  0 L (N 256 L L)) (N 248 L L)) (N 39 L (N 255 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 248 L L)) (N 167 L (N 255 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L))
  (N 103 L (N 255 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 231 L (N 255 L
  L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 23 L (N 255 L L)))) (N (0, L)
  (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 151 L (N 255 L L)))) L L)) (N (4,
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 87 L (N 255 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256
  L L)) (N 248 L L)) (N 215 L (N 255 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L
  L)) (N 55 L (N 255 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 183 L
  (N 255 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 119 L (N 255 L L)))) L
  (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 247 L (N 255 L L)))) L L))))) (N (0, L) (N
  (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 143 L (N 255 L
  L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 79 L (N 255 L L)))) L (N (4, (N 0
  (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 207 L (N 255 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N
  256 L L)) (N 240 L L)) (N 47 L (N 255 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N
  240 L L)) (N 175 L (N 255 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 111 L
  (N 255 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 239 L (N 255 L L)))) L L))))
  (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 31 L (N 255 L L)))) (N (0, L) (N (0, L) L (N
  (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 159 L (N 255 L L)))) L L)) (N (4, (N 0 (N 0 (N 0
  L (N 256 L L)) (N 224 L L)) (N 95 L (N 255 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L
  L)) (N 223 L (N 255 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 63 L (N
  255 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 191 L (N 255 L L))))
  L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 127 L (N 255 L L)))) L (N (2, (N 0 (N 0
  L (N 256 L L)) (N 255 L L))) L L)))))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0,
  L) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 140 L (N 252 L L))) (N
  130 (N 0 L (N 242 L L)) (N 142 L (N 254 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L))
  (N 240 L L)) (N 76 L (N 252 L L))) (N 66 (N 0 L (N 242 L L)) (N 78 L (N 254 L L))))) L (N (8, (N 0
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 204 L (N 252 L L))) (N 194 (N 0 L (N 242 L L)) (N
  206 L (N 254 L L))))) L L))) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 44 L (N 252
  L L))) (N 34 (N 0 L (N 242 L L)) (N 46 L (N 254 L L))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 240 L L)) (N 172 L (N 252 L L))) (N 162 (N 0 L (N 242 L L)) (N 174 L (N 254 L
  L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 108 L (N 252 L L))) (N 98
  (N 0 L (N 242 L L)) (N 110 L (N 254 L L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L
  L)) (N 236 L (N 252 L L))) (N 226 (N 0 L (N 242 L L)) (N 238 L (N 254 L L))))) L L)))) (N (8, (N 0
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 28 L (N 252 L L))) (N 18 (N 0 L (N 242 L L)) (N 30 L
  (N 254 L L))))) (N (0, L) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N
  156 L (N 252 L L))) (N 146 (N 0 L (N 242 L L)) (N 158 L (N 254 L L))))) L L)) (N (8, (N 0 (N 0 (N
  0 (N 0 L (N 256 L L)) (N 224 L L)) (N 92 L (N 252 L L))) (N 82 (N 0 L (N 242 L L)) (N 94 L (N 254
  L L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 220 L (N 252 L L))) (N 210 (N
  0 L (N 242 L L)) (N 222 L (N 254 L L))))) L L))) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192
  L L)) (N 60 L (N 252 L L))) (N 50 (N 0 L (N 242 L L)) (N 62 L (N 254 L L))))) (N (0, L) L (N (8,
  (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 188 L (N 252 L L))) (N 178 (N 0 L (N 242 L L))
  (N 190 L (N 254 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 124 L (N
  252 L L))) (N 114 (N 0 L (N 242 L L)) (N 126 L (N 254 L L))))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 252 L L)) (N 242 L (N 254 L L)))) L L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (4,
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 138 L (N 254 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 252 L L)) (N 74 L (N 254 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L
  L)) (N 202 L (N 254 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 42 L (N
  254 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 170 L (N 254 L L))))
  L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 106 L (N 254 L L)))) L (N (4, (N 0 (N 0
  (N 0 L (N 256 L L)) (N 252 L L)) (N 234 L (N 254 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 252 L L)) (N 26 L (N 254 L L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L))
  (N 252 L L)) (N 154 L (N 254 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 90
  L (N 254 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 218 L (N 254 L L)))) L
  L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 58 L (N 254 L L)))) (N (0, L) L (N (4,
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 186 L (N 254 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 252 L L)) (N 122 L (N 254 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L
  L)) (N 250 L (N 254 L L)))) L L)))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (4,
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 134 L (N 254 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 248 L L)) (N 70 L (N 254 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L
  L)) (N 198 L (N 254 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 38 L (N
  254 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 166 L (N 254 L L))))
  L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 102 L (N 254 L L)))) L (N (4, (N 0 (N 0
  (N 0 L (N 256 L L)) (N 248 L L)) (N 230 L (N 254 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 248 L L)) (N 22 L (N 254 L L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L))
  (N 248 L L)) (N 150 L (N 254 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 86
  L (N 254 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 214 L (N 254 L L)))) L
  L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 54 L (N 254 L L)))) (N (0, L) L (N (4,
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 182 L (N 254 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 248 L L)) (N 118 L (N 254 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L
  L)) (N 246 L (N 254 L L)))) L L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N
  0 L (N 256 L L)) (N 240 L L)) (N 142 L (N 254 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L))
  (N 240 L L)) (N 78 L (N 254 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 206 L
  (N 254 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 46 L (N 254 L L)))) (N
  (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 174 L (N 254 L L)))) L L)) (N (4, (N
  0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 110 L (N 254 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 240 L L)) (N 238 L (N 254 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L))
  (N 30 L (N 254 L L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N
  158 L (N 254 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 94 L (N 254 L
  L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 222 L (N 254 L L)))) L L))) (N (4, (N
  0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 62 L (N 254 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 192 L L)) (N 190 L (N 254 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N
  128 L L)) (N 126 L (N 254 L L)))) L (N (2, (N 0 (N 0 L (N 256 L L)) (N 254 L L))) L L))))))) (N
  (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N
  256 L L)) (N 224 L L)) (N 208 L (N 240 L L))) (N 136 (N 0 L (N 232 L L)) (N 216 L (N 248 L L))))
  (N 132 (N 0 (N 0 L (N 228 L L)) (N 212 L (N 244 L L))) (N 140 (N 0 L (N 236 L L)) (N 220 L (N 252
  L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 208 L (N 240 L
  L))) (N 72 (N 0 L (N 232 L L)) (N 216 L (N 248 L L)))) (N 68 (N 0 (N 0 L (N 228 L L)) (N 212 L (N
  244 L L))) (N 76 (N 0 L (N 236 L L)) (N 220 L (N 252 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0
  L (N 256 L L)) (N 224 L L)) (N 208 L (N 240 L L))) (N 200 (N 0 L (N 232 L L)) (N 216 L (N 248 L
  L)))) (N 196 (N 0 (N 0 L (N 228 L L)) (N 212 L (N 244 L L))) (N 204 (N 0 L (N 236 L L)) (N 220 L
  (N 252 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 48 L (N
  240 L L))) (N 40 (N 0 L (N 232 L L)) (N 184 L (N 248 L L)))) (N 36 (N 0 (N 0 L (N 228 L L)) (N 180
  L (N 244 L L))) (N 44 (N 0 L (N 236 L L)) (N 188 L (N 252 L L)))))) (N (0, L) L (N (16, (N 0 (N 0
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 176 L (N 240 L L))) (N 168 (N 0 L (N 232 L L)) (N
  184 L (N 248 L L)))) (N 164 (N 0 (N 0 L (N 228 L L)) (N 180 L (N 244 L L))) (N 172 (N 0 L (N 236 L
  L)) (N 188 L (N 252 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L))
  (N 112 L (N 240 L L))) (N 104 (N 0 L (N 232 L L)) (N 120 L (N 248 L L)))) (N 100 (N 0 (N 0 L (N
  228 L L)) (N 116 L (N 244 L L))) (N 108 (N 0 L (N 236 L L)) (N 124 L (N 252 L L)))))) L (N (8, (N
  0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 232 L (N 248 L L))) (N 228 (N 0 L (N 244 L L)) (N
  236 L (N 252 L L))))) L L)))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 32 L
  (N 224 L L))) (N 24 (N 0 L (N 216 L L)) (N 184 L (N 248 L L)))) (N 20 (N 0 (N 0 L (N 212 L L)) (N
  180 L (N 244 L L))) (N 28 (N 0 L (N 220 L L)) (N 188 L (N 252 L L)))))) (N (0, L) (N (0, L) L (N
  (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 160 L (N 224 L L))) (N 152 (N 0 L (N
  216 L L)) (N 184 L (N 248 L L)))) (N 148 (N 0 (N 0 L (N 212 L L)) (N 180 L (N 244 L L))) (N 156 (N
  0 L (N 220 L L)) (N 188 L (N 252 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L))
  (N 128 L L)) (N 96 L (N 224 L L))) (N 88 (N 0 L (N 216 L L)) (N 120 L (N 248 L L)))) (N 84 (N 0 (N
  0 L (N 212 L L)) (N 116 L (N 244 L L))) (N 92 (N 0 L (N 220 L L)) (N 124 L (N 252 L L)))))) L (N
  (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 216 L (N 248 L L))) (N 212 (N 0 L (N 244 L
  L)) (N 220 L (N 252 L L))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L))
  (N 64 L (N 192 L L))) (N 56 (N 0 L (N 184 L L)) (N 120 L (N 248 L L)))) (N 52 (N 0 (N 0 L (N 180 L
  L)) (N 116 L (N 244 L L))) (N 60 (N 0 L (N 188 L L)) (N 124 L (N 252 L L)))))) (N (0, L) L (N (8,
  (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 184 L (N 248 L L))) (N 180 (N 0 L (N 244 L L))
  (N 188 L (N 252 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 120 L (N
  248 L L))) (N 116 (N 0 L (N 244 L L)) (N 124 L (N 252 L L))))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 248 L L)) (N 244 L (N 252 L L)))) L L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (4,
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 140 L (N 252 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 240 L L)) (N 76 L (N 252 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L
  L)) (N 204 L (N 252 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 44 L (N
  252 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 172 L (N 252 L L))))
  L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 108 L (N 252 L L)))) L (N (4, (N 0 (N 0
  (N 0 L (N 256 L L)) (N 240 L L)) (N 236 L (N 252 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 224 L L)) (N 28 L (N 252 L L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L))
  (N 224 L L)) (N 156 L (N 252 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 92
  L (N 252 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 220 L (N 252 L L)))) L
  L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 60 L (N 252 L L)))) (N (0, L) L (N (4,
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 188 L (N 252 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 128 L L)) (N 124 L (N 252 L L)))) L (N (2, (N 0 (N 0 L (N 256 L L)) (N 252 L L)))
  L L)))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L))
  (N 240 L L)) (N 136 L (N 248 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 72
  L (N 248 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 200 L (N 248 L L)))) L
  L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 40 L (N 248 L L)))) (N (0, L) L (N (4,
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 168 L (N 248 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 240 L L)) (N 104 L (N 248 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L
  L)) (N 232 L (N 248 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 24 L (N
  248 L L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 152 L (N
  248 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 88 L (N 248 L L)))) L (N
  (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 216 L (N 248 L L)))) L L))) (N (4, (N 0 (N 0 (N
  0 L (N 256 L L)) (N 192 L L)) (N 56 L (N 248 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 192 L L)) (N 184 L (N 248 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L))
  (N 120 L (N 248 L L)))) L (N (2, (N 0 (N 0 L (N 256 L L)) (N 248 L L))) L L))))) (N (16, (N 0 (N 0
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 64 L (N 192 L L))) (N 32 (N 0 L (N 160 L L)) (N 96 L
  (N 224 L L)))) (N 16 (N 0 (N 0 L (N 144 L L)) (N 80 L (N 208 L L))) (N 48 (N 0 L (N 176 L L)) (N
  112 L (N 240 L L)))))) (N (0, L) (N (0, L) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L))
  (N 192 L L)) (N 160 L (N 224 L L))) (N 144 (N 0 L (N 208 L L)) (N 176 L (N 240 L L))))) L L)) (N
  (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 96 L (N 224 L L))) (N 80 (N 0 L (N 208 L
  L)) (N 112 L (N 240 L L))))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 208 L (N 240 L
  L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 48 L (N 240 L L)))) (N (0, L) L
  (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 176 L (N 240 L L)))) L L)) (N (4, (N 0 (N 0
  (N 0 L (N 256 L L)) (N 128 L L)) (N 112 L (N 240 L L)))) L (N (2, (N 0 (N 0 L (N 256 L L)) (N 240
  L L))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 32 L (N 224 L L)))) (N (0, L)
  (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 160 L (N 224 L L)))) L L)) (N (4,
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 96 L (N 224 L L)))) L (N (2, (N 0 (N 0 L (N 256 L
  L)) (N 224 L L))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 64 L (N 192 L L))))
  (N (0, L) L (N (2, (N 0 (N 0 L (N 256 L L)) (N 192 L L))) L L)) (N (2, (N 0 (N 0 L (N 256 L L)) (N
  128 L L))) L (N (1, (N 0 L (N 256 L L))) L L)))))))))

private theorem a7_table_ok : checkTable 128 1 a7Tbl = true := by decide

private theorem a8_ok_1 : allRange 15 80 (checkRow 256 a8Tbl) = true := by decide
private theorem a8_ok_2 : allRange 80 140 (checkRow 256 a8Tbl) = true := by decide
private theorem a8_ok_3 : allRange 140 200 (checkRow 256 a8Tbl) = true := by decide
private theorem a8_ok_4 : allRange 200 256 (checkRow 256 a8Tbl) = true := by decide

private theorem a8_row_ok {a : ℕ} (ha1 : 15 ≤ a) (ha2 : a < 256) :
    checkRow 256 a8Tbl a = true := by
  by_cases h1 : a < 80
  · exact allRange_spec a8_ok_1 ha1 h1
  · by_cases h2 : a < 140
    · exact allRange_spec a8_ok_2 (by omega) h2
    · by_cases h3 : a < 200
      · exact allRange_spec a8_ok_3 (by omega) h3
      · exact allRange_spec a8_ok_4 (by omega) ha2

private theorem a7_val {a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 128) (hb1 : 1 ≤ b) (hb2 : b ≤ 128) :
    value 128 a b = tblLookup 128 a7Tbl a b :=
  checkTable_spec (by omega) (by omega) a7_table_ok a b ha1 ha2 hb1 hb2

private theorem a8_val {a b : ℕ} (ha1 : 15 ≤ a) (ha2 : a ≤ 256) (hb1 : 1 ≤ b) (hb2 : b ≤ 256) :
    value 256 a b = tblLookup 256 a8Tbl a b := by
  have hok : checkTable 256 15 a8Tbl = true := by
    unfold checkTable allRange
    suffices h : ∀ m start, 15 ≤ start → start + m ≤ 256 →
        allRangeGo (checkRow 256 a8Tbl) m start = true from h (256 - 15) 15 (by omega) (by omega)
    intro m
    induction m with
    | zero => intro _ _ _; rfl
    | succ m ih =>
      intro start h1 h2
      unfold allRangeGo
      rw [a8_row_ok h1 (by omega), ih (start + 1) (by omega) (by omega)]
      rfl
  exact checkTable_spec (by omega) (by omega) hok a b ha1 ha2 hb1 hb2

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

/-- Local congruence for `A_7` products at the inclusive ceiling `γ 6`. -/
private theorem agree_mul_six (z : Self ho) {a b c : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 128) (hb1 : 1 ≤ b) (hb2 : b ≤ 128)
    (heq : tblLookup 128 a7Tbl a b = c) :
    RealizeAbstractRestriction.Agree (Alg) (gamma (Alg) z 6)
      ((Alg).app (num (Alg) z a) (num (Alg) z b)) (num (Alg) z c) := by
  have hv : value 128 a b = c := (a7_val ha1 ha2 hb1 hb2).trans heq
  rw [← hv]
  have hhigh : gamma (Alg) z 6 < (Alg).crit (num (Alg) z 128) := by
    change gamma (Alg) z 6 < gamma (Alg) z 7
    exact RealizeAbstractTables.strict (Alg) z (show 6 < 7 by decide)
  exact RealizeAbstractTables.table_mul (Alg) z 128 hhigh a b (by omega) ha2 (by omega) hb2

/-- Exact action equality for `A_7` products whenever either side lies strictly below `γ 7`. -/
private theorem act_app_eq_of_a7_lt_gamma_seven (z : Self ho) {a b c : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 128) (hb1 : 1 ≤ b) (hb2 : b ≤ 128)
    (heq : tblLookup 128 a7Tbl a b = c) (x : Set.Iio o)
    (hlt : (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) x < gamma (Alg) z 7 ∨
           (Alg).act (num (Alg) z c) x < gamma (Alg) z 7) :
    (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) x = (Alg).act (num (Alg) z c) x := by
  have hv : value 128 a b = c := (a7_val ha1 ha2 hb1 hb2).trans heq
  rcases hlt with h1 | h2
  · have hhigh : (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) x <
        (Alg).crit (num (Alg) z 128) := h1
    have hag := RealizeAbstractTables.table_mul (Alg) z 128 hhigh a b (by omega) ha2 (by omega) hb2
    rw [hv] at hag
    exact hag.act x (.inl le_rfl)
  · have hhigh : (Alg).act (num (Alg) z c) x < (Alg).crit (num (Alg) z 128) := h2
    have hag := RealizeAbstractTables.table_mul (Alg) z 128 hhigh a b (by omega) ha2 (by omega) hb2
    rw [hv] at hag
    exact hag.act x (.inr le_rfl)

/-- If `a *_7 b = 128`, then `a(crit b) ≥ γ 7`. -/
private theorem act_crit_ge_gamma_seven_of_a7_top (z : Self ho) {a b : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 128) (hb1 : 1 ≤ b) (hb2 : b ≤ 128)
    (heq : tblLookup 128 a7Tbl a b = 128) :
    gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z a) ((Alg).crit (num (Alg) z b)) := by
  by_contra! hlt
  have hhigh : (Alg).crit ((Alg).app (num (Alg) z a) (num (Alg) z b)) <
      (Alg).crit (num (Alg) z 128) := by
    rwa [(Alg).crit_app]
  have hv : value 128 a b = 128 := (a7_val ha1 ha2 hb1 hb2).trans heq
  have hag := RealizeAbstractTables.table_mul (Alg) z 128 hhigh a b (by omega) ha2 (by omega) hb2
  rw [hv] at hag
  exact hhigh.ne (hag.crit (.inl le_rfl))

/-- Exact `A_8` identity `15 *_8 8 = 128` yields `15(γ 3) = γ 7` unconditionally. -/
theorem act_num_fifteen_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 15) (gamma (Alg) z 3) = gamma (Alg) z 7 := by
  have hv : value 256 15 8 = 128 := by
    rw [a8_val (by omega) (by omega) (by omega) (by omega)]
    decide
  have hhigh : gamma (Alg) z 7 < (Alg).crit (num (Alg) z 256) := by
    change gamma (Alg) z 7 < gamma (Alg) z 8
    exact RealizeAbstractTables.strict (Alg) z (show 7 < 8 by decide)
  have hag := RealizeAbstractTables.table_mul (Alg) z 256 hhigh 15 8
    (by omega) (by omega) (by omega) (by omega)
  rw [hv] at hag
  change (Alg).act (num (Alg) z 15) ((Alg).crit (num (Alg) z 8)) = (Alg).crit (num (Alg) z 128)
  rw [← (Alg).crit_app]
  exact hag.crit (.inr le_rfl)

/-- Exact shifted critical point `gamma (num z 16) 3 = γ 7`. -/
theorem gamma_shifted_sixteen_three (z : Self ho) :
    gamma (Alg) (num (Alg) z 16) 3 = gamma (Alg) z 7 := by
  rw [← act_num_fifteen_gamma z 3, act_num_fifteen_gamma_three z]

/-- Exact shifted critical point `gamma (num z 16) 1 = γ 5`. -/
theorem gamma_shifted_sixteen_one (z : Self ho) :
    gamma (Alg) (num (Alg) z 16) 1 = gamma (Alg) z 5 := by
  have hag := agree_mul_six z (a := 16) (b := 16) (c := 32)
    (by omega) (by omega) (by omega) (by omega) (by decide)
  have hle : (Alg).crit (num (Alg) z 32) ≤ gamma (Alg) z 6 :=
    (RealizeAbstractTables.strict (Alg) z (show 5 < 6 by decide)).le
  exact hag.crit (.inr hle)

/-- Exact shifted critical point `gamma (num z 16) 2 = γ 6`. -/
theorem gamma_shifted_sixteen_two (z : Self ho) :
    gamma (Alg) (num (Alg) z 16) 2 = gamma (Alg) z 6 := by
  have h2 := agree_mul_six z (a := 16) (b := 16) (c := 32)
    (by omega) (by omega) (by omega) (by omega) (by decide)
  have h3 : RealizeAbstractRestriction.Agree (Alg) (gamma (Alg) z 6)
      (num (Alg) (num (Alg) z 16) 3) (num (Alg) z 48) :=
    (h2.right _).trans (agree_mul_six z (a := 32) (b := 16) (c := 48)
      (by omega) (by omega) (by omega) (by omega) (by decide))
  have h4 : RealizeAbstractRestriction.Agree (Alg) (gamma (Alg) z 6)
      (num (Alg) (num (Alg) z 16) 4) (num (Alg) z 64) :=
    (h3.right _).trans (agree_mul_six z (a := 48) (b := 16) (c := 64)
      (by omega) (by omega) (by omega) (by omega) (by decide))
  exact h4.crit (.inr le_rfl)

theorem act_num_sixteen_gamma_four (z : Self ho) :
    (Alg).act (num (Alg) z 16) (gamma (Alg) z 4) = gamma (Alg) z 5 := by
  have h : (Alg).act (num (Alg) z 16) ((Alg).crit (num (Alg) z 16)) =
      gamma (Alg) (num (Alg) z 16) 1 := by
    change (Alg).act (num (Alg) z 16) ((Alg).crit (num (Alg) z 16)) =
      (Alg).crit ((Alg).app (num (Alg) z 16) (num (Alg) z 16))
    rw [(Alg).crit_app]
  rw [← gamma_shifted_sixteen_one z]
  exact h

theorem act_num_sixteen_gamma_five (z : Self ho) :
    (Alg).act (num (Alg) z 16) (gamma (Alg) z 5) = gamma (Alg) z 6 := by
  have hag := agree_mul_six z (a := 16) (b := 32) (c := 64)
    (by omega) (by omega) (by omega) (by omega) (by decide)
  change (Alg).act (num (Alg) z 16) ((Alg).crit (num (Alg) z 32)) = (Alg).crit (num (Alg) z 64)
  rw [← (Alg).crit_app]
  exact hag.crit (.inr le_rfl)

theorem act_num_two_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 2) (gamma (Alg) z 3) = gamma (Alg) z 6 := by
  have hag := agree_mul_six z (a := 2) (b := 8) (c := 64)
    (by omega) (by omega) (by omega) (by omega) (by decide)
  change (Alg).act (num (Alg) z 2) ((Alg).crit (num (Alg) z 8)) = (Alg).crit (num (Alg) z 64)
  rw [← (Alg).crit_app]
  exact hag.crit (.inr le_rfl)

theorem gamma_five_lt_mu16 (z : Self ho) : gamma (Alg) z 5 < mu16 z := by
  have h : (Alg).act (num (Alg) z 16) ((Alg).crit (num (Alg) z 16)) = gamma (Alg) z 5 :=
    act_num_sixteen_gamma_four z
  have hlt := k1_lt_mu (num (Alg) z 16)
  change (Alg).act (num (Alg) z 16) ((Alg).crit (num (Alg) z 16)) < mu16 z at hlt
  rwa [h] at hlt

theorem mu16_lt_gamma_six (z : Self ho) : mu16 z < gamma (Alg) z 6 := by
  have hlt := mu_lt_k2 (num (Alg) z 16)
  change mu16 z < (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 16) ((Alg).crit (num (Alg) z 16))) at hlt
  have h1 : (Alg).act (num (Alg) z 16) ((Alg).crit (num (Alg) z 16)) = gamma (Alg) z 5 :=
    act_num_sixteen_gamma_four z
  rw [h1, act_num_sixteen_gamma_five z] at hlt
  exact hlt

private theorem k2_eq_gamma_two (z : Self ho) :
    (Alg).act z ((Alg).act z ((Alg).crit z)) = gamma (Alg) z 2 := by
  have hc2 : (Alg).crit (num (Alg) z 2) = (Alg).act z ((Alg).crit z) := by
    change (Alg).crit ((Alg).app z z) = (Alg).act z ((Alg).crit z)
    exact (Alg).crit_app z z
  have hfix : (Alg).act (num (Alg) z 2) ((Alg).crit z) = (Alg).crit z :=
    (Alg).crit_fix (num (Alg) z 2) ((Alg).crit z) (by rw [hc2]; exact (Alg).crit_lt z)
  have hc4 : gamma (Alg) z 2 = (Alg).act (num (Alg) z 3) ((Alg).crit z) := by
    change (Alg).crit ((Alg).app (num (Alg) z 3) z) = _
    exact (Alg).crit_app (num (Alg) z 3) z
  rw [hc4]
  change _ = (Alg).act ((Alg).app (num (Alg) z 2) z) ((Alg).crit z)
  conv_rhs => rw [← hfix]
  rw [(Alg).act_app]
  change _ = (Alg).act ((Alg).app z z) ((Alg).act z ((Alg).crit z))
  rw [(Alg).act_app]

private theorem act_num_four_gamma_two (z : Self ho) :
    (Alg).act (num (Alg) z 4) (gamma (Alg) z 2) = gamma (Alg) z 3 := by
  have hag := agree_mul_six z (a := 4) (b := 4) (c := 8)
    (by omega) (by omega) (by omega) (by omega) (by decide)
  have hle : (Alg).crit (num (Alg) z 8) ≤ gamma (Alg) z 6 :=
    (RealizeAbstractTables.strict (Alg) z (show 3 < 6 by decide)).le
  change (Alg).act (num (Alg) z 4) ((Alg).crit (num (Alg) z 4)) = (Alg).crit (num (Alg) z 8)
  rw [← (Alg).crit_app]
  exact hag.crit (.inr hle)

private theorem act_num_three_k1 (z : Self ho) :
    (Alg).act (num (Alg) z 3) ((Alg).act z ((Alg).crit z)) = gamma (Alg) z 3 := by
  have hag := agree_mul_six z (a := 3) (b := 2) (c := 8)
    (by omega) (by omega) (by omega) (by omega) (by decide)
  have hle : (Alg).crit (num (Alg) z 8) ≤ gamma (Alg) z 6 :=
    (RealizeAbstractTables.strict (Alg) z (show 3 < 6 by decide)).le
  have hc2 : (Alg).crit (num (Alg) z 2) = (Alg).act z ((Alg).crit z) :=
    (Alg).crit_app z z
  rw [← hc2]
  change (Alg).act (num (Alg) z 3) ((Alg).crit (num (Alg) z 2)) = (Alg).crit (num (Alg) z 8)
  rw [← (Alg).crit_app]
  exact hag.crit (.inr hle)

private theorem act_num_three_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 3) (gamma (Alg) z 3) = gamma (Alg) z 5 := by
  have h96 : (Alg).crit (num (Alg) z 96) = gamma (Alg) z 5 := by
    have hag := agree_mul_six z (a := 64) (b := 32) (c := 96)
      (by omega) (by omega) (by omega) (by omega) (by decide)
    have hcrit : (Alg).crit ((Alg).app (num (Alg) z 64) (num (Alg) z 32)) = gamma (Alg) z 5 := by
      rw [(Alg).crit_app]
      have h32 : (Alg).crit (num (Alg) z 32) = gamma (Alg) z 5 := by
        rw [show (32 : ℕ) = 2 ^ 5 by rfl]; rfl
      have h64 : (Alg).crit (num (Alg) z 64) = gamma (Alg) z 6 := by
        rw [show (64 : ℕ) = 2 ^ 6 by rfl]; rfl
      rw [h32]
      exact (Alg).crit_fix (num (Alg) z 64) (gamma (Alg) z 5)
        (h64.symm ▸ RealizeAbstractTables.strict (Alg) z (show 5 < 6 by decide))
    have hle : (Alg).crit ((Alg).app (num (Alg) z 64) (num (Alg) z 32)) ≤ gamma (Alg) z 6 := by
      rw [hcrit]; exact (RealizeAbstractTables.strict (Alg) z (show 5 < 6 by decide)).le
    rw [← hcrit]
    exact (hag.crit (.inl hle)).symm
  have hag := agree_mul_six z (a := 3) (b := 8) (c := 96)
    (by omega) (by omega) (by omega) (by omega) (by decide)
  have hle : (Alg).crit (num (Alg) z 96) ≤ gamma (Alg) z 6 := by
    rw [h96]; exact (RealizeAbstractTables.strict (Alg) z (show 5 < 6 by decide)).le
  have h8 : (Alg).crit (num (Alg) z 8) = gamma (Alg) z 3 := by
    rw [show (8 : ℕ) = 2 ^ 3 by rfl]; rfl
  rw [← h96, ← h8, ← (Alg).crit_app]
  exact hag.crit (.inr hle)

private theorem act_num_eight_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 8) (gamma (Alg) z 3) = gamma (Alg) z 4 := by
  have h16 : (Alg).crit (num (Alg) z 16) = gamma (Alg) z 4 := by
    rw [show (16 : ℕ) = 2 ^ 4 by rfl]; rfl
  have h32 : (Alg).crit (num (Alg) z 32) = gamma (Alg) z 5 := by
    rw [show (32 : ℕ) = 2 ^ 5 by rfl]; rfl
  have h64 : (Alg).crit (num (Alg) z 64) = gamma (Alg) z 6 := by
    rw [show (64 : ℕ) = 2 ^ 6 by rfl]; rfl
  have h48 : (Alg).crit (num (Alg) z 48) = gamma (Alg) z 4 := by
    have hag := agree_mul_six z (a := 32) (b := 16) (c := 48)
      (by omega) (by omega) (by omega) (by omega) (by decide)
    have hcrit : (Alg).crit ((Alg).app (num (Alg) z 32) (num (Alg) z 16)) = gamma (Alg) z 4 := by
      rw [(Alg).crit_app, h16]
      exact (Alg).crit_fix (num (Alg) z 32) (gamma (Alg) z 4)
        (h32.symm ▸ RealizeAbstractTables.strict (Alg) z (show 4 < 5 by decide))
    have hle : (Alg).crit ((Alg).app (num (Alg) z 32) (num (Alg) z 16)) ≤ gamma (Alg) z 6 := by
      rw [hcrit]; exact (RealizeAbstractTables.strict (Alg) z (show 4 < 6 by decide)).le
    rw [← hcrit]
    exact (hag.crit (.inl hle)).symm
  have h112 : (Alg).crit (num (Alg) z 112) = gamma (Alg) z 4 := by
    have hag := agree_mul_six z (a := 64) (b := 48) (c := 112)
      (by omega) (by omega) (by omega) (by omega) (by decide)
    have hcrit : (Alg).crit ((Alg).app (num (Alg) z 64) (num (Alg) z 48)) = gamma (Alg) z 4 := by
      rw [(Alg).crit_app, h48]
      exact (Alg).crit_fix (num (Alg) z 64) (gamma (Alg) z 4)
        (h64.symm ▸ RealizeAbstractTables.strict (Alg) z (show 4 < 6 by decide))
    have hle : (Alg).crit ((Alg).app (num (Alg) z 64) (num (Alg) z 48)) ≤ gamma (Alg) z 6 := by
      rw [hcrit]; exact (RealizeAbstractTables.strict (Alg) z (show 4 < 6 by decide)).le
    rw [← hcrit]
    exact (hag.crit (.inl hle)).symm
  have hag := agree_mul_six z (a := 8) (b := 8) (c := 112)
    (by omega) (by omega) (by omega) (by omega) (by decide)
  have hle : (Alg).crit (num (Alg) z 112) ≤ gamma (Alg) z 6 := by
    rw [h112]; exact (RealizeAbstractTables.strict (Alg) z (show 4 < 6 by decide)).le
  have h8 : (Alg).crit (num (Alg) z 8) = gamma (Alg) z 3 := by
    rw [show (8 : ℕ) = 2 ^ 3 by rfl]; rfl
  rw [← h112, ← h8, ← (Alg).crit_app]
  exact hag.crit (.inr hle)

end LaverTablesA7A8

/-! ## Section 3. Unconditional Stage-7 Shift and Threshold Laws -/

section StageSevenThresholds

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

private theorem crit_num_twelve (z : Self ho) :
    (Alg).crit (num (Alg) z 12) = gamma (Alg) z 2 := by
  have hag := agree_mul_six z (a := 8) (b := 4) (c := 12)
    (by omega) (by omega) (by omega) (by omega) (by decide)
  have h4 : (Alg).crit (num (Alg) z 4) = gamma (Alg) z 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl]; rfl
  have h8 : (Alg).crit (num (Alg) z 8) = gamma (Alg) z 3 := by
    rw [show (8 : ℕ) = 2 ^ 3 by rfl]; rfl
  have hcrit : (Alg).crit ((Alg).app (num (Alg) z 8) (num (Alg) z 4)) = gamma (Alg) z 2 := by
    rw [(Alg).crit_app, h4]
    exact (Alg).crit_fix (num (Alg) z 8) (gamma (Alg) z 2)
      (h8.symm ▸ RealizeAbstractTables.strict (Alg) z (show 2 < 3 by decide))
  have hle : (Alg).crit ((Alg).app (num (Alg) z 8) (num (Alg) z 4)) ≤ gamma (Alg) z 6 := by
    rw [hcrit]; exact (RealizeAbstractTables.strict (Alg) z (show 2 < 6 by decide)).le
  rw [← hcrit]
  exact (hag.crit (.inl hle)).symm

/-- Exact stage-7 threshold for `num 16`: `16(y) < γ 7 ↔ y < mu (num z 16)`. -/
theorem act_num_sixteen_lt_gamma_seven_iff (z : Self ho) (y : Set.Iio o) :
    (Alg).act (num (Alg) z 16) y < gamma (Alg) z 7 ↔ y < mu16 z := by
  rw [← gamma_shifted_sixteen_three z]
  exact act_z_lt_gamma_three_iff (num (Alg) z 16) y

/-- Exact stage-7 threshold for `num 32`: `32(y) < γ 7 ↔ y < mu (num z 16)`. -/
theorem act_num_thirtytwo_lt_gamma_seven_iff (z : Self ho) (y : Set.Iio o) :
    (Alg).act (num (Alg) z 32) y < gamma (Alg) z 7 ↔ y < mu16 z := by
  rw [← gamma_shifted_sixteen_three z, ← act_num_two_lt_gamma_three_iff (num (Alg) z 16) y]
  change (Alg).act (num (Alg) z 32) y < gamma (Alg) (num (Alg) z 16) 3 ↔
    (Alg).act ((Alg).app (num (Alg) z 16) (num (Alg) z 16)) y < gamma (Alg) (num (Alg) z 16) 3
  rw [gamma_shifted_sixteen_three z]
  constructor
  · intro hlt
    have heq := act_app_eq_of_a7_lt_gamma_seven z (a := 16) (b := 16) (c := 32)
      (by omega) (by omega) (by omega) (by omega) (by decide) y (.inr hlt)
    rwa [heq]
  · intro hlt
    have heq := act_app_eq_of_a7_lt_gamma_seven z (a := 16) (b := 16) (c := 32)
      (by omega) (by omega) (by omega) (by omega) (by decide) y (.inl hlt)
    rwa [← heq]

/-- Exact shift identity `3(mu4 z) = mu (num z 16)`. -/
theorem act_num_three_mu4_eq_mu16 (z : Self ho) :
    (Alg).act (num (Alg) z 3) (mu4 z) = mu16 z := by
  have h15lt : (Alg).act (num (Alg) z 15) (mu z) < gamma (Alg) z 7 := by
    rw [act_num_fifteen_mu z]
    exact (mu16_lt_gamma_six z).trans (RealizeAbstractTables.strict (Alg) z (show 6 < 7 by decide))
  have h12fix : (Alg).act (num (Alg) z 12) (mu z) = mu z := by
    refine (Alg).crit_fix (num (Alg) z 12) (mu z) ?_
    rw [crit_num_twelve z, ← k2_eq_gamma_two z]
    exact mu_lt_k2 z
  have h15eq : (Alg).act (num (Alg) z 15) (mu z) = (Alg).act (num (Alg) z 12) (mu4 z) := by
    have heq := act_app_eq_of_a7_lt_gamma_seven z (a := 12) (b := 3) (c := 15)
      (by omega) (by omega) (by omega) (by omega) (by decide) (mu z) (.inr h15lt)
    rw [← heq]
    conv_lhs => rw [← h12fix]
    rw [(Alg).act_app, act_num_three_mu z]
  have h12lt : (Alg).act (num (Alg) z 12) (mu4 z) < gamma (Alg) z 7 := by
    rw [← h15eq]; exact h15lt
  have h12eq : (Alg).act (num (Alg) z 12) (mu4 z) =
      (Alg).act ((Alg).app (num (Alg) z 3) (num (Alg) z 3)) (mu4 z) :=
    (act_app_eq_of_a7_lt_gamma_seven z (a := 3) (b := 3) (c := 12)
      (by omega) (by omega) (by omega) (by omega) (by decide) (mu4 z) (.inr h12lt)).symm
  have h3eq : (Alg).act ((Alg).app (num (Alg) z 3) (num (Alg) z 3)) (mu4 z) =
      (Alg).act (num (Alg) z 3) (mu4 z) :=
    (self_app_eq_iff_mem_range (num (Alg) z 3) (mu4 z)).mpr ⟨mu z, act_num_three_mu z⟩
  rw [← act_num_fifteen_mu z, h15eq, h12eq, h3eq]

/-- Unconditional stage-7 separation: `mu (num z 16) < 2(sigma z)`. -/
theorem mu16_lt_act_num_two_sigma (z : Self ho) :
    mu16 z < (Alg).act (num (Alg) z 2) (sigma z) := by
  rw [← act_num_three_mu4_eq_mu16 z]
  exact act_num_three_lt_act_num_two_sigma z (mu4_lt_mu3 z)

/-- Unconditional stage-7 jump of `z`: `γ 7 < z(sigma z)`. -/
theorem gamma_seven_lt_act_z_sigma (z : Self ho) :
    gamma (Alg) z 7 < (Alg).act z (sigma z) := by
  have hle : gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z 2) (mu4 z) := by
    by_contra! hlt
    have happ : (Alg).act ((Alg).app (num (Alg) z 2) (num (Alg) z 3)) (mu3 z) =
        (Alg).act (num (Alg) z 2) (mu4 z) := by
      rw [← act_num_two_mu z, (Alg).act_app, act_num_three_mu z]
    have h15eq := act_app_eq_of_a7_lt_gamma_seven z (a := 2) (b := 3) (c := 15)
      (by omega) (by omega) (by omega) (by omega) (by decide) (mu3 z) (.inl (by rwa [happ]))
    rw [happ] at h15eq
    have hlt15 : (Alg).act (num (Alg) z 15) (mu3 z) < gamma (Alg) z 7 := by
      rw [← h15eq]; exact hlt
    have hgt15 : gamma (Alg) z 7 < (Alg).act (num (Alg) z 15) (mu3 z) := by
      rw [← act_num_fifteen_gamma_three z]
      exact (Alg).act_strictMono (num (Alg) z 15) ((gamma_three_lt_mu4 z).trans (mu4_lt_mu3 z))
    exact hgt15.not_gt hlt15
  exact hle.trans_lt (act_num_two_lt_act_z_sigma z ((mu4_lt_mu3 z).trans (mu3_lt_act_z_mu z)))

/-- Exact stage-7 threshold for `z`: `z(x) < γ 7 ↔ x < sigma z`. -/
theorem act_z_lt_gamma_seven_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act z x < gamma (Alg) z 7 ↔ x < sigma z := by
  constructor
  · intro hlt
    by_contra! hge
    have h1 : gamma (Alg) z 7 < (Alg).act z x :=
      (gamma_seven_lt_act_z_sigma z).trans_le (((Alg).act_strictMono z).monotone hge)
    exact hlt.not_gt h1
  · intro hx
    exact ((act_z_lt_gamma_five_iff z x).mpr hx).trans
      (RealizeAbstractTables.strict (Alg) z (show 5 < 7 by decide))

/-- No point of `[sigma z, γ 3)` lies in `range (num z 3)`. -/
theorem not_mem_range_num_three_of_ge_sigma (z : Self ho) {x : Set.Iio o}
    (hlo : sigma z ≤ x) (hhi : x < gamma (Alg) z 3) :
    x ∉ Set.range ((Alg).act (num (Alg) z 3)) := by
  rintro ⟨u, hu⟩
  have hu_lt : u < (Alg).act z ((Alg).crit z) := by
    by_contra! hge
    have h1 : gamma (Alg) z 3 ≤ (Alg).act (num (Alg) z 3) u := by
      rw [← act_num_three_k1 z]
      exact ((Alg).act_strictMono (num (Alg) z 3)).monotone hge
    rw [hu] at h1
    exact hhi.not_ge h1
  have h2fix : (Alg).act (num (Alg) z 2) u = u := by
    refine (Alg).crit_fix (num (Alg) z 2) u ?_
    change u < (Alg).crit ((Alg).app z z)
    rwa [(Alg).crit_app]
  have h3u : (Alg).act (num (Alg) z 3) u = (Alg).act z ((Alg).act z u) := by
    change (Alg).act ((Alg).app (num (Alg) z 2) z) u = _
    conv_lhs => rw [← h2fix]
    rw [(Alg).act_app]
    exact (self_app_eq_iff_mem_range z ((Alg).act z u)).mpr ⟨u, rfl⟩
  have hlt_sig : x < sigma z := by
    rw [← hu, h3u]
    exact act_z_lt_sigma z (act_z_lt_mu z hu_lt)
  exact hlt_sig.not_ge hlo

/-- Strict separation `12(x) < 3(x)` throughout `[sigma z, γ 3)`. -/
theorem act_num_twelve_lt_act_num_three (z : Self ho) {x : Set.Iio o}
    (hlo : sigma z ≤ x) (hhi : x < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 12) x < (Alg).act (num (Alg) z 3) x := by
  have h3lt : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 5 := by
    rw [← act_num_three_gamma_three z]
    exact (Alg).act_strictMono (num (Alg) z 3) hhi
  have h3lt7 : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 7 :=
    h3lt.trans (RealizeAbstractTables.strict (Alg) z (show 5 < 7 by decide))
  have hlt : (Alg).act ((Alg).app (num (Alg) z 3) (num (Alg) z 3)) x <
      (Alg).act (num (Alg) z 3) x :=
    (self_app_lt_iff_not_mem_range (num (Alg) z 3) x).mpr
      (not_mem_range_num_three_of_ge_sigma z hlo hhi)
  have heq := act_app_eq_of_a7_lt_gamma_seven z (a := 3) (b := 3) (c := 12)
    (by omega) (by omega) (by omega) (by omega) (by decide) x (.inl (hlt.trans h3lt7))
  rwa [← heq]

end StageSevenThresholds

/-! ## Section 4. Master Reduction on `[σ, γ 3)` and Unconditional Stage-7 `R6` Rigidity -/

section R6BandSeven

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

private theorem act_mul16_of_lt_gamma_four (z : Self ho) :
    ∀ q, 1 ≤ q → q ≤ 8 → ∀ y : Set.Iio o, y < gamma (Alg) z 4 →
      (Alg).act (num (Alg) z (16 * q)) y = y := by
  intro q hq1 hq8 y hy
  have hy5 : y < gamma (Alg) z 5 := hy.trans (RealizeAbstractTables.strict (Alg) z (show 4 < 5 by decide))
  have hy6 : y < gamma (Alg) z 6 := hy.trans (RealizeAbstractTables.strict (Alg) z (show 4 < 6 by decide))
  have hy7 : y < gamma (Alg) z 7 := hy.trans (RealizeAbstractTables.strict (Alg) z (show 4 < 7 by decide))
  have h16 : (Alg).act (num (Alg) z 16) y = y := (Alg).crit_fix (num (Alg) z 16) y hy
  have h32 : (Alg).act (num (Alg) z 32) y = y := (Alg).crit_fix (num (Alg) z 32) y hy5
  have h64 : (Alg).act (num (Alg) z 64) y = y := (Alg).crit_fix (num (Alg) z 64) y hy6
  have h128 : (Alg).act (num (Alg) z 128) y = y := (Alg).crit_fix (num (Alg) z 128) y hy7
  have hstep : ∀ a b c, 1 ≤ a → a ≤ 128 → 1 ≤ b → b ≤ 128 →
      tblLookup 128 a7Tbl a b = c →
      (Alg).act (num (Alg) z a) y = y → (Alg).act (num (Alg) z b) y = y →
      (Alg).act (num (Alg) z c) y = y := by
    intro a b c ha1 ha2 hb1 hb2 heq ha hb
    have happ : (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) y = y := by
      conv_lhs => rw [← ha]
      rw [(Alg).act_app, hb, ha]
    have hlt : (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) y < gamma (Alg) z 7 := by
      rw [happ]; exact hy7
    rw [← act_app_eq_of_a7_lt_gamma_seven z ha1 ha2 hb1 hb2 heq y (.inl hlt), happ]
  have h48 : (Alg).act (num (Alg) z 48) y = y :=
    hstep 32 16 48 (by omega) (by omega) (by omega) (by omega) (by decide) h32 h16
  have h80 : (Alg).act (num (Alg) z 80) y = y :=
    hstep 64 16 80 (by omega) (by omega) (by omega) (by omega) (by decide) h64 h16
  have h96 : (Alg).act (num (Alg) z 96) y = y :=
    hstep 64 32 96 (by omega) (by omega) (by omega) (by omega) (by decide) h64 h32
  have h112 : (Alg).act (num (Alg) z 112) y = y :=
    hstep 64 48 112 (by omega) (by omega) (by omega) (by omega) (by decide) h64 h48
  interval_cases q
  · exact h16
  · exact h32
  · exact h48
  · exact h64
  · exact h80
  · exact h96
  · exact h112
  · exact h128

private theorem a7_mul16_add_ok :
    allRange 1 8 (fun q =>
      allRange 1 16 (fun r => tblLookup 128 a7Tbl (16 * q) r == 16 * q + r)) = true := by
  decide

private theorem a7_mul16_add {q r : ℕ} (hq1 : 1 ≤ q) (hq7 : q ≤ 7) (hr1 : 1 ≤ r) (hr15 : r ≤ 15) :
    tblLookup 128 a7Tbl (16 * q) r = 16 * q + r := by
  have h1 := allRange_spec a7_mul16_add_ok hq1 (by omega : q < 8)
  have h2 := allRange_spec h1 hr1 (by omega : r < 16)
  simpa using h2

/-- Master reduction on `x < γ 4`: for `1 ≤ q ≤ 7` and `1 ≤ r ≤ 15`,
    `(16q + r)(x) = (16q)(r(x))` whenever either side is `< γ 7`. -/
private theorem act_mul16_add_eq (z : Self ho) {q r : ℕ}
    (hq1 : 1 ≤ q) (hq7 : q ≤ 7) (hr1 : 1 ≤ r) (hr15 : r ≤ 15)
    {x : Set.Iio o} (hx : x < gamma (Alg) z 4)
    (hlt : (Alg).act (num (Alg) z (16 * q)) ((Alg).act (num (Alg) z r) x) < gamma (Alg) z 7 ∨
           (Alg).act (num (Alg) z (16 * q + r)) x < gamma (Alg) z 7) :
    (Alg).act (num (Alg) z (16 * q + r)) x =
      (Alg).act (num (Alg) z (16 * q)) ((Alg).act (num (Alg) z r) x) := by
  have hfix : (Alg).act (num (Alg) z (16 * q)) x = x :=
    act_mul16_of_lt_gamma_four z q hq1 (by omega) x hx
  have happ : (Alg).act ((Alg).app (num (Alg) z (16 * q)) (num (Alg) z r)) x =
      (Alg).act (num (Alg) z (16 * q)) ((Alg).act (num (Alg) z r) x) := by
    conv_lhs => rw [← hfix]
    rw [(Alg).act_app]
  rw [← happ]
  exact (act_app_eq_of_a7_lt_gamma_seven z (a := 16 * q) (b := r) (c := 16 * q + r)
    (by omega) (by omega) (by omega) (by omega) (a7_mul16_add hq1 hq7 hr1 hr15) x
    (by rwa [happ])).symm

private theorem act_mul16_add_ge_gamma_seven (z : Self ho) {q r : ℕ}
    (hq1 : 1 ≤ q) (hq7 : q ≤ 7) (hr1 : 1 ≤ r) (hr15 : r ≤ 15)
    {x : Set.Iio o} (hx : x < gamma (Alg) z 4)
    (hge : gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z (16 * q)) ((Alg).act (num (Alg) z r) x)) :
    gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z (16 * q + r)) x := by
  by_contra! hlt
  have heq := act_mul16_add_eq z hq1 hq7 hr1 hr15 hx (.inr hlt)
  rw [heq] at hlt
  exact hge.not_gt hlt

private theorem act_num_n_ge_self (g : Self ho) (y : Set.Iio o) :
    y ≤ (Alg).act g y := by
  by_cases h : y < (Alg).crit g
  · rw [(Alg).crit_fix g y h]
  · push Not at h
    exact (Alg).act_strictMono g |>.id_le y

private theorem act_mul32_of_lt_gamma_five (z : Self ho) {y : Set.Iio o}
    (hy : y < gamma (Alg) z 5) :
    (Alg).act (num (Alg) z 32) y = y ∧
    (Alg).act (num (Alg) z 64) y = y ∧
    (Alg).act (num (Alg) z 96) y = y := by
  have hy6 : y < gamma (Alg) z 6 := hy.trans (RealizeAbstractTables.strict (Alg) z (show 5 < 6 by decide))
  have hy7 : y < gamma (Alg) z 7 := hy.trans (RealizeAbstractTables.strict (Alg) z (show 5 < 7 by decide))
  have h32 : (Alg).act (num (Alg) z 32) y = y := (Alg).crit_fix (num (Alg) z 32) y hy
  have h64 : (Alg).act (num (Alg) z 64) y = y := (Alg).crit_fix (num (Alg) z 64) y hy6
  have h96 : (Alg).act (num (Alg) z 96) y = y := by
    have happ : (Alg).act ((Alg).app (num (Alg) z 64) (num (Alg) z 32)) y = y := by
      conv_lhs => rw [← h64]
      rw [(Alg).act_app, h32, h64]
    have hlt : (Alg).act ((Alg).app (num (Alg) z 64) (num (Alg) z 32)) y < gamma (Alg) z 7 := by
      rw [happ]; exact hy7
    rw [← act_app_eq_of_a7_lt_gamma_seven z (a := 64) (b := 32) (c := 96)
      (by omega) (by omega) (by omega) (by omega) (by decide) y (.inl hlt), happ]
  exact ⟨h32, h64, h96⟩

private theorem act_num_eighty_eq_sixteen_of_lt_gamma_five (z : Self ho) {y : Set.Iio o}
    (hy : y < gamma (Alg) z 5) :
    (Alg).act (num (Alg) z 80) y = (Alg).act (num (Alg) z 16) y := by
  have h16lt : (Alg).act (num (Alg) z 16) y < gamma (Alg) z 6 := by
    rw [← act_num_sixteen_gamma_five z]
    exact (Alg).act_strictMono (num (Alg) z 16) hy
  have hy6 : y < gamma (Alg) z 6 := hy.trans (RealizeAbstractTables.strict (Alg) z (show 5 < 6 by decide))
  have h64y : (Alg).act (num (Alg) z 64) y = y := (Alg).crit_fix (num (Alg) z 64) y hy6
  have h64_16y : (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 16) y) =
      (Alg).act (num (Alg) z 16) y := (Alg).crit_fix (num (Alg) z 64) _ h16lt
  have happ : (Alg).act ((Alg).app (num (Alg) z 64) (num (Alg) z 16)) y =
      (Alg).act (num (Alg) z 16) y := by
    conv_lhs => rw [← h64y]
    rw [(Alg).act_app, h64_16y]
  have hlt7 : (Alg).act ((Alg).app (num (Alg) z 64) (num (Alg) z 16)) y < gamma (Alg) z 7 := by
    rw [happ]
    exact h16lt.trans (RealizeAbstractTables.strict (Alg) z (show 6 < 7 by decide))
  rw [← act_app_eq_of_a7_lt_gamma_seven z (a := 64) (b := 16) (c := 80)
    (by omega) (by omega) (by omega) (by omega) (by decide) y (.inl hlt7), happ]

/-- The unique canonical stage-7 rank profile on `[sigma z, γ 3)` (`R6`):
    41 live letters in 10 strict rank classes (`0..9`) and 87 dead letters. -/
def rk7_R6 : Letters 7 → Option ℕ := fun a =>
  let m := a.val + 1
  if m % 8 = 0 then some 0
  else if m % 16 = 4 then some 1
  else if m = 12 || m = 44 || m = 76 || m = 108 then some 2
  else if m = 3 || m = 35 || m = 67 || m = 99 then some 3
  else if m = 28 || m = 92 then some 4
  else if m = 19 || m = 83 then some 5
  else if m = 2 || m = 66 then some 6
  else if m = 60 then some 7
  else if m = 51 then some 8
  else if m = 15 then some 9
  else none

private def isR6Special (m : ℕ) : Bool :=
  (m % 8 == 0) || (m % 16 == 4) ||
  (m == 12) || (m == 28) || (m == 44) || (m == 60) || (m == 76) || (m == 92) || (m == 108) ||
  (m == 3) || (m == 19) || (m == 35) || (m == 51) || (m == 67) || (m == 83) || (m == 99) ||
  (m == 2) || (m == 18) || (m == 34) || (m == 50) || (m == 66) || (m == 82) || (m == 98) ||
  (m == 1) || (m == 17) || (m == 33) || (m == 49) || (m == 65) || (m == 81) || (m == 97) ||
  (m == 15)

private theorem a7_dead4_of_not_special :
    allRange 1 129 (fun m => isR6Special m || (tblLookup 128 a7Tbl m 4 == 128)) = true := by
  decide

private theorem sig_eq_sigOfRank_seven (z : Self ho) (K : ℕ) (x : Set.Iio o) (v : ℕ → Set.Iio o)
    (rk : Letters 7 → Option ℕ)
    (hv_mono : ∀ i j, i < j → j < K → v i < v j)
    (hv_lt : ∀ i, i < K → v i < gamma (Alg) z 7)
    (hmatch : ∀ a : Letters 7, match rk a with
      | none => gamma (Alg) z 7 ≤ output z 7 a x
      | some r => r < K ∧ output z 7 a x = v r) :
    sig z 7 x = sigOfRank 7 rk := by
  have hv_lt_iff : ∀ i j, i < K → j < K → (v i < v j ↔ i < j) := by
    intro i j hi hj
    constructor
    · intro h
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hij
      · exact (lt_irrefl _ h).elim
      · exact ((hv_mono j i hji hi).trans h |> lt_irrefl _).elim
    · intro hij; exact hv_mono i j hij hj
  ext a b
  · simp only [sig, sigOfRank]
    have ha := hmatch a
    cases hr : rk a with
    | none => rw [hr] at ha; simp [ha.not_gt]
    | some r => rw [hr] at ha; simp [ha.2, hv_lt r ha.1]
  · simp only [sig, sigOfRank]
    have ha := hmatch a; have hb := hmatch b
    cases hra : rk a with
    | none => rw [hra] at ha; simp [ha.not_gt]
    | some r1 =>
      rw [hra] at ha
      cases hrb : rk b with
      | none => rw [hrb] at hb; simp [hb.not_gt]
      | some r2 =>
        rw [hrb] at hb
        simp only [ha.2, hb.2, hv_lt r1 ha.1, hv_lt r2 hb.1, and_true]
        by_cases hlt : r1 < r2
        · simp [hlt, (hv_lt_iff r1 r2 ha.1 hb.1).mpr hlt]
        · simp [hlt, (hv_lt_iff r1 r2 ha.1 hb.1).not.mpr hlt]

/-- **Unconditional Stage-7 Signature Collapse on `[σ, γ 3)` (`R6`)**:
    every point `x ∈ [sigma z, γ 3)` has the exact canonical stage-7 signature `sigOfRank 7 rk7_R6`. -/
theorem sig_seven_eq_rk7_R6 (z : Self ho) {x : Set.Iio o}
    (hlo : sigma z ≤ x) (hhi : x < gamma (Alg) z 3) :
    sig z 7 x = sigOfRank 7 rk7_R6 := by
  have hg2_lt_x : gamma (Alg) z 2 < x := by
    rw [← k2_eq_gamma_two z]
    exact (k2_lt_sigma z).trans_le hlo
  have hx4 : x < gamma (Alg) z 4 := hhi.trans (RealizeAbstractTables.strict (Alg) z (show 3 < 4 by decide))
  have hx7 : x < gamma (Alg) z 7 := hhi.trans (RealizeAbstractTables.strict (Alg) z (show 3 < 7 by decide))
  -- Key live values v 0 .. v 9
  let v : ℕ → Set.Iio o := fun i =>
    match i with
    | 0 => x
    | 1 => (Alg).act (num (Alg) z 4) x
    | 2 => (Alg).act (num (Alg) z 12) x
    | 3 => (Alg).act (num (Alg) z 3) x
    | 4 => (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 12) x)
    | 5 => (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 3) x)
    | 6 => (Alg).act (num (Alg) z 2) x
    | 7 => (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 12) x))
    | 8 => (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 3) x))
    | _ => (Alg).act (num (Alg) z 15) x
  -- Establish the strict 10-step chain v 0 < v 1 < ... < v 9 < γ 7
  have h4_gt_g3 : gamma (Alg) z 3 < (Alg).act (num (Alg) z 4) x := by
    rw [← act_num_four_gamma_two z]
    exact (Alg).act_strictMono (num (Alg) z 4) hg2_lt_x
  have h4_lt_mu4 : (Alg).act (num (Alg) z 4) x < mu4 z := by
    have hk1 : x < (Alg).act (num (Alg) z 4) ((Alg).crit (num (Alg) z 4)) := by
      change x < (Alg).act (num (Alg) z 4) (gamma (Alg) z 2)
      rwa [act_num_four_gamma_two z]
    exact act_z_lt_mu (num (Alg) z 4) hk1
  have h4_lt_g4 : (Alg).act (num (Alg) z 4) x < gamma (Alg) z 4 :=
    h4_lt_mu4.trans (mu4_lt_gamma_four z)
  have h12_eq_8_4 : (Alg).act (num (Alg) z 12) x =
      (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 4) x) := by
    have h8x : (Alg).act (num (Alg) z 8) x = x := (Alg).crit_fix (num (Alg) z 8) x hhi
    have h8_4lt : (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 4) x) < gamma (Alg) z 5 :=
      (act_num_eight_lt_gamma_five_iff z _).mpr h4_lt_mu4
    have h8_4lt7 : (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 4) x) < gamma (Alg) z 7 :=
      h8_4lt.trans (RealizeAbstractTables.strict (Alg) z (show 5 < 7 by decide))
    have happ : (Alg).act ((Alg).app (num (Alg) z 8) (num (Alg) z 4)) x =
        (Alg).act (num (Alg) z 8) ((Alg).act (num (Alg) z 4) x) := by
      conv_lhs => rw [← h8x]
      rw [(Alg).act_app]
    rw [← happ]
    exact (act_app_eq_of_a7_lt_gamma_seven z (a := 8) (b := 4) (c := 12)
      (by omega) (by omega) (by omega) (by omega) (by decide) x (.inl (by rwa [happ]))).symm
  have h12_gt_g4 : gamma (Alg) z 4 < (Alg).act (num (Alg) z 12) x := by
    rw [h12_eq_8_4, ← act_num_eight_gamma_three z]
    exact (Alg).act_strictMono (num (Alg) z 8) h4_gt_g3
  have h12_lt_3 : (Alg).act (num (Alg) z 12) x < (Alg).act (num (Alg) z 3) x :=
    act_num_twelve_lt_act_num_three z hlo hhi
  have h3_lt_g5 : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 5 := by
    rw [← act_num_three_gamma_three z]
    exact (Alg).act_strictMono (num (Alg) z 3) hhi
  have h12_lt_g5 : (Alg).act (num (Alg) z 12) x < gamma (Alg) z 5 := h12_lt_3.trans h3_lt_g5
  have h28_gt_g5 : gamma (Alg) z 5 < (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 12) x) := by
    rw [← act_num_sixteen_gamma_four z]
    exact (Alg).act_strictMono (num (Alg) z 16) h12_gt_g4
  have h28_lt_19 : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 12) x) <
      (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 3) x) :=
    (Alg).act_strictMono (num (Alg) z 16) h12_lt_3
  have h19_lt_mu16 : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 3) x) < mu16 z := by
    have hk1 : (Alg).act (num (Alg) z 3) x < (Alg).act (num (Alg) z 16) ((Alg).crit (num (Alg) z 16)) := by
      change (Alg).act (num (Alg) z 3) x < (Alg).act (num (Alg) z 16) (gamma (Alg) z 4)
      rwa [act_num_sixteen_gamma_four z]
    exact act_z_lt_mu (num (Alg) z 16) hk1
  have hmu16_lt_2x : mu16 z < (Alg).act (num (Alg) z 2) x :=
    (mu16_lt_act_num_two_sigma z).trans_le (((Alg).act_strictMono (num (Alg) z 2)).monotone hlo)
  have h2x_lt_g6 : (Alg).act (num (Alg) z 2) x < gamma (Alg) z 6 := by
    rw [← act_num_two_gamma_three z]
    exact (Alg).act_strictMono (num (Alg) z 2) hhi
  have h60_gt_g6 : gamma (Alg) z 6 <
      (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 12) x)) := by
    rw [← act_num_sixteen_gamma_five z]
    exact (Alg).act_strictMono (num (Alg) z 16) h28_gt_g5
  have h60_lt_51 :
      (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 12) x)) <
      (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 3) x)) :=
    (Alg).act_strictMono (num (Alg) z 16) h28_lt_19
  have h51_lt_15 :
      (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 3) x)) <
      (Alg).act (num (Alg) z 15) x :=
    (act_num_sixteen_lt_act_num_fifteen_sigma z h19_lt_mu16).trans_le
      (((Alg).act_strictMono (num (Alg) z 15)).monotone hlo)
  have h15_lt_g7 : (Alg).act (num (Alg) z 15) x < gamma (Alg) z 7 := by
    rw [← act_num_fifteen_gamma_three z]
    exact (Alg).act_strictMono (num (Alg) z 15) hhi
  -- Stepwise strict monotonicity of v on 0..9
  have hstep : ∀ i, i < 9 → v i < v (i + 1) := by
    intro i hi
    interval_cases i
    · exact hhi.trans h4_gt_g3
    · exact h4_lt_g4.trans h12_gt_g4
    · exact h12_lt_3
    · exact h3_lt_g5.trans h28_gt_g5
    · exact h28_lt_19
    · exact h19_lt_mu16.trans hmu16_lt_2x
    · exact h2x_lt_g6.trans h60_gt_g6
    · exact h60_lt_51
    · exact h51_lt_15
  have hv_mono : ∀ i j, i < j → j < 10 → v i < v j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | rfl
      · exact (ih h (by omega)).trans (hstep j (by omega))
      · exact hstep i (by omega)
  have hv_lt : ∀ i, i < 10 → v i < gamma (Alg) z 7 := by
    intro i hi
    rcases eq_or_lt_of_le (show i ≤ 9 by omega) with rfl | hlt
    · exact h15_lt_g7
    · exact (hv_mono i 9 hlt (by omega)).trans h15_lt_g7
  -- Auxiliary equalities for 28, 19, 60, 51
  have h28_eq : (Alg).act (num (Alg) z 28) x = v 4 :=
    act_mul16_add_eq z (q := 1) (r := 12) (by omega) (by omega) (by omega) (by omega) hx4
      (.inl (hv_lt 4 (by omega)))
  have h19_eq : (Alg).act (num (Alg) z 19) x = v 5 :=
    act_mul16_add_eq z (q := 1) (r := 3) (by omega) (by omega) (by omega) (by omega) hx4
      (.inl (hv_lt 5 (by omega)))
  have h16x : (Alg).act (num (Alg) z 16) x = x := (Alg).crit_fix (num (Alg) z 16) x hx4
  have h60_eq : (Alg).act (num (Alg) z 60) x = v 7 := by
    have happ : (Alg).act ((Alg).app (num (Alg) z 16) (num (Alg) z 28)) x = v 7 := by
      conv_lhs => rw [← h16x]
      rw [(Alg).act_app, h28_eq]
      rfl
    rw [← happ]
    exact (act_app_eq_of_a7_lt_gamma_seven z (a := 16) (b := 28) (c := 60)
      (by omega) (by omega) (by omega) (by omega) (by decide) x
      (.inl (by rw [happ]; exact hv_lt 7 (by omega)))).symm
  have h51_eq : (Alg).act (num (Alg) z 51) x = v 8 := by
    have happ : (Alg).act ((Alg).app (num (Alg) z 16) (num (Alg) z 19)) x = v 8 := by
      conv_lhs => rw [← h16x]
      rw [(Alg).act_app, h19_eq]
      rfl
    rw [← happ]
    exact (act_app_eq_of_a7_lt_gamma_seven z (a := 16) (b := 19) (c := 51)
      (by omega) (by omega) (by omega) (by omega) (by decide) x
      (.inl (by rw [happ]; exact hv_lt 8 (by omega)))).symm
  -- Apply sig_eq_sigOfRank_seven
  refine sig_eq_sigOfRank_seven z 10 x v rk7_R6 hv_mono hv_lt ?_
  intro a
  set m := a.val + 1
  have hm1 : 1 ≤ m := by omega
  have hm128 : m ≤ 128 := by have := a.isLt; omega
  have hout : output z 7 a x = (Alg).act (num (Alg) z m) x := rfl
  -- Helper for dead numerals via a7 m 4 = 128
  have hdead4 : tblLookup 128 a7Tbl m 4 = 128 → gamma (Alg) z 7 ≤ output z 7 a x := by
    intro htop
    rw [hout]
    have hge := act_crit_ge_gamma_seven_of_a7_top z hm1 hm128 (by omega) (by omega) htop
    exact hge.trans (((Alg).act_strictMono (num (Alg) z m)).monotone hg2_lt_x.le)
  -- Case split on m % 16 / special numerals
  by_cases hspec : isR6Special m = true
  · -- Check the 8 residue families in isR6Special
    by_cases hmod8 : m % 8 = 0
    · -- Rank 0: multiples of 8
      have hrk : rk7_R6 a = some 0 := by simp [rk7_R6, m, hmod8]
      rw [hrk]
      refine ⟨by omega, ?_⟩
      rw [hout]
      by_cases hmod16 : m % 16 = 0
      · have hq : m = 16 * (m / 16) := by omega
        rw [hq]
        exact act_mul16_of_lt_gamma_four z (m / 16) (by omega) (by omega) x hx4
      · by_cases hm8 : m = 8
        · rw [hm8]; exact (Alg).crit_fix (num (Alg) z 8) x hhi
        · have hq : m = 16 * (m / 16) + 8 := by omega
          rw [hq]
          have h8x : (Alg).act (num (Alg) z 8) x = x := (Alg).crit_fix (num (Alg) z 8) x hhi
          have h16q : (Alg).act (num (Alg) z (16 * (m / 16))) ((Alg).act (num (Alg) z 8) x) = x := by
            rw [h8x]; exact act_mul16_of_lt_gamma_four z (m / 16) (by omega) (by omega) x hx4
          rw [act_mul16_add_eq z (by omega) (by omega) (by omega) (by omega) hx4 (.inl (by rw [h16q]; exact hx7)), h16q]
          rfl
    · by_cases hmod4 : m % 16 = 4
      · -- Rank 1: m % 16 = 4
        have hrk : rk7_R6 a = some 1 := by simp [rk7_R6, m, hmod8, hmod4]
        rw [hrk]
        refine ⟨by omega, ?_⟩
        rw [hout]
        by_cases hm4 : m = 4
        · rw [hm4]; rfl
        · have hq : m = 16 * (m / 16) + 4 := by omega
          rw [hq]
          have h16q : (Alg).act (num (Alg) z (16 * (m / 16))) ((Alg).act (num (Alg) z 4) x) = v 1 :=
            act_mul16_of_lt_gamma_four z (m / 16) (by omega) (by omega) _ h4_lt_g4
          rw [act_mul16_add_eq z (by omega) (by omega) (by omega) (by omega) hx4
            (.inl (by rw [h16q]; exact hv_lt 1 (by omega))), h16q]
      · -- Finite set of remaining special numerals
        have hmem : m = 12 ∨ m = 44 ∨ m = 76 ∨ m = 108 ∨
                    m = 3 ∨ m = 35 ∨ m = 67 ∨ m = 99 ∨
                    m = 28 ∨ m = 92 ∨ m = 19 ∨ m = 83 ∨
                    m = 2 ∨ m = 66 ∨ m = 60 ∨ m = 51 ∨ m = 15 ∨
                    m = 18 ∨ m = 34 ∨ m = 50 ∨ m = 82 ∨ m = 98 ∨
                    m = 1 ∨ m = 17 ∨ m = 33 ∨ m = 49 ∨ m = 65 ∨ m = 81 ∨ m = 97 := by
          unfold isR6Special at hspec
          simp only [Bool.or_eq_true, beq_iff_eq] at hspec
          omega
        rcases hmem with hm | hm | hm | hm | hm | hm | hm | hm |
          hm | hm | hm | hm | hm | hm | hm | hm | hm |
          hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
        · -- m = 12
          have hrk : rk7_R6 a = some 2 := by simp [rk7_R6, show a.val + 1 = 12 from hm]
          rw [hrk]; exact ⟨by omega, by rw [hout, hm]; rfl⟩
        · -- m = 44 = 16*2 + 12
          have hrk : rk7_R6 a = some 2 := by simp [rk7_R6, show a.val + 1 = 44 from hm]
          rw [hrk]; refine ⟨by omega, ?_⟩; rw [hout, hm]
          have hf := (act_mul32_of_lt_gamma_five z h12_lt_g5).1
          exact (act_mul16_add_eq z (q := 2) (r := 12) (by omega) (by omega) (by omega) (by omega) hx4
            (.inl (by rw [hf]; exact hv_lt 2 (by omega)))).trans hf
        · -- m = 76 = 16*4 + 12
          have hrk : rk7_R6 a = some 2 := by simp [rk7_R6, show a.val + 1 = 76 from hm]
          rw [hrk]; refine ⟨by omega, ?_⟩; rw [hout, hm]
          have hf := (act_mul32_of_lt_gamma_five z h12_lt_g5).2.1
          exact (act_mul16_add_eq z (q := 4) (r := 12) (by omega) (by omega) (by omega) (by omega) hx4
            (.inl (by rw [hf]; exact hv_lt 2 (by omega)))).trans hf
        · -- m = 108 = 16*6 + 12
          have hrk : rk7_R6 a = some 2 := by simp [rk7_R6, show a.val + 1 = 108 from hm]
          rw [hrk]; refine ⟨by omega, ?_⟩; rw [hout, hm]
          have hf := (act_mul32_of_lt_gamma_five z h12_lt_g5).2.2
          exact (act_mul16_add_eq z (q := 6) (r := 12) (by omega) (by omega) (by omega) (by omega) hx4
            (.inl (by rw [hf]; exact hv_lt 2 (by omega)))).trans hf
        · -- m = 3
          have hrk : rk7_R6 a = some 3 := by simp [rk7_R6, show a.val + 1 = 3 from hm]
          rw [hrk]; exact ⟨by omega, by rw [hout, hm]; rfl⟩
        · -- m = 35 = 16*2 + 3
          have hrk : rk7_R6 a = some 3 := by simp [rk7_R6, show a.val + 1 = 35 from hm]
          rw [hrk]; refine ⟨by omega, ?_⟩; rw [hout, hm]
          have hf := (act_mul32_of_lt_gamma_five z h3_lt_g5).1
          exact (act_mul16_add_eq z (q := 2) (r := 3) (by omega) (by omega) (by omega) (by omega) hx4
            (.inl (by rw [hf]; exact hv_lt 3 (by omega)))).trans hf
        · -- m = 67 = 16*4 + 3
          have hrk : rk7_R6 a = some 3 := by simp [rk7_R6, show a.val + 1 = 67 from hm]
          rw [hrk]; refine ⟨by omega, ?_⟩; rw [hout, hm]
          have hf := (act_mul32_of_lt_gamma_five z h3_lt_g5).2.1
          exact (act_mul16_add_eq z (q := 4) (r := 3) (by omega) (by omega) (by omega) (by omega) hx4
            (.inl (by rw [hf]; exact hv_lt 3 (by omega)))).trans hf
        · -- m = 99 = 16*6 + 3
          have hrk : rk7_R6 a = some 3 := by simp [rk7_R6, show a.val + 1 = 99 from hm]
          rw [hrk]; refine ⟨by omega, ?_⟩; rw [hout, hm]
          have hf := (act_mul32_of_lt_gamma_five z h3_lt_g5).2.2
          exact (act_mul16_add_eq z (q := 6) (r := 3) (by omega) (by omega) (by omega) (by omega) hx4
            (.inl (by rw [hf]; exact hv_lt 3 (by omega)))).trans hf
        · -- m = 28
          have hrk : rk7_R6 a = some 4 := by simp [rk7_R6, show a.val + 1 = 28 from hm]
          rw [hrk]; exact ⟨by omega, by rw [hout, hm]; exact h28_eq⟩
        · -- m = 92 = 16*5 + 12
          have hrk : rk7_R6 a = some 4 := by simp [rk7_R6, show a.val + 1 = 92 from hm]
          rw [hrk]; refine ⟨by omega, ?_⟩; rw [hout, hm]
          have hf := act_num_eighty_eq_sixteen_of_lt_gamma_five z h12_lt_g5
          exact (act_mul16_add_eq z (q := 5) (r := 12) (by omega) (by omega) (by omega) (by omega) hx4
            (.inl (by rw [hf]; exact hv_lt 4 (by omega)))).trans hf
        · -- m = 19
          have hrk : rk7_R6 a = some 5 := by simp [rk7_R6, show a.val + 1 = 19 from hm]
          rw [hrk]; exact ⟨by omega, by rw [hout, hm]; exact h19_eq⟩
        · -- m = 83 = 16*5 + 3
          have hrk : rk7_R6 a = some 5 := by simp [rk7_R6, show a.val + 1 = 83 from hm]
          rw [hrk]; refine ⟨by omega, ?_⟩; rw [hout, hm]
          have hf := act_num_eighty_eq_sixteen_of_lt_gamma_five z h3_lt_g5
          exact (act_mul16_add_eq z (q := 5) (r := 3) (by omega) (by omega) (by omega) (by omega) hx4
            (.inl (by rw [hf]; exact hv_lt 5 (by omega)))).trans hf
        · -- m = 2
          have hrk : rk7_R6 a = some 6 := by simp [rk7_R6, show a.val + 1 = 2 from hm]
          rw [hrk]; exact ⟨by omega, by rw [hout, hm]; rfl⟩
        · -- m = 66 = 16*4 + 2
          have hrk : rk7_R6 a = some 6 := by simp [rk7_R6, show a.val + 1 = 66 from hm]
          rw [hrk]; refine ⟨by omega, ?_⟩; rw [hout, hm]
          have hf : (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 2) x) =
              (Alg).act (num (Alg) z 2) x := (Alg).crit_fix (num (Alg) z 64) _ h2x_lt_g6
          exact (act_mul16_add_eq z (q := 4) (r := 2) (by omega) (by omega) (by omega) (by omega) hx4
            (.inl (by rw [hf]; exact hv_lt 6 (by omega)))).trans hf
        · -- m = 60
          have hrk : rk7_R6 a = some 7 := by simp [rk7_R6, show a.val + 1 = 60 from hm]
          rw [hrk]; exact ⟨by omega, by rw [hout, hm]; exact h60_eq⟩
        · -- m = 51
          have hrk : rk7_R6 a = some 8 := by simp [rk7_R6, show a.val + 1 = 51 from hm]
          rw [hrk]; exact ⟨by omega, by rw [hout, hm]; exact h51_eq⟩
        · -- m = 15
          have hrk : rk7_R6 a = some 9 := by simp [rk7_R6, show a.val + 1 = 15 from hm]
          rw [hrk]; exact ⟨by omega, by rw [hout, hm]; rfl⟩
        · -- m = 18 = 16*1 + 2 (dead: 16(2(x)) ≥ γ 7)
          have hrk : rk7_R6 a = none := by simp [rk7_R6, show a.val + 1 = 18 from hm]
          rw [hrk, hout, hm]
          refine act_mul16_add_ge_gamma_seven z (q := 1) (r := 2)
            (by omega) (by omega) (by omega) (by omega) hx4 ?_
          rw [← not_lt, act_num_sixteen_lt_gamma_seven_iff z]
          exact hmu16_lt_2x.not_gt
        · -- m = 34 = 16*2 + 2 (dead: 32(2(x)) ≥ γ 7)
          have hrk : rk7_R6 a = none := by simp [rk7_R6, show a.val + 1 = 34 from hm]
          rw [hrk, hout, hm]
          refine act_mul16_add_ge_gamma_seven z (q := 2) (r := 2)
            (by omega) (by omega) (by omega) (by omega) hx4 ?_
          rw [← not_lt, act_num_thirtytwo_lt_gamma_seven_iff z]
          exact hmu16_lt_2x.not_gt
        · -- m = 50 = 16*3 + 2 (dead: 48(γ 5) ≥ γ 7 and γ 5 < 2(x))
          have hrk : rk7_R6 a = none := by simp [rk7_R6, show a.val + 1 = 50 from hm]
          rw [hrk, hout, hm]
          refine act_mul16_add_ge_gamma_seven z (q := 3) (r := 2)
            (by omega) (by omega) (by omega) (by omega) hx4 ?_
          have hge := act_crit_ge_gamma_seven_of_a7_top z (a := 48) (b := 32)
            (by omega) (by omega) (by omega) (by omega) (by decide)
          exact hge.trans (((Alg).act_strictMono (num (Alg) z 48)).monotone
            ((gamma_five_lt_mu16 z).trans hmu16_lt_2x).le)
        · -- m = 82 = 16*5 + 2 (dead: 80(γ 5) ≥ γ 7 and γ 5 < 2(x))
          have hrk : rk7_R6 a = none := by simp [rk7_R6, show a.val + 1 = 82 from hm]
          rw [hrk, hout, hm]
          refine act_mul16_add_ge_gamma_seven z (q := 5) (r := 2)
            (by omega) (by omega) (by omega) (by omega) hx4 ?_
          have hge := act_crit_ge_gamma_seven_of_a7_top z (a := 80) (b := 32)
            (by omega) (by omega) (by omega) (by omega) (by decide)
          exact hge.trans (((Alg).act_strictMono (num (Alg) z 80)).monotone
            ((gamma_five_lt_mu16 z).trans hmu16_lt_2x).le)
        · -- m = 98 = 16*6 + 2 (dead: 96(γ 5) ≥ γ 7 and γ 5 < 2(x))
          have hrk : rk7_R6 a = none := by simp [rk7_R6, show a.val + 1 = 98 from hm]
          rw [hrk, hout, hm]
          refine act_mul16_add_ge_gamma_seven z (q := 6) (r := 2)
            (by omega) (by omega) (by omega) (by omega) hx4 ?_
          have hge := act_crit_ge_gamma_seven_of_a7_top z (a := 96) (b := 32)
            (by omega) (by omega) (by omega) (by omega) (by decide)
          exact hge.trans (((Alg).act_strictMono (num (Alg) z 96)).monotone
            ((gamma_five_lt_mu16 z).trans hmu16_lt_2x).le)
        · -- m = 1 (dead: z(x) ≥ z(sigma z) > γ 7)
          have hrk : rk7_R6 a = none := by simp [rk7_R6, show a.val + 1 = 1 from hm]
          rw [hrk, hout, hm]
          exact ((gamma_seven_lt_act_z_sigma z).trans_le (((Alg).act_strictMono z).monotone hlo)).le
        · -- m = 17 = 16*1 + 1
          have hrk : rk7_R6 a = none := by simp [rk7_R6, show a.val + 1 = 17 from hm]
          rw [hrk, hout, hm]
          refine act_mul16_add_ge_gamma_seven z (q := 1) (r := 1)
            (by omega) (by omega) (by omega) (by omega) hx4 ?_
          exact ((gamma_seven_lt_act_z_sigma z).trans_le
            (((Alg).act_strictMono z).monotone hlo)).le.trans (act_num_n_ge_self _ _)
        · -- m = 33 = 16*2 + 1
          have hrk : rk7_R6 a = none := by simp [rk7_R6, show a.val + 1 = 33 from hm]
          rw [hrk, hout, hm]
          refine act_mul16_add_ge_gamma_seven z (q := 2) (r := 1)
            (by omega) (by omega) (by omega) (by omega) hx4 ?_
          exact ((gamma_seven_lt_act_z_sigma z).trans_le
            (((Alg).act_strictMono z).monotone hlo)).le.trans (act_num_n_ge_self _ _)
        · -- m = 49 = 16*3 + 1
          have hrk : rk7_R6 a = none := by simp [rk7_R6, show a.val + 1 = 49 from hm]
          rw [hrk, hout, hm]
          refine act_mul16_add_ge_gamma_seven z (q := 3) (r := 1)
            (by omega) (by omega) (by omega) (by omega) hx4 ?_
          exact ((gamma_seven_lt_act_z_sigma z).trans_le
            (((Alg).act_strictMono z).monotone hlo)).le.trans (act_num_n_ge_self _ _)
        · -- m = 65 = 16*4 + 1
          have hrk : rk7_R6 a = none := by simp [rk7_R6, show a.val + 1 = 65 from hm]
          rw [hrk, hout, hm]
          refine act_mul16_add_ge_gamma_seven z (q := 4) (r := 1)
            (by omega) (by omega) (by omega) (by omega) hx4 ?_
          exact ((gamma_seven_lt_act_z_sigma z).trans_le
            (((Alg).act_strictMono z).monotone hlo)).le.trans (act_num_n_ge_self _ _)
        · -- m = 81 = 16*5 + 1
          have hrk : rk7_R6 a = none := by simp [rk7_R6, show a.val + 1 = 81 from hm]
          rw [hrk, hout, hm]
          refine act_mul16_add_ge_gamma_seven z (q := 5) (r := 1)
            (by omega) (by omega) (by omega) (by omega) hx4 ?_
          exact ((gamma_seven_lt_act_z_sigma z).trans_le
            (((Alg).act_strictMono z).monotone hlo)).le.trans (act_num_n_ge_self _ _)
        · -- m = 97 = 16*6 + 1
          have hrk : rk7_R6 a = none := by simp [rk7_R6, show a.val + 1 = 97 from hm]
          rw [hrk, hout, hm]
          refine act_mul16_add_ge_gamma_seven z (q := 6) (r := 1)
            (by omega) (by omega) (by omega) (by omega) hx4 ?_
          exact ((gamma_seven_lt_act_z_sigma z).trans_le
            (((Alg).act_strictMono z).monotone hlo)).le.trans (act_num_n_ge_self _ _)
  · -- Not special: rk7_R6 a = none and tblLookup 128 a7Tbl m 4 = 128
    have hns : isR6Special m = false := Bool.eq_false_iff.mpr hspec
    have hchk := allRange_spec a7_dead4_of_not_special hm1 (by omega : m < 129)
    simp only [hns, Bool.false_or, beq_iff_eq] at hchk
    have hrk : rk7_R6 a = none := by
      unfold isR6Special at hns
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hns
      rcases hns with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩,
        h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩,
        h24⟩, h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩
      simp [rk7_R6, m, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h21, h31]
    rw [hrk]
    exact hdead4 hchk

/-- The stage-`n` signature atlas restricted to the `[sigma z, γ 3)` (`R6`) band. -/
def R6BandAtlas {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) (n : ℕ) :
    Set (Signature n) :=
  {s | ∃ x : Set.Iio o, sigma z ≤ x ∧ x < gamma (universeAlgebra ho) z 3 ∧ sig z n x = s}

/-- **Exact Stage-7 `R6` Band Classification**:
    `R6BandAtlas z 7` is unconditionally the singleton `{sigOfRank 7 rk7_R6}`. -/
theorem r6BandAtlas_seven_eq_singleton (z : Self ho) :
    R6BandAtlas z 7 = {sigOfRank 7 rk7_R6} := by
  ext s
  constructor
  · rintro ⟨x, hlo, hhi, rfl⟩
    exact sig_seven_eq_rk7_R6 z hlo hhi
  · rintro rfl
    exact ⟨sigma z, le_rfl, sigma_lt_gamma_three z,
      sig_seven_eq_rk7_R6 z le_rfl (sigma_lt_gamma_three z)⟩

/-- **Unconditional Cross-Rank Stage-7 `R6` Band Atlas Invariance**:
    for any two limit ordinals `o, o'` (across arbitrary universes `u, v`) and any two strong
    movers `z : Self ho`, `z' : Self ho'`, `R6BandAtlas z 7 = R6BandAtlas z' 7`. -/
theorem r6BandAtlas_seven_eq {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    R6BandAtlas z 7 = R6BandAtlas z' 7 := by
  rw [r6BandAtlas_seven_eq_singleton z, r6BandAtlas_seven_eq_singleton z']

/-- **No Stage-7 Separating Point in `[σ, γ 3)`**:
    if `sig z 7 x ∉ Atlas z' 7`, then `x` cannot lie in `[sigma z, γ 3)`. -/
theorem not_separating_in_R6_stage_seven {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {x : Set.Iio o}
    (hx : sig z 7 x ∉ Atlas z' 7) :
    ¬ (sigma z ≤ x ∧ x < gamma (universeAlgebra ho) z 3) := by
  rintro ⟨hlo, hhi⟩
  apply hx
  refine ⟨sigma z', ?_⟩
  rw [sig_seven_eq_rk7_R6 z' le_rfl (sigma_lt_gamma_three z'),
      sig_seven_eq_rk7_R6 z hlo hhi]

end R6BandSeven

#print axioms act_sup_of_strict_sup
#print axioms act_mu_eq_mu_app
#print axioms act_num_fifteen_gamma_three
#print axioms gamma_shifted_sixteen_three
#print axioms act_num_three_mu4_eq_mu16
#print axioms mu16_lt_act_num_two_sigma
#print axioms gamma_seven_lt_act_z_sigma
#print axioms act_z_lt_gamma_seven_iff
#print axioms act_num_sixteen_lt_act_num_fifteen_sigma
#print axioms sig_seven_eq_rk7_R6
#print axioms r6BandAtlas_seven_eq_singleton
#print axioms r6BandAtlas_seven_eq
#print axioms not_separating_in_R6_stage_seven

end LogicUnity.CrossRepo.GeminiRecoverR6BandSeven
