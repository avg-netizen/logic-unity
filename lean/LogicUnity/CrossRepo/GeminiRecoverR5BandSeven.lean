import LogicUnity.CrossRepo.GeminiRecoverAtlasBridge
import LogicUnity.CrossRepo.GeminiRecoverTwoPoints

/-!
# RECOVER: Unconditional Stage-7 Rigidity on the `[γ 2, σ)` (`R5a..R5e`) Band

Advances Row 12 of `BLOCKED-OPUS56.md` (Queue target `RECOVER` in `ROADMAP.md`) at stage
`n = 7` (`128` numerals, strict ceiling `γ 7`) by settling the entire `[γ 2, sigma z)`
(`R5a..R5e`) band unconditionally across arbitrary limit ranks `o, o'` (in arbitrary
universes `u, v`) and arbitrary unrelated strong movers `z : Self ho`, `z' : Self ho'`:

1. **Exact Stage-7 Classification of `[γ 2, σ)`**:
   - Every point `x ∈ [γ 2, sigma z)` has exactly `53` live letters and `75` dead letters
     (every numeral not in the `53`-element live set satisfies `a7 m 4 = 128`, hence
     `m(x) ≥ m(γ 2) ≥ γ 7`).
   - Using `act_app_lt_act_iff` on `15 * 3 = 48` with `a = adj (num 3) x`:
     - on `R5a` (`x ∈ range(z^2)`), `15(x) = 60(x) = 51(x) = 50(x) = 49(x)` (5 strict rank
       classes `0..4`);
     - on `R5b, R5c, R5d, R5e` (`x ∉ range(z^2)`), `48(b(x)) < 15(x)` strictly for all
       `b ∈ {12, 3, 2, 1}` (12, 12, 15, 15 strict rank classes respectively).
2. **Unconditional Stage-7 `[γ 2, σ)` Atlas Rigidity**:
   - `canonicalR5Atlas7_card : canonicalR5Atlas7.card = 5` (pure kernel `decide`, zero `native_decide`).
   - `r5BandAtlas_seven_eq_canonical : R5BandAtlas z 7 = (canonicalR5Atlas7 : Set (Signature 7))`.
   - `r5BandAtlas_seven_eq : R5BandAtlas z 7 = R5BandAtlas z' 7`.
   - `not_separating_in_R5_stage_seven`: no stage-7 separating point can lie in `[γ 2, sigma z)`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverR5BandSeven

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

/-! ## Section 1–2. Universal Supremum Equivariance and Pure-Kernel `A_7`/`A_8` Tables -/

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

/-! ## Section 3. Stage-7 `R5a..R5e` Band Rigidity on `[γ 2, σ)` -/

section R5BandSeven

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

private theorem k1_eq_gamma_one (z : Self ho) :
    (Alg).act z ((Alg).crit z) = gamma (Alg) z 1 := by
  change (Alg).act z ((Alg).crit z) = (Alg).crit ((Alg).app z z)
  rw [(Alg).crit_app]

private theorem crit_num_four (z : Self ho) :
    (Alg).crit (num (Alg) z 4) = gamma (Alg) z 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by rfl]; rfl

private theorem crit_num_eight (z : Self ho) :
    (Alg).crit (num (Alg) z 8) = gamma (Alg) z 3 := by
  rw [show (8 : ℕ) = 2 ^ 3 by rfl]; rfl

private theorem crit_num_sixteen (z : Self ho) :
    (Alg).crit (num (Alg) z 16) = gamma (Alg) z 4 := by
  rw [show (16 : ℕ) = 2 ^ 4 by rfl]; rfl

private theorem crit_num_twelve (z : Self ho) :
    (Alg).crit (num (Alg) z 12) = gamma (Alg) z 2 := by
  have hag := agree_mul_six z (a := 8) (b := 4) (c := 12)
    (by omega) (by omega) (by omega) (by omega) (by decide)
  have hcrit : (Alg).crit ((Alg).app (num (Alg) z 8) (num (Alg) z 4)) = gamma (Alg) z 2 := by
    rw [(Alg).crit_app, crit_num_four z]
    exact (Alg).crit_fix (num (Alg) z 8) (gamma (Alg) z 2)
      ((crit_num_eight z).symm ▸ RealizeAbstractTables.strict (Alg) z (show 2 < 3 by decide))
  have hle : (Alg).crit ((Alg).app (num (Alg) z 8) (num (Alg) z 4)) ≤ gamma (Alg) z 6 := by
    rw [hcrit]; exact (RealizeAbstractTables.strict (Alg) z (show 2 < 6 by decide)).le
  rw [← hcrit]
  exact (hag.crit (.inl hle)).symm

private theorem crit_num_48 (z : Self ho) :
    (Alg).crit (num (Alg) z 48) = gamma (Alg) z 4 := by
  have h32 : (Alg).crit (num (Alg) z 32) = gamma (Alg) z 5 := by
    rw [show (32 : ℕ) = 2 ^ 5 by rfl]; rfl
  have hag := agree_mul_six z (a := 32) (b := 16) (c := 48)
    (by omega) (by omega) (by omega) (by omega) (by decide)
  have hcrit : (Alg).crit ((Alg).app (num (Alg) z 32) (num (Alg) z 16)) = gamma (Alg) z 4 := by
    rw [(Alg).crit_app, crit_num_sixteen z]
    exact (Alg).crit_fix (num (Alg) z 32) (gamma (Alg) z 4)
      (h32.symm ▸ RealizeAbstractTables.strict (Alg) z (show 4 < 5 by decide))
  have hle : (Alg).crit ((Alg).app (num (Alg) z 32) (num (Alg) z 16)) ≤ gamma (Alg) z 6 := by
    rw [hcrit]; exact (RealizeAbstractTables.strict (Alg) z (show 4 < 6 by decide)).le
  rw [← hcrit]
  exact (hag.crit (.inl hle)).symm

private theorem crit_num_80 (z : Self ho) :
    (Alg).crit (num (Alg) z 80) = gamma (Alg) z 4 := by
  have h64 : (Alg).crit (num (Alg) z 64) = gamma (Alg) z 6 := by
    rw [show (64 : ℕ) = 2 ^ 6 by rfl]; rfl
  have hag := agree_mul_six z (a := 64) (b := 16) (c := 80)
    (by omega) (by omega) (by omega) (by omega) (by decide)
  have hcrit : (Alg).crit ((Alg).app (num (Alg) z 64) (num (Alg) z 16)) = gamma (Alg) z 4 := by
    rw [(Alg).crit_app, crit_num_sixteen z]
    exact (Alg).crit_fix (num (Alg) z 64) (gamma (Alg) z 4)
      (h64.symm ▸ RealizeAbstractTables.strict (Alg) z (show 4 < 6 by decide))
  have hle : (Alg).crit ((Alg).app (num (Alg) z 64) (num (Alg) z 16)) ≤ gamma (Alg) z 6 := by
    rw [hcrit]; exact (RealizeAbstractTables.strict (Alg) z (show 4 < 6 by decide)).le
  rw [← hcrit]
  exact (hag.crit (.inl hle)).symm

private theorem crit_num_112 (z : Self ho) :
    (Alg).crit (num (Alg) z 112) = gamma (Alg) z 4 := by
  have h64 : (Alg).crit (num (Alg) z 64) = gamma (Alg) z 6 := by
    rw [show (64 : ℕ) = 2 ^ 6 by rfl]; rfl
  have hag := agree_mul_six z (a := 64) (b := 48) (c := 112)
    (by omega) (by omega) (by omega) (by omega) (by decide)
  have hcrit : (Alg).crit ((Alg).app (num (Alg) z 64) (num (Alg) z 48)) = gamma (Alg) z 4 := by
    rw [(Alg).crit_app, crit_num_48 z]
    exact (Alg).crit_fix (num (Alg) z 64) (gamma (Alg) z 4)
      (h64.symm ▸ RealizeAbstractTables.strict (Alg) z (show 4 < 6 by decide))
  have hle : (Alg).crit ((Alg).app (num (Alg) z 64) (num (Alg) z 48)) ≤ gamma (Alg) z 6 := by
    rw [hcrit]; exact (RealizeAbstractTables.strict (Alg) z (show 4 < 6 by decide)).le
  rw [← hcrit]
  exact (hag.crit (.inl hle)).symm

private theorem act_num_four_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 4) (gamma (Alg) z 3) = gamma (Alg) z 4 := by
  have hag := agree_mul_six z (a := 4) (b := 8) (c := 112)
    (by omega) (by omega) (by omega) (by omega) (by decide)
  have hle : (Alg).crit (num (Alg) z 112) ≤ gamma (Alg) z 6 := by
    rw [crit_num_112 z]; exact (RealizeAbstractTables.strict (Alg) z (show 4 < 6 by decide)).le
  rw [← crit_num_112 z, ← crit_num_eight z, ← (Alg).crit_app]
  exact hag.crit (.inr hle)

private theorem act_num_base_gamma_two (z : Self ho) :
    (Alg).act (num (Alg) z 12) (gamma (Alg) z 2) = gamma (Alg) z 4 ∧
    (Alg).act (num (Alg) z 3) (gamma (Alg) z 2) = gamma (Alg) z 4 ∧
    (Alg).act (num (Alg) z 2) (gamma (Alg) z 2) = gamma (Alg) z 4 ∧
    (Alg).act (num (Alg) z 1) (gamma (Alg) z 2) = gamma (Alg) z 4 := by
  have hle4 : gamma (Alg) z 4 ≤ gamma (Alg) z 6 :=
    (RealizeAbstractTables.strict (Alg) z (show 4 < 6 by decide)).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hag := agree_mul_six z (a := 12) (b := 4) (c := 80)
      (by omega) (by omega) (by omega) (by omega) (by decide)
    rw [← crit_num_80 z, ← crit_num_four z, ← (Alg).crit_app]
    exact hag.crit (.inr (by rw [crit_num_80 z]; exact hle4))
  · have hag := agree_mul_six z (a := 3) (b := 4) (c := 80)
      (by omega) (by omega) (by omega) (by omega) (by decide)
    rw [← crit_num_80 z, ← crit_num_four z, ← (Alg).crit_app]
    exact hag.crit (.inr (by rw [crit_num_80 z]; exact hle4))
  · have hag := agree_mul_six z (a := 2) (b := 4) (c := 48)
      (by omega) (by omega) (by omega) (by omega) (by decide)
    rw [← crit_num_48 z, ← crit_num_four z, ← (Alg).crit_app]
    exact hag.crit (.inr (by rw [crit_num_48 z]; exact hle4))
  · have hag := agree_mul_six z (a := 1) (b := 4) (c := 112)
      (by omega) (by omega) (by omega) (by omega) (by decide)
    rw [← crit_num_112 z, ← crit_num_four z, ← (Alg).crit_app]
    exact hag.crit (.inr (by rw [crit_num_112 z]; exact hle4))

private theorem act_num_fifteen_gamma_one (z : Self ho) :
    (Alg).act (num (Alg) z 15) (gamma (Alg) z 1) = gamma (Alg) z 5 := by
  rw [act_num_fifteen_gamma z 1]
  change (Alg).crit ((Alg).app (num (Alg) z 16) (num (Alg) z 16)) = gamma (Alg) z 5
  rw [(Alg).crit_app, crit_num_sixteen z, act_num_sixteen_gamma_four z]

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


/-- Rank profile constructor for stage-7 `[γ 2, sigma z)` (`R5a..R5e`):
    `r 0, r 1, r 2, r 3` are the relative ranks of `12(x), 3(x), 2(x), 1(x)` in `Fin k`;
    `eq15 = true` (only for `R5a`) merges `15(x)` with `60(x) = 51(x) = 50(x) = 49(x)`,
    while `eq15 = false` (`R5b..R5e`) places `15(x)` strictly above them at `2 + 3 * k`. -/
def liftR5 (k : ℕ) (r : Fin 4 → ℕ) (eq15 : Bool) : Letters 7 → Option ℕ := fun a =>
  let m := a.val + 1
  if m % 8 = 0 then some 0
  else if m % 16 = 4 then some 1
  else if m = 12 || m = 44 || m = 76 || m = 108 then some (2 + r 0)
  else if m = 3 || m = 35 || m = 67 || m = 99 then some (2 + r 1)
  else if m = 2 || m = 34 || m = 66 || m = 98 then some (2 + r 2)
  else if m = 1 || m = 33 || m = 65 || m = 97 then some (2 + r 3)
  else if m = 28 || m = 92 then some (2 + k + r 0)
  else if m = 19 || m = 83 then some (2 + k + r 1)
  else if m = 18 || m = 82 then some (2 + k + r 2)
  else if m = 17 || m = 81 then some (2 + k + r 3)
  else if m = 60 then some (2 + 2 * k + r 0)
  else if m = 51 then some (2 + 2 * k + r 1)
  else if m = 50 then some (2 + 2 * k + r 2)
  else if m = 49 then some (2 + 2 * k + r 3)
  else if m = 15 then some (if eq15 then 2 + 2 * k else 2 + 3 * k)
  else none

/-- The 5 canonical stage-7 rank profiles on `[γ 2, sigma z)` (`R5a..R5e`):
    all 5 have 53 live letters and 75 dead letters, with 5, 12, 12, 15, 15 rank classes. -/
def rk7_R5a : Letters 7 → Option ℕ := liftR5 1 ![0, 0, 0, 0] true
def rk7_R5b : Letters 7 → Option ℕ := liftR5 3 ![0, 2, 1, 1] false
def rk7_R5c : Letters 7 → Option ℕ := liftR5 3 ![0, 2, 0, 1] false
def rk7_R5d : Letters 7 → Option ℕ := liftR5 4 ![0, 3, 1, 2] false
def rk7_R5e : Letters 7 → Option ℕ := liftR5 4 ![0, 1, 2, 3] false

/-- The canonical, mover- and rank-independent stage-7 `[γ 2, sigma z)` atlas (5 signatures). -/
def canonicalR5Atlas7 : Finset (Signature 7) :=
  {sigOfRank 7 rk7_R5a, sigOfRank 7 rk7_R5b, sigOfRank 7 rk7_R5c,
   sigOfRank 7 rk7_R5d, sigOfRank 7 rk7_R5e}

/-- Exact cardinality of `canonicalR5Atlas7` (pure kernel `decide`, zero `native_decide`). -/
theorem canonicalR5Atlas7_card : canonicalR5Atlas7.card = 5 := by
  let L : List (Signature 7) :=
    [sigOfRank 7 rk7_R5a, sigOfRank 7 rk7_R5b, sigOfRank 7 rk7_R5c,
     sigOfRank 7 rk7_R5d, sigOfRank 7 rk7_R5e]
  let f : Signature 7 → Bool × Bool × Bool × Bool := fun s =>
    (s.2 ⟨11, by omega⟩ ⟨2, by omega⟩,
     s.2 ⟨11, by omega⟩ ⟨1, by omega⟩,
     s.2 ⟨1, by omega⟩ ⟨0, by omega⟩,
     s.2 ⟨2, by omega⟩ ⟨1, by omega⟩)
  have hnd : L.Nodup := List.Nodup.of_map f (by decide)
  have heq : canonicalR5Atlas7 = L.toFinset := by
    ext s; simp [canonicalR5Atlas7, L]
  rw [heq, List.toFinset_card_of_nodup hnd]
  rfl

private theorem act_num_three_of_lt_k1 (z : Self ho) {a : Set.Iio o}
    (ha : a < (Alg).act z ((Alg).crit z)) :
    (Alg).act (num (Alg) z 3) a = (Alg).act z ((Alg).act z a) := by
  have h2fix : (Alg).act (num (Alg) z 2) a = a := by
    refine (Alg).crit_fix (num (Alg) z 2) a ?_
    change a < (Alg).crit ((Alg).app z z)
    rwa [(Alg).crit_app]
  change (Alg).act ((Alg).app (num (Alg) z 2) z) a = _
  conv_lhs => rw [← h2fix]
  rw [(Alg).act_app]
  exact (self_app_eq_iff_mem_range z ((Alg).act z a)).mpr ⟨a, rfl⟩

private theorem act_num_fifteen_of_lt_k1 (z : Self ho) {a : Set.Iio o}
    (ha : a < (Alg).act z ((Alg).crit z))
    (h12lt : (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 3) a) < gamma (Alg) z 7) :
    (Alg).act (num (Alg) z 15) a = (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 3) a) := by
  have ha2 : a < gamma (Alg) z 2 :=
    (k1_eq_gamma_one z ▸ ha).trans (RealizeAbstractTables.strict (Alg) z (show 1 < 2 by decide))
  have h12a : (Alg).act (num (Alg) z 12) a = a := by
    refine (Alg).crit_fix (num (Alg) z 12) a ?_
    rwa [crit_num_twelve z]
  have happ : (Alg).act ((Alg).app (num (Alg) z 12) (num (Alg) z 3)) a =
      (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 3) a) := by
    conv_lhs => rw [← h12a]
    rw [(Alg).act_app]
  rw [← happ]
  exact (act_app_eq_of_a7_lt_gamma_seven z (a := 12) (b := 3) (c := 15)
    (by omega) (by omega) (by omega) (by omega) (by decide) a
    (.inl (by rwa [happ]))).symm

private theorem r5a_base_eq_of_lt_k1 (z : Self ho) {a : Set.Iio o}
    (ha : a < (Alg).act z ((Alg).crit z)) :
    let y := (Alg).act (num (Alg) z 3) a
    (Alg).act (num (Alg) z 12) y = (Alg).act z y ∧
    (Alg).act (num (Alg) z 3) y = (Alg).act z y ∧
    (Alg).act (num (Alg) z 2) y = (Alg).act z y := by
  intro y
  have hy_eq : y = (Alg).act z ((Alg).act z a) := act_num_three_of_lt_k1 z ha
  have hy_lt3 : y < gamma (Alg) z 3 := by
    rw [← act_num_three_k1 z]
    exact (Alg).act_strictMono (num (Alg) z 3) ha
  have hza_lt_mu : (Alg).act z a < mu z := by
    refine (act_z_lt_gamma_three_iff z ((Alg).act z a)).mp ?_
    rwa [← hy_eq]
  have hy_lt_sig : y < sigma z := by
    rw [hy_eq]; exact act_z_lt_sigma z hza_lt_mu
  have h1y_lt7 : (Alg).act z y < gamma (Alg) z 7 :=
    ((act_z_lt_gamma_five_iff z y).mpr hy_lt_sig).trans
      (RealizeAbstractTables.strict (Alg) z (show 5 < 7 by decide))
  have h2y : (Alg).act (num (Alg) z 2) y = (Alg).act z y :=
    (self_app_eq_iff_mem_range z y).mpr ⟨(Alg).act z a, hy_eq.symm⟩
  have h2za : (Alg).act (num (Alg) z 2) ((Alg).act z a) = y := by
    rw [hy_eq]
    exact (self_app_eq_iff_mem_range z ((Alg).act z a)).mpr ⟨a, rfl⟩
  have h3y : (Alg).act (num (Alg) z 3) y = (Alg).act z y := by
    change (Alg).act ((Alg).app (num (Alg) z 2) z) y = _
    conv_lhs => rw [← h2za]
    rw [(Alg).act_app, ← hy_eq, h2y]
  have h12y : (Alg).act (num (Alg) z 12) y = (Alg).act z y := by
    have h33 : (Alg).act ((Alg).app (num (Alg) z 3) (num (Alg) z 3)) y =
        (Alg).act (num (Alg) z 3) y :=
      (self_app_eq_iff_mem_range (num (Alg) z 3) y).mpr ⟨a, rfl⟩
    have hlt : (Alg).act ((Alg).app (num (Alg) z 3) (num (Alg) z 3)) y < gamma (Alg) z 7 := by
      rw [h33, h3y]; exact h1y_lt7
    have heq := act_app_eq_of_a7_lt_gamma_seven z (a := 3) (b := 3) (c := 12)
      (by omega) (by omega) (by omega) (by omega) (by decide) y (.inl hlt)
    rw [← heq, h33, h3y]
  exact ⟨h12y, h3y, h2y⟩

/-- On `[γ 2, sigma z)`, if `x = 3(a)` (`R5a`), then `48(12(x)) = 15(x)`. -/
private theorem act_num_48_eq_fifteen_of_eq_three (z : Self ho) {x : Set.Iio o}
    (hhi : x < sigma z) (heq : x = (Alg).act (num (Alg) z 3) (adj (num (Alg) z 3) x)) :
    (Alg).act (num (Alg) z 48) ((Alg).act (num (Alg) z 12) x) =
      (Alg).act (num (Alg) z 15) x := by
  set a := adj (num (Alg) z 3) x
  have hx3 : x < gamma (Alg) z 3 := hhi.trans (sigma_lt_gamma_three z)
  have ha_lt : a < (Alg).act z ((Alg).crit z) := by
    by_contra! hge
    have h1 : gamma (Alg) z 3 ≤ (Alg).act (num (Alg) z 3) a := by
      rw [← act_num_three_k1 z]
      exact ((Alg).act_strictMono (num (Alg) z 3)).monotone hge
    rw [← heq] at h1
    exact hx3.not_ge h1
  have h12eq1 : (Alg).act (num (Alg) z 12) x = (Alg).act z x := by
    have h := (r5a_base_eq_of_lt_k1 z ha_lt).1
    rwa [← heq] at h
  have h12lt7 : (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 3) a) < gamma (Alg) z 7 := by
    rw [← heq, h12eq1]
    exact ((act_z_lt_gamma_five_iff z x).mpr hhi).trans
      (RealizeAbstractTables.strict (Alg) z (show 5 < 7 by decide))
  have h15a : (Alg).act (num (Alg) z 15) a = (Alg).act (num (Alg) z 12) x := by
    rw [heq]; exact act_num_fifteen_of_lt_k1 z ha_lt h12lt7
  have h15x_lt7 : (Alg).act (num (Alg) z 15) x < gamma (Alg) z 7 := by
    rw [← act_num_fifteen_gamma_three z]
    exact (Alg).act_strictMono (num (Alg) z 15) hx3
  have happ : (Alg).act ((Alg).app (num (Alg) z 15) (num (Alg) z 3)) ((Alg).act (num (Alg) z 12) x) =
      (Alg).act (num (Alg) z 15) x := by
    rw [← h15a, (Alg).act_app, ← heq]
  rw [← happ]
  exact (act_app_eq_of_a7_lt_gamma_seven z (a := 15) (b := 3) (c := 48)
    (by omega) (by omega) (by omega) (by omega) (by decide) ((Alg).act (num (Alg) z 12) x)
    (.inl (by rwa [happ]))).symm

/-- On `[γ 2, sigma z)`, if `x < 3(adj 3 x)` (`R5b..R5e`), then `48(b(x)) < 15(x)`
    for every base numeral `b ∈ {12, 3, 2, 1}` whose output is `< γ 5`. -/
private theorem act_num_48_lt_fifteen_of_lt_three (z : Self ho) {x : Set.Iio o}
    (hhi : x < sigma z) (hlt : x < (Alg).act (num (Alg) z 3) (adj (num (Alg) z 3) x))
    {b : ℕ} (hb : b = 12 ∨ b = 3 ∨ b = 2 ∨ b = 1)
    (hblt5 : (Alg).act (num (Alg) z b) x < gamma (Alg) z 5) :
    (Alg).act (num (Alg) z 48) ((Alg).act (num (Alg) z b) x) <
      (Alg).act (num (Alg) z 15) x := by
  set a := adj (num (Alg) z 3) x
  have hx3 : x < gamma (Alg) z 3 := hhi.trans (sigma_lt_gamma_three z)
  have ha_le : a ≤ (Alg).act z ((Alg).crit z) := by
    refine (adj_le_iff (num (Alg) z 3) x _).mpr ?_
    rw [act_num_three_k1 z]; exact hx3.le
  have hbx_lt_15a : (Alg).act (num (Alg) z b) x < (Alg).act (num (Alg) z 15) a := by
    rcases eq_or_lt_of_le ha_le with ha_eq | ha_lt
    · rw [ha_eq, k1_eq_gamma_one z, act_num_fifteen_gamma_one z]
      exact hblt5
    · set y := (Alg).act (num (Alg) z 3) a
      have hy_lt3 : y < gamma (Alg) z 3 := by
        rw [← act_num_three_k1 z]
        exact (Alg).act_strictMono (num (Alg) z 3) ha_lt
      have hy_lt_sig : y < sigma z := by
        have hy_eq : y = (Alg).act z ((Alg).act z a) := act_num_three_of_lt_k1 z ha_lt
        have hza_lt_mu : (Alg).act z a < mu z := by
          refine (act_z_lt_gamma_three_iff z ((Alg).act z a)).mp ?_
          rwa [← hy_eq]
        rw [hy_eq]; exact act_z_lt_sigma z hza_lt_mu
      obtain ⟨h12y, h3y, h2y⟩ := r5a_base_eq_of_lt_k1 z ha_lt
      have h12lt7 : (Alg).act (num (Alg) z 12) y < gamma (Alg) z 7 := by
        rw [h12y]
        exact ((act_z_lt_gamma_five_iff z y).mpr hy_lt_sig).trans
          (RealizeAbstractTables.strict (Alg) z (show 5 < 7 by decide))
      have h15a : (Alg).act (num (Alg) z 15) a = (Alg).act z y := by
        rw [act_num_fifteen_of_lt_k1 z ha_lt h12lt7, h12y]
      rw [h15a]
      have hby_eq : (Alg).act (num (Alg) z b) y = (Alg).act z y := by
        rcases hb with rfl | rfl | rfl | rfl
        · exact h12y
        · exact h3y
        · exact h2y
        · rfl
      rw [← hby_eq]
      exact (Alg).act_strictMono (num (Alg) z b) hlt
  have happ_lt : (Alg).act ((Alg).app (num (Alg) z 15) (num (Alg) z 3))
      ((Alg).act (num (Alg) z b) x) < (Alg).act (num (Alg) z 15) x :=
    (act_app_lt_act_iff (num (Alg) z 15) (num (Alg) z 3) ((Alg).act (num (Alg) z b) x) x).mpr
      hbx_lt_15a
  have h15x_lt7 : (Alg).act (num (Alg) z 15) x < gamma (Alg) z 7 := by
    rw [← act_num_fifteen_gamma_three z]
    exact (Alg).act_strictMono (num (Alg) z 15) hx3
  have heq := act_app_eq_of_a7_lt_gamma_seven z (a := 15) (b := 3) (c := 48)
    (by omega) (by omega) (by omega) (by omega) (by decide) ((Alg).act (num (Alg) z b) x)
    (.inl (happ_lt.trans h15x_lt7))
  rwa [← heq]

/-- Uniform stage-7 signature lifting theorem on `[γ 2, sigma z)`:
    given the relative rank assignment `r : Fin 4 → ℕ` of `(12(x), 3(x), 2(x), 1(x))`
    into a strictly increasing `k`-tuple `u 0 < ... < u (k-1)` inside `[γ 4, γ 5)`,
    together with the `eq15` flag (`true` iff `x = 3(adj 3 x)`), `sig z 7 x` equals
    `sigOfRank 7 (liftR5 k r eq15)`. -/
private theorem sig_seven_eq_liftR5 (z : Self ho) {x : Set.Iio o}
    (hlo : gamma (Alg) z 2 ≤ x) (hhi : x < sigma z)
    (k : ℕ) (hk : 0 < k) (r : Fin 4 → ℕ) (hr : ∀ i : Fin 4, r i < k)
    (eq15 : Bool)
    (u : ℕ → Set.Iio o)
    (hu_mono : ∀ i j, i < j → j < k → u i < u j)
    (hu_lo : ∀ i, i < k → gamma (Alg) z 4 ≤ u i)
    (hu_hi : ∀ i, i < k → u i < gamma (Alg) z 5)
    (h12 : (Alg).act (num (Alg) z 12) x = u (r 0))
    (h3 : (Alg).act (num (Alg) z 3) x = u (r 1))
    (h2 : (Alg).act (num (Alg) z 2) x = u (r 2))
    (h1 : (Alg).act (num (Alg) z 1) x = u (r 3))
    (heq15 : if eq15 then
        k = 1 ∧ (Alg).act (num (Alg) z 48) (u 0) = (Alg).act (num (Alg) z 15) x
      else
        ∀ i, i < k → (Alg).act (num (Alg) z 48) (u i) < (Alg).act (num (Alg) z 15) x) :
    sig z 7 x = sigOfRank 7 (liftR5 k r eq15) := by
  have hx3 : x < gamma (Alg) z 3 := hhi.trans (sigma_lt_gamma_three z)
  have hx4 : x < gamma (Alg) z 4 := hx3.trans (RealizeAbstractTables.strict (Alg) z (show 3 < 4 by decide))
  have hx7 : x < gamma (Alg) z 7 := hx3.trans (RealizeAbstractTables.strict (Alg) z (show 3 < 7 by decide))
  have h15_lt7 : (Alg).act (num (Alg) z 15) x < gamma (Alg) z 7 := by
    rw [← act_num_fifteen_gamma_three z]
    exact (Alg).act_strictMono (num (Alg) z 15) hx3
  have h01 : x < (Alg).act (num (Alg) z 4) x :=
    hx3.trans_le (act_num_four_gamma_two z ▸ ((Alg).act_strictMono (num (Alg) z 4)).monotone hlo)
  have h4_lt_g4 : (Alg).act (num (Alg) z 4) x < gamma (Alg) z 4 := by
    rw [← act_num_four_gamma_three z]
    exact (Alg).act_strictMono (num (Alg) z 4) hx3
  have h16x : (Alg).act (num (Alg) z 16) x = x := (Alg).crit_fix (num (Alg) z 16) x hx4
  have h16u_ge5 : ∀ i, i < k → gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 16) (u i) := by
    intro i hi
    rw [← act_num_sixteen_gamma_four z]
    exact ((Alg).act_strictMono (num (Alg) z 16)).monotone (hu_lo i hi)
  have h16u_lt6 : ∀ i, i < k → (Alg).act (num (Alg) z 16) (u i) < gamma (Alg) z 6 := by
    intro i hi
    rw [← act_num_sixteen_gamma_five z]
    exact (Alg).act_strictMono (num (Alg) z 16) (hu_hi i hi)
  have h16u_lt7 : ∀ i, i < k → (Alg).act (num (Alg) z 16) (u i) < gamma (Alg) z 7 :=
    fun i hi => (h16u_lt6 i hi).trans (RealizeAbstractTables.strict (Alg) z (show 6 < 7 by decide))
  have h48u_le15 : ∀ i, i < k → (Alg).act (num (Alg) z 48) (u i) ≤ (Alg).act (num (Alg) z 15) x := by
    intro i hi
    cases eq15 with
    | true =>
      simp only [ite_true] at heq15
      have hi0 : i = 0 := by omega
      subst hi0; exact heq15.2.le
    | false =>
      simp only [Bool.false_eq_true, ite_false] at heq15
      exact (heq15 i hi).le
  have h48u_lt7 : ∀ i, i < k → (Alg).act (num (Alg) z 48) (u i) < gamma (Alg) z 7 :=
    fun i hi => (h48u_le15 i hi).trans_lt h15_lt7
  have h16_16_eq_48 : ∀ {b : ℕ} {i : ℕ}, i < k →
      (b = 12 ∨ b = 3 ∨ b = 2 ∨ b = 1) →
      (Alg).act (num (Alg) z b) x = u i →
      (Alg).act (num (Alg) z (b + 48)) x = (Alg).act (num (Alg) z 48) (u i) := by
    intro b i hi hb hbx
    have hb1 : 1 ≤ b := by rcases hb with rfl | rfl | rfl | rfl <;> omega
    have hb15 : b ≤ 15 := by rcases hb with rfl | rfl | rfl | rfl <;> omega
    rw [show b + 48 = 16 * 3 + b by omega, ← hbx]
    exact act_mul16_add_eq z (q := 3) (r := b) (by omega) (by omega) hb1 hb15 hx4
      (.inl (by rw [hbx]; exact h48u_lt7 i hi))
  have h16_lt_48 : ∀ i j, i < k → j < k →
      (Alg).act (num (Alg) z 16) (u j) < (Alg).act (num (Alg) z 48) (u i) := by
    intro i j hi hj
    have h48_g4 : (Alg).act (num (Alg) z 48) (gamma (Alg) z 4) = gamma (Alg) z 6 := by
      have hag := agree_mul_six z (a := 48) (b := 16) (c := 64)
        (by omega) (by omega) (by omega) (by omega) (by decide)
      have h64 : (Alg).crit (num (Alg) z 64) = gamma (Alg) z 6 := by
        rw [show (64 : ℕ) = 2 ^ 6 by rfl]; rfl
      rw [← h64, ← crit_num_sixteen z, ← (Alg).crit_app]
      exact hag.crit (.inr (by rw [h64]))
    exact (h16u_lt6 j hj).trans_le (h48_g4 ▸ ((Alg).act_strictMono (num (Alg) z 48)).monotone (hu_lo i hi))
  let K : ℕ := if eq15 then 2 + 3 * k else 3 + 3 * k
  let v : ℕ → Set.Iio o := fun i =>
    if i = 0 then x
    else if i = 1 then (Alg).act (num (Alg) z 4) x
    else if i < 2 + k then u (i - 2)
    else if i < 2 + 2 * k then (Alg).act (num (Alg) z 16) (u (i - (2 + k)))
    else if i < 2 + 3 * k then (Alg).act (num (Alg) z 48) (u (i - (2 + 2 * k)))
    else (Alg).act (num (Alg) z 15) x
  have hv_mono : ∀ i j, i < j → j < K → v i < v j := by
    intro i j hij hj
    have hstep : ∀ t, t + 1 < K → v t < v (t + 1) := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0; simp only [v, ite_true, show ¬ (1 = 0) by omega, ite_false]; exact h01
      by_cases ht1 : t = 1
      · subst ht1
        simp only [v, show ¬ (1 = 0) by omega, ite_true, show ¬ (2 = 0) by omega,
          show ¬ (2 = 1) by omega, ite_false, show 2 < 2 + k by omega, Nat.sub_self]
        exact h4_lt_g4.trans_le (hu_lo 0 hk)
      by_cases ht2 : t + 1 < 2 + k
      · simp only [v, ht0, ht1, show ¬ (t + 1 = 0) by omega, show ¬ (t + 1 = 1) by omega,
          ite_false, show t < 2 + k by omega, ht2, ite_true]
        exact hu_mono (t - 2) (t + 1 - 2) (by omega) (by omega)
      by_cases ht2b : t < 2 + k
      · have hteq : t + 1 = 2 + k := by omega
        rw [hteq]
        simp only [v, ht0, ht1, ht2b, show ¬ (2 + k = 0) by omega, show ¬ (2 + k = 1) by omega,
          show ¬ (2 + k < 2 + k) by omega, show 2 + k < 2 + 2 * k by omega,
          ite_true, ite_false, Nat.sub_self]
        exact (hu_hi (t - 2) (by omega)).trans_le (h16u_ge5 0 hk)
      by_cases ht3 : t + 1 < 2 + 2 * k
      · simp only [v, ht0, ht1, show ¬ (t + 1 = 0) by omega, show ¬ (t + 1 = 1) by omega,
          ht2b, ht2, ite_false, show t < 2 + 2 * k by omega, ht3, ite_true]
        exact (Alg).act_strictMono (num (Alg) z 16) (hu_mono (t - (2 + k)) (t + 1 - (2 + k)) (by omega) (by omega))
      by_cases ht3b : t < 2 + 2 * k
      · have hteq : t + 1 = 2 + 2 * k := by omega
        rw [hteq]
        simp only [v, ht0, ht1, ht2b, ht3b, show ¬ (2 + 2 * k = 0) by omega,
          show ¬ (2 + 2 * k = 1) by omega, show ¬ (2 + 2 * k < 2 + k) by omega,
          show ¬ (2 + 2 * k < 2 + 2 * k) by omega, show 2 + 2 * k < 2 + 3 * k by omega,
          ite_true, ite_false, Nat.sub_self]
        exact h16_lt_48 0 (t - (2 + k)) hk (by omega)
      by_cases ht4 : t + 1 < 2 + 3 * k
      · simp only [v, ht0, ht1, show ¬ (t + 1 = 0) by omega, show ¬ (t + 1 = 1) by omega,
          ht2b, ht2, ht3b, ht3, ite_false, show t < 2 + 3 * k by omega, ht4, ite_true]
        exact (Alg).act_strictMono (num (Alg) z 48) (hu_mono (t - (2 + 2 * k)) (t + 1 - (2 + 2 * k)) (by omega) (by omega))
      · have hfls : eq15 = false := by
          cases h : eq15 with
          | true => simp [K, h] at ht; omega
          | false => rfl
        have ht4b : t < 2 + 3 * k := by simp [K, hfls] at ht; omega
        simp only [v, ht0, ht1, show ¬ (t + 1 = 0) by omega, show ¬ (t + 1 = 1) by omega,
          ht2b, ht2, ht3b, ht3, ht4, ite_false, ht4b, ite_true]
        simp only [hfls, Bool.false_eq_true, ite_false] at heq15
        exact heq15 (t - (2 + 2 * k)) (by omega)
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | rfl
      · exact (ih h (by omega)).trans (hstep j hj)
      · exact hstep i hj
  have hv_lt : ∀ i, i < K → v i < gamma (Alg) z 7 := by
    intro i hi
    have hlast : v (K - 1) < gamma (Alg) z 7 := by
      cases h : eq15 with
      | true =>
        simp only [K, h, ite_true, v]
        simp only [h, ite_true] at heq15
        have hk1 : k = 1 := heq15.1
        simp only [hk1]
        simpa using h48u_lt7 0 hk
      | false =>
        simp only [K, h, Bool.false_eq_true, ite_false, v]
        simp only [show ¬ (3 + 3 * k - 1 = 0) by omega, show ¬ (3 + 3 * k - 1 = 1) by omega,
          show ¬ (3 + 3 * k - 1 < 2 + k) by omega, show ¬ (3 + 3 * k - 1 < 2 + 2 * k) by omega,
          show ¬ (3 + 3 * k - 1 < 2 + 3 * k) by omega, ite_false]
        exact h15_lt7
    rcases eq_or_lt_of_le (show i ≤ K - 1 by omega) with rfl | hlt
    · exact hlast
    · exact (hv_mono i (K - 1) hlt (by omega)).trans hlast
  have hv0 : v 0 = x := by simp [v]
  have hv1 : v 1 = (Alg).act (num (Alg) z 4) x := by simp [v]
  have hv_t1 : ∀ i, i < k → v (2 + i) = u i := by
    intro i hi
    simp only [v, show ¬ (2 + i = 0) by omega, show ¬ (2 + i = 1) by omega, ite_false,
      show 2 + i < 2 + k by omega, ite_true, Nat.add_sub_cancel_left]
  have hv_t2 : ∀ i, i < k → v (2 + k + i) = (Alg).act (num (Alg) z 16) (u i) := by
    intro i hi
    simp only [v, show ¬ (2 + k + i = 0) by omega, show ¬ (2 + k + i = 1) by omega,
      show ¬ (2 + k + i < 2 + k) by omega, ite_false,
      show 2 + k + i < 2 + 2 * k by omega, ite_true, Nat.add_sub_cancel_left]
  have hv_t3 : ∀ i, i < k → v (2 + 2 * k + i) = (Alg).act (num (Alg) z 48) (u i) := by
    intro i hi
    simp only [v, show ¬ (2 + 2 * k + i = 0) by omega, show ¬ (2 + 2 * k + i = 1) by omega,
      show ¬ (2 + 2 * k + i < 2 + k) by omega, show ¬ (2 + 2 * k + i < 2 + 2 * k) by omega,
      ite_false, show 2 + 2 * k + i < 2 + 3 * k by omega, ite_true, Nat.add_sub_cancel_left]
  have hbase_family : ∀ {b : ℕ} {idx : Fin 4},
      (b = 12 ∨ b = 3 ∨ b = 2 ∨ b = 1) →
      (Alg).act (num (Alg) z b) x = u (r idx) →
      (Alg).act (num (Alg) z (b + 32)) x = u (r idx) ∧
      (Alg).act (num (Alg) z (b + 64)) x = u (r idx) ∧
      (Alg).act (num (Alg) z (b + 96)) x = u (r idx) ∧
      (Alg).act (num (Alg) z (b + 16)) x = (Alg).act (num (Alg) z 16) (u (r idx)) ∧
      (Alg).act (num (Alg) z (b + 80)) x = (Alg).act (num (Alg) z 16) (u (r idx)) ∧
      (Alg).act (num (Alg) z (b + 48)) x = (Alg).act (num (Alg) z 48) (u (r idx)) := by
    intro b idx hb hbx
    have hb1 : 1 ≤ b := by rcases hb with rfl | rfl | rfl | rfl <;> omega
    have hb15 : b ≤ 15 := by rcases hb with rfl | rfl | rfl | rfl <;> omega
    have hri := hr idx
    obtain ⟨h32u, h64u, h96u⟩ := act_mul32_of_lt_gamma_five z (hu_hi (r idx) hri)
    have h80u := act_num_eighty_eq_sixteen_of_lt_gamma_five z (hu_hi (r idx) hri)
    have hult7 : u (r idx) < gamma (Alg) z 7 :=
      (hu_hi (r idx) hri).trans (RealizeAbstractTables.strict (Alg) z (show 5 < 7 by decide))
    refine ⟨?_, ?_, ?_, ?_, ?_, h16_16_eq_48 hri hb hbx⟩
    · rw [show b + 32 = 16 * 2 + b by omega]
      have := act_mul16_add_eq z (q := 2) (r := b) (by omega) (by omega) hb1 hb15 hx4
        (.inl (by rw [hbx, h32u]; exact hult7))
      rw [this, hbx, h32u]
    · rw [show b + 64 = 16 * 4 + b by omega]
      have := act_mul16_add_eq z (q := 4) (r := b) (by omega) (by omega) hb1 hb15 hx4
        (.inl (by rw [hbx, h64u]; exact hult7))
      rw [this, hbx, h64u]
    · rw [show b + 96 = 16 * 6 + b by omega]
      have := act_mul16_add_eq z (q := 6) (r := b) (by omega) (by omega) hb1 hb15 hx4
        (.inl (by rw [hbx, h96u]; exact hult7))
      rw [this, hbx, h96u]
    · rw [show b + 16 = 16 * 1 + b by omega]
      have := act_mul16_add_eq z (q := 1) (r := b) (by omega) (by omega) hb1 hb15 hx4
        (.inl (by rw [hbx]; exact h16u_lt7 (r idx) hri))
      rw [this, hbx]
    · rw [show b + 80 = 16 * 5 + b by omega]
      have := act_mul16_add_eq z (q := 5) (r := b) (by omega) (by omega) hb1 hb15 hx4
        (.inl (by rw [hbx, h80u]; exact h16u_lt7 (r idx) hri))
      rw [this, hbx, h80u]
  obtain ⟨h44, h76, h108, h28, h92, h60⟩ := hbase_family (b := 12) (idx := 0) (.inl rfl) h12
  obtain ⟨h35, h67, h99, h19, h83, h51⟩ := hbase_family (b := 3) (idx := 1) (.inr (.inl rfl)) h3
  obtain ⟨h34, h66, h98, h18, h82, h50⟩ := hbase_family (b := 2) (idx := 2) (.inr (.inr (.inl rfl))) h2
  obtain ⟨h33, h65, h97, h17, h81, h49⟩ := hbase_family (b := 1) (idx := 3) (.inr (.inr (.inr rfl))) h1
  refine sig_eq_sigOfRank_seven z K x v (liftR5 k r eq15) hv_mono hv_lt ?_
  intro a
  set m := a.val + 1
  have hm1 : 1 ≤ m := by omega
  have hm128 : m ≤ 128 := by have := a.isLt; omega
  have hout : output z 7 a x = (Alg).act (num (Alg) z m) x := rfl
  have hdead4 : tblLookup 128 a7Tbl m 4 = 128 → gamma (Alg) z 7 ≤ output z 7 a x := by
    intro htop
    rw [hout]
    have hge := act_crit_ge_gamma_seven_of_a7_top z hm1 hm128 (by omega) (by omega) htop
    exact hge.trans (((Alg).act_strictMono (num (Alg) z m)).monotone hlo)
  by_cases hspec : isR6Special m = true
  · by_cases hmod8 : m % 8 = 0
    · have hrk : liftR5 k r eq15 a = some 0 := by simp [liftR5, m, hmod8]
      rw [hrk]
      refine ⟨by cases eq15 <;> simp [K], ?_⟩
      rw [hout, hv0]
      by_cases hmod16 : m % 16 = 0
      · rw [show m = 16 * (m / 16) by omega]
        exact act_mul16_of_lt_gamma_four z (m / 16) (by omega) (by omega) x hx4
      · by_cases hm8 : m = 8
        · rw [hm8]; exact (Alg).crit_fix (num (Alg) z 8) x ((crit_num_eight z).symm ▸ hx3)
        · rw [show m = 16 * (m / 16) + 8 by omega]
          have h8x : (Alg).act (num (Alg) z 8) x = x :=
            (Alg).crit_fix (num (Alg) z 8) x ((crit_num_eight z).symm ▸ hx3)
          have h16q : (Alg).act (num (Alg) z (16 * (m / 16))) ((Alg).act (num (Alg) z 8) x) = x := by
            rw [h8x]; exact act_mul16_of_lt_gamma_four z (m / 16) (by omega) (by omega) x hx4
          rw [act_mul16_add_eq z (q := m / 16) (r := 8) (by omega) (by omega) (by omega) (by omega)
            hx4 (.inl (by rw [h16q]; exact hx7)), h16q]
    · by_cases hmod16 : m % 16 = 4
      · have hrk : liftR5 k r eq15 a = some 1 := by simp [liftR5, m, hmod8, hmod16]
        rw [hrk]
        refine ⟨by cases eq15 <;> simp [K] <;> omega, ?_⟩
        rw [hout, hv1]
        by_cases hm4 : m = 4
        · rw [hm4]
        · rw [show m = 16 * (m / 16) + 4 by omega]
          have h16q : (Alg).act (num (Alg) z (16 * (m / 16))) ((Alg).act (num (Alg) z 4) x) =
              (Alg).act (num (Alg) z 4) x :=
            act_mul16_of_lt_gamma_four z (m / 16) (by omega) (by omega) _ h4_lt_g4
          rw [act_mul16_add_eq z (q := m / 16) (r := 4) (by omega) (by omega) (by omega) (by omega)
            hx4 (.inl (by rw [h16q]; exact h4_lt_g4.trans (RealizeAbstractTables.strict (Alg) z (show 4 < 7 by decide)))), h16q]
      · have hcases : m = 12 ∨ m = 44 ∨ m = 76 ∨ m = 108 ∨
            m = 3 ∨ m = 35 ∨ m = 67 ∨ m = 99 ∨
            m = 2 ∨ m = 34 ∨ m = 66 ∨ m = 98 ∨
            m = 1 ∨ m = 33 ∨ m = 65 ∨ m = 97 ∨
            m = 28 ∨ m = 92 ∨ m = 19 ∨ m = 83 ∨ m = 18 ∨ m = 82 ∨ m = 17 ∨ m = 81 ∨
            m = 60 ∨ m = 51 ∨ m = 50 ∨ m = 49 ∨ m = 15 := by
          unfold isR6Special at hspec
          simp only [Bool.or_eq_true, beq_iff_eq] at hspec
          omega
        have hK_t1 : ∀ idx : Fin 4, 2 + r idx < K := fun idx => by
          have := hr idx; cases eq15 <;> simp [K] <;> omega
        have hK_t2 : ∀ idx : Fin 4, 2 + k + r idx < K := fun idx => by
          have := hr idx; cases eq15 <;> simp [K] <;> omega
        have hK_t3 : ∀ idx : Fin 4, 2 + 2 * k + r idx < K := fun idx => by
          have := hr idx; cases eq15 <;> simp [K] <;> omega
        rcases hcases with hm | hm | hm | hm | hm | hm | hm | hm |
            hm | hm | hm | hm | hm | hm | hm | hm |
            hm | hm | hm | hm | hm | hm | hm | hm |
            hm | hm | hm | hm | hm
        · have hrk : liftR5 k r eq15 a = some (2 + r 0) := by simp [liftR5, show a.val + 1 = 12 from hm]
          rw [hrk]; exact ⟨hK_t1 0, by rw [hout, hm, hv_t1 _ (hr 0)]; exact h12⟩
        · have hrk : liftR5 k r eq15 a = some (2 + r 0) := by simp [liftR5, show a.val + 1 = 44 from hm]
          rw [hrk]; exact ⟨hK_t1 0, by rw [hout, hm, hv_t1 _ (hr 0)]; exact h44⟩
        · have hrk : liftR5 k r eq15 a = some (2 + r 0) := by simp [liftR5, show a.val + 1 = 76 from hm]
          rw [hrk]; exact ⟨hK_t1 0, by rw [hout, hm, hv_t1 _ (hr 0)]; exact h76⟩
        · have hrk : liftR5 k r eq15 a = some (2 + r 0) := by simp [liftR5, show a.val + 1 = 108 from hm]
          rw [hrk]; exact ⟨hK_t1 0, by rw [hout, hm, hv_t1 _ (hr 0)]; exact h108⟩
        · have hrk : liftR5 k r eq15 a = some (2 + r 1) := by simp [liftR5, show a.val + 1 = 3 from hm]
          rw [hrk]; exact ⟨hK_t1 1, by rw [hout, hm, hv_t1 _ (hr 1)]; exact h3⟩
        · have hrk : liftR5 k r eq15 a = some (2 + r 1) := by simp [liftR5, show a.val + 1 = 35 from hm]
          rw [hrk]; exact ⟨hK_t1 1, by rw [hout, hm, hv_t1 _ (hr 1)]; exact h35⟩
        · have hrk : liftR5 k r eq15 a = some (2 + r 1) := by simp [liftR5, show a.val + 1 = 67 from hm]
          rw [hrk]; exact ⟨hK_t1 1, by rw [hout, hm, hv_t1 _ (hr 1)]; exact h67⟩
        · have hrk : liftR5 k r eq15 a = some (2 + r 1) := by simp [liftR5, show a.val + 1 = 99 from hm]
          rw [hrk]; exact ⟨hK_t1 1, by rw [hout, hm, hv_t1 _ (hr 1)]; exact h99⟩
        · have hrk : liftR5 k r eq15 a = some (2 + r 2) := by simp [liftR5, show a.val + 1 = 2 from hm]
          rw [hrk]; exact ⟨hK_t1 2, by rw [hout, hm, hv_t1 _ (hr 2)]; exact h2⟩
        · have hrk : liftR5 k r eq15 a = some (2 + r 2) := by simp [liftR5, show a.val + 1 = 34 from hm]
          rw [hrk]; exact ⟨hK_t1 2, by rw [hout, hm, hv_t1 _ (hr 2)]; exact h34⟩
        · have hrk : liftR5 k r eq15 a = some (2 + r 2) := by simp [liftR5, show a.val + 1 = 66 from hm]
          rw [hrk]; exact ⟨hK_t1 2, by rw [hout, hm, hv_t1 _ (hr 2)]; exact h66⟩
        · have hrk : liftR5 k r eq15 a = some (2 + r 2) := by simp [liftR5, show a.val + 1 = 98 from hm]
          rw [hrk]; exact ⟨hK_t1 2, by rw [hout, hm, hv_t1 _ (hr 2)]; exact h98⟩
        · have hrk : liftR5 k r eq15 a = some (2 + r 3) := by simp [liftR5, show a.val + 1 = 1 from hm]
          rw [hrk]; exact ⟨hK_t1 3, by rw [hout, hm, hv_t1 _ (hr 3)]; exact h1⟩
        · have hrk : liftR5 k r eq15 a = some (2 + r 3) := by simp [liftR5, show a.val + 1 = 33 from hm]
          rw [hrk]; exact ⟨hK_t1 3, by rw [hout, hm, hv_t1 _ (hr 3)]; exact h33⟩
        · have hrk : liftR5 k r eq15 a = some (2 + r 3) := by simp [liftR5, show a.val + 1 = 65 from hm]
          rw [hrk]; exact ⟨hK_t1 3, by rw [hout, hm, hv_t1 _ (hr 3)]; exact h65⟩
        · have hrk : liftR5 k r eq15 a = some (2 + r 3) := by simp [liftR5, show a.val + 1 = 97 from hm]
          rw [hrk]; exact ⟨hK_t1 3, by rw [hout, hm, hv_t1 _ (hr 3)]; exact h97⟩
        · have hrk : liftR5 k r eq15 a = some (2 + k + r 0) := by simp [liftR5, show a.val + 1 = 28 from hm]
          rw [hrk]; exact ⟨hK_t2 0, by rw [hout, hm, hv_t2 _ (hr 0)]; exact h28⟩
        · have hrk : liftR5 k r eq15 a = some (2 + k + r 0) := by simp [liftR5, show a.val + 1 = 92 from hm]
          rw [hrk]; exact ⟨hK_t2 0, by rw [hout, hm, hv_t2 _ (hr 0)]; exact h92⟩
        · have hrk : liftR5 k r eq15 a = some (2 + k + r 1) := by simp [liftR5, show a.val + 1 = 19 from hm]
          rw [hrk]; exact ⟨hK_t2 1, by rw [hout, hm, hv_t2 _ (hr 1)]; exact h19⟩
        · have hrk : liftR5 k r eq15 a = some (2 + k + r 1) := by simp [liftR5, show a.val + 1 = 83 from hm]
          rw [hrk]; exact ⟨hK_t2 1, by rw [hout, hm, hv_t2 _ (hr 1)]; exact h83⟩
        · have hrk : liftR5 k r eq15 a = some (2 + k + r 2) := by simp [liftR5, show a.val + 1 = 18 from hm]
          rw [hrk]; exact ⟨hK_t2 2, by rw [hout, hm, hv_t2 _ (hr 2)]; exact h18⟩
        · have hrk : liftR5 k r eq15 a = some (2 + k + r 2) := by simp [liftR5, show a.val + 1 = 82 from hm]
          rw [hrk]; exact ⟨hK_t2 2, by rw [hout, hm, hv_t2 _ (hr 2)]; exact h82⟩
        · have hrk : liftR5 k r eq15 a = some (2 + k + r 3) := by simp [liftR5, show a.val + 1 = 17 from hm]
          rw [hrk]; exact ⟨hK_t2 3, by rw [hout, hm, hv_t2 _ (hr 3)]; exact h17⟩
        · have hrk : liftR5 k r eq15 a = some (2 + k + r 3) := by simp [liftR5, show a.val + 1 = 81 from hm]
          rw [hrk]; exact ⟨hK_t2 3, by rw [hout, hm, hv_t2 _ (hr 3)]; exact h81⟩
        · have hrk : liftR5 k r eq15 a = some (2 + 2 * k + r 0) := by simp [liftR5, show a.val + 1 = 60 from hm]
          rw [hrk]; exact ⟨hK_t3 0, by rw [hout, hm, hv_t3 _ (hr 0)]; exact h60⟩
        · have hrk : liftR5 k r eq15 a = some (2 + 2 * k + r 1) := by simp [liftR5, show a.val + 1 = 51 from hm]
          rw [hrk]; exact ⟨hK_t3 1, by rw [hout, hm, hv_t3 _ (hr 1)]; exact h51⟩
        · have hrk : liftR5 k r eq15 a = some (2 + 2 * k + r 2) := by simp [liftR5, show a.val + 1 = 50 from hm]
          rw [hrk]; exact ⟨hK_t3 2, by rw [hout, hm, hv_t3 _ (hr 2)]; exact h50⟩
        · have hrk : liftR5 k r eq15 a = some (2 + 2 * k + r 3) := by simp [liftR5, show a.val + 1 = 49 from hm]
          rw [hrk]; exact ⟨hK_t3 3, by rw [hout, hm, hv_t3 _ (hr 3)]; exact h49⟩
        · have hrk : liftR5 k r eq15 a = some (if eq15 then 2 + 2 * k else 2 + 3 * k) := by
            simp [liftR5, show a.val + 1 = 15 from hm]
          rw [hrk]
          cases h : eq15 with
          | true =>
            simp only [h, ite_true] at heq15 ⊢
            refine ⟨by simp [K, h]; omega, ?_⟩
            rw [hout, hm]
            have hvt : v (2 + 2 * k) = (Alg).act (num (Alg) z 48) (u 0) := by
              simpa using hv_t3 0 hk
            rw [hvt, heq15.2]
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            refine ⟨by simp [K, h], ?_⟩
            rw [hout, hm]
            simp [v, show ¬ (2 + 3 * k = 1) by omega,
              show ¬ (2 + 3 * k < 2 + k) by omega, show ¬ (2 + 3 * k < 2 + 2 * k) by omega]
  · have hns : isR6Special m = false := Bool.eq_false_iff.mpr hspec
    have hchk := allRange_spec a7_dead4_of_not_special hm1 (by omega : m < 129)
    simp only [hns, Bool.false_or, beq_iff_eq] at hchk
    have hrk : liftR5 k r eq15 a = none := by
      unfold isR6Special at hns
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hns
      rcases hns with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩,
        h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩,
        h24⟩, h25⟩, h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩
      have ha0 : a ≠ 0 := by intro h; exact h24 (by simp [m, h])
      simp [liftR5, m, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
        h17, h18, h19, h20, h21, h22, h23, h25, h26, h27, h28, h29, h30, h31, ha0]
    rw [hrk]
    exact hdead4 hchk

/-! ### Stage-5 `canonicalAtlas5` Bridge and Complete 5-Signature Classification -/

private def isR5Sig5 (s : Signature 5) : Bool :=
  s.1 ⟨0, by omega⟩ && s.2 ⟨7, by omega⟩ ⟨3, by omega⟩

private def isR5aPat (s : Signature 5) : Bool :=
  isR5Sig5 s &&
  s.1 ⟨11, by omega⟩ && s.1 ⟨2, by omega⟩ && s.1 ⟨1, by omega⟩ && s.1 ⟨0, by omega⟩ &&
  !s.2 ⟨11, by omega⟩ ⟨2, by omega⟩ && !s.2 ⟨2, by omega⟩ ⟨11, by omega⟩ &&
  !s.2 ⟨11, by omega⟩ ⟨1, by omega⟩ && !s.2 ⟨1, by omega⟩ ⟨11, by omega⟩ &&
  !s.2 ⟨11, by omega⟩ ⟨0, by omega⟩ && !s.2 ⟨0, by omega⟩ ⟨11, by omega⟩

private def isR5bPat (s : Signature 5) : Bool :=
  isR5Sig5 s &&
  s.1 ⟨11, by omega⟩ && s.1 ⟨2, by omega⟩ && s.1 ⟨1, by omega⟩ && s.1 ⟨0, by omega⟩ &&
  s.2 ⟨11, by omega⟩ ⟨1, by omega⟩ &&
  !s.2 ⟨1, by omega⟩ ⟨0, by omega⟩ && !s.2 ⟨0, by omega⟩ ⟨1, by omega⟩ &&
  s.2 ⟨0, by omega⟩ ⟨2, by omega⟩

private def isR5cPat (s : Signature 5) : Bool :=
  isR5Sig5 s &&
  s.1 ⟨11, by omega⟩ && s.1 ⟨2, by omega⟩ && s.1 ⟨1, by omega⟩ && s.1 ⟨0, by omega⟩ &&
  !s.2 ⟨11, by omega⟩ ⟨1, by omega⟩ && !s.2 ⟨1, by omega⟩ ⟨11, by omega⟩ &&
  s.2 ⟨1, by omega⟩ ⟨0, by omega⟩ &&
  s.2 ⟨0, by omega⟩ ⟨2, by omega⟩

private def isR5dPat (s : Signature 5) : Bool :=
  isR5Sig5 s &&
  s.1 ⟨11, by omega⟩ && s.1 ⟨2, by omega⟩ && s.1 ⟨1, by omega⟩ && s.1 ⟨0, by omega⟩ &&
  s.2 ⟨11, by omega⟩ ⟨1, by omega⟩ &&
  s.2 ⟨1, by omega⟩ ⟨0, by omega⟩ &&
  s.2 ⟨0, by omega⟩ ⟨2, by omega⟩

private def isR5ePat (s : Signature 5) : Bool :=
  isR5Sig5 s &&
  s.1 ⟨11, by omega⟩ && s.1 ⟨2, by omega⟩ && s.1 ⟨1, by omega⟩ && s.1 ⟨0, by omega⟩ &&
  s.2 ⟨11, by omega⟩ ⟨2, by omega⟩ &&
  s.2 ⟨2, by omega⟩ ⟨1, by omega⟩ &&
  s.2 ⟨1, by omega⟩ ⟨0, by omega⟩

private def isR5AnyPat (s : Signature 5) : Bool :=
  !isR5Sig5 s || isR5aPat s || isR5bPat s || isR5cPat s || isR5dPat s || isR5ePat s

private theorem canonicalAtlas5_r5_exhaust_bool :
    ¬ ∃ s ∈ canonicalAtlas5, isR5AnyPat s = false := by
  decide

private theorem canonicalAtlas5_r5_exhaust :
    ∀ s ∈ canonicalAtlas5, isR5Sig5 s = true →
      isR5aPat s = true ∨ isR5bPat s = true ∨ isR5cPat s = true ∨
      isR5dPat s = true ∨ isR5ePat s = true := by
  intro s hs hr5
  have h : isR5AnyPat s = true := by
    cases hb : isR5AnyPat s with
    | true => rfl
    | false => exact (canonicalAtlas5_r5_exhaust_bool ⟨s, hs, hb⟩).elim
  unfold isR5AnyPat at h
  simp only [hr5, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
  rcases h with (((ha | hb) | hc) | hd) | he
  · exact Or.inl ha
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr (Or.inl hc))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr he)))

private theorem canonicalAtlas5_wit_a : ∃ s ∈ canonicalAtlas5, isR5aPat s = true := by decide
private theorem canonicalAtlas5_wit_b : ∃ s ∈ canonicalAtlas5, isR5bPat s = true := by decide
private theorem canonicalAtlas5_wit_c : ∃ s ∈ canonicalAtlas5, isR5cPat s = true := by decide
private theorem canonicalAtlas5_wit_d : ∃ s ∈ canonicalAtlas5, isR5dPat s = true := by decide
private theorem canonicalAtlas5_wit_e : ∃ s ∈ canonicalAtlas5, isR5ePat s = true := by decide

private theorem band_of_isR5Sig5 (z : Self ho) {x : Set.Iio o}
    (hs : isR5Sig5 (sig z 5 x) = true) :
    gamma (Alg) z 2 ≤ x ∧ x < sigma z := by
  simp only [isR5Sig5, Bool.and_eq_true] at hs
  have h1 : (Alg).act z x < gamma (Alg) z 5 := by
    have h := hs.1
    simp only [sig, output, decide_eq_true_eq] at h
    exact h
  have hhi : x < sigma z := (act_z_lt_gamma_five_iff z x).mp h1
  have h84 : (Alg).act (num (Alg) z 8) x < (Alg).act (num (Alg) z 4) x := by
    have h2 := hs.2
    simp only [sig, output, decide_eq_true_eq] at h2
    exact h2.1
  have hlo : gamma (Alg) z 2 ≤ x := by
    by_contra! hlt
    have h4x : (Alg).act (num (Alg) z 4) x = x :=
      (Alg).crit_fix (num (Alg) z 4) x ((crit_num_four z).symm ▸ hlt)
    have h8x : (Alg).act (num (Alg) z 8) x = x :=
      (Alg).crit_fix (num (Alg) z 8) x
        ((crit_num_eight z).symm ▸ hlt.trans (RealizeAbstractTables.strict (Alg) z (show 2 < 3 by decide)))
    rw [h4x, h8x] at h84
    exact lt_irrefl _ h84
  exact ⟨hlo, hhi⟩

private theorem isR5Sig5_of_band (z : Self ho) {x : Set.Iio o}
    (hlo : gamma (Alg) z 2 ≤ x) (hhi : x < sigma z) :
    isR5Sig5 (sig z 5 x) = true := by
  have hx3 : x < gamma (Alg) z 3 := hhi.trans (sigma_lt_gamma_three z)
  have h1 : (Alg).act z x < gamma (Alg) z 5 := (act_z_lt_gamma_five_iff z x).mpr hhi
  have h8x : (Alg).act (num (Alg) z 8) x = x :=
    (Alg).crit_fix (num (Alg) z 8) x ((crit_num_eight z).symm ▸ hx3)
  have h01 : x < (Alg).act (num (Alg) z 4) x :=
    hx3.trans_le (act_num_four_gamma_two z ▸ ((Alg).act_strictMono (num (Alg) z 4)).monotone hlo)
  have h4_lt5 : (Alg).act (num (Alg) z 4) x < gamma (Alg) z 5 :=
    ((act_num_four_gamma_three z ▸ (Alg).act_strictMono (num (Alg) z 4) hx3).trans
      (RealizeAbstractTables.strict (Alg) z (show 4 < 5 by decide)))
  have hx5 : x < gamma (Alg) z 5 := hx3.trans (RealizeAbstractTables.strict (Alg) z (show 3 < 5 by decide))
  simp only [isR5Sig5, Bool.and_eq_true, sig, output, decide_eq_true_eq]
  exact ⟨h1, by rw [h8x]; exact ⟨h01, hx5, h4_lt5⟩⟩

private theorem sig5_lt_of_true (z : Self ho) {x : Set.Iio o} {a b : Letters 5}
    (h : (sig z 5 x).2 a b = true) :
    output z 5 a x < output z 5 b x := by
  simp only [sig, decide_eq_true_eq] at h; exact h.1

private theorem sig5_eq_of_not_lt (z : Self ho) {x : Set.Iio o} {a b : Letters 5}
    (ha : (sig z 5 x).1 a = true) (hb : (sig z 5 x).1 b = true)
    (hab : (sig z 5 x).2 a b = false) (hba : (sig z 5 x).2 b a = false) :
    output z 5 a x = output z 5 b x := by
  simp only [sig, decide_eq_true_eq] at ha hb
  simp only [sig, decide_eq_false_iff_not] at hab hba
  rcases lt_trichotomy (output z 5 a x) (output z 5 b x) with h | h | h
  · exact (hab ⟨h, ha, hb⟩).elim
  · exact h
  · exact (hba ⟨h, hb, ha⟩).elim

private theorem hlt_three_of_12_lt_3 (z : Self ho) {x : Set.Iio o} (hhi : x < sigma z)
    (hlt123 : (Alg).act (num (Alg) z 12) x < (Alg).act (num (Alg) z 3) x) :
    x < (Alg).act (num (Alg) z 3) (adj (num (Alg) z 3) x) := by
  refine lt_of_le_of_ne (le_act_adj (num (Alg) z 3) x) ?_
  intro heq
  have hx3 : x < gamma (Alg) z 3 := hhi.trans (sigma_lt_gamma_three z)
  have ha_lt : adj (num (Alg) z 3) x < (Alg).act z ((Alg).crit z) := by
    by_contra! hge
    have h1 : gamma (Alg) z 3 ≤ (Alg).act (num (Alg) z 3) (adj (num (Alg) z 3) x) := by
      rw [← act_num_three_k1 z]
      exact ((Alg).act_strictMono (num (Alg) z 3)).monotone hge
    rw [← heq] at h1; exact hx3.not_ge h1
  have h12_eq := (r5a_base_eq_of_lt_k1 z ha_lt).1
  have h3_eq := (r5a_base_eq_of_lt_k1 z ha_lt).2.1
  rw [← heq] at h12_eq h3_eq
  rw [h12_eq, h3_eq] at hlt123
  exact lt_irrefl _ hlt123

private theorem heq_three_of_12_eq_3 (z : Self ho) {x : Set.Iio o} (hhi : x < sigma z)
    (heq123 : (Alg).act (num (Alg) z 12) x = (Alg).act (num (Alg) z 3) x) :
    x = (Alg).act (num (Alg) z 3) (adj (num (Alg) z 3) x) := by
  have hx3 : x < gamma (Alg) z 3 := hhi.trans (sigma_lt_gamma_three z)
  have h3lt7 : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 7 := by
    have h3lt5 : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 5 := by
      rw [← act_num_three_gamma_three z]; exact (Alg).act_strictMono (num (Alg) z 3) hx3
    exact h3lt5.trans (RealizeAbstractTables.strict (Alg) z (show 5 < 7 by decide))
  have h33 : (Alg).act ((Alg).app (num (Alg) z 3) (num (Alg) z 3)) x =
      (Alg).act (num (Alg) z 3) x := by
    have heq := act_app_eq_of_a7_lt_gamma_seven z (a := 3) (b := 3) (c := 12)
      (by omega) (by omega) (by omega) (by omega) (by decide) x (.inr (by rwa [heq123]))
    rw [heq, heq123]
  obtain ⟨w, hw⟩ := (self_app_eq_iff_mem_range (num (Alg) z 3) x).mp h33
  have hadj : adj (num (Alg) z 3) x = w := by
    apply le_antisymm
    · exact (adj_le_iff (num (Alg) z 3) x w).mpr hw.ge
    · by_contra! hlt
      have := ((Alg).act_strictMono (num (Alg) z 3) hlt).trans_eq hw
      exact (le_act_adj (num (Alg) z 3) x).not_gt this
  rw [hadj, hw]

private theorem sig_seven_of_R5a (z : Self ho) {x : Set.Iio o}
    (hlo : gamma (Alg) z 2 ≤ x) (hhi : x < sigma z) (hp : isR5aPat (sig z 5 x) = true) :
    sig z 7 x = sigOfRank 7 rk7_R5a := by
  have hge12 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 12) x :=
    (act_num_base_gamma_two z).1 ▸ ((Alg).act_strictMono (num (Alg) z 12)).monotone hlo
  simp only [isR5aPat, Bool.and_eq_true, Bool.not_eq_true'] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h12l⟩, h3l⟩, h2l⟩, h1l⟩, h12_3⟩, h3_12⟩, h12_2⟩, h2_12⟩, h12_1⟩, h1_12⟩
  have e12_3 : (Alg).act (num (Alg) z 12) x = (Alg).act (num (Alg) z 3) x :=
    sig5_eq_of_not_lt z h12l h3l h12_3 h3_12
  have e12_2 : (Alg).act (num (Alg) z 12) x = (Alg).act (num (Alg) z 2) x :=
    sig5_eq_of_not_lt z h12l h2l h12_2 h2_12
  have e12_1 : (Alg).act (num (Alg) z 12) x = (Alg).act (num (Alg) z 1) x :=
    sig5_eq_of_not_lt z h12l h1l h12_1 h1_12
  have h12lt5 : (Alg).act (num (Alg) z 12) x < gamma (Alg) z 5 := by
    simpa [sig, output] using h12l
  refine sig_seven_eq_liftR5 z hlo hhi 1 (by omega) ![0, 0, 0, 0]
    (fun i => by fin_cases i <;> decide) true (fun _ => (Alg).act (num (Alg) z 12) x)
    (fun i j hij hj => by omega) (fun _ _ => hge12) (fun _ _ => h12lt5)
    rfl e12_3.symm e12_2.symm e12_1.symm ?_
  simp only [ite_true]
  exact ⟨trivial, act_num_48_eq_fifteen_of_eq_three z hhi (heq_three_of_12_eq_3 z hhi e12_3)⟩

private theorem sig_seven_of_R5b (z : Self ho) {x : Set.Iio o}
    (hlo : gamma (Alg) z 2 ≤ x) (hhi : x < sigma z) (hp : isR5bPat (sig z 5 x) = true) :
    sig z 7 x = sigOfRank 7 rk7_R5b := by
  obtain ⟨hb12, hb3, hb2, _⟩ := act_num_base_gamma_two z
  have hge12 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 12) x :=
    hb12 ▸ ((Alg).act_strictMono (num (Alg) z 12)).monotone hlo
  have hge3 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 3) x :=
    hb3 ▸ ((Alg).act_strictMono (num (Alg) z 3)).monotone hlo
  have hge2 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 2) x :=
    hb2 ▸ ((Alg).act_strictMono (num (Alg) z 2)).monotone hlo
  simp only [isR5bPat, Bool.and_eq_true, Bool.not_eq_true'] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨_, h12l⟩, h3l⟩, h2l⟩, h1l⟩, h12_2⟩, h2_1⟩, h1_2⟩, h1_3⟩
  have lt12_2 : (Alg).act (num (Alg) z 12) x < (Alg).act (num (Alg) z 2) x := sig5_lt_of_true z h12_2
  have e2_1 : (Alg).act (num (Alg) z 2) x = (Alg).act (num (Alg) z 1) x :=
    sig5_eq_of_not_lt z h2l h1l h2_1 h1_2
  have lt1_3 : (Alg).act (num (Alg) z 1) x < (Alg).act (num (Alg) z 3) x := sig5_lt_of_true z h1_3
  have hlt3 := hlt_three_of_12_lt_3 z hhi (lt12_2.trans (e2_1.symm ▸ lt1_3))
  have h12lt5 : (Alg).act (num (Alg) z 12) x < gamma (Alg) z 5 := by simpa [sig, output] using h12l
  have h2lt5 : (Alg).act (num (Alg) z 2) x < gamma (Alg) z 5 := by simpa [sig, output] using h2l
  have h3lt5 : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 5 := by simpa [sig, output] using h3l
  let u : ℕ → Set.Iio o := fun i =>
    match i with | 0 => (Alg).act (num (Alg) z 12) x | 1 => (Alg).act (num (Alg) z 2) x | _ => (Alg).act (num (Alg) z 3) x
  refine sig_seven_eq_liftR5 z hlo hhi 3 (by omega) ![0, 2, 1, 1]
    (fun i => by fin_cases i <;> decide) false u ?_ ?_ ?_ rfl rfl rfl e2_1.symm ?_
  · intro i j hij hj
    have hi : i < 3 := by omega
    interval_cases i <;> interval_cases j <;> simp only [u]
    · exact lt12_2
    · exact lt12_2.trans (e2_1 ▸ lt1_3)
    · exact e2_1 ▸ lt1_3
  · intro i hi; interval_cases i <;> assumption
  · intro i hi; interval_cases i <;> assumption
  · simp only [Bool.false_eq_true, ite_false]; intro i hi; interval_cases i
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inl rfl) h12lt5
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inr (.inr (.inl rfl))) h2lt5
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inr (.inl rfl)) h3lt5

private theorem sig_seven_of_R5c (z : Self ho) {x : Set.Iio o}
    (hlo : gamma (Alg) z 2 ≤ x) (hhi : x < sigma z) (hp : isR5cPat (sig z 5 x) = true) :
    sig z 7 x = sigOfRank 7 rk7_R5c := by
  obtain ⟨hb12, hb3, _, hb1⟩ := act_num_base_gamma_two z
  have hge12 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 12) x :=
    hb12 ▸ ((Alg).act_strictMono (num (Alg) z 12)).monotone hlo
  have hge3 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 3) x :=
    hb3 ▸ ((Alg).act_strictMono (num (Alg) z 3)).monotone hlo
  have hge1 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 1) x :=
    hb1 ▸ ((Alg).act_strictMono (num (Alg) z 1)).monotone hlo
  simp only [isR5cPat, Bool.and_eq_true, Bool.not_eq_true'] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨_, h12l⟩, h3l⟩, h2l⟩, h1l⟩, h12_2⟩, h2_12⟩, h2_1⟩, h1_3⟩
  have e12_2 : (Alg).act (num (Alg) z 12) x = (Alg).act (num (Alg) z 2) x :=
    sig5_eq_of_not_lt z h12l h2l h12_2 h2_12
  have lt2_1 : (Alg).act (num (Alg) z 2) x < (Alg).act (num (Alg) z 1) x := sig5_lt_of_true z h2_1
  have lt1_3 : (Alg).act (num (Alg) z 1) x < (Alg).act (num (Alg) z 3) x := sig5_lt_of_true z h1_3
  have hlt3 := hlt_three_of_12_lt_3 z hhi (e12_2.symm ▸ lt2_1.trans lt1_3)
  have h12lt5 : (Alg).act (num (Alg) z 12) x < gamma (Alg) z 5 := by simpa [sig, output] using h12l
  have h1lt5 : (Alg).act (num (Alg) z 1) x < gamma (Alg) z 5 := by simpa [sig, output] using h1l
  have h3lt5 : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 5 := by simpa [sig, output] using h3l
  let u : ℕ → Set.Iio o := fun i =>
    match i with | 0 => (Alg).act (num (Alg) z 12) x | 1 => (Alg).act (num (Alg) z 1) x | _ => (Alg).act (num (Alg) z 3) x
  refine sig_seven_eq_liftR5 z hlo hhi 3 (by omega) ![0, 2, 0, 1]
    (fun i => by fin_cases i <;> decide) false u ?_ ?_ ?_ rfl rfl e12_2.symm rfl ?_
  · intro i j hij hj
    have hi : i < 3 := by omega
    interval_cases i <;> interval_cases j <;> simp only [u]
    · exact e12_2 ▸ lt2_1
    · exact (e12_2 ▸ lt2_1).trans lt1_3
    · exact lt1_3
  · intro i hi; interval_cases i <;> assumption
  · intro i hi; interval_cases i <;> assumption
  · simp only [Bool.false_eq_true, ite_false]; intro i hi; interval_cases i
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inl rfl) h12lt5
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inr (.inr (.inr rfl))) h1lt5
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inr (.inl rfl)) h3lt5

private theorem sig_seven_of_R5d (z : Self ho) {x : Set.Iio o}
    (hlo : gamma (Alg) z 2 ≤ x) (hhi : x < sigma z) (hp : isR5dPat (sig z 5 x) = true) :
    sig z 7 x = sigOfRank 7 rk7_R5d := by
  obtain ⟨hb12, hb3, hb2, hb1⟩ := act_num_base_gamma_two z
  have hge12 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 12) x :=
    hb12 ▸ ((Alg).act_strictMono (num (Alg) z 12)).monotone hlo
  have hge3 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 3) x :=
    hb3 ▸ ((Alg).act_strictMono (num (Alg) z 3)).monotone hlo
  have hge2 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 2) x :=
    hb2 ▸ ((Alg).act_strictMono (num (Alg) z 2)).monotone hlo
  have hge1 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 1) x :=
    hb1 ▸ ((Alg).act_strictMono (num (Alg) z 1)).monotone hlo
  simp only [isR5dPat, Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨_, h12l⟩, h3l⟩, h2l⟩, h1l⟩, h12_2⟩, h2_1⟩, h1_3⟩
  have lt12_2 : (Alg).act (num (Alg) z 12) x < (Alg).act (num (Alg) z 2) x := sig5_lt_of_true z h12_2
  have lt2_1 : (Alg).act (num (Alg) z 2) x < (Alg).act (num (Alg) z 1) x := sig5_lt_of_true z h2_1
  have lt1_3 : (Alg).act (num (Alg) z 1) x < (Alg).act (num (Alg) z 3) x := sig5_lt_of_true z h1_3
  have hlt3 := hlt_three_of_12_lt_3 z hhi (lt12_2.trans (lt2_1.trans lt1_3))
  have h12lt5 : (Alg).act (num (Alg) z 12) x < gamma (Alg) z 5 := by simpa [sig, output] using h12l
  have h2lt5 : (Alg).act (num (Alg) z 2) x < gamma (Alg) z 5 := by simpa [sig, output] using h2l
  have h1lt5 : (Alg).act (num (Alg) z 1) x < gamma (Alg) z 5 := by simpa [sig, output] using h1l
  have h3lt5 : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 5 := by simpa [sig, output] using h3l
  let u : ℕ → Set.Iio o := fun i =>
    match i with
    | 0 => (Alg).act (num (Alg) z 12) x
    | 1 => (Alg).act (num (Alg) z 2) x
    | 2 => (Alg).act (num (Alg) z 1) x
    | _ => (Alg).act (num (Alg) z 3) x
  refine sig_seven_eq_liftR5 z hlo hhi 4 (by omega) ![0, 3, 1, 2]
    (fun i => by fin_cases i <;> decide) false u ?_ ?_ ?_ rfl rfl rfl rfl ?_
  · intro i j hij hj
    have hi : i < 4 := by omega
    interval_cases i <;> interval_cases j <;> simp only [u]
    · exact lt12_2
    · exact lt12_2.trans lt2_1
    · exact lt12_2.trans (lt2_1.trans lt1_3)
    · exact lt2_1
    · exact lt2_1.trans lt1_3
    · exact lt1_3
  · intro i hi; interval_cases i <;> assumption
  · intro i hi; interval_cases i <;> assumption
  · simp only [Bool.false_eq_true, ite_false]; intro i hi; interval_cases i
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inl rfl) h12lt5
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inr (.inr (.inl rfl))) h2lt5
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inr (.inr (.inr rfl))) h1lt5
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inr (.inl rfl)) h3lt5

private theorem sig_seven_of_R5e (z : Self ho) {x : Set.Iio o}
    (hlo : gamma (Alg) z 2 ≤ x) (hhi : x < sigma z) (hp : isR5ePat (sig z 5 x) = true) :
    sig z 7 x = sigOfRank 7 rk7_R5e := by
  obtain ⟨hb12, hb3, hb2, hb1⟩ := act_num_base_gamma_two z
  have hge12 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 12) x :=
    hb12 ▸ ((Alg).act_strictMono (num (Alg) z 12)).monotone hlo
  have hge3 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 3) x :=
    hb3 ▸ ((Alg).act_strictMono (num (Alg) z 3)).monotone hlo
  have hge2 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 2) x :=
    hb2 ▸ ((Alg).act_strictMono (num (Alg) z 2)).monotone hlo
  have hge1 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 1) x :=
    hb1 ▸ ((Alg).act_strictMono (num (Alg) z 1)).monotone hlo
  simp only [isR5ePat, Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨_, h12l⟩, h3l⟩, h2l⟩, h1l⟩, h12_3⟩, h3_2⟩, h2_1⟩
  have lt12_3 : (Alg).act (num (Alg) z 12) x < (Alg).act (num (Alg) z 3) x := sig5_lt_of_true z h12_3
  have lt3_2 : (Alg).act (num (Alg) z 3) x < (Alg).act (num (Alg) z 2) x := sig5_lt_of_true z h3_2
  have lt2_1 : (Alg).act (num (Alg) z 2) x < (Alg).act (num (Alg) z 1) x := sig5_lt_of_true z h2_1
  have hlt3 := hlt_three_of_12_lt_3 z hhi lt12_3
  have h12lt5 : (Alg).act (num (Alg) z 12) x < gamma (Alg) z 5 := by simpa [sig, output] using h12l
  have h3lt5 : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 5 := by simpa [sig, output] using h3l
  have h2lt5 : (Alg).act (num (Alg) z 2) x < gamma (Alg) z 5 := by simpa [sig, output] using h2l
  have h1lt5 : (Alg).act (num (Alg) z 1) x < gamma (Alg) z 5 := by simpa [sig, output] using h1l
  let u : ℕ → Set.Iio o := fun i =>
    match i with
    | 0 => (Alg).act (num (Alg) z 12) x
    | 1 => (Alg).act (num (Alg) z 3) x
    | 2 => (Alg).act (num (Alg) z 2) x
    | _ => (Alg).act (num (Alg) z 1) x
  refine sig_seven_eq_liftR5 z hlo hhi 4 (by omega) ![0, 1, 2, 3]
    (fun i => by fin_cases i <;> decide) false u ?_ ?_ ?_ rfl rfl rfl rfl ?_
  · intro i j hij hj
    have hi : i < 4 := by omega
    interval_cases i <;> interval_cases j <;> simp only [u]
    · exact lt12_3
    · exact lt12_3.trans lt3_2
    · exact lt12_3.trans (lt3_2.trans lt2_1)
    · exact lt3_2
    · exact lt3_2.trans lt2_1
    · exact lt2_1
  · intro i hi; interval_cases i <;> assumption
  · intro i hi; interval_cases i <;> assumption
  · simp only [Bool.false_eq_true, ite_false]; intro i hi; interval_cases i
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inl rfl) h12lt5
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inr (.inl rfl)) h3lt5
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inr (.inr (.inl rfl))) h2lt5
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inr (.inr (.inr rfl))) h1lt5

private theorem sig_seven_of_pat (z : Self ho) {x : Set.Iio o}
    (hlo : gamma (Alg) z 2 ≤ x) (hhi : x < sigma z) :
    (isR5aPat (sig z 5 x) = true → sig z 7 x = sigOfRank 7 rk7_R5a) ∧
    (isR5bPat (sig z 5 x) = true → sig z 7 x = sigOfRank 7 rk7_R5b) ∧
    (isR5cPat (sig z 5 x) = true → sig z 7 x = sigOfRank 7 rk7_R5c) ∧
    (isR5dPat (sig z 5 x) = true → sig z 7 x = sigOfRank 7 rk7_R5d) ∧
    (isR5ePat (sig z 5 x) = true → sig z 7 x = sigOfRank 7 rk7_R5e) :=
  ⟨sig_seven_of_R5a z hlo hhi, sig_seven_of_R5b z hlo hhi, sig_seven_of_R5c z hlo hhi,
   sig_seven_of_R5d z hlo hhi, sig_seven_of_R5e z hlo hhi⟩

/-- The stage-`n` signature atlas restricted to the `[γ 2, sigma z)` (`R5a..R5e`) band. -/
def R5BandAtlas {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) (n : ℕ) :
    Set (Signature n) :=
  {s | ∃ x : Set.Iio o, gamma (universeAlgebra ho) z 2 ≤ x ∧ x < sigma z ∧ sig z n x = s}

/-- **Exact Stage-7 `[γ 2, σ)` Band Classification**:
    `R5BandAtlas z 7` is unconditionally the 5-element canonical set `canonicalR5Atlas7`. -/
theorem r5BandAtlas_seven_eq_canonical (z : Self ho) :
    R5BandAtlas z 7 = (canonicalR5Atlas7 : Set (Signature 7)) := by
  ext s
  simp only [R5BandAtlas, Set.mem_setOf_eq, canonicalR5Atlas7, Finset.coe_insert,
    Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hlo, hhi, rfl⟩
    have hmem5 : sig z 5 x ∈ canonicalAtlas5 := by
      have h5 : sig z 5 x ∈ GeminiRecoverUnrelatedMovers2.Atlas z 5 := ⟨x, rfl⟩
      rw [GeminiRecoverUnrelatedMovers2.atlas_eq_canonical5 z] at h5
      exact h5
    have hcases := canonicalAtlas5_r5_exhaust (sig z 5 x) hmem5 (isR5Sig5_of_band z hlo hhi)
    obtain ⟨ha, hb, hc, hd, he⟩ := sig_seven_of_pat z hlo hhi
    rcases hcases with h | h | h | h | h
    · exact Or.inl (ha h)
    · exact Or.inr (Or.inl (hb h))
    · exact Or.inr (Or.inr (Or.inl (hc h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hd h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (he h))))
  · obtain ⟨sa, hsa, hpa⟩ := canonicalAtlas5_wit_a
    obtain ⟨sb, hsb, hpb⟩ := canonicalAtlas5_wit_b
    obtain ⟨sc, hsc, hpc⟩ := canonicalAtlas5_wit_c
    obtain ⟨sd, hsd, hpd⟩ := canonicalAtlas5_wit_d
    obtain ⟨se, hse, hpe⟩ := canonicalAtlas5_wit_e
    have extract : ∀ s5 ∈ canonicalAtlas5, isR5Sig5 s5 = true →
        ∃ x : Set.Iio o, gamma (Alg) z 2 ≤ x ∧ x < sigma z ∧ sig z 5 x = s5 := by
      intro s5 hs5 hr5
      have hmem : s5 ∈ GeminiRecoverUnrelatedMovers2.Atlas z 5 := by
        rw [GeminiRecoverUnrelatedMovers2.atlas_eq_canonical5 z]; exact hs5
      obtain ⟨x, hx⟩ := hmem
      obtain ⟨hlo, hhi⟩ := band_of_isR5Sig5 z (hx.symm ▸ hr5)
      exact ⟨x, hlo, hhi, hx⟩
    rintro (rfl | rfl | rfl | rfl | rfl)
    · have hr5 : isR5Sig5 sa = true := by simp only [isR5aPat, Bool.and_eq_true] at hpa; exact hpa.1.1.1.1.1.1.1.1.1.1
      obtain ⟨x, hlo, hhi, hx⟩ := extract sa hsa hr5
      exact ⟨x, hlo, hhi, (sig_seven_of_pat z hlo hhi).1 (hx.symm ▸ hpa)⟩
    · have hr5 : isR5Sig5 sb = true := by simp only [isR5bPat, Bool.and_eq_true] at hpb; exact hpb.1.1.1.1.1.1.1.1
      obtain ⟨x, hlo, hhi, hx⟩ := extract sb hsb hr5
      exact ⟨x, hlo, hhi, (sig_seven_of_pat z hlo hhi).2.1 (hx.symm ▸ hpb)⟩
    · have hr5 : isR5Sig5 sc = true := by simp only [isR5cPat, Bool.and_eq_true] at hpc; exact hpc.1.1.1.1.1.1.1.1
      obtain ⟨x, hlo, hhi, hx⟩ := extract sc hsc hr5
      exact ⟨x, hlo, hhi, (sig_seven_of_pat z hlo hhi).2.2.1 (hx.symm ▸ hpc)⟩
    · have hr5 : isR5Sig5 sd = true := by simp only [isR5dPat, Bool.and_eq_true] at hpd; exact hpd.1.1.1.1.1.1.1
      obtain ⟨x, hlo, hhi, hx⟩ := extract sd hsd hr5
      exact ⟨x, hlo, hhi, (sig_seven_of_pat z hlo hhi).2.2.2.1 (hx.symm ▸ hpd)⟩
    · have hr5 : isR5Sig5 se = true := by simp only [isR5ePat, Bool.and_eq_true] at hpe; exact hpe.1.1.1.1.1.1.1
      obtain ⟨x, hlo, hhi, hx⟩ := extract se hse hr5
      exact ⟨x, hlo, hhi, (sig_seven_of_pat z hlo hhi).2.2.2.2 (hx.symm ▸ hpe)⟩

/-- **Unconditional Cross-Rank Stage-7 `[γ 2, σ)` Band Atlas Invariance**:
    for any two limit ordinals `o, o'` (across arbitrary universes `u, v`) and any two strong
    movers `z : Self ho`, `z' : Self ho'`, `R5BandAtlas z 7 = R5BandAtlas z' 7`. -/
theorem r5BandAtlas_seven_eq {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    R5BandAtlas z 7 = R5BandAtlas z' 7 := by
  rw [r5BandAtlas_seven_eq_canonical z, r5BandAtlas_seven_eq_canonical z']

/-- **No Stage-7 Separating Point in `[γ 2, σ)`**:
    if `sig z 7 x ∉ Atlas z' 7`, then `x` cannot lie in `[γ 2, sigma z)`. -/
theorem not_separating_in_R5_stage_seven {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {x : Set.Iio o}
    (hx : sig z 7 x ∉ Atlas z' 7) :
    ¬ (gamma (universeAlgebra ho) z 2 ≤ x ∧ x < sigma z) := by
  rintro ⟨hlo, hhi⟩
  have hmem : sig z 7 x ∈ R5BandAtlas z 7 := ⟨x, hlo, hhi, rfl⟩
  rw [r5BandAtlas_seven_eq z z'] at hmem
  obtain ⟨y, _, _, hy⟩ := hmem
  exact hx ⟨y, hy⟩

end R5BandSeven

#print axioms canonicalR5Atlas7_card
#print axioms r5BandAtlas_seven_eq_canonical
#print axioms r5BandAtlas_seven_eq
#print axioms not_separating_in_R5_stage_seven

end LogicUnity.CrossRepo.GeminiRecoverR5BandSeven
