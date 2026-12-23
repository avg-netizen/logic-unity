import LogicUnity.CrossRepo.RoadCrossRootMainMeasExpClo

/-!
# Taking one power out of all exponents

The points of the iterates of (order, addition) are sums of points κ·ω^δ, κ a seed or 1, δ < ω^ω a sum of powers ω^k. `collapse D`: finitely many
points can be moved down so that the power ω^D disappears from the exponents: ω^D goes to ω^(D-1)·N for a large number N, and ω^k goes to ω^(k-1) for
k > D. Order, sums, "closed", "= 1" and "indecomposable" stay, and x·ω^(ω^j) = y becomes x'·ω^(ω^(cl D j)) = y' for all j ≠ D, true or false.
-/

namespace LogicUnity.CrossRepo.MainMeasFin
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val norm norm_of_dec norm_dec norm_cons val_norm val_inj val_lt W_principal W_strict Nm nf nf_idem nlt dec_cons)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-! ### Lists of powers -/

/-- The new place of the power j. -/
def cl (D j : ℕ) : ℕ := if j < D then j else j - 1

/-- The powers that replace the power d. -/
def dg (D N d : ℕ) : List ℕ := if d = D then List.replicate N (D-1) else [cl D d]

/-- The new exponent. -/
def co (D N : ℕ) (l : List ℕ) : List ℕ := l.flatMap (dg D N)

theorem co_cons (D N a : ℕ) (l : List ℕ) : co D N (a :: l) = dg D N a ++ co D N l := List.flatMap_cons

abbrev Dc (l : List ℕ) : Prop := l.Pairwise (· ≥ ·)

theorem dg_lt {D N a b : ℕ} (hD : 1 ≤ D) (hb : b ≠ D) (l : a < b) : ∀ k ∈ dg D N a, k < cl D b := by
  intro k hk
  unfold dg at hk
  unfold cl at hk ⊢
  split_ifs at hk ⊢ <;> first
    | (rw [List.eq_of_mem_replicate hk]; omega)
    | (rw [List.mem_singleton.mp hk]; omega)

theorem co_lt {D N b : ℕ} (hD : 1 ≤ D) (hb : b ≠ D) {l : List ℕ} (H : ∀ a ∈ l, a < b) : val.{u} (co D N l) < W (cl D b) := by
  refine val_lt fun k hk => ?_
  obtain ⟨a, ha, hk⟩ := List.mem_flatMap.mp hk
  exact dg_lt hD hb (H a ha) k hk

theorem dc_co {D N : ℕ} (hD : 1 ≤ D) : ∀ {l : List ℕ}, Dc l → Dc (co D N l)
  | [], _ => List.Pairwise.nil
  | a :: l, d => by
    have d := List.pairwise_cons.mp d
    rw [co_cons]
    refine List.pairwise_append.mpr ⟨?_, dc_co hD d.2, fun x hx y hy => ?_⟩
    · unfold dg; split
      · exact List.pairwise_replicate.mpr (.inr le_rfl)
      · exact List.pairwise_singleton _ _
    · obtain ⟨b, hb, hy⟩ := List.mem_flatMap.mp hy
      have := d.1 b hb
      unfold dg cl at hx hy
      split_ifs at hx hy <;> simp only [List.mem_replicate, List.mem_singleton] at hx hy <;> omega

theorem val_rep (N k : ℕ) : val.{u} (List.replicate N k) = W k * N := by
  induction N with
  | zero => simp [val]
  | succ N ih => rw [List.replicate_succ, val, ih, Nat.add_comm N 1, Nat.cast_add, Nat.cast_one, mul_add, mul_one]

/-- A list with fewer than m + 1 powers k as its largest ones lies below ω^k·(m+1). -/
theorem val_count {k : ℕ} : ∀ {l : List ℕ} (m : ℕ), Dc l → (∀ a ∈ l, a ≤ k) → l.count k ≤ m → val.{u} l < W k * ((m + 1 : ℕ) : Ordinal.{u})
  | [], m, _, _, _ => mul_pos (W_pos k) (by exact_mod_cast Nat.succ_pos m)
  | a :: l, m, d, H, c => by
    by_cases e : a = k
    · subst e
      rw [List.count_cons_self] at c
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have := val_count (l := l) m (List.pairwise_cons.mp d).2 (fun b hb => H b (List.mem_cons_of_mem _ hb)) (by omega)
      rw [val, Nat.add_comm (m+1) 1, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      exact (add_lt_add_iff_left _).mpr this
    · have ak : a < k := lt_of_le_of_ne (H a List.mem_cons_self) e
      refine lt_of_lt_of_le (val_lt fun b hb => ?_) (le_mul_of_one_le_right' (by exact_mod_cast Nat.succ_pos m) : W k ≤ _)
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ak
      · exact ((List.pairwise_cons.mp d).1 b hb).trans_lt ak

theorem co_low {D N : ℕ} : ∀ {l : List ℕ}, (∀ a ∈ l, a < D) → co D N l = l
  | [], _ => rfl
  | a :: l, H => by
    have ha := H a List.mem_cons_self
    rw [co_cons, co_low fun b hb => H b (List.mem_cons_of_mem _ hb), dg, if_neg (by omega), cl, if_pos ha]; rfl

/-- **The order of the exponents stays.** -/
theorem co_mono {D N : ℕ} (hD : 1 ≤ D) (hN : 1 ≤ N) : ∀ {l l' : List ℕ}, Dc l → Dc l' → l.count (D-1) < N → val.{u} l < val l' →
    val.{u} (co D N l) < val (co D N l')
  | l, [], _, _, _, h => absurd h (by simp [val])
  | [], b :: l', _, _, _, _ => by
    rw [co_cons, val_append]
    refine lt_of_lt_of_le ?_ le_self_add
    unfold dg; split
    · rw [val_rep]; exact mul_pos (W_pos _) (by exact_mod_cast hN)
    · simpa [val, co] using W_pos _
  | a :: l, b :: l', d, d', c, h => by
    have d1 := List.pairwise_cons.mp d
    have d2 := List.pairwise_cons.mp d'
    rcases lt_trichotomy a b with k | rfl | k
    · have all : ∀ x ∈ a :: l, x < b := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact k
        · exact (d1.1 x hx).trans_lt k
      rw [co_cons D N b, val_append]
      refine lt_of_lt_of_le ?_ le_self_add
      by_cases e : b = D
      · subst e
        rw [co_low all, dg, if_pos rfl, val_rep]
        obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
        exact val_count m d (fun x hx => by have := all x hx; omega) (by omega)
      · rw [dg, if_neg e]
        simpa [val] using co_lt (N := N) hD e all
    · rw [co_cons, co_cons, val_append, val_append]
      rw [val, val, add_lt_add_iff_left] at h
      refine (add_lt_add_iff_left _).mpr (co_mono hD hN d1.2 d2.2 (lt_of_le_of_lt ?_ c) h)
      exact List.Sublist.count_le _ (List.sublist_cons_self a l)
    · refine absurd h (lt_asymm (lt_of_lt_of_le (val_lt fun x hx => ?_) (le_self_add : W a ≤ _)))
      rcases List.mem_cons.mp hx with rfl | hx
      · exact k
      · exact (d2.1 x hx).trans_lt k

/-- The new exponent is not larger. -/
theorem co_le {D N : ℕ} (hD : 1 ≤ D) : ∀ l : List ℕ, val.{u} (co D N l) ≤ val l
  | [] => le_rfl
  | a :: l => by
    rw [co_cons, val_append, val]
    refine add_le_add ?_ (co_le hD l)
    unfold dg cl
    split_ifs with h h'
    · refine (val_lt fun x hx => ?_).le
      rw [List.eq_of_mem_replicate hx]; omega
    · simp [val]
    · simpa [val] using W_le (by omega)

/-- **Adding ω^j to the exponent**, j ≠ D, goes over to adding ω^(cl D j). -/
theorem co_mj {D N j : ℕ} (hD : 1 ≤ D) (hj : j ≠ D) : ∀ {l : List ℕ}, Dc l → val.{u} (co D N l) + W (cl D j) = val (co D N (norm (l ++ [j])))
  | [], _ => by
    have : MainMeasCalc.norm (([] : List ℕ) ++ [j]) = [j] := norm_of_dec (List.pairwise_singleton _ _)
    rw [this, co_cons, dg, if_neg hj]
    simp [co, val]
  | a :: l, d => by
    have d1 := List.pairwise_cons.mp d
    by_cases h : j ≤ a
    · have hd : (norm (l ++ [j])).head?.getD 0 ≤ a := by
        cases e : norm (l ++ [j]) with
        | nil => simp
        | cons c t =>
          have ub : val.{0} (l ++ [j]) < W (a+1) := val_lt fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact Nat.lt_succ_of_le (d1.1 x hx)
            · rw [List.mem_singleton.mp hx]; omega
          rw [← val_norm, e, val] at ub
          have : W.{0} c < W (a+1) := le_self_add.trans_lt ub
          simp only [List.head?_cons, Option.getD_some]
          by_contra c'
          exact absurd this (not_lt.mpr (W_le (by omega)))
      have e : norm (a :: l ++ [j]) = a :: norm (l ++ [j]) := by
        rw [List.cons_append, norm_cons, MainMeasCalc.put, if_neg (not_lt.mpr hd)]
      rw [e, co_cons, co_cons, val_append, val_append, add_assoc, co_mj hD hj d1.2]
    · have all : ∀ x ∈ a :: l, x < j := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · have := d1.1 x hx; omega
      have e : norm (a :: l ++ [j]) = [j] := by
        refine val_inj.{0} (norm_dec _) (List.pairwise_singleton _ _) ?_
        rw [val_norm, val_append]
        simp only [val, add_zero]
        exact (W_principal j).add_eq_right_of_le (val_lt all) le_rfl
      rw [e, co_cons D N j, dg, if_neg hj]
      simp only [co, List.flatMap_nil, List.append_nil, val, add_zero]
      exact (W_principal _).add_eq_right_of_le (co_lt (N := N) hD hj all) le_rfl

theorem cl_inj {D i j : ℕ} (hi : i ≠ D) (hj : j ≠ D) (e : cl D i = cl D j) : i = j := by
  unfold cl at e; split_ifs at e <;> omega

theorem cl_surj (D k : ℕ) : ∃ j, j ≠ D ∧ cl D j = k := by
  by_cases h : k < D
  · exact ⟨k, by omega, if_pos h⟩
  · exact ⟨k+1, by omega, by unfold cl; rw [if_neg (by omega)]; rfl⟩

/-! ### Points -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] {n : ℕ}

/-- The new term. -/
def ct (D N : ℕ) (t : Nm I) : Nm I := (t.1, co D N t.2)

theorem ct_nlt {D N : ℕ} (hD : 1 ≤ D) (hN : 1 ≤ N) {t t' : Nm I} (n : nf t = t) (n' : nf t' = t') (c : t.2.count (D-1) < N) (l : nlt t t' = true) :
    nlt (ct D N t) (ct D N t') = true := by
  have d : Dc t.2 := (congrArg Prod.snd n : norm t.2 = t.2) ▸ norm_dec _
  have d' : Dc t'.2 := (congrArg Prod.snd n' : norm t'.2 = t'.2) ▸ norm_dec _
  rw [MainMeasExp.nlt_iff] at l ⊢
  obtain ⟨_ | i, l1⟩ := t <;> obtain ⟨_ | i', l2⟩ := t'
  · exact co_mono hD hN d d' c l
  · trivial
  · exact l
  · exact l.imp id fun ⟨e, l⟩ => ⟨e, co_mono hD hN d d' c l⟩

theorem ct_nf {D N : ℕ} (hD : 1 ≤ D) {t : Nm I} (n : nf t = t) : nf (ct D N t) = ct D N t := by
  have d : Dc t.2 := (congrArg Prod.snd n : norm t.2 = t.2) ▸ norm_dec _
  exact Prod.ext rfl (norm_of_dec (dc_co hD d))

theorem co_nil {D N : ℕ} (hN : 1 ≤ N) (l : List ℕ) : co D N l = [] ↔ l = [] := by
  cases l with
  | nil => exact iff_of_true rfl rfl
  | cons a l =>
    refine iff_of_false (fun e => ?_) (by simp)
    rw [co_cons, List.append_eq_nil_iff] at e
    have e := e.1
    unfold dg at e
    split_ifs at e
    simp at e; omega

theorem ct_mj {D N j : ℕ} (hD : 1 ≤ D) (hN : 1 ≤ N) (hj : j ≠ D) {t t' : Nm I} (n : nf t = t) (n' : nf t' = t') (c : t.2.count (D-1) + 1 < N)
    (c' : t'.2.count (D-1) < N) : t' = mj j t ↔ ct D N t' = mj (cl D j) (ct D N t) := by
  have d : Dc t.2 := (congrArg Prod.snd n : norm t.2 = t.2) ▸ norm_dec _
  have d' : Dc t'.2 := (congrArg Prod.snd n' : norm t'.2 = t'.2) ▸ norm_dec _
  rw [mj_iff n', mj_iff (ct_nf hD n')]
  refine and_congr Iff.rfl ?_
  have e1 : val.{0} t.2 + W j = val (norm (t.2 ++ [j])) := by rw [val_norm, val_append, val, val, add_zero]
  have e2 : val.{0} (co D N t.2) + W (cl D j) = val (co D N (norm (t.2 ++ [j]))) := co_mj hD hj d
  have cn : (norm (t.2 ++ [j])).count (D-1) < N := by
    have : ∀ l : List ℕ, (norm l).count (D-1) ≤ l.count (D-1) := by
      intro l
      induction l with
      | nil => exact le_rfl
      | cons a l ih =>
        rw [norm_cons, MainMeasCalc.put]
        split
        · exact ih.trans (List.Sublist.count_le _ (List.sublist_cons_self a l))
        · rw [List.count_cons, List.count_cons]; omega
    have := this (t.2 ++ [j])
    rw [List.count_append] at this
    have : ([j] : List ℕ).count (D-1) ≤ 1 := List.count_le_length
    omega
  change _ ↔ val.{0} (co D N t.2) + W (cl D j) = val (co D N t'.2)
  rw [e1, e2]
  constructor
  · intro e; rw [val_inj (norm_dec _) d' e]
  · intro e
    refine le_antisymm (not_lt.mp fun l => ?_) (not_lt.mp fun l => ?_)
    · exact absurd e (co_mono hD hN d' (norm_dec _) c' l).ne'
    · exact absurd e (co_mono hD hN (norm_dec _) d' cn l).ne

theorem pt_ct_le {D N : ℕ} (hD : 1 ≤ D) (t : Nm I) : pt r h [ct D N t] ≤ pt r h [t] := by
  obtain ⟨s, g⟩ := fine_nonempty r h (supp [t])
  have o := over_supp [t] List.mem_cons_self
  refine not_lt.mp fun c => ?_
  rw [one_lt r h g o (show Over _ (ct D N t) from o)] at c
  refine absurd c (not_lt.mpr ?_)
  obtain ⟨i, l⟩ := t
  change ex s (i, co D N l) ≤ ex s (i, l)
  rw [ex_append (s := s) i l, ex_append (s := s) i (co D N l)]
  exact (add_le_add_iff_left _).mpr (co_le hD l)

/-- **One power is taken out.** -/
theorem collapse {D : ℕ} (hD : 1 ≤ D) (x : Fin n → (plus r h).Iter I) : ∃ y : Fin n → (plus r h).Iter I, (∀ a, y a ≤ x a) ∧
    Alk r h r h (fun _ => False) x y ∧ ∀ j, j ≠ D → ∀ a b, imul r h j (x a) = x b ↔ imul r h (cl D j) (y a) = y b := by
  obtain ⟨T, t, rfl⟩ := exists_table r h x
  let N := (T.map fun q => q.1.2.count (D-1)).foldr max 0 + 2
  have cN {q} (hq : q ∈ T) : q.1.2.count (D-1) + 1 < N := by
    have := le_foldr_max (List.mem_map_of_mem (f := fun q : Nm I × (Fin n → ℕ) => q.1.2.count (D-1)) hq)
    omega
  have hN : 1 ≤ N := by omega
  let T' := T.map fun q => (ct D N q.1, q.2)
  obtain ⟨t', al⟩ := same_map r h r h (S := fun _ => False) t (List.Sublist.refl T) (fun _ => rfl) (fun _ => rfl) (ct D N) id (fun v => alike_refl _)
    (fun q hq => ct_nf hD (t.1 q hq)) (fun q _ => by unfold kind ct; simp only [co_nil hN])
    (fun q hq q' hq' l => ct_nlt hD hN (t.1 q hq) (t.1 q' hq') (by have := cN hq; omega) l) (fun _ _ _ _ _ f => f.elim)
  have al : Alk r h r h (fun _ => False) (ptT r h T) (ptT r h T') := al
  have t' : Tab T' := t'
  have nm (a) : nmT T' a = (nmT T a).map (ct D N) := by
    simp only [nmT, T', List.flatMap_map, List.map_flatMap, List.map_replicate]
  have run1 (a) : run (.inr (.inr a)) 0 T' = 1 ↔ run (.inr (.inr a)) 0 T = 1 := by
    rw [← tab_ind r h t', ← tab_ind r h t]; exact (al (.ind a) trivial).symm
  have run0 (a) : run (.inr (.inr a)) 0 T' = 0 ↔ run (.inr (.inr a)) 0 T = 0 := by
    rw [← tab_zero r h t', ← tab_zero r h t]
    have := al (.base (.sum a a a)) trivial
    have z (p : (plus r h).Iter I) : iadd r h p p = p ↔ p = pt r h [] := by
      constructor
      · intro e
        by_contra ne
        obtain ⟨L, rfl⟩ := all_named r h p
        rw [iadd_pt] at e
        obtain ⟨s, g, e⟩ := sample_eq r h _ _ (supp L) e
        rw [ev_append] at e
        have z : ev s L = 0 := add_left_cancel (e.trans (add_zero _).symm)
        refine ne (le_antisymm (not_lt.mp fun c => ?_) (MainMeasExp.zero_le r h _))
        rw [lt_at r h g (fun t ht => absurd ht List.not_mem_nil) (fun t ht => over_supp L ht), z] at c
        exact lt_irrefl _ c
      · rintro rfl; rw [iadd_pt]; rfl
    exact ((z _).symm.trans this.symm).trans (z _)
  refine ⟨ptT r h T', fun a => ?_, al, fun j hj a b => ?_⟩
  · have := isum_mono r h (w := nmT T a) (p := fun t => pt r h [ct D N t]) (q := fun t => pt r h [t]) fun t _ => pt_ct_le r h hD t
    rw [isum_pt] at this
    have e : isum r h ((nmT T a).map fun t => pt r h [ct D N t]) = ptT r h T' a := by
      rw [ptT, nm, ← isum_pt, List.map_map]; rfl
    rw [e] at this; exact this
  · rw [tab_mul r h t, tab_mul r h t', run0, run1]
    have hd' : hd T' a = (hd T a).map fun q => (ct D N q.1, q.2) := by
      rw [hd, List.find?_map, hd]; rfl
    refine or_congr (and_congr_left fun _ => by rw [hd']; simp) ?_
    rw [hd']
    constructor
    · rintro ⟨q, e, h1, H⟩
      have hq : q ∈ T := (hd_some e).1
      refine ⟨_, by rw [e]; rfl, h1, fun y hy h2 => ?_⟩
      obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
      exact (ct_mj hD hN hj (t.1 q hq) (t.1 y0 hy0) (cN hq) (by have := cN hy0; omega)).mp (H y0 hy0 h2)
    · rintro ⟨q', e, h1, H⟩
      obtain ⟨q, e0, rfl⟩ := Option.map_eq_some_iff.mp e
      have hq := (hd_some e0).1
      refine ⟨q, e0, h1, fun y0 hy0 h2 => ?_⟩
      exact (ct_mj hD hN hj (t.1 q hq) (t.1 y0 hy0) (cN hq) (by have := cN hy0; omega)).mpr (H _ (List.mem_map_of_mem hy0) h2)

end

end LogicUnity.CrossRepo.MainMeasFin
