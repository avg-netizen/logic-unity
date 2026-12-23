import LogicUnity.CrossRepo.RoadCrossRootMainMeasNfProg

/-!
# The direct program is right

For a decomposed pattern D (`IsFull D`):
* `cand_right`: if there is a copy x along ω, then the computed tuple is a copy, and it lies below x.
* `direct_iff`: `direct D = some v` exactly if there is a copy; then v names the least one. `direct_none`: otherwise there is none.
* `direct_leastOf`: the same points as the search program `leastOf`.
-/

namespace LogicUnity.CrossRepo.MainMeasNf
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart (W W_pos)
open LogicUnity.CrossRepo.MainMeasCalc (val val_dl norm Nm nf nf_idem nlt)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasPat
open LogicUnity.CrossRepo.MainMeasExp

set_option autoImplicit false

universe u v

/-! ### An increasing sequence through given exponents -/

/-- The exponents τ a, sorted: the exponent τ a has as place the number of values below it. -/
theorem seq (A : Finset ℕ) (τ : ℕ → Nm ℕ) (hτ : ∀ a ∈ A, nf (τ a) = τ a) : ∃ t : ℕ → Nm ℕ, Inc t ∧
    ∀ a ∈ A, t ((A.image fun a => od (τ a)).filter (· < od (τ a))).card = τ a := by
  classical
  set S := A.image fun a => od (τ a) with hS
  let f := S.orderEmbOfFin rfl
  have ex (i : Fin S.card) : ∃ a ∈ A, od (τ a) = f i := Finset.mem_image.mp (S.orderEmbOfFin_mem rfl i)
  choose p hp ep using ex
  let M := A.sup fun a => ix (τ a)
  let t : ℕ → Nm ℕ := fun i => if h : i < S.card then τ (p ⟨i, h⟩) else (some M, List.replicate i 0)
  have t1 {i} (h : i < S.card) : t i = τ (p ⟨i, h⟩) := dif_pos h
  have t2 {i} (h : ¬ i < S.card) : t i = (some M, List.replicate i 0) := dif_neg h
  refine ⟨t, ⟨fun i => ?_, fun i j l => (od_lt _ _).mp ?_⟩, fun a ha => ?_⟩
  · by_cases h : i < S.card
    · rw [t1 h]; exact hτ _ (hp _)
    · rw [t2 h]
      exact Prod.ext rfl (MainMeasCalc.norm_of_dec (List.pairwise_replicate.mpr (.inr le_rfl)))
  · by_cases h : j < S.card
    · rw [t1 h, t1 (l.trans h), ep, ep]
      exact f.strictMono l
    · rw [t2 h]
      by_cases h' : i < S.card
      · rw [t1 h', od, od]
        refine (lexi (val_dl _) (val_dl _)).mpr (.inl ?_)
        exact Nat.lt_succ_of_le (Finset.le_sup (f := fun a => ix (τ a)) (hp ⟨i, h'⟩))
      · rw [t2 h', od, od]
        refine (lexi (val_dl _) (val_dl _)).mpr (.inr ⟨rfl, ?_⟩)
        simp only [val_replicate]
        exact Nat.cast_lt.mpr l
  · have ha' : od (τ a) ∈ S := Finset.mem_image_of_mem _ ha
    obtain ⟨i, hi⟩ : ∃ i, f i = od (τ a) := by
      have : od (τ a) ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact ha'
      exact this
    have card : (S.filter (· < od (τ a))).card = i.val := by
      have : S.filter (· < od (τ a)) = (Finset.univ.filter fun j : Fin S.card => j < i).map f.toEmbedding := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨j, rfl⟩ : ∃ j, f j = y := by
            have : y ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact h1
            exact this
          rw [← hi] at h2
          exact ⟨j, f.lt_iff_lt.mp h2, rfl⟩
        · rintro ⟨j, h1, rfl⟩
          exact ⟨S.orderEmbOfFin_mem rfl j, hi ▸ f.strictMono h1⟩
      rw [this, Finset.card_map, show (Finset.univ.filter fun j : Fin S.card => j < i) = Finset.Iio i by ext; simp, Fin.card_Iio]
    rw [card, t1 i.2]
    exact od_inj (hτ _ (hp _)) (hτ a ha) ((ep _).trans hi)

/-! ### Lists -/

theorem getD_range {A : Type*} (n : ℕ) (f : ℕ → A) (d : A) (a : ℕ) : ((List.range n).map f).getD a d = if a < n then f a else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  split
  · next h => rw [List.getElem?_range h]; rfl
  · next h => rw [List.getElem?_eq_none (by simpa using h)]; rfl

theorem nmA_map (w : List (Tm ℕ)) (f : Nm ℕ → Nm ℕ) (a : ℕ) : nmA (w.map fun K => K.map f) a = (nmA w a).map f := by
  rw [nmA, nmA, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[a]? <;> rfl

theorem mem_inds {D : Dat} {a : ℕ} : a ∈ inds D ↔ a < D.1 ∧ ∃ f ∈ D.2, f.2 = true ∧ f.1.1 = 4 ∧ f.1.2.1 = a ∧ In D.1 f.1 := by
  simp [inds]

theorem lts_iff {D : Dat} {a b : ℕ} : lts D a b = true ↔ ∃ f ∈ D.2, f.2 = true ∧ f.1.1 = 0 ∧ f.1.2.1 = a ∧ f.1.2.2.1 = b ∧ In D.1 f.1 := by
  simp [lts]

/-- The words are sums of seeds in normal form, with seeds up to k. -/
structure Wd (k : ℕ) (K : Tm ℕ) : Prop where
  seeds : Seeds K
  nrm : nrm K = K
  le : ∀ i, (some i, []) ∈ K → i ≤ k

theorem nrm_sub {K : Tm ℕ} (hK : Seeds K) {t : Nm ℕ} (h : t ∈ nrm K) : t ∈ K := by
  obtain ⟨y, hy, rfl⟩ := nrm_mem h
  obtain ⟨i, rfl⟩ := hK y hy
  exact hy

theorem Wd.zero (k : ℕ) : Wd k [] := ⟨fun _ h => absurd h List.not_mem_nil, rfl, fun _ h => absurd h List.not_mem_nil⟩

theorem Wd.one {k i : ℕ} (h : i ≤ k) : Wd k [(some i, [])] :=
  ⟨fun t ht => ⟨i, List.mem_singleton.mp ht⟩, rfl, fun j hj => by
    have := List.mem_singleton.mp hj
    simp only [Prod.mk.injEq, Option.some.injEq, and_true] at this
    omega⟩

theorem Wd.add {k : ℕ} {K K' : Tm ℕ} (h : Wd k K) (h' : Wd k K') : Seeds (K ++ K') ∧ Wd k (MainMeasSum.nrm (K ++ K')) := by
  have s : Seeds (K ++ K') := fun t ht => (List.mem_append.mp ht).elim (h.seeds t) (h'.seeds t)
  exact ⟨s, fun t ht => s t (nrm_sub s ht), nrm_idem _, fun i hi => (List.mem_append.mp (nrm_sub s hi)).elim (h.le i) (h'.le i)⟩

theorem Wd.nil_or {k : ℕ} {K : Tm ℕ} (h : Wd k K) : K = [] ∨ ∃ c K', K = (some c, []) :: K' ∧ hdr K = some c := by
  cases K with
  | nil => exact .inl rfl
  | cons t K =>
    obtain ⟨i, rfl⟩ := h.seeds t List.mem_cons_self
    exact .inr ⟨i, K, rfl, rfl⟩

theorem sing_some {k : ℕ} {K : Tm ℕ} (h : Wd k K) {d : ℕ} : sing K = some d ↔ K = [(some d, [])] := by
  constructor
  · intro e
    unfold sing at e
    split_ifs at e with l
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp l
    obtain ⟨i, rfl⟩ := h.seeds t List.mem_cons_self
    have : i = d := Option.some.inj e
    rw [this]
  · rintro rfl; rfl

/-! ### The facts in terms of words and exponents -/

/-- The truth of a fact at the points with the words w and the exponents e. -/
def TC (w : List (Tm ℕ)) (e : ℕ → Ordinal.{0}) (c : Cd) : Prop :=
  if c.1 = 0 then cmp (nmA w c.2.1) (nmA w c.2.2.1) = true
  else if c.1 = 1 then nrm (nmA w c.2.1 ++ nmA w c.2.2.1) = nmA w c.2.2.2
  else if c.1 = 2 then nmA w c.2.1 = [] ∨ ∃ d, sing (nmA w c.2.1) = some d ∧ V ∣ e d
  else if c.1 = 3 then ∃ d, sing (nmA w c.2.1) = some d ∧ e d = 0
  else if c.1 = 4 then (nmA w c.2.1).length = 1
  else (nmA w c.2.1 = [] ∧ nmA w c.2.2.1 = []) ∨ ∃ a d, hdr (nmA w c.2.1) = some a ∧ sing (nmA w c.2.2.1) = some d ∧ e a + W (c.1 - 5) = e d

theorem tst_tc {k n : ℕ} {w : List (Tm ℕ)} (hw : ∀ a < n, Wd k (nmA w a)) {u : ℕ → Nm ℕ} (hu : Inc u) {c : Cd} (hc : In n c) :
    Tst (w.map fun K => K.map (sb u)) c ↔ TC w (fun i => od (u i)) c := by
  obtain ⟨m, a, b, g⟩ := c
  obtain ⟨ha, hb, hg⟩ := hc
  have wa := hw a ha
  have wb := hw b hb
  have wg := hw g hg
  have na {a} (wa : Wd k (nmA w a)) : nrm ((nmA w a).map (sb u)) = (nmA w a).map (sb u) := by rw [(nrm_sb hu wa.seeds).2, wa.nrm]
  -- a word with one term
  have one {K : Tm ℕ} (h : Wd k K) (P : Nm ℕ → Prop) : ((K.map (sb u)).length = 1 ∧ ∀ t ∈ K.map (sb u), P t) ↔ ∃ d, sing K = some d ∧ P (u d) := by
    constructor
    · rintro ⟨l, H⟩
      rw [List.length_map] at l
      obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp l
      obtain ⟨i, rfl⟩ := h.seeds t List.mem_cons_self
      exact ⟨i, rfl, H _ List.mem_cons_self⟩
    · rintro ⟨d, e, p⟩
      rw [sing_some h] at e
      subst e
      exact ⟨rfl, fun t ht => by rw [List.mem_singleton.mp ht]; exact p⟩
  unfold Tst Test TC
  simp only [nmA_map]
  by_cases m0 : m = 0
  · simp only [m0, if_true, Nat.zero_lt_succ]
    rw [cmp_sb hu wa.seeds wb.seeds]
  by_cases m1 : m = 1
  · simp only [m1, if_true, if_false, Nat.one_ne_zero, show 1 < 4 by omega]
    rw [← List.map_append, na wg, (nrm_sb hu (wa.add wb).1).2]
    exact map_sb_inj hu (wa.add wb).2.seeds wg.seeds
  by_cases m2 : m = 2
  · simp only [m2, if_true, if_false, show (2:ℕ) ≠ 0 by omega, show (2:ℕ) ≠ 1 by omega, show 2 < 4 by omega]
    rw [na wa]
    have := one wa fun t => t.2 = []
    simp only [od_dvd]
    rw [← this]
    rcases wa.nil_or with e | ⟨c, K, e, -⟩
    · simp [e]
    · simp [e]
  by_cases m3 : m = 3
  · simp only [m3, if_true, if_false, show (3:ℕ) ≠ 0 by omega, show (3:ℕ) ≠ 1 by omega, show (3:ℕ) ≠ 2 by omega, show 3 < 4 by omega]
    rw [na wa]
    have := one wa fun t => t = (none, [])
    simp only [od_zero]
    rw [← this]
    constructor
    · intro e; rw [e]; simp
    · rintro ⟨l, H⟩
      obtain ⟨t, e⟩ := List.length_eq_one_iff.mp l
      rw [e] at H ⊢
      rw [H t List.mem_cons_self]
  by_cases m4 : m = 4
  · simp only [m4, if_true, if_false, show (4:ℕ) ≠ 0 by omega, show (4:ℕ) ≠ 1 by omega, show (4:ℕ) ≠ 2 by omega, show (4:ℕ) ≠ 3 by omega,
      lt_irrefl]
    rw [na wa, List.length_map]
  · have m5 : ¬ m < 4 := by omega
    simp only [m0, m1, m2, m3, m4, m5, if_false]
    rw [mulN, na wa, na wb]
    rcases wa.nil_or with e | ⟨c, K, e, hd⟩
    · rw [e]
      constructor
      · intro h
        exact .inl ⟨rfl, List.map_eq_nil_iff.mp h.symm⟩
      · rintro (h | ⟨a, d, h, -⟩)
        · rw [h.2]; rfl
        · exact absurd h (by simp [hdr])
    · rw [hd, e]
      have l : (((some c, []) :: K).map (sb u)).take 1 = [u c] := rfl
      rw [l]
      constructor
      · intro h
        refine .inr ?_
        have : (nmA w b).length = 1 := by rw [← List.length_map (f := sb u), ← h]; rfl
        obtain ⟨t, et⟩ := List.length_eq_one_iff.mp this
        obtain ⟨d, rfl⟩ := wb.seeds t (et ▸ List.mem_cons_self)
        refine ⟨c, d, rfl, by rw [et]; rfl, ?_⟩
        rw [et] at h
        have h : mj (m-5) (u c) = u d := (List.cons.inj h).1
        rw [← h, od_mj]
      · rintro (h | ⟨a, d, h1, h2, h3⟩)
        · exact absurd h.1 (by simp)
        · obtain rfl : c = a := Option.some.inj h1
          rw [(sing_some wb).mp h2]
          have : mj (m-5) (u c) = u d := od_inj (nf_mj _ _) (hu.nf d) (by rw [od_mj]; exact h3)
          change [mj (m-5) (u c)] = [u d]
          rw [this]

theorem mem_muls {D : Dat} {w : List (Tm ℕ)} {b : Bool} {c j d : ℕ} : (c, j, d) ∈ muls D w b ↔ ∃ f ∈ D.2, f.2 = b ∧ 5 ≤ f.1.1 ∧ In D.1 f.1 ∧
    hdr (nmA w f.1.2.1) = some c ∧ sing (nmA w f.1.2.2.1) = some d ∧ f.1.1 - 5 = j := by
  simp only [muls, List.mem_dedup, List.mem_filterMap]
  refine exists_congr fun f => and_congr_right fun _ => ?_
  constructor
  · intro h
    split_ifs at h with k
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2, rfl⟩ := h
    exact ⟨k.1, k.2.1, k.2.2, hx, hy, h2⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [if_pos ⟨h1, h2, h3⟩, h4, h5]
    simp [h6]

theorem mem_uns {D : Dat} {w : List (Tm ℕ)} {k : ℕ} {b : Bool} {d : ℕ} : d ∈ uns D w k b ↔ ∃ f ∈ D.2, f.2 = b ∧ f.1.1 = k ∧ In D.1 f.1 ∧
    sing (nmA w f.1.2.1) = some d := by
  simp only [uns, List.mem_dedup, List.mem_filterMap]
  refine exists_congr fun f => and_congr_right fun _ => ?_
  constructor
  · intro h
    split_ifs at h with k
    exact ⟨k.1, k.2.1, k.2.2, h⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rw [if_pos ⟨h1, h2, h3⟩, h4]

/-- If the facts of the pattern are right for increasing exponents e, then e solves the system. -/
theorem tc_sol {D : Dat} {w : List (Tm ℕ)} {e : ℕ → Ordinal.{0}} (he : StrictMono e)
    (H : ∀ f ∈ D.2, In D.1 f.1 → (TC w e f.1 ↔ f.2 = true)) : Sol (dta D w).sys e := by
  have mul {b : Bool} {c j d : ℕ} (h : (c, j, d) ∈ muls D w b) : e c + W j = e d ↔ b = true := by
    obtain ⟨f, hf, rfl, h5, hi, h1, h2, rfl⟩ := mem_muls.mp h
    rw [← H f hf hi, TC, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), h1, h2]
    constructor
    · exact fun x => .inr ⟨c, d, rfl, rfl, x⟩
    · rintro (h | ⟨a, d', h, h', x⟩)
      · rw [h.1] at h1; exact absurd h1 (by simp [hdr])
      · rw [Option.some.inj h, Option.some.inj h']; exact x
  have cl {b : Bool} {d : ℕ} (h : d ∈ uns D w 2 b) : V ∣ e d ↔ b = true := by
    obtain ⟨f, hf, rfl, h5, hi, h1⟩ := mem_uns.mp h
    rw [← H f hf hi, TC, if_neg (by omega), if_neg (by omega), if_pos h5, h1]
    constructor
    · exact fun x => .inr ⟨d, rfl, x⟩
    · rintro (h | ⟨d', h, x⟩)
      · rw [h] at h1; exact absurd h1 (by simp [sing])
      · rw [Option.some.inj h]; exact x
  have on {b : Bool} {d : ℕ} (h : d ∈ uns D w 3 b) : e d = 0 ↔ b = true := by
    obtain ⟨f, hf, rfl, h5, hi, h1⟩ := mem_uns.mp h
    rw [← H f hf hi, TC, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h5, h1]
    exact ⟨fun x => ⟨d, rfl, x⟩, fun ⟨d', h, x⟩ => by rw [Option.some.inj h]; exact x⟩
  exact ⟨he, fun h => (mul h).mpr rfl, fun h => (mul h).not.mpr Bool.false_ne_true, fun h => (cl h).mpr rfl,
    fun h => (cl h).not.mpr Bool.false_ne_true, fun h => (on h).mpr rfl, fun h => (on h).not.mpr Bool.false_ne_true⟩

/-- If they are right for one sequence e, then they are right for every solution g. -/
theorem sol_tc {D : Dat} {w : List (Tm ℕ)} {e g : ℕ → Ordinal.{0}} (H : ∀ f ∈ D.2, In D.1 f.1 → (TC w e f.1 ↔ f.2 = true))
    (s : Sol (dta D w).sys g) : ∀ f ∈ D.2, In D.1 f.1 → (TC w g f.1 ↔ f.2 = true) := by
  intro f hf hi
  have h0 := H f hf hi
  unfold TC at h0 ⊢
  split_ifs at h0 ⊢ with k0 k1 k2 k3 k4
  · exact h0
  · exact h0
  · cases b : f.2
    · rw [b] at h0
      refine iff_of_false ?_ Bool.false_ne_true
      rintro (h | ⟨d, h, x⟩)
      · exact absurd (h0.mp (.inl h)) Bool.false_ne_true
      · exact s.nc (show d ∈ uns D w 2 false from mem_uns.mpr ⟨f, hf, b, k2, hi, h⟩) x
    · rw [b] at h0
      refine iff_of_true ?_ rfl
      rcases h0.mpr rfl with h | ⟨d, h, -⟩
      · exact .inl h
      · exact .inr ⟨d, h, s.cl (show d ∈ uns D w 2 true from mem_uns.mpr ⟨f, hf, b, k2, hi, h⟩)⟩
  · cases b : f.2
    · refine iff_of_false ?_ Bool.false_ne_true
      rintro ⟨d, h, x⟩
      exact s.no (show d ∈ uns D w 3 false from mem_uns.mpr ⟨f, hf, b, k3, hi, h⟩) x
    · rw [b] at h0
      refine iff_of_true ?_ rfl
      obtain ⟨d, h, -⟩ := h0.mpr rfl
      exact ⟨d, h, s.on (show d ∈ uns D w 3 true from mem_uns.mpr ⟨f, hf, b, k3, hi, h⟩)⟩
  · exact h0
  · have k5 : 5 ≤ f.1.1 := by omega
    cases b : f.2
    · rw [b] at h0
      refine iff_of_false ?_ Bool.false_ne_true
      rintro (h | ⟨a, d, h, h', x⟩)
      · exact absurd (h0.mp (.inl h)) Bool.false_ne_true
      · exact s.neg (show (a, f.1.1 - 5, d) ∈ muls D w false from mem_muls.mpr ⟨f, hf, b, k5, hi, h, h', rfl⟩) x
    · rw [b] at h0
      refine iff_of_true ?_ rfl
      rcases h0.mpr rfl with h | ⟨a, d, h, h', -⟩
      · exact .inl h
      · exact .inr ⟨a, d, h, h', s.pos (show (a, f.1.1 - 5, d) ∈ muls D w true from mem_muls.mpr ⟨f, hf, b, k5, hi, h, h', rfl⟩)⟩

/-! ### The words are right -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

theorem pt_one (t t' : Nm ℕ) : pt r h [t] < pt r h [t'] ↔ od t < od t' := by
  rw [← cmp_iff, ← od_nf t, ← od_nf t', od_lt]
  change ltG nlt [nf t] [nf t'] = true ↔ _
  rw [ltG_cons, ltG_nil]
  simp

theorem add_self {p : (plus r h).Iter ℕ} (e : iadd r h p p = p) : p = pt r h [] := by
  obtain ⟨L, rfl⟩ := all_named r h p
  by_contra ne
  rw [iadd_pt] at e
  obtain ⟨s, g, e⟩ := sample_eq r h _ _ (supp L) e
  rw [ev_append] at e
  have z : ev s L = 0 := add_left_cancel (e.trans (add_zero _).symm)
  refine ne (le_antisymm (not_lt.mp fun c => ?_) (MainMeasExp.zero_le r h _))
  rw [lt_at r h g (fun t ht => absurd ht List.not_mem_nil) (fun t ht => over_supp L ht), z] at c
  exact lt_irrefl _ c

variable {D : Dat}

/-- What a fact of the pattern says about a copy. -/
theorem fact_at {x : Fin D.1 → (plus r h).Iter ℕ} (hx : Cop r h (patx D) x) {f : Cd × Bool} (hf : f ∈ D.2) (hi : In D.1 f.1) :
    fholds r h x (factx f.1 hi) ↔ f.2 = true := hx (factx f.1 hi, f.2) (mem_patx.mpr ⟨f, hf, hi, rfl⟩)

theorem fact_ind {x : Fin D.1 → (plus r h).Iter ℕ} (hx : Cop r h (patx D) x) {f : Cd × Bool} (hf : f ∈ D.2) (hi : In D.1 f.1)
    (b : f.2 = true) (k : f.1.1 = 4) : Ind r h (x ⟨_, hi.1⟩) := by
  have := (fact_at r h hx hf hi).mpr b
  rwa [factx, if_neg (by omega), if_pos k] at this

theorem fact_sum {x : Fin D.1 → (plus r h).Iter ℕ} (hx : Cop r h (patx D) x) {f : Cd × Bool} (hf : f ∈ D.2) (hi : In D.1 f.1)
    (b : f.2 = true) (k : f.1.1 = 1) : iadd r h (x ⟨_, hi.1⟩) (x ⟨_, hi.2.1⟩) = x ⟨_, hi.2.2⟩ := by
  have := (fact_at r h hx hf hi).mpr b
  rwa [factx, if_pos (by omega), fact, if_neg (by omega), if_pos k] at this

theorem fact_lt {x : Fin D.1 → (plus r h).Iter ℕ} (hx : Cop r h (patx D) x) {f : Cd × Bool} (hf : f ∈ D.2) (hi : In D.1 f.1)
    (k : f.1.1 = 0) : x ⟨_, hi.1⟩ < x ⟨_, hi.2.1⟩ ↔ f.2 = true := by
  have := fact_at r h hx hf hi
  rwa [factx, if_pos (by omega), fact, if_pos k] at this

/-- **The ranks and the words of a pattern describe every copy**: there is an increasing sequence of exponents that gives the copy. -/
theorem copy_words (F : IsFull D) {x : Fin D.1 → (plus r h).Iter ℕ} (hx : Cop r h (patx D) x) : ∃ t : ℕ → Nm ℕ, Inc t ∧
    ∀ a (ha : a < D.1), Wd (reps D).length (nmA (wrds D) a) ∧ x ⟨a, ha⟩ = pt r h ((nmA (wrds D) a).map (sb t)) := by
  classical
  -- the exponents of the indecomposable points
  have ex (a : ℕ) : ∃ t : Nm ℕ, nf t = t ∧ (a ∈ inds D → ∀ ha : a < D.1, x ⟨a, ha⟩ = pt r h [t]) := by
    by_cases ha : a ∈ inds D
    · obtain ⟨h1, f, hf, hb, hk, rfl, hi⟩ := mem_inds.mp ha
      obtain ⟨t, ht⟩ := (ind_iff r h _).mp (fact_ind r h hx hf hi hb hk)
      exact ⟨nf t, nf_idem t, fun _ _ => ht.trans ((pt_eq_iff r h _ _).mpr (by simp [nrm, nf_idem]))⟩
    · exact ⟨(none, []), rfl, fun h => absurd h ha⟩
  choose τ nτ hτ using ex
  have hτ {a} (ha : a ∈ inds D) : x ⟨a, (mem_inds.mp ha).1⟩ = pt r h [τ a] := hτ a ha _
  -- the facts about the order of indecomposable points
  have ord {a b} (ha : a ∈ inds D) (hb : b ∈ inds D) : lts D a b = true ↔ od (τ a) < od (τ b) := by
    rw [← pt_one r h, ← hτ ha, ← hτ hb]
    constructor
    · intro l
      obtain ⟨f, hf, h1, h2, rfl, rfl, hi⟩ := lts_iff.mp l
      exact (fact_lt r h hx hf hi h2).mpr h1
    · intro l
      obtain ⟨la, f, hf, f1, f2, rfl, f4⟩ := mem_inds.mp ha
      obtain ⟨lb, g, hg, g1, g2, rfl, g4⟩ := mem_inds.mp hb
      have ne : f.1.2.1 ≠ g.1.2.1 := fun e => by simp only [e] at l; exact lt_irrefl _ l
      obtain ⟨⟨⟨k0, k1, k2, k3⟩, s⟩, hk, hi, e0, e1, e2⟩ := F.2 f hf g hg f1 g1 f4 g4 f2 g2 ne
      simp only at e0 e1 e2
      subst e1 e2
      exact lts_iff.mpr ⟨_, hk, (fact_lt r h hx hk hi e0).mp l, e0, rfl, rfl, hi⟩
  -- the ranks count the values below
  obtain ⟨t, ht, et⟩ := seq (inds D).toFinset τ fun a _ => nτ a
  have rep {c} (hc : c ∈ inds D) : ∃ b ∈ reps D, od (τ b) = od (τ c) := by
    have ex : ∃ b, b ∈ inds D ∧ od (τ b) = od (τ c) := ⟨c, hc, rfl⟩
    refine ⟨Nat.find ex, List.mem_filter.mpr ⟨(Nat.find_spec ex).1, List.all_eq_true.mpr fun b hb => ?_⟩, (Nat.find_spec ex).2⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, ord (Nat.find_spec ex).1 hb, ord hb (Nat.find_spec ex).1]
    by_contra no
    push Not at no
    exact Nat.find_min ex no.1.1 ⟨hb, (le_antisymm no.1.2 no.2).trans (Nat.find_spec ex).2⟩
  have sub {b} (hb : b ∈ reps D) : b ∈ inds D := (List.mem_filter.mp hb).1
  have rk {a} (ha : a ∈ inds D) : t (rkp D a) = τ a := by
    rw [← et a (List.mem_toFinset.mpr ha)]
    congr 1
    have nd : ((reps D).filter fun b => lts D b a).Nodup := (((List.nodup_range).filter _).filter _).filter _
    rw [rkp, ← List.toFinset_card_of_nodup nd]
    refine Finset.card_bij (fun b _ => od (τ b)) (fun b hb => ?_) (fun b hb b' hb' e => ?_) fun y hy => ?_
    · obtain ⟨h1, h2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hb)
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (sub h1)), (ord (sub h1) ha).mp h2⟩
    · have h1 := (List.mem_filter.mp (List.mem_toFinset.mp hb)).1
      have h2 := (List.mem_filter.mp (List.mem_toFinset.mp hb')).1
      have c1 := List.all_eq_true.mp (List.mem_filter.mp h1).2 b' (sub h2)
      have c2 := List.all_eq_true.mp (List.mem_filter.mp h2).2 b (sub h1)
      simp only [Bool.or_eq_true, decide_eq_true_eq, ord (sub h1) (sub h2), ord (sub h2) (sub h1), e, lt_irrefl, or_false] at c1 c2
      exact le_antisymm c1 c2
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h1
      have hc := List.mem_toFinset.mp hc
      obtain ⟨b, hb, e⟩ := rep hc
      exact ⟨b, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hb, (ord (sub hb) ha).mpr (e ▸ h2)⟩), e⟩
  have rkl (a) : rkp D a ≤ (reps D).length := List.length_filter_le _ _
  have rks_at {a} (ha : a < D.1) : (rks D).getD a 0 = rkp D a := by
    rw [rks, getD_range, if_pos ha]; rfl
  -- the rounds
  have right : ∀ k a K, (rnd D (rks D) k).getD a none = some K → Wd (reps D).length K ∧ ∃ ha : a < D.1, x ⟨a, ha⟩ = pt r h (K.map (sb t)) := by
    intro k
    induction k with
    | zero => intro a K e; exact absurd e (by simp [rnd])
    | succ k ih =>
      intro a K e0
      rw [rnd, getD_range] at e0
      split_ifs at e0 with ha
      obtain ⟨f, hf, e⟩ := List.exists_of_findSome?_eq_some e0
      unfold tr at e
      split_ifs at e with c1 c2 c3 c4
      · obtain ⟨hb, hi⟩ := c1
        obtain ⟨k4, rfl⟩ := c2
        have m : f.1.2.1 ∈ inds D := mem_inds.mpr ⟨ha, f, hf, hb, k4, rfl, hi⟩
        rw [← Option.some.inj e, rks_at ha]
        refine ⟨Wd.one (rkl _), ha, (hτ m).trans ?_⟩
        change _ = pt r h [t (rkp D f.1.2.1)]
        rw [rk m]
      · obtain ⟨hb, hi⟩ := c1
        obtain ⟨k1, rfl⟩ := c3
        rw [← Option.some.inj e]
        refine ⟨Wd.zero _, ha, add_self r h ?_⟩
        have := fact_sum r h hx hf hi hb k1
        simp only [c4.1, c4.2] at this
        exact this
      · obtain ⟨hb, hi⟩ := c1
        obtain ⟨k1, rfl⟩ := c3
        obtain ⟨K1, e1, e⟩ := Option.bind_eq_some_iff.mp e
        obtain ⟨K2, e2, rfl⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨w1, l1, x1⟩ := ih _ _ e1
        obtain ⟨w2, l2, x2⟩ := ih _ _ e2
        refine ⟨(w1.add w2).2, ha, ?_⟩
        rw [← (nrm_sb ht (w1.add w2).1).2, (pt_eq_iff r h (nrm ((K1 ++ K2).map (sb t))) _).mpr (nrm_idem _), List.map_append, ← iadd_pt,
          ← x1, ← x2]
        exact (fact_sum r h hx hf hi hb k1).symm
  have known : ∀ k a, a ∈ stage D k → ∃ K, (rnd D (rks D) k).getD a none = some K := by
    intro k
    induction k with
    | zero => exact fun a ha => absurd ha List.not_mem_nil
    | succ k ih =>
      intro a ha
      obtain ⟨la, f, hf, hb, hi, H⟩ := mem_stage.mp ha
      rw [rnd, getD_range, if_pos la]
      have : ∃ K, tr D (rks D) (rnd D (rks D) k) a f = some K := by
        unfold tr
        rw [if_pos ⟨hb, hi⟩]
        rcases H with H | ⟨h1, h2, H⟩
        · exact ⟨_, if_pos H⟩
        · rw [if_neg (by omega), if_pos ⟨h1, h2⟩]
          rcases H with H | ⟨H1, H2⟩
          · exact ⟨_, if_pos H⟩
          · split_ifs
            · exact ⟨_, rfl⟩
            · obtain ⟨K1, e1⟩ := ih _ H1
              obtain ⟨K2, e2⟩ := ih _ H2
              exact ⟨nrm (K1 ++ K2), by rw [e1, e2]; rfl⟩
      obtain ⟨K, e⟩ := this
      have s : (D.2.findSome? (tr D (rks D) (rnd D (rks D) k) a)).isSome := List.findSome?_isSome_iff.mpr ⟨f, hf, by rw [e]; rfl⟩
      exact Option.isSome_iff_exists.mp s
  refine ⟨t, ht, fun a ha => ?_⟩
  obtain ⟨K, e⟩ := known _ a (F.1 a ha)
  have eK : nmA (wrds D) a = K := by
    rw [nmA, wrds, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getD_eq_getElem?_getD] at e
    revert e
    cases (rnd D (rks D) D.1)[a]? with
    | none => intro e; exact absurd e (by simp)
    | some o => intro e; simp only [Option.getD_some] at e; simp [e]
  rw [eK]
  obtain ⟨h1, _, h2⟩ := right _ a K e
  exact ⟨h1, h2⟩

/-! ### The program is right -/

/-- **If there is a copy, then the computed tuple is a copy, and lies below it.** -/
theorem cand_right (F : IsFull D) {x : Fin D.1 → (plus r h).Iter ℕ} (hx : Cop r h (patx D) x) :
    IsCp D (cand D) ∧ ∀ a, pts r h D.1 (cand D) a ≤ x a := by
  obtain ⟨t, ht, H⟩ := copy_words r h F hx
  set w := wrds D with hw
  have wd : ∀ a < D.1, Wd (reps D).length (nmA w a) := fun a ha => (H a ha).1
  have ex : pts r h D.1 (w.map fun K => K.map (sb t)) = x := funext fun a => by
    rw [pts, nmA_map]; exact (H a a.2).2.symm
  have T : ∀ f ∈ D.2, In D.1 f.1 → (TC w (fun i => od (t i)) f.1 ↔ f.2 = true) := fun f hf hi => by
    rw [← tst_tc wd ht hi, tst_iff r h _ hi, ex]; exact fact_at r h hx hf hi
  have s := tc_sol ht.strict T
  set Q := dta D w with hQ
  let G := gaps Q.P Q.N
  have hG := gaps_rules Q
  obtain ⟨s', le⟩ := grd_sol hG (fun k => gaps_sound s k) (vals_grd Q G fun _ _ _ k => hG.lt k) s
  have hg : Inc (gv Q G) := ⟨gv_nf Q G, fun i j l => (od_lt _ _).mp (s'.inc l)⟩
  -- the words use the computed exponents only
  have ec : cand D = w.map fun K => K.map (sb (gv Q G)) := by
    change w.map (fun K => K.map (sb fun i => (vals Q G ((reps D).length + 1)).getD i (none, []))) = _
    refine List.map_congr_left fun K hK => List.map_congr_left fun y hy => ?_
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hK
    have la : a < D.1 := by
      have : ∀ k, (rnd D (rks D) k).length = D.1 ∨ (rnd D (rks D) k).length = 0 := fun k => by
        cases k with
        | zero => exact .inr rfl
        | succ n => left; simp [rnd]
      have := this D.1
      rw [hw, wrds, List.length_map] at ha
      omega
    have wa := wd a la
    rw [nmA, List.getD_eq_getElem _ _ ha] at wa
    obtain ⟨i, rfl⟩ := wa.seeds y hy
    exact vals_get Q G (Nat.lt_succ_of_le (wa.le i hy))
  rw [ec]
  constructor
  · intro f hf hi
    rw [tst_tc wd hg hi]
    exact sol_tc T s' f hf hi
  · intro a
    rw [← ex, pts, pts, nmA_map, nmA_map, ← isum_pt, ← isum_pt, List.map_map, List.map_map]
    refine isum_mono r h fun y hy => ?_
    obtain ⟨i, rfl⟩ := (wd a a.2).seeds y hy
    exact not_lt.mp ((pt_one r h _ _).not.mpr (not_lt.mpr (le i)))

/-- **The direct program is right**: it gives names of the least copy as soon as there is a copy. -/
theorem direct_iff (F : IsFull D) : (∃ x : Fin D.1 → (plus r h).Iter ℕ, Cop r h (patx D) x) ↔
    ∃ v, direct D = some v ∧ IsLeast' r h (patx D) (pts r h D.1 v) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨cand D, if_pos (cand_right r h F hx).1, (isCp_iff r h D _).mp (cand_right r h F hx).1, fun y hy a => (cand_right r h F hy).2 a⟩
  · rintro ⟨v, -, l⟩; exact ⟨_, l.1⟩

theorem direct_some (F : IsFull D) {v : List (Tm ℕ)} (e : direct D = some v) : IsLeast' r h (patx D) (pts r h D.1 v) := by
  unfold direct at e
  simp only at e
  split_ifs at e with c
  obtain ⟨v', e', l⟩ := (direct_iff r h F).mp ⟨_, (isCp_iff r h D _).mp c⟩
  rw [direct, if_pos c] at e'
  rwa [← Option.some.inj e, Option.some.inj e']

theorem direct_none (F : IsFull D) : direct D = none ↔ ¬ ∃ x : Fin D.1 → (plus r h).Iter ℕ, Cop r h (patx D) x := by
  rw [direct_iff r h F]
  constructor
  · rintro e ⟨v, e', -⟩; rw [e] at e'; exact absurd e' (by simp)
  · intro n
    cases e : direct D with
    | none => rfl
    | some v => exact absurd ⟨v, e, direct_some r h F e⟩ n

/-- The comparison of names without a search. -/
def cmpD (D : Dat) (a : ℕ) (D' : Dat) (b : ℕ) : Bool := cmp (nmA ((direct D).getD []) a) (nmA ((direct D').getD []) b)

/-- **The comparison of names is right.** -/
theorem cmpD_iff {D' : Dat} (F : IsFull D) (F' : IsFull D') {x : Fin D.1 → (plus r h).Iter ℕ} {y : Fin D'.1 → (plus r h).Iter ℕ}
    (hx : IsLeast' r h (patx D) x) (hy : IsLeast' r h (patx D') y) (a : Fin D.1) (b : Fin D'.1) : cmpD D a D' b = true ↔ x a < y b := by
  obtain ⟨v, e, l⟩ := (direct_iff r h F).mp ⟨x, hx.1⟩
  obtain ⟨w, e', l'⟩ := (direct_iff r h F').mp ⟨y, hy.1⟩
  rw [least_unique r h hx l, least_unique r h hy l', cmpD, e, e']
  exact cmp_iff r h _ _

/-- The direct program and the search give the same points. -/
theorem direct_leastOf (F : IsFull D) : (direct D).map (pts r h D.1) = (leastOf D).map (pts r h D.1) := by
  by_cases ex : ∃ x : Fin D.1 → (plus r h).Iter ℕ, Cop r h (patx D) x
  · obtain ⟨v, e, l⟩ := (direct_iff r h F).mp ex
    obtain ⟨v', e', l'⟩ := leastOf_full r h ((isFull_iff D).mp F) ((occ_iff r h D).mpr ex)
    rw [e, e']
    exact congrArg some (least_unique r h l l')
  · rw [(direct_none r h F).mpr ex]
    cases e : leastOf D with
    | none => rfl
    | some v => exact absurd ⟨_, ((leastOf_iff r h D).1 v e).1⟩ ex

end

end LogicUnity.CrossRepo.MainMeasNf
