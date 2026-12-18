import LogicUnity.CrossRepo.DotBuchholzReferenceCompare
import LogicUnity.CrossRepo.O14Gain2Exact

/-!
# CONE: Exact Level-1 Reflection Lower Bound (`howardThreshold ≤ index (level 1)`) and ε-Closure of Buchholz Cut Levels

Advances `ROADMAP.md` Active target `CONE` (disjoint from `2026-12-17-1854-cone-buchholz-levels.md`,
which establishes `index (level 0) = ε_0` and the upper bound `index (level 1) ≤ howardThreshold`).

Main results proved unconditionally in ZFC:
1. **Additive decomposition and principality in `DotBuchholzReference.Cut`**:
   `index ⟨x :: xs, _⟩ = index ⟨[x], _⟩ + index ⟨xs, _⟩`, and `index ⟨[x], _⟩` is additively
   principal (`IsPrincipal (· + ·)`).
2. **ε-closure of `D_0`-terms with non-zero tail**:
   For every valid nonempty `t` whose elements all satisfy `OrdIdx.fin 0 < x.ord` and
   `IsOTP (.D (.fin 0) t)`, `O6Gain2.E (index ⟨[.D (.fin 0) t], _⟩)`. In particular,
   `O6Gain2.E (index (level n))` for every `n : ℕ`.
3. **Order-preserving semantic valuation `val1` on `OT(2)` (`Term.SubscriptsLt (.fin 2)`)**:
   Maps `OT(2)` strictly monotonically into `< O13Gain2.band 1` (`ε_(Ω + 1)`), agreeing with
   `index` on `Cut` elements `< level 1`, and surjective onto `O13Gain2.Hull a ∩ Iio (band 1)`
   for every `a = index ⟨[.D (.fin 0) B], _⟩ ≤ index (level 1)` with `E a` (preserving `AllD0Lt B`).
4. **Uniform Reflection Theorem at `OT(2)` and Exact Level-1 Lower Bound**:
   For every valid `w ∈ OT(2)` ending in `.D (.fin 1) s` with `IsOTP (.D (.fin 0) w)`,
   `O13Gain2.Reflect (index ⟨[.D (.fin 0) w], _⟩) (val1 s)`. Consequently,
   `O13Gain2.Reflect (index (level 1)) (O13Gain2.band 1)` and
   `howardThreshold ≤ index (level 1)`.
5. **Strict Level-2 Separation**:
   `level_strictMono : StrictMono (fun n => index (level n))` and
   `howardThreshold_lt_index_level2 : howardThreshold < index (level 2)`.
-/

namespace LogicUnity.CrossRepo.ConeBuchholzLower

open Ordinal Order Relation
open LogicUnity.CrossRepo
open LogicUnity.CrossRepo.DotBuchholzReferenceSource
open LogicUnity.CrossRepo.DotBuchholzReference
open LogicUnity.CrossRepo.O6Gain2
open LogicUnity.CrossRepo.O13Gain2
open LogicUnity.CrossRepo.O14Gain2
open scoped Ordinal

abbrev O := Ordinal.{0}

/-! ### Section 1: Countability, `Cut` Order, Additive Decomposition, and Principality -/

section CutArithmetic

mutual
private def encP : PTerm → ℕ
  | .D u as => Nat.pair (match u with | .fin n => n + 1 | .omega => 0) (encT as)

private def encT : Term → ℕ
  | [] => 0
  | x :: xs => Nat.pair (encP x) (encT xs) + 1
end

private theorem enc_inj_aux : ∀ n,
    (∀ a b : PTerm, a.wt ≤ n → encP a = encP b → a = b) ∧
    (∀ a b : Term, Term.wt a ≤ n → encT a = encT b → a = b) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun a _ h => by cases a; simp [PTerm.wt] at h, fun a b h he => ?_⟩
    cases a with
    | nil =>
      cases b with
      | nil => rfl
      | cons _ _ => simp [encT] at he
    | cons _ _ => simp [Term.wt] at h
  | succ n ih =>
    constructor
    · intro a b h he
      cases a with | D u as =>
      cases b with | D v bs =>
      simp only [PTerm.wt] at h
      simp only [encP] at he
      have h1 := congrArg (fun k => (Nat.unpair k).1) he
      have h2 := congrArg (fun k => (Nat.unpair k).2) he
      simp only [Nat.unpair_pair] at h1 h2
      have huv : u = v := by
        cases u <;> cases v <;> simp at h1 ⊢
        omega
      rw [huv, ih.2 as bs (by omega) h2]
    · intro a b h he
      cases a with
      | nil =>
        cases b with
        | nil => rfl
        | cons _ _ => simp [encT] at he
      | cons x xs =>
        cases b with
        | nil => simp [encT] at he
        | cons y ys =>
          simp only [Term.wt] at h
          simp only [encT] at he
          have he' : Nat.pair (encP x) (encT xs) = Nat.pair (encP y) (encT ys) := by omega
          have h1 := congrArg (fun k => (Nat.unpair k).1) he'
          have h2 := congrArg (fun k => (Nat.unpair k).2) he'
          simp only [Nat.unpair_pair] at h1 h2
          rw [ih.1 x y (by omega) h1, ih.2 xs ys (by omega) h2]

instance : Countable PTerm :=
  ⟨encP, fun a b h => (enc_inj_aux (max a.wt b.wt)).1 a b (le_max_left _ _) h⟩

theorem index_lt_iff {a b : Cut} : index a < index b ↔ CutLt a b :=
  Ordinal.typein_lt_typein CutLt

theorem index_le_iff {a b : Cut} : index a ≤ index b ↔ TLE a.val b.val := by
  constructor
  · intro h
    rcases CutLt.trichotomy a b with hlt | rfl | hgt
    · exact Or.inl hlt
    · exact Or.inr rfl
    · exact False.elim (h.not_gt (index_lt_iff.mpr hgt))
  · rintro (hlt | heq)
    · exact (index_lt_iff.mpr hlt).le
    · have : a = b := Subtype.ext heq
      rw [this]

theorem index_injective {a b : Cut} (h : index a = index b) : a = b :=
  Subtype.ext (TLE_antisymm (index_le_iff.mp h.le) (index_le_iff.mp h.ge))

theorem index_surj {a : Cut} {α : O} (h : α < index a) :
    ∃ c : Cut, CutLt c a ∧ index c = α := by
  obtain ⟨c, hc⟩ := Ordinal.typein_surj CutLt (h.trans (Ordinal.typein_lt_type CutLt a))
  exact ⟨c, index_lt_iff.mp (by rwa [index, hc]), hc⟩

theorem index_lt_omega_one (a : Cut) : index a < Ω := by
  haveI : Countable Cut :=
    ⟨fun c => encT c.val, fun c₁ c₂ h => Subtype.ext
      ((enc_inj_aux (max (Term.wt c₁.val) (Term.wt c₂.val))).2 c₁.val c₂.val (le_max_left _ _) h)⟩
  have hlt : index a < DotBuchholzReference.O := Ordinal.typein_lt_type CutLt a
  have hO : DotBuchholzReference.O < Ω := by
    rw [DotBuchholzReference.O, Cardinal.lt_omega_iff_card_lt, Ordinal.card_type,
      Cardinal.lt_aleph_one_iff]
    exact Cardinal.mk_le_aleph0
  exact hlt.trans hO

def zeroCut : Cut := ⟨[], trivial, TLT_nil_cons _ _⟩

theorem index_zeroCut : index zeroCut = 0 := by
  apply le_antisymm _ (zero_le (a := index zeroCut))
  by_contra! hpos
  obtain ⟨c, hlt, _⟩ := index_surj hpos
  exact not_TLT_nil c.val hlt

theorem isOT_append {p q : Term} (hp : IsOT p) (hq : IsOT q)
    (hge : ∀ x ∈ p, ∀ y ∈ q, PLE y x) : IsOT (p ++ q) := by
  induction p with
  | nil => exact hq
  | cons x xs ih =>
    refine ⟨hp.1, ih hp.2.1 (fun z hz => hge z (List.mem_cons_of_mem x hz)), fun y hy => ?_⟩
    rcases List.mem_append.mp hy with h1 | h2
    · exact hp.2.2 y h1
    · exact hge x List.mem_cons_self y h2

theorem isOT_prefix {p q : Term} (h : IsOT (p ++ q)) : IsOT p := by
  induction p with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨h.1, ih h.2.1, fun y hy => h.2.2 y (List.mem_append_left q hy)⟩

theorem isOT_suffix {p q : Term} (h : IsOT (p ++ q)) : IsOT q := by
  induction p with
  | nil => exact h
  | cons _ _ ih => exact ih h.2.1

theorem isOT_tail_lt_cons {x : PTerm} {xs : Term} (h : IsOT (x :: xs)) : TLT xs (x :: xs) := by
  induction xs with
  | nil => exact TLT_nil_cons x []
  | cons y ys ih =>
    rcases h.2.2 y List.mem_cons_self with hlt | rfl
    · exact (TLT_cons_cons _ _ _ _).2 (Or.inl hlt)
    · exact (TLT_cons_cons _ _ _ _).2 (Or.inr ⟨rfl,
        ih ⟨h.1, h.2.1.2.1, fun z hz => h.2.2 z (List.mem_cons_of_mem _ hz)⟩⟩)

theorem cut_singleton_of_cons {x : PTerm} {xs : Term} (h : IsOT (x :: xs))
    (hlt : TLT (x :: xs) omegaCut) : IsOT [x] ∧ TLT [x] omegaCut := by
  refine ⟨⟨h.1, trivial, fun _ hm => False.elim (List.not_mem_nil hm)⟩, ?_⟩
  rcases (TLT_cons_cons _ _ _ _).1 hlt with h1 | ⟨rfl, _⟩
  · exact (TLT_cons_cons _ _ _ _).2 (Or.inl h1)
  · exact False.elim (not_TLT_nil xs ((TLT_cons_cons _ _ _ _).1 hlt |>.resolve_left (PLT_irrefl _)).2)

theorem cut_tail_of_cons {x : PTerm} {xs : Term} (h : IsOT (x :: xs))
    (hlt : TLT (x :: xs) omegaCut) : IsOT xs ∧ TLT xs omegaCut :=
  ⟨h.2.1, TLT_trans (isOT_tail_lt_cons h) hlt⟩

/-- Key additive decomposition: `index (x :: xs) = index [x] + index xs`. -/
theorem index_cons {x : PTerm} {xs : Term} (h : IsOT (x :: xs)) (hlt : TLT (x :: xs) omegaCut) :
    index ⟨x :: xs, h, hlt⟩ =
      index ⟨[x], (cut_singleton_of_cons h hlt).1, (cut_singleton_of_cons h hlt).2⟩ +
      index ⟨xs, (cut_tail_of_cons h hlt).1, (cut_tail_of_cons h hlt).2⟩ := by
  have hx1 : IsOT [x] ∧ TLT [x] omegaCut := cut_singleton_of_cons h hlt
  let a₁ : Cut := ⟨[x], hx1.1, hx1.2⟩
  have hmain : ∀ (b : Cut), (∀ y ∈ b.val, PLE y x) →
      ∀ (hb : IsOT (x :: b.val)) (hblt : TLT (x :: b.val) omegaCut),
      index ⟨x :: b.val, hb, hblt⟩ = index a₁ + index b := by
    intro b
    refine cut_wf.induction (C := fun b => (∀ y ∈ b.val, PLE y x) →
      ∀ (hb : IsOT (x :: b.val)) (hblt : TLT (x :: b.val) omegaCut),
      index ⟨x :: b.val, hb, hblt⟩ = index a₁ + index b) b fun b ih hple hb hblt => ?_
    apply le_antisymm
    · -- `index ⟨x :: b.val, _⟩ ≤ index a₁ + index b`
      apply le_of_not_gt; intro hgt
      obtain ⟨c, hclt, hceq⟩ := index_surj hgt
      -- Actually, simpler: show every `c < x :: b.val` has `index c < index a₁ + index b`!
      -- Wait: `hgt` says `index a₁ + index b < index ⟨x :: b.val, _⟩`, so `c` has `index c = index a₁ + index b`!
      rcases CutLt.trichotomy c a₁ with hc1 | rfl | hc1
      · exact (index_lt_iff.mpr hc1).not_ge (hceq ▸ le_self_add)
      · have h0 : index b = 0 := by
          have : index a₁ + index b = index a₁ + 0 := by simpa using hceq.symm
          exact add_left_cancel this
        have hb0 : b = zeroCut := index_injective (h0.trans index_zeroCut.symm)
        have hlt_self : TLT [x] [x] := by
          change TLT [x] (x :: b.val) at hclt
          have : b.val = [] := congrArg Subtype.val hb0
          rwa [this] at hclt
        exact TLT_irrefl _ hlt_self
      · -- `a₁ < c < x :: b.val`, so `c.val = x :: ys` with `ys < b.val`
        obtain ⟨ys, hcv⟩ := prefix_of_TLE_of_TLT_append (p := [x]) (q := b.val) (Or.inl hc1) hclt
        simp only [List.singleton_append] at hcv
        have hys_lt : TLT ys b.val := by
          change TLT c.val (x :: b.val) at hclt
          rw [hcv, TLT_cons_cons] at hclt
          exact (hclt.resolve_left (PLT_irrefl x)).2
        have hys_ot : IsOT ys := (hcv ▸ c.2.1).2.1
        have hys_cut : TLT ys omegaCut := TLT_trans hys_lt b.2.2
        have hys_ple : ∀ z ∈ ys, PLE z x := (hcv ▸ c.2.1).2.2
        let y : Cut := ⟨ys, hys_ot, hys_cut⟩
        have hy_lt : CutLt y b := hys_lt
        have hce : c = ⟨x :: ys, hcv ▸ c.2.1, hcv ▸ c.2.2⟩ := Subtype.ext hcv
        have hind := ih y hy_lt hys_ple (hcv ▸ c.2.1) (hcv ▸ c.2.2)
        rw [← hce, hceq] at hind
        have : index b = index y := add_left_cancel hind
        exact (index_lt_iff.mpr hy_lt).ne this.symm
    · -- `index a₁ + index b ≤ index ⟨x :: b.val, _⟩`
      apply le_of_not_gt; intro hgt
      have hge1 : index a₁ ≤ index ⟨x :: b.val, hb, hblt⟩ := by
        apply index_le_iff.mpr
        change TLE [x] (x :: b.val)
        cases b.val with
        | nil => exact Or.inr rfl
        | cons u us => exact Or.inl ((TLT_cons_cons _ _ _ _).2 (Or.inr ⟨rfl, TLT_nil_cons u us⟩))
      let δ := index ⟨x :: b.val, hb, hblt⟩ - index a₁
      have hδ_add : index a₁ + δ = index ⟨x :: b.val, hb, hblt⟩ :=
        Ordinal.add_sub_cancel_of_le hge1
      have hδ_lt : δ < index b := by
        rw [← add_lt_add_iff_left (index a₁), hδ_add]; exact hgt
      obtain ⟨c, hclt, hceq⟩ := index_surj hδ_lt
      have hc_ple : ∀ z ∈ c.val, PLE z x := by
        cases hcv : c.val with
        | nil => intro z hz; simp at hz
        | cons u us =>
          cases hbv : b.val with
          | nil =>
            change TLT c.val b.val at hclt
            rw [hbv] at hclt
            exact False.elim (not_TLT_nil _ hclt)
          | cons v vs =>
            intro z hz
            have huv : PLE u v := by
              change TLT c.val b.val at hclt
              rw [hcv, hbv, TLT_cons_cons] at hclt
              rcases hclt with h1 | ⟨rfl, _⟩
              · exact Or.inl h1
              · exact Or.inr rfl
            have hvx : PLE v x := hple v (hbv ▸ List.mem_cons_self)
            have hzu : PLE z u := by
              rcases List.mem_cons.mp hz with rfl | hzus
              · exact PLE_refl z
              · exact (hcv ▸ c.2.1).2.2 z hzus
            exact PLE_trans hzu (PLE_trans huv hvx)
      have hc_ot : IsOT (x :: c.val) := ⟨h.1, c.2.1, hc_ple⟩
      have hc_lt : TLT (x :: c.val) (x :: b.val) := (TLT_cons_cons _ _ _ _).2 (Or.inr ⟨rfl, hclt⟩)
      have hc_cut : TLT (x :: c.val) omegaCut := TLT_trans hc_lt hblt
      have hind := ih c hclt hc_ple hc_ot hc_cut
      rw [hceq, hδ_add] at hind
      have hlt_ord : index ⟨x :: c.val, hc_ot, hc_cut⟩ < index ⟨x :: b.val, hb, hblt⟩ :=
        index_lt_iff.mpr hc_lt
      exact hlt_ord.ne hind
  exact hmain ⟨xs, (cut_tail_of_cons h hlt).1, (cut_tail_of_cons h hlt).2⟩ h.2.2 h hlt

/-- Repeating a principal term `n` times in `Cut` multiplies its index by `n`. -/
theorem index_replicate {x : PTerm} (hx_ot : IsOT [x]) (hx_lt : TLT [x] omegaCut) (n : ℕ) :
    ∃ (h : IsOT (List.replicate n x)) (hlt : TLT (List.replicate n x) omegaCut),
      index ⟨List.replicate n x, h, hlt⟩ = index ⟨[x], hx_ot, hx_lt⟩ * (n : O) := by
  induction n with
  | zero =>
    refine ⟨trivial, TLT_nil_cons _ _, ?_⟩
    simpa [zeroCut] using index_zeroCut
  | succ n ih =>
    obtain ⟨hn_ot, hn_lt, hn_eq⟩ := ih
    have hs_ot : IsOT (x :: List.replicate n x) :=
      ⟨hx_ot.1, hn_ot, fun y hy => by rw [List.eq_of_mem_replicate hy]; exact PLE_refl x⟩
    have hs_lt : TLT (x :: List.replicate n x) omegaCut := by
      rcases (TLT_cons_cons _ _ _ _).1 hx_lt with h1 | ⟨rfl, h2⟩
      · exact (TLT_cons_cons _ _ _ _).2 (Or.inl h1)
      · exact False.elim (not_TLT_nil _ h2)
    refine ⟨hs_ot, hs_lt, ?_⟩
    have hcomm : ∀ (α : O) (k : ℕ), α + α * (k : O) = α * (k : O) + α := by
      intro α k
      induction k with
      | zero => simp
      | succ k ihk => rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, ihk]
    change index ⟨x :: List.replicate n x, hs_ot, hs_lt⟩ = _
    rw [index_cons hs_ot hs_lt, hn_eq, Nat.cast_succ, mul_add, mul_one, hcomm]

/-- If `PLT q p` for principal terms in `Cut`, then `index [q] * ω ≤ index [p]`. -/
theorem index_singleton_mul_omega_le {q p : PTerm}
    (hq_ot : IsOT [q]) (hq_lt : TLT [q] omegaCut)
    (hp_ot : IsOT [p]) (hp_lt : TLT [p] omegaCut) (hqp : PLT q p) :
    index ⟨[q], hq_ot, hq_lt⟩ * ω ≤ index ⟨[p], hp_ot, hp_lt⟩ := by
  have hsup : index ⟨[q], hq_ot, hq_lt⟩ * ω = ⨆ n : ℕ, index ⟨[q], hq_ot, hq_lt⟩ * (n : O) := by
    rw [← Ordinal.iSup_natCast,
      Order.IsNormal.map_iSup (isNormal_mul_right (by
        have hpos : (0 : O) < index ⟨[q], hq_ot, hq_lt⟩ := by
          rw [← index_zeroCut]; exact index_lt_iff.mpr (TLT_nil_cons q [])
        exact hpos)) Ordinal.bddAbove_of_small]
  rw [hsup]
  refine Ordinal.iSup_le fun n => ?_
  obtain ⟨hn_ot, hn_lt, hn_eq⟩ := index_replicate hq_ot hq_lt n
  rw [← hn_eq]
  refine (index_lt_iff.mpr ?_).le
  cases n with
  | zero => exact TLT_nil_cons p []
  | succ k => exact (TLT_cons_cons _ _ _ _).2 (Or.inl hqp)

/-- Every singleton `Cut` term has additively principal index (`IsPrincipal (· + ·)`). -/
theorem index_singleton_isPrincipal_add {p : PTerm} (hp_ot : IsOT [p]) (hp_lt : TLT [p] omegaCut) :
    IsPrincipal (· + ·) (index ⟨[p], hp_ot, hp_lt⟩) := by
  intro α β hα hβ
  obtain ⟨a, ha_lt, ha_eq⟩ := index_surj hα
  obtain ⟨b, hb_lt, hb_eq⟩ := index_surj hβ
  have hbound : ∀ c : Cut, c.val ≠ [] → CutLt c ⟨[p], hp_ot, hp_lt⟩ →
      ∃ q : PTerm, ∃ hq_ot : IsOT [q], ∃ hq_lt : TLT [q] omegaCut,
        PLT q p ∧ index c ≤ index ⟨[q], hq_ot, hq_lt⟩ * (c.val.length : O) := by
    intro c hc_ne hc
    cases hcv : c.val with
    | nil => exact False.elim (hc_ne hcv)
    | cons q qs =>
      have hqp : PLT q p := by
        change TLT c.val [p] at hc
        rw [hcv, TLT_cons_cons] at hc
        rcases hc with h1 | ⟨rfl, h2⟩
        · exact h1
        · exact False.elim (not_TLT_nil qs h2)
      have hq := cut_singleton_of_cons (hcv ▸ c.2.1) (hcv ▸ c.2.2)
      refine ⟨q, hq.1, hq.2, hqp, ?_⟩
      obtain ⟨hr_ot, hr_lt, hr_eq⟩ := index_replicate hq.1 hq.2 c.val.length
      rw [← hcv, ← hr_eq]
      apply index_le_iff.mpr
      have hle_rep : ∀ (l : Term), (∀ z ∈ l, PLE z q) → TLE l (List.replicate l.length q) := by
        intro l hl
        induction l with
        | nil => exact Or.inr rfl
        | cons u us ih =>
          rw [List.length_cons, List.replicate_succ]
          rcases hl u List.mem_cons_self with hlt | rfl
          · exact Or.inl ((TLT_cons_cons _ _ _ _).2 (Or.inl hlt))
          · rcases ih (fun z hz => hl z (List.mem_cons_of_mem u hz)) with hlt | heq
            · exact Or.inl ((TLT_cons_cons _ _ _ _).2 (Or.inr ⟨rfl, hlt⟩))
            · exact Or.inr (congrArg (u :: ·) heq)
      exact hle_rep c.val (by
        intro z hz
        rw [hcv] at hz
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact PLE_refl z
        · exact (hcv ▸ c.2.1).2.2 z hzs)
  rcases eq_or_ne a.val [] with ha0 | ha_ne
  · have : α = 0 := by rw [← ha_eq]; exact (congrArg index (Subtype.ext ha0)).trans index_zeroCut
    change α + β < _
    rw [this, zero_add]; exact hβ
  rcases eq_or_ne b.val [] with hb0 | hb_ne
  · have : β = 0 := by rw [← hb_eq]; exact (congrArg index (Subtype.ext hb0)).trans index_zeroCut
    change α + β < _
    rw [this, add_zero]; exact hα
  obtain ⟨q₁, hq₁_ot, hq₁_lt, hq₁p, ha_le⟩ := hbound a ha_ne ha_lt
  obtain ⟨q₂, hq₂_ot, hq₂_lt, hq₂p, hb_le⟩ := hbound b hb_ne hb_lt
  -- Pick `q = max q₁ q₂` under `PLT`
  have hmax : ∃ q : PTerm, ∃ hq_ot : IsOT [q], ∃ hq_lt : TLT [q] omegaCut,
      PLT q p ∧ index ⟨[q₁], hq₁_ot, hq₁_lt⟩ ≤ index ⟨[q], hq_ot, hq_lt⟩ ∧
      index ⟨[q₂], hq₂_ot, hq₂_lt⟩ ≤ index ⟨[q], hq_ot, hq_lt⟩ := by
    rcases PLT_trichotomy q₁ q₂ with h12 | rfl | h21
    · exact ⟨q₂, hq₂_ot, hq₂_lt, hq₂p,
        (index_lt_iff.mpr (show CutLt ⟨[q₁], hq₁_ot, hq₁_lt⟩ ⟨[q₂], hq₂_ot, hq₂_lt⟩ from
          (TLT_cons_cons _ _ _ _).2 (Or.inl h12))).le, le_rfl⟩
    · exact ⟨q₁, hq₁_ot, hq₁_lt, hq₁p, le_rfl, le_rfl⟩
    · exact ⟨q₁, hq₁_ot, hq₁_lt, hq₁p, le_rfl,
        (index_lt_iff.mpr (show CutLt ⟨[q₂], hq₂_ot, hq₂_lt⟩ ⟨[q₁], hq₁_ot, hq₁_lt⟩ from
          (TLT_cons_cons _ _ _ _).2 (Or.inl h21))).le⟩
  obtain ⟨q, hq_ot, hq_lt, hqp, h1, h2⟩ := hmax
  let q_idx := index ⟨[q], hq_ot, hq_lt⟩
  have hq_pos : (0 : O) < q_idx := by
    rw [← index_zeroCut]; exact index_lt_iff.mpr (TLT_nil_cons q [])
  calc α + β = index a + index b := by rw [ha_eq, hb_eq]
    _ ≤ q_idx * (a.val.length : O) + q_idx * (b.val.length : O) :=
      add_le_add (ha_le.trans (mul_le_mul_left h1 _)) (hb_le.trans (mul_le_mul_left h2 _))
    _ = q_idx * ((a.val.length + b.val.length : ℕ) : O) := by rw [← mul_add, Nat.cast_add]
    _ < q_idx * ω := (isNormal_mul_right hq_pos).strictMono (natCast_lt_omega0 _)
    _ ≤ index ⟨[p], hp_ot, hp_lt⟩ := index_singleton_mul_omega_le hq_ot hq_lt hp_ot hp_lt hqp

end CutArithmetic

/-! ### Section 2: ε-Closure of `D_0`-Terms with Positive-Order Tail -/

section EpsilonClosure

/-- Leading prefix of elements with `OrdIdx.fin 0 < x.ord`. -/
def nonZeroPrefix : Term → Term
  | [] => []
  | x :: xs => if OrdIdx.fin 0 < x.ord then x :: nonZeroPrefix xs else []

/-- Remainder after `nonZeroPrefix`. -/
def zeroSuffix : Term → Term
  | [] => []
  | x :: xs => if OrdIdx.fin 0 < x.ord then zeroSuffix xs else x :: xs

theorem nonZeroPrefix_append_zeroSuffix (t : Term) :
    nonZeroPrefix t ++ zeroSuffix t = t := by
  induction t with
  | nil => rfl
  | cons x xs ih =>
    unfold nonZeroPrefix zeroSuffix
    split_ifs <;> simp [ih]

theorem nonZeroPrefix_ord_pos (t : Term) :
    ∀ x ∈ nonZeroPrefix t, OrdIdx.fin 0 < x.ord := by
  induction t with
  | nil => intro x hx; simp [nonZeroPrefix] at hx
  | cons x xs ih =>
    unfold nonZeroPrefix
    split_ifs with h
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hys
      · exact h
      · exact ih y hys
    · intro y hy; simp at hy

theorem zeroSuffix_ord_zero {t : Term} (ht : IsOT t) :
    ∀ x ∈ zeroSuffix t, x.ord = .fin 0 := by
  induction t with
  | nil => intro x hx; simp [zeroSuffix] at hx
  | cons x xs ih =>
    unfold zeroSuffix
    split_ifs with h
    · exact ih ht.2.1
    · intro y hy
      have hx0 : x.ord = .fin 0 := by
        cases hxo : x.ord with
        | fin n =>
          cases n with
          | zero => rfl
          | succ k => exact False.elim (h (by rw [hxo]; exact (OrdIdx.fin_lt_fin 0 (k + 1)).2 (by omega)))
        | omega => exact False.elim (h (by rw [hxo]; exact OrdIdx.fin_lt_omega 0))
      have hy_le : y.ord ≤ x.ord := by
        rcases List.mem_cons.mp hy with rfl | hys
        · exact OrdIdx.le_refl _
        · exact ord_le_of_PLE (ht.2.2 y hys)
      rw [hx0] at hy_le
      cases hyo : y.ord with
      | fin n =>
        rw [hyo] at hy_le
        rcases hy_le with hlt | heq
        · exact False.elim (by have := (OrdIdx.fin_lt_fin n 0).1 hlt; omega)
        · exact heq
      | omega =>
        rw [hyo] at hy_le
        rcases hy_le with hlt | heq
        · exact False.elim (OrdIdx.not_omega_lt _ hlt)
        · cases heq

theorem nonZeroPrefix_mono {a b : Term} (ha : IsOT a) (hb : IsOT b) (h : TLE a b) :
    TLE (nonZeroPrefix a) (nonZeroPrefix b) := by
  induction a generalizing b with
  | nil =>
    cases nonZeroPrefix b with
    | nil => exact Or.inr rfl
    | cons y ys => exact Or.inl (TLT_nil_cons y ys)
  | cons x xs ih =>
    cases b with
    | nil =>
      rcases h with hlt | heq
      · exact False.elim (not_TLT_nil _ hlt)
      · exact False.elim (List.cons_ne_nil _ _ heq)
    | cons y ys =>
      unfold nonZeroPrefix
      split_ifs with hx hy hy
      · rcases h with hlt | heq
        · rw [TLT_cons_cons] at hlt
          rcases hlt with hxy | ⟨rfl, hxs⟩
          · exact Or.inl ((TLT_cons_cons _ _ _ _).2 (Or.inl hxy))
          · rcases ih ha.2.1 hb.2.1 (Or.inl hxs) with h1 | h2
            · exact Or.inl ((TLT_cons_cons _ _ _ _).2 (Or.inr ⟨rfl, h1⟩))
            · exact Or.inr (congrArg (x :: ·) h2)
        · injection heq with hxy hxs; subst hxy; subst hxs; exact Or.inr rfl
      · exfalso
        have hxy : PLE x y := by
          rcases h with hlt | heq
          · rw [TLT_cons_cons] at hlt
            rcases hlt with h1 | ⟨rfl, _⟩
            · exact Or.inl h1
            · exact Or.inr rfl
          · exact Or.inr (List.cons.inj heq).1
        have hord := ord_le_of_PLE hxy
        exact hy (by
          rcases hord with h1 | h2
          · exact OrdIdx.lt_trans hx h1
          · exact h2 ▸ hx)
      · exact Or.inl (TLT_nil_cons y _)
      · exact Or.inr rfl

theorem tlt_append_of_pos_tail {p x t : Term}
    (ht_pos : ∀ z ∈ t, OrdIdx.fin 0 < z.ord)
    (hx_zero : ∀ z ∈ x, z.ord = .fin 0)
    (hpt : TLT p t) : TLT (p ++ x) t := by
  induction p generalizing t with
  | nil =>
    cases t with
    | nil => exact False.elim (not_TLT_nil _ hpt)
    | cons z zs =>
      cases x with
      | nil => exact TLT_nil_cons z zs
      | cons y ys =>
        refine (TLT_cons_cons _ _ _ _).2 (Or.inl (PLT_of_ord_lt ?_))
        rw [hx_zero y List.mem_cons_self]
        exact ht_pos z List.mem_cons_self
  | cons u us ih =>
    cases t with
    | nil => exact False.elim (not_TLT_nil _ hpt)
    | cons z zs =>
      rw [List.cons_append, TLT_cons_cons]
      rw [TLT_cons_cons] at hpt
      rcases hpt with huz | ⟨rfl, hus⟩
      · exact Or.inl huz
      · exact Or.inr ⟨rfl, ih (fun w hw => ht_pos w (List.mem_cons_of_mem u hw)) hus⟩

/-- Every valid nonempty `t` with all elements of positive order (`OrdIdx.fin 0 < z.ord`)
yields an ε-number `E (index ⟨[.D (.fin 0) t], _⟩)`. -/
theorem E_index_D0_of_pos_tail {t : Term} (ht_ne : t ≠ [])
    (ht_pos : ∀ z ∈ t, OrdIdx.fin 0 < z.ord)
    (h_ot : IsOT [.D (.fin 0) t]) (h_lt : TLT [.D (.fin 0) t] omegaCut) :
    E (index ⟨[.D (.fin 0) t], h_ot, h_lt⟩) := by
  let topCut : Cut := ⟨[.D (.fin 0) t], h_ot, h_lt⟩
  let α : O := index topCut
  change ω ^ α = α
  refine le_antisymm ?_ (right_le_opow α one_lt_omega0)
  -- It suffices to show `∀ β < α, ω ^ β < α` (since `ω ^ α = ⨆ β < α, ω ^ β`? No,
  -- `isNormal_opow` gives `ω ^ α ≤ α` if `∀ β < α, ω ^ β < α` and `α` is a limit!).
  have hlt_all : ∀ β < α, ω ^ β < α := by
    intro β hβ
    obtain ⟨c, hc_lt, hc_eq⟩ := index_surj hβ
    rw [← hc_eq]
    cases hcv : c.val with
    | nil =>
      have hc0 : index c = 0 := (congrArg index (Subtype.ext hcv)).trans index_zeroCut
      rw [hc0, opow_zero]
      -- `1 = index [D 0 []] < index [D 0 t]` since `[] < t`
      have h1_ot : IsOT [.D (.fin 0) []] := by simp [IsOT, IsOTP, Term.G]
      have h1_lt : TLT [.D (.fin 0) []] [.D (.fin 0) t] := by
        refine (TLT_cons_cons _ _ _ _).2 (Or.inl ((PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, ?_⟩)))
        cases t with
        | nil => exact False.elim (ht_ne rfl)
        | cons z zs => exact TLT_nil_cons z zs
      have h1_cut : TLT [.D (.fin 0) []] omegaCut := TLT_trans h1_lt h_lt
      have h0_lt_1 : (0 : O) < index ⟨[.D (.fin 0) []], h1_ot, h1_cut⟩ := by
        rw [← index_zeroCut]; exact index_lt_iff.mpr (TLT_nil_cons _ _)
      have h1_le : (1 : O) ≤ index ⟨[.D (.fin 0) []], h1_ot, h1_cut⟩ :=
        Order.one_le_iff_pos.mpr h0_lt_1
      exact h1_le.trans_lt (index_lt_iff.mpr h1_lt)
    | cons x₀ xs₀ =>
      -- `x₀` must be `.D (.fin 0) a₁` with `a₁ < t`
      have hx₀_ord : x₀.ord = .fin 0 := by
        have hfin := (finite_subscripts_iff c.2.1).1 c.2.2
        have : Term.ord (x₀ :: xs₀) = .fin 0 := hcv ▸ hfin.1
        exact this
      cases hx₀ : x₀ with | D u a₁ =>
      have hu0 : u = .fin 0 := by simpa [hx₀, PTerm.ord] using hx₀_ord
      subst hu0
      have ha₁_lt_t : TLT a₁ t := by
        change TLT c.val [.D (.fin 0) t] at hc_lt
        rw [hcv, hx₀, TLT_cons_cons] at hc_lt
        rcases hc_lt with h1 | ⟨heq, h2⟩
        · rw [PLT_iff] at h1
          exact (h1.resolve_left (OrdIdx.lt_irrefl _)).2
        · exact False.elim (not_TLT_nil xs₀ h2)
      have ha₁_otp : IsOTP (.D (.fin 0) a₁) := by
        have : IsOT (.D (.fin 0) a₁ :: xs₀) := hx₀ ▸ hcv ▸ c.2.1
        exact this.1
      let p := nonZeroPrefix a₁
      let q := zeroSuffix a₁
      have hpq : p ++ q = a₁ := nonZeroPrefix_append_zeroSuffix a₁
      have hp_ot : IsOT p := isOT_prefix (hpq.symm ▸ ha₁_otp.1)
      have hq_ot : IsOT q := isOT_suffix (hpq.symm ▸ ha₁_otp.1)
      have hp_pos : ∀ z ∈ p, OrdIdx.fin 0 < z.ord := nonZeroPrefix_ord_pos a₁
      have hq_zero : ∀ z ∈ q, z.ord = .fin 0 := zeroSuffix_ord_zero ha₁_otp.1
      have hp_lt_t : TLT p t := by
        have hp_le_a₁ : TLE p a₁ := by
          rw [← hpq]
          cases q with
          | nil => rw [List.append_nil]; exact Or.inr rfl
          | cons y ys => exact Or.inl (TLT_append_left (List.cons_ne_nil y ys))
        rcases hp_le_a₁ with h1 | h2
        · exact TLT_trans h1 ha₁_lt_t
        · exact h2 ▸ ha₁_lt_t
      have hq_lt_x₀ : TLT q [.D (.fin 0) a₁] := by
        cases hqv : q with
        | nil => exact TLT_nil_cons _ _
        | cons y ys =>
          have hy0 : y.ord = .fin 0 := hq_zero y (hqv ▸ List.mem_cons_self)
          cases hy : y with | D v b =>
          have hv0 : v = .fin 0 := by simpa [hy, PTerm.ord] using hy0
          subst hv0
          have hb_mem : b ∈ Term.G (.fin 0) a₁ := by
            rw [← hpq, Term.G_append, hqv, hy]
            exact List.mem_append_right _ (by simp [Term.G, PTerm.G])
          have hb_lt : TLT b a₁ := ha₁_otp.2 b hb_mem
          exact (TLT_cons_cons _ _ _ _).2 (Or.inl ((PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, hb_lt⟩)))
      have hq_lt_c : TLT q c.val := by
        have hx₀_le_c : TLE [.D (.fin 0) a₁] c.val := by
          rw [hcv, hx₀]
          cases xs₀ with
          | nil => exact Or.inr rfl
          | cons z zs => exact Or.inl ((TLT_cons_cons _ _ _ _).2 (Or.inr ⟨rfl, TLT_nil_cons z zs⟩))
        rcases hx₀_le_c with h1 | h2
        · exact TLT_trans hq_lt_x₀ h1
        · exact h2 ▸ hq_lt_x₀
      let qCut : Cut := ⟨q, hq_ot, TLT_trans hq_lt_c c.2.2⟩
      -- Slice predicate: `q ≤ x` and every `D_0 u` in `x` has `nonZeroPrefix u ≤ p`.
      let InSlice (x : Cut) : Prop :=
        TLE q x.val ∧ ∀ z ∈ x.val, ∀ u, z = .D (.fin 0) u → TLE (nonZeroPrefix u) p
      have hcut_all_zero : ∀ (x : Cut), ∀ z ∈ x.val, z.ord = .fin 0 := by
        intro x z hz
        cases hxv : x.val with
        | nil => simp [hxv] at hz
        | cons y ys =>
          have hy0 : y.ord = .fin 0 := by
            have hfin := (finite_subscripts_iff x.2.1).1 x.2.2
            have : Term.ord (y :: ys) = .fin 0 := hxv ▸ hfin.1
            exact this
          have hz_le : z.ord ≤ y.ord := by
            rw [hxv] at hz
            rcases List.mem_cons.mp hz with rfl | hys
            · exact OrdIdx.le_refl _
            · exact ord_le_of_PLE ((hxv ▸ x.2.1).2.2 z hys)
          rw [hy0] at hz_le
          cases hzo : z.ord with
          | fin n =>
            rw [hzo] at hz_le
            rcases hz_le with hlt | heq
            · exact False.elim (by have := (OrdIdx.fin_lt_fin n 0).1 hlt; omega)
            · exact heq
          | omega =>
            rw [hzo] at hz_le
            rcases hz_le with hlt | heq
            · exact False.elim (OrdIdx.not_omega_lt _ hlt)
            · cases heq
      -- Step function `step x = [D 0 (p ++ x.val)]` on `InSlice`
      have hstep_valid : ∀ (x : Cut), InSlice x →
          IsOT [.D (.fin 0) (p ++ x.val)] ∧ TLT [.D (.fin 0) (p ++ x.val)] [.D (.fin 0) t] := by
        intro x hx
        have hpx_ot : IsOT (p ++ x.val) :=
          isOT_append hp_ot x.2.1 fun y₁ hy₁ y₂ hy₂ =>
            Or.inl (PLT_of_ord_lt (by rw [hcut_all_zero x y₂ hy₂]; exact hp_pos y₁ hy₁))
        have hpx_lt_t : TLT (p ++ x.val) t :=
          tlt_append_of_pos_tail ht_pos (hcut_all_zero x) hp_lt_t
        have hpx_G : ∀ d ∈ Term.G (.fin 0) (p ++ x.val), TLT d (p ++ x.val) := by
          intro d hd
          rw [Term.G_append, List.mem_append] at hd
          rcases hd with hdp | hdx
          · have hd_lt_a₁ : TLT d a₁ := ha₁_otp.2 d (by rw [← hpq, Term.G_append]; exact List.mem_append_left _ hdp)
            rw [← hpq] at hd_lt_a₁
            rcases TLE_append_cancel (p := p) hx.1 with h1 | h2
            · exact TLT_trans hd_lt_a₁ h1
            · exact h2 ▸ hd_lt_a₁
          · -- `d ∈ Term.G 0 x.val`: find `z ∈ x.val` with `d ∈ z.G 0`
            have hex : ∃ z ∈ x.val, d ∈ z.G (.fin 0) := by
              have hgen : ∀ l : Term, d ∈ Term.G (.fin 0) l → ∃ z ∈ l, d ∈ z.G (.fin 0) := by
                intro l hl
                induction l with
                | nil => simp [Term.G] at hl
                | cons y ys ih =>
                  simp only [Term.G, List.mem_append] at hl
                  rcases hl with hdy | hdys
                  · exact ⟨y, List.mem_cons_self, hdy⟩
                  · obtain ⟨z, hz, hdz⟩ := ih hdys
                    exact ⟨z, List.mem_cons_of_mem y hz, hdz⟩
              exact hgen x.val hdx
            obtain ⟨z, hz_mem, hdz⟩ := hex
            have hz0 : z.ord = .fin 0 := hcut_all_zero x z hz_mem
            cases hz : z with | D v u =>
            have hv0 : v = .fin 0 := by simpa [hz, PTerm.ord] using hz0
            subst hv0
            have hz_otp : IsOTP (.D (.fin 0) u) := by
              have hmem_ot : ∀ l : Term, IsOT l → ∀ w ∈ l, IsOTP w := by
                intro l hl
                induction l with
                | nil => intro w hw; simp at hw
                | cons y ys ih =>
                  intro w hw
                  rcases List.mem_cons.mp hw with rfl | hys
                  · exact hl.1
                  · exact ih hl.2.1 w hys
              exact hmem_ot x.val x.2.1 (.D (.fin 0) u) (hz ▸ hz_mem)
            have hd_le_u : TLE d u := by
              simp only [hz, PTerm.G, OrdIdx.lt_irrefl, ↓reduceIte, List.mem_cons] at hdz
              rcases hdz with rfl | hdu
              · exact Or.inr rfl
              · exact Or.inl (hz_otp.2 d hdu)
            -- Show `TLT u (p ++ x.val)`!
            have hu_lt : TLT u (p ++ x.val) := by
              let pu := nonZeroPrefix u
              let qu := zeroSuffix u
              have hpu_qu : pu ++ qu = u := nonZeroPrefix_append_zeroSuffix u
              have hpu_le_p : TLE pu p := hx.2 z hz_mem u hz
              rcases hpu_le_p with hpu_lt | hpu_eq
              · rw [← hpu_qu]
                have hqu_zero : ∀ w ∈ qu, w.ord = .fin 0 := zeroSuffix_ord_zero hz_otp.1
                have hlt_p : TLT (pu ++ qu) p := tlt_append_of_pos_tail hp_pos hqu_zero hpu_lt
                cases hxv : x.val with
                | nil => rw [List.append_nil]; exact hlt_p
                | cons _ _ => exact TLT_trans hlt_p (TLT_append_left (List.cons_ne_nil _ _))
              · -- `pu = p`, so `u = p ++ qu`; show `TLT qu x.val`!
                rw [← hpu_qu, hpu_eq]
                apply TLT_append_cancel
                have hqu_lt_z : TLT qu [.D (.fin 0) u] := by
                  cases hquv : qu with
                  | nil => exact TLT_nil_cons _ _
                  | cons y ys =>
                    have hy0 : y.ord = .fin 0 :=
                      zeroSuffix_ord_zero hz_otp.1 y (by change y ∈ qu; rw [hquv]; exact List.mem_cons_self)
                    cases hy : y with | D v' b' =>
                    have hv'0 : v' = .fin 0 := by simpa [hy, PTerm.ord] using hy0
                    subst hv'0
                    have hb'_mem : b' ∈ Term.G (.fin 0) u := by
                      rw [← hpu_qu, Term.G_append, hquv, hy]
                      exact List.mem_append_right _ (by simp [Term.G, PTerm.G])
                    exact (TLT_cons_cons _ _ _ _).2 (Or.inl ((PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, hz_otp.2 b' hb'_mem⟩)))
                have hz_le_x : TLE [.D (.fin 0) u] x.val := by
                  cases hxv : x.val with
                  | nil => simp [hxv] at hz_mem
                  | cons y ys =>
                    have hzy : PLE (.D (.fin 0) u) y := by
                      rw [hxv] at hz_mem
                      rcases List.mem_cons.mp hz_mem with heq | hys
                      · exact Or.inr (hz.symm.trans heq)
                      · exact (hxv ▸ x.2.1).2.2 (.D (.fin 0) u) (hz ▸ hys)
                    rcases hzy with h1 | rfl
                    · exact Or.inl ((TLT_cons_cons _ _ _ _).2 (Or.inl h1))
                    · cases ys with
                      | nil => exact Or.inr rfl
                      | cons _ _ => exact Or.inl ((TLT_cons_cons _ _ _ _).2 (Or.inr ⟨rfl, TLT_nil_cons _ _⟩))
                rcases hz_le_x with h1 | h2
                · exact TLT_trans hqu_lt_z h1
                · exact h2 ▸ hqu_lt_z
            rcases hd_le_u with h1 | rfl
            · exact TLT_trans h1 hu_lt
            · exact hu_lt
        refine ⟨⟨⟨hpx_ot, hpx_G⟩, trivial, fun _ hm => False.elim (List.not_mem_nil hm)⟩, ?_⟩
        exact (TLT_cons_cons _ _ _ _).2 (Or.inl ((PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, hpx_lt_t⟩)))
      -- Transfinite induction: for every `δ` and `x` in `InSlice` with `index qCut + δ ≤ index x`,
      -- `ω ^ δ ≤ index (step x)`.
      have hpow_le : ∀ (δ : O) (x : Cut) (hx : InSlice x),
          index qCut + δ ≤ index x →
          ω ^ δ ≤ index ⟨[.D (.fin 0) (p ++ x.val)], (hstep_valid x hx).1,
            TLT_trans (hstep_valid x hx).2 h_lt⟩ := by
        intro δ
        induction δ using Ordinal.limitRecOn with
        | zero =>
          intro x hx _
          rw [opow_zero]
          have hpos : (0 : O) < index ⟨[.D (.fin 0) (p ++ x.val)], (hstep_valid x hx).1,
              TLT_trans (hstep_valid x hx).2 h_lt⟩ := by
            rw [← index_zeroCut]; exact index_lt_iff.mpr (TLT_nil_cons _ _)
          exact Order.one_le_iff_pos.mpr hpos
        | add_one δ ih =>
          intro x hx hle
          have hlt_x : index qCut + δ < index x :=
            (add_lt_add_iff_left (index qCut)).mpr (lt_add_one δ) |>.trans_le hle
          obtain ⟨y, hy_lt_x, hy_eq⟩ := index_surj hlt_x
          have hy_slice : InSlice y := by
            refine ⟨index_le_iff.mp (hy_eq.symm ▸ le_self_add), fun z hz u hzu => ?_⟩
            cases hxv : x.val with
            | nil =>
              change TLT y.val x.val at hy_lt_x
              rw [hxv] at hy_lt_x
              exact False.elim (not_TLT_nil _ hy_lt_x)
            | cons x₁ xs₁ =>
              have hx₁0 : x₁.ord = .fin 0 := hcut_all_zero x x₁ (hxv ▸ List.mem_cons_self)
              cases hx₁ : x₁ with | D v₁ u₁ =>
              have hv₁0 : v₁ = .fin 0 := by simpa [hx₁, PTerm.ord] using hx₁0
              subst hv₁0
              have hz_le_x₁ : PLE z x₁ := by
                cases hyv : y.val with
                | nil => simp [hyv] at hz
                | cons y₁ ys₁ =>
                  have hy₁_le : PLE y₁ x₁ := by
                    change TLT y.val x.val at hy_lt_x
                    rw [hyv, hxv, TLT_cons_cons] at hy_lt_x
                    rcases hy_lt_x with h1 | ⟨rfl, _⟩
                    · exact Or.inl h1
                    · exact Or.inr rfl
                  have hz_le_y₁ : PLE z y₁ := by
                    rw [hyv] at hz
                    rcases List.mem_cons.mp hz with rfl | hys₁
                    · exact PLE_refl z
                    · exact (hyv ▸ y.2.1).2.2 z hys₁
                  exact PLE_trans hz_le_y₁ hy₁_le
              have hu_le_u₁ : TLE u u₁ := by
                rw [hzu, hx₁] at hz_le_x₁
                rcases hz_le_x₁ with h1 | heq
                · rw [PLT_iff] at h1
                  exact Or.inl ((h1.resolve_left (OrdIdx.lt_irrefl _)).2)
                · injection heq with _ h2; exact Or.inr h2
              have hu_ot : IsOT u := by
                have hmem_ot : ∀ l : Term, IsOT l → ∀ w ∈ l, IsOTP w := by
                  intro l hl
                  induction l with
                  | nil => intro w hw; simp at hw
                  | cons a as iha =>
                    intro w hw
                    rcases List.mem_cons.mp hw with rfl | has
                    · exact hl.1
                    · exact iha hl.2.1 w has
                exact (hmem_ot y.val y.2.1 (.D (.fin 0) u) (hzu ▸ hz)).1
              have hu₁_ot : IsOT u₁ := (hx₁ ▸ (hxv ▸ x.2.1).1).1
              exact TLE_trans (nonZeroPrefix_mono hu_ot hu₁_ot hu_le_u₁)
                (hx.2 x₁ (hxv ▸ List.mem_cons_self) u₁ hx₁)
          have hih := ih y hy_slice hy_eq.ge
          have hstep_lt : PLT (.D (.fin 0) (p ++ y.val)) (.D (.fin 0) (p ++ x.val)) :=
            (PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, TLT_append_cancel hy_lt_x⟩)
          calc ω ^ (δ + 1) = ω ^ δ * ω := opow_add_one ω δ
            _ ≤ index ⟨[.D (.fin 0) (p ++ y.val)], (hstep_valid y hy_slice).1,
                TLT_trans (hstep_valid y hy_slice).2 h_lt⟩ * ω := mul_le_mul_left hih ω
            _ ≤ index ⟨[.D (.fin 0) (p ++ x.val)], (hstep_valid x hx).1,
                TLT_trans (hstep_valid x hx).2 h_lt⟩ :=
              index_singleton_mul_omega_le
                (hstep_valid y hy_slice).1 (TLT_trans (hstep_valid y hy_slice).2 h_lt)
                (hstep_valid x hx).1 (TLT_trans (hstep_valid x hx).2 h_lt) hstep_lt
        | limit l hlim ih =>
          intro x hx hle
          haveI : Nonempty (Set.Iio l) := ⟨⟨0, hlim.pos⟩⟩
          rw [← hlim.iSup_Iio, (isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
          refine Ordinal.iSup_le fun δ => ih δ.1 δ.2 x hx
            ((add_le_add le_rfl δ.2.le).trans hle)
      -- Now form `c₂ = x₀ :: c.val`! It is in `InSlice` and `index qCut + index c ≤ index c₂`!
      have hc₂_ot : IsOT (x₀ :: c.val) := by
        refine ⟨(hcv ▸ c.2.1).1, c.2.1, fun z hz => ?_⟩
        rw [hcv] at hz
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact PLE_refl z
        · exact (hcv ▸ c.2.1).2.2 z hzs
      have hc₂_lt_top : TLT (x₀ :: c.val) [.D (.fin 0) t] :=
        (TLT_cons_cons _ _ _ _).2 (Or.inl (hx₀ ▸ (PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, ha₁_lt_t⟩)))
      let c₂ : Cut := ⟨x₀ :: c.val, hc₂_ot, TLT_trans hc₂_lt_top h_lt⟩
      have hc₂_slice : InSlice c₂ := by
        refine ⟨Or.inl (TLT_trans hq_lt_c (by
          show TLT c.val (x₀ :: c.val)
          exact isOT_tail_lt_cons hc₂_ot)), fun z hz u hzu => ?_⟩
        have hz_le_x₀ : PLE z x₀ := by
          rcases List.mem_cons.mp hz with rfl | hzc
          · exact PLE_refl z
          · exact hc₂_ot.2.2 z hzc
        have hu_le_a₁ : TLE u a₁ := by
          rw [hzu, hx₀] at hz_le_x₀
          rcases hz_le_x₀ with h1 | heq
          · rw [PLT_iff] at h1
            exact Or.inl ((h1.resolve_left (OrdIdx.lt_irrefl _)).2)
          · injection heq with _ h2; exact Or.inr h2
        have hu_ot : IsOT u := by
          have hmem_ot : ∀ l : Term, IsOT l → ∀ w ∈ l, IsOTP w := by
            intro l hl
            induction l with
            | nil => intro w hw; simp at hw
            | cons a as iha =>
              intro w hw
              rcases List.mem_cons.mp hw with rfl | has
              · exact hl.1
              · exact iha hl.2.1 w has
          exact (hmem_ot (x₀ :: c.val) hc₂_ot (.D (.fin 0) u) (hzu ▸ hz)).1
        exact nonZeroPrefix_mono hu_ot ha₁_otp.1 hu_le_a₁
      have hq_le_x₀ : index qCut ≤ index ⟨[x₀], (cut_singleton_of_cons hc₂_ot c₂.2.2).1,
          (cut_singleton_of_cons hc₂_ot c₂.2.2).2⟩ :=
        index_le_iff.mpr (Or.inl (hx₀ ▸ hq_lt_x₀))
      have hc₂_ge : index qCut + index c ≤ index c₂ := by
        have heq := index_cons hc₂_ot c₂.2.2
        have hc_eq' : (⟨c.val, (cut_tail_of_cons hc₂_ot c₂.2.2).1,
            (cut_tail_of_cons hc₂_ot c₂.2.2).2⟩ : Cut) = c := rfl
        rw [hc_eq'] at heq
        exact (add_le_add hq_le_x₀ le_rfl).trans_eq heq.symm
      exact (hpow_le (index c) c₂ hc₂_slice hc₂_ge).trans_lt
        (index_lt_iff.mpr (hstep_valid c₂ hc₂_slice).2)
  -- Conclude `ω ^ α ≤ α` from `∀ β < α, ω ^ β < α`!
  have hα_pos : 0 < α := by
    rw [← index_zeroCut]; exact index_lt_iff.mpr (TLT_nil_cons _ _)
  have h1_lt_α : (1 : O) < α := by
    simpa [opow_zero] using hlt_all 0 hα_pos
  have hα_lim : IsSuccLimit α := by
    rw [Order.isSuccLimit_iff]
    refine ⟨not_isMin_iff.mpr ⟨0, hα_pos⟩, fun β hβ => ?_⟩
    exact hβ.2 (lt_add_one β) (index_singleton_isPrincipal_add h_ot h_lt hβ.1 h1_lt_α)
  haveI : Nonempty (Set.Iio α) := ⟨⟨0, hα_pos⟩⟩
  calc ω ^ α = ω ^ (⨆ β : Set.Iio α, β.1) := by rw [hα_lim.iSup_Iio]
    _ = ⨆ β : Set.Iio α, ω ^ β.1 :=
      (isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small
    _ ≤ α := Ordinal.iSup_le fun β => (hlt_all β.1 β.2).le

/-- Every Buchholz cut level `level n` has ε-number index (`E (index (level n))`). -/
theorem E_index_level (n : ℕ) : E (index (level n)) :=
  E_index_D0_of_pos_tail (List.cons_ne_nil _ _)
    (fun z hz => by
      simp only [List.mem_singleton] at hz; subst hz
      exact (OrdIdx.fin_lt_fin 0 (n + 1)).2 (Nat.succ_pos n))
    (level_valid n) (level_lt_cut n)

end EpsilonClosure

/-! ### Section 3: `OT(2)`, Semantic Valuation `val1`, `maxD0Arg`, and Hull Surjectivity -/

section OT2Valuation

open scoped Classical

lemma subscriptsLt_append {u : OrdIdx} {s t : Term} :
    Term.SubscriptsLt u (s ++ t) ↔ Term.SubscriptsLt u s ∧ Term.SubscriptsLt u t := by
  induction s with
  | nil => simp [Term.SubscriptsLt]
  | cons x xs ih => simp [Term.SubscriptsLt, ih, and_assoc]

lemma tlt_of_tlt_of_tle {a b c : Term} (h1 : TLT a b) (h2 : TLE b c) : TLT a c :=
  h2.elim (TLT_trans h1) (· ▸ h1)

lemma subscriptsLt_mono {u v : OrdIdx} (huv : ∀ w : OrdIdx, w < u → w < v) :
    (∀ x : PTerm, PTerm.SubscriptsLt u x → PTerm.SubscriptsLt v x) ∧
    (∀ t : Term, Term.SubscriptsLt u t → Term.SubscriptsLt v t) := by
  have hp : ∀ x : PTerm, PTerm.SubscriptsLt u x → PTerm.SubscriptsLt v x := by
    intro x
    induction x using PTerm.rec (motive_2 := fun t => Term.SubscriptsLt u t → Term.SubscriptsLt v t) with
    | D w a iha =>
      intro h
      exact ⟨huv w h.1, iha h.2⟩
    | nil => exact trivial
    | cons y ys ihy ihys =>
      rename_i h
      exact ⟨ihy h.1, ihys h.2⟩
  refine ⟨hp, fun t => ?_⟩
  induction t with
  | nil => intro _; exact trivial
  | cons y ys ih => intro h; exact ⟨hp y h.1, ih h.2⟩

lemma subscriptsLt_lt_D {u : OrdIdx} {t : Term} (ht : Term.SubscriptsLt u t) :
    TLT t [.D u []] := by
  cases t with
  | nil => exact TLT_nil_cons _ _
  | cons x xs =>
    cases x with
    | D v a =>
      have hv : v < u := ht.1.1
      exact (TLT_cons_cons _ _ _ _).2 (Or.inl ((PLT_iff _ _ _ _).2 (Or.inl hv)))

lemma subscriptsLt_fin2_lt_omegaCut {t : Term} (ht : Term.SubscriptsLt (.fin 2) t) :
    TLT [.D (.fin 0) t] omegaCut := by
  have hω : Term.SubscriptsLt .omega t :=
    (subscriptsLt_mono (fun w hw => OrdIdx.lt_trans hw (OrdIdx.fin_lt_omega 2))).2 t ht
  exact (TLT_cons_cons _ _ _ _).2 (Or.inl ((PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, subscriptsLt_lt_D hω⟩)))

lemma pterm_G_zero_eq (v : OrdIdx) (a : Term) :
    PTerm.G (.fin 0) (.D v a) = a :: Term.G (.fin 0) a := by
  simp only [PTerm.G]
  have hnot : ¬ (v < .fin 0) := by
    cases v with
    | fin n => rw [OrdIdx.fin_lt_fin]; omega
    | omega => intro h; cases h
  simp [hnot]

lemma subscriptsLt_of_G0_aux {u : OrdIdx} :
    ∀ x : PTerm, IsOTP x → PLT x (.D u []) →
      (∀ c ∈ PTerm.G (.fin 0) x, TLT c [.D u []]) → PTerm.SubscriptsLt u x := by
  intro x
  induction x using PTerm.rec (motive_2 := fun t =>
      IsOT t → TLT t [.D u []] →
      (∀ c ∈ Term.G (.fin 0) t, TLT c [.D u []]) → Term.SubscriptsLt u t) with
  | D v a iha =>
    intro hx hlt hG
    have hv : v < u := by
      rw [PLT_iff] at hlt
      rcases hlt with h1 | ⟨_, h2⟩
      · exact h1
      · exact False.elim (not_TLT_nil a h2)
    have ha_lt : TLT a [.D u []] :=
      hG a (by rw [pterm_G_zero_eq]; exact List.mem_cons_self)
    have ha_G : ∀ c ∈ Term.G (.fin 0) a, TLT c [.D u []] :=
      fun c hc => hG c (by rw [pterm_G_zero_eq]; exact List.mem_cons_of_mem a hc)
    exact ⟨hv, iha hx.1 ha_lt ha_G⟩
  | nil => exact trivial
  | cons y ys ihy ihys =>
    rename_i ht hlt hG
    have hy_lt : PLT y (.D u []) := by
      rw [TLT_cons_cons] at hlt
      rcases hlt with h1 | ⟨_, h2⟩
      · exact h1
      · exact False.elim (not_TLT_nil ys h2)
    exact ⟨ihy ht.1 hy_lt (fun c hc => hG c (List.mem_append_left _ hc)),
      ihys ht.2.1 (TLT_trans (isOT_tail_lt_cons ht) hlt)
        (fun c hc => hG c (List.mem_append_right _ hc))⟩

lemma subscriptsLt_of_G0 {u : OrdIdx} :
    ∀ t : Term, IsOT t → TLT t [.D u []] →
      (∀ c ∈ Term.G (.fin 0) t, TLT c [.D u []]) → Term.SubscriptsLt u t := by
  intro t
  induction t with
  | nil => intro _ _ _; exact trivial
  | cons y ys ihys =>
    intro ht hlt hG
    have hy_lt : PLT y (.D u []) := by
      rw [TLT_cons_cons] at hlt
      rcases hlt with h1 | ⟨_, h2⟩
      · exact h1
      · exact False.elim (not_TLT_nil ys h2)
    exact ⟨subscriptsLt_of_G0_aux y ht.1 hy_lt (fun c hc => hG c (List.mem_append_left _ hc)),
      ihys ht.2.1 (TLT_trans (isOT_tail_lt_cons ht) hlt)
        (fun c hc => hG c (List.mem_append_right _ hc))⟩

lemma subscriptsLt_of_isOTP_D0 {u : OrdIdx} {b : Term}
    (hb : IsOTP (.D (.fin 0) b)) (hlt : TLT b [.D u []]) :
    Term.SubscriptsLt u b :=
  subscriptsLt_of_G0 b hb.1 hlt (fun c hc => TLT_trans (hb.2 c hc) hlt)

lemma subscriptsLt_of_cutLt_level {c : Cut} {n : ℕ} (hlt : CutLt c (level n)) :
    Term.SubscriptsLt (.fin (n + 1)) c.val := by
  have hmain : ∀ t : Term, IsOT t → TLT t [.D (.fin 0) [.D (.fin (n + 1)) []]] →
      Term.SubscriptsLt (.fin (n + 1)) t := by
    intro t
    induction t with
    | nil => intro _ _; exact trivial
    | cons a as iha =>
      intro ht htlt
      have ha_lt : PLT a (.D (.fin 0) [.D (.fin (n + 1)) []]) := by
        rw [TLT_cons_cons] at htlt
        rcases htlt with h1 | ⟨_, h2⟩
        · exact h1
        · exact False.elim (not_TLT_nil as h2)
      refine ⟨?_, iha ht.2.1 (TLT_trans (isOT_tail_lt_cons ht) htlt)⟩
      cases a with
      | D v b =>
        have hv : v = .fin 0 := by
          rw [PLT_iff] at ha_lt
          rcases ha_lt with h1 | ⟨h1, _⟩
          · cases v with
            | fin m => rw [OrdIdx.fin_lt_fin] at h1; omega
            | omega => cases h1
          · exact h1
        subst hv
        have hb_lt : TLT b [.D (.fin (n + 1)) []] := by
          rw [PLT_iff] at ha_lt
          exact (ha_lt.resolve_left (OrdIdx.lt_irrefl _)).2
        exact ⟨(OrdIdx.fin_lt_fin 0 (n + 1)).2 (Nat.succ_pos n),
          subscriptsLt_of_isOTP_D0 ht.1 hb_lt⟩
  exact hmain c.val c.2.1 hlt

def pSize : PTerm → ℕ
  | .D _ a => 1 + tSize a
where
  tSize : Term → ℕ
  | [] => 0
  | x :: xs => pSize x + tSize xs

lemma tSize_cons (x : PTerm) (xs : Term) :
    pSize.tSize (x :: xs) = pSize x + pSize.tSize xs := rfl

lemma pSize_D (u : OrdIdx) (a : Term) :
    pSize (.D u a) = 1 + pSize.tSize a := rfl

lemma pSize_pos (x : PTerm) : 0 < pSize x := by
  cases x; rw [pSize_D]; omega

lemma tle_singleton_cons (x : PTerm) (xs : Term) : TLE [x] (x :: xs) := by
  cases xs with
  | nil => exact Or.inr rfl
  | cons y ys => exact Or.inl ((TLT_cons_cons _ _ _ _).2 (Or.inr ⟨rfl, TLT_nil_cons y ys⟩))

lemma tlt_D1_self : ∀ t : Term, Term.SubscriptsLt (.fin 2) t → TLT t [.D (.fin 1) t] := by
  intro t
  induction hn : pSize.tSize t using Nat.strongRecOn generalizing t with
  | ind n ih =>
    intro ht
    cases t with
    | nil => exact TLT_nil_cons _ _
    | cons x xs =>
      cases x with
      | D v a =>
        have hv : v < .fin 2 := ht.1.1
        cases v with
        | omega => cases hv
        | fin k =>
          rw [OrdIdx.fin_lt_fin] at hv
          have hk : k = 0 ∨ k = 1 := by omega
          rcases hk with rfl | rfl
          · exact (TLT_cons_cons _ _ _ _).2
              (Or.inl ((PLT_iff _ _ _ _).2 (Or.inl ((OrdIdx.fin_lt_fin 0 1).2 (by omega)))))
          · have ha_sz : pSize.tSize a < n := by
              rw [← hn, tSize_cons, pSize_D]; omega
            have ha_sub : Term.SubscriptsLt (.fin 2) a := ht.1.2
            have ha_lt : TLT a [.D (.fin 1) a] := ih (pSize.tSize a) ha_sz a rfl ha_sub
            have ha_lt_t : TLT a (.D (.fin 1) a :: xs) :=
              tlt_of_tlt_of_tle ha_lt (tle_singleton_cons _ _)
            exact (TLT_cons_cons _ _ _ _).2
              (Or.inl ((PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, ha_lt_t⟩)))

lemma isOT_D1 {t : Term} (hot : IsOT t) (hsub : Term.SubscriptsLt (.fin 2) t) :
    IsOT [.D (.fin 1) t] := by
  refine ⟨⟨hot, ?_⟩, trivial, fun _ h => by simp at h⟩
  induction t with
  | nil => intro c hc; simp [Term.G] at hc
  | cons x xs ih =>
    intro c hc
    simp only [Term.G, List.mem_append] at hc
    rcases hc with hcx | hcxs
    · cases x with
      | D v a =>
        have hv : v < .fin 2 := hsub.1.1
        cases v with
        | omega => cases hv
        | fin k =>
          rw [OrdIdx.fin_lt_fin] at hv
          have hk : k = 0 ∨ k = 1 := by omega
          rcases hk with rfl | rfl
          · simp only [PTerm.G] at hcx
            have h01 : OrdIdx.fin 0 < OrdIdx.fin 1 := (OrdIdx.fin_lt_fin 0 1).2 (by omega)
            simp [h01] at hcx
          · simp only [PTerm.G, OrdIdx.lt_irrefl, ↓reduceIte, List.mem_cons] at hcx
            have ha_lt : TLT a (.D (.fin 1) a :: xs) :=
              tlt_of_tlt_of_tle
                (tlt_D1_self a hsub.1.2)
                (tle_singleton_cons _ _)
            rcases hcx with rfl | hca
            · exact ha_lt
            · exact TLT_trans (hot.1.2 c hca) ha_lt
    · exact TLT_trans (ih hot.2.1 hsub.2 c hcxs) (isOT_tail_lt_cons hot)

mutual
  noncomputable def val1P : PTerm → O
    | .D (.fin 0) a =>
        if h : IsOT [.D (.fin 0) a] ∧ TLT [.D (.fin 0) a] omegaCut then
          index ⟨[.D (.fin 0) a], h.1, h.2⟩
        else 0
    | .D (.fin 1) a => ω ^ (Ω + val1 a)
    | _ => 0

  noncomputable def val1 : Term → O
    | [] => 0
    | x :: xs => val1P x + val1 xs
end

lemma val1_append (s t : Term) : val1 (s ++ t) = val1 s + val1 t := by
  induction s with
  | nil => simp [val1]
  | cons x xs ih => simp [val1, ih, add_assoc]

lemma val1_eq_index (c : Cut) : val1 c.val = index c := by
  rcases c with ⟨t, hot, hlt⟩
  induction t with
  | nil =>
    change 0 = index zeroCut
    exact index_zeroCut.symm
  | cons x xs ih =>
    have hx_ot := (cut_singleton_of_cons hot hlt).1
    have hx_lt := (cut_singleton_of_cons hot hlt).2
    have hxs_ot := (cut_tail_of_cons hot hlt).1
    have hxs_lt := (cut_tail_of_cons hot hlt).2
    have hx_d0 : ∃ a, x = .D (.fin 0) a := by
      cases x with
      | D v a =>
        have hv_lt : PLT (.D v a) (.D (.fin 0) [.D .omega []]) := by
          change TLT (.D v a :: xs) [.D (.fin 0) [.D .omega []]] at hlt
          rw [TLT_cons_cons] at hlt
          rcases hlt with h1 | ⟨_, h2⟩
          · exact h1
          · exact False.elim (not_TLT_nil xs h2)
        rw [PLT_iff] at hv_lt
        rcases hv_lt with h1 | ⟨h1, _⟩
        · cases v with
          | fin m => rw [OrdIdx.fin_lt_fin] at h1; omega
          | omega => cases h1
        · exact ⟨a, h1 ▸ rfl⟩
    obtain ⟨a, rfl⟩ := hx_d0
    rw [index_cons hot hlt]
    simp only [val1, val1P, hx_ot, hx_lt, and_self, ↓reduceDIte]
    rw [ih hxs_ot hxs_lt]

lemma omega_lt_band1 : Ω < band 1 := by
  rw [← bandZero]
  exact bandNormal.strictMono (by norm_num : (0 : O) < 1)

lemma val1_lt_band1 :
    (∀ x : PTerm, PTerm.SubscriptsLt (.fin 2) x → val1P x < band 1) ∧
    (∀ t : Term, Term.SubscriptsLt (.fin 2) t → val1 t < band 1) := by
  have hp : ∀ x : PTerm, PTerm.SubscriptsLt (.fin 2) x → val1P x < band 1 := by
    intro x
    induction x using PTerm.rec (motive_2 := fun t => Term.SubscriptsLt (.fin 2) t → val1 t < band 1) with
    | D v a iha =>
      intro hsub
      have hv : v < .fin 2 := hsub.1
      cases v with
      | omega => cases hv
      | fin k =>
        rw [OrdIdx.fin_lt_fin] at hv
        have hk : k = 0 ∨ k = 1 := by omega
        rcases hk with rfl | rfl
        · simp only [val1P]
          split_ifs with h
          · exact (index_lt_omega_one ⟨[.D (.fin 0) a], h.1, h.2⟩).trans omega_lt_band1
          · exact (Ordinal.omega_pos 1).trans omega_lt_band1
        · simp only [val1P]
          exact O6Gain2.pow (bandE 1) (O6Gain2.plus (bandE 1) omega_lt_band1 (iha hsub.2))
    | nil =>
      exact (Ordinal.omega_pos 1).trans omega_lt_band1
    | cons y ys ihy ihys =>
      rename_i hsub
      exact O6Gain2.plus (bandE 1) (ihy hsub.1) (ihys hsub.2)
  refine ⟨hp, fun t => ?_⟩
  induction t with
  | nil => intro _; exact (Ordinal.omega_pos 1).trans omega_lt_band1
  | cons y ys ih =>
    intro ht
    exact O6Gain2.plus (bandE 1) (hp y ht.1) (ih ht.2)

lemma val1P_pos {x : PTerm} (hot : IsOTP x) (hsub : PTerm.SubscriptsLt (.fin 2) x) :
    0 < val1P x := by
  cases x with
  | D v a =>
    have hv : v < .fin 2 := hsub.1
    cases v with
    | omega => cases hv
    | fin k =>
      rw [OrdIdx.fin_lt_fin] at hv
      have hk : k = 0 ∨ k = 1 := by omega
      rcases hk with rfl | rfl
      · have h1 : IsOT [.D (.fin 0) a] := ⟨hot, trivial, fun _ h => by simp at h⟩
        have h2 : TLT [.D (.fin 0) a] omegaCut := subscriptsLt_fin2_lt_omegaCut hsub.2
        simp only [val1P, h1, h2, and_self, ↓reduceDIte]
        rw [← index_zeroCut]
        exact index_lt_iff.mpr (TLT_nil_cons _ _)
      · simp only [val1P]
        exact opow_pos _ omega0_pos

lemma val1P_isPrincipal_add {x : PTerm} (hot : IsOTP x) (hsub : PTerm.SubscriptsLt (.fin 2) x) :
    IsPrincipal (· + ·) (val1P x) := by
  cases x with
  | D v a =>
    have hv : v < .fin 2 := hsub.1
    cases v with
    | omega => cases hv
    | fin k =>
      rw [OrdIdx.fin_lt_fin] at hv
      have hk : k = 0 ∨ k = 1 := by omega
      rcases hk with rfl | rfl
      · have h1 : IsOT [.D (.fin 0) a] := ⟨hot, trivial, fun _ h => by simp at h⟩
        have h2 : TLT [.D (.fin 0) a] omegaCut := subscriptsLt_fin2_lt_omegaCut hsub.2
        simp only [val1P, h1, h2, and_self, ↓reduceDIte]
        exact index_singleton_isPrincipal_add h1 h2
      · simp only [val1P]
        exact isPrincipal_add_omega0_opow _

lemma val1_strictMono_aux :
    ∀ n : ℕ, ∀ s t : Term, pSize.tSize s + pSize.tSize t ≤ n →
      IsOT s → IsOT t →
      Term.SubscriptsLt (.fin 2) s → Term.SubscriptsLt (.fin 2) t →
      TLT s t → val1 s < val1 t := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s t hsz hs_ot ht_ot hs_sub ht_sub hlt
    have hp_mono : ∀ x y : PTerm, pSize x + pSize y ≤ n →
        IsOTP x → IsOTP y →
        PTerm.SubscriptsLt (.fin 2) x → PTerm.SubscriptsLt (.fin 2) y →
        PLT x y → val1P x < val1P y := by
      intro x y hxy hx_ot hy_ot hx_sub hy_sub hxy_lt
      cases x with
      | D u a =>
        cases y with
        | D v b =>
          have hu : u < .fin 2 := hx_sub.1
          have hv : v < .fin 2 := hy_sub.1
          cases u with
          | omega => cases hu
          | fin ku =>
            cases v with
            | omega => cases hv
            | fin kv =>
              rw [OrdIdx.fin_lt_fin] at hu hv
              have hku : ku = 0 ∨ ku = 1 := by omega
              have hkv : kv = 0 ∨ kv = 1 := by omega
              rcases hku with rfl | rfl <;> rcases hkv with rfl | rfl
              · have hx1 : IsOT [.D (.fin 0) a] := ⟨hx_ot, trivial, fun _ h => by simp at h⟩
                have hx2 : TLT [.D (.fin 0) a] omegaCut := subscriptsLt_fin2_lt_omegaCut hx_sub.2
                have hy1 : IsOT [.D (.fin 0) b] := ⟨hy_ot, trivial, fun _ h => by simp at h⟩
                have hy2 : TLT [.D (.fin 0) b] omegaCut := subscriptsLt_fin2_lt_omegaCut hy_sub.2
                simp only [val1P, hx1, hx2, hy1, hy2, and_self, ↓reduceDIte]
                exact index_lt_iff.mpr ((TLT_cons_cons _ _ _ _).2 (Or.inl hxy_lt))
              · have hx1 : IsOT [.D (.fin 0) a] := ⟨hx_ot, trivial, fun _ h => by simp at h⟩
                have hx2 : TLT [.D (.fin 0) a] omegaCut := subscriptsLt_fin2_lt_omegaCut hx_sub.2
                simp only [val1P, hx1, hx2, and_self, ↓reduceDIte]
                calc index ⟨[.D (.fin 0) a], hx1, hx2⟩ < Ω := index_lt_omega_one _
                  _ ≤ Ω + val1 b := le_self_add
                  _ ≤ ω ^ (Ω + val1 b) := right_le_opow _ one_lt_omega0
              · rw [PLT_iff] at hxy_lt
                rcases hxy_lt with h1 | ⟨h1, _⟩
                · rw [OrdIdx.fin_lt_fin] at h1; omega
                · cases h1
              · rw [PLT_iff] at hxy_lt
                have hab : TLT a b := (hxy_lt.resolve_left (OrdIdx.lt_irrefl _)).2
                have hab_sz : pSize.tSize a + pSize.tSize b < n := by
                  simp only [pSize_D] at hxy; omega
                have hval : val1 a < val1 b :=
                  ih (pSize.tSize a + pSize.tSize b) hab_sz a b le_rfl
                    hx_ot.1 hy_ot.1 hx_sub.2 hy_sub.2 hab
                simp only [val1P]
                exact (isNormal_opow one_lt_omega0).strictMono
                  ((isNormal_add_right Ω).strictMono hval)
    cases s with
    | nil =>
      cases t with
      | nil => exact False.elim (not_TLT_nil [] hlt)
      | cons y ys =>
        simp only [val1]
        exact (val1P_pos ht_ot.1 ht_sub.1).trans_le le_self_add
    | cons x xs =>
      cases t with
      | nil => exact False.elim (not_TLT_nil (x :: xs) hlt)
      | cons y ys =>
        rw [TLT_cons_cons] at hlt
        rcases hlt with hxy | ⟨rfl, hxs_lt⟩
        · have hy_princ : IsPrincipal (· + ·) (val1P y) :=
            val1P_isPrincipal_add ht_ot.1 ht_sub.1
          have hxs_lt_y : ∀ l : Term, pSize.tSize l + pSize y ≤ n →
              IsOT l → Term.SubscriptsLt (.fin 2) l →
              (∀ z ∈ l, PLT z y) → val1 l < val1P y := by
            intro l
            induction l with
            | nil =>
              intro _ _ _ _
              exact val1P_pos ht_ot.1 ht_sub.1
            | cons z zs ihz =>
              intro hlsz hl_ot hl_sub hzlt
              have hz_lt : val1P z < val1P y := by
                have hzy_sz : pSize z + pSize y ≤ n := by
                  simp only [tSize_cons] at hlsz; omega
                exact hp_mono z y hzy_sz hl_ot.1 ht_ot.1 hl_sub.1 ht_sub.1
                  (hzlt z List.mem_cons_self)
              have hzs_lt : val1 zs < val1P y :=
                ihz (by simp only [tSize_cons] at hlsz; omega) hl_ot.2.1 hl_sub.2
                  (fun w hw => hzlt w (List.mem_cons_of_mem z hw))
              exact hy_princ hz_lt hzs_lt
          have hall_lt : ∀ z ∈ (x :: xs), PLT z y := by
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hzs
            · exact hxy
            · exact PLT_of_PLE_of_PLT (hs_ot.2.2 z hzs) hxy
          have hsz' : pSize.tSize (x :: xs) + pSize y ≤ n := by
            rw [tSize_cons y ys] at hsz; omega
          exact (hxs_lt_y (x :: xs) hsz' hs_ot hs_sub hall_lt).trans_le le_self_add
        · have hsub_sz : pSize.tSize xs + pSize.tSize ys < n := by
            have hx_pos := pSize_pos x
            simp only [tSize_cons] at hsz; omega
          have hval := ih (pSize.tSize xs + pSize.tSize ys) hsub_sz xs ys le_rfl
            hs_ot.2.1 ht_ot.2.1 hs_sub.2 ht_sub.2 hxs_lt
          simp only [val1]
          exact (isNormal_add_right (val1P x)).strictMono hval

lemma val1_strictMono {s t : Term} (hs_ot : IsOT s) (ht_ot : IsOT t)
    (hs_sub : Term.SubscriptsLt (.fin 2) s) (ht_sub : Term.SubscriptsLt (.fin 2) t)
    (hlt : TLT s t) : val1 s < val1 t :=
  val1_strictMono_aux (pSize.tSize s + pSize.tSize t) s t le_rfl hs_ot ht_ot hs_sub ht_sub hlt

lemma val1P_strictMono {x y : PTerm} (hx_ot : IsOTP x) (hy_ot : IsOTP y)
    (hx_sub : PTerm.SubscriptsLt (.fin 2) x) (hy_sub : PTerm.SubscriptsLt (.fin 2) y)
    (hlt : PLT x y) : val1P x < val1P y := by
  have hx1 : IsOT [x] := ⟨hx_ot, trivial, fun _ h => by simp at h⟩
  have hy1 : IsOT [y] := ⟨hy_ot, trivial, fun _ h => by simp at h⟩
  have hx2 : Term.SubscriptsLt (.fin 2) [x] := ⟨hx_sub, trivial⟩
  have hy2 : Term.SubscriptsLt (.fin 2) [y] := ⟨hy_sub, trivial⟩
  have h := val1_strictMono hx1 hy1 hx2 hy2 ((TLT_cons_cons _ _ _ _).2 (Or.inl hlt))
  simpa [val1] using h

lemma add_eq_right_of_isPrincipal {p a : O} (hp : IsPrincipal (· + ·) p) (ha : a < p) :
    a + p = p := by
  refine le_antisymm ?_ le_add_self
  by_cases hp1 : p ≤ 1
  · have ha0 : a = 0 := Order.lt_one_iff.mp (ha.trans_le hp1)
    rw [ha0, zero_add]
  · have hp1' : 1 < p := lt_of_not_ge hp1
    have hp_lim : IsSuccLimit p := by
      rw [Order.isSuccLimit_iff]
      refine ⟨not_isMin_iff.mpr ⟨0, zero_lt_one.trans hp1'⟩, fun b hb => ?_⟩
      exact hb.2 (lt_add_one b) (hp hb.1 hp1')
    haveI : Nonempty (Set.Iio p) := ⟨⟨0, zero_lt_one.trans hp1'⟩⟩
    calc a + p = a + ⨆ b : Set.Iio p, b.1 := by rw [hp_lim.iSup_Iio]
      _ = ⨆ b : Set.Iio p, a + b.1 :=
        (isNormal_add_right a).map_iSup Ordinal.bddAbove_of_small
      _ ≤ p := Ordinal.iSup_le fun b => (hp ha b.2).le

noncomputable def maxTerm (s t : Term) : Term :=
  if TLT s t then t else s

lemma tle_maxTerm_left (s t : Term) : TLE s (maxTerm s t) := by
  unfold maxTerm; split_ifs with h
  · exact Or.inl h
  · exact Or.inr rfl

lemma tle_maxTerm_right (s t : Term) : TLE t (maxTerm s t) := by
  unfold maxTerm; split_ifs with h
  · exact Or.inr rfl
  · rcases TLT_trichotomy s t with h1 | rfl | h2
    · exact False.elim (h h1)
    · exact Or.inr rfl
    · exact Or.inl h2

lemma maxTerm_lt {s t B : Term} (hs : TLT s B) (ht : TLT t B) : TLT (maxTerm s t) B := by
  unfold maxTerm; split_ifs <;> assumption

lemma maxTerm_isOT {s t : Term} (hs : IsOT s) (ht : IsOT t) : IsOT (maxTerm s t) := by
  unfold maxTerm; split_ifs <;> assumption

lemma maxTerm_subscriptsLt {u : OrdIdx} {s t : Term}
    (hs : Term.SubscriptsLt u s) (ht : Term.SubscriptsLt u t) :
    Term.SubscriptsLt u (maxTerm s t) := by
  unfold maxTerm; split_ifs <;> assumption

mutual
  def PAllD0Lt (B : Term) : PTerm → Prop
    | .D (.fin 0) a => TLT a B ∧ AllD0Lt B a
    | .D _ a => AllD0Lt B a

  def AllD0Lt (B : Term) : Term → Prop
    | [] => True
    | x :: xs => PAllD0Lt B x ∧ AllD0Lt B xs
end

lemma allD0Lt_append {B s t : Term} :
    AllD0Lt B (s ++ t) ↔ AllD0Lt B s ∧ AllD0Lt B t := by
  induction s with
  | nil => simp [AllD0Lt]
  | cons x xs ih => simp [AllD0Lt, ih, and_assoc]

lemma allD0Lt_of_G0_aux {B : Term} :
    ∀ x : PTerm, (∀ c ∈ PTerm.G (.fin 0) x, TLT c B) → PAllD0Lt B x := by
  intro x
  induction x using PTerm.rec (motive_2 := fun t =>
      (∀ c ∈ Term.G (.fin 0) t, TLT c B) → AllD0Lt B t) with
  | D v a iha =>
    intro hG
    have ha_G : ∀ c ∈ Term.G (.fin 0) a, TLT c B :=
      fun c hc => hG c (by rw [pterm_G_zero_eq]; exact List.mem_cons_of_mem a hc)
    have ha_all : AllD0Lt B a := iha ha_G
    cases v with
    | omega => exact ha_all
    | fin k =>
      cases k with
      | zero =>
        exact ⟨hG a (by rw [pterm_G_zero_eq]; exact List.mem_cons_self), ha_all⟩
      | succ _ => exact ha_all
  | nil => exact trivial
  | cons y ys ihy ihys =>
    rename_i hG
    exact ⟨ihy (fun c hc => hG c (List.mem_append_left _ hc)),
      ihys (fun c hc => hG c (List.mem_append_right _ hc))⟩

lemma allD0Lt_of_G0 {B : Term} :
    ∀ t : Term, (∀ c ∈ Term.G (.fin 0) t, TLT c B) → AllD0Lt B t := by
  intro t
  induction t with
  | nil => intro _; exact trivial
  | cons y ys ih =>
    intro hG
    exact ⟨allD0Lt_of_G0_aux y (fun c hc => hG c (List.mem_append_left _ hc)),
      ih (fun c hc => hG c (List.mem_append_right _ hc))⟩

mutual
  noncomputable def pMaxD0Arg : PTerm → Term
    | .D (.fin 0) a => maxTerm a (maxD0Arg a)
    | .D _ a => maxD0Arg a

  noncomputable def maxD0Arg : Term → Term
    | [] => []
    | x :: xs => maxTerm (pMaxD0Arg x) (maxD0Arg xs)
end

lemma maxD0Arg_isOT_both :
    (∀ x : PTerm, IsOTP x → IsOT (pMaxD0Arg x)) ∧
    (∀ t : Term, IsOT t → IsOT (maxD0Arg t)) := by
  have hp : ∀ x : PTerm, IsOTP x → IsOT (pMaxD0Arg x) := by
    intro x
    induction x using PTerm.rec (motive_2 := fun t => IsOT t → IsOT (maxD0Arg t)) with
    | D v a iha =>
      intro hx
      cases v with
      | omega => exact iha hx.1
      | fin k =>
        cases k with
        | zero => exact maxTerm_isOT hx.1 (iha hx.1)
        | succ _ => exact iha hx.1
    | nil => exact trivial
    | cons y ys ihy ihys =>
      rename_i ht
      exact maxTerm_isOT (ihy ht.1) (ihys ht.2.1)
  refine ⟨hp, fun t => ?_⟩
  induction t with
  | nil => intro _; exact trivial
  | cons y ys ih => intro ht; exact maxTerm_isOT (hp y ht.1) (ih ht.2.1)

lemma maxD0Arg_subscriptsLt_both {u : OrdIdx} :
    (∀ x : PTerm, PTerm.SubscriptsLt u x → Term.SubscriptsLt u (pMaxD0Arg x)) ∧
    (∀ t : Term, Term.SubscriptsLt u t → Term.SubscriptsLt u (maxD0Arg t)) := by
  have hp : ∀ x : PTerm, PTerm.SubscriptsLt u x → Term.SubscriptsLt u (pMaxD0Arg x) := by
    intro x
    induction x using PTerm.rec (motive_2 := fun t =>
        Term.SubscriptsLt u t → Term.SubscriptsLt u (maxD0Arg t)) with
    | D v a iha =>
      intro hx
      cases v with
      | omega => exact iha hx.2
      | fin k =>
        cases k with
        | zero => exact maxTerm_subscriptsLt hx.2 (iha hx.2)
        | succ _ => exact iha hx.2
    | nil => exact trivial
    | cons y ys ihy ihys =>
      rename_i ht
      exact maxTerm_subscriptsLt (ihy ht.1) (ihys ht.2)
  refine ⟨hp, fun t => ?_⟩
  induction t with
  | nil => intro _; exact trivial
  | cons y ys ih => intro ht; exact maxTerm_subscriptsLt (hp y ht.1) (ih ht.2)

lemma maxD0Arg_lt_both {B : Term} (hB : B ≠ []) :
    (∀ x : PTerm, PAllD0Lt B x → TLT (pMaxD0Arg x) B) ∧
    (∀ t : Term, AllD0Lt B t → TLT (maxD0Arg t) B) := by
  have hnil : TLT [] B := by
    cases B with
    | nil => exact False.elim (hB rfl)
    | cons b bs => exact TLT_nil_cons b bs
  have hp : ∀ x : PTerm, PAllD0Lt B x → TLT (pMaxD0Arg x) B := by
    intro x
    induction x using PTerm.rec (motive_2 := fun t => AllD0Lt B t → TLT (maxD0Arg t) B) with
    | D v a iha =>
      intro hx
      cases v with
      | omega => exact iha hx
      | fin k =>
        cases k with
        | zero => exact maxTerm_lt hx.1 (iha hx.2)
        | succ _ => exact iha hx
    | nil => exact hnil
    | cons y ys ihy ihys =>
      rename_i ht
      exact maxTerm_lt (ihy ht.1) (ihys ht.2)
  refine ⟨hp, fun t => ?_⟩
  induction t with
  | nil => intro _; exact hnil
  | cons y ys ih => intro ht; exact maxTerm_lt (hp y ht.1) (ih ht.2)

lemma G0_le_maxD0Arg_or_lt_D1 :
    ∀ t : Term, IsOT t → Term.SubscriptsLt (.fin 2) t →
      ∀ c ∈ Term.G (.fin 0) t, TLE c (maxD0Arg t) ∨ TLT c [.D (.fin 1) t] := by
  have hp : ∀ x : PTerm, IsOTP x → PTerm.SubscriptsLt (.fin 2) x →
      ∀ c ∈ PTerm.G (.fin 0) x, TLE c (pMaxD0Arg x) ∨ TLT c [x] := by
    intro x
    induction x using PTerm.rec (motive_2 := fun t =>
        IsOT t → Term.SubscriptsLt (.fin 2) t →
        ∀ c ∈ Term.G (.fin 0) t, TLE c (maxD0Arg t) ∨ TLT c [.D (.fin 1) t]) with
    | D v a iha =>
      intro hx hsub c hc
      rw [pterm_G_zero_eq, List.mem_cons] at hc
      have hv : v < .fin 2 := hsub.1
      cases v with
      | omega => cases hv
      | fin k =>
        rw [OrdIdx.fin_lt_fin] at hv
        have hk : k = 0 ∨ k = 1 := by omega
        rcases hk with rfl | rfl
        · left
          rcases hc with hce | hca
          · rw [hce]; exact tle_maxTerm_left a (maxD0Arg a)
          · exact TLE_trans (Or.inl (hx.2 c hca)) (tle_maxTerm_left a (maxD0Arg a))
        · rcases hc with hce | hca
          · right; rw [hce]; exact tlt_D1_self a hsub.2
          · exact iha hx.1 hsub.2 c hca
    | nil =>
      rename_i hot hsub c hc
      simp [Term.G] at hc
    | cons y ys ihy ihys =>
      rename_i hot hsub c hc
      simp only [Term.G, List.mem_append] at hc
      rcases hc with hcy | hcys
      · rcases ihy hot.1 hsub.1 c hcy with h1 | h2
        · exact Or.inl (TLE_trans h1 (tle_maxTerm_left _ _))
        · right
          exact TLT_trans (tlt_of_tlt_of_tle h2 (tle_singleton_cons y ys))
            (tlt_D1_self (y :: ys) hsub)
      · rcases ihys hot.2.1 hsub.2 c hcys with h1 | h2
        · exact Or.inl (TLE_trans h1 (tle_maxTerm_right _ _))
        · right
          have hys_lt : PLT (.D (.fin 1) ys) (.D (.fin 1) (y :: ys)) :=
            (PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, isOT_tail_lt_cons hot⟩)
          exact TLT_trans h2 ((TLT_cons_cons _ _ _ _).2 (Or.inl hys_lt))
  intro t
  induction t with
  | nil => intro _ _ c hc; simp [Term.G] at hc
  | cons y ys ih =>
    intro hot hsub c hc
    simp only [Term.G, List.mem_append] at hc
    rcases hc with hcy | hcys
    · rcases hp y hot.1 hsub.1 c hcy with h1 | h2
      · exact Or.inl (TLE_trans h1 (tle_maxTerm_left _ _))
      · right
        exact TLT_trans (tlt_of_tlt_of_tle h2 (tle_singleton_cons y ys))
          (tlt_D1_self (y :: ys) hsub)
    · rcases ih hot.2.1 hsub.2 c hcys with h1 | h2
      · exact Or.inl (TLE_trans h1 (tle_maxTerm_right _ _))
      · right
        have hys_lt : PLT (.D (.fin 1) ys) (.D (.fin 1) (y :: ys)) :=
          (PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, isOT_tail_lt_cons hot⟩)
        exact TLT_trans h2 ((TLT_cons_cons _ _ _ _).2 (Or.inl hys_lt))

noncomputable def dropLt (y : PTerm) : Term → Term
  | [] => []
  | x :: xs => if PLT x y then [] else x :: dropLt y xs

lemma dropLt_spec (y : PTerm) :
    ∀ t : Term, IsOT t →
      ∃ rem : Term, t = dropLt y t ++ rem ∧
        (∀ z ∈ dropLt y t, PLE y z) ∧
        (∀ z ∈ rem, PLT z y) := by
  intro t
  induction t with
  | nil =>
    intro _; exact ⟨[], rfl, fun _ h => by simp [dropLt] at h, fun _ h => by simp at h⟩
  | cons x xs ih =>
    intro ht
    unfold dropLt
    split_ifs with hxy
    · refine ⟨x :: xs, rfl, fun _ h => by simp at h, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hxy
      · exact PLT_of_PLE_of_PLT (ht.2.2 z hzs) hxy
    · obtain ⟨rem, heq, hge, hlt⟩ := ih ht.2.1
      refine ⟨rem, congrArg (x :: ·) heq, ?_, hlt⟩
      intro z hz
      rcases List.mem_cons.mp hz with hzx | hzs
      · rw [hzx]
        rcases PLT_trichotomy y x with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr h2
        · exact False.elim (hxy h3)
      · exact hge z hzs

noncomputable def termAdd (t₁ t₂ : Term) : Term :=
  match t₂ with
  | [] => t₁
  | y :: ys => dropLt y t₁ ++ (y :: ys)

lemma termAdd_props {B t₁ t₂ : Term}
    (h1_ot : IsOT t₁) (h2_ot : IsOT t₂)
    (h1_sub : Term.SubscriptsLt (.fin 2) t₁) (h2_sub : Term.SubscriptsLt (.fin 2) t₂)
    (h1_all : AllD0Lt B t₁) (h2_all : AllD0Lt B t₂) :
    IsOT (termAdd t₁ t₂) ∧
    Term.SubscriptsLt (.fin 2) (termAdd t₁ t₂) ∧
    AllD0Lt B (termAdd t₁ t₂) ∧
    val1 (termAdd t₁ t₂) = val1 t₁ + val1 t₂ := by
  cases t₂ with
  | nil =>
    exact ⟨h1_ot, h1_sub, h1_all, by simp [termAdd, val1]⟩
  | cons y ys =>
    obtain ⟨rem, heq, hge, hlt⟩ := dropLt_spec y t₁ h1_ot
    have hpref_ot : IsOT (dropLt y t₁) := isOT_prefix (heq ▸ h1_ot)
    have hrem_ot : IsOT rem := isOT_suffix (heq ▸ h1_ot)
    have hpref_sub : Term.SubscriptsLt (.fin 2) (dropLt y t₁) :=
      (subscriptsLt_append.mp (heq ▸ h1_sub)).1
    have hrem_sub : Term.SubscriptsLt (.fin 2) rem :=
      (subscriptsLt_append.mp (heq ▸ h1_sub)).2
    have hpref_all : AllD0Lt B (dropLt y t₁) :=
      (allD0Lt_append.mp (heq ▸ h1_all)).1
    have hadd_ot : IsOT (dropLt y t₁ ++ (y :: ys)) := by
      refine isOT_append hpref_ot h2_ot fun a ha b hb => ?_
      have hby : PLE b y := by
        rcases List.mem_cons.mp hb with hby_eq | hbys
        · rw [hby_eq]; exact PLE_refl y
        · exact h2_ot.2.2 b hbys
      exact PLE_trans hby (hge a ha)
    have hy_princ : IsPrincipal (· + ·) (val1P y) :=
      val1P_isPrincipal_add h2_ot.1 h2_sub.1
    have hrem_lt_y : val1 rem < val1P y := by
      have haux : ∀ l : Term, IsOT l → Term.SubscriptsLt (.fin 2) l →
          (∀ z ∈ l, PLT z y) → val1 l < val1P y := by
        intro l
        induction l with
        | nil => intro _ _ _; exact val1P_pos h2_ot.1 h2_sub.1
        | cons z zs ihz =>
          intro hl_ot hl_sub hzlt
          exact hy_princ
            (val1P_strictMono hl_ot.1 h2_ot.1 hl_sub.1 h2_sub.1 (hzlt z List.mem_cons_self))
            (ihz hl_ot.2.1 hl_sub.2 (fun w hw => hzlt w (List.mem_cons_of_mem z hw)))
      exact haux rem hrem_ot hrem_sub hlt
    refine ⟨hadd_ot, subscriptsLt_append.mpr ⟨hpref_sub, h2_sub⟩,
      allD0Lt_append.mpr ⟨hpref_all, h2_all⟩, ?_⟩
    show val1 (dropLt y t₁ ++ (y :: ys)) = val1 t₁ + val1 (y :: ys)
    calc val1 (dropLt y t₁ ++ (y :: ys))
        = val1 (dropLt y t₁) + (val1P y + val1 ys) := by rw [val1_append]; rfl
      _ = val1 (dropLt y t₁) + ((val1 rem + val1P y) + val1 ys) := by
          rw [add_eq_right_of_isPrincipal hy_princ hrem_lt_y]
      _ = (val1 (dropLt y t₁) + val1 rem) + (val1P y + val1 ys) := by
          simp only [add_assoc]
      _ = val1 t₁ + val1 (y :: ys) := by
          rw [← val1_append, ← heq]; rfl

lemma val1P_D1_nil : val1P (.D (.fin 1) []) = Ω := by
  simp only [val1P, val1, add_zero]
  rw [← bandZero]
  exact bandE 0

noncomputable def termExpOmega (t : Term) : Term :=
  match t with
  | .D (.fin 1) [] :: rest => [.D (.fin 1) rest]
  | _ => [.D (.fin 1) t]

lemma termExpOmega_props {B t : Term}
    (hot : IsOT t) (hsub : Term.SubscriptsLt (.fin 2) t) (hall : AllD0Lt B t)
    (hge : Ω ≤ val1 t) :
    IsOT (termExpOmega t) ∧
    Term.SubscriptsLt (.fin 2) (termExpOmega t) ∧
    AllD0Lt B (termExpOmega t) ∧
    val1 (termExpOmega t) = ω ^ (val1 t) := by
  cases t with
  | nil =>
    simp only [val1] at hge
    exact False.elim ((Ordinal.omega_pos 1).not_ge hge)
  | cons x xs =>
    cases x with
    | D v a =>
      have hv : v < .fin 2 := hsub.1.1
      cases v with
      | omega => cases hv
      | fin k =>
        rw [OrdIdx.fin_lt_fin] at hv
        have hk : k = 0 ∨ k = 1 := by omega
        rcases hk with rfl | rfl
        · -- Every element of `.D 0 a :: xs` has subscript 0, so `val1 < Ω`, contradicting `Ω ≤ val1`.
          exfalso
          have hlt_omega : ∀ l : Term, IsOT l → Term.SubscriptsLt (.fin 2) l →
              (∀ z ∈ l, ∃ b, z = .D (.fin 0) b) → val1 l < Ω := by
            intro l
            induction l with
            | nil => intro _ _ _; exact Ordinal.omega_pos 1
            | cons z zs ihz =>
              intro hl_ot hl_sub hz0
              obtain ⟨b, rfl⟩ := hz0 z List.mem_cons_self
              have hz_lt : val1P (.D (.fin 0) b) < Ω := by
                simp only [val1P]
                split_ifs with h
                · exact index_lt_omega_one ⟨[.D (.fin 0) b], h.1, h.2⟩
                · exact Ordinal.omega_pos 1
              have hzs_lt : val1 zs < Ω :=
                ihz hl_ot.2.1 hl_sub.2 (fun w hw => hz0 w (List.mem_cons_of_mem _ hw))
              have hΩ_E : E Ω := by rw [← bandZero]; exact bandE 0
              exact O6Gain2.plus hΩ_E hz_lt hzs_lt
          have hall0 : ∀ z ∈ (.D (.fin 0) a :: xs), ∃ b, z = .D (.fin 0) b := by
            intro z hz
            have hle : PLE z (.D (.fin 0) a) := by
              rcases List.mem_cons.mp hz with rfl | hzs
              · exact PLE_refl _
              · exact hot.2.2 z hzs
            cases z with
            | D w b =>
              rcases hle with h1 | heq
              · rw [PLT_iff] at h1
                rcases h1 with hlt | ⟨rfl, _⟩
                · cases w with
                  | fin m => rw [OrdIdx.fin_lt_fin] at hlt; omega
                  | omega => cases hlt
                · exact ⟨b, rfl⟩
              · injection heq with hw _; exact ⟨b, hw ▸ rfl⟩
          exact hge.not_gt (hlt_omega _ hot hsub hall0)
        · cases a with
          | nil =>
            refine ⟨isOT_D1 hot.2.1 hsub.2,
              ⟨⟨(OrdIdx.fin_lt_fin 1 2).2 (by omega), hsub.2⟩, trivial⟩,
              ⟨hall.2, trivial⟩, ?_⟩
            show val1 [.D (.fin 1) xs] = ω ^ val1 (.D (.fin 1) [] :: xs)
            simp only [val1, add_zero, val1P_D1_nil]
            rfl
          | cons y ys =>
            refine ⟨isOT_D1 hot hsub,
              ⟨⟨(OrdIdx.fin_lt_fin 1 2).2 (by omega), hsub⟩, trivial⟩,
              ⟨hall, trivial⟩, ?_⟩
            have hΩ_lt_hd : Ω < val1P (.D (.fin 1) (y :: ys)) := by
              rw [← val1P_D1_nil]
              exact val1P_strictMono (isOT_D1 (t := []) trivial trivial).1 hot.1
                ⟨(OrdIdx.fin_lt_fin 1 2).2 (by omega), trivial⟩ hsub.1
                ((PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, TLT_nil_cons y ys⟩))
            have hhd_princ : IsPrincipal (· + ·) (val1P (.D (.fin 1) (y :: ys))) :=
              val1P_isPrincipal_add hot.1 hsub.1
            have habsorb : Ω + val1 (.D (.fin 1) (y :: ys) :: xs) =
                val1 (.D (.fin 1) (y :: ys) :: xs) := by
              simp only [val1]
              rw [← add_assoc, add_eq_right_of_isPrincipal hhd_princ hΩ_lt_hd]
            show val1 [.D (.fin 1) (.D (.fin 1) (y :: ys) :: xs)] =
              ω ^ val1 (.D (.fin 1) (y :: ys) :: xs)
            change ω ^ (Ω + val1 (.D (.fin 1) (y :: ys) :: xs)) + 0 = _
            rw [add_zero, habsorb]

lemma val1_surj_hull {B : Term}
    (hB_ot : IsOT [.D (.fin 0) B]) (hB_lt : TLT [.D (.fin 0) B] omegaCut)
    (hB_le : TLE [.D (.fin 0) B] (level 1).val)
    (hE : E (index ⟨[.D (.fin 0) B], hB_ot, hB_lt⟩)) :
    ∀ u : O, Hull (index ⟨[.D (.fin 0) B], hB_ot, hB_lt⟩) u → u < band 1 →
      ∃ t : Term, IsOT t ∧ Term.SubscriptsLt (.fin 2) t ∧ AllD0Lt B t ∧ val1 t = u := by
  let aCut : Cut := ⟨[.D (.fin 0) B], hB_ot, hB_lt⟩
  have hold_case : ∀ x : O, x < index aCut →
      ∃ t : Term, IsOT t ∧ Term.SubscriptsLt (.fin 2) t ∧ AllD0Lt B t ∧ val1 t = x := by
    intro x hx
    obtain ⟨c, hc_lt_a, rfl⟩ := index_surj hx
    have hc_lt_l1 : CutLt c (level 1) := tlt_of_tlt_of_tle hc_lt_a hB_le
    have hc_sub : Term.SubscriptsLt (.fin 2) c.val := subscriptsLt_of_cutLt_level hc_lt_l1
    have hc_G0 : ∀ d ∈ Term.G (.fin 0) c.val, TLT d B := by
      have haux : ∀ l : Term, IsOT l → TLT l [.D (.fin 0) B] →
          ∀ d ∈ Term.G (.fin 0) l, TLT d B := by
        intro l
        induction l with
        | nil => intro _ _ d hd; simp [Term.G] at hd
        | cons y ys ih =>
          intro hl_ot hl_lt d hd
          have hy_lt : PLT y (.D (.fin 0) B) := by
            rw [TLT_cons_cons] at hl_lt
            rcases hl_lt with h1 | ⟨_, h2⟩
            · exact h1
            · exact False.elim (not_TLT_nil ys h2)
          simp only [Term.G, List.mem_append] at hd
          rcases hd with hdy | hdys
          · cases y with
            | D v u =>
              have hv : v = .fin 0 := by
                rw [PLT_iff] at hy_lt
                rcases hy_lt with h1 | ⟨h1, _⟩
                · cases v with
                  | fin m => rw [OrdIdx.fin_lt_fin] at h1; omega
                  | omega => cases h1
                · exact h1
              subst hv
              have hu_lt : TLT u B := by
                rw [PLT_iff] at hy_lt
                exact (hy_lt.resolve_left (OrdIdx.lt_irrefl _)).2
              rw [pterm_G_zero_eq, List.mem_cons] at hdy
              rcases hdy with rfl | hdu
              · exact hu_lt
              · exact TLT_trans (hl_ot.1.2 d hdu) hu_lt
          · exact ih hl_ot.2.1 (TLT_trans (isOT_tail_lt_cons hl_ot) hl_lt) d hdys
      exact haux c.val c.2.1 hc_lt_a
    exact ⟨c.val, c.2.1, hc_sub, allD0Lt_of_G0 c.val hc_G0, val1_eq_index c⟩
  have htop_case : ∃ t : Term, IsOT t ∧ Term.SubscriptsLt (.fin 2) t ∧ AllD0Lt B t ∧ val1 t = Ω :=
    ⟨[.D (.fin 1) []], isOT_D1 trivial trivial,
      ⟨⟨(OrdIdx.fin_lt_fin 1 2).2 (by omega), trivial⟩, trivial⟩,
      ⟨trivial, trivial⟩, by simp [val1, val1P_D1_nil]⟩
  intro u hu
  induction hu with
  | old hx => intro _; exact hold_case _ hx
  | top => intro _; exact htop_case
  | new hi =>
    intro hlt1
    have hi0 : _ = (0 : O) := Order.lt_one_iff.mp (bandNormal.strictMono.lt_iff_lt.mp hlt1)
    rw [hi0, bandZero]
    exact htop_case
  | add hx hy ihx ihy =>
    intro hlt1
    obtain ⟨t₁, h1_ot, h1_sub, h1_all, h1_val⟩ := ihx (le_self_add.trans_lt hlt1)
    obtain ⟨t₂, h2_ot, h2_sub, h2_all, h2_val⟩ := ihy (le_add_self.trans_lt hlt1)
    obtain ⟨hot, hsub, hall, hval⟩ :=
      termAdd_props h1_ot h2_ot h1_sub h2_sub h1_all h2_all
    exact ⟨termAdd t₁ t₂, hot, hsub, hall, by rw [hval, h1_val, h2_val]⟩
  | @exp x hx ihx =>
    intro hlt1
    by_cases hxΩ : x < Ω
    · exact hold_case (ω ^ x) (O6Gain2.pow hE (O14Gain2.oldHull hE hx hxΩ))
    · have hxΩ' : Ω ≤ x := le_of_not_gt hxΩ
      obtain ⟨t, hot, hsub, hall, hval⟩ :=
        ihx ((right_le_opow x one_lt_omega0).trans_lt hlt1)
      obtain ⟨hot', hsub', hall', hval'⟩ :=
        termExpOmega_props hot hsub hall (hval.symm ▸ hxΩ')
      exact ⟨termExpOmega t, hot', hsub', hall', by rw [hval', hval]⟩

end OT2Valuation

/-! ### Section 4: Uniform Reflection at `OT(2)` and Exact Level-1 Lower Bound -/

section ReflectionLowerBound

open scoped Classical

lemma maxD0Arg_isOTP_D0_both :
    (∀ x : PTerm, IsOTP x → IsOTP (.D (.fin 0) (pMaxD0Arg x))) ∧
    (∀ t : Term, IsOT t → IsOTP (.D (.fin 0) (maxD0Arg t))) := by
  have hmax : ∀ s t : Term, IsOTP (.D (.fin 0) s) → IsOTP (.D (.fin 0) t) →
      IsOTP (.D (.fin 0) (maxTerm s t)) := by
    intro s t hs ht
    unfold maxTerm; split_ifs <;> assumption
  have hnil : IsOTP (.D (.fin 0) []) := ⟨trivial, fun _ h => by simp [Term.G] at h⟩
  have hp : ∀ x : PTerm, IsOTP x → IsOTP (.D (.fin 0) (pMaxD0Arg x)) := by
    intro x
    induction x using PTerm.rec (motive_2 := fun t => IsOT t → IsOTP (.D (.fin 0) (maxD0Arg t))) with
    | D v a iha =>
      intro hx
      cases v with
      | omega => exact iha hx.1
      | fin k =>
        cases k with
        | zero => exact hmax a (maxD0Arg a) hx (iha hx.1)
        | succ _ => exact iha hx.1
    | nil => exact hnil
    | cons y ys ihy ihys =>
      rename_i ht
      exact hmax _ _ (ihy ht.1) (ihys ht.2.1)
  refine ⟨hp, fun t => ?_⟩
  induction t with
  | nil => intro _; exact hnil
  | cons y ys ih => intro ht; exact hmax _ _ (hp y ht.1) (ih ht.2.1)

lemma tlt_of_tle_of_tlt {a b c : Term} (h1 : TLE a b) (h2 : TLT b c) : TLT a c :=
  h1.elim (fun h => TLT_trans h h2) (· ▸ h2)

lemma tle_append_left (q rem : Term) : TLE q (q ++ rem) := by
  cases rem with
  | nil => simp [TLE]
  | cons z zs =>
    left
    simpa using TLT_append_cancel (p := q) (TLT_nil_cons z zs)

lemma tle_singleton_of_all_ge {p : PTerm} {q : Term} (hge : ∀ z ∈ q, PLE p z) :
    TLE [p] (q ++ [p]) := by
  cases q with
  | nil => exact Or.inr rfl
  | cons z zs =>
    have hpz : PLE p z := hge z List.mem_cons_self
    rcases hpz with hlt | rfl
    · exact Or.inl ((TLT_cons_cons _ _ _ _).2 (Or.inl hlt))
    · cases zs with
      | nil => exact Or.inl ((TLT_cons_cons _ _ _ _).2 (Or.inr ⟨rfl, TLT_nil_cons p []⟩))
      | cons w ws =>
        exact Or.inl ((TLT_cons_cons _ _ _ _).2 (Or.inr ⟨rfl, TLT_nil_cons w (ws ++ [p])⟩))

lemma tlt_append_singleton_of_lt {p : PTerm} :
    ∀ q w : Term, TLT q w →
      (∀ tail : Term, w = q ++ tail → tail ≠ [] → TLT [p] tail) →
      TLT (q ++ [p]) w := by
  intro q
  induction q with
  | nil =>
    intro w hw htail
    have hw_ne : w ≠ [] := by
      intro h; subst h; exact not_TLT_nil [] hw
    exact htail w rfl hw_ne
  | cons a as ih =>
    intro w hw htail
    cases w with
    | nil => exact False.elim (not_TLT_nil (a :: as) hw)
    | cons b bs =>
      rw [TLT_cons_cons] at hw
      rcases hw with hab | ⟨rfl, has_lt⟩
      · exact (TLT_cons_cons _ _ _ _).2 (Or.inl hab)
      · refine (TLT_cons_cons _ _ _ _).2 (Or.inr ⟨rfl, ih bs has_lt ?_⟩)
        intro tail hbs hne
        exact htail tail (by simp [hbs]) hne

lemma tlt_append_singleton_of_ends_gt {p last : PTerm} {q w pre : Term}
    (hw_ot : IsOT w) (hq_lt : TLT q w)
    (hw_eq : w = pre ++ [last]) (hp_lt : PLT p last) :
    TLT (q ++ [p]) w := by
  refine tlt_append_singleton_of_lt q w hq_lt fun tail hwt hne => ?_
  cases tail with
  | nil => exact False.elim (hne rfl)
  | cons y ys =>
    have htail_ot : IsOT (y :: ys) := isOT_suffix (hwt ▸ hw_ot)
    have hlast_mem : last ∈ (y :: ys) := by
      have hgl : (q ++ (y :: ys)).getLast? = (pre ++ [last]).getLast? := by
        rw [← hwt, hw_eq]
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton] at hgl
      exact List.mem_of_getLast? hgl
    have hlast_le_y : PLE last y := by
      rcases List.mem_cons.mp hlast_mem with rfl | hys
      · exact PLE_refl last
      · exact htail_ot.2.2 last hys
    exact (TLT_cons_cons _ _ _ _).2 (Or.inl (PLT_of_PLT_of_PLE hp_lt hlast_le_y))

/-- Given `x < index ⟨[.D 0 B], _⟩` with `B ≠ []`, extracts a witness term `r < B` with
    `IsOTP (.D 0 r)` such that any `w' > r` gives `x < index ⟨[.D 0 w'], _⟩`. -/
lemma witness_arg_of_lt_D0 {B : Term} (hB_ne : B ≠ [])
    (hB_ot : IsOT [.D (.fin 0) B]) (hB_lt : TLT [.D (.fin 0) B] omegaCut)
    {x : O} (hx : x < index ⟨[.D (.fin 0) B], hB_ot, hB_lt⟩) :
    ∃ r : Term, IsOTP (.D (.fin 0) r) ∧ TLT r B ∧
      ∀ (w' : Term) (hw'_ot : IsOT [.D (.fin 0) w']) (hw'_lt : TLT [.D (.fin 0) w'] omegaCut),
        TLT r w' → x < index ⟨[.D (.fin 0) w'], hw'_ot, hw'_lt⟩ := by
  obtain ⟨c, hc_lt, rfl⟩ := index_surj hx
  cases hcv : c.val with
  | nil =>
    refine ⟨[], ⟨trivial, fun _ h => by simp [Term.G] at h⟩, ?_, ?_⟩
    · cases B with
      | nil => exact False.elim (hB_ne rfl)
      | cons b bs => exact TLT_nil_cons b bs
    · intro w' hw'_ot hw'_lt _
      have h0 : c = zeroCut := Subtype.ext hcv
      rw [h0, index_zeroCut]
      rw [← index_zeroCut]
      exact index_lt_iff.mpr (TLT_nil_cons _ _)
  | cons y ys =>
    have hy_lt : PLT y (.D (.fin 0) B) := by
      change TLT c.val [.D (.fin 0) B] at hc_lt
      rw [hcv, TLT_cons_cons] at hc_lt
      rcases hc_lt with h1 | ⟨_, h2⟩
      · exact h1
      · exact False.elim (not_TLT_nil ys h2)
    cases y with
    | D v a =>
      have hv : v = .fin 0 := by
        rw [PLT_iff] at hy_lt
        rcases hy_lt with h1 | ⟨h1, _⟩
        · cases v with
          | fin m => rw [OrdIdx.fin_lt_fin] at h1; omega
          | omega => cases h1
        · exact h1
      subst hv
      have ha_lt : TLT a B := by
        rw [PLT_iff] at hy_lt
        exact (hy_lt.resolve_left (OrdIdx.lt_irrefl _)).2
      have ha_otp : IsOTP (.D (.fin 0) a) := (hcv ▸ c.2.1).1
      refine ⟨a, ha_otp, ha_lt, fun w' hw'_ot hw'_lt ha_lt_w' => ?_⟩
      apply index_lt_iff.mpr
      change TLT c.val [.D (.fin 0) w']
      rw [hcv]
      exact (TLT_cons_cons _ _ _ _).2 (Or.inl ((PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, ha_lt_w'⟩)))

/-- Core reflection witness step: given `B` ending in some `last > .D 1 s'` with
    `[.D 0 B] ≤ level 1`, `s' ∈ OT(2)` with `AllD0Lt B s'`, and `x < index [.D 0 B]`,
    produces `w' = q ++ [.D 1 s'] ∈ OT(2)` with `IsOTP (.D 0 w')` and
    `x < index [.D 0 w'] < index [.D 0 B]`. -/
lemma step_witness_D1 {B s' : Term}
    (hB_ot : IsOT [.D (.fin 0) B]) (hB_lt : TLT [.D (.fin 0) B] omegaCut)
    (hB_le : TLE [.D (.fin 0) B] (level 1).val)
    (hB_ends : ∃ pre last, B = pre ++ [last] ∧ PLT (.D (.fin 1) s') last)
    (hs'_ot : IsOT s') (hs'_sub : Term.SubscriptsLt (.fin 2) s') (hs'_all : AllD0Lt B s')
    {x : O} (hx : x < index ⟨[.D (.fin 0) B], hB_ot, hB_lt⟩) :
    ∃ (w' : Term) (hw'_ot : IsOT w') (hw'_sub : Term.SubscriptsLt (.fin 2) w')
      (hw'_otp : IsOTP (.D (.fin 0) w')),
      (∃ q : Term, w' = q ++ [.D (.fin 1) s']) ∧
      x < index ⟨[.D (.fin 0) w'], ⟨hw'_otp, trivial, fun _ h => by simp at h⟩,
        subscriptsLt_fin2_lt_omegaCut hw'_sub⟩ ∧
      index ⟨[.D (.fin 0) w'], ⟨hw'_otp, trivial, fun _ h => by simp at h⟩,
        subscriptsLt_fin2_lt_omegaCut hw'_sub⟩ <
      index ⟨[.D (.fin 0) B], hB_ot, hB_lt⟩ := by
  obtain ⟨pre, last, hB_eq, hp_lt_last⟩ := hB_ends
  have hB_ne : B ≠ [] := by rw [hB_eq]; simp
  obtain ⟨rx, hrx_otp, hrx_lt_B, hrx_gt⟩ := witness_arg_of_lt_D0 hB_ne hB_ot hB_lt hx
  have hB_le_D2 : TLE B [.D (.fin 2) []] := by
    rcases hB_le with h1 | h2
    · change TLT [.D (.fin 0) B] [.D (.fin 0) [.D (.fin 2) []]] at h1
      rw [TLT_cons_cons] at h1
      rcases h1 with hp | ⟨_, hnil⟩
      · rw [PLT_iff] at hp
        exact Or.inl ((hp.resolve_left (OrdIdx.lt_irrefl _)).2)
      · exact False.elim (not_TLT_nil [] hnil)
    · injection h2 with hhd _
      injection hhd with _ hBeq
      exact Or.inr hBeq
  have hrx_sub : Term.SubscriptsLt (.fin 2) rx :=
    subscriptsLt_of_isOTP_D0 hrx_otp (tlt_of_tlt_of_tle hrx_lt_B hB_le_D2)
  let r := maxTerm rx (maxD0Arg s')
  have hr_otp : IsOTP (.D (.fin 0) r) := by
    unfold r maxTerm; split_ifs
    · exact maxD0Arg_isOTP_D0_both.2 s' hs'_ot
    · exact hrx_otp
  have hr_sub : Term.SubscriptsLt (.fin 2) r :=
    maxTerm_subscriptsLt hrx_sub (maxD0Arg_subscriptsLt_both.2 s' hs'_sub)
  have hr_lt_B : TLT r B :=
    maxTerm_lt hrx_lt_B ((maxD0Arg_lt_both hB_ne).2 s' hs'_all)
  let p := PTerm.D (.fin 1) s'
  let q := dropLt p r
  let w' := q ++ [p]
  obtain ⟨rem, hr_eq, hq_ge, hrem_lt⟩ := dropLt_spec p r hr_otp.1
  have hq_ot : IsOT q := isOT_prefix (hr_eq ▸ hr_otp.1)
  have hq_sub : Term.SubscriptsLt (.fin 2) q := (subscriptsLt_append.mp (hr_eq ▸ hr_sub)).1
  have hp_ot : IsOT [p] := isOT_D1 hs'_ot hs'_sub
  have hp_sub : Term.SubscriptsLt (.fin 2) [p] :=
    ⟨⟨(OrdIdx.fin_lt_fin 1 2).2 (by omega), hs'_sub⟩, trivial⟩
  have hw'_ot : IsOT w' :=
    isOT_append hq_ot hp_ot fun a ha b hb => by
      simp only [List.mem_singleton] at hb; rw [hb]; exact hq_ge a ha
  have hw'_sub : Term.SubscriptsLt (.fin 2) w' :=
    subscriptsLt_append.mpr ⟨hq_sub, hp_sub⟩
  have hr_lt_w' : TLT r w' := by
    rw [hr_eq]
    apply TLT_append_cancel
    cases rem with
    | nil => exact TLT_nil_cons _ _
    | cons z zs =>
      exact (TLT_cons_cons _ _ _ _).2 (Or.inl (hrem_lt z List.mem_cons_self))
  have hp_le_w' : TLE [p] w' := tle_singleton_of_all_ge hq_ge
  have hw'_otp : IsOTP (.D (.fin 0) w') := by
    refine ⟨hw'_ot, fun c hc => ?_⟩
    rw [Term.G_append, List.mem_append] at hc
    rcases hc with hcq | hcp
    · have hc_r : c ∈ Term.G (.fin 0) r := by
        rw [hr_eq, Term.G_append]; exact List.mem_append_left _ hcq
      exact TLT_trans (hr_otp.2 c hc_r) hr_lt_w'
    · simp only [Term.G, List.append_nil] at hcp
      rw [pterm_G_zero_eq, List.mem_cons] at hcp
      rcases hcp with hce | hcs'
      · rw [hce]; exact tlt_of_tlt_of_tle (tlt_D1_self s' hs'_sub) hp_le_w'
      · rcases G0_le_maxD0Arg_or_lt_D1 s' hs'_ot hs'_sub c hcs' with hle_max | hlt_p
        · exact tlt_of_tle_of_tlt (TLE_trans hle_max (tle_maxTerm_right rx (maxD0Arg s'))) hr_lt_w'
        · exact tlt_of_tlt_of_tle hlt_p hp_le_w'
  have hq_lt_B : TLT q B := tlt_of_tle_of_tlt (hr_eq ▸ tle_append_left q rem) hr_lt_B
  have hw'_lt_B : TLT w' B :=
    tlt_append_singleton_of_ends_gt hB_ot.1.1 hq_lt_B hB_eq hp_lt_last
  have hrx_lt_w' : TLT rx w' := tlt_of_tle_of_tlt (tle_maxTerm_left rx (maxD0Arg s')) hr_lt_w'
  have hw'_ot1 : IsOT [.D (.fin 0) w'] := ⟨hw'_otp, trivial, fun _ h => by simp at h⟩
  have hw'_lt1 : TLT [.D (.fin 0) w'] omegaCut := subscriptsLt_fin2_lt_omegaCut hw'_sub
  refine ⟨w', hw'_ot, hw'_sub, hw'_otp, ⟨q, rfl⟩,
    hrx_gt w' hw'_ot1 hw'_lt1 hrx_lt_w',
    index_lt_iff.mpr ((TLT_cons_cons _ _ _ _).2
      (Or.inl ((PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, hw'_lt_B⟩))))⟩

/-- Uniform reflection theorem on `OT(2)`: every valid `w ∈ OT(2)` ending in `.D 1 s`
    with `IsOTP (.D 0 w)` reflects `val1 s`. -/
theorem reflect_of_ends_D1 :
    ∀ u : O, ∀ (w s : Term)
      (hw_ot : IsOT w) (hw_sub : Term.SubscriptsLt (.fin 2) w)
      (hw_otp : IsOTP (.D (.fin 0) w))
      (hs_ot : IsOT s) (hs_sub : Term.SubscriptsLt (.fin 2) s),
      (∃ pre : Term, w = pre ++ [.D (.fin 1) s]) →
      val1 s = u →
      Reflect (index ⟨[.D (.fin 0) w], ⟨hw_otp, trivial, fun _ h => by simp at h⟩,
        subscriptsLt_fin2_lt_omegaCut hw_sub⟩) u := by
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro w s hw_ot hw_sub hw_otp hs_ot hs_sub hw_ends hval_s
    obtain ⟨pre, hw_eq⟩ := hw_ends
    have hw_ot1 : IsOT [.D (.fin 0) w] := ⟨hw_otp, trivial, fun _ h => by simp at h⟩
    have hw_lt1 : TLT [.D (.fin 0) w] omegaCut := subscriptsLt_fin2_lt_omegaCut hw_sub
    have hw_ne : w ≠ [] := by rw [hw_eq]; simp
    have hw_pos : ∀ z ∈ w, OrdIdx.fin 0 < z.ord := by
      intro z hz
      have hlast_le : PLE (.D (.fin 1) s) z := by
        have hmem_last : .D (.fin 1) s ∈ w := by rw [hw_eq]; simp
        -- Every element before or at the last element in an `IsOT` list is ≥ the last element.
        have haux : ∀ l : Term, IsOT l → ∀ last : PTerm, l.getLast? = some last →
            ∀ a ∈ l, PLE last a := by
          intro l
          induction l with
          | nil => intro _ _ h; simp at h
          | cons a as iha =>
            intro hl last hlast b hb
            cases as with
            | nil =>
              simp only [List.getLast?_singleton, Option.some.injEq] at hlast
              simp only [List.mem_singleton] at hb
              rw [hb, hlast]; exact PLE_refl last
            | cons c cs =>
              rw [List.getLast?_cons_cons] at hlast
              rcases List.mem_cons.mp hb with rfl | hbs
              · have hc_ge : PLE last c := iha hl.2.1 last hlast c List.mem_cons_self
                exact PLE_trans hc_ge (hl.2.2 c List.mem_cons_self)
              · exact iha hl.2.1 last hlast b hbs
        have hgl : w.getLast? = some (.D (.fin 1) s) := by
          rw [hw_eq]; simp
        exact haux w hw_ot (.D (.fin 1) s) hgl z hz
      have h01 : OrdIdx.fin 0 < OrdIdx.fin 1 := (OrdIdx.fin_lt_fin 0 1).2 (by omega)
      cases z with
      | D v a =>
        rcases hlast_le with h1 | h2
        · rw [PLT_iff] at h1
          rcases h1 with hlt | ⟨rfl, _⟩
          · exact OrdIdx.lt_trans h01 hlt
          · exact h01
        · injection h2 with hv _; rw [← hv]; exact h01
    have hE : E (index ⟨[.D (.fin 0) w], hw_ot1, hw_lt1⟩) :=
      E_index_D0_of_pos_tail hw_ne hw_pos hw_ot1 hw_lt1
    have hw_le_l1 : TLE [.D (.fin 0) w] (level 1).val :=
      Or.inl ((TLT_cons_cons _ _ _ _).2
        (Or.inl ((PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, subscriptsLt_lt_D hw_sub⟩))))
    rw [Reflect]
    refine ⟨hE, fun u' hu'_lt hu'_hull x hx => ?_⟩
    have hu'_lt_band1 : u' < band 1 :=
      hu'_lt.trans (hval_s ▸ val1_lt_band1.2 s hs_sub)
    obtain ⟨s', hs'_ot, hs'_sub, hs'_all, hs'_val⟩ :=
      val1_surj_hull hw_ot1 hw_lt1 hw_le_l1 hE u' hu'_hull hu'_lt_band1
    have hs'_lt_s : TLT s' s := by
      rcases TLT_trichotomy s' s with h1 | rfl | h2
      · exact h1
      · exact False.elim (hu'_lt.ne (hs'_val.symm.trans hval_s))
      · exact False.elim (hu'_lt.not_gt
          (by rw [← hs'_val, ← hval_s]; exact val1_strictMono hs_ot hs'_ot hs_sub hs'_sub h2))
    have hp_lt : PLT (.D (.fin 1) s') (.D (.fin 1) s) :=
      (PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, hs'_lt_s⟩)
    obtain ⟨w', hw'_ot, hw'_sub, hw'_otp, hw'_ends, hx_lt_b, hb_lt_a⟩ :=
      step_witness_D1 hw_ot1 hw_lt1 hw_le_l1 ⟨pre, .D (.fin 1) s, hw_eq, hp_lt⟩
        hs'_ot hs'_sub hs'_all hx
    exact ⟨_, hx_lt_b, hb_lt_a,
      ih u' hu'_lt w' s' hw'_ot hw'_sub hw'_otp hs'_ot hs'_sub hw'_ends hs'_val⟩

/-- `index (level 1)` reflects `band 1` (`ε_(Ω + 1)`). -/
theorem reflect_level1 : Reflect (index (level 1)) (band 1) := by
  have hE : E (index (level 1)) := E_index_level 1
  rw [Reflect]
  refine ⟨hE, fun u hu_lt hu_hull x hx => ?_⟩
  obtain ⟨s, hs_ot, hs_sub, hs_all, hs_val⟩ :=
    val1_surj_hull (level_valid 1) (level_lt_cut 1) (Or.inr rfl) hE u hu_hull hu_lt
  have hp_lt : PLT (.D (.fin 1) s) (.D (.fin 2) []) :=
    (PLT_iff _ _ _ _).2 (Or.inl ((OrdIdx.fin_lt_fin 1 2).2 (by omega)))
  obtain ⟨w', hw'_ot, hw'_sub, hw'_otp, hw'_ends, hx_lt_b, hb_lt_a⟩ :=
    step_witness_D1 (level_valid 1) (level_lt_cut 1) (Or.inr rfl)
      ⟨[], .D (.fin 2) [], rfl, hp_lt⟩ hs_ot hs_sub hs_all hx
  exact ⟨_, hx_lt_b, hb_lt_a,
    reflect_of_ends_D1 u w' s hw'_ot hw'_sub hw'_otp hs_ot hs_sub hw'_ends hs_val⟩

/-- Exact level-1 lower bound: the Bachmann–Howard ordinal is at most `index (level 1)`. -/
theorem howardThreshold_le_index_level1 : howardThreshold ≤ index (level 1) := by
  rw [← O14Gain2.howard]
  exact csInf_le (OrderBot.bddBelow _)
    ⟨by rw [← index_zeroCut]; exact index_lt_iff.mpr (TLT_nil_cons _ _), reflect_level1⟩

end ReflectionLowerBound

/-! ### Section 5: Strict Level-2 Separation -/

section Level2Separation

/-- Strict monotonicity of `level : ℕ → Cut`. -/
theorem level_strictMono : StrictMono (fun n => index (level n)) :=
  strictMono_nat_of_lt_succ fun n =>
    index_lt_iff.mpr ((TLT_cons_cons _ _ _ _).2
      (Or.inl ((PLT_iff _ _ _ _).2
        (Or.inr ⟨rfl, (TLT_cons_cons _ _ _ _).2
          (Or.inl ((PLT_iff _ _ _ _).2
            (Or.inl ((OrdIdx.fin_lt_fin (n + 1) (n + 2)).2 (Nat.lt_succ_self _)))))⟩))))

/-- Strict separation of `level 2` above the Bachmann–Howard ordinal. -/
theorem howardThreshold_lt_index_level2 : howardThreshold < index (level 2) :=
  howardThreshold_le_index_level1.trans_lt (level_strictMono (by omega : 1 < 2))

end Level2Separation

/-! ### Section 6: Axiom Audit -/

#print axioms index_cons
#print axioms index_singleton_isPrincipal_add
#print axioms E_index_D0_of_pos_tail
#print axioms E_index_level
#print axioms reflect_of_ends_D1
#print axioms reflect_level1
#print axioms howardThreshold_le_index_level1
#print axioms level_strictMono
#print axioms howardThreshold_lt_index_level2

end LogicUnity.CrossRepo.ConeBuchholzLower

