import LogicUnity.CrossRepo.RoadCrossRootMainMeasNfOrd

/-!
# Names of exponents, and sums of seeds as patterns of sums

* `od`: the ordinal of an exponent (o, l) over the seeds 0, 1, …: ω^ω·k + val l, where k = 0 for no seed and k = i + 1 for the seed i. It decides the order
  (`od_lt`), and x ↦ x·ω^(ω^j) adds ω^j (`od_mj`).
* `sb u`: a sum of seeds is a word over ℕ; `sb u` puts the exponent u i for the seed i. For increasing u this keeps normal forms (`nrm_sb`) and the
  order (`cmp_sb`).
-/

namespace LogicUnity.CrossRepo.MainMeasNf
open Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart (W W_pos)
open LogicUnity.CrossRepo.MainMeasCalc (val norm norm_of_dec norm_dec val_norm val_inj val_dl Nm nf nf_idem nlt)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasExp (mj nlt_iff)

set_option autoImplicit false

/-- 0 for no seed, i + 1 for the seed i. -/
def ix (t : Nm ℕ) : ℕ := t.1.elim 0 Nat.succ

/-- **The ordinal of an exponent.** -/
noncomputable def od (t : Nm ℕ) : Ordinal.{0} := V * ix t + val t.2

theorem V_pos : (0 : Ordinal.{0}) < V := opow_pos _ omega0_pos

theorem lexi {p q : ℕ} {a b : Ordinal.{0}} (ha : a < V) (hb : b < V) : V * p + a < V * q + b ↔ p < q ∨ (p = q ∧ a < b) := by
  have go {p q : ℕ} {a : Ordinal.{0}} (b : Ordinal.{0}) (ha : a < V) (l : p < q) : V * p + a < V * q + b := by
    refine lt_of_lt_of_le ((add_lt_add_iff_left _).mpr ha) ?_
    have : V * (p : Ordinal.{0}) + V = V * ((p+1 : ℕ) : Ordinal.{0}) := by rw [Nat.cast_succ, mul_add, mul_one]
    rw [this]
    exact (mul_le_mul_right (Nat.cast_le.mpr l) _).trans le_self_add
  rcases lt_trichotomy p q with l | rfl | l
  · exact iff_of_true (go b ha l) (.inl l)
  · simp
  · exact iff_of_false (go a hb l).asymm (by omega)

/-- **The order of the exponents.** -/
theorem od_lt (t t' : Nm ℕ) : od t < od t' ↔ nlt t t' = true := by
  rw [nlt_iff, od, od, lexi (val_dl _) (val_dl _)]
  obtain ⟨_ | i, l⟩ := t <;> obtain ⟨_ | j, l'⟩ := t' <;> simp [ix]

theorem od_nf (t : Nm ℕ) : od (nf t) = od t := by
  change V * (ix t : Ordinal.{0}) + val (norm t.2) = _
  rw [val_norm]; rfl

theorem od_inj {t t' : Nm ℕ} (n : nf t = t) (n' : nf t' = t') (e : od t = od t') : t = t' := by
  have h1 := (lexi (p := ix t) (q := ix t') (val_dl t.2) (val_dl t'.2)).not.mp (not_lt.mpr e.ge)
  have h2 := (lexi (p := ix t') (q := ix t) (val_dl t'.2) (val_dl t.2)).not.mp (not_lt.mpr e.le)
  push Not at h1 h2
  have i : ix t = ix t' := le_antisymm h2.1 h1.1
  have v : val.{0} t.2 = val t'.2 := le_antisymm (h2.2 i.symm) (h1.2 i)
  have d {t : Nm ℕ} (n : nf t = t) : norm t.2 = t.2 := congrArg Prod.snd n
  refine Prod.ext ?_ ?_
  · obtain ⟨_ | i, l⟩ := t <;> obtain ⟨_ | j, l'⟩ := t' <;> simp_all [ix]
  · rw [← d n, ← d n']
    exact val_inj (norm_dec _) (norm_dec _) (by rw [val_norm, val_norm, v])

theorem nf_mj (j : ℕ) (t : Nm ℕ) : nf (mj j t) = mj j t := nf_idem _

/-- **The maps add ω^j to the exponent.** -/
theorem od_mj (j : ℕ) (t : Nm ℕ) : od (mj j t) = od t + W j := by
  rw [mj, od_nf, od, od, add_assoc]
  congr 1
  change val (t.2 ++ [j]) = _
  rw [val_append, val, val, add_zero]

theorem val_zero {l : List ℕ} : val.{0} l = 0 ↔ l = [] := by
  constructor
  · intro e
    cases l with
    | nil => rfl
    | cons k l => exact absurd e ((W_pos k).trans_le le_self_add).ne'
  · rintro rfl; rfl

/-- The exponents of closed points: a seed or 0. -/
theorem od_dvd (t : Nm ℕ) : V ∣ od t ↔ t.2 = [] := by
  rw [od, ← val_zero]
  constructor
  · intro h
    by_contra c
    exact absurd (le_of_dvd c ((dvd_add_iff (dvd_mul_right _ _)).mp h)) (not_le.mpr (val_dl _))
  · intro e
    rw [e, add_zero]; exact dvd_mul_right _ _

theorem od_zero (t : Nm ℕ) : od t = 0 ↔ t = (none, []) := by
  constructor
  · intro e
    have h2 : t.2 = [] := (od_dvd t).mp (e ▸ dvd_zero _)
    have h1 : V * (ix t : Ordinal.{0}) = 0 := by
      have := e
      rw [od, h2] at this
      exact (add_zero _).symm.trans this
    have h1 := (mul_eq_zero.mp h1).resolve_left V_pos.ne'
    obtain ⟨_ | i, l⟩ := t
    · exact Prod.ext rfl h2
    · exact absurd h1 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i))
  · rintro rfl; simp [od, ix, val]

/-- The next closed exponent. -/
def blk (t : Nm ℕ) : Nm ℕ := (some (ix t), [])

theorem od_blk (t : Nm ℕ) : od (blk t) = V * ((ix t + 1 : ℕ) : Ordinal.{0}) := by
  change V * (ix (blk t) : Ordinal.{0}) + val [] = _
  rw [val, add_zero]; rfl

theorem blk_spec (t : Nm ℕ) : V ∣ od (blk t) ∧ od t < od (blk t) ∧ ∀ e, V ∣ e → od t < e → od (blk t) ≤ e := by
  refine ⟨(od_dvd _).mpr rfl, (od_lt _ _).mpr ?_, ?_⟩
  · obtain ⟨_ | i, l⟩ := t <;> simp [nlt_iff, blk, ix]
  · rintro _ ⟨c, rfl⟩ l
    rw [od_blk]
    refine mul_le_mul_right ?_ _
    rw [Nat.cast_succ]
    refine Order.add_one_le_of_lt (not_le.mp fun k => absurd l (not_lt.mpr ?_))
    exact (mul_le_mul_right k _).trans le_self_add

/-! ### Words -/

/-- A sum of seeds. -/
def Seeds (K : Tm ℕ) : Prop := ∀ t ∈ K, ∃ i, t = (some i, [])

/-- The exponents u for the seeds. -/
def sb (u : ℕ → Nm ℕ) (t : Nm ℕ) : Nm ℕ := t.1.elim t u

/-- Increasing sequences of exponents in normal form. -/
structure Inc (u : ℕ → Nm ℕ) : Prop where
  nf : ∀ i, nf (u i) = u i
  lt : ∀ i j, i < j → nlt (u i) (u j) = true

theorem Inc.strict {u : ℕ → Nm ℕ} (hu : Inc u) : StrictMono fun i => od (u i) := fun i j l => (od_lt _ _).mpr (hu.lt i j l)

theorem Inc.nlt {u : ℕ → Nm ℕ} (hu : Inc u) (i j : ℕ) : nlt (u i) (u j) = nlt ((some i, []) : Nm ℕ) (some j, []) := by
  rw [Bool.eq_iff_iff, ← od_lt, ← od_lt]
  have h : StrictMono fun i => od ((some i, []) : Nm ℕ) := fun i j l => (od_lt _ _).mpr (by simp [nlt_iff, l])
  exact hu.strict.lt_iff_lt.trans h.lt_iff_lt.symm

section
variable {A B : Type*} (lt : A → A → Bool) (lt' : B → B → Bool) (f : A → B) {P : A → Prop} (H : ∀ a b, P a → P b → lt' (f a) (f b) = lt a b)
include H

theorem fold_map : ∀ L : List A, (∀ a ∈ L, P a) → (∀ a ∈ L.foldr (put lt) [], P a) ∧ (L.map f).foldr (put lt') [] = (L.foldr (put lt) []).map f
  | [], _ => ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩
  | a :: L, h => by
    obtain ⟨h1, h2⟩ := fold_map L fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha := h a List.mem_cons_self
    rw [List.map_cons, List.foldr_cons, List.foldr_cons, h2]
    generalize L.foldr (put lt) [] = M at h1
    cases M with
    | nil => exact ⟨fun x hx => by rw [List.mem_singleton.mp hx]; exact ha, rfl⟩
    | cons b M =>
      have hb := h1 b List.mem_cons_self
      simp only [put, List.map_cons, H a b ha hb]
      split
      · exact ⟨h1, rfl⟩
      · exact ⟨fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ ha) (h1 x), rfl⟩

theorem ltG_map : ∀ L L' : List A, (∀ a ∈ L, P a) → (∀ a ∈ L', P a) → ltG lt' (L.map f) (L'.map f) = ltG lt L L'
  | L, [], _, _ => by rw [List.map_nil, ltG_nil, ltG_nil]
  | [], b :: L', _, _ => by rw [List.map_nil, List.map_cons, ltG_nil_cons, ltG_nil_cons]
  | a :: L, b :: L', h, h' => by
    rw [List.map_cons, List.map_cons, Bool.eq_iff_iff, ltG_cons, ltG_cons, H _ _ (h a (by simp)) (h' b (by simp)),
      H _ _ (h' b (by simp)) (h a (by simp)), ltG_map L L' (fun x hx => h x (by simp [hx])) fun x hx => h' x (by simp [hx])]

end

section
variable {u : ℕ → Nm ℕ} (hu : Inc u)
include hu

theorem sb_nlt (a b : Nm ℕ) (ha : ∃ i, a = (some i, [])) (hb : ∃ i, b = (some i, [])) : nlt (sb u a) (sb u b) = nlt a b := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  exact hu.nlt i j

/-- **Putting exponents for the seeds keeps the normal form.** -/
theorem nrm_sb {K : Tm ℕ} (hK : Seeds K) : Seeds (nrm K) ∧ nrm (K.map (sb u)) = (nrm K).map (sb u) := by
  have e1 : K.map nf = K := (List.map_congr_left fun t ht => by obtain ⟨i, rfl⟩ := hK t ht; rfl).trans (List.map_id _)
  have e2 : (K.map (sb u)).map nf = K.map (sb u) := by
    rw [List.map_map]
    refine List.map_congr_left fun t ht => ?_
    obtain ⟨i, rfl⟩ := hK t ht
    exact hu.nf i
  have := fold_map nlt nlt (sb u) (P := fun t => ∃ i, t = (some i, [])) (sb_nlt hu) K hK
  rw [nrm, nrm, e1, e2]
  exact this

theorem cmp_sb {K K' : Tm ℕ} (hK : Seeds K) (hK' : Seeds K') : cmp (K.map (sb u)) (K'.map (sb u)) = cmp K K' := by
  rw [MainMeasSum.cmp, MainMeasSum.cmp, (nrm_sb hu hK).2, (nrm_sb hu hK').2]
  exact ltG_map nlt nlt (sb u) (P := fun t => ∃ i, t = (some i, [])) (sb_nlt hu) _ _ (nrm_sb hu hK).1 (nrm_sb hu hK').1

theorem sb_inj {a b : Nm ℕ} (ha : ∃ i, a = (some i, [])) (hb : ∃ i, b = (some i, [])) (e : sb u a = sb u b) : a = b := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  have : i = j := hu.strict.injective (congrArg od (e : u i = u j))
  rw [this]

theorem map_sb_inj : ∀ {K K' : Tm ℕ}, Seeds K → Seeds K' → (K.map (sb u) = K'.map (sb u) ↔ K = K')
  | [], [], _, _ => by simp
  | [], _ :: _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | a :: K, b :: K', h, h' => by
    rw [List.map_cons, List.map_cons, List.cons.injEq, List.cons.injEq,
      map_sb_inj (fun x hx => h x (by simp [hx])) fun x hx => h' x (by simp [hx])]
    exact and_congr_left fun _ => ⟨sb_inj hu (h a (by simp)) (h' b (by simp)), fun e => e ▸ rfl⟩

end

end LogicUnity.CrossRepo.MainMeasNf
