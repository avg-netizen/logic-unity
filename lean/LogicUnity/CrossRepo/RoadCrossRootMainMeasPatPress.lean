import LogicUnity.CrossRepo.RoadCrossRootMainMeasPatPt

/-!
# Copies pressed down

* `press`: along ω, below every n-tuple of points there is an n-tuple with the same facts whose table is one of finitely many,
  with bounds that depend only on n: at most `rb n` rows, entries at most `vb n`, exponents seed i + j and j with i < n, j ≤ `rb n`.
* `same_patterns`: if J has at least n elements, every n-tuple of points of the iterate along I has a copy with the same facts in
  the iterate along J, also for another θ. So all infinite index orders carry the same patterns (`same_infinite`).
-/

namespace LogicUnity.CrossRepo.MainMeasPat
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val norm Nm nf nf_idem nlt ren norm_of_dec)
open LogicUnity.CrossRepo.MainMeasSum
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

variable {n : ℕ}

/-! ### The exponents that are used -/

/-- The exponent at place (b, j): j for b = 0, seed (b−1) + j otherwise. -/
def tm (p : ℕ × ℕ) : Nm ℕ := (if p.1 = 0 then none else some (p.1 - 1), List.replicate p.2 0)

/-- The next place for an exponent of the given kind. -/
def nxt : Option (ℕ × ℕ) → ℕ → ℕ × ℕ
  | none, k => if k = 0 then (0, 0) else if k = 1 then (1, 0) else (0, 1)
  | some p, k => if k = 1 then (p.1 + 1, 0) else (p.1, p.2 + 1)

/-- The places for a table, from the last row on; κ gives the kinds. -/
def gr {A : Type v} (κ : A × (Fin n → ℕ) → ℕ) : List (A × (Fin n → ℕ)) → List ((ℕ × ℕ) × (Fin n → ℕ))
  | [] => []
  | x :: T => (nxt ((gr κ T).head?.map Prod.fst) (κ x), x.2) :: gr κ T

theorem tm_nf (p : ℕ × ℕ) : nf (tm p) = tm p := by
  refine Prod.ext rfl (norm_of_dec ?_)
  exact List.pairwise_replicate.mpr (.inr le_rfl)

theorem kind_tm (p : ℕ × ℕ) : kind (tm p) = if p.2 = 0 then (if p.1 = 0 then 0 else 1) else 2 := by
  obtain ⟨b, j⟩ := p
  unfold kind tm
  by_cases hj : j = 0 <;> by_cases hb : b = 0 <;> simp [hj, hb]

theorem val_replicate (j : ℕ) : val.{u} (List.replicate j 0) = j := by
  induction j with
  | zero => simp [val]
  | succ j ih => rw [List.replicate_succ, val, ih, W, pow_zero, Nat.add_comm, Nat.cast_add, Nat.cast_one]

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- The first ordinal of a block. -/
noncomputable def bs (s : ℕ → Pt θ) (b : ℕ) : Ordinal.{u} := if b = 0 then 0 else s (b - 1)

theorem ex_tm (s : ℕ → Pt θ) (p : ℕ × ℕ) : ex s (tm p) = bs s p.1 + p.2 := by
  obtain ⟨b, j⟩ := p
  unfold tm bs
  by_cases hb : b = 0
  · simp only [hb, if_true, ex, val_replicate, zero_add]
  · simp only [hb, if_false, ex, val_replicate]

theorem nat_lt_seed {M : ℕ} {s : ℕ → Pt θ} (g : Fine h (Finset.range M) s) {i : ℕ} (hi : i < M) (j : ℕ) :
    (j : Ordinal.{u}) < s i :=
  (natCast_lt_omega0 j).trans_le (omega0_le_of_isSuccLimit (g.1 i (Finset.mem_range.mpr hi)).limit)

theorem bs_lt {M : ℕ} {s : ℕ → Pt θ} (g : Fine h (Finset.range M) s) {b : ℕ} (hb : b < M) (j : ℕ) :
    bs s b + j < s b := by
  unfold bs
  split
  · rw [zero_add]; exact nat_lt_seed h g hb j
  · next c =>
    have p := isPrincipal_add_omega0_opow (s b : Ordinal.{u})
    rw [(g.1 b (Finset.mem_range.mpr hb)).1] at p
    exact p (g.2 (b-1) (Finset.mem_range.mpr (by omega)) b (Finset.mem_range.mpr hb) (by omega)) (nat_lt_seed h g hb j)

/-- An exponent of kind 1 is a seed. -/
theorem kind_one {I : Type v} [LinearOrder I] {t : Nm I} (e : kind t = 1) : ∃ i, t = (some i, []) := by
  obtain ⟨o, rfl⟩ := kind_ne.mp (by omega : kind t ≠ 2)
  cases o with
  | none => simp [kind] at e
  | some i => exact ⟨i, rfl⟩

/-- **The places chosen are the lowest ones.** At a fine sample they increase like the exponents of the table and lie below them. -/
theorem gr_spec {M : ℕ} {s : ℕ → Pt θ} (g : Fine h (Finset.range M) s) (κ : Nm ℕ × (Fin n → ℕ) → ℕ) :
    ∀ T : List (Nm ℕ × (Fin n → ℕ)), (∀ x ∈ T, Over (Finset.range M) x.1) →
      (∀ x ∈ T, κ x = kind x.1 ∨ (kind x.1 = 1 ∧ κ x = 2)) → Dec (ex s) T →
      List.Forall₂ (fun (y : (ℕ × ℕ) × (Fin n → ℕ)) (x : Nm ℕ × (Fin n → ℕ)) =>
        ex s (tm y.1) ≤ ex s x.1 ∧ y.2 = x.2 ∧ kind (tm y.1) = κ x ∧ y.1.1 ≤ M) (gr κ T) T ∧
      (gr κ T).Pairwise fun x y => ex s (tm y.1) < ex s (tm x.1)
  | [], _, _, _ => ⟨List.Forall₂.nil, List.Pairwise.nil⟩
  | x :: T, ov, hκ, d => by
    obtain ⟨ih1, ih2⟩ := gr_spec g κ T (fun y hy => ov y (List.mem_cons_of_mem _ hy)) (fun y hy => hκ y (List.mem_cons_of_mem _ hy))
      (List.pairwise_cons.mp d).2
    have k2 : κ x ≤ 2 := by
      have : kind x.1 ≤ 2 := by unfold kind; split_ifs <;> omega
      rcases hκ x List.mem_cons_self with e | e <;> omega
    have kx := hκ x List.mem_cons_self
    -- a seed exponent
    have sd (e : κ x = 1) : ∃ i < M, ex s x.1 = s i := by
      obtain ⟨i, hi⟩ := kind_one (t := x.1) (by omega)
      refine ⟨i, Finset.mem_range.mp (ov x List.mem_cons_self i (by rw [hi])), by rw [hi]; simp [ex, val]⟩
    -- a nonzero exponent
    have nz (e : κ x ≠ 0) : ex s x.1 ≠ 0 := by
      obtain ⟨⟨o, l⟩, v⟩ := x
      intro z
      have F := Finset.range M
      have hne : kind ((o, l) : Nm ℕ) ≠ 0 := by simp only at kx; omega
      have m : Over (Finset.range M) ((none, []) : Nm ℕ) := fun i hi => absurd hi (by simp)
      have e0 : ex s ((none, []) : Nm ℕ) = 0 := by simp [ex, val]
      have z : ex s (o, l) = 0 := z
      -- the value 0 only for the exponent 0
      cases o with
      | none =>
        cases l with
        | nil => exact hne (by simp [kind])
        | cons k l =>
          have : val.{u} (k :: l) = 0 := z
          rw [val] at this
          exact absurd (le_self_add.trans this.le) (not_le.mpr (W_pos k))
      | some i =>
        have h1 := (g.1 i (ov _ List.mem_cons_self i rfl)).limit.bot_lt
        have h2 : (s i : Ordinal.{u}) + val l = 0 := z
        exact absurd (le_self_add.trans h2.le) (not_le.mpr h1)
    unfold gr
    cases hG : gr κ T with
    | nil =>
      have hT : T = [] := by rw [hG] at ih1; cases ih1; rfl
      subst hT
      refine ⟨List.Forall₂.cons ⟨?_, rfl, ?_, ?_⟩ List.Forall₂.nil, List.pairwise_singleton _ _⟩
      · rw [ex_tm]
        by_cases e0 : κ x = 0
        · simp [nxt, e0, bs]
        by_cases e1 : κ x = 1
        · obtain ⟨i, hi, e⟩ := sd e1
          rw [e]
          simp only [nxt, List.head?_nil, Option.map_none, e1, one_ne_zero, if_false, if_true, bs, Nat.cast_zero, add_zero]
          rcases Nat.eq_zero_or_pos i with rfl | pos
          · exact le_rfl
          · exact (Subtype.coe_lt_coe.mpr (g.2 0 (Finset.mem_range.mpr (by omega)) i (Finset.mem_range.mpr hi) pos)).le
        · simp only [nxt, List.head?_nil, Option.map_none, e0, e1, if_false, bs, if_true, Nat.cast_one, zero_add]
          exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr (nz e0))
      · rw [kind_tm]
        simp only [nxt, List.head?_nil, Option.map_none]
        split_ifs <;> (simp_all; try omega)
      · by_cases e1 : κ x = 1
        · obtain ⟨i, hi, -⟩ := sd e1
          simp only [nxt, List.head?_nil, Option.map_none, e1]; simp; omega
        · simp only [nxt, List.head?_nil, Option.map_none]
          split_ifs
          all_goals simp
    | cons y G =>
      rw [hG] at ih1 ih2
      obtain ⟨x', T', ⟨le, hy2, hy3, bM⟩, ih3, rfl⟩ := List.forall₂_cons_left_iff.mp ih1
      have lt := le.trans_lt ((List.pairwise_cons.mp d).1 x' List.mem_cons_self)
      have e0 : κ x ≠ 0 := by
        intro e0
        have k0 : kind x.1 = 0 := by
          rcases kx with k | k
          · exact k.symm.trans e0
          · exact absurd (e0.symm.trans k.2) (by decide)
        rw [kind_zero.mp k0] at lt
        exact absurd lt (by simp [ex, val])
      rw [ex_tm] at lt
      have up : bs s y.1.1 + y.1.2 < bs s (nxt (some y.1) (κ x)).1 + (nxt (some y.1) (κ x)).2 ∧
          bs s (nxt (some y.1) (κ x)).1 + (nxt (some y.1) (κ x)).2 ≤ ex s x.1 ∧ (nxt (some y.1) (κ x)).1 ≤ M := by
        by_cases e1 : κ x = 1
        · obtain ⟨i, hi, e⟩ := sd e1
          rw [e] at lt ⊢
          have bi : y.1.1 ≤ i := by
            by_contra c
            have : (s i : Ordinal.{u}) ≤ s (y.1.1 - 1) := by
              rcases (by omega : i = y.1.1 - 1 ∨ i < y.1.1 - 1) with c' | c'
              · rw [← c']
              · exact (Subtype.coe_lt_coe.mpr (g.2 i (Finset.mem_range.mpr hi) _ (Finset.mem_range.mpr (by omega)) c')).le
            have nb : y.1.1 ≠ 0 := by omega
            simp only [bs, nb, if_false] at lt
            exact absurd lt (not_lt.mpr (this.trans le_self_add))
          have eb : bs s (y.1.1 + 1) + ((0 : ℕ) : Ordinal.{u}) = s y.1.1 := by simp [bs]
          simp only [nxt, e1, if_true]
          rw [eb]
          refine ⟨bs_lt h g (by omega) _, ?_, by omega⟩
          rcases bi.eq_or_lt with c | c
          · rw [c]
          · exact (Subtype.coe_lt_coe.mpr (g.2 _ (Finset.mem_range.mpr (by omega)) i (Finset.mem_range.mpr hi) c)).le
        · simp only [nxt, e1, if_false, Nat.cast_add, Nat.cast_one, ← add_assoc]
          exact ⟨Order.lt_add_one_iff.mpr le_rfl, Order.add_one_le_of_lt lt, bM⟩
      refine ⟨List.Forall₂.cons ⟨by rw [ex_tm]; exact up.2.1, rfl, ?_, up.2.2⟩ (List.Forall₂.cons ⟨le, hy2, hy3, bM⟩ ih3), ?_⟩
      · rw [kind_tm]
        simp only [nxt, List.head?_cons, Option.map_some]
        split_ifs <;> (simp_all; try omega)
      · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih2⟩
        have l1 : ex s (tm y.1) < ex s (tm (nxt (some y.1) (κ x))) := by rw [ex_tm, ex_tm]; exact up.1
        rcases List.mem_cons.mp hz with rfl | hz
        · exact l1
        · exact ((List.pairwise_cons.mp ih2).1 z hz).trans l1

end

/-- The places stay small. -/
theorem gr_small {A : Type v} (κ : A × (Fin n → ℕ) → ℕ) : ∀ T : List (A × (Fin n → ℕ)),
    ∀ y ∈ gr κ T, y.1.1 ≤ (T.filter fun x => κ x = 1).length ∧ y.1.2 ≤ T.length
  | [], y, hy => absurd hy List.not_mem_nil
  | x :: T, y, hy => by
    have ih := gr_small κ T
    have c : (T.filter fun x => κ x = 1).length + (if κ x = 1 then 1 else 0) = ((x :: T).filter fun x => κ x = 1).length := by
      by_cases e : κ x = 1 <;> simp [e]
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [← c, List.length_cons]
      simp only
      cases hG : gr κ T with
      | nil => simp only [nxt, List.head?_nil, Option.map_none]; split_ifs <;> simp_all
      | cons z G =>
        have := ih z (by rw [hG]; exact List.mem_cons_self)
        simp only [nxt, List.head?_cons, Option.map_some]
        split_ifs <;> simp only <;> omega
    · have := ih y hy
      rw [← c, List.length_cons]
      omega

theorem forall₂_exists {A : Type v} {B : Type w} {R : A → B → Prop} {l : List A} {l' : List B} (H : List.Forall₂ R l l') :
    ∀ a ∈ l, ∃ b ∈ l', R a b := by
  induction H with
  | nil => intro a ha; exact absurd ha List.not_mem_nil
  | cons h _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, h⟩ := ih a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem run_forall₂ {A : Type v} {B : Type w} (p : Pl n) {l : List (A × (Fin n → ℕ))} {l' : List (B × (Fin n → ℕ))}
    (H : List.Forall₂ (fun y x => Alike (ext0 y.2) (ext0 x.2)) l l') : ∀ q, run p q l = run p q l' := by
  induction H with
  | nil => exact fun _ => rfl
  | cons h _ ih => intro q; rw [run_cons, run_cons, stp_alike p q h, ih]

theorem alike_refl {A : Type} (w : A → ℕ) : Alike w w := fun _ _ _ => ⟨Iff.rfl, Iff.rfl⟩

theorem vl_forall₂ {A : Type v} {B : Type w} {φ : A → Ordinal.{u}} {ψ : B → Ordinal.{u}} (a : Fin n)
    {l : List (A × (Fin n → ℕ))} {l' : List (B × (Fin n → ℕ))}
    (H : List.Forall₂ (fun y x => φ y.1 ≤ ψ x.1 ∧ y.2 a ≤ x.2 a) l l') : vl φ l a ≤ vl ψ l' a := by
  induction H with
  | nil => exact le_rfl
  | cons h _ ih =>
    exact add_le_add (mul_le_mul' (opow_le_opow_right omega0_pos h.1) (Nat.cast_le.mpr h.2)) ih

theorem vl_sublist {A : Type v} {φ : A → Ordinal.{u}} (a : Fin n) {l l' : List (A × (Fin n → ℕ))} (H : l.Sublist l') :
    vl φ l a ≤ vl φ l' a := by
  induction H with
  | slnil => exact le_rfl
  | cons x _ ih => exact ih.trans le_add_self
  | cons_cons x _ ih => exact add_le_add le_rfl ih

/-- The table over ℕ given by places. -/
def tabOf (G : List ((ℕ × ℕ) × (Fin n → ℕ))) : List (Nm ℕ × (Fin n → ℕ)) := G.map fun y => (tm y.1, y.2)

/-- The finite set of tables: few rows, small entries, few seeds. -/
def Low (n : ℕ) (G : List ((ℕ × ℕ) × (Fin n → ℕ))) : Prop :=
  G.length ≤ rb n ∧ ∀ y ∈ G, y.1.1 ≤ n ∧ y.1.2 ≤ rb n ∧ ∀ a, y.2 a ≤ vb n

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

theorem Same.refl {I : Type v} [LinearOrder I] (x : Fin n → (plus r h).Iter I) : Same r h r h x x := fun _ => Iff.rfl

/-- **Along ω there is a low copy below every tuple.** -/
theorem press (x : Fin n → (plus r h).Iter ℕ) : ∃ G, Low n G ∧ Tab (tabOf G) ∧ Same r h r h x (ptT r h (tabOf G)) ∧
    ∀ a, ptT r h (tabOf G) a ≤ x a := by
  classical
  obtain ⟨T, t, rfl⟩ := exists_table r h x
  obtain ⟨T2, sub, run2, len⟩ := thin_zero T
  choose f f1 f2 f3 using fun v : Fin n → ℕ => small_vec v
  let T3 : List (Nm ℕ × (Fin n → ℕ)) := T2.map fun x => (x.1, f x.2)
  have a32 : List.Forall₂ (fun (y x : Nm ℕ × (Fin n → ℕ)) => y = (x.1, f x.2)) T3 T2 := by
    simp only [T3, List.forall₂_map_left_iff]
    exact List.forall₂_same.mpr fun _ _ => rfl
  have run3 (p) : run p 0 T3 = run p 0 T := by
    rw [← run2 p]
    exact run_forall₂ p (a32.imp fun y x e => by rw [e]; exact fun a b c => ⟨((f2 x.2) a b c).1.symm, ((f2 x.2) a b c).2.symm⟩) 0
  -- a sample
  obtain ⟨M, hM⟩ := (suppT T).exists_nat_subset_range
  obtain ⟨s, g⟩ := fine_nonempty r h (Finset.range (M + n + 1))
  have subT : suppT T ⊆ Finset.range (M + n + 1) := hM.trans (Finset.range_mono (by omega))
  have dT := t.dec h subT g
  have d2 : Dec (ex s) T2 := List.Pairwise.sublist sub dT
  have d3 : Dec (ex s) T3 := List.pairwise_map.mpr d2
  have mem3 {y} (hy : y ∈ T3) : ∃ x ∈ T, y.1 = x.1 ∧ y.2 = f x.2 := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ⟨x, sub.subset hx, rfl, rfl⟩
  have pos {v : Fin n → ℕ} {a : Fin n} (z : f v a ≠ 0) : v a ≠ 0 := fun c => z (Nat.le_zero.mp (c ▸ f1 v a))
  -- the rows that carry a point of shape 1
  let need (x : Nm ℕ × (Fin n → ℕ)) : Prop := ∃ a, run (.inr (.inr a)) 0 T3 = 1 ∧ x.2 a ≠ 0
  let κ : Nm ℕ × (Fin n → ℕ) → ℕ := fun x => if kind x.1 = 1 ∧ ¬ need x then 2 else kind x.1
  have hκ : ∀ x, κ x = kind x.1 ∨ (kind x.1 = 1 ∧ κ x = 2) := fun x => by
    by_cases c : kind x.1 = 1 ∧ ¬ need x
    · exact .inr ⟨c.1, if_pos c⟩
    · exact .inl (if_neg c)
  have count : (T3.filter fun x => κ x = 1).length ≤ n := by
    have nd : T3.Nodup := List.Pairwise.imp (S := fun x y => x ≠ y) (fun {x y} l e => by rw [e] at l; exact lt_irrefl _ l) d3
    have h1 : ∀ x ∈ T3.filter fun x => κ x = 1, ∃ a, run (.inr (.inr a)) 0 T3 = 1 ∧ x.2 a ≠ 0 := fun x hx => by
      have := of_decide_eq_true (List.mem_filter.mp hx).2
      by_contra c
      have k : kind x.1 = 1 := by rcases hκ x with e | e <;> omega
      have : κ x = 2 := if_pos ⟨k, c⟩
      omega
    by_cases ne : Nonempty (Fin n)
    swap
    · rw [List.eq_nil_iff_forall_not_mem.mpr fun x hx => ne ⟨(h1 x hx).choose⟩]; exact Nat.zero_le _
    choose! c c1 c2 using h1
    have inj : ∀ x ∈ T3.filter fun x => κ x = 1, ∀ y ∈ T3.filter fun x => κ x = 1, c x = c y → x = y := fun x hx y hy e => by
      obtain ⟨z, -, -, un, -⟩ := (size_run (φ := ex s) (c x) d3).2.1 (c1 x hx)
      rw [un x (List.mem_filter.mp hx).1 (c2 x hx), un y (List.mem_filter.mp hy).1 (e ▸ c2 y hy)]
    rw [← List.toFinset_card_of_nodup (nd.filter _)]
    have := Finset.card_le_card_of_injOn (s := (T3.filter fun x => κ x = 1).toFinset) (t := (Finset.univ : Finset (Fin n))) c
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
      (fun x hx y hy e => inj x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) e)
    simpa using this
  obtain ⟨F, dG⟩ := gr_spec h g κ T3 (fun y hy => by
    obtain ⟨x, hx, e, -⟩ := mem3 hy; rw [e]; exact over_T subT hx) (fun x _ => hκ x) d3
  set G := gr κ T3
  have small := gr_small κ T3
  have len3 : T3.length = T2.length := List.length_map _
  have low : Low n G := by
    refine ⟨by rw [F.length_eq, len3]; exact len, fun y hy => ⟨((small y hy).1).trans count, ((small y hy).2).trans (len3 ▸ len), fun a => ?_⟩⟩
    obtain ⟨x, hx, -, e, -⟩ := forall₂_exists F y hy
    obtain ⟨x', -, -, e'⟩ := mem3 hx
    rw [e, e']; exact f3 _ a
  have ov : ∀ y ∈ tabOf G, Over (Finset.range (M + n + 1)) y.1 := fun y hy i hi => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have := (low.2 z hz).1
    simp only [tm] at hi
    split_ifs at hi
    have := Option.some.inj hi
    exact Finset.mem_range.mpr (by omega)
  have tG : Tab (tabOf G) := by
    refine ⟨fun y hy => ?_, List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {x y} hx hy l => ?_) dG)⟩
    · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy; exact tm_nf _
    · exact (ex_right h g _ _ (ov _ (List.mem_map_of_mem hy)) (ov _ (List.mem_map_of_mem hx))).mpr l
  have runG (p) : run p 0 (tabOf G) = run p 0 T := by
    rw [← run3 p]
    refine run_forall₂ p ?_ 0
    rw [tabOf, List.forall₂_map_left_iff]
    exact F.imp fun y x e => by rw [e.2.1]; exact alike_refl _
  refine ⟨G, low, tG, same_tab r h r h t tG (fun p => (runG p).symm) (fun a h1 x hx y hy h2 h3 => ?_), fun a => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨x3, hx3, -, e2, e3, -⟩ := forall₂_exists F z hz
    obtain ⟨x', hx', e4, e5⟩ := mem3 hx3
    have h3 : z.2 a ≠ 0 := h3
    rw [e2] at h3
    obtain ⟨x0, -, -, un, -⟩ := (size_run (φ := ex s) a dT).2.1 h1
    have : x = x' := by rw [un x hx h2, un x' hx' (pos (e5 ▸ h3))]
    change kind x.1 = kind (tm z.1)
    have nd : κ x3 = kind x3.1 := if_neg fun c => c.2 ⟨a, (run3 _).trans h1, h3⟩
    rw [e3, nd, e4, this]
  · rw [ptT, ptT, ← not_lt, lt_at r h g (over_nmT subT a) (fun t ht => ?_), not_lt, ev_nmT h subT g]
    · have : ev s (nmT (tabOf G) a) = vl (ex s) (tabOf G) a := by
        rw [ev_sm h g, sm_nmT]
        intro t ht
        obtain ⟨y, hy, rfl, -⟩ := mem_nmT ht
        exact ov y hy
      rw [this]
      refine le_trans ?_ (vl_sublist a sub)
      refine le_trans (b := vl (ex s) T3 a) ?_ (vl_forall₂ a (a32.imp fun y x e => by rw [e]; exact ⟨le_rfl, f1 _ a⟩))
      refine vl_forall₂ a ?_
      rw [tabOf, List.forall₂_map_left_iff]
      exact F.imp fun y x e => ⟨e.1, by rw [e.2.1]⟩
    · obtain ⟨y, hy, rfl, -⟩ := mem_nmT ht
      exact ov y hy

end

/-! ### Other index orders -/

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I : Type v} {J : Type w}
  [LinearOrder I] [LinearOrder J]

theorem kind_ren (f : I → J) (t : Nm I) : kind (ren f t) = kind t := by
  obtain ⟨_ | i, l⟩ := t <;> rfl

/-- **Renaming the seeds keeps the facts**, if it keeps the order of the seeds that occur. -/
theorem same_ren {T : List (Nm I × (Fin n → ℕ))} (t : Tab T) (f : I → J) (hf : ∀ i ∈ suppT T, ∀ j ∈ suppT T, i < j → f i < f j) :
    Tab (T.map fun x => (ren f x.1, x.2)) ∧ Same r h r' h' (ptT r h T) (ptT r' h' (T.map fun x => (ren f x.1, x.2))) := by
  have key : ∀ a b : Nm I, Over (suppT T) a → Over (suppT T) b → nlt (ren f a) (ren f b) = nlt a b := by
    rintro ⟨_ | i, l⟩ ⟨_ | j, l'⟩ hi hj
    · rfl
    · rfl
    · rfl
    · have hi := hi i rfl
      have hj := hj j rfl
      rcases lt_trichotomy i j with c | rfl | c
      · simp [ren, nlt, c, hf i hi j hj c]
      · simp [ren, nlt]
      · simp [ren, nlt, c.ne', not_lt.mpr c.le, not_lt.mpr (hf j hj i hi c).le, (hf j hj i hi c).ne']
  have t' : Tab (T.map fun x => (ren f x.1, x.2)) := by
    refine ⟨fun y hy => ?_, List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {x y} hx hy l => ?_) t.2)⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have e : norm x.1.2 = x.1.2 := congrArg Prod.snd (t.1 x hx)
      exact Prod.ext rfl e
    · rw [key _ _ (over_T (Finset.Subset.refl _) hy) (over_T (Finset.Subset.refl _) hx)]; exact l
  refine ⟨t', same_tab r h r' h' t t' (fun p => run_forall₂ p ?_ 0) fun a h1 x hx y hy h2 h3 => ?_⟩
  · rw [List.forall₂_map_right_iff]; exact List.forall₂_same.mpr fun _ _ => alike_refl _
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨s, g⟩ := fine_nonempty r h (suppT T)
    obtain ⟨x0, -, -, un, -⟩ := (size_run (φ := ex s) a (t.dec h (Finset.Subset.refl _) g)).2.1 h1
    change kind x.1 = kind (ren f z.1)
    rw [kind_ren, un x hx h2, un z hz h3]

theorem Same.trans {θ'' : Cardinal.{u}} {r : θ.IsRegular} {h : ℵ₀ < θ} {r' : θ'.IsRegular} {h' : ℵ₀ < θ'}
    {r'' : θ''.IsRegular} {h'' : ℵ₀ < θ''} {K : Type*} [LinearOrder K] {x : Fin n → (plus r h).Iter I}
    {y : Fin n → (plus r' h').Iter J} {z : Fin n → (plus r'' h'').Iter K} (a : Same r h r' h' x y) (b : Same r' h' r'' h'' y z) :
    Same r h r'' h'' x z := fun f => (a f).trans (b f)

/-- **An n-tuple of points has a copy along every index order with at least n elements**, for every θ. -/
theorem same_patterns {c : Fin n → J} (hc : StrictMono c) (x : Fin n → (plus r h).Iter I) :
    ∃ y : Fin n → (plus r' h').Iter J, Same r h r' h' x y := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · exact ⟨fun a => a.elim0, fun f => by rcases f with ⟨a, _⟩ | ⟨a, _, _⟩ | a | a <;> exact a.elim0⟩
  obtain ⟨T, t, rfl⟩ := exists_table r h x
  -- first along ω
  have S1 := (same_ren r h r' h' t (fun i => ((suppT T).filter (· < i)).card) fun i hi j hj l =>
    Finset.card_lt_card ⟨fun k hk => by
      rw [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.trans l⟩, fun c => by
        have := c (Finset.mem_filter.mpr ⟨hi, l⟩)
        exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩).2
  obtain ⟨G, low, tG, S2, -⟩ := press r' h' (ptT r' h' (T.map fun x => (ren (fun i => ((suppT T).filter (· < i)).card) x.1, x.2)))
  let e : ℕ → J := fun k => if hk : k < n then c ⟨k, hk⟩ else c ⟨0, pos⟩
  have small : ∀ i ∈ suppT (tabOf G), i < n := fun i hi => by
    rw [suppT, supp, List.mem_toFinset, List.mem_filterMap] at hi
    obtain ⟨t, ht, hi⟩ := hi
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have := (low.2 z hz).1
    simp only [tm] at hi
    split_ifs at hi
    have := Option.some.inj hi
    omega
  have S3 := (same_ren r' h' r' h' tG e fun i hi j hj l => by
    simp only [e, small i hi, small j hj, dif_pos]; exact hc l).2
  exact ⟨_, (S1.trans S2).trans S3⟩

/-- **All infinite index orders carry the same patterns.** -/
theorem same_infinite [Infinite J] (x : Fin n → (plus r h).Iter I) : ∃ y : Fin n → (plus r' h').Iter J, Same r h r' h' x y := by
  obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq J n
  exact same_patterns r h r' h' (c := F.orderEmbOfFin hF) (F.orderEmbOfFin hF).strictMono x

end

end LogicUnity.CrossRepo.MainMeasPat
