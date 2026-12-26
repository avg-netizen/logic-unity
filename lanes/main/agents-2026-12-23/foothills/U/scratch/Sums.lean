import LogicUnity.CrossRepo.RoadFoothillsHeads
import LogicUnity.CrossRepo.RoadFoothillsPowers

/-!
# No bound on the chains is enough: the order alone, and `0, +`

A foothill (region U, lane F, 26 December 2026). Order 1 only; nothing on orders 2 and 3, on labelled
patterns, or on the systems E and I.

`first_sums`: over `0, +`, if only sets are copied whose chains of resemblance have at most `H` points, the first point of a chain with
`H + 1` points resembles every later point. `no_bound_sums`: so for every `H` the least point that resembles every later point is smaller
than for full copying. `no_bound_order`: the same over the order alone.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsSums
open Ordinal RoadFoothillBase.Jump RoadFoothillsMinimal RoadFoothillsHeight RoadFoothillsHeads
open RoadFoothillsPowers (rest rest_lt split)

abbrev O := Ordinal.{0}

/-- The base: `z = x + y`. -/
def Sm (x y z : O) : Prop := z = x + y
/-- The generators: powers of `ω`. -/
def Pow (x : O) : Prop := ∃ a : O, x = ω ^ a
/-- The first summand. -/
noncomputable def ld (x : O) : O := ω ^ log ω x

noncomputable def ev (φ : O → O) : O → O :=
  (wellFounded_lt (α := O)).fix fun t ih => by classical exact if h : t = 0 then 0 else φ (ld t) + ih (rest t) (rest_lt h)

noncomputable def supp : O → Finset O :=
  (wellFounded_lt (α := O)).fix fun t ih => by classical exact if h : t = 0 then ∅ else insert (ld t) (ih (rest t) (rest_lt h))

theorem ev_zero (φ : O → O) : ev φ 0 = 0 := by rw [ev, WellFounded.fix_eq]; simp
theorem ev_ne (φ : O → O) {t : O} (h : t ≠ 0) : ev φ t = φ (ld t) + ev φ (rest t) := by
  conv_lhs => rw [ev, WellFounded.fix_eq]
  simp only [h, dif_neg, not_false_eq_true]; rfl
theorem supp_zero : supp 0 = ∅ := by rw [supp, WellFounded.fix_eq]; simp
theorem supp_ne {t : O} (h : t ≠ 0) : supp t = insert (ld t) (supp (rest t)) := by
  classical
  conv_lhs => rw [supp, WellFounded.fix_eq]
  simp only [h, dif_neg, not_false_eq_true]
  ext x; simp only [Finset.mem_insert]; rfl

theorem split' {t : O} (h : t ≠ 0) : t = ld t + rest t := split h
theorem ld_le {t : O} (h : t ≠ 0) : ld t ≤ t := opow_log_le_self ω h
theorem ld_mono {s t : O} (h : s ≤ t) : ld s ≤ ld t := (opow_le_opow_iff_right one_lt_omega0).2 (log_mono_right ω h)
theorem pow_ld (t : O) : Pow (ld t) := ⟨_, rfl⟩
theorem ld_pow {g : O} (h : Pow g) : ld g = g := by obtain ⟨a, rfl⟩ := h; rw [ld, log_opow one_lt_omega0]
theorem pow_ne {g : O} (h : Pow g) : g ≠ 0 := by obtain ⟨a, rfl⟩ := h; exact (opow_pos _ omega0_pos).ne'
theorem rest_pow {g : O} (h : Pow g) : rest g = 0 := by
  have : rest g = g - ld g := rfl
  rw [this, ld_pow h, Ordinal.sub_self]
theorem rest_zero : rest 0 = 0 := by simp [rest]
theorem pow_of {t : O} (h : t ≠ 0) (h' : rest t = 0) : Pow t := by
  have := split' h; rw [h', add_zero] at this; rw [this]; exact pow_ld t
theorem pr {g a b : O} (h : Pow g) (ha : a < g) (hb : b < g) : a + b < g := by
  obtain ⟨c, rfl⟩ := h; exact isPrincipal_add_omega0_opow c ha hb
theorem ab {g a b : O} (h : Pow g) (ha : a < g) (hb : g ≤ b) : a + b = b := by
  obtain ⟨c, rfl⟩ := h
  conv_lhs => rw [← Ordinal.add_sub_cancel_of_le hb, ← add_assoc, isPrincipal_add_iff_add_left_eq_self.1 (isPrincipal_add_omega0_opow c) a ha]
  exact Ordinal.add_sub_cancel_of_le hb
theorem lt_ld {s g : O} (h : Pow g) (hs : ld s < g) : s < g := by
  obtain ⟨c, rfl⟩ := h
  exact lt_opow_of_log_lt one_lt_omega0 ((opow_lt_opow_iff_right one_lt_omega0).1 hs)

theorem supp_le (t : O) : ∀ g ∈ supp t, Pow g ∧ g ≤ ld t := by
  induction t using WellFoundedLT.induction with
  | _ t ih =>
    intro g hg
    by_cases h : t = 0
    · subst h; simp [supp_zero] at hg
    rw [supp_ne h, Finset.mem_insert] at hg
    rcases hg with rfl | hg
    · exact ⟨pow_ld t, le_rfl⟩
    · have := ih _ (rest_lt h) g hg; exact ⟨this.1, this.2.trans (ld_mono (rest_lt h).le)⟩

theorem supp_gen (t : O) : ∀ g ∈ supp t, Pow g ∧ g ≤ t := fun g hg => by
  have h : t ≠ 0 := by rintro rfl; simp [supp_zero] at hg
  exact ⟨(supp_le t g hg).1, (supp_le t g hg).2.trans (ld_le h)⟩

theorem supp_rest (t : O) : supp (rest t) ⊆ supp t := by
  by_cases h : t = 0
  · subst h; rw [rest_zero]
  · rw [supp_ne h]; exact Finset.subset_insert _ _
theorem ld_mem {t : O} (h : t ≠ 0) : ld t ∈ supp t := by rw [supp_ne h]; exact Finset.mem_insert_self _ _

theorem ev_top (φ : O → O) (t g : O) (hg : Pow g) (h : ∀ q ∈ supp t, Pow (φ q) ∧ φ q < g) : ev φ t < g := by
  induction t using WellFoundedLT.induction with
  | _ t ih =>
    by_cases h0 : t = 0
    · subst h0; rw [ev_zero]; exact pos_iff_ne_zero.2 (pow_ne hg)
    · rw [ev_ne φ h0]
      exact pr hg (h _ (ld_mem h0)).2 (ih _ (rest_lt h0) fun q hq => h q (supp_rest t hq))

theorem ev_mono (S : Finset O) (φ : O → O) (m : Mv Pow S φ) (s : O) : ∀ t, supp s ⊆ S → supp t ⊆ S → s < t → ev φ s < ev φ t := by
  induction s using WellFoundedLT.induction with
  | _ s ih =>
    intro t hs ht l
    have t0 : t ≠ 0 := (zero_le.trans_lt l).ne'
    have tS := ht (ld_mem t0)
    by_cases s0 : s = 0
    · subst s0; rw [ev_zero, ev_ne φ t0]
      exact (pos_iff_ne_zero.2 (pow_ne (m.1 _ tS))).trans_le le_self_add
    rcases (ld_mono l.le).eq_or_lt with e | l'
    · rw [ev_ne φ s0, ev_ne φ t0, e]
      refine (add_lt_add_iff_left _).2 (ih _ (rest_lt s0) _ ((supp_rest s).trans hs) ((supp_rest t).trans ht) ?_)
      rw [split' s0, split' t0, e] at l; exact (add_lt_add_iff_left _).1 l
    · rw [ev_ne φ t0]
      exact (ev_top φ s _ (m.1 _ tS) fun q hq => ⟨m.1 q (hs hq), m.2 q (hs hq) _ tS ((supp_le s q hq).2.trans_lt l')⟩).trans_le le_self_add

theorem ev_le (φ ψ : O → O) (t : O) (h : ∀ g ∈ supp t, φ g ≤ ψ g) : ev φ t ≤ ev ψ t := by
  induction t using WellFoundedLT.induction with
  | _ t ih =>
    by_cases h0 : t = 0
    · subst h0; rw [ev_zero, ev_zero]
    · rw [ev_ne φ h0, ev_ne ψ h0]
      exact add_le_add (h _ (ld_mem h0)) (ih _ (rest_lt h0) fun q hq => h q (supp_rest t hq))

theorem ev_pow (φ : O → O) {g : O} (h : Pow g) : ev φ g = φ g := by rw [ev_ne φ (pow_ne h), rest_pow h, ev_zero, ld_pow h, add_zero]
theorem supp_pow {g : O} (h : Pow g) : supp g = {g} := by rw [supp_ne (pow_ne h), rest_pow h, supp_zero, ld_pow h]; rfl

theorem ev_back (φ : O → O) (t : O) : Mv Pow (supp t) φ → Pow (ev φ t) → Pow t := by
  induction t using WellFoundedLT.induction with
  | _ t ih =>
    intro m h
    by_cases h0 : t = 0
    · subst h0; rw [ev_zero] at h; exact absurd rfl (pow_ne h)
    by_cases r0 : rest t = 0
    · exact pow_of h0 r0
    exfalso
    have hX : 0 < ev φ (rest t) := by
      have := ev_mono (supp t) φ m 0 (rest t) (by simp [supp_zero]) (supp_rest t) (pos_iff_ne_zero.2 r0); rwa [ev_zero] at this
    have e := ev_ne φ h0
    have l1 : φ (ld t) < ev φ t := by rw [e]; exact lt_add_of_pos_right _ hX
    have l2 : ev φ t ≤ ev φ (rest t) := not_lt.1 fun l => absurd (pr h l1 l) (by rw [← e]; exact lt_irrefl _)
    exact absurd (ev_mono (supp t) φ m _ _ (supp_rest t) subset_rfl (rest_lt h0)) (not_lt.2 l2)

theorem one (S : Finset O) (φ : O → O) (m : Mv Pow S φ) {g s : O} (hg : Pow g) (gS : g ∈ S) (hs : supp s ⊆ S) :
    ev φ (g + s) = φ g + ev φ s ∧ supp (g + s) ⊆ S := by
  by_cases l : g < ld s
  · have s0 : s ≠ 0 := by
      rintro rfl
      have : ld (0 : O) ≤ g := by obtain ⟨a, rfl⟩ := hg; exact (opow_le_opow_iff_right one_lt_omega0).2 (by simp)
      exact absurd l (not_lt.2 this)
    rw [ab (pow_ld s) l (ld_le s0)]
    have sS := hs (ld_mem s0)
    refine ⟨(ab (m.1 _ sS) (m.2 _ gS _ sS l) ?_).symm, hs⟩
    rw [ev_ne φ s0]; exact le_self_add
  · have n0 : g + s ≠ 0 := fun h => pow_ne hg (le_antisymm (h ▸ le_self_add) zero_le)
    have e1 : ld (g + s) = g := by
      refine le_antisymm (not_lt.1 fun l' => ?_) (by conv_lhs => rw [← ld_pow hg]
                                                     exact ld_mono le_self_add)
      exact absurd (pr (pow_ld (g + s)) l' (lt_ld (pow_ld _) ((not_lt.1 l).trans_lt l'))) (not_lt.2 (ld_le n0))
    have e2 : rest (g + s) = s := by
      have : rest (g + s) = g + s - ld (g + s) := rfl
      rw [this, e1, Ordinal.add_sub_cancel]
    rw [ev_ne φ n0, supp_ne n0, e1, e2]
    exact ⟨rfl, Finset.insert_subset gS hs⟩

theorem ev_add (S : Finset O) (φ : O → O) (m : Mv Pow S φ) (x : O) : ∀ y, supp x ⊆ S → supp y ⊆ S →
    ev φ (x + y) = ev φ x + ev φ y ∧ supp (x + y) ⊆ S := by
  induction x using WellFoundedLT.induction with
  | _ x ih =>
    intro y hx hy
    by_cases x0 : x = 0
    · subst x0; rw [zero_add, ev_zero, zero_add]; exact ⟨rfl, hy⟩
    obtain ⟨a, b⟩ := ih _ (rest_lt x0) y ((supp_rest x).trans hx) hy
    have e : x + y = ld x + (rest x + y) := by rw [← add_assoc, ← split' x0]
    obtain ⟨c, d⟩ := one S φ m (pow_ld x) (hx (ld_mem x0)) b
    rw [e, c, a, ev_ne φ x0, add_assoc]
    exact ⟨rfl, d⟩

theorem ev_id (t : O) : ev id t = t := by
  induction t using WellFoundedLT.induction with
  | _ t ih =>
    by_cases h0 : t = 0
    · subst h0; exact ev_zero _
    · rw [ev_ne _ h0, ih _ (rest_lt h0)]; exact (split' h0).symm

theorem gens : Gens Sm Pow supp rest ev where
  gen := supp_gen
  self := fun _ h => supp_pow h
  at_gen := fun φ _ h => ev_pow φ h
  cong := fun φ ψ t h => le_antisymm (ev_le φ ψ t fun g hg => (h g hg).le) (ev_le ψ φ t fun g hg => (h g hg).ge)
  fix := ev_id
  mono := fun S φ m s t => ev_mono S φ m s t
  le := ev_le
  top := ev_top
  back := ev_back
  base := fun S φ m a b c ha hb hc => by
    obtain ⟨h1, h2⟩ := ev_add S φ m a b ha hb
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : c = a + b := h
      show ev φ c = _; rw [this, h1]
    · have h' : ev φ c = ev φ (a + b) := by rw [h1]; exact h
      rcases lt_trichotomy c (a + b) with l | l | l
      · exact absurd h' (ev_mono S φ m _ _ hc h2 l).ne
      · exact l
      · exact absurd h'.symm (ev_mono S φ m _ _ h2 hc l).ne
  sub_le := fun t => Ordinal.sub_le_self _ _
  sub_supp := supp_rest

theorem tails (t : O) : ∃ T : Finset O, t ∈ T ∧ ∀ s ∈ T, supp s ⊆ supp t ∧ rest s ∈ T := by
  classical
  induction t using WellFoundedLT.induction with
  | _ t ih =>
    by_cases h0 : t = 0
    · subst h0; exact ⟨{0}, by simp, fun s hs => by rw [Finset.mem_singleton.1 hs, rest_zero]; simp⟩
    obtain ⟨T, a, b⟩ := ih _ (rest_lt h0)
    refine ⟨insert t T, Finset.mem_insert_self _ _, fun s hs => ?_⟩
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact ⟨subset_rfl, Finset.mem_insert_of_mem a⟩
    · exact ⟨(b s hs).1.trans (supp_rest t), Finset.mem_insert_of_mem (b s hs).2⟩

theorem clo (Z : Finset O) : ∃ S T, Pic Pow supp rest S T ∧ Z ⊆ T := by
  classical
  choose U u1 u2 using tails
  refine ⟨Z.biUnion supp, Z.biUnion supp ∪ Z.biUnion U, ⟨fun q hq => ?_, Finset.subset_union_left, fun t ht => ?_, fun t ht hG => ?_⟩,
    fun z hz => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z, hz, u1 z⟩)⟩
  · obtain ⟨z, -, h⟩ := Finset.mem_biUnion.1 hq; exact (supp_gen z q h).1
  · rcases Finset.mem_union.1 ht with h | h
    · obtain ⟨z, hz, h'⟩ := Finset.mem_biUnion.1 h
      rw [supp_pow (supp_gen z t h').1]; exact Finset.singleton_subset_iff.2 h
    · obtain ⟨z, hz, h'⟩ := Finset.mem_biUnion.1 h
      exact (u2 z t h').1.trans (Finset.subset_biUnion_of_mem supp hz)
  · rcases Finset.mem_union.1 ht with h | h
    · obtain ⟨z, hz, h'⟩ := Finset.mem_biUnion.1 h; exact absurd (supp_gen z t h').1 hG
    · obtain ⟨z, hz, h'⟩ := Finset.mem_biUnion.1 h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z, hz, (u2 z t h').2⟩)

variable {H : ℕ} {R : O → O → Prop}

/-- Copying a set with one point above the cut. -/
theorem cp1 {P : O → O → O → Prop} (H0 : 0 < H) (hR : ResH H P R) {x y : O} (h : R x y) (l : x < y) (n : ℕ) (z : Fin n → O) (hz : ∀ i, z i ≤ x) :
    ∃ w, Cp P R z w ∧ (∀ a, w a < x) ∧ ∀ a, z a < x → w a = z a := by
  refine ((hR x y).1 h).2 (Fin n) z (fun ⟨c, c1, c2⟩ => ?_) fun i => (hz i).trans_lt l
  have h01 : (⟨0, by omega⟩ : Fin (H + 1)) < ⟨1, by omega⟩ := by rw [Fin.mk_lt_mk]; omega
  exact absurd ((c2 _ _ h01).1) (not_lt.2 ((hz _).trans (c1 _)))

theorem gen (H0 : 0 < H) (hR : ResH H Sm R) (x y : O) (h : R x y) (l : x < y) : Pow x := by
  by_contra hx
  by_cases x0 : x = 0
  · obtain ⟨w, -, w2, -⟩ := cp1 H0 hR h l 1 (fun _ => x) fun _ => le_rfl
    exact absurd (w2 0) (by rw [x0]; exact not_lt.2 zero_le)
  have r0 : rest x ≠ 0 := fun h => hx (pow_of x0 h)
  have lx : ld x < x := by conv_rhs => rw [split' x0]
                           exact lt_add_of_pos_right _ (pos_iff_ne_zero.2 r0)
  obtain ⟨w, w1, w2, w3⟩ := cp1 H0 hR h l 3 ![ld x, rest x, x] (by
    intro i; fin_cases i
    exacts [lx.le, (rest_lt x0).le, le_rfl])
  have e : w 2 = w 0 + w 1 := (w1.2.1 0 1 2).1 (show x = ld x + rest x from split' x0)
  rw [w3 0 lx, w3 1 (rest_lt x0)] at e
  exact absurd (w2 2) (by rw [e]; change ¬ ld x + rest x < x; rw [← split' x0]; exact lt_irrefl _)

theorem cof (H0 : 0 < H) (hR : ResH H Sm R) (z β : O) (l : z < β) (h : R z β) (d : O) (hd : d < z) : ∃ u, Pow u ∧ d < u ∧ u < z := by
  have Gz := gen H0 hR z β h l
  by_cases d0 : d = 0
  · subst d0
    obtain ⟨w, w1, w2, w3⟩ := cp1 H0 hR h l 2 ![0, z] (by intro i; fin_cases i; exacts [zero_le, le_rfl])
    have : w 0 < w 1 := (w1.1 0 1).1 hd
    exact ⟨1, ⟨0, by simp⟩, zero_lt_one, (Order.one_le_iff_pos.2 (zero_le.trans_lt this)).trans_lt (w2 1)⟩
  have ld' := (ld_le d0).trans_lt hd
  obtain ⟨w, w1, w2, w3⟩ := cp1 H0 hR h l 2 ![ld d, z] (by intro i; fin_cases i; exacts [ld'.le, le_rfl])
  have e : w 1 = w 0 + w 1 := (w1.2.1 0 1 1).1 (show z = ld d + z from (ab Gz ld' le_rfl).symm)
  rw [w3 0 ld'] at e
  have e' := add_eq_right_iff_mul_omega0_le.1 e.symm
  refine ⟨ω ^ (log ω d + 1), ⟨_, rfl⟩, ?_, lt_of_le_of_lt ?_ (w2 1)⟩
  · simpa using lt_opow_succ_log_self one_lt_omega0 d
  · rw [opow_add, opow_one]; exact e'

theorem copy (H0 : 0 < H) (hR : ResH H Sm R) : CopH H Pow supp rest ev R where
  refl := reflH hR
  le := fun _ _ => leH hR
  trans := fun _ _ _ => transH hR
  mid := fun _ _ _ => midH hR
  gen := gen H0 hR
  copy := by
    intro α β h S T φ hp m hT short
    let E := T.equivFin
    let y : Fin T.card → O := fun i => ev φ (E.symm i)
    obtain ⟨w', w1, w2, w3⟩ := ((hR α β).1 h).2 _ y (fun ⟨c, c1, c2⟩ => short ⟨fun i => E.symm (c i), c1, c2⟩) fun i => hT _ (E.symm i).2
    let w : O → O := fun t => by classical exact if ht : t ∈ T then w' (E ⟨t, ht⟩) else 0
    have ew : ∀ t (ht : t ∈ T), w t = w' (E ⟨t, ht⟩) := fun t ht => by simp only [w, ht, dif_pos]
    have yE : ∀ t (ht : t ∈ T), y (E ⟨t, ht⟩) = ev φ t := fun t ht => by simp only [y, Equiv.symm_apply_apply]
    have W1 : ∀ s ∈ T, ∀ t ∈ T, ev φ s < ev φ t → w s < w t := fun s hs t ht l => by
      rw [ew s hs, ew t ht]; exact (w1.1 _ _).1 (by rwa [yE, yE])
    have W2 : ∀ r ∈ T, ∀ s ∈ T, ∀ t ∈ T, (ev φ t = ev φ r + ev φ s ↔ w t = w r + w s) := fun r hr s hs t ht => by
      have := w1.2.1 (E ⟨r, hr⟩) (E ⟨s, hs⟩) (E ⟨t, ht⟩)
      rw [yE, yE, yE] at this; rw [ew r hr, ew s hs, ew t ht]; exact this
    have W3 : ∀ s ∈ T, ∀ t ∈ T, R (ev φ s) (ev φ t) → R (w s) (w t) := fun s hs t ht l => by
      rw [ew s hs, ew t ht]; exact (w1.2.2 _ _).1 (by rwa [yE, yE])
    have W4 : ∀ t ∈ T, w t < α := fun t ht => by rw [ew t ht]; exact w2 _
    have W5 : ∀ t ∈ T, ev φ t < α → w t = ev φ t := fun t ht l => by
      rw [ew t ht, w3 _ (by rwa [yE]), yE]
    have eS : ∀ q ∈ S, ev φ q = φ q := fun q hq => ev_pow φ (hp.gen q hq)
    have w0 : ∀ q ∈ S, w q ≠ 0 := fun q hq h0 => by
      have := (W2 q (hp.mem hq) q (hp.mem hq) q (hp.mem hq)).2 (by rw [h0, add_zero])
      rw [eS q hq] at this
      exact absurd this (lt_add_of_pos_right _ (pos_iff_ne_zero.2 (pow_ne (m.1 q hq)))).ne
    let χ : O → O := fun q => ld (w q)
    have χw : ∀ q ∈ S, χ q ≤ w q := fun q hq => ld_le (w0 q hq)
    have χm : Mv Pow S χ := by
      refine ⟨fun q _ => pow_ld _, fun p hp' q hq l => ?_⟩
      have e : w q = w p + w q := (W2 p (hp.mem hp') q (hp.mem hq) q (hp.mem hq)).1 (by
        rw [eS p hp', eS q hq]; exact (ab (m.1 q hq) (m.2 p hp' q hq l) le_rfl).symm)
      by_contra hn
      have hn : ld (w q) ≤ ld (w p) := not_lt.1 hn
      have e' : ld (w p) + w q ≤ w q := by
        conv_rhs => rw [e]
        exact add_le_add (ld_le (w0 p hp')) le_rfl
      have e2 := add_eq_right_iff_mul_omega0_le.1 (le_antisymm e' le_add_self)
      have : ω ^ (log ω (w p) + 1) ≤ w q := by rw [opow_add, opow_one]; exact e2
      have h3 := (opow_le_iff_le_log one_lt_omega0 (w0 q hq)).1 this
      have h4 := (opow_le_opow_iff_right one_lt_omega0).1 hn
      exact absurd (h3.trans h4) (by simp)
    have χT : ∀ t, t ∈ T → ev χ t ≤ w t := fun t => by
      induction t using WellFoundedLT.induction with
      | _ t ih =>
        intro ht
        by_cases t0 : t = 0
        · subst t0; rw [ev_zero]; exact zero_le
        by_cases hG : Pow t
        · rw [ev_pow χ hG]
          have := hp.supp t ht; rw [supp_pow hG] at this
          exact χw t (this (by simp))
        have lS := hp.supp t ht (ld_mem t0)
        have rT := hp.sub t ht hG
        have := (W2 _ (hp.mem lS) _ rT t ht).1 (by rw [eS _ lS]; exact ev_ne φ t0)
        rw [this, ev_ne χ t0]
        exact add_le_add (χw _ lS) (ih _ (rest_lt t0) rT)
    refine ⟨χ, χm, fun q hq => (χw q hq).trans_lt (W4 q (hp.mem hq)), fun q hq l => ?_, fun p hp' t ht l => ?_⟩
    · have := W5 q (hp.mem hq) (by rwa [eS q hq])
      rw [eS q hq] at this
      show ld (w q) = _
      rw [this, ld_pow (m.1 q hq)]
    · have pT := hp.mem hp'
      have sp := hp.supp p pT
      rcases (leH hR l).eq_or_lt with e | l'
      · have : p = t := by
          rcases lt_trichotomy p t with q | q | q
          · exact absurd (ev_mono S φ m _ _ sp (hp.supp t ht) q) (by rw [eS p hp', e]; exact lt_irrefl _)
          · exact q
          · exact absurd (ev_mono S φ m _ _ (hp.supp t ht) sp q) (by rw [eS p hp', e]; exact lt_irrefl _)
        subst this; rw [ev_pow χ (hp.gen p hp')]; exact reflH hR _
      rw [← eS p hp'] at l l'
      have pt : p < t := (gens.lt_iff m sp (hp.supp t ht)).2 l'
      have k := W3 p pT t ht l
      have e1 : χ p = w p := ld_pow (gen H0 hR _ _ k (W1 p pT t ht l'))
      have k2 := ev_mono S χ χm p t sp (hp.supp t ht) pt
      rw [ev_pow χ (hp.gen p hp'), e1] at k2
      rw [e1]; exact midH hR k k2.le (χT t ht)

/-- Over `0, +`: the first point of a chain with `H + 1` points resembles every later point. -/
theorem first_sums (H0 : 0 < H) (hR : ResH H Sm R) (c : Fin (H + 1) → O) (hc : ∀ i j, i < j → c i < c j ∧ R (c i) (c j)) :
    ∀ β, c 0 ≤ β → R (c 0) β :=
  first hR gens (copy H0 hR) H0 clo (cof H0 hR) (hd_of_chain H c hc)

/-- **Over `0, +` no bound on the length of the chains is enough.** `R₀` is full resemblance. -/
theorem no_bound_sums (H0 : 0 < H) (hR : ResH H Sm R) {R₀ : O → O → Prop} (h₀ : ResP Sm R₀)
    (big : ∀ ξ : O, ∃ μ > ξ, ∀ β, μ ≤ β → R₀ μ β) {κ : O} (hκ : ∀ β, κ ≤ β → R₀ κ β) : ∃ α < κ, ∀ β, α ≤ β → R α β :=
  no_bound h₀ hR gens (copy H0 hR) H0 clo (cof H0 hR) big hκ

/-! ## The order alone -/

section Order
variable {M : Type*} [LinearOrder M]

def No (_ _ _ : M) : Prop := False

theorem gens_order : Gens (M := M) No (fun _ => True) (fun t => {t}) id (fun φ t => φ t) where
  gen := by simp
  self := fun _ _ => rfl
  at_gen := fun _ _ _ => rfl
  cong := fun φ ψ t h => h t (by simp)
  fix := fun _ => rfl
  mono := fun S φ m s t hs ht l => m.2 s (hs (by simp)) t (ht (by simp)) l
  le := fun φ ψ t h => h t (by simp)
  top := fun φ t g _ h => (h t (by simp)).2
  back := fun _ _ _ _ => trivial
  base := fun _ _ _ _ _ _ _ _ _ => Iff.rfl
  sub_le := fun _ => le_rfl
  sub_supp := fun _ => subset_rfl

theorem copy_order {R : M → M → Prop} (hR : ResH H No R) : CopH H (fun _ => True) (fun t : M => {t}) id (fun φ t => φ t) R where
  refl := reflH hR
  le := fun _ _ => leH hR
  trans := fun _ _ _ => transH hR
  mid := fun _ _ _ => midH hR
  gen := fun _ _ _ _ => trivial
  copy := by
    intro α β h S T φ hp m hT short
    let E := T.equivFin
    let y : Fin T.card → M := fun i => φ (E.symm i)
    obtain ⟨w', w1, w2, w3⟩ := ((hR α β).1 h).2 _ y (fun ⟨c, c1, c2⟩ => short ⟨fun i => E.symm (c i), c1, c2⟩) fun i => hT _ (E.symm i).2
    let w : M → M := fun t => by classical exact if ht : t ∈ T then w' (E ⟨t, ht⟩) else t
    have ew : ∀ t (ht : t ∈ T), w t = w' (E ⟨t, ht⟩) := fun t ht => by simp only [w, ht, dif_pos]
    have yE : ∀ t (ht : t ∈ T), y (E ⟨t, ht⟩) = φ t := fun t ht => by simp only [y, Equiv.symm_apply_apply]
    refine ⟨w, ⟨fun _ _ => trivial, fun p hp' q hq l => ?_⟩, fun q hq => ?_, fun q hq l => ?_, fun p hp' t ht l => ?_⟩
    · rw [ew p (hp.mem hp'), ew q (hp.mem hq)]; exact (w1.1 _ _).1 (by rw [yE, yE]; exact m.2 p hp' q hq l)
    · rw [ew q (hp.mem hq)]; exact w2 _
    · rw [ew q (hp.mem hq), w3 _ (by rwa [yE]), yE]
    · show R (w p) (w t)
      rw [ew p (hp.mem hp'), ew t ht]; exact (w1.2.2 _ _).1 (by rwa [yE, yE])

theorem cof_order (H0 : 0 < H) {R : M → M → Prop} (hR : ResH H No R) (z β : M) (l : z < β) (h : R z β) (d : M) (hd : d < z) :
    ∃ u, True ∧ d < u ∧ u < z := by
  obtain ⟨w, w1, w2, w3⟩ := ((hR z β).1 h).2 (Fin 2) ![d, z] (fun ⟨c, c1, c2⟩ => by
    have h01 : (⟨0, by omega⟩ : Fin (H + 1)) < ⟨1, by omega⟩ := by rw [Fin.mk_lt_mk]; omega
    refine absurd (c2 _ _ h01).1 (not_lt.2 (le_trans ?_ (c1 _)))
    generalize c ⟨1, by omega⟩ = i
    fin_cases i
    exacts [hd.le, le_rfl]) (by intro i; fin_cases i; exacts [hd.trans l, l])
  have : w 0 < w 1 := (w1.1 0 1).1 hd
  rw [w3 0 hd] at this
  exact ⟨w 1, trivial, this, w2 1⟩

/-- Over the order alone no bound on the length of the chains is enough. -/
theorem no_bound_order [WellFoundedLT M] (H0 : 0 < H) {R R₀ : M → M → Prop} (hR : ResH H No R) (h₀ : ResP No R₀)
    (big : ∀ ξ : M, ∃ μ > ξ, ∀ β, μ ≤ β → R₀ μ β) {κ : M} (hκ : ∀ β, κ ≤ β → R₀ κ β) : ∃ α < κ, ∀ β, α ≤ β → R α β :=
  no_bound h₀ hR gens_order (copy_order hR) H0
    (fun Z => ⟨Z, Z, ⟨fun _ _ => trivial, subset_rfl, fun _ ht => Finset.singleton_subset_iff.2 ht, fun _ ht _ => ht⟩, subset_rfl⟩)
    (cof_order H0 hR) big hκ
end Order

#print axioms no_bound_sums
#print axioms no_bound_order
end LogicUnity.CrossRepo.RoadFoothillsSums
