import LogicUnity.CrossRepo.RoadFoothillsSums
import LogicUnity.CrossRepo.RoadFoothillsSlots

/-!
# Copying closed sets with at most `n` new powers of `ω`, over `0, +`

A foothill (region U, lane F, 26 December 2026). Order 1 only; nothing on orders 2 and 3, on labelled
patterns, or on the systems E and I.

`ResF n R`: `R α β` holds iff each finite set `T` of points below `β`, built from a finite set `S` of powers of `ω` of which at most `n`
are `≥ α`, can be copied below `α`: the powers are moved by a map `χ` that keeps the order and fixes those below `α`, the points by
the same sums (`ev χ`), and `R` between powers and points is kept both ways.

A picture (`Pict n`) says for `n` powers `g 0 < g 1 < …` how far each reaches: up to `val g k a = g (n-1) · k (n-1) + … + g 0 · k 0 + a`.
The pictures are well-quasi-ordered. `few`: the five properties for `RoadFoothillsSlots.full` hold, so a point of the last class of
iterated limits of powers resembles every later point.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsFew
open Ordinal RoadFoothillsHeads RoadFoothillsSums RoadFoothillsSlots
open RoadFoothillsPowers (rest rest_lt split)

variable {n : ℕ} {R : O → O → Prop}

def ResF (n : ℕ) (R : O → O → Prop) : Prop := ∀ α β, R α β ↔ α ≤ β ∧ ∀ S T : Finset O, (∀ q ∈ S, Pow q) → S ⊆ T → (∀ t ∈ T, supp t ⊆ S) →
  (∀ t ∈ T, t < β) → (S.filter (α ≤ ·)).card ≤ n → ∃ χ, Mv Pow S χ ∧ (∀ t ∈ T, ev χ t < α) ∧ (∀ q ∈ S, q < α → χ q = q) ∧
    ∀ p ∈ S, ∀ t ∈ T, (R p t ↔ R (χ p) (ev χ t))

/-- There is such a relation. -/
theorem exists_resF (n : ℕ) : ∃ R, ResF n R := by
  classical
  let F : ∀ β : O, (∀ γ, γ < β → O → Prop) → O → Prop := fun β ih α => α ≤ β ∧ ∀ S T : Finset O, (∀ q ∈ S, Pow q) → S ⊆ T →
    (∀ t ∈ T, supp t ⊆ S) → (∀ t ∈ T, t < β) → (S.filter (α ≤ ·)).card ≤ n → ∃ χ, Mv Pow S χ ∧ (∀ t ∈ T, ev χ t < α) ∧
      (∀ q ∈ S, q < α → χ q = q) ∧ ∀ p ∈ S, ∀ t ∈ T, ((∃ h : t < β, ih t h p) ↔ ∃ h : ev χ t < β, ih (ev χ t) h (χ p))
  let G : O → O → Prop := (wellFounded_lt (α := O)).fix F
  have hG : ∀ β, G β = F β fun γ _ => G γ := fun β => WellFounded.fix_eq _ _ _
  refine ⟨fun α β => G β α, fun α β => ?_⟩
  show G β α ↔ _
  rw [hG]
  refine and_congr_right fun l => forall_congr' fun S => forall_congr' fun T => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun hb => forall_congr' fun _ => exists_congr fun χ => and_congr_right fun _ =>
    and_congr_right fun hα => and_congr_right fun _ => forall_congr' fun p => forall_congr' fun _ => forall_congr' fun t => forall_congr' fun ht => ?_
  have e1 : (∃ h : t < β, G t p) ↔ G t p := ⟨fun ⟨_, h⟩ => h, fun h => ⟨hb t ht, h⟩⟩
  have e2 : (∃ h : ev χ t < β, G (ev χ t) (χ p)) ↔ G (ev χ t) (χ p) := ⟨fun ⟨_, h⟩ => h, fun h => ⟨(hα t ht).trans_le l, h⟩⟩
  exact iff_congr e1 e2

theorem leF (h : ResF n R) {x y : O} (k : R x y) : x ≤ y := ((h x y).1 k).1

theorem midF (h : ResF n R) (x y z : O) (k : R x z) (h1 : x ≤ y) (h2 : y ≤ z) : R x y :=
  (h x y).2 ⟨h1, fun S T a b c d => ((h x z).1 k).2 S T a b c fun t ht => (d t ht).trans_le h2⟩

theorem ev_fix {χ : O → O} {t : O} (h : ∀ q ∈ supp t, χ q = q) : ev χ t = t := by
  rw [gens.cong χ id t h, ev_id]

theorem reflF (h : ResF n R) (x : O) : R x x :=
  (h x x).2 ⟨le_rfl, fun S T a _ _ d _ => ⟨id, ⟨a, fun _ _ _ _ l => l⟩, fun t ht => by rw [ev_id]; exact d t ht, fun _ _ _ => rfl,
    fun p _ t _ => by rw [ev_id]; rfl⟩⟩

theorem genF (h : ResF n R) (x y : O) (k : R x y) (l : x < y) : Pow x := by
  classical
  by_contra hx
  have hs : ∀ q ∈ supp x, q < x := fun q hq => lt_of_le_of_ne (supp_gen x q hq).2 fun e => hx (e ▸ (supp_gen x q hq).1)
  obtain ⟨χ, -, h2, h3, -⟩ := ((h x y).1 k).2 (supp x) (insert x (supp x)) (fun q hq => (supp_gen x q hq).1) (Finset.subset_insert _ _)
    (fun t ht => by
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact subset_rfl
      · rw [supp_pow (supp_gen x t ht).1]; exact Finset.singleton_subset_iff.2 ht)
    (fun t ht => by
      rcases Finset.mem_insert.1 ht with rfl | ht
      exacts [l, (hs t ht).trans l])
    (by rw [Finset.filter_eq_empty_iff.2 fun q hq => not_le.2 (hs q hq)]; simp)
  have := h2 x (Finset.mem_insert_self _ _)
  rw [ev_fix fun q hq => h3 q hq (hs q hq)] at this
  exact lt_irrefl _ this

/-! ## Composition -/

theorem ldr {g s : O} (hg : Pow g) (l : ¬ g < ld s) : ld (g + s) = g ∧ rest (g + s) = s := by
  have n0 : g + s ≠ 0 := fun h => pow_ne hg (le_antisymm (h ▸ le_self_add) zero_le)
  have e1 : ld (g + s) = g := by
    refine le_antisymm (not_lt.1 fun l' => ?_) (by conv_lhs => rw [← ld_pow hg]
                                                   exact ld_mono le_self_add)
    exact absurd (pr (pow_ld (g + s)) l' (lt_ld (pow_ld _) ((not_lt.1 l).trans_lt l'))) (not_lt.2 (ld_le n0))
  refine ⟨e1, ?_⟩
  have : rest (g + s) = g + s - ld (g + s) := rfl
  rw [this, e1, Ordinal.add_sub_cancel]

theorem ld_zero_le {g : O} (hg : Pow g) : ¬ g < ld 0 := by
  obtain ⟨a, rfl⟩ := hg; exact not_lt.2 ((opow_le_opow_iff_right one_lt_omega0).2 (by simp))

theorem ev_parts (φ : O → O) (t : O) (m : Mv Pow (supp t) φ) (h : t ≠ 0) : ev φ t ≠ 0 ∧ ld (ev φ t) = φ (ld t) ∧ rest (ev φ t) = ev φ (rest t) := by
  induction t using WellFoundedLT.induction with
  | _ t ih =>
    have hP := m.1 _ (ld_mem h)
    have key : ¬ φ (ld t) < ld (ev φ (rest t)) := by
      by_cases r0 : rest t = 0
      · rw [r0, ev_zero]; exact ld_zero_le hP
      · rw [(ih _ (rest_lt h) (m.sub (supp_rest t)) r0).2.1]
        exact not_lt.2 (m.le (supp_rest t (ld_mem r0)) (ld_mem h) (ld_mono (rest_lt h).le))
    rw [ev_ne φ h]
    exact ⟨fun h' => pow_ne hP (le_antisymm (h' ▸ le_self_add) zero_le), ldr hP key⟩

theorem ev_comp (φ χ : O → O) (t : O) : Mv Pow (supp t) φ → supp (ev φ t) = (supp t).image φ ∧ ev χ (ev φ t) = ev (χ ∘ φ) t := by
  induction t using WellFoundedLT.induction with
  | _ t ih =>
    intro m
    by_cases h : t = 0
    · subst h; simp [ev_zero, supp_zero]
    obtain ⟨a, b, c⟩ := ev_parts φ t m h
    obtain ⟨d, e'⟩ := ih _ (rest_lt h) (m.sub (supp_rest t))
    rw [supp_ne a, ev_ne χ a, b, c, d, e', supp_ne h, Finset.image_insert, ev_ne _ h]
    exact ⟨rfl, rfl⟩

/-- A copy of what is already a moved picture. -/
theorem copyF (h : ResF n R) {α β : O} (k : R α β) (S T : Finset O) (hS : ∀ q ∈ S, Pow q) (hST : S ⊆ T) (hT : ∀ t ∈ T, supp t ⊆ S) (ψ : O → O)
    (m : Mv Pow S ψ) (hb : ∀ t ∈ T, ev ψ t < β) (hc : (S.filter (α ≤ ψ ·)).card ≤ n) : ∃ χ, Mv Pow S χ ∧ (∀ t ∈ T, ev χ t < α) ∧
      (∀ q ∈ S, ψ q < α → χ q = ψ q) ∧ ∀ p ∈ S, ∀ t ∈ T, (R (ψ p) (ev ψ t) ↔ R (χ p) (ev χ t)) := by
  classical
  have hs : ∀ t ∈ T, supp (ev ψ t) = (supp t).image ψ := fun t ht => (ev_comp ψ id t (m.sub (hT t ht))).1
  obtain ⟨χ, c1, c2, c3, c4⟩ := ((h α β).1 k).2 (S.image ψ) (T.image (ev ψ)) (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq; exact m.1 p hp)
    (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      exact Finset.mem_image.2 ⟨p, hST hp, ev_pow ψ (hS p hp)⟩)
    (fun t ht => by
      obtain ⟨s, hs', rfl⟩ := Finset.mem_image.1 ht; rw [hs s hs']; exact Finset.image_subset_image (hT s hs'))
    (fun t ht => by obtain ⟨s, hs', rfl⟩ := Finset.mem_image.1 ht; exact hb s hs')
    (by rw [Finset.filter_image]; exact Finset.card_image_le.trans hc)
  have hcomp : ∀ t ∈ T, ev χ (ev ψ t) = ev (χ ∘ ψ) t := fun t ht => (ev_comp ψ χ t (m.sub (hT t ht))).2
  refine ⟨χ ∘ ψ, ⟨fun q hq => c1.1 _ (Finset.mem_image_of_mem ψ hq), fun p hp q hq l =>
    c1.2 _ (Finset.mem_image_of_mem ψ hp) _ (Finset.mem_image_of_mem ψ hq) (m.2 p hp q hq l)⟩, fun t ht => ?_, fun q hq l => ?_, fun p hp t ht => ?_⟩
  · rw [← hcomp t ht]; exact c2 _ (Finset.mem_image_of_mem _ ht)
  · exact c3 _ (Finset.mem_image_of_mem ψ hq) l
  · rw [← hcomp t ht]; exact c4 _ (Finset.mem_image_of_mem ψ hp) _ (Finset.mem_image_of_mem _ ht)

theorem transF (h : ResF n R) (x y z : O) (h1 : R x y) (h2 : R y z) : R x z := by
  have xy := leF h h1
  refine (h x z).2 ⟨xy.trans (leF h h2), fun S T a b c d e' => ?_⟩
  obtain ⟨ψ, p1, p2, p3, p4⟩ := ((h y z).1 h2).2 S T a b c d ((Finset.card_le_card fun q hq => by
    simp only [Finset.mem_filter] at hq ⊢; exact ⟨hq.1, xy.trans hq.2⟩).trans e')
  obtain ⟨χ, q1, q2, q3, q4⟩ := copyF h h1 S T a b c ψ p1 p2 ((Finset.card_le_card fun q hq => by
    simp only [Finset.mem_filter] at hq ⊢
    refine ⟨hq.1, not_lt.1 fun l => ?_⟩
    have := hq.2; rw [p3 q hq.1 (l.trans_le xy)] at this; exact absurd l (not_lt.2 this)).trans e')
  refine ⟨χ, q1, q2, fun q hq l => ?_, fun p hp t ht => (p4 p hp t ht).trans (q4 p hp t ht)⟩
  have := p3 q hq (l.trans_le xy)
  rw [q3 q hq (by rw [this]; exact l), this]

/-! ## Pictures -/

abbrev Pict (n : ℕ) := Fin n → (Fin n → ℕ) × O

/-- `g (m-1) · k (m-1) + … + g 0 · k 0 + a`. -/
noncomputable def val : (m : ℕ) → (Fin m → O) → (Fin m → ℕ) → O → O
  | 0, _, _, a => a
  | m + 1, g, k, a => g (Fin.last m) * k (Fin.last m) + val m (fun i => g i.castSucc) (fun i => k i.castSucc) a

theorem val_mono : ∀ (m : ℕ) (g : Fin m → O) (k k' : Fin m → ℕ) (a a' : O), (∀ i, k i ≤ k' i) → a ≤ a' → val m g k a ≤ val m g k' a'
  | 0, _, _, _, _, _, _, h => h
  | m + 1, g, k, k', a, a', h, h' => add_le_add (mul_le_mul_right (by exact_mod_cast h _) _) (val_mono m _ _ _ _ _ (fun i => h _) h')

theorem mul_lt {g c : O} (hc : Pow c) (l : g < c) (k : ℕ) : g * k < c := by
  induction k with
  | zero => simpa using pos_iff_ne_zero.2 (pow_ne hc)
  | succ k ih => rw [Nat.cast_succ, mul_add, mul_one]; exact pr hc ih l

theorem val_lt {c : O} (hc : Pow c) : ∀ (m : ℕ) (g : Fin m → O) (k : Fin m → ℕ) (a : O), (∀ i, g i < c) → a < c → val m g k a < c
  | 0, _, _, _, _, h => h
  | m + 1, g, k, a, h, h' => pr hc (mul_lt hc (h _) _) (val_lt hc m _ _ _ (fun i => h _) h')

theorem val_zero : ∀ (m : ℕ) (g : Fin m → O) (a : O), val m g (fun _ => 0) a = a
  | 0, _, _ => rfl
  | m + 1, g, a => by simp only [val, Nat.cast_zero, mul_zero, zero_add]; exact val_zero m _ a

/-- One more summand in front. -/
theorem val_add : ∀ (m : ℕ) (g : Fin m → O) (k : Fin m → ℕ) (a : O) (j : Fin m), (∀ i, j < i → k i = 0) →
    g j + val m g k a = val m g (fun i => (if i = j then 1 else 0) + k i) a
  | 0, _, _, _, j, _ => j.elim0
  | m + 1, g, k, a, j, h => by
    refine Fin.lastCases (fun h => ?_) (fun j h => ?_) j h
    · simp only [val, if_true, Nat.cast_add, Nat.cast_one, mul_add, mul_one, ← add_assoc]
      congr 2; funext i; simp [(Fin.castSucc_lt_last i).ne]
    · have k0 : k (Fin.last m) = 0 := h _ (Fin.castSucc_lt_last j)
      have := val_add m (fun i => g i.castSucc) (fun i => k i.castSucc) a j fun i hi => h _ (Fin.castSucc_lt_castSucc_iff.2 hi)
      simp only [val, k0, (Fin.castSucc_lt_last j).ne', if_false, Nat.cast_zero, mul_zero, zero_add, add_zero, this, Fin.castSucc_inj]

theorem ev_mul (S : Finset O) (φ : O → O) (m : Mv Pow S φ) {g : O} (hg : Pow g) (gS : g ∈ S) (k : ℕ) :
    ev φ (g * k) = φ g * k ∧ supp (g * k) ⊆ S := by
  induction k with
  | zero => simp [ev_zero, supp_zero]
  | succ k ih =>
    have := ev_add S φ m (g * k) g ih.2 (by rw [supp_pow hg]; exact Finset.singleton_subset_iff.2 gS)
    rw [Nat.cast_succ, mul_add, mul_one, this.1, ih.1, ev_pow φ hg, mul_add, mul_one]
    exact ⟨rfl, this.2⟩

theorem ev_val (S : Finset O) (φ : O → O) (hm : Mv Pow S φ) (a : O) (ha : supp a ⊆ S) (ha' : ev φ a = a) :
    ∀ (m : ℕ) (g g' : Fin m → O) (k : Fin m → ℕ), (∀ i, k i ≠ 0 → Pow (g i) ∧ g i ∈ S ∧ φ (g i) = g' i) →
      ev φ (val m g k a) = val m g' k a ∧ supp (val m g k a) ⊆ S
  | 0, _, _, _, _ => ⟨ha', ha⟩
  | m + 1, g, g', k, h => by
    obtain ⟨h1, h2⟩ := ev_val S φ hm a ha ha' m (fun i => g i.castSucc) (fun i => g' i.castSucc) (fun i => k i.castSucc) fun i => h _
    by_cases k0 : k (Fin.last m) = 0
    · simp only [val, k0, Nat.cast_zero, mul_zero, zero_add]; exact ⟨h1, h2⟩
    · obtain ⟨p1, p2, p3⟩ := h _ k0
      obtain ⟨m1, m2⟩ := ev_mul S φ hm p1 p2 (k (Fin.last m))
      obtain ⟨a1, a2⟩ := ev_add S φ hm _ _ m2 h2
      simp only [val]; rw [a1, m1, h1, p3]; exact ⟨rfl, a2⟩

/-- Every point over the generators `g i` and points below `a` has the form `val`. -/
theorem form (m : ℕ) (g : Fin m → O) (gm : StrictMono g) (a : O) (t : O) :
    (∀ q ∈ supp t, q < a ∨ ∃ i, g i = q ∧ a ≤ q) → ∃ (k : Fin m → ℕ) (b : O), t = val m g k b ∧ supp b ⊆ supp t ∧ (∀ q ∈ supp b, q < a) ∧
      ∀ i, k i ≠ 0 → g i ∈ supp t ∧ a ≤ g i := by
  induction t using WellFoundedLT.induction with
  | _ t ih =>
    intro h
    by_cases t0 : t = 0
    · subst t0; exact ⟨fun _ => 0, 0, (val_zero m g 0).symm, subset_rfl, by simp [supp_zero], by simp⟩
    rcases h _ (ld_mem t0) with l | ⟨j, hj, haj⟩
    · exact ⟨fun _ => 0, t, (val_zero m g t).symm, subset_rfl, fun q hq => (supp_le t q hq).2.trans_lt l, by simp⟩
    obtain ⟨k, b, e1, e2, e3, e4⟩ := ih _ (rest_lt t0) fun q hq => h q (supp_rest t hq)
    refine ⟨fun i => (if i = j then 1 else 0) + k i, b, ?_, e2.trans (supp_rest t), e3, fun i hi => ?_⟩
    · rw [← val_add m g k b j fun i hij => ?_, ← e1, hj]; exact split' t0
      by_contra hk
      exact absurd ((supp_le t _ (supp_rest t (e4 i hk).1)).2) (not_le.2 (hj ▸ gm hij))
    · by_cases ij : i = j
      · subst ij; exact ⟨hj ▸ ld_mem t0, hj ▸ haj⟩
      · have : k i ≠ 0 := by simpa [ij] using hi
        exact ⟨supp_rest t (e4 i this).1, (e4 i this).2⟩

/-- The picture `π` occurs strictly between `ξ` and `β`. -/
def Occ (n : ℕ) (R : O → O → Prop) (π : Pict n) (ξ β : O) : Prop := ∃ g : Fin n → O, StrictMono g ∧ (∀ i, Pow (g i) ∧ ξ < g i ∧ g i < β) ∧
  ∀ i, val n g (π i).1 (π i).2 < β ∧ (g i ≤ val n g (π i).1 (π i).2 → R (g i) (val n g (π i).1 (π i).2))

/-- A bound for the parameters. -/
noncomputable def par (π : Pict n) : O := Finset.univ.sup fun i => (π i).2

theorem par_le (π : Pict n) (i : Fin n) : (π i).2 ≤ par π := Finset.le_sup (f := fun i => (π i).2) (Finset.mem_univ i)

theorem occ_mono (h : ResF n R) (σ π : Pict n) (ξ β : O) (l : σ ≤ π) (_ : par σ ≤ ξ) : Occ n R π ξ β → Occ n R σ ξ β := by
  rintro ⟨g, g1, g2, g3⟩
  refine ⟨g, g1, g2, fun i => ?_⟩
  have k := val_mono n g _ _ _ _ (l i).1 (l i).2
  exact ⟨k.trans_lt (g3 i).1, fun q => midF h _ _ _ ((g3 i).2 (q.trans k)) q k⟩

theorem occ_wide (π : Pict n) (ξ ξ' β β' : O) (h1 : ξ' ≤ ξ) (h2 : β ≤ β') : Occ n R π ξ β → Occ n R π ξ' β' := by
  rintro ⟨g, g1, g2, g3⟩
  exact ⟨g, g1, fun i => ⟨(g2 i).1, h1.trans_lt (g2 i).2.1, (g2 i).2.2.trans_le h2⟩, fun i => ⟨(g3 i).1.trans_le h2, (g3 i).2⟩⟩

theorem occ_chain (h : ResF n R) (c : ℕ → O) (cP : ∀ i, Pow (c i)) (cm : StrictMono c) (cR : ∀ i j, i < j → R (c i) (c j)) (π : Pict n)
    (ξ : O) (h1 : par π ≤ ξ) (h2 : ξ < c 0) : Occ n R π ξ (c n) := by
  have lt : ∀ i, val n (fun i : Fin n => c i) (π i).1 (π i).2 < c n := fun i =>
    val_lt (cP n) n _ _ _ (fun j => cm j.2) (((par_le π i).trans h1).trans_lt (h2.trans_le (cm.monotone (Nat.zero_le n))))
  exact ⟨fun i => c i, fun i j l => cm l, fun i => ⟨cP i, h2.trans_le (cm.monotone (Nat.zero_le _)), cm i.2⟩,
    fun i => ⟨lt i, fun q => midF h _ _ _ (cR i n i.2) q (lt i).le⟩⟩

/-- `a` is a limit of powers of `ω`. -/
def Lim (a : O) : Prop := ∀ ξ < a, ∃ u, Pow u ∧ ξ < u ∧ u < a

theorem Lim.pow {a : O} (h : Lim a) (h0 : 0 < a) : Pow a := by
  have := ld_le h0.ne'
  rcases this.eq_or_lt with e | l
  · rw [← e]; exact pow_ld a
  · obtain ⟨u, u1, u2, u3⟩ := h _ l
    have := ld_mono u3.le; rw [ld_pow u1] at this
    exact absurd u2 (not_lt.2 this)

/-- **The property `lose`.** -/
theorem lose (h : ResF n R) {a : O} (ha : Lim a) (a0 : 0 < a) {b : O} (ab' : a < b) (hR : ¬ R a b) :
    ∃ π : Pict n, par π < a ∧ ¬ Seen (Occ n R) a π ∧ ∀ ξ < a, Occ n R π ξ b := by
  classical
  -- the first point that `a` does not reach
  obtain ⟨b₀, ⟨b1, b2⟩, bm⟩ := (wellFounded_lt (α := O)).has_min {b | a < b ∧ ¬ R a b} ⟨b, ab', hR⟩
  have b0b : b₀ ≤ b := not_lt.1 (bm b ⟨ab', hR⟩)
  have up : ∀ γ, a ≤ γ → γ < b₀ → R a γ := fun γ l l' => by
    rcases l.eq_or_lt with rfl | l
    · exact reflF h _
    · by_contra k; exact bm γ ⟨l, k⟩ l'
  have aP := ha.pow a0
  have b2' := b2
  rw [h a b₀] at b2'
  push Not at b2'
  obtain ⟨S, T, hS, hST, hT, hb, hc, hno⟩ := b2' b1.le
  let S₁ := S.filter (a ≤ ·)
  let k := S₁.card
  have kn : k ≤ n := hc
  let f : Fin k ↪o O := S₁.orderEmbOfFin rfl
  have fS : ∀ j, f j ∈ S ∧ a ≤ f j := fun j => Finset.mem_filter.1 (S₁.orderEmbOfFin_mem rfl j)
  have fsur : ∀ q ∈ S, a ≤ q → ∃ j, f j = q := fun q hq l => by
    have : q ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hq, l⟩)
    exact this
  -- the new powers with other powers in front
  have fill : ∀ ξ < a, ∃ g : Fin n → O, StrictMono g ∧ (∀ i, Pow (g i) ∧ ξ < g i ∧ g i < b₀) ∧ (∀ i : Fin n, i.1 < n - k → g i < a) ∧
      ∀ (i : Fin n) (j : Fin k), i.1 = j + (n - k) → g i = f j := fun ξ hξ => by
    choose u u1 u2 u3 using ha
    let P := {x // x < a}
    let nx : P → P := fun x => ⟨u x.1 x.2, u3 x.1 x.2⟩
    let d : ℕ → P := fun i => nx^[i + 1] ⟨ξ, hξ⟩
    have ds : ∀ i, d (i + 1) = nx (d i) := fun i => Function.iterate_succ_apply' _ _ _
    have dm : StrictMono fun i => (d i).1 := strictMono_nat_of_lt_succ fun i => by rw [ds]; exact u2 _ _
    have dP : ∀ i, Pow (d i).1 := fun i => by
      cases i with
      | zero => exact u1 _ _
      | succ i => rw [ds]; exact u1 _ _
    have d0 : ∀ i, ξ < (d i).1 := fun i => (u2 ξ hξ).trans_le (dm.monotone (Nat.zero_le i))
    refine ⟨fun i => if hi : i.1 < n - k then (d i).1 else f ⟨i - (n - k), by omega⟩, fun i j l => ?_, fun i => ?_, fun i hi => ?_, fun i j e' => ?_⟩
    · have l' : i.1 < j.1 := l
      by_cases hj : j.1 < n - k
      · have hi : i.1 < n - k := by omega
        simp only [hi, hj, dif_pos]; exact dm l'
      · by_cases hi : i.1 < n - k
        · simp only [hi, hj, dif_pos, dif_neg, not_false_eq_true]; exact (d i).2.trans_le (fS _).2
        · simp only [hi, hj, dif_neg, not_false_eq_true]; exact f.strictMono (by rw [Fin.mk_lt_mk]; omega)
    · by_cases hi : i.1 < n - k
      · simp only [hi, dif_pos]; exact ⟨dP _, d0 _, (d _).2.trans b1⟩
      · simp only [hi, dif_neg, not_false_eq_true]
        exact ⟨hS _ (fS _).1, hξ.trans_le (fS _).2, hb _ (hST (fS _).1)⟩
    · simp only [hi, dif_pos]; exact (d i).2
    · have hi : ¬ i.1 < n - k := by omega
      simp only [hi, dif_neg, not_false_eq_true]; congr 1; ext; simp only; omega
  -- how far each new power reaches in `T`
  have far : ∀ q ∈ S, ∃ t ∈ T, q ≤ t ∧ R q t ∧ ∀ s ∈ T, R q s → s ≤ t := fun q hq => by
    obtain ⟨t, ht, hm⟩ := (T.filter (R q ·)).exists_max_image id ⟨q, Finset.mem_filter.2 ⟨hST hq, reflF h q⟩⟩
    have := Finset.mem_filter.1 ht
    exact ⟨t, this.1, leF h this.2, this.2, fun s hs k => hm s (Finset.mem_filter.2 ⟨hs, k⟩)⟩
  choose! r r1 r2 r3 r4 using far
  obtain ⟨g₀, g1, g2, g3, g4⟩ := fill 0 a0
  have big : ∀ i, a ≤ g₀ i → ∃ j : Fin k, i.1 = j + (n - k) := fun i l => by
    have : ¬ i.1 < n - k := fun hi => absurd (g3 i hi) (not_lt.2 l)
    exact ⟨⟨i - (n - k), by omega⟩, by simp only; omega⟩
  have pos : ∀ j : Fin k, ∃ i : Fin n, i.1 = j + (n - k) := fun j => ⟨⟨j + (n - k), by omega⟩, rfl⟩
  have fm : ∀ t ∈ T, ∃ (c : Fin n → ℕ) (x : O), t = val n g₀ c x ∧ supp x ⊆ supp t ∧ (∀ q ∈ supp x, q < a) ∧ ∀ i, c i ≠ 0 → g₀ i ∈ supp t ∧ a ≤ g₀ i :=
    fun t ht => form n g₀ g1 a t fun q hq => by
      rcases lt_or_ge q a with l | l
      · exact .inl l
      · obtain ⟨j, hj⟩ := fsur q (hT t ht hq) l
        obtain ⟨i, hi⟩ := pos j
        exact .inr ⟨i, (g4 i j hi).trans hj, l⟩
  choose! c x x1 x2 x3 x4 using fm
  have xa : ∀ t ∈ T, x t < a := fun t ht => by
    have := gens.top id (x t) a aP fun q hq => ⟨(supp_gen _ q hq).1, x3 t ht q hq⟩
    rwa [ev_id] at this
  let π : Pict n := fun i => if a ≤ g₀ i then (c (r (g₀ i)), x (r (g₀ i))) else (fun _ => 0, 0)
  have gS : ∀ i, a ≤ g₀ i → g₀ i ∈ S := fun i l => by
    obtain ⟨j, hj⟩ := big i l; rw [g4 i j hj]; exact (fS j).1
  have pa : par π < a := (Finset.sup_lt_iff (by exact a0)).2 fun i _ => by
    simp only [π]; split_ifs with l
    exacts [xa _ (r1 _ (gS i l)), a0]
  -- the value does not depend on the powers in front
  have same : ∀ g : Fin n → O, (∀ (i : Fin n) (j : Fin k), i.1 = j + (n - k) → g i = f j) → ∀ t ∈ T, val n g (c t) (x t) = t := fun g hg t ht => by
    have := (ev_val S id ⟨hS, fun _ _ _ _ l => l⟩ (x t) ((x2 t ht).trans (hT t ht)) (ev_id _) n g₀ g (c t) fun i hi => by
      obtain ⟨p1, p2⟩ := x4 t ht i hi
      obtain ⟨j, hj⟩ := big i p2
      exact ⟨(g2 i).1, hT t ht p1, (g4 i j hj).trans (hg i j hj).symm⟩).1
    rw [ev_id, ← x1 t ht] at this; exact this.symm
  refine ⟨π, pa, fun seen => b2 ?_, fun ξ hξ => ?_⟩
  swap
  · obtain ⟨g, m1, m2, m3, m4⟩ := fill ξ hξ
    refine occ_wide _ _ _ _ _ le_rfl b0b ⟨g, m1, m2, fun i => ?_⟩
    by_cases l : a ≤ g₀ i
    · obtain ⟨j, hj⟩ := big i l
      have e' : g i = g₀ i := (m4 i j hj).trans (g4 i j hj).symm
      have := same g m4 (r (g₀ i)) (r1 _ (gS i l))
      simp only [π, l, if_true, this, e']
      exact ⟨hb _ (r1 _ (gS i l)), fun _ => r3 _ (gS i l)⟩
    · simp only [π, l, if_false, val_zero]
      exact ⟨a0.trans b1, fun q => absurd q (not_le.2 (zero_le.trans_lt (m2 i).2.1))⟩
  -- suppose `a` has seen the picture; then `S`, `T` have a copy
  have lost : ∀ q ∈ S, ∃ v : O, Pow v ∧ v < a ∧ (q < a → ¬ R q a → q ≤ v ∧ ¬ R q v) := fun q _ => by
    by_cases hq : q < a ∧ ¬ R q a
    · obtain ⟨m, m1, m2, m3⟩ : ∃ m, q ≤ m ∧ m < a ∧ ¬ R q m := by
        by_contra hm; push Not at hm
        refine hq.2 ((h q a).2 ⟨hq.1.le, fun S' T' a1 a2 a3 a4 a5 => ?_⟩)
        by_cases hT' : T'.Nonempty
        · obtain ⟨t, ht, htm⟩ := T'.exists_max_image id hT'
          obtain ⟨u, -, u2, u3⟩ := ha (max q t) (max_lt hq.1 (a4 t ht))
          exact ((h q u).1 (hm u ((le_max_left _ _).trans u2.le) u3)).2 S' T' a1 a2 a3
            (fun s hs => (htm s hs).trans_lt ((le_max_right _ _).trans_lt u2)) a5
        · have e1 := Finset.not_nonempty_iff_eq_empty.1 hT'
          have e2 : S' = ∅ := Finset.subset_empty.1 (e1 ▸ a2)
          subst e1 e2
          exact ⟨id, ⟨by simp, by simp⟩, by simp, by simp, by simp⟩
      obtain ⟨u, u1, u2, u3⟩ := ha m m2
      exact ⟨u, u1, u3, fun _ _ => ⟨m1.trans u2.le, fun k => m3 (midF h _ _ _ k m1 u2.le)⟩⟩
    · obtain ⟨u, u1, -, u3⟩ := ha 0 a0
      exact ⟨u, u1, u3, fun q1 q2 => absurd ⟨q1, q2⟩ hq⟩
  choose! v v1 v2 v3 using lost
  let V := S.image v
  have hV : ∀ w ∈ V, Pow w ∧ w < a := fun w hw => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hw; exact ⟨v1 q hq, v2 q hq⟩
  let S' := S ∪ V
  have tl := fun t => (tails t).choose_spec
  have hS' : ∀ q ∈ S', Pow q := fun q hq => by
    rcases Finset.mem_union.1 hq with q' | q'
    exacts [hS q q', (hV q q').1]
  have sTV : ∀ t ∈ T ∪ V, supp t ⊆ S' := fun t ht => by
    rcases Finset.mem_union.1 ht with q | q
    · exact (hT t q).trans Finset.subset_union_left
    · rw [supp_pow (hV t q).1]; exact Finset.singleton_subset_iff.2 (Finset.mem_union_right _ q)
  let T₂ := (T ∪ V).biUnion fun t => (tails t).choose
  have TT : ∀ t ∈ T ∪ V, t ∈ T₂ := fun t ht => Finset.mem_biUnion.2 ⟨t, ht, (tl t).1⟩
  have hp : Pic Pow supp rest S' T₂ := by
    refine ⟨hS', fun q hq => TT q ?_, fun t ht => ?_, fun t ht _ => ?_⟩
    · rcases Finset.mem_union.1 hq with q' | q'
      exacts [Finset.mem_union_left _ (hST q'), Finset.mem_union_right _ q']
    · obtain ⟨s, hs, ht'⟩ := Finset.mem_biUnion.1 ht; exact ((tl s).2 t ht').1.trans (sTV s hs)
    · obtain ⟨s, hs, ht'⟩ := Finset.mem_biUnion.1 ht; exact Finset.mem_biUnion.2 ⟨s, hs, ((tl s).2 t ht').2⟩
  have inS : ∀ q ∈ S', ¬ q < a → q ∈ S := fun q hq l => by
    rcases Finset.mem_union.1 hq with q' | q'
    exacts [q', absurd (hV q q').2 l]
  -- the demands come from `T` only
  let Q : O → O → Prop := fun p t => ∃ s ∈ T, t ≤ s ∧ p ≤ t ∧ R p s
  -- an occurrence of the picture above all parameters
  let ξ := (S'.filter (· < a)).sup id ⊔ par π
  have hξ : ξ < a := max_lt ((Finset.sup_lt_iff (by exact a0)).2 fun q hq => (Finset.mem_filter.1 hq).2) pa
  have ξS : ∀ q ∈ S', q < a → q ≤ ξ := fun q hq l => le_sup_of_le_left (Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hq, l⟩))
  obtain ⟨g, m1, m2, m3⟩ := seen ξ hξ
  let φ : O → O := fun q => if hq : ∃ i, g₀ i = q ∧ a ≤ q then g hq.choose else q
  have φg : ∀ i, a ≤ g₀ i → φ (g₀ i) = g i := fun i l => by
    have hq : ∃ i', g₀ i' = g₀ i ∧ a ≤ g₀ i := ⟨i, rfl, l⟩
    simp only [φ, hq, dif_pos]; rw [g1.injective hq.choose_spec.1]
  have φa : ∀ q, q < a → φ q = q := fun q l => by
    have hq : ¬ ∃ i, g₀ i = q ∧ a ≤ q := fun ⟨_, _, l'⟩ => absurd l (not_lt.2 l')
    simp only [φ, hq, dif_neg, not_false_eq_true]
  have idx : ∀ q ∈ S', ¬ q < a → ∃ i, g₀ i = q := fun q hq l => by
    obtain ⟨j, hj⟩ := fsur q (inS q hq l) (not_lt.1 l)
    obtain ⟨i, hi⟩ := pos j
    exact ⟨i, (g4 i j hi).trans hj⟩
  have φm : Mv Pow S' φ := by
    refine ⟨fun q hq => ?_, fun p hp' q hq l => ?_⟩
    · by_cases qa : q < a
      · rw [φa q qa]; exact hS' q hq
      · obtain ⟨i, rfl⟩ := idx q hq qa; rw [φg i (not_lt.1 qa)]; exact (m2 i).1
    · by_cases qa : q < a
      · rwa [φa q qa, φa p (l.trans qa)]
      obtain ⟨i, rfl⟩ := idx q hq qa; rw [φg i (not_lt.1 qa)]
      by_cases pa' : p < a
      · rw [φa p pa']; exact (ξS p hp' pa').trans_lt (m2 i).2.1
      · obtain ⟨i', rfl⟩ := idx p hp' pa'; rw [φg i' (not_lt.1 pa')]; exact m1 (g1.lt_iff_lt.1 l)
  have φlt : ∀ q ∈ S', φ q < a := fun q hq => by
    by_cases qa : q < a
    · rwa [φa q qa]
    · obtain ⟨i, rfl⟩ := idx q hq qa; rw [φg i (not_lt.1 qa)]; exact (m2 i).2.2
  have φT : ∀ t ∈ T, ev φ t = val n g (c t) (x t) := fun t ht => by
    have := (ev_val S' φ φm (x t) ((x2 t ht).trans (sTV t (Finset.mem_union_left _ ht))) (ev_fix fun q hq => φa q (x3 t ht q hq)) n g₀ g (c t) fun i hi => by
      obtain ⟨p1, p2⟩ := x4 t ht i hi
      exact ⟨(g2 i).1, sTV t (Finset.mem_union_left _ ht) p1, φg i p2⟩).1
    rwa [← x1 t ht] at this
  have cov : Cov Pow ev R Q S' T₂ (· < a) id a φ := by
    refine ⟨φm, φlt, fun q _ l => φa q l, fun p hp' pa' t ht l ⟨s, s1, s2, s3, s4⟩ => ?_⟩
    obtain ⟨i, rfl⟩ := idx p hp' pa'
    have la := not_lt.1 pa'
    have iS := gS i la
    have R1 := (m3 i).2
    simp only [π, la, if_true] at R1
    rw [← φT _ (r1 _ iS)] at R1
    have mt : ∀ t' s', supp t' ⊆ S' → supp s' ⊆ S' → t' ≤ s' → ev φ t' ≤ ev φ s' := fun t' s' h1 h2 l' => by
      rcases l'.eq_or_lt with rfl | l'
      exacts [le_rfl, (ev_mono S' φ φm t' s' h1 h2 l').le]
    have sr := sTV _ (Finset.mem_union_left V (r1 _ iS))
    have sp := hp.supp _ (hp.mem hp')
    have lo := mt _ _ sp (hp.supp t ht) l.le
    have hi := mt _ _ (hp.supp t ht) sr (s2.trans (r4 _ iS s s1 s4))
    rw [ev_pow φ (hS' _ hp'), φg i la] at lo
    rw [φg i la]
    exact midF h _ _ _ (R1 (lo.trans hi)) lo hi
  obtain ⟨ψ, w, ex⟩ := least_aux gens (midF h) hp (Q := Q)
    (fun p _ t _ t' _ l l' ⟨s, s1, s2, s3, s4⟩ => ⟨s, s1, l'.trans s2, l, s4⟩)
    (fun p _ q _ t _ l l' ⟨s, s1, s2, s3, s4⟩ ⟨s', s1', s2', s3', s4'⟩ => ⟨s', s1', s2', l.le.trans l'.le, transF h _ _ _ (midF h _ _ _ s4 l.le s2) s4'⟩)
    (L := (· < a)) (fun p _ q _ l l' => l.trans_le (not_lt.1 l'))
    (fun ψ cmv p pS pa' t tT pt pR _ pic => by
      have sS : S'.filter (· < t) ⊆ S' := Finset.filter_subset _ _
      obtain ⟨χ, k1, k2, k3, k4⟩ := copyF h pR _ _ pic.gen pic.mem pic.supp ψ (cmv.sub sS)
        (fun s hs => (ev_mono S' ψ cmv s t (hp.supp s (Finset.mem_filter.1 hs).1) (hp.supp t tT) (Finset.mem_filter.1 hs).2))
        ((Finset.card_le_card fun q hq => by
          simp only [Finset.mem_filter] at hq ⊢
          have pq : p ≤ q := not_lt.1 fun l => absurd (cmv.2 q hq.1.1 p pS l) (not_lt.2 hq.2)
          have := (not_lt.1 pa').trans pq
          exact ⟨inS q hq.1.1 (not_lt.2 this), this⟩).trans hc)
      exact ⟨χ, k1, fun q hq => by have := k2 q (pic.mem hq); rwa [ev_pow χ (pic.gen q hq)] at this, k3, fun q hq s hs => (k4 q hq s hs).1⟩)
    ⟨φ, cov⟩
  have ltT : ∀ s ∈ T₂, ∀ s' ∈ T₂, (s < s' ↔ ev ψ s < ev ψ s') := fun s hs s' hs' => gens.lt_iff w.mv (hp.supp s hs) (hp.supp s' hs')
  have fx : ∀ t ∈ T₂, t < a → ev ψ t = t := fun t ht l => ev_fix fun q hq => w.fix q (hp.supp t ht hq) ((supp_gen t q hq).2.trans_lt l)
  have bz : ∀ t ∈ T₂, ev ψ t < a := fun t ht => ev_top _ _ _ aP fun q hq => ⟨w.mv.1 q (hp.supp t ht hq), w.lt q (hp.supp t ht hq)⟩
  have SS : S ⊆ S' := Finset.subset_union_left
  have T2 : ∀ t ∈ T, t ∈ T₂ := fun t ht => TT t (Finset.mem_union_left _ ht)
  suffices key : ∀ p ∈ S, ∀ t ∈ T, (R p t ↔ R (ψ p) (ev ψ t)) by
    obtain ⟨p, pS, t, tT, k⟩ := hno ψ (w.mv.sub SS) (fun t ht => bz t (T2 t ht)) (fun q hq l => w.fix q (SS hq) l)
    have := key p pS t tT; tauto
  intro p pS t tT
  have pS' := SS pS
  have ep : ev ψ p = ψ p := ev_pow ψ (hS p pS)
  rcases lt_trichotomy p t with l | l | l
  · have l' := (ltT p (T2 _ (hST pS)) t (T2 t tT)).1 l
    by_cases q : p < a
    · have fp := fx p (T2 _ (hST pS)) q
      rw [← ep, fp]
      rw [fp] at l'
      by_cases q' : t < a
      · rw [fx t (T2 t tT) q']
      have q' := not_lt.1 q'
      constructor
      · intro k; exact midF h _ _ _ k l'.le ((bz t (T2 t tT)).le.trans q')
      · intro k
        by_contra hn
        obtain ⟨o1, o2⟩ := v3 p pS q fun k' => hn (transF h _ _ _ k' (up t q' (hb t tT)))
        have vV : v p ∈ T₂ := TT _ (Finset.mem_union_right _ (Finset.mem_image_of_mem v pS))
        have := (ltT _ vV t (T2 t tT)).1 ((v2 p pS).trans_le q')
        rw [fx _ vV (v2 p pS)] at this
        exact o2 (midF h _ _ _ k o1 this.le)
    · constructor
      · intro k; exact w.dem p pS' q t (T2 t tT) l ⟨t, tT, le_rfl, l.le, k⟩
      · intro k
        obtain ⟨s, s1, s2, s3, s4⟩ := ex p pS' q t (T2 t tT) l k
        exact midF h _ _ _ s4 s3 s2
  · subst l; rw [ep]; exact ⟨fun _ => reflF h _, fun _ => reflF h _⟩
  · have l' := (ltT t (T2 t tT) p (T2 _ (hST pS))).1 l
    rw [ep] at l'
    exact ⟨fun k => absurd (leF h k) (not_le.2 l), fun k => absurd (leF h k) (not_le.2 l')⟩

/-- **Copying closed sets with at most `n` new powers over `0, +`.** `C D` are classes of limits of powers of `ω`, such that a point of
`C D` is a limit of points of `C D'` for every smaller set `D'` of pictures given by parameters below it. Then a point of the last
class resembles every later point. -/
theorem few (h : ResF n R) (C : Set (Pict n) → Set O) (pos : ∀ D, ∀ α ∈ C D, 0 < α ∧ Lim α)
    (lim : ∀ D, ∀ α ∈ C D, ∀ D' ⊂ D, ∀ ξ < α, Given par ξ D' → ∃ α' ∈ C D', ξ < α' ∧ α' < α) {α : O} (hα : α ∈ C Set.univ) :
    ∀ β, α ≤ β → R α β := by
  intro β l
  rcases l.eq_or_lt with rfl | l
  · exact reflF h _
  by_contra hR
  obtain ⟨π, p1, p2, -⟩ := lose h (pos _ _ hα).2 (pos _ _ hα).1 l hR
  exact p2 (full (par := par) (Occ := Occ n R) (R := R) (occ_mono h) (fun π ξ ξ' β β' => occ_wide π ξ ξ' β β') C lim (midF h)
    (fun D a ha b ab' hR => lose h (pos _ _ ha).2 (pos _ _ ha).1 ab' hR) n
    (fun c hc cm cR π ξ h1 h2 => occ_chain h c (fun i => by obtain ⟨D, hD⟩ := hc i; exact (pos _ _ hD).2.pow (pos _ _ hD).1) cm cR π ξ h1 h2) hα p1)

#print axioms few
end LogicUnity.CrossRepo.RoadFoothillsFew
