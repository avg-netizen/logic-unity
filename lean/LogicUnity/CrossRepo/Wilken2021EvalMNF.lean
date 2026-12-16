import LogicUnity.CrossRepo.Wilken2021TSCover
import LogicUnity.CrossRepo.Wilken2021TSExt
import LogicUnity.CrossRepo.Wilken2021MuBase
open Ordinal
namespace LogicUnity.CrossRepo.Wilken2021
noncomputable section

/-- Exclude the exceptional finite multiplicative principal 2. -/
def InMNF (s : List TSOrd) : Prop :=
  s.Pairwise (· ≥ ·) ∧ ∀ x ∈ s, IsMultPrincipal x ∧ IsAddPrincipal x

private theorem expFactors (e : TSOrd) : ∃ s : List TSOrd,
    InMNF s ∧ s.prod = ω ^ e ∧ ∀ x ∈ s, x ≤ ω ^ ω ^ log ω e := by
  induction e using WellFoundedLT.induction with
  | ind e ih =>
    by_cases h : e = 0
    · exact ⟨[], by simp [InMNF, h]⟩
    let p := ω ^ log ω e
    have hp : 0 < p := opow_pos _ omega0_pos
    have hn : e / p < ω := by
      apply (lt_mul_iff_div_lt hp.ne').1
      simpa only [opow_succ] using lt_opow_succ_log_self one_lt_omega0 e
    obtain ⟨n, hn⟩ := lt_omega0.mp hn
    have hr := (mod_lt e hp.ne').trans_le (opow_log_le_self ω h)
    obtain ⟨s, hs, he, hb⟩ := ih _ hr
    have bd : ∀ x ∈ s, x ≤ ω ^ p := fun x hx => (hb x hx).trans
      (opow_le_opow_right omega0_pos (opow_le_opow_right omega0_pos (log_mono_right _ hr.le)))
    have rep (k : ℕ) : ∃ l : List TSOrd, InMNF l ∧ l.prod = ω ^ (p * k + e % p) ∧
        ∀ x ∈ l, x ≤ ω ^ p := by
      induction k with
      | zero => exact ⟨s, hs, by simpa, bd⟩
      | succ k ihk =>
        obtain ⟨l, hl, hprod, hbd⟩ := ihk
        refine ⟨ω ^ p :: l, ⟨List.pairwise_cons.mpr ⟨hbd, hl.1⟩, ?_⟩, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨⟨isPrincipal_mul_omega0_opow_opow _, one_lt_opow.mpr ⟨one_lt_omega0, hp.ne'⟩⟩,
              isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
          exact hl.2 x hx
        · rw [List.prod_cons, hprod, ← opow_add, Nat.cast_succ, Nat.cast_add_one_comm,
            mul_add, mul_one, add_assoc]
        · simpa using hbd
    simpa only [← hn, div_add_mod] using rep n

private theorem prod_lt_bound {s : List TSOrd} {b : TSOrd} (hb : IsMultPrincipal b)
    (h : ∀ x ∈ s, x < b) : s.prod < b := by
  induction s with
  | nil => exact hb.2
  | cons a s ih => exact hb.1 (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private theorem prod_ge_one {s : List TSOrd} (h : InMNF s) : 1 ≤ s.prod := by
  induction s with
  | nil => exact le_rfl
  | cons a s ih =>
    obtain ⟨_, ht⟩ := List.pairwise_cons.mp h.1
    have hs := ih ⟨ht, fun x hx => h.2 x (by simp [hx])⟩
    exact one_le_mul_of_one_le_of_one_le (h.2 a (by simp)).1.2.le hs

private theorem head_le_prod {a : TSOrd} {s : List TSOrd} (h : InMNF (a :: s)) :
    a ≤ (a :: s).prod := by
  have hs := prod_ge_one (s := s) ⟨(List.pairwise_cons.mp h.1).2, fun x hx => h.2 x (by simp [hx])⟩
  simpa using mul_le_mul_of_nonneg_left hs (show 0 ≤ a from zero_le)

private theorem head_le_head {a b : TSOrd} {s r : List TSOrd} (h : InMNF (a :: s))
    (k : InMNF (b :: r)) (e : (a :: s).prod = (b :: r).prod) : a ≤ b := by
  by_contra! hba
  apply (head_le_prod h).not_gt
  rw [e]
  apply prod_lt_bound (h.2 a (by simp)).1
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hba
  exact lt_of_le_of_lt ((List.pairwise_cons.mp k.1).1 x hx) hba

theorem mnf_unique {s r : List TSOrd} (h : InMNF s) (k : InMNF r) (e : s.prod = r.prod) : s = r := by
  induction s generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => exact False.elim ((lt_of_lt_of_le (k.2 b (by simp)).1.2 (head_le_prod k)).ne e)
  | cons a s ih =>
    cases r with
    | nil => exact False.elim ((lt_of_lt_of_le (h.2 a (by simp)).1.2 (head_le_prod h)).ne e.symm)
    | cons b r =>
      obtain rfl := le_antisymm (head_le_head h k e) (head_le_head k h e.symm)
      congr 1
      apply ih ⟨(List.pairwise_cons.mp h.1).2, fun x hx => h.2 x (by simp [hx])⟩
        ⟨(List.pairwise_cons.mp k.1).2, fun x hx => k.2 x (by simp [hx])⟩
      exact mul_left_cancel₀ (h.2 a (by simp)).2.2 e

def mnfFactors (b : TSOrd) := (expFactors (log ω b)).choose
def mnfHead (b : TSOrd) := (mnfFactors b).headD 1
def mnfTail (b : TSOrd) := (mnfFactors b).tail.prod

theorem mnf_normal (b : TSOrd) : InMNF (mnfFactors b) :=
  (expFactors (log ω b)).choose_spec.1

theorem mnf_prod {b : TSOrd} (hb : IsAddPrincipal b) : (mnfFactors b).prod = b := by
  refine (expFactors (log ω b)).choose_spec.2.1.trans ?_
  obtain ⟨e, rfl⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp hb.1).resolve_left hb.2
  rw [log_opow one_lt_omega0]

theorem mnf_nonempty {b : TSOrd} (hb : IsAddPrincipal b) (h : 1 < b) : mnfFactors b ≠ [] := by
  intro he
  have := mnf_prod hb
  rw [he, List.prod_nil] at this
  exact h.ne this

theorem mnf_split {b : TSOrd} (hb : IsAddPrincipal b) : mnfHead b * mnfTail b = b := by
  unfold mnfHead mnfTail
  refine Eq.trans ?_ (mnf_prod hb)
  cases mnfFactors b <;> simp

theorem eval_mul_principal {a b : TSOrd} (ha : IsAddPrincipal a) (hb : IsAddPrincipal b) :
    IsAddPrincipal (a * b) := by
  obtain ⟨e, rfl⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp ha.1).resolve_left ha.2
  obtain ⟨f, rfl⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp hb.1).resolve_left hb.2
  rw [← opow_add]
  exact ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩

theorem mnf_prod_principal {s : List TSOrd} (h : InMNF s) : IsAddPrincipal s.prod := by
  induction s with
  | nil => exact ⟨isPrincipal_add_one, one_ne_zero⟩
  | cons x s ih =>
    exact eval_mul_principal (h.2 x (by simp)).2 (ih
      ⟨(List.pairwise_cons.mp h.1).2, fun y hy => h.2 y (by simp [hy])⟩)

def truncMNF (x b : TSOrd) := ((mnfFactors x).takeWhile fun y => decide (b ≤ y)).prod

theorem truncMNF_omega {x : TSOrd} (h : IsAddPrincipal x) : truncMNF x ω = x := by
  unfold truncMNF
  refine Eq.trans ?_ (mnf_prod h)
  congr 1
  have aux (l : List TSOrd) (hl : ∀ y ∈ l, ω ≤ y) :
      (l.takeWhile fun y => decide (ω ≤ y)) = l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp [List.takeWhile, hl a (by simp), ih fun y hy => hl y (by simp [hy])]
  apply aux
  intro y hy
  obtain ⟨hm, hp⟩ := (mnf_normal x).2 y hy
  obtain ⟨e, rfl⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp hp.1).resolve_left hp.2
  have he := (one_lt_opow.mp hm.2).2
  simpa using opow_le_opow_right omega0_pos (show 1 ≤ e from by simpa using Order.succ_le_of_lt (pos_iff_ne_zero.mpr he))

#print axioms mnf_unique
#print axioms mnf_normal
#print axioms mnf_prod
#print axioms mnf_nonempty
#print axioms mnf_split
#print axioms eval_mul_principal
#print axioms mnf_prod_principal
#print axioms truncMNF_omega
end
end LogicUnity.CrossRepo.Wilken2021
