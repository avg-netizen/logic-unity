import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.SetTheory.Ordinal.Enum
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.Tactic

/-!
# Foothills B: a lower bound for the maximal order type of coverings of labelled forests

Finite ordered forests, labels on all points. A covering is a strictly increasing map that keeps labels and "above"; the image
may have more relations, and meets need not be kept. `v_mono`: the value, built from `φ_c` without fixed points, does not
fall under coverings. **`cover_type_lower`**: with `k` labels the maximal order type is at least `φ_k(0)`.
The upper bound `φ_k(0)` is by hand, see `lanes/main/agents-2026-12-23/foothills/B/NOTE.md`.
-/

namespace LogicUnity.CrossRepo.RoadFootCoverType
open Ordinal

/-- Finite ordered forests with labels: `nd c a b` is a tree with root label `c` and the forest `a` above the root, followed
by the forest `b`. -/
inductive Fo
  | nil : Fo
  | nd (c : ℕ) (a b : Fo) : Fo

namespace Fo
/-- Number of points; the points are numbered from 0 in preorder. -/
def sz : Fo → ℕ
  | nil => 0
  | nd _ a b => 1 + a.sz + b.sz
/-- Label of point `i`. -/
def lab : Fo → ℕ → ℕ
  | nil, _ => 0
  | nd c a b, i => if i = 0 then c else if i < 1 + a.sz then a.lab (i - 1) else b.lab (i - 1 - a.sz)
/-- Point `j` lies strictly above point `i`. -/
def an : Fo → ℕ → ℕ → Prop
  | nil, _, _ => False
  | nd _ a b, i, j => (i = 0 ∧ 0 < j ∧ j < 1 + a.sz) ∨ (0 < i ∧ i < 1 + a.sz ∧ 0 < j ∧ j < 1 + a.sz ∧ a.an (i - 1) (j - 1)) ∨
      (1 + a.sz ≤ i ∧ 1 + a.sz ≤ j ∧ b.an (i - 1 - a.sz) (j - 1 - a.sz))
def app : Fo → Fo → Fo
  | nil, g => g
  | nd c a b, g => nd c a (app b g)
def lbl (k : ℕ) : Fo → Prop
  | nil => True
  | nd c a b => c < k ∧ a.lbl k ∧ b.lbl k

/-- **Covering**: a strictly increasing map of the points that keeps the labels and "above". New relations may arise. -/
def Cov (F G : Fo) : Prop := ∃ f : ℕ → ℕ, (∀ i < F.sz, f i < G.sz ∧ G.lab (f i) = F.lab i) ∧
  (∀ i j, i < j → j < F.sz → f i < f j) ∧ ∀ i j, F.an i j → G.an (f i) (f j)

theorem an_lt {F : Fo} : ∀ {i j}, F.an i j → i < j ∧ j < F.sz := by
  induction F with
  | nil => intro i j h; exact h.elim
  | nd c a b iha ihb =>
    rintro i j (h | ⟨h1, h2, h3, h4, h⟩ | ⟨h1, h2, h⟩)
    · simp only [sz]; omega
    · have := iha h; simp only [sz]; omega
    · have := ihb h; simp only [sz]; omega
theorem sz_app (F G : Fo) : (F.app G).sz = F.sz + G.sz := by
  induction F with
  | nil => simp [app, sz]
  | nd c a b _ ih => simp only [app, sz, ih]; omega
theorem lab_app_l {F G : Fo} : ∀ {i}, i < F.sz → (F.app G).lab i = F.lab i := by
  induction F with
  | nil => intro i h; simp [sz] at h
  | nd c a b _ ih =>
    intro i h; simp only [sz] at h; simp only [app, lab]
    split_ifs
    · rfl
    · rfl
    · exact ih (by omega)
theorem lab_app_r {F G : Fo} : ∀ {i}, (F.app G).lab (F.sz + i) = G.lab i := by
  induction F with
  | nil => intro i; simp [app, sz]
  | nd c a b _ ih =>
    intro i; simp only [app, lab, sz]
    rw [if_neg (by omega), if_neg (by omega), show 1 + a.sz + b.sz + i - 1 - a.sz = b.sz + i by omega, ih]
theorem an_app {F G : Fo} : ∀ {i j}, (F.app G).an i j ↔ F.an i j ∨ (F.sz ≤ i ∧ F.sz ≤ j ∧ G.an (i - F.sz) (j - F.sz)) := by
  induction F with
  | nil => intro i j; simp [app, an, sz]
  | nd c a b _ ih =>
    intro i j
    simp only [app, an, sz, ih]
    have e1 : i - 1 - a.sz - b.sz = i - (1 + a.sz + b.sz) := by omega
    have e2 : j - 1 - a.sz - b.sz = j - (1 + a.sz + b.sz) := by omega
    rw [e1, e2]
    constructor
    · rintro (h | h | ⟨h1, h2, h | ⟨h3, h4, h⟩⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr (.inl h))
      · exact .inl (.inr (.inr ⟨h1, h2, h⟩))
      · exact .inr ⟨by omega, by omega, h⟩
    · rintro ((h | h | ⟨h1, h2, h⟩) | ⟨h3, h4, h⟩)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨h1, h2, .inl h⟩)
      · exact .inr (.inr ⟨by omega, by omega, .inr ⟨by omega, by omega, h⟩⟩)

/-- A forest splits at a bound that no "above" crosses. -/
theorem split (f : ℕ → ℕ) (t : ℕ) (F : Fo) : (∀ i j, i < j → j < F.sz → f i < f j) →
    (∀ i j, F.an i j → (f i < t ↔ f j < t)) → ∃ A B, F = app A B ∧ (∀ i < A.sz, f i < t) ∧
      ∀ i, A.sz ≤ i → i < F.sz → t ≤ f i := by
  induction F generalizing f with
  | nil => intro _ _; exact ⟨nil, nil, rfl, by simp [sz], by simp [sz]⟩
  | nd c a b _ ih =>
    intro m h
    by_cases q : f 0 < t
    · obtain ⟨A, B, rfl, h1, h2⟩ := ih (fun i => f (1 + a.sz + i))
        (fun i j x y => m _ _ (by omega) (by simp only [sz]; omega))
        (fun i j x => h _ _ (.inr (.inr ⟨by omega, by omega, by
          rwa [show 1 + a.sz + i - 1 - a.sz = i by omega, show 1 + a.sz + j - 1 - a.sz = j by omega]⟩)))
      refine ⟨nd c a A, B, rfl, fun i hi => ?_, fun i hi hi' => ?_⟩
      · simp only [sz] at hi
        by_cases i0 : i = 0
        · subst i0; exact q
        by_cases i1 : i < 1 + a.sz
        · exact (h 0 i (.inl ⟨rfl, by omega, i1⟩)).1 q
        · have := h1 (i - (1 + a.sz)) (by omega)
          rwa [show 1 + a.sz + (i - (1 + a.sz)) = i by omega] at this
      · simp only [sz] at hi hi'
        have := h2 (i - (1 + a.sz)) (by omega) (by omega)
        rwa [show 1 + a.sz + (i - (1 + a.sz)) = i by omega] at this
    · refine ⟨nil, nd c a b, rfl, by simp [sz], fun i _ hi => ?_⟩
      by_cases i0 : i = 0
      · subst i0; omega
      · have := m 0 i (by omega) hi; omega

/-! ### The value -/
/-- The values `φ_c(x)` with `x < φ_c(x)`, in order: `φ_c` without fixed points. -/
def Nf (c : ℕ) : Set Ordinal.{0} := {y | ∃ x, x < veblen c x ∧ y = veblen c x}
noncomputable def fv (c : ℕ) : Ordinal.{0} → Ordinal.{0} := enumOrd (Nf c)
theorem lt_vs (c : ℕ) (x : Ordinal.{0}) : x < veblen c (Order.succ x) :=
  (Order.lt_succ x).trans_le (right_le_veblen _ _)
theorem nf_unb (c : ℕ) : ¬ BddAbove (Nf c) := by
  rintro ⟨u, hu⟩
  -- a successor argument is no fixed point, for the fixed points are limits
  have key : ∃ x, u < x ∧ x < veblen c x := by
    by_contra k
    push Not at k
    have e : ∀ x, u < x → veblen c x = x := fun x h => le_antisymm (k x h) (right_le_veblen _ _)
    have h1 := e (Order.succ u) (Order.lt_succ u)
    have h2 := e (Order.succ (Order.succ u)) ((Order.lt_succ u).trans (Order.lt_succ _))
    obtain ⟨a, ha⟩ := veblen_mem_range_opow c (Order.succ (Order.succ u))
    rw [h2] at ha
    have pr := isPrincipal_add_omega0_opow a
    simp only at ha
    rw [ha] at pr
    have l1 : Order.succ u < Order.succ (Order.succ u) := Order.lt_succ _
    have l2 : (1 : Ordinal.{0}) < Order.succ (Order.succ u) := by
      refine lt_of_le_of_lt ?_ l1
      rw [Order.succ_eq_add_one]; exact le_add_self
    have : Order.succ u + 1 < Order.succ (Order.succ u) := pr l1 l2
    rw [← Order.succ_eq_add_one] at this
    exact lt_irrefl _ this
  obtain ⟨x, h1, h2⟩ := key
  exact absurd (hu ⟨x, h2, rfl⟩) (not_le.2 (h1.trans h2))
theorem fv_mono (c : ℕ) : StrictMono (fv c) := enumOrd_strictMono (nf_unb c)
theorem fv_mem (c : ℕ) (x) : fv c x ∈ Nf c := enumOrd_mem (nf_unb c) x
theorem lt_fv (c : ℕ) (v : Ordinal.{0}) : v < fv c v := by
  have : ∀ v, veblen c v ≤ fv c v := by
    intro v
    induction v using WellFoundedLT.induction with
    | _ v ih =>
      obtain ⟨x, _, hx⟩ := fv_mem c v
      rw [hx]
      by_contra k
      have k := (veblen_lt_veblen_iff_right).1 (not_le.1 k)
      exact absurd (ih x k) (not_le.2 (hx ▸ fv_mono c k))
  obtain ⟨x, h1, hx⟩ := fv_mem c v
  have := this v
  rw [hx] at this ⊢
  exact ((veblen_le_veblen_iff_right).1 this).trans_lt h1
theorem fv_opow (c : ℕ) (v : Ordinal.{0}) : ∃ e : Ordinal.{0}, fv c v = ω ^ e := by
  obtain ⟨x, _, hx⟩ := fv_mem c v
  obtain ⟨a, ha⟩ := veblen_mem_range_opow c x
  exact ⟨a, hx.trans ha.symm⟩

noncomputable def v : Fo → Ordinal.{0}
  | nil => 0
  | nd c a b => fv c a.v + b.v
theorem v_app (F G : Fo) : (F.app G).v = F.v + G.v := by
  induction F with
  | nil => simp [app, v]
  | nd c a b _ ih => simp [app, v, ih, add_assoc]

/-- **A covering does not lower the value.** -/
theorem v_mono : ∀ (G F : Fo), Cov F G → F.v ≤ G.v := by
  intro G
  induction G with
  | nil =>
    rintro F ⟨f, h, -⟩
    cases F with
    | nil => exact le_rfl
    | nd c a b => have := (h 0 (by simp only [sz]; omega)).1; simp [sz] at this
  | nd c a b iha ihb =>
    rintro F ⟨f, h1, h2, h3⟩
    obtain ⟨A, B, rfl, hA, hB⟩ := split f (1 + a.sz) F h2 (by
      intro i j hij
      rcases h3 i j hij with q | q | q <;> omega)
    simp only [sz_app] at h1 h2 hB
    rw [v_app]
    simp only [v]
    refine add_le_add ?_ ?_
    · -- the part inside the tree
      by_cases r : A.sz = 0
      · cases A with
        | nil => exact zero_le
        | nd _ _ _ => simp only [sz] at r; omega
      by_cases r0 : f 0 = 0
      · -- the root is met
        cases A with
        | nil => simp [sz] at r
        | nd c' a' b' =>
          simp only [sz] at h1 h2 hA
          have hc : c' = c := by
            have := (h1 0 (by omega)).2
            simpa [r0, lab, app] using this.symm
          subst hc
          have pos : ∀ i, 0 < i → i < 1 + a'.sz + b'.sz → 0 < f i := fun i x y => by have := h2 0 i x (by omega); omega
          have k : Cov (a'.app b') a := by
            refine ⟨fun i => f (i + 1) - 1, fun i hi => ?_, fun i j x y => ?_, fun i j x => ?_⟩
            · rw [sz_app] at hi
              have p := pos (i + 1) (by omega) (by omega)
              have q := hA (i + 1) (by omega)
              have l := (h1 (i + 1) (by omega)).2
              refine ⟨show f (i + 1) - 1 < a.sz by omega, ?_⟩
              simp only [app, lab] at l
              rw [if_neg (by omega), if_pos q] at l
              rw [l, if_neg (by omega)]
              split_ifs with z
              · rw [lab_app_l (by omega)]; simp
              · rw [lab_app_l (by omega)]
                conv_rhs => rw [show i = a'.sz + (i - a'.sz) by omega, lab_app_r]
                congr 1
            · rw [sz_app] at y
              have p := pos (i + 1) (by omega) (by omega)
              have := h2 (i + 1) (j + 1) (by omega) (by omega)
              show f (i + 1) - 1 < f (j + 1) - 1
              omega
            · have lt := an_lt x
              rw [sz_app] at lt
              have p := pos (i + 1) (by omega) (by omega)
              have p' := pos (j + 1) (by omega) (by omega)
              have q := hA (i + 1) (by omega)
              have q' := hA (j + 1) (by omega)
              have := h3 (i + 1) (j + 1) (by
                rw [an_app] at x
                rcases x with x | ⟨x1, x2, x⟩
                · have := an_lt x
                  exact .inr (.inl ⟨by omega, by omega, by omega, by omega, by simpa using x⟩)
                · refine .inr (.inr ⟨by omega, by omega, ?_⟩)
                  rw [an_app]; left
                  rwa [show i + 1 - 1 - a'.sz = i - a'.sz by omega, show j + 1 - 1 - a'.sz = j - a'.sz by omega])
              rcases this with z | z | z
              · omega
              · exact z.2.2.2.2
              · omega
          have k := iha _ k
          rw [v_app] at k
          simp only [v]
          rcases eq_or_lt_of_le ((le_self_add).trans k) with e | l
          · have : b'.v = 0 := by
              rw [e] at k
              have : a.v + b'.v ≤ a.v + 0 := by simpa using k
              exact nonpos_iff_eq_zero.1 ((add_le_add_iff_left _).1 this)
            rw [e, this, add_zero]
          · obtain ⟨x, hx⟩ := fv_opow c' a.v
            have l1 := fv_mono c' l
            have l2 : b'.v < fv c' a.v := ((le_add_self).trans k).trans_lt (lt_fv _ _)
            rw [hx] at l1 l2 ⊢
            exact (isPrincipal_add_omega0_opow x l1 l2).le
      · -- the root is not met
        have pos : ∀ i, i < A.sz → 0 < f i := fun i x => by
          by_cases i0 : i = 0
          · subst i0; omega
          · have := h2 0 i (by omega) (by omega); omega
        refine (iha A ⟨fun i => f i - 1, fun i hi => ?_, fun i j x y => ?_, fun i j x => ?_⟩).trans (lt_fv _ _).le
        · have p := pos i hi
          have q := hA i hi
          have l := (h1 i (by omega)).2
          rw [lab_app_l hi] at l
          simp only [lab] at l
          rw [if_neg (by omega), if_pos q] at l
          exact ⟨show f i - 1 < a.sz by omega, l⟩
        · have := pos i (by omega); have := h2 i j x (by omega)
          show f i - 1 < f j - 1; omega
        · have lt := an_lt x
          have p := pos i (by omega); have p' := pos j (by omega)
          have q := hA i (by omega); have q' := hA j (by omega)
          rcases h3 i j (an_app.2 (.inl x)) with z | z | z
          · omega
          · exact z.2.2.2.2
          · omega
    · -- the part after the tree
      refine ihb B ⟨fun i => f (A.sz + i) - 1 - a.sz, fun i hi => ?_, fun i j x y => ?_, fun i j x => ?_⟩
      · have q := hB (A.sz + i) (by omega) (by omega)
        have l := h1 (A.sz + i) (by omega)
        rw [lab_app_r] at l
        simp only [lab, sz] at l
        rw [if_neg (by omega), if_neg (by omega)] at l
        exact ⟨show f (A.sz + i) - 1 - a.sz < b.sz by omega, l.2⟩
      · have q := hB (A.sz + i) (by omega) (by omega)
        have := h2 (A.sz + i) (A.sz + j) (by omega) (by omega)
        show f (A.sz + i) - 1 - a.sz < f (A.sz + j) - 1 - a.sz; omega
      · have lt := an_lt x
        have q := hB (A.sz + i) (by omega) (by omega)
        have q' := hB (A.sz + j) (by omega) (by omega)
        have := h3 (A.sz + i) (A.sz + j) (an_app.2 (.inr ⟨by omega, by omega, by simpa using x⟩))
        rcases this with z | z | z
        · omega
        · omega
        · exact z.2.2

/-! ### Each value below `φ_k(0)` occurs -/
theorem below_app {k F G} (h : lbl k F) (g : lbl k G) : lbl k (app F G) := by
  induction F with
  | nil => exact g
  | nd c a b _ ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

theorem v_onto (k : ℕ) : ∀ α : Ordinal.{0}, α < veblen k 0 → 0 < k → ∃ F, lbl k F ∧ F.v = α := by
  intro α
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    intro hα hk
    by_cases z : α = 0
    · exact ⟨nil, trivial, z.symm⟩
    by_cases p : IsPrincipal (· + ·) α
    · obtain ⟨e, he⟩ := ((isPrincipal_add_iff_zero_or_omega0_opow).1 p).resolve_left z
      have he : ω ^ e = α := he
      subst he
      -- the least c that moves the value
      have ex : ∃ c : ℕ, (ω ^ e : Ordinal.{0}) < veblen c (ω ^ e) :=
        ⟨k, hα.trans_le ((veblen_le_veblen_iff_right).2 (zero_le))⟩
      classical
      have hc := Nat.find_spec ex
      have hck : Nat.find ex < k + 1 := Nat.lt_succ_of_le (Nat.find_min' ex (hα.trans_le ((veblen_le_veblen_iff_right).2 (zero_le))))
      have fix : ∀ d < Nat.find ex, veblen d (ω ^ e : Ordinal.{0}) = ω ^ e := fun d hd =>
        le_antisymm (not_lt.1 (Nat.find_min ex hd)) (right_le_veblen _ _)
      set c := Nat.find ex with hcd
      have rng : (ω ^ e : Ordinal.{0}) ∈ Set.range (veblen (c : Ordinal.{0})) := by
        by_cases c0 : c = 0
        · rw [c0]; exact ⟨e, by simp⟩
        · rw [mem_range_veblen (by exact_mod_cast c0)]
          intro b hb
          obtain ⟨d, rfl⟩ := lt_omega0.1 (hb.trans (natCast_lt_omega0 c))
          exact fix d (by exact_mod_cast hb)
      obtain ⟨x, hx⟩ := rng
      have ck : c < k := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hck with h | h
        · exact h
        · rw [h] at hx; rw [← hx] at hα
          exact absurd ((veblen_lt_veblen_iff_right).1 hα) (not_lt.2 (zero_le))
      have hxl : x < veblen c x := by
        refine lt_of_le_of_ne (right_le_veblen _ _) fun q => ?_
        rw [hx] at q; rw [q] at hx; exact absurd hx hc.ne'
      obtain ⟨y, hy⟩ := enumOrd_surjective (nf_unb c) (show (ω ^ e : Ordinal.{0}) ∈ Nf c from ⟨x, hxl, hx.symm⟩)
      have hy : fv c y = ω ^ e := hy
      have yl : y < ω ^ e := hy ▸ lt_fv c y
      obtain ⟨F, hF, vF⟩ := ih y yl (yl.trans hα) hk
      exact ⟨nd c F nil, ⟨ck, hF, trivial⟩, by simp [v, vF, hy]⟩
    · have : ∃ a < α, ∃ b < α, α ≤ a + b := by
        by_contra q
        push Not at q
        exact p fun a b ha hb => q a ha b hb
      obtain ⟨a, ha, b, hb, hab⟩ := this
      obtain ⟨F, hF, vF⟩ := ih a ha (ha.trans hα) hk
      have hs : α - a ≤ b := Ordinal.sub_le.2 hab
      obtain ⟨G, hG, vG⟩ := ih (α - a) (hs.trans_lt hb) ((hs.trans_lt hb).trans hα) hk
      exact ⟨app F G, below_app hF hG, by rw [v_app, vF, vG, Ordinal.add_sub_cancel_of_le ha.le]⟩

/-- **Lower bound.** For each `k ≥ 1` the ordinals below `φ_k(0)` go into the forests with labels `< k`, so that a covering
between two images is possible only upwards. So each linear order that extends "is covered by" has type at least `φ_k(0)`. -/
theorem cover_type_lower (k : ℕ) (hk : 0 < k) : ∃ g : Set.Iio (veblen k 0 : Ordinal.{0}) → Fo,
    (∀ a, lbl k (g a)) ∧ ∀ a b, Cov (g a) (g b) → a ≤ b := by
  choose g h1 h2 using fun a : Set.Iio (veblen k 0 : Ordinal.{0}) => v_onto k a.1 a.2 hk
  refine ⟨g, h1, fun a b h => ?_⟩
  have := v_mono _ _ h
  rwa [h2, h2] at this

end Fo
end LogicUnity.CrossRepo.RoadFootCoverType
