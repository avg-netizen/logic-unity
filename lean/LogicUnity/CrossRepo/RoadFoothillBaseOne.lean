import LogicUnity.CrossRepo.RoadFoothillBaseLabel

/-!
# Every rule `y + lab x` with unboundedly many labels has the closed terms of one collapse

A foothill (region T, lane E, 26 December 2026), companion of `RoadFoothillBaseLabel`; nothing on the systems E and I,
nothing on orders 2 and 3.

`C false` are closed sums of terms `ω^(Ω·e + s)`, `C true` the closed terms `0` and `ϑ (Ω·e + s)`. `closed`: with codes
for larger and larger labels, these terms have values below each `α ≤₁ ∞`, strictly increasing. `label_rule`: the case
`p (x, y) = y + lab x` over the ordinals, `y` a power of `ω`. `rule_M`: the case `lab (c·2 + r) = r` for powers `c` of `ω`
and `r < c`, and `lab x = 0` otherwise. (That these terms reach the Bachmann–Howard ordinal is not in Lean.)
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Label

open Jump (Cp ResP Gr)

inductive C : Bool → Type
  | nil : C false
  | cons (e : C false) (s : C true) (l : C false) : C false
  | zero : C true
  | th (e : C false) (s : C true) : C true

/-- `ω^(Ω·c + d)` is a summand. -/
def CHd (c : C false) (d : C true) : ∀ {b}, C b → Prop
  | _, .cons e s l => (c = e ∧ d = s) ∨ CHd c d l
  | _, .nil => False
  | _, .zero => False
  | _, .th _ _ => False

/-- The labels that occur in a sum, not inside others. -/
def Pr (c : C true) : ∀ {b}, C b → Prop
  | _, .cons e s l => Pr c e ∨ c = s ∨ Pr c l
  | _, .nil => False
  | _, .zero => False
  | _, .th _ _ => False

/-- The order of the closed terms. In `head`, `f` says for each summand whether it is smaller in `e` or only in `s`. -/
inductive CLt : ∀ {b}, C b → C b → Prop
  | nil_cons (e s l) : CLt .nil (.cons e s l)
  | tail (e s) {l l'} : CLt l l' → CLt (.cons e s l) (.cons e s l')
  | head {t e : C false} {s : C true} (l) (f : C false → C true → Bool) : (∀ c d, CHd c d t → f c d = true → CLt c e) →
      (∀ c d, CHd c d t → f c d = false → c = e) → (∀ c d, CHd c d t → f c d = false → CLt d s) → CLt t (.cons e s l)
  | zero_th (e s) : CLt .zero (.th e s)
  | fst {e s e' s'} : CLt e e' → (∀ c, Pr c e → CLt c (.th e' s')) → CLt s (.th e' s') → CLt (.th e s) (.th e' s')
  | snd {e s s'} : CLt s s' → (∀ c, Pr c e → CLt c (.th e s')) → CLt s (.th e s') → CLt (.th e s) (.th e s')
  | par_eq {t e s} : Pr t e ∨ t = s → CLt t (.th e s)
  | par_lt {t c e s} : Pr c e ∨ c = s → CLt t c → CLt t (.th e s)

variable {M : Type*} [LinearOrder M]

/-- Values: sums become terms with codes as parameters, labels become points. -/
def val (m₀ : M) (cd : M → M) (ϑ : Tm M → M → M) : ∀ {b}, C b → Tm M × M
  | _, .nil => (.nil, m₀)
  | _, .cons e s l => (.cons (val m₀ cd ϑ e).1 (cd (val m₀ cd ϑ s).2) (val m₀ cd ϑ l).1, m₀)
  | _, .zero => (.nil, m₀)
  | _, .th e s => (.nil, ϑ (val m₀ cd ϑ e).1 (cd (val m₀ cd ϑ s).2))

variable {m₀ : M} {cd : M → M} {ϑ : Tm M → M → M}

omit [LinearOrder M] in
theorem hd_val {c' : Tm M} {d' : M} : ∀ {b} (t : C b), Hd c' d' (val m₀ cd ϑ t).1 →
    ∃ c d, CHd c d t ∧ c' = (val m₀ cd ϑ c).1 ∧ d' = cd (val m₀ cd ϑ d).2
  | _, .nil, h => h.elim
  | _, .zero, h => h.elim
  | _, .th _ _, h => h.elim
  | _, .cons e s l, h => by
    rcases h with ⟨h1, h2⟩ | h
    · exact ⟨e, s, .inl ⟨rfl, rfl⟩, h1, h2⟩
    · obtain ⟨c, d, k, k'⟩ := hd_val l h
      exact ⟨c, d, .inr k, k'⟩

theorem good_val {κ : M} (hc : ∀ c : C true, (val m₀ cd ϑ c).2 < κ → cd (val m₀ cd ϑ c).2 < κ) : ∀ {b} (t : C b), (∀ c, Pr c t → (val m₀ cd ϑ c).2 < κ) →
    Good κ (val m₀ cd ϑ t).1
  | _, .nil, _ => trivial
  | _, .zero, _ => trivial
  | _, .th _ _, _ => trivial
  | _, .cons e s l, h => ⟨good_val hc e fun c hc => h c (.inl hc), hc _ (h s (.inr (.inl rfl))),
      good_val hc l fun c hc => h c (.inr (.inr hc))⟩

theorem pr_val {κ : M} (hc : ∀ c : C true, cd (val m₀ cd ϑ c).2 < κ → (val m₀ cd ϑ c).2 < κ) : ∀ {b} (t : C b), Good κ (val m₀ cd ϑ t).1 →
    ∀ c, Pr c t → (val m₀ cd ϑ c).2 < κ
  | _, .nil, _, _, h => h.elim
  | _, .zero, _, _, h => h.elim
  | _, .th _ _, _, _, h => h.elim
  | _, .cons e s l, g, c, h => by
    rcases h with h | rfl | h
    · exact pr_val hc e g.1 c h
    · exact hc _ g.2.1
    · exact pr_val hc l g.2.2 c h

variable {P : M → M → M → Prop} {R : M → M → Prop} {lt : M → M → Prop}

/-- `κ` is one of the points `y`, and a limit of them. -/
def Lim (P : M → M → M → Prop) (κ : M) : Prop := (∃ x z, P x κ z) ∧ ∀ v < κ, ∃ g x z, v < g ∧ g < κ ∧ P x g z

/-- A point `α ≤₁ ∞` that is one of the points `y` is a limit of them. -/
theorem lim_top (H : Rule P lt) (h : ResP P R) (big : ∀ m : M, ∃ μ > m, (∃ x z, P x μ z) ∧ ∀ β, μ ≤ β → R μ β)
    {α : M} (hα : ∀ β, α ≤ β → R α β) (hP : ∃ x z, P x α z) : Lim P α := by
  refine ⟨hP, fun v hv => ?_⟩
  obtain ⟨x, z, hx⟩ := hP
  have xα := H.low _ _ _ hx
  obtain ⟨β, hβ, -⟩ := big z
  have αz := H.up _ _ _ hx
  obtain ⟨w, w1, w2, w3⟩ := ((h α β).1 (hα β (αz.trans hβ.le))).2 (Fin 4) ![v, x, α, z] (by
    intro i
    fin_cases i
    · exact hv.trans_le (αz.trans hβ.le)
    · exact xα.trans_le (αz.trans hβ.le)
    · exact αz.trans_lt hβ
    · exact hβ)
  have e0 : w 0 = v := w3 0 hv
  have := (w1.1 0 2).1 hv
  rw [e0] at this
  exact ⟨_, _, _, this, w2 2, (w1.2.1 1 2 3).1 hx⟩

/-- **One collapse, closed terms.** `cd v` is a code for a label that belongs to `v`, needed only for `v = m₀` and for
limits `v` of points `y` above `cd m₀`. -/
theorem closed [WellFoundedLT M] (H : Rule P lt) (h : ResP P R)
    (big : ∀ m : M, ∃ μ > m, (∃ x z, P x μ z) ∧ ∀ β, μ ≤ β → R μ β)
    (h0 : ∀ m, m₀ ≤ m) (cd1 : ∀ v w, v = m₀ ∨ (Lim P v ∧ cd m₀ < v) → Lim P w → cd m₀ < w → v < w → lt (cd v) (cd w))
    (cd2 : ∀ v, v = m₀ ∨ (Lim P v ∧ cd m₀ < v) → v ≤ cd v)
    (cd3 : ∀ v κ, v = m₀ ∨ (Lim P v ∧ cd m₀ < v) → Lim P κ → cd m₀ < κ → v < κ → cd v < κ)
    {α : M} (hα : ∀ β, α ≤ β → R α β) (hP : ∃ x z, P x α z) (hc : cd m₀ < α) :
    ∃ v : C true → M, (∀ t, v t < α) ∧ ∀ s t, CLt s t → v s < v t := by
  obtain ⟨ϑ, h1, h2⟩ := collapse H h big hα hP
  have αl := lim_top H h big hα hP
  have m0 : m₀ < α := by obtain ⟨x, z, hx⟩ := hP; exact (h0 x).trans_lt (H.low _ _ _ hx)
  have A : ∀ {b} (t : C b), Good α (val m₀ cd ϑ t).1 ∧ (val m₀ cd ϑ t).2 < α ∧
      ((val m₀ cd ϑ t).2 = m₀ ∨ (Lim P (val m₀ cd ϑ t).2 ∧ cd m₀ < (val m₀ cd ϑ t).2)) := by
    intro b t
    induction t with
    | nil => exact ⟨trivial, m0, .inl rfl⟩
    | zero => exact ⟨trivial, m0, .inl rfl⟩
    | cons e s l ie is il => exact ⟨⟨ie.1, cd3 _ α is.2.2 αl hc is.2.1, il.1⟩, m0, .inl rfl⟩
    | th e s ie is =>
      have k := h1 _ _ ie.1 (cd3 _ α is.2.2 αl hc is.2.1)
      refine ⟨trivial, k.1, .inr ⟨k.2.2.2, lt_of_le_of_lt ?_ k.2.2.1⟩⟩
      rcases is.2.2 with e0 | e0
      · rw [e0]
      · exact e0.2.le.trans (cd2 _ is.2.2)
  have αc : ∀ (s : C true), cd (val m₀ cd ϑ s).2 < α := fun s => cd3 _ α (A s).2.2 αl hc (A s).2.1
  have lim : ∀ (e : C false) (s : C true), Lim P (val m₀ cd ϑ (.th e s)).2 := fun e s => (h1 _ _ (A e).1 (αc s)).2.2.2
  -- the value of `ϑ` is closed under codes
  have K : ∀ (e : C false) (s c : C true), (val m₀ cd ϑ c).2 < (val m₀ cd ϑ (.th e s)).2 →
      cd (val m₀ cd ϑ c).2 < (val m₀ cd ϑ (.th e s)).2 := fun e s c =>
    cd3 _ _ (A c).2.2 (lim e s) ((A (.th e s)).2.2.resolve_left fun e0 => by
      have := (h1 _ _ (A e).1 (αc s)).2.2.1
      exact ((h0 _).trans_lt this).ne' e0).2
  have par : ∀ (e : C false) (s c : C true), Pr c e ∨ c = s → (val m₀ cd ϑ c).2 < (val m₀ cd ϑ (.th e s)).2 := by
    intro e s c hc
    have k := h1 _ _ (A e).1 (αc s)
    rcases hc with hc | rfl
    · exact pr_val (fun v hv => (cd2 _ (A v).2.2).trans_lt hv) e k.2.1 c hc
    · exact (cd2 _ (A _).2.2).trans_lt k.2.2.1
  have cd1' : ∀ (s t : C true), (val m₀ cd ϑ s).2 < (val m₀ cd ϑ t).2 →
      lt (cd (val m₀ cd ϑ s).2) (cd (val m₀ cd ϑ t).2) := fun s t l =>
    cd1 _ _ (A s).2.2 ((A t).2.2.resolve_left fun e => ((h0 _).trans_lt l).ne' e).1
      ((A t).2.2.resolve_left fun e => ((h0 _).trans_lt l).ne' e).2 l
  have key : ∀ {b} (s t : C b), CLt s t → (b = false → Lt lt (val m₀ cd ϑ s).1 (val m₀ cd ϑ t).1) ∧
      (b = true → (val m₀ cd ϑ s).2 < (val m₀ cd ϑ t).2) := by
    intro b s t l
    induction l with
    | nil_cons e s l => exact ⟨fun _ => .nil_cons _ _ _, nofun⟩
    | tail e s _ ih => exact ⟨fun _ => .tail _ _ (ih.1 rfl), nofun⟩
    | @head t e s l f _ j2 _ i1 i3 =>
      refine ⟨fun _ => .head _ fun c' d' hcd ne => ?_, nofun⟩
      obtain ⟨c, d, k, rfl, rfl⟩ := hd_val t hcd
      cases e0 : f c d with
      | true => exact (i1 c d k e0).1 rfl
      | false => exact absurd ⟨by rw [j2 c d k e0], cd1' _ _ ((i3 c d k e0).2 rfl)⟩ ne
    | zero_th e s => exact ⟨nofun, fun _ => (h0 _).trans_lt (par e s s (.inr rfl))⟩
    | @fst e s e' s' _ _ _ i1 i2 i3 =>
      exact ⟨nofun, fun _ => h2 _ _ _ _ (A e).1 (αc s) (A e').1 (αc s') (.inl (i1.1 rfl))
        (good_val (K e' s') e fun c hc => (i2 c hc).2 rfl) (K e' s' _ (i3.2 rfl))⟩
    | @snd e s s' _ _ _ i1 i2 i3 =>
      exact ⟨nofun, fun _ => h2 _ _ _ _ (A e).1 (αc s) (A e).1 (αc s') (.inr ⟨rfl, cd1' _ _ (i1.2 rfl)⟩)
        (good_val (K e s') e fun c hc => (i2 c hc).2 rfl) (K e s' _ (i3.2 rfl))⟩
    | par_eq hc => exact ⟨nofun, fun _ => par _ _ _ hc⟩
    | par_lt hc _ ih => exact ⟨nofun, fun _ => (ih.2 rfl).trans (par _ _ _ hc)⟩
  exact ⟨fun t => (val m₀ cd ϑ t).2, fun t => (A t).2.1, fun s t l => (key s t l).2 rfl⟩

/-! ### Ordinals -/

open Ordinal

/-- The powers of `ω`, from `ω` on. -/
def Pow : Set Ordinal.{0} := {y | ∃ a : Ordinal.{0}, 1 ≤ a ∧ y = ω ^ a}

theorem pow_add {x d y : Ordinal.{0}} (hy : y ∈ Pow) (hx : x < y) (hd : d < y) : x + d < y := by
  obtain ⟨a, -, rfl⟩ := hy
  exact isPrincipal_add_omega0_opow a hx hd

theorem rule (lab : Ordinal.{0} → Ordinal.{0}) (hl : ∀ x, lab x ≤ x) :
    Rule (Gr Pow fun x y => y + lab x) (fun a b => lab a < lab b) where
  low _ _ _ h := h.1
  up _ _ _ h := h.2.2 ▸ le_self_add
  total _ _ _ _ h1 h2 := ⟨_, h2, h1.2.1, rfl⟩
  next x y z x' y' z' h1 h2 l := by
    rw [h1.2.2]
    exact pow_add h2.2.1 l ((hl x).trans_lt (h1.1.trans l))
  shows a b y z z' l h1 h2 := by rw [h1.2.2, h2.2.2]; exact (add_lt_add_iff_left y).2 l

/-- A point `α ≤₁ ∞` is a power of `ω`. -/
theorem top_pow {lab : Ordinal.{0} → Ordinal.{0}} {R : Ordinal.{0} → Ordinal.{0} → Prop}
    (h : ResP (Gr Pow fun x y => y + lab x) R) {α : Ordinal.{0}} (hα : ∀ β, α ≤ β → R α β) : α ∈ Pow := by
  let a := log ω α
  let g := ω ^ (a + 1)
  have g0 : (0 : Ordinal) < g := opow_pos _ omega0_pos
  have αg : α < g := by
    have := lt_opow_succ_log_self one_lt_omega0 α
    rwa [Order.succ_eq_add_one] at this
  have hg : g ∈ Pow := ⟨a + 1, le_add_self, rfl⟩
  have ag : ω ^ a < g := (opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one a)
  obtain ⟨w, w1, w2, w3⟩ := ((h α _).1 (hα (g + lab 0 + 1) (αg.le.trans (le_self_add.trans le_self_add)))).2 (Fin 4)
    ![0, ω ^ a, g, g + lab 0] (by
      have k : g < g + lab 0 + 1 := lt_of_le_of_lt le_self_add (lt_add_one _)
      intro i
      fin_cases i
      · exact g0.trans k
      · exact ag.trans k
      · exact k
      · exact lt_add_one _)
  have q := (w1.2.1 0 2 3).1 (show Gr Pow _ 0 g (g + lab 0) from ⟨g0, hg, rfl⟩)
  obtain ⟨b, b1, b2⟩ := q.2.1
  have bg : ω ^ b < g := by rw [← b2]; exact (w2 2).trans αg
  have ba : b ≤ a := Order.lt_add_one_iff.1 ((opow_lt_opow_iff_right one_lt_omega0).1 bg)
  have α0 : α ≠ 0 := fun e => by have := w2 0; rw [e] at this; exact not_lt_zero this
  rcases (opow_log_le_self ω α0).lt_or_eq with l | l
  · have e : w 1 = ω ^ a := w3 1 l
    have := (w1.1 1 2).1 ag
    rw [e, b2] at this
    exact absurd ba ((opow_lt_opow_iff_right one_lt_omega0).1 this).not_ge
  · exact ⟨a, b1.trans ba, l.symm⟩

/-- A power of `ω` that is a limit of powers. -/
def LimP (v : Ordinal.{0}) : Prop := v ∈ Pow ∧ ∀ u < v, ∃ g ∈ Pow, u < g ∧ g < v

/-- **Every rule `y + lab x`, `y` a power of `ω`, with codes for larger and larger labels**, whatever it does at other `x`,
has the closed terms of one collapse below each `α ≤₁ ∞`. Codes are needed only for `0` and beyond the code of `0`. -/
theorem label_rule (lab cd : Ordinal.{0} → Ordinal.{0}) (hl : ∀ x, lab x ≤ x)
    (cd1 : ∀ v w, v = 0 ∨ (LimP v ∧ cd 0 < v) → LimP w → cd 0 < w → v < w → lab (cd v) < lab (cd w))
    (cd2 : ∀ v, v = 0 ∨ (LimP v ∧ cd 0 < v) → v ≤ cd v)
    (cd3 : ∀ v κ, v = 0 ∨ (LimP v ∧ cd 0 < v) → LimP κ → cd 0 < κ → v < κ → cd v < κ)
    {R : Ordinal.{0} → Ordinal.{0} → Prop} (h : ResP (Gr Pow fun x y => y + lab x) R)
    (big : ∀ m, ∃ μ > m, μ ∈ Pow ∧ ∀ β, μ ≤ β → R μ β) {α : Ordinal.{0}} (hα : ∀ β, α ≤ β → R α β) (hc : cd 0 < α) :
    ∃ v : C true → Ordinal.{0}, (∀ t, v t < α) ∧ ∀ s t, CLt s t → v s < v t := by
  have pos : ∀ μ ∈ Pow, (0 : Ordinal) < μ := by rintro μ ⟨a, -, rfl⟩; exact opow_pos _ omega0_pos
  have L : ∀ v, Lim (Gr Pow fun x y => y + lab x) v → LimP v := fun v ⟨⟨x, z, h1⟩, h2⟩ => ⟨h1.2.1, fun u hu => by
    obtain ⟨g, x', z', k1, k2, k3⟩ := h2 u hu
    exact ⟨g, k3.2.1, k1, k2⟩⟩
  refine closed (m₀ := 0) (cd := cd) (rule lab hl) h (fun m => ?_) (fun m => zero_le)
    (fun v w h1 h2 => cd1 v w (h1.imp_right (.imp_left (L v))) (L w h2)) (fun v h1 => cd2 v (h1.imp_right (.imp_left (L v))))
    (fun v κ h1 h2 => cd3 v κ (h1.imp_right (.imp_left (L v))) (L κ h2)) hα
    ⟨0, _, pos α (top_pow h hα), top_pow h hα, rfl⟩ hc
  obtain ⟨μ, h1, h2, h3⟩ := big m
  exact ⟨μ, h1, ⟨0, _, pos μ h2, h2, rfl⟩, h3⟩

/-! ### The rule M -/

/-- `lab (c·2 + r) = r` for a power `c` of `ω` and `r < c`; `lab x = 0` for all other `x`. -/
noncomputable def labM (x : Ordinal.{0}) : Ordinal.{0} :=
  if x < ω ^ log ω x * 3 then x - ω ^ log ω x * 2 else 0

noncomputable def cdM (v : Ordinal.{0}) : Ordinal.{0} := ω ^ (log ω v + 1) * 2 + v

theorem labM_code {c r : Ordinal.{0}} (hr : r < ω ^ c) : labM (ω ^ c * 2 + r) = r := by
  have e : log ω (ω ^ c * 2 + r) = c := by
    rw [log_opow_mul_add one_lt_omega0 two_ne_zero hr, log_eq_zero (by exact_mod_cast natCast_lt_omega0 2), add_zero]
  have l : ω ^ c * 2 + r < ω ^ c * 3 := by
    have : (3 : Ordinal.{0}) = 2 + 1 := by norm_num
    rw [this, mul_add, mul_one]; exact (add_lt_add_iff_left _).2 hr
  rw [labM, e, if_pos l, Ordinal.add_sub_cancel]

theorem lt_pow (v : Ordinal.{0}) : v < ω ^ (log ω v + 1) := by
  have := lt_opow_succ_log_self one_lt_omega0 v
  rwa [Order.succ_eq_add_one] at this

theorem labM_le (x : Ordinal.{0}) : labM x ≤ x := by
  unfold labM
  split_ifs
  · exact Ordinal.sub_le_self _ _
  · exact zero_le

theorem rule_M {R : Ordinal.{0} → Ordinal.{0} → Prop} (h : ResP (Gr Pow fun x y => y + labM x) R)
    (big : ∀ m, ∃ μ > m, μ ∈ Pow ∧ ∀ β, μ ≤ β → R μ β) {α : Ordinal.{0}} (hα : ∀ β, α ≤ β → R α β) :
    ∃ v : C true → Ordinal.{0}, (∀ t, v t < α) ∧ ∀ s t, CLt s t → v s < v t := by
  have cl : ∀ v κ, LimP κ → v < κ → cdM v < κ := by
    intro v κ hκ h0
    obtain ⟨g, hg, h1, h2⟩ := hκ.2 v h0
    have k : ω ^ (log ω v + 1) < κ := by
      obtain ⟨a, a1, rfl⟩ := hg
      refine lt_of_le_of_lt ((opow_le_opow_iff_right one_lt_omega0).2 ?_) h2
      by_contra hn
      have ha : a ≤ log ω v := Order.lt_add_one_iff.1 (not_le.1 hn)
      rcases eq_or_ne v 0 with rfl | v0
      · rw [log_zero_right] at ha
        exact absurd (a1.trans ha) (not_le.2 zero_lt_one)
      · exact absurd (((opow_le_opow_iff_right one_lt_omega0).2 ha).trans (opow_log_le_self ω v0)) h1.not_ge
    have : cdM v = ω ^ (log ω v + 1) + ω ^ (log ω v + 1) + v := by
      rw [cdM, ← one_add_one_eq_two, mul_add, mul_one]
    rw [this]
    exact pow_add hκ.1 (pow_add hκ.1 k k) ((lt_pow v).trans k)
  have hα' := top_pow h hα
  have α0 : (0 : Ordinal) < α := by obtain ⟨a, -, rfl⟩ := hα'; exact opow_pos _ omega0_pos
  have big' : ∀ m, ∃ μ > m, (∃ x z, Gr Pow (fun x y => y + labM x) x μ z) ∧ ∀ β, μ ≤ β → R μ β := fun m => by
    obtain ⟨μ, h1, h2, h3⟩ := big m
    refine ⟨μ, h1, ⟨0, _, ?_, h2, rfl⟩, h3⟩
    obtain ⟨a, -, rfl⟩ := h2; exact opow_pos _ omega0_pos
  have la : LimP α := by
    obtain ⟨-, k⟩ := lim_top (rule labM labM_le) h big' hα ⟨0, _, α0, hα', rfl⟩
    exact ⟨hα', fun u hu => by obtain ⟨g, x', z', k1, k2, k3⟩ := k u hu; exact ⟨g, k3.2.1, k1, k2⟩⟩
  refine label_rule labM cdM labM_le (fun v w _ _ _ l => ?_) (fun v _ => le_add_self) (fun v κ _ hκ _ h0 => cl v κ hκ h0)
    h big hα (cl 0 α la α0)
  rw [cdM, cdM, labM_code (lt_pow v), labM_code (lt_pow w)]; exact l

end LogicUnity.CrossRepo.RoadFoothillBase.Label
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.Label.closed
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.Label.label_rule
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.Label.rule_M
