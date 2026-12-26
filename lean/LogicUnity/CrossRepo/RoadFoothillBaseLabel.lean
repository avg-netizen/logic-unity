import LogicUnity.CrossRepo.RoadFoothillBasePair

/-!
# Resemblance of order 1 over a rule that shows labels: one collapse

A foothill (region T, lane E, 26 December 2026); nothing on the systems E and I, nothing on orders 2 and 3.

Base: a well-order with one relation `P x y z`, read `z = p (x, y)`, for `x < y ≤ z` and `y` in an unbounded set. Here
`p` need not grow with `x`. A point `a` serves as a code: a later `y` shows its label by the size of `p (a, y)`, and
`lt a b` says that the label of `a` is smaller than that of `b`, at each `y`.

`Tm` are terms for the ordinals below the next epsilon number after `Ω`: `cons e a l` is `ω^(Ω·e + a) + l`, with codes `a`
as parameters below `Ω`. `collapse`: if `α ≤₁ β` for all `β`, there is a map `ϑ` from the pairs `(e, a)`, read `Ω·e + a`,
with parameters below `α` to the points below `α`, with the properties of the Bachmann–Howard collapse. Compared with
`Jump.collapse`, nothing is asked about how `p` moves when `x` grows.
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Label

open Jump (Cp ResP)

variable {M : Type*} [LinearOrder M]

inductive Tm (M : Type*)
  | nil
  | cons (e : Tm M) (a : M) (l : Tm M)

/-- `ω^(Ω·c + d)` is a summand. -/
def Hd (c : Tm M) (d : M) : Tm M → Prop
  | .nil => False
  | .cons e a l => (c = e ∧ d = a) ∨ Hd c d l

/-- The order of normal forms, over an order `lt` of the parameters. -/
inductive Lt (lt : M → M → Prop) : Tm M → Tm M → Prop
  | nil_cons (e : Tm M) (a : M) (l : Tm M) : Lt lt .nil (.cons e a l)
  | tail (e : Tm M) (a : M) {l l' : Tm M} : Lt lt l l' → Lt lt (.cons e a l) (.cons e a l')
  | head {s e : Tm M} {a : M} (l : Tm M) : (∀ c d, Hd c d s → ¬ (c = e ∧ lt d a) → Lt lt c e) → Lt lt s (.cons e a l)

/-- All parameters lie below `κ`. -/
def Good (κ : M) : Tm M → Prop
  | .nil => True
  | .cons e a l => Good κ e ∧ a < κ ∧ Good κ l

theorem Good.mono {κ κ' : M} (h : κ ≤ κ') : ∀ {t : Tm M}, Good κ t → Good κ' t
  | .nil, _ => trivial
  | .cons _ _ _, g => ⟨g.1.mono h, g.2.1.trans_le h, g.2.2.mono h⟩

theorem good_hd {κ : M} {c : Tm M} {d : M} : ∀ {t : Tm M}, Good κ t → Hd c d t → Good κ c ∧ d < κ
  | .nil, _, h => h.elim
  | .cons _ _ _, g, h => by
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨g.1, g.2.1⟩
    · exact good_hd g.2.2 h

/-- `z` stands for the sum, counted from `m`. A summand `ω^(Ω·e + a)` is a point `μ ≤₁ p (a, g)`, where `g` lies beyond a
point that stands for `e`, counted from `μ` itself. -/
def Re (P : M → M → M → Prop) (R : M → M → Prop) : M → Tm M → M → Prop
  | m, .nil, z => z = m
  | m, .cons e a l, z => ∃ μ u x g y, m < μ ∧ P a μ u ∧ Re P R μ e x ∧ x < g ∧ P a g y ∧ R μ y ∧ Re P R y l z

variable {P : M → M → M → Prop} {R : M → M → Prop} {lt : M → M → Prop}

/-- What is asked of the rule. -/
structure Rule (P : M → M → M → Prop) (lt : M → M → Prop) : Prop where
  low : ∀ x y z, P x y z → x < y
  up : ∀ x y z, P x y z → y ≤ z
  total : ∀ x x' y z, P x y z → x' < y → ∃ z', P x' y z'
  next : ∀ x y z x' y' z', P x y z → P x' y' z' → y < y' → z < y'
  shows : ∀ a b y z z', lt a b → P a y z → P b y z' → z < z'

variable (H : Rule P lt)

include H in
theorem re_ge : ∀ (t : Tm M) (m z : M), Re P R m t z → m ≤ z
  | .nil, _, _, h => (show _ = _ from h).ge
  | .cons e a l, m, z, h => by
    obtain ⟨μ, u, x, g, y, h1, -, h3, h4, h5, -, h7⟩ := h
    exact h1.le.trans ((re_ge e μ x h3).trans (h4.le.trans ((H.up _ _ _ h5).trans (re_ge l y z h7))))

include H in
/-- Finitely many points show that `z` stands for `t`. -/
theorem wit {κ : M} : ∀ (t : Tm M) (m z : M), Re P R m t z → Good κ t → ∃ (A : Type) (_ : Finite A) (q : A → M) (i k : A),
    q i = m ∧ q k = z ∧ (∀ a, q a ≤ z) ∧ ∀ w, Cp P R q w → (∀ a, q a < κ → w a = q a) → Re P R (w i) t (w k)
  | .nil, m, z, h, _ => ⟨Unit, inferInstance, fun _ => m, (), (), rfl, (show z = m from h).symm,
      fun _ => (show z = m from h).ge, fun _ _ _ => rfl⟩
  | .cons e a l, m, z, h, g0 => by
    obtain ⟨μ, u, x, g, y, h1, h2, h3, h4, h5, h6, h7⟩ := h
    obtain ⟨A, _, q, i, k, q1, q2, q3, q4⟩ := wit e μ x h3 g0.1
    obtain ⟨A', _, q', i', k', q1', q2', q3', q4'⟩ := wit l y z h7 g0.2.2
    have yz : y ≤ z := re_ge H l y z h7
    have gz : g ≤ z := (H.up _ _ _ h5).trans yz
    have μx : μ ≤ x := re_ge H e μ x h3
    have μg : μ < g := μx.trans_lt h4
    have ug : u < g := H.next _ _ _ _ _ _ h2 h5 μg
    let f : (A ⊕ A') ⊕ Fin 4 → M := Sum.elim (Sum.elim q q') ![m, a, u, g]
    refine ⟨(A ⊕ A') ⊕ Fin 4, inferInstance, f, .inr 0, .inl (.inr k'), rfl, q2', ?_, fun w w1 w2 => ?_⟩
    · rintro ((c | c) | c)
      · exact (q3 c).trans (h4.le.trans gz)
      · exact q3' c
      · fin_cases c
        · exact h1.le.trans (μg.le.trans gz)
        · exact (H.low _ _ _ h2).le.trans (μg.le.trans gz)
        · exact ug.le.trans gz
        · exact gz
    · have r1 := q4 (w ∘ fun c => .inl (.inl c)) (w1.comp fun c => .inl (.inl c)) fun c hc => w2 (.inl (.inl c)) hc
      have r2 := q4' (w ∘ fun c => .inl (.inr c)) (w1.comp fun c => .inl (.inr c)) fun c hc => w2 (.inl (.inr c)) hc
      have ei : f (.inl (.inl i)) = μ := q1
      have ek : f (.inl (.inl k)) = x := q2
      have ei' : f (.inl (.inr i')) = y := q1'
      have ea : w (.inr 1) = a := w2 (.inr 1) g0.2.1
      have pa : ∀ b d, P a (f b) (f d) → P a (w b) (w d) := fun b d hb => by
        have := (w1.2.1 (.inr 1) b d).1 hb
        rwa [ea] at this
      refine ⟨w (.inl (.inl i)), w (.inr 2), w (.inl (.inl k)), w (.inr 3), w (.inl (.inr i')), ?_, ?_, r1, ?_, ?_, ?_, r2⟩
      · exact (w1.1 _ _).1 (show f (.inr 0) < _ by rw [ei]; exact h1)
      · exact pa _ _ (by rw [ei]; exact h2)
      · exact (w1.1 _ _).1 (show _ < f (.inr 3) by rw [ek]; exact h4)
      · exact pa _ _ (by rw [ei']; exact h5)
      · exact (w1.2.2 _ _).1 (show R (f _) (f _) by rw [ei, ei']; exact h6)

/-- What is used of `≤₁`: copies below a point `μ` that occurs as `y`, up to a value of `p`. -/
def Loc (P : M → M → M → Prop) (R : M → M → Prop) : Prop :=
  (∀ a μ u b g y, P a μ u → P b g y → R μ y → ∀ (A : Type) [Finite A] (z : A → M), (∀ a, z a < y) →
    ∃ w, Cp P R z w ∧ (∀ a, w a < μ) ∧ ∀ a, z a < μ → w a = z a) ∧
  ∀ α β γ, R α β → α ≤ γ → γ ≤ β → R α γ

theorem ResP.loc (h : ResP P R) : Loc P R :=
  ⟨fun _ μ _ _ _ y _ _ k => ((h μ y).1 k).2, fun _ _ _ k h1 h2 => h.mid k h1 h2⟩

variable (h : Loc P R)

include H h in
/-- Below a point `μ ≤₁ y` there is room for all sums whose summands lose before `y`. -/
theorem room {μ y b₀ g₀ : M} (hy : P b₀ g₀ y) (hR : R μ y) : ∀ (s : Tm M), Good μ s →
    (∀ c d, Hd c d s → ∃ u x g v, P d μ u ∧ Re P R μ c x ∧ x < g ∧ P d g v ∧ v < y) → ∀ m < μ, ∃ z < μ, Re P R m s z
  | .nil, _, _, m, hm => ⟨m, hm, rfl⟩
  | .cons c d l, g0, k, m, hm => by
    obtain ⟨u, x, g, v, k1, k2, k3, k4, k5⟩ := k c d (.inl ⟨rfl, rfl⟩)
    obtain ⟨A, _, q, i, j, q1, q2, q3, q4⟩ := wit H c μ x k2 g0.1
    have μg : μ < g := (re_ge H c μ x k2).trans_lt k3
    have ug : u < g := H.next _ _ _ _ _ _ k1 k4 μg
    have gy : g < y := (H.up _ _ _ k4).trans_lt k5
    let f : A ⊕ Fin 5 → M := Sum.elim q ![m, d, u, g, v]
    obtain ⟨w, w1, w2, w3⟩ := h.1 _ _ _ _ _ _ k1 hy hR (A ⊕ Fin 5) f (by
      rintro (a | a)
      · exact (q3 a).trans_lt (k3.trans gy)
      · fin_cases a
        · exact hm.trans (μg.trans gy)
        · exact g0.2.1.trans (μg.trans gy)
        · exact ug.trans gy
        · exact gy
        · exact k5)
    have r := q4 (w ∘ .inl) (w1.comp .inl) fun a ha => w3 (.inl a) ha
    have ei : f (.inl i) = μ := q1
    have ej : f (.inl j) = x := q2
    have e0 : w (.inr 0) = m := w3 (.inr 0) hm
    have e1 : w (.inr 1) = d := w3 (.inr 1) g0.2.1
    have pd : ∀ b b', P d (f b) (f b') → P d (w b) (w b') := fun b b' hb => by
      have := (w1.2.1 (.inr 1) b b').1 hb
      rwa [e1] at this
    obtain ⟨z, z1, z2⟩ := room hy hR l g0.2.2 (fun c' d' h' => k c' d' (.inr h')) (w (.inr 4)) (w2 _)
    refine ⟨z, z1, w (.inl i), w (.inr 2), w (.inl j), w (.inr 3), w (.inr 4), ?_, ?_, r, ?_, pd (.inr 3) (.inr 4) k4, ?_, z2⟩
    · have := (w1.1 (.inr 0) (.inl i)).1 (show m < f (.inl i) by rw [ei]; exact hm)
      rwa [e0] at this
    · exact pd _ _ (by rw [ei]; exact k1)
    · exact (w1.1 _ _).1 (show _ < f (.inr 3) by rw [ej]; exact k3)
    · exact (w1.2.2 _ (.inr 4)).1 (show R (f _) v by
        rw [ei]; exact h.2 _ _ _ hR (μg.le.trans (H.up _ _ _ k4)) k5.le)

include H h in
/-- Smaller terms stand lower, and at least two values of `y` lie between. -/
theorem lower {s t : Tm M} (l : Lt lt s t) : ∀ m z, Re P R m t z → Good m s →
    ∃ z' g g' a u a' u', Re P R m s z' ∧ z' < g ∧ g < g' ∧ g' ≤ z ∧ P a g u ∧ P a' g' u' := by
  induction l with
  | nil_cons e a l =>
    rintro m z ⟨μ, u, x, g, y, h1, h2, h3, h4, h5, h6, h7⟩ -
    exact ⟨m, μ, g, a, u, a, y, rfl, h1, (re_ge H e μ x h3).trans_lt h4, (H.up _ _ _ h5).trans (re_ge H l y z h7), h2, h5⟩
  | tail e a _ ih =>
    rintro m z ⟨μ, u, x, g, y, h1, h2, h3, h4, h5, h6, h7⟩ g0
    have my : m ≤ y := h1.le.trans ((re_ge H e μ x h3).trans (h4.le.trans (H.up _ _ _ h5)))
    obtain ⟨z', g1, g2, b, v, b', v', k1, k⟩ := ih y z h7 (g0.2.2.mono my)
    exact ⟨z', g1, g2, b, v, b', v', ⟨μ, u, x, g, y, h1, h2, h3, h4, h5, h6, k1⟩, k⟩
  | @head s e a l _ ih =>
    rintro m z ⟨μ, u, x, g, y, h1, h2, h3, h4, h5, h6, h7⟩ g0
    have g1 : Good μ s := g0.mono h1.le
    have μg : μ < g := (re_ge H e μ x h3).trans_lt h4
    obtain ⟨z', k1, k2⟩ := room H h h5 h6 s g1 (fun c d hcd => by
      obtain ⟨gc, gd⟩ := good_hd g1 hcd
      obtain ⟨v, hv⟩ := H.total _ d _ _ h2 gd
      by_cases e0 : c = e ∧ lt d a
      · obtain ⟨rfl, e2⟩ := e0
        obtain ⟨v', hv'⟩ := H.total _ d _ _ h5 (gd.trans μg)
        exact ⟨v, x, g, v', hv, h3, h4, hv', H.shows _ _ _ _ _ e2 hv' h5⟩
      · obtain ⟨x', g', g'', b, w, b', w', j1, j2, j3, j4, j5, j6⟩ := ih c d hcd e0 μ x h3 gc
        obtain ⟨v', hv'⟩ := H.total _ d _ _ j5 (gd.trans ((re_ge H c μ x' j1).trans_lt j2))
        exact ⟨v, x', g', v', hv, j1, j2, hv', (H.next _ _ _ _ _ _ hv' j6 j3).trans_le
          (j4.trans (h4.le.trans (H.up _ _ _ h5)))⟩) m h1
    exact ⟨z', μ, g, a, u, a, y, k2, k1, μg, (H.up _ _ _ h5).trans (re_ge H l y z h7), h2, h5⟩

/-! ### The collapse -/

/-- `κ` is one of the points `y`, has the parameters below it, and resembles what stands for `Ω·e + a` over `κ`. -/
def Top (P : M → M → M → Prop) (R : M → M → Prop) (κ : M) (e : Tm M) (a : M) : Prop :=
  Good κ e ∧ ∃ u x g y, P a κ u ∧ Re P R κ e x ∧ x < g ∧ P a g y ∧ R κ y

theorem params : ∀ (t : Tm M), ∃ (A : Type) (_ : Finite A) (q : A → M), ∀ κ, Good κ t ↔ ∀ a, q a < κ
  | .nil => ⟨Empty, inferInstance, Empty.elim, fun _ => ⟨fun _ a => a.elim, fun _ => trivial⟩⟩
  | .cons e a l => by
    obtain ⟨A, _, q, hq⟩ := params e
    obtain ⟨A', _, q', hq'⟩ := params l
    refine ⟨(A ⊕ A') ⊕ Unit, inferInstance, Sum.elim (Sum.elim q q') fun _ => a, fun κ => ?_⟩
    simp [Good, hq κ, hq' κ, Sum.forall, and_comm, and_left_comm]

include H h in
/-- If `κ` goes on to resemble a later point, there is a smaller `κ'` for the same pair. -/
theorem descend {κ β u x g y b₀ g₀ : M} {e : Tm M} {a : M} (g0 : Good κ e) (h1 : P a κ u) (h2 : Re P R κ e x) (h3 : x < g)
    (h4 : P a g y) (hβ : P b₀ g₀ β) (h5 : R κ β) (h6 : y < β) : ∃ κ' < κ, Top P R κ' e a := by
  obtain ⟨A, _, q, i, j, q1, q2, q3, q4⟩ := wit H e κ x h2 g0
  obtain ⟨A', _, q', hq'⟩ := params e
  have κg : κ < g := (re_ge H e κ x h2).trans_lt h3
  have gy : g ≤ y := H.up _ _ _ h4
  have ug : u < g := H.next _ _ _ _ _ _ h1 h4 κg
  have aκ : a < κ := H.low _ _ _ h1
  let f : (A ⊕ A') ⊕ Fin 4 → M := Sum.elim (Sum.elim q q') ![a, u, g, y]
  obtain ⟨w, w1, w2, w3⟩ := h.1 _ _ _ _ _ _ h1 hβ h5 ((A ⊕ A') ⊕ Fin 4) f (by
    rintro ((c | c) | c)
    · exact (q3 c).trans_lt (h3.trans (gy.trans_lt h6))
    · exact ((hq' κ).1 g0 c).trans (κg.trans (gy.trans_lt h6))
    · fin_cases c
      · exact aκ.trans (κg.trans (gy.trans_lt h6))
      · exact ug.trans (gy.trans_lt h6)
      · exact gy.trans_lt h6
      · exact h6)
  have r := q4 (w ∘ fun c => .inl (.inl c)) (w1.comp fun c => .inl (.inl c)) fun c hc => w3 (.inl (.inl c)) hc
  have ei : f (.inl (.inl i)) = κ := q1
  have ej : f (.inl (.inl j)) = x := q2
  have ea : w (.inr 0) = a := w3 (.inr 0) aκ
  have pa : ∀ b d, P a (f b) (f d) → P a (w b) (w d) := fun b d hb => by
    have := (w1.2.1 (.inr 0) b d).1 hb
    rwa [ea] at this
  refine ⟨w (.inl (.inl i)), w2 _, (hq' _).2 fun c => ?_, w (.inr 1), w (.inl (.inl j)), w (.inr 2), w (.inr 3), ?_, r, ?_,
    pa (.inr 2) (.inr 3) h4, ?_⟩
  · have c1 := (hq' κ).1 g0 c
    have := (w1.1 (.inl (.inr c)) (.inl (.inl i))).1 (show q' c < f _ by rw [ei]; exact c1)
    rwa [show w (.inl (.inr c)) = q' c from w3 (.inl (.inr c)) c1] at this
  · exact pa _ _ (by rw [ei]; exact h1)
  · exact (w1.1 _ _).1 (show _ < f (.inr 2) by rw [ej]; exact h3)
  · exact (w1.2.2 _ (.inr 3)).1 (show R (f _) y by rw [ei]; exact h.2 _ _ _ h5 (κg.le.trans gy) h6.le)

include H h in
/-- A smaller pair with parameters below `κ` is reached below `κ`. -/
theorem top_lower {κ : M} {e e' : Tm M} {a a' : M} (t : Top P R κ e' a') (l : Lt lt e e' ∨ e = e' ∧ lt a a') (g1 : Good κ e)
    (g2 : a < κ) : ∃ κ' < κ, Top P R κ' e a := by
  obtain ⟨t0, u, x, g, y, t1, t2, t3, t4, t5⟩ := t
  have κg := (re_ge H e' _ x t2).trans_lt t3
  obtain ⟨v, hv⟩ := H.total _ a _ _ t1 g2
  rcases l with l | ⟨rfl, l⟩
  · obtain ⟨x', g', g'', b, w, b', w', j1, j2, j3, j4, j5, j6⟩ := lower H h l _ x t2 g1
    obtain ⟨v', hv'⟩ := H.total _ a _ _ j5 (g2.trans ((re_ge H e _ x' j1).trans_lt j2))
    exact descend H h g1 hv j1 j2 hv' t4 t5 ((H.next _ _ _ _ _ _ hv' j6 j3).trans_le
      (j4.trans (t3.le.trans (H.up _ _ _ t4))))
  · obtain ⟨v', hv'⟩ := H.total _ a _ _ t4 (g2.trans κg)
    exact descend H h g1 hv t2 t3 hv' t4 t5 (H.shows _ _ _ _ _ l hv' t4)

omit h in
include H in
/-- **A rule that shows labels gives a Bachmann–Howard collapse**, whether it grows with `x` or not. The last part says
that the values of `ϑ` are limits of points `y`. -/
theorem collapse [WellFoundedLT M] (h : ResP P R) (big : ∀ m : M, ∃ μ > m, (∃ x z, P x μ z) ∧ ∀ β, μ ≤ β → R μ β)
    {α : M} (hα : ∀ β, α ≤ β → R α β) (hP : ∃ x z, P x α z) :
    ∃ ϑ : Tm M → M → M, (∀ e a, Good α e → a < α → ϑ e a < α ∧ Good (ϑ e a) e ∧ a < ϑ e a ∧
        (∃ x z, P x (ϑ e a) z) ∧ ∀ v < ϑ e a, ∃ g x z, v < g ∧ g < ϑ e a ∧ P x g z) ∧
      ∀ e a e' a', Good α e → a < α → Good α e' → a' < α → Lt lt e e' ∨ e = e' ∧ lt a a' →
        Good (ϑ e' a') e → a < ϑ e' a' → ϑ e a < ϑ e' a' := by
  classical
  have ex : ∀ (t : Tm M), Good α t → ∀ m, α ≤ m → ∃ z, Re P R m t z := by
    intro t
    induction t with
    | nil => exact fun _ m _ => ⟨m, rfl⟩
    | cons e a l ihe ihl =>
      intro g0 m hm
      obtain ⟨μ, h1, ⟨x', z', h2⟩, h3⟩ := big m
      have αμ := hm.trans_lt h1
      obtain ⟨u, hu⟩ := H.total _ a _ _ h2 (g0.2.1.trans αμ)
      obtain ⟨x, hx⟩ := ihe g0.1 μ αμ.le
      have μx := re_ge H e μ x hx
      obtain ⟨g, k1, ⟨x'', z'', k2⟩, -⟩ := big x
      have μg := μx.trans_lt k1
      obtain ⟨y, hy⟩ := H.total _ a _ _ k2 (g0.2.1.trans (αμ.trans μg))
      have gy := H.up _ _ _ hy
      obtain ⟨z, hz⟩ := ihl g0.2.2 y (αμ.le.trans (μg.le.trans gy))
      exact ⟨z, μ, u, x, g, y, h1, hu, hx, k1, hy, h3 _ (μg.le.trans gy), hz⟩
  have small : ∀ e a, Good α e → a < α → ∃ κ < α, Top P R κ e a := fun e a g0 ha => by
    obtain ⟨x, hx⟩ := ex e g0 α le_rfl
    obtain ⟨x', z', h0⟩ := hP
    obtain ⟨u, hu⟩ := H.total _ a _ _ h0 ha
    obtain ⟨g, k1, ⟨x'', z'', k2⟩, -⟩ := big x
    have αg := (re_ge H e α x hx).trans_lt k1
    obtain ⟨y, hy⟩ := H.total _ a _ _ k2 (ha.trans αg)
    obtain ⟨β, hβ, ⟨x₁, z₁, hz⟩, -⟩ := big y
    have hβ' := hβ.trans_le (H.up _ _ _ hz)
    exact descend H (ResP.loc h) g0 hu hx k1 hy hz (hα z₁ (αg.le.trans ((H.up _ _ _ hy).trans hβ'.le))) hβ'
  have least : ∀ (e : Tm M) (a : M), ∃ κ, (∃ κ, Top P R κ e a) → Top P R κ e a ∧ ∀ κ', Top P R κ' e a → κ ≤ κ' := fun e a => by
    by_cases k : ∃ κ, Top P R κ e a
    · obtain ⟨m, m1, m2⟩ := (wellFounded_lt (α := M)).has_min {κ | Top P R κ e a} k
      exact ⟨m, fun _ => ⟨m1, fun κ' hκ' => not_lt.1 (m2 κ' hκ')⟩⟩
    · exact ⟨α, fun h' => absurd h' k⟩
  choose ϑ hϑ using least
  refine ⟨ϑ, fun e a g0 ha => ?_, fun e a e' a' ge ha ge' ha' l g1 g2 => ?_⟩
  · obtain ⟨κ, k1, k2⟩ := small e a g0 ha
    obtain ⟨⟨t0, u, x, g, y, t1, t2, t3, t4, t5⟩, t⟩ := hϑ e a ⟨κ, k2⟩
    refine ⟨(t κ k2).trans_lt k1, t0, H.low _ _ _ t1, ⟨_, _, t1⟩, fun v hv => ?_⟩
    have κg := (re_ge H e _ x t2).trans_lt t3
    have gy := H.up _ _ _ t4
    obtain ⟨w, w1, w2, w3⟩ := ((h _ y).1 t5).2 (Fin 4) ![v, a, ϑ e a, u] (by
      intro i
      fin_cases i
      · exact hv.trans (κg.trans_le gy)
      · exact (H.low _ _ _ t1).trans (κg.trans_le gy)
      · exact κg.trans_le gy
      · exact (H.next _ _ _ _ _ _ t1 t4 κg).trans_le gy)
    have e0 : w 0 = v := w3 0 hv
    have := (w1.1 0 2).1 hv
    rw [e0] at this
    exact ⟨w 2, w 1, w 3, this, w2 2, (w1.2.1 1 2 3).1 t1⟩
  · obtain ⟨κ, -, k2⟩ := small e' a' ge' ha'
    obtain ⟨κ', e1, e2⟩ := top_lower H (ResP.loc h) (hϑ e' a' ⟨κ, k2⟩).1 l g1 g2
    exact ((hϑ e a ⟨κ', e2⟩).2 κ' e2).trans_lt e1

end LogicUnity.CrossRepo.RoadFoothillBase.Label
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.Label.collapse
