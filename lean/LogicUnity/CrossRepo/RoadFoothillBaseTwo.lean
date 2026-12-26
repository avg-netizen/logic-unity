import LogicUnity.CrossRepo.RoadFoothillBaseOne

/-!
# Two nested collapses from a rule that ties one sort of labels to a class of points

A foothill (region T, lane E, 26 December 2026), companion of `RoadFoothillBaseLabel`; nothing on the systems E and I,
nothing on orders 2 and 3.

A class `D` of points (`Dm`) cuts the base into blocks. A label below the start `c` of the block can be shown to all later
points (`B a p`: `a` is a code for `p`). A label in the block is shown inside its block, and at the next point `e` of `D`
it is shown together with the points of the block (`Sh e a p`). `Base` lists what is asked.

`T false` are closed sums of `ω^(Ω₂·E + s)`; `T true` the labels `0`, `th0 E s` for `ϑ₀ (ϑ₁ (Ω₂·E + s))` and `th1 E s` for
`ϑ₁ (Ω₂·E + s)`. `two`: if the blocks are long, each `α ≤₁ ∞` of `D` has the terms `th0 E s` as points of `D` below it, in
strictly increasing order.
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Label

open Jump (Cp ResP)

inductive T : Bool → Type
  | nil : T false
  | cons (E : T false) (s : T true) (K : T false) : T false
  | zero : T true
  | th0 (E : T false) (s : T true) : T true
  | th1 (E : T false) (s : T true) : T true

/-- `ω^(Ω₂·c + d)` is a summand. -/
def THd (c : T false) (d : T true) : ∀ {b}, T b → Prop
  | _, .cons E s K => (c = E ∧ d = s) ∨ THd c d K
  | _, .nil => False
  | _, .zero => False
  | _, .th0 _ _ => False
  | _, .th1 _ _ => False

/-- The labels that occur in a sum, not inside others. -/
def Cm (d : T true) : ∀ {b}, T b → Prop
  | _, .cons E s K => Cm d E ∨ d = s ∨ Cm d K
  | _, .nil => False
  | _, .zero => False
  | _, .th0 _ _ => False
  | _, .th1 _ _ => False

/-- The terms `th0 E s` that occur, not inside others of this kind. -/
def Dp (k : T true) : ∀ {b}, T b → Prop
  | _, .cons E s K => Dp k E ∨ Dp k s ∨ Dp k K
  | _, .nil => False
  | _, .zero => False
  | _, .th0 E s => k = .th0 E s
  | _, .th1 E s => Dp k E ∨ Dp k s

/-- The order of the closed terms. -/
inductive TLt : ∀ {b}, T b → T b → Prop
  | nil_cons (E s K) : TLt .nil (.cons E s K)
  | tail (E s) {K K'} : TLt K K' → TLt (.cons E s K) (.cons E s K')
  | head {t E : T false} {s : T true} (K) (f : T false → T true → Bool) : (∀ c d, THd c d t → f c d = true → TLt c E) →
      (∀ c d, THd c d t → f c d = false → c = E) → (∀ c d, THd c d t → f c d = false → TLt d s) → TLt t (.cons E s K)
  | zero0 (E s) : TLt .zero (.th0 E s)
  | zero1 (E s) : TLt .zero (.th1 E s)
  | lev (E s E' s') : TLt (.th0 E s) (.th1 E' s')
  | fst1 {E s E' s'} : TLt E E' → (∀ c, Cm c E → TLt c (.th1 E' s')) → TLt s (.th1 E' s') → TLt (.th1 E s) (.th1 E' s')
  | snd1 {E s s'} : TLt s s' → TLt (.th1 E s) (.th1 E s')
  | par1 {t E s} : Cm t E ∨ t = s → TLt t (.th1 E s)
  | par1' {t c E s} : Cm c E ∨ c = s → TLt t c → TLt t (.th1 E s)
  | th {E s E' s'} : TLt (.th1 E s) (.th1 E' s') → (∀ k, Dp k (.th1 E s) → TLt k (.th0 E' s')) → TLt (.th0 E s) (.th0 E' s')
  | par0 {t E s} : Dp t (.th1 E s) → TLt t (.th0 E s)
  | par0' {t k E s} : Dp k (.th1 E s) → TLt t k → TLt t (.th0 E s)

variable {M : Type*} [LinearOrder M]

section defs
variable (P : M → M → M → Prop) (z₀ i₀ : M)

/-- `a` is one of the points `y`. -/
def Pw (a : M) : Prop := P z₀ a a
/-- `c` is in the class `D`. -/
def Dm (c : M) : Prop := ∃ c₁, P i₀ c c₁ ∧ c < c₁
/-- `e` is the next point of `D` after `c`. -/
def Nx (c e : M) : Prop := Dm P i₀ c ∧ Dm P i₀ e ∧ ∃ v, P c e v ∧ e < v
/-- `a` is a code that shows a label at `e`. -/
def Kd (e a : M) : Prop := ¬ Pw P z₀ a ∧ a ≠ i₀ ∧ ∃ v, P a e v ∧ e < v
def Ks (e a : M) : Prop := a = z₀ ∨ Kd P z₀ i₀ e a
/-- At `e` the label of `a` is shown to be `p`. -/
def Sh (e a p : M) : Prop := ∃ v, P a e v ∧ P p e v ∧ e < v
/-- The label of `a` is smaller than that of `b`, as seen at `e`. -/
def lt' (e a b : M) : Prop := Ks P z₀ i₀ e a ∧ Ks P z₀ i₀ e b ∧ ∃ v v', P a e v ∧ P b e v' ∧ v < v'
/-- The relation inside the block from `c` to `e`. -/
def In (c e x y z : M) : Prop := P x y z ∧ c < y ∧ y < e
/-- `κ` is a point `y` inside the block, and a limit of points `y`. -/
def Bk (c e κ : M) : Prop := c < κ ∧ κ < e ∧ Pw P z₀ κ ∧ ∀ m < κ, ∃ g, Pw P z₀ g ∧ m < g ∧ g < κ
end defs

/-- What is asked of the rule. -/
structure Base (P : M → M → M → Prop) (z₀ i₀ : M) (B : M → M → Prop) : Prop where
  low : ∀ x y z, P x y z → x < y
  up : ∀ x y z, P x y z → y ≤ z
  fn : ∀ x y z z', P x y z → P x y z' → z = z'
  total : ∀ x x' y z, P x y z → x' < y → ∃ z', P x' y z'
  next : ∀ x y z x' y' z', P x y z → P x' y' z' → y < y' → z < y'
  bot : ∀ m, z₀ ≤ m
  pw : ∀ x y z, P x y z → Pw P z₀ y
  shows : ∀ c e y a b z z', Nx P i₀ c e → c < y → y < e → lt' P z₀ i₀ e a b → P a y z → P b y z' → z < z'
  gt : ∀ c e p v, Nx P i₀ c e → Pw P z₀ p → c ≤ p → p < e → P p e v → e < v
  mark : ∀ c e p v e₁, Nx P i₀ c e → Pw P z₀ p → c ≤ p → p < e → P p e v → P i₀ e e₁ → e₁ ≤ v
  lt : ∀ c e p p' v v', Nx P i₀ c e → Pw P z₀ p → Pw P z₀ p' → c ≤ p → p < p' → p' < e → P p e v → P p' e v' → v < v'
  small : ∀ c e b p v v', Nx P i₀ c e → Ks P z₀ i₀ e b → Pw P z₀ p → c < p → p < e → b < p → P b e v → P p e v' → v < v'
  le : ∀ c e a p, Nx P i₀ c e → Kd P z₀ i₀ e a → Sh P e a p → Pw P z₀ p → c < p → p < e → p ≤ a
  code1 : ∀ c e p κ, Nx P i₀ c e → Pw P z₀ p → c < p → p < κ → Bk P z₀ c e κ → ∃ a < κ, Kd P z₀ i₀ e a ∧ Sh P e a p
  code0 : ∀ p p' p'', Dm P i₀ p → Dm P i₀ p' → Dm P i₀ p'' → p < p' → p' < p'' → ∃ a < p'', B a p
  B1 : ∀ a p, B a p → p ≤ a
  B2 : ∀ c e a p, Nx P i₀ c e → B a p → a < c → Kd P z₀ i₀ e a
  B3 : ∀ c e a p a' p', Nx P i₀ c e → B a p → B a' p' → a < c → a' < c → p < p' → lt' P z₀ i₀ e a a'
  B4 : ∀ c e a p b q, Nx P i₀ c e → B a p → a < c → Kd P z₀ i₀ e b → Sh P e b q → Pw P z₀ q → c < q → q < e → lt' P z₀ i₀ e a b

section
variable (P : M → M → M → Prop) (R : M → M → Prop) (z₀ i₀ : M) (B : M → M → Prop)

/-- `q` stands for `ϑ₁ (Ω₂·E + s)` in the block; `X` and `Y` say what stands for `E` and `s`. -/
def Qr (X Y : M → M → Tm M → M → Prop) (c e q : M) : Prop :=
  ∃ E' b, X c e E' z₀ ∧ Y c e .nil b ∧ Top (In P c e) R q E' b ∧ c < q ∧ q < e ∧ Pw P z₀ q

/-- `p` stands for `ϑ₀ (ϑ₁ (Ω₂·E + s))`. -/
def Vr (X Y : M → M → Tm M → M → Prop) (p : M) : Prop :=
  ∃ e q y, Nx P i₀ p e ∧ Qr P R z₀ X Y p e q ∧ P q e y ∧ R p y

/-- In the block from `c` to `e`, a sum is represented by a term with codes, a label by a code `a`. -/
def Rp : ∀ {b}, T b → M → M → Tm M → M → Prop
  | _, .nil => fun _ _ t _ => t = .nil
  | _, .cons E s K => fun c e t _ => ∃ E' b K', t = .cons E' b K' ∧ Rp E c e E' z₀ ∧ Rp s c e .nil b ∧ Rp K c e K' z₀
  | _, .zero => fun _ _ _ a => a = z₀
  | _, .th0 E s => fun c _ _ a => a < c ∧ ∃ p, B a p ∧ Vr P R z₀ i₀ (Rp E) (Rp s) p
  | _, .th1 E s => fun c e _ a => a < e ∧ Kd P z₀ i₀ e a ∧ ∃ p, Sh P e a p ∧ Qr P R z₀ (Rp E) (Rp s) c e p

/-- `p` stands for the label `t = th0 E s`. -/
def Vl : T true → M → Prop
  | .th0 E s, p => Vr P R z₀ i₀ (Rp P R z₀ i₀ B E) (Rp P R z₀ i₀ B s) p
  | _, _ => False

/-- The parts `th0 E s` of `t` have representatives below `c`. -/
def Av {b} (c : M) (t : T b) : Prop := ∀ k, Dp k t → ∃ p < c, Vl P R z₀ i₀ B k p

def DL (c : M) : Prop := ∀ m < c, ∃ p, m < p ∧ p < c ∧ Dm P i₀ p
end

variable {P : M → M → M → Prop} {R : M → M → Prop} {z₀ i₀ : M} {B : M → M → Prop}

/-! ### Terms with parameters -/

def Par (x : M) : Tm M → Prop
  | .nil => False
  | .cons e a l => Par x e ∨ x = a ∨ Par x l

theorem good_iff {κ : M} : ∀ {t : Tm M}, Good κ t ↔ ∀ x, Par x t → x < κ
  | .nil => ⟨fun _ _ h => h.elim, fun _ => trivial⟩
  | .cons e a l => by
    simp only [Good, Par, good_iff (t := e), good_iff (t := l)]
    constructor
    · rintro ⟨h1, h2, h3⟩ x (h | rfl | h)
      exacts [h1 x h, h2, h3 x h]
    · exact fun h => ⟨fun x hx => h x (.inl hx), h a (.inr (.inl rfl)), fun x hx => h x (.inr (.inr hx))⟩

theorem good_bound {κ : M} : ∀ {t : Tm M}, Good κ t → ∀ m₀ < κ, ∃ m < κ, m₀ ≤ m ∧ ∀ κ' > m, Good κ' t
  | .nil, _, m₀, h => ⟨m₀, h, le_rfl, fun _ _ => trivial⟩
  | .cons e a l, g, m₀, h => by
    obtain ⟨m, h1, h2, h3⟩ := good_bound g.1 m₀ h
    obtain ⟨m', h1', h2', h3'⟩ := good_bound g.2.2 m h1
    exact ⟨max m' a, max_lt h1' g.2.1, h2.trans (h2'.trans (le_max_left _ _)), fun κ' k =>
      ⟨h3 κ' ((h2'.trans (le_max_left _ _)).trans_lt k), (le_max_right _ _).trans_lt k, h3' κ' ((le_max_left _ _).trans_lt k)⟩⟩

def map (f : M → M) : Tm M → Tm M
  | .nil => .nil
  | .cons e a l => .cons (map f e) (f a) (map f l)

theorem good_map {κ κ' : M} {f : M → M} : ∀ {t : Tm M}, (∀ x, Par x t → x < κ → f x < κ') → Good κ t → Good κ' (map f t)
  | .nil, _, _ => trivial
  | .cons _ a _, h, g => ⟨good_map (fun x hx => h x (.inl hx)) g.1, h a (.inr (.inl rfl)) g.2.1,
      good_map (fun x hx => h x (.inr (.inr hx))) g.2.2⟩

/-! ### Copies as maps on finite sets -/

/-- `f` is a copy of the set `G`. -/
def On (P : M → M → M → Prop) (R : M → M → Prop) (G : Set M) (f : M → M) : Prop :=
  (∀ x ∈ G, ∀ y ∈ G, x < y ↔ f x < f y) ∧ (∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, P x y z ↔ P (f x) (f y) (f z)) ∧
    ∀ x ∈ G, ∀ y ∈ G, R x y ↔ R (f x) (f y)

theorem copy_on (h : ResP P R) {α β : M} (k : R α β) {G : Set M} (hG : G.Finite) (hb : ∀ x ∈ G, x < β) :
    ∃ f, On P R G f ∧ (∀ x ∈ G, f x < α) ∧ ∀ x ∈ G, x < α → f x = x := by
  classical
  -- a finite set is counted by a type of the lowest universe
  obtain ⟨n, ⟨eq⟩⟩ := hG.to_subtype.exists_equiv_fin
  obtain ⟨w, w1, w2, w3⟩ := ((h α β).1 k).2 (Fin n) (fun i => (eq.symm i : M)) (fun i => hb _ (eq.symm i).2)
  refine ⟨fun x => if hx : x ∈ G then w (eq ⟨x, hx⟩) else x, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx y hy
    have := w1.1 (eq ⟨x, hx⟩) (eq ⟨y, hy⟩)
    simpa [hx, hy] using this
  · intro x hx y hy z hz
    have := w1.2.1 (eq ⟨x, hx⟩) (eq ⟨y, hy⟩) (eq ⟨z, hz⟩)
    simpa [hx, hy, hz] using this
  · intro x hx y hy
    have := w1.2.2 (eq ⟨x, hx⟩) (eq ⟨y, hy⟩)
    simpa [hx, hy] using this
  · intro x hx
    simpa [hx] using w2 (eq ⟨x, hx⟩)
  · intro x hx hxα
    have := w3 (eq ⟨x, hx⟩) (by simpa using hxα)
    simpa [hx] using this

variable (H : Base P z₀ i₀ B)

/-! ### The block as a base of its own -/

include H in
theorem nx_lt {c e : M} (n : Nx P i₀ c e) : c < e := by obtain ⟨-, -, v, h, -⟩ := n; exact H.low _ _ _ h

include H in
theorem dm_pw {c : M} (n : Dm P i₀ c) : Pw P z₀ c := by obtain ⟨v, h, -⟩ := n; exact H.pw _ _ _ h

include H in
theorem blk_rule {c e : M} (n : Nx P i₀ c e) : Rule (In P c e) (lt' P z₀ i₀ e) where
  low _ _ _ h := H.low _ _ _ h.1
  up _ _ _ h := H.up _ _ _ h.1
  total _ _ _ _ h1 h2 := by obtain ⟨z, hz⟩ := H.total _ _ _ _ h1.1 h2; exact ⟨z, hz, h1.2⟩
  next _ _ _ _ _ _ h1 h2 l := H.next _ _ _ _ _ _ h1.1 h2.1 l
  shows a b y z z' l h1 h2 := H.shows c e y a b z z' n h1.2.1 h1.2.2 l h1.1 h2.1

include H in
theorem blk_loc (h : ResP P R) {c e : M} (n : Nx P i₀ c e) : Loc (In P c e) R := by
  refine ⟨fun a μ u b g y h1 h2 k A _ z hz => ?_, fun _ _ _ k h1 h2 => h.mid k h1 h2⟩
  obtain ⟨-, -, v, hv, -⟩ := n
  have ye : y < e := H.next _ _ _ _ _ _ h2.1 hv h2.2.2
  have μy : μ ≤ y := ((h μ y).1 k).1
  obtain ⟨w, w1, w2, w3⟩ := ((h μ y).1 k).2 (Option A) (fun o => o.elim c z) (by
    rintro (_ | a)
    · exact h1.2.1.trans_le μy
    · exact hz a)
  have ec : w none = c := w3 none h1.2.1
  refine ⟨w ∘ some, ⟨fun a b => w1.1 (some a) (some b), fun a b d => ?_, fun a b => w1.2.2 (some a) (some b)⟩,
    fun a => w2 _, fun a ha => w3 (some a) ha⟩
  have q1 := w1.2.1 (some a) (some b) (some d)
  have q2 := w1.1 none (some b)
  rw [ec] at q2
  constructor
  · rintro ⟨p1, p2, p3⟩
    exact ⟨q1.1 p1, q2.1 p2, (w2 (some b)).trans h1.2.2⟩
  · rintro ⟨p1, p2, p3⟩
    exact ⟨q1.2 p1, q2.2 p2, (hz b).trans ye⟩

include H in
theorem top_bk (h : ResP P R) {c e q b : M} {t : Tm M} (n : Nx P i₀ c e) (k : Top (In P c e) R q t b) :
    Bk P z₀ c e q ∧ b < q := by
  obtain ⟨g0, u, x, g, y, h1, h2, h3, h4, h5⟩ := k
  have bq := H.low _ _ _ h1.1
  have qg : q < g := (re_ge (blk_rule H n) t q x h2).trans_lt h3
  have gy := H.up _ _ _ h4.1
  have uy : u < y := (H.next _ _ _ _ _ _ h1.1 h4.1 qg).trans_le gy
  have pq := H.pw _ _ _ h1.1
  refine ⟨⟨h1.2.1, h1.2.2, pq, fun m hm => ?_⟩, bq⟩
  obtain ⟨f, f1, f2, f3⟩ := copy_on h h5 (G := {m, z₀, q}) (by simp) (by
    rintro x (rfl | rfl | rfl)
    · exact hm.trans (qg.trans_le gy)
    · exact ((H.bot m).trans_lt hm).trans (qg.trans_le gy)
    · exact qg.trans_le gy)
  have e1 : f m = m := f3 m (by simp) hm
  have e2 : f z₀ = z₀ := f3 z₀ (by simp) ((H.bot m).trans_lt hm)
  refine ⟨f q, ?_, ?_, f2 q (by simp)⟩
  · have := (f1.2.1 z₀ (by simp) q (by simp) q (by simp)).1 pq
    rwa [e2] at this
  · have := (f1.1 m (by simp) q (by simp)).1 hm
    rwa [e1] at this

/-! ### Labels -/

include H in
theorem ks_of {c e a : M} {t : Tm M} (n : Nx P i₀ c e) : ∀ (s : T true), Rp P R z₀ i₀ B s c e t a → Ks P z₀ i₀ e a
  | .zero, k => .inl k
  | .th0 _ _, k => .inr (H.B2 _ _ _ _ n k.2.choose_spec.1 k.1)
  | .th1 _ _, k => .inr k.2.1

include H in
theorem shown {c e a : M} (n : Nx P i₀ c e) (k : Ks P z₀ i₀ e a) : ∃ v, P a e v ∧ e ≤ v := by
  rcases k with rfl | ⟨-, -, v, h1, h2⟩
  · exact ⟨e, dm_pw H n.2.1, le_rfl⟩
  · exact ⟨v, h1, h2.le⟩

include H in
/-- Codes that stand for the labels in a sum. -/
theorem par_ks {c e : M} (n : Nx P i₀ c e) : ∀ (E : T false) (t : Tm M) (a : M), Rp P R z₀ i₀ B E c e t a →
    ∀ x, Par x t → Ks P z₀ i₀ e x
  | .nil, t, _, k, x, hx => by rw [show t = .nil from k] at hx; exact hx.elim
  | .cons E s K, t, _, k, x, hx => by
    obtain ⟨E', b, K', rfl, k1, k2, k3⟩ := k
    rcases hx with hx | rfl | hx
    · exact par_ks n E E' _ k1 x hx
    · exact ks_of H n s k2
    · exact par_ks n K K' _ k3 x hx

theorem cm_code {c e κ : M} (d : T true) : ∀ (E : T false) (t : Tm M) (a : M), Rp P R z₀ i₀ B E c e t a → Good κ t →
    Cm d E → ∃ a < κ, Rp P R z₀ i₀ B d c e .nil a
  | .nil, _, _, _, _, hd => hd.elim
  | .cons E s K, t, _, k, g, hd => by
    obtain ⟨E', b, K', rfl, k1, k2, k3⟩ := k
    rcases hd with hd | rfl | hd
    · exact cm_code d E E' _ k1 g.1 hd
    · exact ⟨b, g.2.1, k2⟩
    · exact cm_code d K K' _ k3 g.2.2 hd

theorem dp_cases {k : T true} : ∀ {b} (t : T b), Dp k t → ∃ E s, k = .th0 E s
  | _, .nil, h => h.elim
  | _, .zero, h => h.elim
  | _, .th0 E s, h => ⟨E, s, h⟩
  | _, .cons E s K, h => by
    rcases h with h | h | h
    exacts [dp_cases E h, dp_cases s h, dp_cases K h]
  | _, .th1 E s, h => by
    rcases h with h | h
    exacts [dp_cases E h, dp_cases s h]

theorem dp_cm {k d : T true} (hk : Dp k d) : ∀ {b} (t : T b), Cm d t → Dp k t
  | _, .nil, h => h.elim
  | _, .zero, h => h.elim
  | _, .th0 _ _, h => h.elim
  | _, .th1 _ _, h => h.elim
  | _, .cons E s K, h => by
    rcases h with h | rfl | h
    exacts [.inl (dp_cm hk E h), .inr (.inl hk), .inr (.inr (dp_cm hk K h))]

include H in
theorem deep {c e : M} (k : T true) : ∀ {b} (t : T b) (t' : Tm M) (a : M), Rp P R z₀ i₀ B t c e t' a → Dp k t →
    ∃ p < c, Vl P R z₀ i₀ B k p
  | _, .nil, _, _, _, h => h.elim
  | _, .zero, _, _, _, h => h.elim
  | _, .th0 E s, _, _, ⟨k1, p, k2, k3⟩, h => by
    rw [show k = .th0 E s from h]
    exact ⟨p, (H.B1 _ _ k2).trans_lt k1, k3⟩
  | _, .cons E s K, _, _, ⟨E', b, K', _, k1, k2, k3⟩, h => by
    rcases h with h | h | h
    exacts [deep k E _ _ k1 h, deep k s _ _ k2 h, deep k K _ _ k3 h]
  | _, .th1 E s, _, _, ⟨_, _, _, _, E', b, k1, k2, _⟩, h => by
    rcases h with h | h
    exacts [deep k E _ _ k1 h, deep k s _ _ k2 h]

include H in
/-- A label below that of `a'`, where `a'` shows the point `p'`, has a code below `p'`. -/
theorem recode {c e a a' p' : M} (n : Nx P i₀ c e) (hp : Bk P z₀ c e p') (hs : Sh P e a' p') (s : T true)
    (k : Rp P R z₀ i₀ B s c e .nil a) (l : lt' P z₀ i₀ e a a') : ∃ a₂ < p', Rp P R z₀ i₀ B s c e .nil a₂ := by
  cases s with
  | zero => exact ⟨z₀, (H.bot c).trans_lt hp.1, rfl⟩
  | th0 E s => exact ⟨a, k.1.trans hp.1, k⟩
  | th1 E s =>
    obtain ⟨-, -, p, ⟨v, v1, v2, -⟩, q⟩ := k
    obtain ⟨-, -, w, w', w1, w2, w3⟩ := l
    obtain ⟨v', v1', v2', -⟩ := hs
    obtain ⟨E', b, q1, q2, q3, cp, pe, pp⟩ := q
    have pp' : p < p' := by
      by_contra hn
      rw [H.fn _ _ _ _ w1 v1, H.fn _ _ _ _ w2 v1'] at w3
      rcases (not_lt.1 hn).eq_or_lt with rfl | hn
      · exact w3.ne (H.fn _ _ _ _ v2 v2')
      · exact absurd (H.lt _ _ _ _ _ _ n hp.2.2.1 pp hp.1.le hn pe v2' v2) w3.not_gt
    obtain ⟨a₂, h1, h2, h3⟩ := H.code1 c e p p' n pp cp pp' hp
    exact ⟨a₂, h1, h1.trans hp.2.1, h2, p, h3, E', b, q1, q2, q3, cp, pe, pp⟩

include H in
/-- A code below the point that `a'` shows has a smaller label. -/
theorem lt_of_small {c e a a' p' : M} (n : Nx P i₀ c e) (hp : Bk P z₀ c e p') (hs : Sh P e a' p') (hk : Kd P z₀ i₀ e a')
    (k : Ks P z₀ i₀ e a) (l : a < p') : lt' P z₀ i₀ e a a' := by
  obtain ⟨v, v1, -⟩ := shown H n k
  obtain ⟨v', v1', v2', -⟩ := hs
  exact ⟨k, .inr hk, v, v', v1, v1', H.small _ _ _ _ _ _ n k hp.2.2.1 hp.1 hp.2.1 l v1 v2'⟩

/-! ### Copying what stands for a term -/

include H in
theorem copy_re {c e : M} (n : Nx P i₀ c e) : ∀ (t : Tm M) (m z : M), Re (In P c e) R m t z → ∃ F : Set M, F.Finite ∧
    m ∈ F ∧ z ∈ F ∧ (∀ x ∈ F, x ≤ z) ∧ ∀ (G : Set M) f, F ⊆ G → c ∈ G → e ∈ G → On P R G f →
      Re (In P (f c) (f e)) R (f m) (map f t) (f z)
  | .nil, m, z, h => by
    obtain rfl : z = m := h
    exact ⟨{z}, by simp, by simp, by simp, by simp, fun _ _ _ _ _ _ => rfl⟩
  | .cons s a l, m, z, h => by
    obtain ⟨μ, u, x, g, y, h1, h2, h3, h4, h5, h6, h7⟩ := h
    obtain ⟨F, f1, f2, f3, f4, f5⟩ := copy_re n s μ x h3
    obtain ⟨F', f1', f2', f3', f4', f5'⟩ := copy_re n l y z h7
    have yz : y ≤ z := re_ge (blk_rule H n) l y z h7
    have gz : g ≤ z := (H.up _ _ _ h5.1).trans yz
    have μg : μ < g := (re_ge (blk_rule H n) s μ x h3).trans_lt h4
    have ug : u < g := H.next _ _ _ _ _ _ h2.1 h5.1 μg
    refine ⟨F ∪ F' ∪ {m, a, u, g}, by simp [f1, f1'], by simp, by simp [f3'], ?_, fun G f hG hc he k => ?_⟩
    · rintro w ((hw | hw) | rfl | rfl | rfl | rfl)
      · exact (f4 w hw).trans (h4.le.trans gz)
      · exact f4' w hw
      · exact h1.le.trans (μg.le.trans gz)
      · exact (H.low _ _ _ h2.1).le.trans (μg.le.trans gz)
      · exact ug.le.trans gz
      · exact gz
    · have gF : F ⊆ G := fun w hw => hG (.inl (.inl hw))
      have gF' : F' ⊆ G := fun w hw => hG (.inl (.inr hw))
      have g1 : m ∈ G := hG (by simp)
      have g2 : a ∈ G := hG (by simp)
      have g3 : u ∈ G := hG (by simp)
      have g4 : g ∈ G := hG (by simp)
      have gμ := gF f2
      have gx := gF f3
      have gy := gF' f2'
      have pin : ∀ {y' z'}, y' ∈ G → z' ∈ G → In P c e a y' z' → In P (f c) (f e) (f a) (f y') (f z') := fun hy hz q =>
        ⟨(k.2.1 _ g2 _ hy _ hz).1 q.1, (k.1 _ hc _ hy).1 q.2.1, (k.1 _ hy _ he).1 q.2.2⟩
      exact ⟨f μ, f u, f x, f g, f y, (k.1 _ g1 _ gμ).1 h1, pin gμ g3 h2, f5 G f gF hc he k, (k.1 _ gx _ g4).1 h4,
        pin g4 gy h5, (k.2.2 _ gμ _ gy).1 h6, f5' G f gF' hc he k⟩

omit [LinearOrder M] in
theorem par_fin : ∀ (t : Tm M), {x | Par x t}.Finite
  | .nil => by simp [Par]
  | .cons e a l => by
    have : {x | Par x (Tm.cons e a l)} = {x | Par x e} ∪ {a} ∪ {x | Par x l} := by
      ext x; simp [Par, or_assoc, or_left_comm]
    rw [this]
    exact ((par_fin e).union (by simp)).union (par_fin l)

include H in
theorem copy_top {c e q b : M} {t : Tm M} (n : Nx P i₀ c e) (k : Top (In P c e) R q t b) : ∃ F : Set M, F.Finite ∧
    q ∈ F ∧ (∀ x ∈ F, x < e) ∧ ∀ (G : Set M) f, F ⊆ G → c ∈ G → e ∈ G → On P R G f →
      Top (In P (f c) (f e)) R (f q) (map f t) (f b) := by
  obtain ⟨g0, u, x, g, y, h1, h2, h3, h4, h5⟩ := k
  obtain ⟨F, f1, f2, f3, f4, f5⟩ := copy_re H n t q x h2
  have qg : q < g := (re_ge (blk_rule H n) t q x h2).trans_lt h3
  have ug : u < g := H.next _ _ _ _ _ _ h1.1 h4.1 qg
  have ye : y < e := by obtain ⟨-, -, v, hv, -⟩ := n; exact H.next _ _ _ _ _ _ h4.1 hv h4.2.2
  refine ⟨F ∪ {x | Par x t} ∪ {b, u, g, y}, by simp [f1, par_fin], by simp [f2], ?_, fun G f hG hc he k => ?_⟩
  · rintro w ((hw | hw) | rfl | rfl | rfl | rfl)
    · exact (f4 w hw).trans_lt (h3.trans h4.2.2)
    · exact (good_iff.1 g0 w hw).trans h1.2.2
    · exact (H.low _ _ _ h1.1).trans h1.2.2
    · exact ug.trans h4.2.2
    · exact h4.2.2
    · exact ye
  · have gF : F ⊆ G := fun w hw => hG (.inl (.inl hw))
    have g2 : b ∈ G := hG (by simp)
    have g3 : u ∈ G := hG (by simp)
    have g4 : g ∈ G := hG (by simp)
    have gy : y ∈ G := hG (by simp)
    have gq := gF f2
    have gx := gF f3
    have pin : ∀ {y' z'}, y' ∈ G → z' ∈ G → In P c e b y' z' → In P (f c) (f e) (f b) (f y') (f z') := fun hy hz q =>
      ⟨(k.2.1 _ g2 _ hy _ hz).1 q.1, (k.1 _ hc _ hy).1 q.2.1, (k.1 _ hy _ he).1 q.2.2⟩
    exact ⟨good_map (fun x hx l => (k.1 _ (hG (.inl (.inr hx))) _ gq).1 l) g0, f u, f x, f g, f y, pin gq g3 h1,
      f5 G f gF hc he k, (k.1 _ gx _ g4).1 h3, pin g4 gy h4, (k.2.2 _ gq _ gy).1 h5⟩

include H in
theorem copy_rp {c e : M} (n : Nx P i₀ c e) : ∀ {b} (t : T b) (t' : Tm M) (a : M), Rp P R z₀ i₀ B t c e t' a →
    ∀ V, e < V → (∀ x, (b = true ∧ x = a) ∨ (b = false ∧ Par x t') → ∀ v, P x e v → v ≤ V) →
    ∃ F : Set M, F.Finite ∧ (∀ x ∈ F, x ≤ V) ∧ ∀ (G : Set M) f, F ⊆ G → {z₀, i₀, c, e} ⊆ G → On P R G f →
      (∀ x ∈ G, x < c → f x = x) → i₀ < c → Rp P R z₀ i₀ B t (f c) (f e) (map f t') (f a)
  | _, .nil, t', a, k, V, _, _ => by
    obtain rfl : t' = .nil := k
    exact ⟨∅, by simp, by simp, fun _ _ _ _ _ _ _ => rfl⟩
  | _, .cons E s K, t', a, k, V, hV, hv => by
    obtain ⟨E', b, K', rfl, k1, k2, k3⟩ := k
    obtain ⟨F, f1, f2, f3⟩ := copy_rp n E E' z₀ k1 V hV fun x hx v h => hv x (.inr ⟨rfl, .inl (hx.resolve_left (by simp)).2⟩) v h
    obtain ⟨F', f1', f2', f3'⟩ := copy_rp n s .nil b k2 V hV fun x hx v h =>
      hv x (.inr ⟨rfl, .inr (.inl (hx.resolve_right (by simp)).2)⟩) v h
    obtain ⟨F'', f1'', f2'', f3''⟩ := copy_rp n K K' z₀ k3 V hV fun x hx v h =>
      hv x (.inr ⟨rfl, .inr (.inr (hx.resolve_left (by simp)).2)⟩) v h
    refine ⟨F ∪ F' ∪ F'', (f1.union f1').union f1'', ?_, fun G f hG hG' g1 g2 g3 => ?_⟩
    · rintro x ((hx | hx) | hx)
      exacts [f2 x hx, f2' x hx, f2'' x hx]
    · have z0 : f z₀ = z₀ := g2 z₀ (hG' (by simp)) ((H.bot _).trans_lt g3)
      have r1 := f3 G f (fun x hx => hG (.inl (.inl hx))) hG' g1 g2 g3
      have r3 := f3'' G f (fun x hx => hG (.inr hx)) hG' g1 g2 g3
      rw [z0] at r1 r3
      exact ⟨map f E', f b, map f K', rfl, r1, f3' G f (fun x hx => hG (.inl (.inr hx))) hG' g1 g2 g3, r3⟩
  | _, .zero, t', a, k, V, hV, hv => by
    obtain rfl : a = z₀ := k
    exact ⟨∅, by simp, by simp, fun G f _ hG' _ g2 g3 => g2 a (hG' (by simp)) ((H.bot _).trans_lt g3)⟩
  | _, .th0 E s, t', a, k, V, hV, hv => by
    have ac : a < c := k.1
    refine ⟨{a}, by simp, by simpa using (ac.trans ((nx_lt H n).trans hV)).le, fun G f hG hG' g1 g2 g3 => ?_⟩
    have ga : a ∈ G := hG (by simp)
    have := g2 a ga ac
    refine ⟨?_, ?_⟩
    · exact (g1.1 _ ga _ (hG' (by simp))).1 ac
    · rw [this]; exact k.2
  | _, .th1 E s, t', a, k, V, hV, hv => by
    obtain ⟨ae, ka, p, ⟨v, v1, v2, v3⟩, E', b, k1, k2, k3, cp, pe, pp⟩ := k
    have vV : v ≤ V := hv a (.inl ⟨rfl, rfl⟩) v v1
    have bp : b < p := by obtain ⟨_, _, _, _, _, h1, _⟩ := k3; exact H.low _ _ _ h1.1
    have sm : ∀ x, Ks P z₀ i₀ e x → x < p → ∀ w, P x e w → w ≤ V := fun x kx xp w hw =>
      (H.small _ _ _ _ _ _ n kx pp cp pe xp hw v2).le.trans vV
    obtain ⟨F, f1, f2, f3⟩ := copy_rp n E E' z₀ k1 V hV fun x hx w h =>
      have hx := (hx.resolve_left (by simp)).2
      sm x (par_ks H n E E' _ k1 x hx) (good_iff.1 k3.1 x hx) w h
    obtain ⟨F', f1', f2', f3'⟩ := copy_rp n s .nil b k2 V hV fun x hx w h => by
      obtain rfl := (hx.resolve_right (by simp)).2
      exact sm x (ks_of H n s k2) bp w h
    obtain ⟨F'', f1'', fq, f2'', f3''⟩ := copy_top H n k3
    refine ⟨F ∪ F' ∪ F'' ∪ {a, v}, ((f1.union f1').union f1'').union (by simp), ?_, fun G f hG hG' g1 g2 g3 => ?_⟩
    · rintro x (((hx | hx) | hx) | rfl | rfl)
      exacts [f2 x hx, f2' x hx, (f2'' x hx).le.trans hV.le, ae.le.trans hV.le, vV]
    · have gz : z₀ ∈ G := hG' (by simp)
      have gi : i₀ ∈ G := hG' (by simp)
      have gc : c ∈ G := hG' (by simp)
      have ge : e ∈ G := hG' (by simp)
      have ga : a ∈ G := hG (by simp)
      have gv : v ∈ G := hG (by simp)
      have gp : p ∈ G := hG (.inl (.inr fq))
      have z0 : f z₀ = z₀ := g2 z₀ gz ((H.bot _).trans_lt g3)
      have i0 : f i₀ = i₀ := g2 i₀ gi g3
      have r1 := f3 G f (fun x hx => hG (.inl (.inl (.inl hx)))) hG' g1 g2 g3
      have r2 := f3' G f (fun x hx => hG (.inl (.inl (.inr hx)))) hG' g1 g2 g3
      have r3 := f3'' G f (fun x hx => hG (.inl (.inr hx))) gc ge g1
      rw [z0] at r1
      have w1 := (g1.2.1 _ ga _ ge _ gv).1 v1
      have w3 := (g1.1 _ ge _ gv).1 v3
      refine ⟨(g1.1 _ ga _ ge).1 ae, ⟨fun hn => ka.1 ?_, fun hn => ka.2.1 ?_, f v, w1, w3⟩, f p,
        ⟨f v, w1, (g1.2.1 _ gp _ ge _ gv).1 v2, w3⟩, map f E', f b, r1, r2, r3, (g1.1 _ gc _ gp).1 cp, (g1.1 _ gp _ ge).1 pe, ?_⟩
      · exact (g1.2.1 _ gz _ ga _ ga).2 (by rw [z0]; exact hn)
      · rw [← i0] at hn
        exact le_antisymm (not_lt.1 fun l => ((g1.1 _ gi _ ga).1 l).ne hn.symm) (not_lt.1 fun l => ((g1.1 _ ga _ gi).1 l).ne hn)
      · have := (g1.2.1 _ gz _ gp _ gp).1 pp
        rwa [z0] at this

include H in
theorem i_lt {c : M} (k : Dm P i₀ c) : i₀ < c := by obtain ⟨c₁, h, -⟩ := k; exact H.low _ _ _ h

include H in
/-- What `c` reaches beyond, some `c' < c` reaches as well. -/
theorem descend0 (h : ResP P R) {c e q y β : M} (n : Nx P i₀ c e) (E : T false) (s : T true)
    (k : Qr P R z₀ (Rp P R z₀ i₀ B E) (Rp P R z₀ i₀ B s) c e q) (hy : P q e y) (hR : R c β) (hβ : y < β) :
    ∃ c' < c, Vl P R z₀ i₀ B (.th0 E s) c' := by
  obtain ⟨E', b, k1, k2, k3, cq, qe, pq⟩ := k
  obtain ⟨⟨c₁, c1, c2⟩, ⟨e₁, e1, e2⟩, vc, vc1, vc2⟩ := id n
  have ce := nx_lt H n
  have ey : e < y := H.gt _ _ _ _ n pq cq.le qe hy
  have bq : b < q := (top_bk H h n k3).2
  have sm : ∀ x, Ks P z₀ i₀ e x → x < q → ∀ w, P x e w → w ≤ y := fun x kx xp w hw =>
    (H.small _ _ _ _ _ _ n kx pq cq qe xp hw hy).le
  obtain ⟨F, f1, f2, f3⟩ := copy_rp H n E E' z₀ k1 y ey fun x hx w h =>
    have hx := (hx.resolve_left (by simp)).2
    sm x (par_ks H n E E' _ k1 x hx) (good_iff.1 k3.1 x hx) w h
  obtain ⟨F', f1', f2', f3'⟩ := copy_rp H n s .nil b k2 y ey fun x hx w h => by
    obtain rfl := (hx.resolve_right (by simp)).2
    exact sm x (ks_of H n s k2) bq w h
  obtain ⟨F'', f1'', fq, f2'', f3''⟩ := copy_top H n k3
  have ic := i_lt H n.1
  obtain ⟨f, g1, g0, g2⟩ := copy_on h hR (G := F ∪ F' ∪ F'' ∪ {z₀, i₀, c, e, c₁, e₁, vc, y})
    (((f1.union f1').union f1'').union (by simp)) (by
      have c1e : c₁ < e := H.next _ _ _ _ _ _ c1 e1 ce
      rintro x (((hx | hx) | hx) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact (f2 x hx).trans_lt hβ
      · exact (f2' x hx).trans_lt hβ
      · exact (f2'' x hx).trans (ey.trans hβ)
      · exact (H.bot c).trans_lt (ce.trans (ey.trans hβ))
      · exact ic.trans (ce.trans (ey.trans hβ))
      · exact ce.trans (ey.trans hβ)
      · exact ey.trans hβ
      · exact c1e.trans (ey.trans hβ)
      · exact (H.mark _ _ _ _ _ n pq cq.le qe hy e1).trans_lt hβ
      · exact (H.lt _ _ _ _ _ _ n (dm_pw H n.1) pq le_rfl cq qe vc1 hy).trans hβ
      · exact hβ)
  set G := F ∪ F' ∪ F'' ∪ {z₀, i₀, c, e, c₁, e₁, vc, y} with hG
  have gz : z₀ ∈ G := by simp [hG]
  have gi : i₀ ∈ G := by simp [hG]
  have gc : c ∈ G := by simp [hG]
  have ge : e ∈ G := by simp [hG]
  have gc1 : c₁ ∈ G := by simp [hG]
  have ge1 : e₁ ∈ G := by simp [hG]
  have gvc : vc ∈ G := by simp [hG]
  have gy : y ∈ G := by simp [hG]
  have gq : q ∈ G := by simp [hG, fq]
  have sub : ({z₀, i₀, c, e} : Set M) ⊆ G := by
    rintro x (rfl | rfl | rfl | rfl) <;> assumption
  have z0 : f z₀ = z₀ := g2 z₀ gz ((H.bot _).trans_lt ic)
  have i0 : f i₀ = i₀ := g2 i₀ gi ic
  have r1 := f3 G f (fun x hx => .inl (.inl (.inl hx))) sub g1 g2 ic
  have r2 := f3' G f (fun x hx => .inl (.inl (.inr hx))) sub g1 g2 ic
  have r3 := f3'' G f (fun x hx => .inl (.inr hx)) gc ge g1
  rw [z0] at r1
  have m1 := (g1.2.1 _ gi _ gc _ gc1).1 c1
  have m2 := (g1.2.1 _ gi _ ge _ ge1).1 e1
  rw [i0] at m1 m2
  have pq' := (g1.2.1 _ gz _ gq _ gq).1 pq
  rw [z0] at pq'
  exact ⟨f c, g0 c gc, f e, f q, f y, ⟨⟨f c₁, m1, (g1.1 _ gc _ gc1).1 c2⟩, ⟨f e₁, m2, (g1.1 _ ge _ ge1).1 e2⟩, f vc,
    (g1.2.1 _ gc _ ge _ gvc).1 vc1, (g1.1 _ ge _ gvc).1 vc2⟩, ⟨map f E', f b, r1, r2, r3, (g1.1 _ gc _ gq).1 cq,
    (g1.1 _ gq _ ge).1 qe, pq'⟩, (g1.2.1 _ gq _ ge _ gy).1 hy, (g1.2.2 _ gc _ gy).1 (h.mid hR (ce.le.trans ey.le) hβ.le)⟩

include H in
theorem dl_of (h : ResP P R) {c e y : M} (n : Nx P i₀ c e) (hR : R c y) (hy : e < y) : DL P i₀ c := by
  intro m hm
  obtain ⟨⟨c₁, c1, c2⟩, ⟨e₁, e1, e2⟩, -⟩ := id n
  have ce := nx_lt H n
  have c1e : c₁ < e := H.next _ _ _ _ _ _ c1 e1 ce
  have ic := i_lt H n.1
  obtain ⟨f, g1, g0, g2⟩ := copy_on h hR (G := {m, i₀, c, c₁}) (by simp) (by
    rintro x (rfl | rfl | rfl | rfl)
    · exact hm.trans (ce.trans hy)
    · exact ic.trans (ce.trans hy)
    · exact ce.trans hy
    · exact c1e.trans hy)
  have e3 : f m = m := g2 m (by simp) hm
  have e4 : f i₀ = i₀ := g2 i₀ (by simp) ic
  have a1 := (g1.2.1 i₀ (by simp) c (by simp) c₁ (by simp)).1 c1
  have a2 := (g1.1 m (by simp) c (by simp)).1 hm
  rw [e4] at a1
  rw [e3] at a2
  exact ⟨f c, a2, g0 c (by simp), f c₁, a1, (g1.1 c (by simp) c₁ (by simp)).1 c2⟩


/-! ### Smaller terms -/

section mot
variable (P : M → M → M → Prop) (R : M → M → Prop) (z₀ i₀ : M) (B : M → M → Prop)

def LowS (s t : T false) : Prop := ∀ c e κ t', Nx P i₀ c e → DL P i₀ c → Bk P z₀ c e κ → Rp P R z₀ i₀ B t c e t' z₀ →
  Good κ t' → Av P R z₀ i₀ B c s → (∀ d, Cm d s → ∃ a < κ, Rp P R z₀ i₀ B d c e .nil a) →
  ∃ s', Rp P R z₀ i₀ B s c e s' z₀ ∧ Good κ s' ∧ Lt (lt' P z₀ i₀ e) s' t'

def Low1 (s t : T true) : Prop := ∀ c e κ a', Nx P i₀ c e → DL P i₀ c → Bk P z₀ c e κ → Rp P R z₀ i₀ B t c e .nil a' →
  a' < κ → Av P R z₀ i₀ B c s → ∃ a < κ, Rp P R z₀ i₀ B s c e .nil a ∧ lt' P z₀ i₀ e a a'

def Low2 (s t : T true) : Prop := ∀ p', Vl P R z₀ i₀ B t p' → s = .zero ∨ ∃ p < p', Vl P R z₀ i₀ B s p

def Low : ∀ {b}, T b → T b → Prop
  | false, s, t => LowS P R z₀ i₀ B s t
  | true, s, t => Low1 P R z₀ i₀ B s t ∧ Low2 P R z₀ i₀ B s t
end mot

include H in
theorem zero_lt' {c e b : M} (n : Nx P i₀ c e) (k : Kd P z₀ i₀ e b) : lt' P z₀ i₀ e z₀ b := by
  obtain ⟨v, h1, h2⟩ := id k.2.2
  exact ⟨.inl rfl, .inr k, e, v, dm_pw H n.2.1, h1, h2⟩

include H in
theorem low1_of {s : T true} {E' : T false} {s' : T true} (h2 : Low2 P R z₀ i₀ B s (.th0 E' s')) :
    Low1 P R z₀ i₀ B s (.th0 E' s') := by
  rintro c e κ a' n - bk ⟨ac, p', hB, hV⟩ - -
  rcases h2 p' hV with rfl | ⟨p, pp, hp⟩
  · exact ⟨z₀, (H.bot c).trans_lt bk.1, rfl, zero_lt' H n (H.B2 _ _ _ _ n hB ac)⟩
  · cases s with
    | zero => exact hp.elim
    | th1 E s => exact hp.elim
    | th0 E s =>
      have d1 : Dm P i₀ p := by obtain ⟨_, _, _, k, -⟩ := (show Vr _ _ _ _ _ _ _ from hp); exact k.1
      have d2 : Dm P i₀ p' := by obtain ⟨_, _, _, k, -⟩ := hV; exact k.1
      obtain ⟨a, a1, a2⟩ := H.code0 p p' c d1 d2 n.1 pp ((H.B1 _ _ hB).trans_lt ac)
      exact ⟨a, a1.trans bk.1, ⟨a1, p, a2, hp⟩, H.B3 _ _ _ _ _ _ n a2 hB a1 ac pp⟩

theorem hd_cm {c : T false} {d : T true} : ∀ (t : T false), THd c d t → (∀ x, Cm x c → Cm x t) ∧ Cm d t ∧
    ∀ k, Dp k c ∨ Dp k d → Dp k t
  | .nil, h => h.elim
  | .cons E s K, h => by
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨fun x hx => .inl hx, .inr (.inl rfl), fun k hk => hk.imp id .inl⟩
    · obtain ⟨h1, h2, h3⟩ := hd_cm K h
      exact ⟨fun x hx => .inr (.inr (h1 x hx)), .inr (.inr h2), fun k hk => .inr (.inr (h3 k hk))⟩

theorem build {c e κ b : M} {E' : Tm M} : ∀ (t : T false), (∀ c₁ d₁, THd c₁ d₁ t → ∃ c' d', Rp P R z₀ i₀ B c₁ c e c' z₀ ∧
      Good κ c' ∧ Rp P R z₀ i₀ B d₁ c e .nil d' ∧ d' < κ ∧ (¬ (c' = E' ∧ lt' P z₀ i₀ e d' b) → Lt (lt' P z₀ i₀ e) c' E')) →
    ∃ s', Rp P R z₀ i₀ B t c e s' z₀ ∧ Good κ s' ∧
      ∀ c' d', Hd c' d' s' → ¬ (c' = E' ∧ lt' P z₀ i₀ e d' b) → Lt (lt' P z₀ i₀ e) c' E'
  | .nil, _ => ⟨.nil, rfl, trivial, fun _ _ h => h.elim⟩
  | .cons E s K, h => by
    obtain ⟨c', d', h1, h2, h3, h4, h5⟩ := h E s (.inl ⟨rfl, rfl⟩)
    obtain ⟨s', k1, k2, k3⟩ := build K fun c₁ d₁ hd => h c₁ d₁ (.inr hd)
    refine ⟨.cons c' d' s', ⟨c', d', s', rfl, h1, h3, k1⟩, ⟨h2, h4, k2⟩, fun x y hd => ?_⟩
    rcases hd with ⟨rfl, rfl⟩ | hd
    exacts [h5, k3 x y hd]

include H in
/-- The point `p < p'` gives a code for `th1 E s` with a smaller label. -/
theorem mk1 (h : ResP P R) {c e κ a' p p' b : M} {t : Tm M} {E : T false} {s : T true} (n : Nx P i₀ c e)
    (bk : Bk P z₀ c e κ) (hs : Sh P e a' p') (ka : Kd P z₀ i₀ e a') (hp : Bk P z₀ c e p') (pκ : p' < κ) (pp : p < p')
    (k1 : Rp P R z₀ i₀ B E c e t z₀) (k2 : Rp P R z₀ i₀ B s c e .nil b) (k3 : Top (In P c e) R p t b) :
    ∃ a < κ, Rp P R z₀ i₀ B (.th1 E s) c e .nil a ∧ lt' P z₀ i₀ e a a' := by
  have bp := (top_bk H h n k3).1
  obtain ⟨a, a1, a2, a3⟩ := H.code1 c e p κ n bp.2.2.1 bp.1 (pp.trans pκ) bk
  refine ⟨a, a1, ⟨a1.trans bk.2.1, a2, p, a3, t, b, k1, k2, k3, bp.1, bp.2.1, bp.2.2.1⟩, .inr a2, .inr ka, ?_⟩
  obtain ⟨v, v1, v2, -⟩ := a3
  obtain ⟨v', v1', v2', -⟩ := hs
  exact ⟨v, v', v1, v1', H.lt _ _ _ _ _ _ n bp.2.2.1 hp.2.2.1 bp.1.le pp hp.2.1 v2 v2'⟩

include H in
theorem low (h : ResP P R) (lots : ∀ c e, Nx P i₀ c e → ∀ m < e, ∃ κ > m, Bk P z₀ c e κ) :
    ∀ {b} {s t : T b}, TLt s t → Low P R z₀ i₀ B s t := by
  intro b s t l
  induction l with
  | nil_cons E s K =>
    rintro c e κ t' n - bk ⟨E', b, K', rfl, -⟩ - - -
    exact ⟨.nil, rfl, trivial, .nil_cons _ _ _⟩
  | tail E s _ ih =>
    rintro c e κ t' n dl bk ⟨E', b, K', rfl, k1, k2, k3⟩ g av co
    obtain ⟨s', h1, h2, h3⟩ := ih c e κ K' n dl bk k3 g.2.2 (fun k hk => av k (.inr (.inr hk))) fun d hd => co d (.inr (.inr hd))
    exact ⟨.cons E' b s', ⟨E', b, s', rfl, k1, k2, h1⟩, ⟨g.1, g.2.1, h2⟩, .tail _ _ h3⟩
  | @head t E s K f _ j2 _ i1 i3 =>
    rintro c e κ t' n dl bk ⟨E', b, K', rfl, k1, k2, k3⟩ g av co
    obtain ⟨s', h1, h2, h3⟩ := build (P := P) (R := R) (z₀ := z₀) (i₀ := i₀) (B := B) (c := c) (e := e) (κ := κ) (b := b)
        (E' := E') t (by
      intro c₁ d₁ hd
      obtain ⟨m1, m2, m3⟩ := hd_cm t hd
      cases e0 : f c₁ d₁ with
      | true =>
        obtain ⟨c', r1, r2, r3⟩ := i1 c₁ d₁ hd e0 c e κ E' n dl bk k1 g.1 (fun k hk => av k (m3 k (.inl hk)))
          fun d hd => co d (m1 d hd)
        obtain ⟨d', q1, q2⟩ := co d₁ m2
        exact ⟨c', d', r1, r2, q2, q1, fun _ => r3⟩
      | false =>
        obtain rfl := j2 c₁ d₁ hd e0
        obtain ⟨d', q1, q2, q3⟩ := (i3 c₁ d₁ hd e0).1 c e κ b n dl bk k2 g.2.1 fun k hk => av k (m3 k (.inr hk))
        exact ⟨E', d', k1, g.1, q2, q1, fun hn => absurd ⟨rfl, q3⟩ hn⟩)
    exact ⟨s', h1, h2, .head _ h3⟩
  | zero0 E s => exact ⟨low1_of H fun _ _ => .inl rfl, fun _ _ => .inl rfl⟩
  | zero1 E s =>
    refine ⟨?_, fun _ k => k.elim⟩
    rintro c e κ a' n - bk k - -
    exact ⟨z₀, (H.bot c).trans_lt bk.1, rfl, zero_lt' H n k.2.1⟩
  | lev E s E' s' =>
    refine ⟨?_, fun _ k => k.elim⟩
    rintro c e κ a' n dl bk ⟨-, ka, p', hs, _, _, _, _, _, cp, pe, pp⟩ - av
    obtain ⟨p, pc, hp⟩ := av _ (show Dp (.th0 E s) (.th0 E s) from rfl)
    obtain ⟨p₂, h1, h2, h3⟩ := dl p pc
    have d1 : Dm P i₀ p := by obtain ⟨_, _, _, k, -⟩ := (show Vr _ _ _ _ _ _ _ from hp); exact k.1
    obtain ⟨a, a1, a2⟩ := H.code0 p p₂ c d1 h3 n.1 h1 h2
    exact ⟨a, a1.trans bk.1, ⟨a1, p, a2, hp⟩, H.B4 _ _ _ _ _ _ n a2 a1 ka hs pp cp pe⟩
  | @fst1 E s E' s' _ _ _ i1 i2 i3 =>
    refine ⟨?_, fun _ k => k.elim⟩
    rintro c e κ a' n dl bk k0 aκ av
    obtain ⟨-, ka, p', hs, t', b', k1, k2, k3, cp, pe, pp⟩ := id k0
    obtain ⟨bk', bp'⟩ := top_bk H h n k3
    have pκ : p' < κ := (H.le _ _ _ _ n ka hs pp cp pe).trans_lt aκ
    have comp : ∀ d, (∀ k, Dp k d → Dp k (.th1 E s)) → Low1 P R z₀ i₀ B d (.th1 E' s') →
        ∃ a < p', Rp P R z₀ i₀ B d c e .nil a := fun d hd hl => by
      obtain ⟨a, -, a2, a3⟩ := hl c e κ a' n dl bk k0 aκ fun k hk => av k (hd k hk)
      exact recode H n bk' hs d a2 a3
    obtain ⟨t, h1, h2, h3⟩ := i1 c e p' t' n dl bk' k1 k3.1 (fun k hk => av k (.inl hk)) fun d hd =>
      comp d (fun k hk => .inl (dp_cm hk E hd)) (i2 d hd).1
    obtain ⟨b, b1, b2⟩ := comp s (fun k hk => .inr hk) i3.1
    obtain ⟨p, p1, p2⟩ := top_lower (blk_rule H n) (blk_loc H h n) k3 (.inl h3) h2 b1
    exact mk1 H h n bk hs ka bk' pκ p1 h1 b2 p2
  | @snd1 E s s' _ i1 =>
    refine ⟨?_, fun _ k => k.elim⟩
    rintro c e κ a' n dl bk k0 aκ av
    obtain ⟨-, ka, p', hs, t', b', k1, k2, k3, cp, pe, pp⟩ := id k0
    obtain ⟨bk', bp'⟩ := top_bk H h n k3
    have pκ : p' < κ := (H.le _ _ _ _ n ka hs pp cp pe).trans_lt aκ
    obtain ⟨b, b1, b2, b3⟩ := i1.1 c e p' b' n dl bk' k2 bp' fun k hk => av k (.inr hk)
    obtain ⟨p, p1, p2⟩ := top_lower (blk_rule H n) (blk_loc H h n) k3 (.inr ⟨rfl, b3⟩) k3.1 b1
    exact mk1 H h n bk hs ka bk' pκ p1 k1 b2 p2
  | @par1 t E s hc =>
    refine ⟨?_, fun _ k => k.elim⟩
    rintro c e κ a' n dl bk ⟨-, ka, p', hs, t', b', k1, k2, k3, cp, pe, pp⟩ aκ av
    obtain ⟨bk', bp'⟩ := top_bk H h n k3
    have pκ : p' < κ := (H.le _ _ _ _ n ka hs pp cp pe).trans_lt aκ
    obtain ⟨a, a1, a2⟩ : ∃ a < p', Rp P R z₀ i₀ B t c e .nil a := by
      rcases hc with hc | rfl
      · exact cm_code t E t' _ k1 k3.1 hc
      · exact ⟨b', bp', k2⟩
    exact ⟨a, a1.trans pκ, a2, lt_of_small H n bk' hs ka (ks_of H n t a2) a1⟩
  | @par1' t d E s hc _ ih =>
    refine ⟨?_, fun _ k => k.elim⟩
    rintro c e κ a' n dl bk ⟨-, ka, p', hs, t', b', k1, k2, k3, cp, pe, pp⟩ aκ av
    obtain ⟨bk', bp'⟩ := top_bk H h n k3
    have pκ : p' < κ := (H.le _ _ _ _ n ka hs pp cp pe).trans_lt aκ
    obtain ⟨a₁, a1, a2⟩ : ∃ a < p', Rp P R z₀ i₀ B d c e .nil a := by
      rcases hc with hc | rfl
      · exact cm_code d E t' _ k1 k3.1 hc
      · exact ⟨b', bp', k2⟩
    obtain ⟨a, q1, q2, -⟩ := ih.1 c e p' a₁ n dl bk' a2 a1 av
    exact ⟨a, q1.trans pκ, q2, lt_of_small H n bk' hs ka (ks_of H n t q2) q1⟩
  | @th E s E' s' _ _ i1 i2 =>
    have key : Low2 P R z₀ i₀ B (.th0 E s) (.th0 E' s') := by
      intro p' hV
      obtain ⟨e, q', y', n, hQ, hy, hR⟩ := id hV
      obtain ⟨t', b', k1, k2, k3, cp, pe, pp⟩ := id hQ
      have dl := dl_of H h n hR (H.gt _ _ _ _ n pp cp.le pe hy)
      obtain ⟨κ, κ1, bk⟩ := lots p' e n q' pe
      obtain ⟨a', a1, a2, a3⟩ := H.code1 p' e q' κ n pp cp κ1 bk
      obtain ⟨a, b1, ⟨-, -, q, ⟨v, v1, v2, -⟩, hq⟩, -, -, w, w', w1, w2, w3⟩ := i1.1 p' e κ a' n dl bk
        ⟨a1.trans bk.2.1, a2, q', a3, hQ⟩ a1 fun k hk => by
          rcases (i2 k hk).2 p' hV with rfl | r
          · obtain ⟨_, _, r⟩ := dp_cases _ hk
            exact absurd r nofun
          · exact r
      obtain ⟨v', v1', v2', -⟩ := a3
      refine .inr (descend0 H h n E s hq v2 hR ?_)
      rwa [H.fn _ _ _ _ v1 w1, H.fn _ _ _ _ hy v2', H.fn _ _ _ _ v1' w2]
    exact ⟨low1_of H key, key⟩
  | @par0 t E s hc =>
    have key : Low2 P R z₀ i₀ B t (.th0 E s) := by
      rintro p' ⟨e, q', y', n, ⟨t', b', k1, k2, -⟩, -⟩
      rcases hc with hc | hc
      exacts [.inr (deep H t E _ _ k1 hc), .inr (deep H t s _ _ k2 hc)]
    exact ⟨low1_of H key, key⟩
  | @par0' t k E s hc _ ih =>
    have key : Low2 P R z₀ i₀ B t (.th0 E s) := by
      rintro p' ⟨e, q', y', n, ⟨t', b', k1, k2, -⟩, -⟩
      obtain ⟨p, p1, p2⟩ : ∃ p < p', Vl P R z₀ i₀ B k p := by
        rcases hc with hc | hc
        exacts [deep H k E _ _ k1 hc, deep H k s _ _ k2 hc]
      exact (ih.2 p p2).imp id fun ⟨p₂, h1, h2⟩ => ⟨p₂, h1.trans p1, h2⟩
    exact ⟨low1_of H key, key⟩

/-! ### All terms have values -/

include H in
/-- **Two nested collapses.** If the blocks are long, each `α ≤₁ ∞` of `D` has all terms `th0 E s` as points of `D` below
it, strictly increasing. -/
theorem two [WellFoundedLT M] (h : ResP P R) (nxt : ∀ c, Dm P i₀ c → ∃ e, Nx P i₀ c e)
    (long : ∀ c e, Nx P i₀ c e → ∀ m < e, ∃ κ > m, Bk P z₀ c e κ ∧ ∀ β, κ ≤ β → β < e → R κ β)
    {α : M} (hα : ∀ β, α ≤ β → R α β) (hD : Dm P i₀ α) :
    ∃ v : T false → T true → M, (∀ E s, v E s < α ∧ Dm P i₀ (v E s)) ∧
      ∀ E s E' s', TLt (.th0 E s) (.th0 E' s') → v E s < v E' s' := by
  classical
  obtain ⟨e, n⟩ := nxt α hD
  have αe := nx_lt H n
  obtain ⟨e', n'⟩ := nxt e n.2.1
  have H1 := blk_rule H n
  obtain ⟨-, -, ve, hve, -⟩ := id n
  have dl : DL P i₀ α := dl_of H h n (hα e' (αe.trans (nx_lt H n')).le) (nx_lt H n')
  -- in the block all sums over smaller codes are represented
  have ex : ∀ (t : Tm M), Good e t → ∀ m, α ≤ m → m < e → ∃ z < e, Re (In P α e) R m t z := by
    intro t
    induction t with
    | nil => exact fun _ m _ hm => ⟨m, hm, rfl⟩
    | cons s a l ih1 ih2 =>
      intro g m hm he
      obtain ⟨μ, μ1, μ2, μ3⟩ := long α e n (max m a) (max_lt he g.2.1)
      obtain ⟨u, hu⟩ := H.total _ a _ _ μ2.2.2.1 ((le_max_right _ _).trans_lt μ1)
      obtain ⟨x, x1, x2⟩ := ih1 g.1 μ μ2.1.le μ2.2.1
      have μx := re_ge H1 s μ x x2
      obtain ⟨γ, γ1, γ2, -⟩ := long α e n x x1
      have μγ := μx.trans_lt γ1
      obtain ⟨y, hy⟩ := H.total _ a _ _ γ2.2.2.1 (((le_max_right _ _).trans_lt μ1).trans μγ)
      have γy := H.up _ _ _ hy
      have ye : y < e := H.next _ _ _ _ _ _ hy hve γ2.2.1
      obtain ⟨z, z1, z2⟩ := ih2 g.2.2 y (μ2.1.le.trans (μγ.le.trans γy)) ye
      exact ⟨z, z1, μ, u, x, γ, y, (le_max_left _ _).trans_lt μ1, ⟨hu, μ2.1, μ2.2.1⟩, x2, γ1, ⟨hy, γ2.1, γ2.2.1⟩,
        μ3 y (μγ.le.trans γy) ye, z2⟩
  have topEx : ∀ (t : Tm M) b, Good e t → b < e → ∃ q, Top (In P α e) R q t b ∧ Bk P z₀ α e q := by
    intro t b g hb
    obtain ⟨m, m1, m2, m3⟩ := good_bound g b hb
    obtain ⟨κ, κ1, κ2, κ3⟩ := long α e n m m1
    have bκ := m2.trans_lt κ1
    obtain ⟨u, hu⟩ := H.total _ b _ _ κ2.2.2.1 bκ
    obtain ⟨x, x1, x2⟩ := ex t g κ κ2.1.le κ2.2.1
    have κx := re_ge H1 t κ x x2
    obtain ⟨γ, γ1, γ2, -⟩ := long α e n x x1
    obtain ⟨y, hy⟩ := H.total _ b _ _ γ2.2.2.1 (bκ.trans (κx.trans_lt γ1))
    exact ⟨κ, ⟨m3 κ κ1, u, x, γ, y, ⟨hu, κ2.1, κ2.2.1⟩, x2, γ1, ⟨hy, γ2.1, γ2.2.1⟩,
      κ3 y ((κx.trans γ1.le).trans (H.up _ _ _ hy)) (H.next _ _ _ _ _ _ hy hve γ2.2.1)⟩, κ2⟩
  have low0 : ∀ (E : T false) (s : T true) t b, Rp P R z₀ i₀ B E α e t z₀ → Good e t → Rp P R z₀ i₀ B s α e .nil b → b < e →
      ∃ p < α, Vl P R z₀ i₀ B (.th0 E s) p := by
    intro E s t b k1 g k2 hb
    obtain ⟨q, q1, q2⟩ := topEx t b g hb
    obtain ⟨y, hy⟩ := H.total _ q _ _ (dm_pw H n.2.1) q2.2.1
    obtain ⟨v', hv'⟩ := id n'.2.2
    have ye : y < e' := H.next _ _ _ _ _ _ hy hv'.1 (nx_lt H n')
    exact descend0 H h n E s ⟨t, b, k1, k2, q1, q2.1, q2.2.1, q2.2.2.1⟩ hy (hα e' (αe.trans (nx_lt H n')).le) ye
  have all : ∀ {b} (t : T b), (b = false → ∃ t', Rp P R z₀ i₀ B t α e t' z₀ ∧ Good e t') ∧
      (b = true → ∃ a < e, Rp P R z₀ i₀ B t α e .nil a) := by
    intro b t
    induction t with
    | nil => exact ⟨fun _ => ⟨.nil, rfl, trivial⟩, nofun⟩
    | cons E s K i1 i2 i3 =>
      refine ⟨fun _ => ?_, nofun⟩
      obtain ⟨E', a1, a2⟩ := i1.1 rfl
      obtain ⟨b, b1, b2⟩ := i2.2 rfl
      obtain ⟨K', c1, c2⟩ := i3.1 rfl
      exact ⟨.cons E' b K', ⟨E', b, K', rfl, a1, b2, c1⟩, a2, b1, c2⟩
    | zero => exact ⟨nofun, fun _ => ⟨z₀, (H.bot α).trans_lt αe, rfl⟩⟩
    | th0 E s i1 i2 =>
      refine ⟨nofun, fun _ => ?_⟩
      obtain ⟨E', a1, a2⟩ := i1.1 rfl
      obtain ⟨b, b1, b2⟩ := i2.2 rfl
      obtain ⟨p, p1, p2⟩ := low0 E s E' b a1 a2 b2 b1
      obtain ⟨p₂, h1, h2, h3⟩ := dl p p1
      have d1 : Dm P i₀ p := by obtain ⟨_, _, _, k, -⟩ := (show Vr _ _ _ _ _ _ _ from p2); exact k.1
      obtain ⟨a, q1, q2⟩ := H.code0 p p₂ α d1 h3 n.1 h1 h2
      exact ⟨a, q1.trans αe, q1, p, q2, p2⟩
    | th1 E s i1 i2 =>
      refine ⟨nofun, fun _ => ?_⟩
      obtain ⟨E', a1, a2⟩ := i1.1 rfl
      obtain ⟨b, b1, b2⟩ := i2.2 rfl
      obtain ⟨q, q1, q2⟩ := topEx E' b a2 b1
      obtain ⟨κ, κ1, κ2, -⟩ := long α e n q q2.2.1
      obtain ⟨a, r1, r2, r3⟩ := H.code1 α e q κ n q2.2.2.1 q2.1 κ1 κ2
      exact ⟨a, r1.trans κ2.2.1, r1.trans κ2.2.1, r2, q, r3, E', b, a1, b2, q1, q2.1, q2.2.1, q2.2.2.1⟩
  have small : ∀ E s, ∃ p < α, Vl P R z₀ i₀ B (.th0 E s) p := fun E s => by
    obtain ⟨E', a1, a2⟩ := (all E).1 rfl
    obtain ⟨b, b1, b2⟩ := (all s).2 rfl
    exact low0 E s E' b a1 a2 b2 b1
  have least : ∀ E s, ∃ p < α, Vl P R z₀ i₀ B (.th0 E s) p ∧ ∀ p', Vl P R z₀ i₀ B (.th0 E s) p' → p ≤ p' := fun E s => by
    obtain ⟨p, p1, p2⟩ := small E s
    obtain ⟨m, m1, m2⟩ := (wellFounded_lt (α := M)).has_min {p | Vl P R z₀ i₀ B (.th0 E s) p} ⟨p, p2⟩
    exact ⟨m, (not_lt.1 (m2 p p2)).trans_lt p1, m1, fun p' hp' => not_lt.1 (m2 p' hp')⟩
  choose v v1 v2 v3 using least
  refine ⟨v, fun E s => ⟨v1 E s, ?_⟩, fun E s E' s' l => ?_⟩
  · obtain ⟨_, _, _, k, -⟩ := (show Vr _ _ _ _ _ _ _ from v2 E s)
    exact k.1
  · obtain ⟨-, k⟩ := (show Low1 _ _ _ _ _ _ _ ∧ Low2 _ _ _ _ _ _ _ from
      low H h (fun c e n m hm => by obtain ⟨κ, k1, k2, -⟩ := long c e n m hm; exact ⟨κ, k1, k2⟩) l)
    rcases k _ (v2 E' s') with k | ⟨p, k1, k2⟩
    · exact absurd k nofun
    · exact (v3 E s p k2).trans_lt k1

end LogicUnity.CrossRepo.RoadFoothillBase.Label
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.Label.two
