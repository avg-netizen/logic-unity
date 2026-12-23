import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartOrder

/-!
# The points of the iterates of the order structure

θ is a regular uncountable cardinal, `order r h` the structure of the ordinals below θ with the relations of
their order and the club filter. `Pos θ I`: the ordinals below θ, and after them for each index i a copy of
ω^ω. `iterIso`: this is the iterate along I, for every linear order I. An ordinal c is the constant c, and the
pair (i, δ) is the seed i plus δ. `ext_pt`: a map of the indices moves (i, δ) to (σ i, δ) and fixes the constants.

`free_iff`: the points with a name by a function without parameters other than 0 are the ordinals below
ω^ω and all points (i, δ).
-/

namespace LogicUnity.CrossRepo.MainMeasCalc
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

variable {θ : Cardinal.{u}}

/-! ### Generic tuples -/

/-- Each entry is a multiple of ω^k beyond the parameters and the entries before it. -/
def Gen (k : ℕ) (A : Finset (Pt θ)) : ∀ n : ℕ, (Fin n → Pt θ) → Prop
  | 0, _ => True
  | n+1, t => Gen k A n (t ∘ Fin.castSucc) ∧ W k ∣ (t (Fin.last n) : Ordinal.{u}) ∧
      ∀ i, tup A (t ∘ Fin.castSucc) i < t (Fin.last n)

theorem Gen.near {k : ℕ} {A : Finset (Pt θ)} : ∀ {n : ℕ} {t t' : Fin n → Pt θ},
    Gen k A n t → Gen k A n t' → Near k A t t'
  | 0, t, t', _, _ => by rw [Subsingleton.elim t t']; exact .refl _ _ _
  | n+1, t, t', h, h' => by
    have := (Gen.near h.1 h'.1).snoc fun i => generic h.2.1 h'.2.1 h.2.2 h'.2.2 i
    have w (t : Fin (n+1) → Pt θ) : sn (t ∘ Fin.castSucc) (t (Fin.last n)) = t := sn_comp t id
    rwa [w t, w t'] at this

variable (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

theorem all_ae {T : Set (I → Pt θ)} (H : ∀ s, s ∈ T) : (order r h).ae T :=
  (order r h).mem_prod.mp (Filter.mem_of_superset Filter.univ_mem fun s _ => H s)

theorem ae_gen (k : ℕ) (A : Finset (Pt θ)) : ∀ {n : ℕ} {a : Fin n → I}, StrictMono a →
    (order r h).ae {s : I → Pt θ | Gen k A n (s ∘ a)}
  | 0, _, _ => all_ae r h fun _ => trivial
  | n+1, a, ha => by
    have lt : ∀ j, (a ∘ Fin.castSucc) j < a (Fin.last n) := fun j => ha (Fin.castSucc_lt_last j)
    have g := (order r h).ae_snoc lt (fun t => {x : Pt θ | W k ∣ (x : Ordinal.{u}) ∧ ∀ i, tup A t i < x})
      (all_ae r h fun s => most r h k A _)
    exact AE.mono (AE.inter (ae_gen k A (ha.comp Fin.strictMono_castSucc)) g) fun s m => m

/-! ### Values of functions of the structure -/

theorem graph_near {n k : ℕ} {A : Finset (Pt θ)} {f : (Fin n → Pt θ) → Pt θ}
    (hf : ∀ s s' : Fin (n+1) → Pt θ, Near k A s s' → s (Fin.last n) = f (s ∘ Fin.castSucc) →
      s' (Fin.last n) = f (s' ∘ Fin.castSucc))
    {t t' : Fin n → Pt θ} {y' : Pt θ} (e : Near k A (sn t (f t)) (sn t' y')) : y' = f t' := by
  have init (s : Fin n → Pt θ) (x : Pt θ) : sn s x ∘ Fin.castSucc = s := by funext k; simp [sn]
  have := hf _ _ e (by rw [init]; simp [sn])
  rw [init] at this
  simpa [sn] using this

theorem div_le_self' (a b : Ordinal.{u}) : a / b ≤ a := by
  by_cases h : b = 0
  · rw [h, Ordinal.div_zero]; exact zero_le
  · refine Ordinal.div_le_of_le_mul ?_
    exact Ordinal.le_mul_right _ (pos_iff_ne_zero.mpr h)

/-- **A value that is not below the last argument** is the last argument plus an ordinal below ω^k, the same
one for all generic tuples. -/
theorem value {n k : ℕ} {A : Finset (Pt θ)} (z : pt_zero h ∈ A) {f : (Fin (n+1) → Pt θ) → Pt θ}
    (hf : ∀ s s' : Fin (n+2) → Pt θ, Near k A s s' → s (Fin.last (n+1)) = f (s ∘ Fin.castSucc) →
      s' (Fin.last (n+1)) = f (s' ∘ Fin.castSucc))
    {t t' : Fin (n+1) → Pt θ} (g : Gen (k+1) A (n+1) t) (g' : Gen (k+1) A (n+1) t')
    (l : t (Fin.last n) ≤ f t) : ∃ d < W k, (f t : Ordinal.{u}) = t (Fin.last n) + d ∧
      (f t' : Ordinal.{u}) = t' (Fin.last n) + d := by
  let last : A ⊕ Fin (n+1) := .inr (Fin.last n)
  have tl (t : Fin (n+1) → Pt θ) : tup A t last = t (Fin.last n) := rfl
  have l' : (t (Fin.last n) : Ordinal.{u}) ≤ f t := l
  have e : (t (Fin.last n) : Ordinal.{u}) + (f t - t (Fin.last n)) = f t :=
    Ordinal.add_sub_cancel_of_le l'
  -- all entries are at most the last one
  have le (i : A ⊕ Fin (n+1)) : tup A t i ≤ t (Fin.last n) := by
    rcases i with a | i
    · exact (g.2.2 (.inl a)).le
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · exact le_rfl
      · exact (g.2.2 (.inr j)).le
  have small : (f t : Ordinal.{u}) - t (Fin.last n) < W k := by
    by_contra big
    have big := not_lt.mp big
    set d : Ordinal.{u} := f t - t (Fin.last n) with hd
    let d' := W k * (d / W k + 1) + d % W k
    have q : (1 : Ordinal.{u}) ≤ d / W k := (mul_le_iff_le_div (W_ne k)).mp (by rwa [mul_one])
    have ed : E k d d' := by
      refine ⟨by rw [mul_add_mod_self, mod_mod], iff_of_false (not_lt.mpr big) (not_lt.mpr ?_)⟩
      calc W k = W k * 1 := (mul_one _).symm
        _ ≤ W k * (d / W k + 1) := mul_le_mul_right (q.trans le_self_add) _
        _ ≤ d' := le_self_add
    have dθ : d < θ.ord := (Ordinal.sub_le_self _ _).trans_lt (f t).2
    have one : (1 : Ordinal.{u}) < θ.ord := by
      have := W_lt h 0
      simpa [W] using this
    have pa := isPrincipal_add_ord h.le
    have d'θ : d' < θ.ord := pa (isPrincipal_mul_ord h.le (W_lt h k)
      (pa ((div_le_self' d (W k)).trans_lt dθ) one)) ((mod_lt _ (W_ne k)).trans (W_lt h k))
    let y' : Pt θ := ⟨t (Fin.last n) + d', pa (t (Fin.last n)).2 d'θ⟩
    have near : Near k A (sn t (f t)) (sn t y') := by
      refine (Near.refl k A t).snoc fun i => ?_
      have y1 : (f t : Ordinal.{u}) - tup A t i = (t (Fin.last n) - tup A t i) + d := sub_split (le i) l'
      have y2 : (y' : Ordinal.{u}) - tup A t i = (t (Fin.last n) - tup A t i) + d' := by
        rw [sub_split (le i) (le_self_add : (t (Fin.last n) : Ordinal.{u}) ≤ y')]
        exact congrArg _ (Ordinal.add_sub_cancel _ _)
      refine ⟨by rw [y1, y2]; exact E_add (.refl _ _) ed, ?_⟩
      rw [Ordinal.sub_eq_zero_iff_le.mpr ((le i).trans l'),
        Ordinal.sub_eq_zero_iff_le.mpr ((le i).trans (le_self_add : _ ≤ (y' : Ordinal.{u})))]
      exact .refl _ _
    have same : (y' : Ordinal.{u}) = f t := congrArg _ (graph_near hf near)
    have dd : d' = d := by
      have : (t (Fin.last n) : Ordinal.{u}) + d' = t (Fin.last n) + d := same.trans e.symm
      exact add_left_cancel this
    have : d < d' := by
      calc d = W k * (d / W k) + d % W k := (div_add_mod d (W k)).symm
        _ < W k * (d / W k + 1) := by
          rw [mul_add, mul_one]
          exact (add_lt_add_iff_left _).mpr (mod_lt _ (W_ne k))
        _ ≤ d' := le_self_add
    exact this.ne dd.symm
  obtain ⟨y, hy, H⟩ := extend (g.near g') (isPrincipal_add_ord h.le) (f t).2 (by
    rintro (a | i)
    exacts [a.1.2, (t' i).2]) (.inl ⟨pt_zero h, z⟩) rfl
  have ey : (⟨y, hy⟩ : Pt θ) = f t' := graph_near hf
    (((g.near g').mono (Nat.le_succ k) subset_rfl).snoc (x' := ⟨y, hy⟩) H)
  have H1 := H last
  rw [tl, tl] at H1
  have dy := H1.1.eq_of_lt small
  have ly : (t' (Fin.last n) : Ordinal.{u}) ≤ y :=
    Ordinal.sub_eq_zero_iff_le.mp (H1.2.zero.mp (Ordinal.sub_eq_zero_iff_le.mpr l'))
  refine ⟨_, small, e.symm, ?_⟩
  rw [← ey, dy]
  exact (Ordinal.add_sub_cancel_of_le ly).symm

/-! ### Points -/

/-- The ordinals below ω^ω. -/
abbrev Dl : Type (u+1) := Iio ((ω : Ordinal.{u}) ^ (ω : Ordinal.{u}))

theorem dl_lt (δ : Dl.{u}) : ∃ k : ℕ, (δ : Ordinal.{u}) < W k := by
  obtain ⟨c, hc, l⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).mp δ.2
  obtain ⟨k, rfl⟩ := lt_omega0.mp hc
  exact ⟨k, by rwa [W, ← opow_natCast]⟩

theorem W_dl {k : ℕ} {d : Ordinal.{u}} (l : d < W k) : d < (ω : Ordinal.{u}) ^ (ω : Ordinal.{u}) := by
  refine l.trans ?_
  rw [W, ← opow_natCast]
  exact (opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 k)

include h in
theorem dl_theta (δ : Dl.{u}) : (δ : Ordinal.{u}) < θ.ord := by
  obtain ⟨k, l⟩ := dl_lt δ
  exact l.trans (W_lt h k)

/-- x plus δ. -/
noncomputable def plus (x : Pt θ) (δ : Dl.{u}) : Pt θ := ⟨x + δ, isPrincipal_add_ord h.le x.2 (dl_theta h δ)⟩

theorem plus_graph {δ : Dl.{u}} {k : ℕ} (l : (δ : Ordinal.{u}) < W k) {t t' : Fin 2 → Pt θ}
    (e : Near k ∅ t t') (m : t (Fin.last 1) = plus h (t 0) δ) : t' (Fin.last 1) = plus h (t' 0) δ := by
  have m' : (t (Fin.last 1) : Ordinal.{u}) = t 0 + δ := congrArg _ m
  have e1 : E k ((t (Fin.last 1) : Ordinal.{u}) - t 0) (t' (Fin.last 1) - t' 0) :=
    e (.inr 0) (.inr (Fin.last 1))
  have e2 : (t 0 : Ordinal.{u}) ≤ t (Fin.last 1) ↔ (t' 0 : Ordinal.{u}) ≤ t' (Fin.last 1) :=
    Sim.le e (.inr 0) (.inr (Fin.last 1))
  rw [m', Ordinal.add_sub_cancel] at e1
  have := e1.eq_of_lt l
  refine Subtype.ext ?_
  change (t' (Fin.last 1) : Ordinal.{u}) = t' 0 + δ
  rw [this]
  exact (Ordinal.add_sub_cancel_of_le (e2.mp (m' ▸ le_self_add))).symm

theorem plus_mem (δ : Dl.{u}) : (fun s : Fin 1 → Pt θ => plus h (s 0) δ) ∈ (order r h).fn 1 := by
  obtain ⟨k, l⟩ := dl_lt δ
  exact ⟨k, ∅, fun t t' e m => plus_graph h l e m⟩

/-- The ordinals below θ, and after them a copy of ω^ω for each index. -/
abbrev Pos (θ : Cardinal.{u}) (I : Type v) := Pt θ ⊕ₗ (I ×ₗ Dl.{u})

/-- The constant c. -/
abbrev Pos.con (c : Pt θ) : Pos θ I := Sum.inlₗ c
/-- The seed i plus δ. -/
abbrev Pos.at (i : I) (δ : Dl.{u}) : Pos θ I := Sum.inrₗ (toLex (i, δ))

theorem con_mem (c : Pt θ) : (fun _ : I → Pt θ => c) ∈ (order r h).names I :=
  ⟨0, _, Fin.elim0, order_constants r h c, rfl⟩

theorem at_mem (i : I) (δ : Dl.{u}) : (fun s : I → Pt θ => plus h (s i) δ) ∈ (order r h).names I :=
  ⟨1, _, fun _ => i, plus_mem r h δ, rfl⟩

/-- The point of the iterate. -/
noncomputable def pt : Pos θ I → (order r h).Iter I
  | .inl c => (order r h).el _ (con_mem r h c)
  | .inr (i, δ) => (order r h).el _ (at_mem r h i δ)

theorem pt_con (c : Pt θ) : pt r h (Pos.con c : Pos θ I) = (order r h).el _ (con_mem r h c) := rfl
theorem pt_at (i : I) (δ : Dl.{u}) : pt r h (Pos.at i δ) = (order r h).el _ (at_mem r h i δ) := rfl

theorem pt_seed (i : I) : pt r h (Pos.at i ⟨0, opow_pos _ omega0_pos⟩) = (order r h).seed i := by
  refine ((order r h).el_eq (hf := at_mem r h i _) (hg := (order r h).coord_names i)).mpr
    (all_ae r h fun s => ?_)
  exact Subtype.ext (add_zero _)

theorem seed_le (i : I) (δ : Dl.{u}) : (order r h).seed i ≤ pt r h (Pos.at i δ) :=
  ((order r h).el_le (hf := (order r h).coord_names i) (hg := at_mem r h i δ)).mpr
    (all_ae r h fun s => (le_self_add : (s i : Ordinal.{u}) ≤ s i + δ))

theorem pt_strict : StrictMono (pt r h (I := I)) := by
  have cs (c : Pt θ) (i : I) (δ : Dl.{u}) : pt r h (Pos.con c) < pt r h (Pos.at i δ) := by
    refine lt_of_lt_of_le (b := (order r h).seed i) ?_ ?_
    · exact (order r h).lt_seed (order_constants r h c) (a := Fin.elim0) fun k => k.elim0
    · exact seed_le r h i δ
  intro p q l
  rcases p with c | ⟨i, δ⟩ <;> rcases q with c' | ⟨j, δ'⟩
  · exact ((order r h).el_lt (hf := con_mem r h c) (hg := con_mem r h c')).mpr
      (all_ae r h fun _ => Sum.Lex.inl_lt_inl_iff.mp l)
  · exact cs c j δ'
  · exact absurd l Sum.Lex.not_inr_lt_inl
  · rcases Prod.Lex.toLex_lt_toLex.mp (Sum.Lex.inr_lt_inr_iff.mp l) with k | ⟨k, l⟩
    · refine lt_of_lt_of_le (b := (order r h).seed j) ?_ ?_
      · exact (order r h).lt_seed (plus_mem r h δ) (a := fun _ => i) fun _ => k
      · exact seed_le r h j δ'
    · obtain rfl : i = j := k
      exact ((order r h).el_lt (hf := at_mem r h i δ) (hg := at_mem r h i δ')).mpr
        (all_ae r h fun s => (add_lt_add_iff_left (s i : Ordinal.{u})).mpr l)

/-- Every name is a constant or a seed plus an ordinal below ω^ω. The constant is a value of the function. -/
theorem name_cases {A : Finset (Pt θ)} (z : pt_zero h ∈ A) : ∀ (n : ℕ) (f : (Fin n → Pt θ) → Pt θ)
    (a : Fin n → I) (hf : f ∈ (order r h).fn n), StrictMono a →
    (∃ c, (order r h).el _ ⟨n, f, a, hf, rfl⟩ = pt r h (Pos.con c)) ∨
      ∃ i δ, (order r h).el _ ⟨n, f, a, hf, rfl⟩ = pt r h (Pos.at i δ)
  | 0, f, a, hf, _ => by
    refine .inl ⟨f Fin.elim0, (order r h).el_congr ?_ _ (con_mem r h _)⟩
    funext s
    rw [Subsingleton.elim (s ∘ a) Fin.elim0]
  | n+1, f, a, hf, ha => by
    by_cases l : (order r h).el _ ⟨n+1, f, a, hf, rfl⟩ < (order r h).seed (a (Fin.last n))
    · obtain ⟨g, hg, H⟩ := (order r h).press hf
      have e := (order r h).drop_last hf H ha le_rfl ((order r h).el_lt.mp l)
      have e' : (order r h).el _ ⟨n+1, f, a, hf, rfl⟩ =
          (order r h).el _ ⟨n, g, a ∘ Fin.castSucc, hg, rfl⟩ := (order r h).el_eq.mpr e
      rw [e']
      exact name_cases z n g _ hg (ha.comp Fin.strictMono_castSucc)
    · right
      obtain ⟨k, B, hR⟩ := hf
      classical
      have hR' : ∀ s s' : Fin (n+2) → Pt θ, Near k (A ∪ B) s s' → s (Fin.last (n+1)) = f (s ∘ Fin.castSucc) →
          s' (Fin.last (n+1)) = f (s' ∘ Fin.castSucc) :=
        fun s s' e => hR s s' (e.mono le_rfl Finset.subset_union_right)
      have z' : pt_zero h ∈ A ∪ B := Finset.mem_union_left _ z
      have g := ae_gen r h (k+1) (A ∪ B) ha
      have l' := (order r h).el_le.mp (not_lt.mp l)
      obtain ⟨s0, m1, m2⟩ := (order r h).ae_ne (AE.inter g l')
      obtain ⟨d, hd, -, -⟩ := value h z' hR' m1 m1 m2
      have hd0 : (f (s0 ∘ a) : Ordinal.{u}) - s0 (a (Fin.last n)) < W k := by
        obtain ⟨d, hd, e, -⟩ := value h z' hR' m1 m1 m2
        rw [e]
        exact (congrArg (· < W k) (Ordinal.add_sub_cancel _ _)).mpr hd
      refine ⟨a (Fin.last n), ⟨_, W_dl hd0⟩, ((order r h).el_eq (hg := at_mem r h _ _)).mpr
        (AE.mono g fun s m => ?_)⟩
      obtain ⟨d, hd, e, e'⟩ := value h z' hR' m1 m m2
      refine Subtype.ext (e'.trans ?_)
      change _ = (s (a (Fin.last n)) : Ordinal.{u}) + (f (s0 ∘ a) - s0 (a (Fin.last n)))
      rw [e]
      exact congrArg _ (Ordinal.add_sub_cancel _ _).symm

theorem pt_surjective : Function.Surjective (pt r h (I := I)) := by
  intro p
  obtain ⟨n, f, a, hf, ha, rfl⟩ := (order r h).name_increasing p
  rcases name_cases r h (Finset.mem_singleton_self (pt_zero h)) n f a hf ha with ⟨c, e⟩ | ⟨i, δ, e⟩
  · exact ⟨_, e.symm⟩
  · exact ⟨_, e.symm⟩

/-- **The iterate along I is θ followed by I copies of ω^ω.** -/
noncomputable def iterIso : Pos θ I ≃o (order r h).Iter I :=
  (pt_strict r h).orderIsoOfSurjective _ (pt_surjective r h)

/-! ### Maps of the index sets -/

/-- The map of points that belongs to a map of the indices. -/
def move {J : Type w} (σ : I → J) : Pos θ I → Pos θ J
  | .inl c => .inl c
  | .inr (i, δ) => .inr (σ i, δ)

/-- **Shifts of seeds keep the distance to the seed and the constants.** -/
theorem ext_pt {J : Type v} [LinearOrder J] {σ : I → J} (hσ : StrictMono σ) (p : Pos θ I) :
    (order r h).ext hσ (pt r h p) = pt r h (move σ p) := by
  rcases p with c | ⟨i, δ⟩
  · exact (order r h).ext_el hσ (con_mem r h c)
  · exact (order r h).ext_el hσ (at_mem r h i δ)

/-! ### Points without parameters -/

/-- A point with a name by a function whose graph respects `Near k {0}`: no parameter other than 0. -/
def Free (p : (order r h).Iter I) : Prop :=
  ∃ (n k : ℕ) (f : (Fin n → Pt θ) → Pt θ) (a : Fin n → I) (hf : f ∈ (order r h).fn n),
    (∀ s s' : Fin (n+1) → Pt θ, Near k {pt_zero h} s s' → s (Fin.last n) = f (s ∘ Fin.castSucc) →
      s' (Fin.last n) = f (s' ∘ Fin.castSucc)) ∧
    StrictMono a ∧ p = (order r h).el _ ⟨n, f, a, hf, rfl⟩

/-- **The points without parameters** are the ordinals below ω^ω and the seeds plus such ordinals. -/
theorem free_iff (p : Pos θ I) : Free r h (pt r h p) ↔
    (∃ c : Pt θ, (c : Ordinal.{u}) < ω ^ (ω : Ordinal.{u}) ∧ p = Pos.con c) ∨ ∃ i δ, p = Pos.at i δ := by
  classical
  constructor
  · rintro ⟨n, k, f, a, hf, hR, ha, e⟩
    rcases p with c | ⟨i, δ⟩
    · refine .inl ⟨c, ?_, rfl⟩
      by_contra big
      have big : W k ≤ (c : Ordinal.{u}) := by
        by_contra l
        exact big (W_dl (not_le.mp l))
      have pa := isPrincipal_add_ord h.le
      have one : (1 : Ordinal.{u}) < θ.ord := by
        have := W_lt h 0
        simpa [W] using this
      let c' : Pt θ := ⟨W k * ((c : Ordinal.{u}) / W k + 1) + (c : Ordinal.{u}) % W k,
        pa (isPrincipal_mul_ord h.le (W_lt h k) (pa ((div_le_self' _ _).trans_lt c.2) one))
          ((mod_lt _ (W_ne k)).trans (W_lt h k))⟩
      have ec : E k (c : Ordinal.{u}) c' := by
        refine ⟨(mul_add_mod_self _ _ _ |>.trans (mod_mod _ _)).symm, iff_of_false (not_lt.mpr big)
          (not_lt.mpr ?_)⟩
        calc W k = W k * 1 := (mul_one _).symm
          _ ≤ W k * ((c : Ordinal.{u}) / W k + 1) := mul_le_mul_right le_add_self _
          _ ≤ c' := le_self_add
      have ne : (c : Ordinal.{u}) < c' := by
        calc (c : Ordinal.{u}) = W k * (c / W k) + c % W k := (div_add_mod _ (W k)).symm
          _ < W k * ((c : Ordinal.{u}) / W k + 1) := by
            rw [mul_add, mul_one]
            exact (add_lt_add_iff_left _).mpr (mod_lt _ (W_ne k))
          _ ≤ c' := le_self_add
      have eq := ((order r h).el_eq (hf := con_mem r h c)).mp e
      obtain ⟨s, m1, m2⟩ := (order r h).ae_ne (AE.inter (ae_gen r h k {pt_zero h, c, c'} ha) eq)
      have m2 : c = f (s ∘ a) := m2
      -- every entry is a multiple of ω^k above c and c'
      have all : ∀ {m : ℕ} {t : Fin m → Pt θ}, Gen k {pt_zero h, c, c'} m t → ∀ j : Fin m,
          W k ∣ (t j : Ordinal.{u}) ∧ (c : Ordinal.{u}) < t j ∧ (c' : Ordinal.{u}) < t j := by
        intro m
        induction m with
        | zero => exact fun _ j => j.elim0
        | succ m ih =>
          intro t g j
          refine Fin.lastCases ?_ (fun j => ih g.1 j) j
          exact ⟨g.2.1, g.2.2 (.inl ⟨c, by simp⟩), g.2.2 (.inl ⟨c', by simp⟩)⟩
      have near : Near k {pt_zero h} (sn (s ∘ a) (f (s ∘ a))) (sn (s ∘ a) c') := by
        rw [← m2]
        refine (Near.refl k _ _).snoc fun i => ?_
        rcases i with x | j
        · have x0 : tup {pt_zero h} (s ∘ a) (.inl x) = 0 := by
            have := Finset.mem_singleton.mp x.2
            change ((x.1 : Pt θ) : Ordinal.{u}) = 0
            rw [this]; rfl
          rw [x0, Ordinal.sub_zero, Ordinal.sub_zero, Ordinal.zero_sub, Ordinal.zero_sub]
          exact ⟨ec, .refl _ _⟩
        · obtain ⟨d, l, l'⟩ := all m1 j
          change E k ((c : Ordinal.{u}) - (s ∘ a) j) (c' - (s ∘ a) j) ∧ E k ((s ∘ a) j - (c : Ordinal.{u})) ((s ∘ a) j - c')
          refine ⟨?_, E_mult (rest l d).1 (rest l' d).1 (rest l d).2 (rest l' d).2⟩
          rw [Ordinal.sub_eq_zero_iff_le.mpr l.le, Ordinal.sub_eq_zero_iff_le.mpr l'.le]
          exact .refl _ _
      have := graph_near hR near
      rw [← m2] at this
      exact ne.ne (congrArg _ this).symm
    · exact .inr ⟨i, δ, rfl⟩
  · rintro (⟨c, l, rfl⟩ | ⟨i, δ, rfl⟩)
    · obtain ⟨k, l⟩ := dl_lt ⟨c, l⟩
      refine ⟨0, k, fun _ => c, Fin.elim0, order_constants r h c, fun s s' e m => ?_, fun i => i.elim0, rfl⟩
      have m : s (Fin.last 0) = c := m
      have e1 : E k ((s (Fin.last 0) : Ordinal.{u}) - (pt_zero h : Pt θ)) (s' (Fin.last 0) - (pt_zero h : Pt θ)) :=
        e (.inl ⟨pt_zero h, Finset.mem_singleton_self _⟩) (.inr (Fin.last 0))
      have z : ((pt_zero h : Pt θ) : Ordinal.{u}) = 0 := rfl
      rw [z, Ordinal.sub_zero, Ordinal.sub_zero, m] at e1
      exact Subtype.ext (e1.eq_of_lt l).symm
    · obtain ⟨k, l⟩ := dl_lt δ
      refine ⟨1, k, fun s => plus h (s 0) δ, fun _ => i, plus_mem r h δ, fun s s' e m => ?_,
        fun a b l => absurd l (by simp [Subsingleton.elim a b]), rfl⟩
      exact plus_graph h l (e.mono le_rfl (Finset.empty_subset _)) m

end LogicUnity.CrossRepo.MainMeasCalc
