import LogicUnity.CrossRepo.RoadCrossRootMainTrackChain

/-!
# Which chains exist below C

* `Along.type_lt`: a chain in the relation R₁ below C is indexed by a well-order of type below C, and its points are
  bounded below C (`Along.bounded`).
* `first_least`, `first_long`: `first` is the least ordinal with chains of all finite lengths in the relation R₁ below it.
* `core_least`, `core_long_two`: **C is the least ordinal with chains of all finite lengths in the relation R₂ below it**.
* `two_chain`: so X is the index of a chain in the relation R₂ below C iff X is finite.
* `one_chain`: the marks, `base` and `top` are a chain of type ω+2 in the relation R₁.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open Alexander313.Carlson Ordinal

universe u

namespace Chain

/-- A chain of ordinals below C, indexed by the linear order X. -/
structure Along (r : Ordinal.{0} → Ordinal.{0} → Prop) (X : Type u) [LinearOrder X] (c : X → Ordinal.{0}) : Prop where
  mono : StrictMono c
  core : ∀ x, c x < coreBound
  rel : ∀ x y, x ≤ y → r (c x) (c y)

section
variable {X : Type u} [LinearOrder X] {c : X → Ordinal.{0}} {r : Ordinal.{0} → Ordinal.{0} → Prop}

theorem Along.wellFounded (h : Along r X c) : WellFoundedLT X := h.mono.wellFoundedLT

theorem Along.toOne (h : Along R2 X c) : Along R1 X c := ⟨h.mono,h.core,fun x y l => R2_R1 (h.rel x y l)⟩

/-- A chain in the relation R₁ is bounded below C. -/
theorem Along.bounded (h : Along R1 X c) : ∃ b < coreBound, ∀ x, c x < b := by
  by_cases n : Nonempty X
  · haveI := h.wellFounded
    obtain ⟨m,-,hm⟩ := (wellFounded_lt (α := X)).has_min Set.univ (Set.univ_nonempty)
    obtain ⟨b,l,k,no⟩ := core_wall (h.core m)
    refine ⟨b,k,fun x => ?_⟩
    by_contra t
    exact no (R1_between (h.rel m x (not_lt.mp (hm x trivial))) l.le (not_lt.mp t))
  · exact ⟨0,core_pos,fun x => (n ⟨x⟩).elim⟩

end

/-- The index of a chain in the relation R₁ below C is a well-order of type below C. -/
theorem Along.type_lt {X : Type} [LinearOrder X] {c : X → Ordinal.{0}} (h : Along R1 X c) :
    ∃ _ : IsWellOrder X (· < ·), Ordinal.type (α := X) (· < ·) < coreBound := by
  haveI := h.wellFounded
  haveI w : IsWellOrder X (· < ·) := inferInstance
  obtain ⟨b,k,l⟩ := h.bounded
  refine ⟨w,lt_of_le_of_lt ?_ k⟩
  have e : Ordinal.type (α := X) (· < ·) ≤ Ordinal.type (α := b.ToType) (· < ·) := by
    exact Ordinal.type_le_iff'.mpr ⟨RelEmbedding.ofMonotone (fun x => Ordinal.ToType.mk ⟨c x,l x⟩) fun x y q =>
      Ordinal.ToType.mk.strictMono (h.mono q)⟩
  simpa using e

/-- There are n points below a that form a chain. -/
def Long (r : Ordinal.{0} → Ordinal.{0} → Prop) (a : Ordinal.{0}) (n : ℕ) : Prop :=
  ∃ Y : Finset Ordinal.{0}, Y.card = n ∧ (∀ y ∈ Y, y < a) ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≤ y → r x y

section
variable {r : Ordinal.{0} → Ordinal.{0} → Prop}

theorem Long.less {a : Ordinal.{0}} {m n : ℕ} (h : Long r a n) (l : m ≤ n) : Long r a m := by
  obtain ⟨Y,c,b,k⟩ := h
  obtain ⟨Z,s,e⟩ := Finset.exists_subset_card_eq (c.symm ▸ l)
  exact ⟨Z,e,fun y m => b y (s m),fun x hx y hy => k x (s hx) y (s hy)⟩

/-- At the least ordinal with chains of all finite lengths below it, the chains can be found as high as one likes. -/
theorem full_of_least {μ : Ordinal.{0}} (h : ∀ n, Long r μ n) (m : ∀ a < μ, ∃ n, ¬ Long r a n) : FullIn r μ := by
  classical
  intro n ξ hξ
  obtain ⟨N,hN⟩ := m ξ hξ
  obtain ⟨Y,c,b,k⟩ := h (n+N+1)
  have low : (Y.filter (· < ξ)).card < N := by
    by_contra t
    refine hN (Long.less ⟨Y.filter (· < ξ),rfl,fun y m => (Finset.mem_filter.mp m).2,fun x hx y hy =>
      k x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1⟩ (not_lt.mp t))
  have split : Y ⊆ Y.filter (· < ξ) ∪ {ξ} ∪ Y.filter (ξ < ·) := by
    intro y hy
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_singleton]
    rcases lt_trichotomy y ξ with l|l|l
    · exact Or.inl (Or.inl ⟨hy,l⟩)
    · exact Or.inl (Or.inr l)
    · exact Or.inr ⟨hy,l⟩
  have big : n ≤ (Y.filter (ξ < ·)).card := by
    have p := Finset.card_le_card split
    have q := Finset.card_union_le (Y.filter (· < ξ) ∪ {ξ}) (Y.filter (ξ < ·))
    have s := Finset.card_union_le (Y.filter (· < ξ)) {ξ}
    rw [Finset.card_singleton] at s
    omega
  obtain ⟨Z,s,e⟩ := Finset.exists_subset_card_eq big
  exact ⟨Z,e,fun y m => ⟨(Finset.mem_filter.mp (s m)).2,b y (Finset.mem_filter.mp (s m)).1⟩,
    fun x hx y hy => k x (Finset.mem_filter.mp (s hx)).1 y (Finset.mem_filter.mp (s hy)).1⟩

theorem least_full {a : Ordinal.{0}} (h : ∀ n, Long r a n) : ∃ μ ≤ a, 0 < μ ∧ FullIn r μ ∧
    (∀ n, Long r μ n) ∧ ∀ b < μ, ∃ n, ¬ Long r b n := by
  let S : Set Ordinal.{0} := {x | ∀ n, Long r x n}
  have ne : S.Nonempty := ⟨a,h⟩
  have m : ∀ n, Long r (sInf S) n := csInf_mem ne
  have l : ∀ b < sInf S, ∃ n, ¬ Long r b n := by
    intro b hb
    by_contra t
    push Not at t
    exact absurd (csInf_le' (s := S) t) (not_le.mpr hb)
  refine ⟨sInf S,csInf_le' h,?_,full_of_least m l,m,l⟩
  obtain ⟨Y,c,b,-⟩ := m 1
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (by rw [c]; exact Nat.one_pos)
  exact (bot_le : (0 : Ordinal.{0}) ≤ y).trans_lt (b y hy)

end

theorem first_long (n : ℕ) : Long R1 first n := by
  obtain ⟨Y,c,b,k⟩ := first_starts.full n 0 first_pos
  exact ⟨Y,c,fun y m => (b y m).2,k⟩

/-- Below an ordinal smaller than `first` the chains in the relation R₁ have bounded length. -/
theorem first_least {a : Ordinal.{0}} (h : a < first) : ∃ n, ¬ Long R1 a n := by
  by_contra t
  push Not at t
  obtain ⟨μ,l,p,F,-,-⟩ := least_full t
  exact low_free (l.trans_lt h) le_rfl (Full.one F p (l.trans h.le) noTwo_first)

theorem core_long_two (n : ℕ) : Long R2 coreBound n := by
  classical
  let P : Str ℚ := ⟨(Finset.range n).image (Nat.cast),fun x y => x ≤ y,fun x y => x ≤ y⟩
  have hP : P.IsPattern := ⟨fun _ _ _ _ h => h,fun _ _ _ _ h => h,fun _ _ => le_rfl,fun _ _ => le_rfl,
    fun _ _ _ _ _ _ h k => le_trans h k,fun _ _ _ _ _ _ h k => le_trans h k,fun _ _ _ _ _ _ h _ _ => h,
    fun _ _ _ _ _ _ h _ _ _ => h⟩
  obtain ⟨h,e,c,-⟩ := exists_minimal_copy_in_core P hP
  have inj : Set.InjOn h P.U := by
    intro x hx y hy q
    rcases lt_trichotomy x y with l|l|l
    · exact absurd q (e.2.1 x hx y hy l).ne
    · exact l
    · exact absurd q (e.2.1 y hy x hx l).ne'
  refine ⟨P.U.image h,?_,?_,?_⟩
  · rw [Finset.card_image_of_injOn inj]
    exact (Finset.card_image_of_injective _ Nat.cast_injective).trans (Finset.card_range n)
  · intro y m
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp m
    exact c x hx
  · intro x hx y hy l
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    refine (e.2.2 z hz w hw).2.mp (show z ≤ w from ?_)
    by_contra t
    exact absurd (e.2.1 w hw z hz (not_le.mp t)) (not_lt.mpr l)

/-- **Below an ordinal smaller than C the chains in the relation R₂ have bounded length.** With `core_long_two`: C is
the least ordinal with chains of all finite lengths in the relation R₂ below it. -/
theorem core_least {a : Ordinal.{0}} (h : a < coreBound) : ∃ n, ¬ Long R2 a n := by
  by_contra t
  push Not at t
  obtain ⟨μ,l,p,F,all,least⟩ := least_full t
  obtain ⟨b,k,-,no⟩ := core_wall (l.trans_lt h)
  refine no (F.one p k.le (fun _ _ => R2_R1) ?_ fun _ _ _ _ _ _ _ _ => id)
  intro z hz w _ hw r
  obtain ⟨n,hn⟩ := least z hz
  obtain ⟨Y,c,b,k⟩ := all n
  obtain ⟨f,k₁,-,k₃,-,k₅⟩ := R1_copy' (R2_R1 r) Y fun y m => (b y m).trans_le hw
  have inj : Set.InjOn f Y := by
    intro x hx y hy q
    rcases lt_trichotomy x y with l|l|l
    · exact absurd q (k₃ x hx y hy l).ne
    · exact l
    · exact absurd q (k₃ y hy x hx l).ne'
  refine hn ⟨Y.image f,(Finset.card_image_of_injOn inj).trans c,?_,?_⟩
  · intro y m
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp m
    exact k₁ x hx
  · intro x hx y hy l
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    refine k₅ z hz w hw (k z hz w hw ?_)
    by_contra t
    exact absurd (k₃ w hw z hz (not_le.mp t)) (not_lt.mpr l)

/-- **A chain in the relation R₂ below C is finite.** -/
theorem two_finite {X : Type u} [LinearOrder X] {c : X → Ordinal.{0}} (h : Along R2 X c) : Finite X := by
  classical
  by_contra t
  rw [not_finite_iff_infinite] at t
  obtain ⟨b,k,l⟩ := h.toOne.bounded
  obtain ⟨n,no⟩ := core_least k
  obtain ⟨S,hS⟩ := Infinite.exists_subset_card_eq X n
  refine no ⟨S.image c,(Finset.card_image_of_injective _ h.mono.injective).trans hS,?_,?_⟩
  · intro y m
    obtain ⟨x,-,rfl⟩ := Finset.mem_image.mp m
    exact l x
  · intro x hx y hy q
    obtain ⟨z,-,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w,-,rfl⟩ := Finset.mem_image.mp hy
    exact h.rel z w (h.mono.le_iff_le.mp q)

/-- Every finite length occurs. So X is the index of a chain in the relation R₂ below C iff X is finite. -/
theorem two_chain (X : Type u) [LinearOrder X] : (∃ c, Along R2 X c) ↔ Finite X := by
  refine ⟨fun ⟨_,h⟩ => two_finite h,fun _ => ?_⟩
  haveI := Fintype.ofFinite X
  obtain ⟨Y,e,b,k⟩ := core_long_two (Fintype.card X)
  let f : X ≃o Fin (Fintype.card X) := (Fintype.orderIsoFinOfCardEq X rfl).symm
  let g := Y.orderIsoOfFin e
  exact ⟨fun x => (g (f x)).val,fun x y l => g.strictMono (f.strictMono l),fun x => b _ (g (f x)).property,
    fun x y l => k _ (g (f x)).property _ (g (f y)).property (g.monotone (f.monotone l))⟩

/-- No infinite chain in the relation R₂ below C; in particular infinitely many marks cannot be related by R₂. -/
theorem no_two_omega (c : ℕ → Ordinal.{0}) : ¬ Along R2 ℕ c := fun h =>
  not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ) (two_finite h)

/-- The marks followed by `base` and `top`. -/
noncomputable def markTop : WithTop (WithTop ℕ) → Ordinal.{0}
  | none => top
  | some none => base
  | some (some n) => mark n

/-- A chain of type ω+2 in the relation R₁ below C. -/
theorem one_chain : Along R1 (WithTop (WithTop ℕ)) markTop := by
  have mt (n : ℕ) : mark n < top := (mark_base n).trans base_top
  have m : StrictMono markTop := by
    intro x y l
    induction y using WithTop.recTopCoe with
    | top =>
      induction x using WithTop.recTopCoe with
      | top => exact absurd l (lt_irrefl _)
      | coe x =>
        induction x using WithTop.recTopCoe with
        | top => exact base_top
        | coe n => exact mt n
    | coe y =>
      induction x using WithTop.recTopCoe with
      | top => exact absurd l not_top_lt
      | coe x =>
        have l := WithTop.coe_lt_coe.mp l
        induction y using WithTop.recTopCoe with
        | top =>
          induction x using WithTop.recTopCoe with
          | top => exact absurd l (lt_irrefl _)
          | coe n => exact mark_base n
        | coe k =>
          induction x using WithTop.recTopCoe with
          | top => exact absurd l not_top_lt
          | coe n => exact mark_mono (WithTop.coe_lt_coe.mp l)
  have le_top (x) : markTop x ≤ top := m.monotone (le_top : x ≤ ⊤)
  refine ⟨m,fun x => (le_top x).trans_lt top_core,fun x y l => ?_⟩
  refine R1_between ?_ (m.monotone l) (le_top y)
  induction x using WithTop.recTopCoe with
  | top => exact R1_refl _
  | coe x =>
    induction x using WithTop.recTopCoe with
    | top => exact R2_R1 base_two
    | coe n => exact (mark_one n (mt n).le).mpr le_rfl

end Chain

end LogicUnity.CrossRepo.MainTrack
