import LogicUnity.CrossRepo.SeedOrder
import LogicUnity.CrossRepo.SeedTowerMaps

/-!
The inverse limit of the literal critical actions. Rows are coherent
dyadic residues. Indices are coherent truncations, hence a natural
number or a single overflow point. All operations are evaluated at
the requested precision.
-/

namespace LogicUnity.CrossRepo.Seed.Literal

structure RowLimit where
  atLevel : (n : ℕ) → Fin (2^n)
  coherent : ∀ {k n : ℕ}, k ≤ n → (atLevel n).val % 2^k = (atLevel k).val

structure IndexLimit where
  atLevel : (n : ℕ) → Fin (n+1)
  coherent : ∀ {k n : ℕ}, k ≤ n → min k (atLevel n).val = (atLevel k).val

namespace RowLimit

@[ext] theorem ext {a b : RowLimit} (h : ∀ n, a.atLevel n = b.atLevel n) : a = b := by
  cases a
  cases b
  congr
  exact funext h

theorem project_level (a : RowLimit) {k n : ℕ} (h : k ≤ n) :
    project k (a.atLevel n) = a.atLevel k := Fin.ext (a.coherent h)

def ofNat (i : ℕ) : RowLimit where
  atLevel n := row n i
  coherent h := Nat.mod_mod_of_dvd i (Nat.pow_dvd_pow 2 h)

end RowLimit

namespace IndexLimit

@[ext] theorem ext {x y : IndexLimit} (h : ∀ n, x.atLevel n = y.atLevel n) : x = y := by
  cases x
  cases y
  congr
  exact funext h

theorem truncate_level (x : IndexLimit) {k n : ℕ} (h : k ≤ n) :
    truncate k (x.atLevel n) = x.atLevel k := Fin.ext (x.coherent h)

def finite (i : ℕ) : IndexLimit where
  atLevel n := ⟨min n i, Nat.lt_succ_of_le (min_le_left _ _)⟩
  coherent h := by dsimp; rw [← min_assoc, min_eq_left h]

def top : IndexLimit where
  atLevel n := ⟨n, Nat.lt_succ_self _⟩
  coherent h := min_eq_left h

theorem eq_top_iff (x : IndexLimit) : x = top ↔ ∀ n, (x.atLevel n).val = n :=
  ⟨by rintro rfl n; rfl, fun h => ext fun n => Fin.ext (h n)⟩

theorem finite_ne_top (i : ℕ) : finite i ≠ top := by
  intro h
  have e : min (i+1) i = i+1 := (eq_top_iff _).mp h (i+1)
  omega

/-- A single live coordinate determines all coordinates. -/
theorem eq_finite_of_lt (x : IndexLimit) {n : ℕ} (h : (x.atLevel n).val < n) :
    x = finite (x.atLevel n).val := by
  apply ext
  intro m
  apply Fin.ext
  change (x.atLevel m).val = min m (x.atLevel n).val
  rcases le_total m n with l | l
  · exact (x.coherent l).symm
  · have := x.coherent l
    omega

theorem classify (x : IndexLimit) : (∃ i, x = finite i) ∨ x = top := by
  by_cases t : x = top
  · exact Or.inr t
  rw [eq_top_iff] at t
  obtain ⟨n,h⟩ := not_forall.mp t
  exact Or.inl ⟨_, x.eq_finite_of_lt (show (x.atLevel n).val < n by omega)⟩

instance : PartialOrder IndexLimit where
  le x y := ∀ n, x.atLevel n ≤ y.atLevel n
  le_refl _ _ := le_rfl
  le_trans _ _ _ h g n := (h n).trans (g n)
  le_antisymm _ _ h g := ext fun n => le_antisymm (h n) (g n)

theorem finite_le_finite {i j : ℕ} : finite i ≤ finite j ↔ i ≤ j := by
  constructor
  · intro h
    have e : min i i ≤ min i j := h i
    omega
  · intro h n
    exact min_le_min_left n h

theorem finite_lt_finite {i j : ℕ} : finite i < finite j ↔ i < j := by
  rw [lt_iff_le_not_ge, finite_le_finite, finite_le_finite]
  omega

theorem le_top (x : IndexLimit) : x ≤ top :=
  fun n => Nat.le_of_lt_succ (x.atLevel n).isLt

theorem total (x y : IndexLimit) : x ≤ y ∨ y ≤ x := by
  rcases x.classify with ⟨i,rfl⟩ | rfl
  · rcases y.classify with ⟨j,rfl⟩ | rfl
    · rw [finite_le_finite, finite_le_finite]
      exact le_total i j
    · exact Or.inl (le_top _)
  · exact Or.inr (le_top _)

theorem lt_at {x y : IndexLimit} (h : x < y) {n : ℕ} (live : (x.atLevel n).val < n) :
    x.atLevel n < y.atLevel n := by
  refine lt_of_le_of_ne (h.le n) ?_
  intro e
  apply h.ne
  rw [e] at live
  exact (x.eq_finite_of_lt (e.symm ▸ live)).trans
    ((congrArg (fun z => finite (Fin.val z)) e).trans (y.eq_finite_of_lt live).symm)

end IndexLimit

def limitApp (a b : RowLimit) : RowLimit where
  atLevel n := app (a.atLevel n) (b.atLevel n)
  coherent {k n} h := by
    apply congrArg Fin.val (show project k (app (a.atLevel n) (b.atLevel n)) = _ from ?_)
    rw [project_app h, a.project_level h, b.project_level h]

def limitComp (a b : RowLimit) : RowLimit where
  atLevel n := comp (a.atLevel n) (b.atLevel n)
  coherent {k n} h := by
    apply congrArg Fin.val (show project k (comp (a.atLevel n) (b.atLevel n)) = _ from ?_)
    rw [project_comp h, a.project_level h, b.project_level h]

def limitHeight (a : RowLimit) : IndexLimit where
  atLevel n := height (a.atLevel n)
  coherent {k n} h := by
    apply congrArg Fin.val (show truncate k (height (a.atLevel n)) = _ from ?_)
    rw [truncate_height h, a.project_level h]

def limitRep (x : IndexLimit) : RowLimit where
  atLevel n := rep (x.atLevel n)
  coherent {k n} h := by
    apply congrArg Fin.val (show project k (rep (x.atLevel n)) = _ from ?_)
    rw [project_rep h, x.truncate_level h]

def limitAction : CriticalAction RowLimit IndexLimit where
  app := limitApp
  comp := limitComp
  crit := limitHeight
  rep := limitRep
  section_eq x := IndexLimit.ext fun n => height_rep (x.atLevel n)
  descent a b := IndexLimit.ext fun n =>
    (criticalAction n).descent (a.atLevel n) (b.atLevel n)
  compose a b c := RowLimit.ext fun n => composition (a.atLevel n) (b.atLevel n) (c.atLevel n)
  exchange a b := RowLimit.ext fun n => exchange (a.atLevel n) (b.atLevel n)

theorem limit_act_level (a : RowLimit) (x : IndexLimit) (n : ℕ) :
    (limitAction.act a x).atLevel n = act (a.atLevel n) (x.atLevel n) := rfl

theorem limit_inflationary (a : RowLimit) (x : IndexLimit) : x ≤ limitAction.act a x :=
  fun n => inflationary (a.atLevel n) (x.atLevel n)

theorem limit_monotone (a : RowLimit) : Monotone (limitAction.act a) :=
  fun _ _ h n => monotone (a.atLevel n) (h n)

theorem limit_order (a : RowLimit) {x y : IndexLimit} (h : x < y) :
    limitAction.act a x < limitAction.act a y ∨ limitAction.act a x = IndexLimit.top := by
  rcases (limit_monotone a h.le).lt_or_eq with lt | eq
  · exact Or.inl lt
  right
  apply (IndexLimit.eq_top_iff _).mpr
  intro n
  have le := limit_inflationary a x n
  by_contra ne
  have live : (x.atLevel n).val < n := by omega
  rcases order (a.atLevel n) _ _ (IndexLimit.lt_at h live) with gt | top
  · exact gt.ne (congrArg (fun z => z.atLevel n) eq)
  · exact ne top

/-- Finite indices are fixed exactly below the critical index, even
for a limit row that sends other finite indices to overflow. -/
theorem limit_fixed_iff (a : RowLimit) (x : IndexLimit) :
    limitAction.act a x = x ↔ x < limitAction.crit a ∨ x = IndexLimit.top := by
  rw [IndexLimit.eq_top_iff]
  constructor
  · intro e
    by_cases t : ∀ n, (x.atLevel n).val = n
    · exact Or.inr t
    obtain ⟨n,h⟩ := not_forall.mp t
    have lt := ((fixed_iff (a.atLevel n) (x.atLevel n)).mp
      (congrArg (fun z => z.atLevel n) e)).resolve_right h
    have ne : ¬ limitAction.crit a ≤ x := fun le => lt.not_ge (le n)
    exact Or.inl (lt_of_le_not_ge ((IndexLimit.total _ _).resolve_right ne) ne)
  · intro h
    apply IndexLimit.ext
    intro n
    rw [limit_act_level, fixed_iff]
    rcases h with lt | t
    · by_cases top : (x.atLevel n).val = n
      · exact Or.inr top
      exact Or.inl (IndexLimit.lt_at lt (by omega))
    · exact Or.inr (t n)

end LogicUnity.CrossRepo.Seed.Literal
