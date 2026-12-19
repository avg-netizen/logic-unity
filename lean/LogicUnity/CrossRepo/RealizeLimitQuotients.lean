import LogicUnity.CrossRepo.RealizeLimitIdempotent
import LogicUnity.CrossRepo.RealizeLimitTopology

/-!
# All congruences of the full inverse limit

The entire binary application algebra has only the equality relation
and the kernels of its finite projections. No closedness or continuity
is assumed. The first differing bit of any identified pair already
forces the corresponding edge to be identified with the unit.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit
open Proofs.III25 AppDyadicCritical

variable {Y : Type*}

/-- The kernel of f is compatible with application in both variables. -/
def Respects (f : Point → Y) :=
  ∀ ⦃a b c d⦄, f a = f b → f c = f d → f (app a c) = f (app b d)

def Through (f : Point → Y) (k : ℕ) :=
  ∀ ⦃x y : Point⦄, x.val k = y.val k → f x = f y

variable {f : Point → Y} {x y : Point} {k n : ℕ}

theorem Through.later (t : Through f k) (l : k ≤ n) : Through f n :=
  fun _ _ e => t (earlier _ _ l e)

theorem Through.finite (t : Through f k) : (Set.range f).Finite := by
  have a : Set.range f ⊆ (fun j => f (word (shiftWord j))) '' Set.Iic (2^k) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x.val k-1,(Nat.sub_le _ _).trans (range x k).2,t (sample_eq x le_rfl)⟩
  exact ((Set.finite_Iic _).image _).subset a

theorem Respects.through_iff (h : Respects f) : Through f k ↔ f (edge k) = f top := by
  refine ⟨fun t => t ((edge_at k k).mpr le_rfl),?_⟩
  intro e a b l
  have p (c : Point) : f (app (edge k) c) = f c := by
    simpa only [top_app] using (h (c:=c) e rfl)
  exact (p a).symm.trans ((congrArg f ((edge_test _ _ _).mpr l)).trans (p b))

theorem first_difference (d : x ≠ y) :
    ∃ k, x.val k = y.val k ∧ x.val (k+1) ≠ y.val (k+1) := by
  have b : ∃ n, x.val n ≠ y.val n := by
    by_contra! e
    exact d (ext _ _ e)
  have e := Nat.find_spec b
  cases r : Nat.find b with
  | zero =>
    rw [r] at e
    have a := range x 0
    have c := range y 0
    simp only [pow_zero] at a c
    omega
  | succ k =>
    exact ⟨k,not_ne_iff.mp (Nat.find_min b (m:=k) (by omega)),r ▸ e⟩

def tick (x : Point) := app x gen

theorem tick_preserves (x y : Point) (n i : ℕ) :
    (tick^[i] x).val n = (tick^[i] y).val n ↔ x.val n = y.val n := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (gen_level_iff _ _ _).trans ih

theorem tick_hit (x : Point) (n : ℕ) :
    (tick^[2^n-x.val n] x).val n = 2^n := by
  have b (i : ℕ) (l : x.val n+i ≤ 2^n) : (tick^[i] x).val n = x.val n + i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have a := ih (by omega)
      rw [Function.iterate_succ_apply']
      change value (2^n) _ 1 = _
      rw [a,(value_source _).first (by have := (range x n).1;omega) (by omega)]
      omega
  rw [b _ (by have := (range x n).2;omega)]
  exact Nat.add_sub_of_le (range x n).2

theorem Respects.ticks (h : Respects f) (e : f x = f y) (i : ℕ) :
    f (tick^[i] x) = f (tick^[i] y) := by
  induction i with
  | zero => exact e
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact h ih rfl

theorem Respects.collapse (h : Respects f) (e : f x = f y)
    (a : x.val k = y.val k) (b : x.val (k+1) ≠ y.val (k+1)) : Through f k := by
  let m := 2^(k+1)-x.val (k+1)
  let u := tick^[m] x
  let v := tick^[m] y
  have z : u.val (k+1) = top.val (k+1) := tick_hit _ _
  have s : v.val k = 2^k :=
    ((tick_preserves _ _ k m).mpr a).symm.trans (earlier _ _ (Nat.le_succ k) z)
  have t : v.val (k+1) ≠ 2^(k+1) := fun p =>
    b ((tick_preserves x y (k+1) m).mp (z.trans p.symm))
  have d : v.val (k+1) = (edge k).val (k+1) := by
    rw [(edge_at k).first]
    rw [pow_succ] at t
    have := lifts v k
    omega
  have eq := h (a:=edge (k+1)) rfl (h.ticks e m)
  rw [(edge_test u top _).mpr z,(edge_test v (edge k) _).mpr d,app_top,
      edge_app,if_neg (Nat.not_succ_le_self _)] at eq
  exact h.through_iff.mpr eq.symm

theorem Respects.quotient (h : Respects f) :
    Function.Injective f ∨ ∃! k, ∀ x y : Point, f x = f y ↔ x.val k = y.val k := by
  classical
  by_cases a : Function.Injective f
  · exact .inl a
  right
  unfold Function.Injective at a
  push Not at a
  obtain ⟨x,y,e,d⟩ := a
  obtain ⟨k,r,s⟩ := first_difference d
  have p : ∃ t, Through f t := ⟨k,h.collapse e r s⟩
  let m := Nat.find p
  have t : Through f m := Nat.find_spec p
  have spec (u v : Point) : f u = f v ↔ u.val m = v.val m := by
    refine ⟨fun g => ?_,fun i => t i⟩
    by_cases w : u = v
    · rw [w]
    obtain ⟨j,c,l⟩ := first_difference w
    have q : m ≤ j := Nat.find_min' p (h.collapse g c l)
    exact earlier _ _ q c
  refine ⟨m,spec,fun i a => ?_⟩
  have b : m ≤ i := Nat.find_min' p (show Through f i from fun _ _ e => (a _ _).mpr e)
  exact le_antisymm ((edge_at m i).mp ((a _ _).mp (h.through_iff.mp t))) b

theorem Respects.finite_iff (h : Respects f) :
    (Set.range f).Finite ↔ ∃ k, Through f k := by
  refine ⟨fun b => ?_,fun ⟨_,t⟩ => t.finite⟩
  rcases h.quotient with a|⟨k,g,_⟩
  · have e : Function.Injective (f ∘ edge) := a.comp (fun _ _ d => edge_inj.mp d)
    exact False.elim ((Set.infinite_range_of_injective e) (b.subset (Set.range_comp_subset_range ..)))
  · exact ⟨k,fun _ _ d => (g _ _).mpr d⟩

theorem congruences (S : Setoid Point)
    (c : ∀ ⦃x y u v⦄, S.r x y → S.r u v → S.r (app x u) (app y v)) :
    (∀ x y, S.r x y ↔ x = y) ∨ ∃! k, ∀ x y : Point, S.r x y ↔ x.val k = y.val k := by
  let f := Quotient.mk S
  have e (a b) : f a = f b ↔ S.r a b := Quotient.eq
  have h : Respects f := fun _ _ _ _ a b =>
    (e _ _).mpr (c ((e _ _).mp a) ((e _ _).mp b))
  rcases h.quotient with r|q
  · exact .inl (fun a b => (e a b).symm.trans r.eq_iff)
  · right
    simp_rw [←e]
    exact q

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.Respects.collapse
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.Respects.quotient
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.Respects.finite_iff
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.congruences
