import LogicUnity.CrossRepo.RealizeLimitRegular

/-!
# Critical levels and idempotence on the compact Laver algebra

Critical levels are the first nonidentity projections, counted from zero.
They exist for every nonidentity point, even with bounded periods.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit
open Proofs.III25 LaverFBridge AppDyadicCritical

variable (x y : Point)

theorem period_bound {n : ℕ} (a : x.val n ≠ 2^n) :
    x.val n + 2^(width x n) ≤ 2^n := by
  obtain ⟨p,b⟩ := range x n
  obtain ⟨q,r,h⟩ := exists_first_hit p (lt_of_le_of_ne b a)
  rw [firstHit_unique (hit x n) h]
  omega

theorem width_full (n : ℕ) : width x n = n ↔ x.val n = 2^n := by
  refine ⟨fun e => ?_, fun h =>
    (width_congr x top (n:=n) h).trans (width_top n)⟩
  by_contra h
  have b := period_bound x h
  rw [e] at b
  have := (range x n).1
  omega

theorem width_lt {n : ℕ} (h : x.val n ≠ 2^n) : width x n < n :=
  lt_of_le_of_ne (width_le x n) (mt (width_full x n).mp h)

theorem comp_at_top (n : ℕ) : (comp x y).val n = 2^n ↔ x.val n = 2^n ∧ y.val n = 2^n := by
  rw [←width_full, width_comp, ←width_full x, ←width_full y]
  constructor
  · intro e
    have h := width_le y (width x n)
    have a := width_le x n
    have u : width x n = n := by omega
    exact ⟨u,by rwa [u] at e⟩
  · rintro ⟨h,g⟩
    rw [h,g]

theorem comp_self_iff (n : ℕ) :
    (comp x y).val n = x.val n ↔ (app x y).val n = 2^n := by
  have h := comp_eq_iff x y top n
  rw [comp_top] at h
  rw [h,app_top_iff]
  rfl

theorem stabilizer : comp x y = x ↔ app x y = top := by
  constructor
  · intro h
    exact ext _ _ fun n => (comp_self_iff _ _ _).mp (by rw [h])
  · intro h
    exact ext _ _ fun n => (comp_self_iff _ _ _).mpr (by rw [h];rfl)

def Idem (x : Point) := comp x x = x

theorem idem_iff : Idem x ↔ app x x = top := stabilizer x x

theorem idem_width : Idem x ↔ ∀ n, width x (width x n) = width x n := by
  constructor
  · intro h n
    rw [←width_comp,show comp x x = x from h]
  · intro h
    exact (idem_iff _).mpr (ext _ _ fun n =>
      (app_top_iff _ _ _).mpr ((width_full _ _).mp (h n)))

theorem idem_app (e : Idem y) : Idem (app x y) := by
  rw [Idem,←app_comp,show comp y y = y from e]

theorem regular_idem (r : Regular x) : Idem x ↔ x = top := by
  rw [idem_iff]
  exact ⟨fun h => r.app_inj (h.trans (app_top x).symm),fun h => by rw [h,app_top]⟩

/-- The point has the same top tests as the dyadic numeral of index k. -/
def At (x : Point) (k : ℕ) := ∀ n, x.val n = 2^n ↔ n ≤ k

variable {x y} {k l : ℕ}

theorem At.ne (h : At x k) : x ≠ top := by
  intro e
  exact (Nat.not_succ_le_self k) ((h (k+1)).mp (by rw [e];rfl))

theorem At.unique (h : At x k) (g : At x l) : k = l :=
  le_antisymm ((g k).mp ((h k).mpr le_rfl)) ((h l).mp ((g l).mpr le_rfl))

theorem At.comp (h : At x k) (g : At y l) : At (comp x y) (min k l) := by
  intro n
  rw [comp_at_top,h,g,le_min_iff]

theorem At.width_lower (h : At x k) (n : ℕ) : min n k ≤ width x n := by
  have e := (width_full x (min n k)).mpr ((h _).mpr (min_le_right _ _))
  exact e.ge.trans (width_mono x (min_le_left _ _))

theorem at_of_ne (h : x ≠ top) : ∃ k, At x k := by
  classical
  have t : ∃ n, x.val n ≠ 2^n := by
    by_contra! e
    exact h (ext _ _ e)
  let i := Nat.find t
  have a : x.val i ≠ 2^i := Nat.find_spec t
  have b : 0 < i := by
    by_contra! l
    have e : i = 0 := by omega
    rw [e,pow_zero] at a
    have p := range x 0
    rw [pow_zero] at p
    omega
  refine ⟨i-1,fun n => ⟨fun e => ?_,fun l => ?_⟩⟩
  · by_contra! g
    exact a (earlier x top (show i ≤ n by omega) e)
  · by_contra e
    have u : i ≤ n := Nat.find_min' t e
    omega

theorem At.app_top (h : At y k) (x : Point) (n : ℕ) :
    (app x y).val n = 2^n ↔ width x n ≤ k :=
  (app_top_iff x y n).trans (h _)

theorem At.idem_index (h : At x k) : Idem x ↔ ∀ n, width x n = min n k := by
  constructor
  · intro t n
    have l := (h.app_top x n).mp (by rw [(idem_iff _).mp t];rfl)
    exact le_antisymm (le_min (width_le _ _) l) (h.width_lower n)
  · intro e
    apply (idem_width _).mpr
    intro n
    simp only [e,min_assoc,min_self]

theorem lifts (x : Point) (n : ℕ) :
    x.val (n+1) = x.val n ∨ x.val (n+1) = x.val n + 2^n := by
  have b := range x (n+1)
  rw [pow_succ] at b
  have e := project x (Nat.le_succ n)
  rcases le_or_gt (x.val (n+1)) (2^n) with l|l
  · exact .inl ((positiveResidue_identity b.1 l).symm.trans e)
  · right
    have p : x.val (n+1) - 1 - 2^n < 2^n := by omega
    rw [PositiveResidue,Nat.mod_eq_sub_mod (show 2^n ≤ x.val (n+1)-1 by omega),
        Nat.mod_eq_of_lt p] at e
    omega

theorem At.first (h : At x k) : x.val (k+1) = 2^k := by
  have e := (h k).mpr le_rfl
  have a := mt (h (k+1)).mp (Nat.not_succ_le_self _)
  rw [pow_succ] at a
  have := lifts x k
  omega

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.width_full
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.comp_at_top
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.at_of_ne
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.At.idem_index
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.regular_idem
