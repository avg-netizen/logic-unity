import LogicUnity.CrossRepo.WindowOrder

/-! An exact local criterion for ranks of coherent finite-window cuts.
The comparison of two representatives uses only their positions in a
single common window. There is no search over future widths. -/
namespace LogicUnity.CrossRepo.Window.Machine

open Ordinal
private abbrev O := Ordinal.{0}

/-- A valid location in a finite window. -/
abbrev Site (size : ℕ → ℕ) := Σ n, Fin (size n)

variable {D : Machine} {size : ℕ → ℕ}

/-- Address in a later window. Only stages at least the source are used. -/
def address (D : Machine) (x : Site size) (w : ℕ) : ℕ :=
  D.lift x.1 x.2 (w - x.1)

/-- Strict comparison of representatives in their first common window. -/
def Before (D : Machine) (x y : Site size) : Prop :=
  D.address x (max x.1 y.1) < D.address y (max x.1 y.1)

instance (D : Machine) (x y : Site size) : Decidable (D.Before x y) :=
  inferInstanceAs (Decidable (_ < _))

theorem Coherent.address_valid (C : D.Coherent size) (x : Site size)
    {w : ℕ} (h : x.1 ≤ w) : D.address x w < size w := by
  have e : x.1 + (w-x.1) = w := by omega
  simpa [address, e] using C.valid x.1 x.2 (w-x.1) x.2.isLt

theorem Coherent.address_self (C : D.Coherent size) (x : Site size) :
    D.address x x.1 = x.2 := by
  simpa [address] using C.self _ _ x.2.isLt

theorem Coherent.address_step (C : D.Coherent size) (x : Site size)
    {w : ℕ} (h : x.1 ≤ w) (k : ℕ) :
    D.lift w (D.address x w) k = D.address x (w+k) := by
  have e : x.1 + (w-x.1) = w := by omega
  have e' : w+k-x.1 = w-x.1+k := by omega
  simpa only [address, e, e'] using C.comp x.1 x.2 (w-x.1) k x.2.isLt

theorem Coherent.address_lt_iff (C : D.Coherent size) {x y : Site size}
    {w : ℕ} (hx : x.1 ≤ w) (hy : y.1 ≤ w) (k : ℕ) :
    D.address x (w+k) < D.address y (w+k) ↔ D.address x w < D.address y w := by
  rw [← C.address_step x hx, ← C.address_step y hy]
  constructor
  · intro lt
    by_contra! le
    rcases le.eq_or_lt with eq | gt
    · rw [eq] at lt
      exact lt_irrefl _ lt
    · exact (not_lt_of_ge (C.mono _ _ _ _ (C.address_valid x hx) gt).le) lt
  · exact C.mono _ _ _ _ (C.address_valid y hy)

theorem Coherent.before_iff_at (C : D.Coherent size) {x y : Site size}
    {w : ℕ} (hx : x.1 ≤ w) (hy : y.1 ≤ w) :
    D.Before x y ↔ D.address x w < D.address y w := by
  have hmax : max x.1 y.1 ≤ w := max_le hx hy
  have e : max x.1 y.1 + (w - max x.1 y.1) = w := by omega
  simpa only [Before, e] using
    (C.address_lt_iff (le_max_left x.1 y.1) (le_max_right x.1 y.1)
      (w-max x.1 y.1)).symm

theorem Coherent.before_trans (C : D.Coherent size) {x y z : Site size}
    (hxy : D.Before x y) (hyz : D.Before y z) : D.Before x z := by
  let w := max (max x.1 y.1) z.1
  have hx : x.1 ≤ w := (le_max_left _ _).trans (le_max_left _ _)
  have hy : y.1 ≤ w := (le_max_right _ _).trans (le_max_left _ _)
  have hz : z.1 ≤ w := le_max_right _ _
  exact (C.before_iff_at hx hz).2
    (((C.before_iff_at hx hy).1 hxy).trans ((C.before_iff_at hy hz).1 hyz))

theorem Coherent.before_of_jump (C : D.Coherent size) {x y : Site size}
    (h : D.Jump (y.1,y.2) (x.1,x.2)) : D.Before y x := by
  obtain ⟨n,⟨i,hi⟩⟩ := x
  obtain ⟨w,⟨j,hj⟩⟩ := y
  change D.Jump (w,j) (n,i) at h
  cases h with
  | move m h =>
    have e : n ≤ n+(m+1) := Nat.le_add_right _ _
    apply (C.before_iff_at le_rfl e).2
    rw [C.address_self]
    change j < D.lift n i (n+(m+1)-n)
    simp [h]

/-- An arbitrary predecessor is at or below one immediate jump. Thus
accessibility of the jump tree controls the entire local order, not
only the finitely many predecessor sites already observed. -/
theorem Coherent.before_dominated (C : D.Coherent size) {x y : Site size}
    (h : D.Before y x) :
    ∃ z : Site size, D.Jump (z.1,z.2) (x.1,x.2) ∧
      ¬ D.Before z y ∧ (∀ u, D.Before u y → D.Before u z) := by
  let m := y.1
  let w := x.1+(m+1)
  have hx : x.1 ≤ w := Nat.le_add_right _ _
  have hy : y.1 ≤ w := by dsimp [w,m]; omega
  have xv := C.address_valid x hx
  have lt := (C.before_iff_at hy hx).1 h
  have atx : D.address x w = D.lift x.1 x.2 (m+1) := by simp [address,w]
  rw [atx] at xv lt
  cases he : D.lift x.1 x.2 (m+1) with
  | zero => simp [he] at lt
  | succ j =>
    have jp : j < size w := by omega
    let z : Site size := ⟨w,⟨j,jp⟩⟩
    have le : D.address y w ≤ D.address z w := by
      rw [show w = z.1 from rfl, C.address_self]
      change D.address y w ≤ j
      omega
    refine ⟨z,.move m he, ?_, ?_⟩
    · exact fun h => (not_lt_of_ge le) ((C.before_iff_at le_rfl hy).1 h)
    intro u hu
    let t := max u.1 w
    have ht : w ≤ t := le_max_right _ _
    have hut : u.1 ≤ t := le_max_left _ _
    have eq : w+(t-w)=t := by omega
    have let' : D.address y t ≤ D.address z t := by
      rw [← eq, ← C.address_step y hy, ← C.address_step z (show z.1 ≤ w from le_rfl)]
      rcases le.eq_or_lt with e | e
      · rw [e]
      · exact (C.mono _ _ _ _ (C.address_valid z le_rfl) e).le
    exact (C.before_iff_at hut ht).2
      (((C.before_iff_at hut (hy.trans ht)).1 hu).trans_le let')

theorem Coherent.acc_before_of_jump (C : D.Coherent size) {x : Site size}
    (h : Acc D.Jump (x.1,x.2)) : Acc D.Before x := by
  suffices ∀ p, Acc D.Jump p → ∀ x : Site size, (x.1,(x.2 : ℕ)) = p → Acc D.Before x by
    exact this _ h x rfl
  intro p hp
  induction hp with
  | intro p _ ih =>
    rintro x rfl
    refine .intro x ?_
    intro y hy
    obtain ⟨z,j,_,sub⟩ := C.before_dominated hy
    exact .intro y (fun u hu => (ih _ j z rfl).inv (sub u hu))

theorem Coherent.jump_acc_of_before (C : D.Coherent size) {x : Site size}
    (h : Acc D.Before x) : Acc D.Jump (x.1,x.2) := by
  induction h with
  | intro x _ ih =>
    refine .intro _ ?_
    rintro ⟨w,j⟩ r
    have v : j < size w := by
      cases r with
      | move m e =>
        have v := C.valid x.1 x.2 (m+1) x.2.isLt
        rw [e] at v
        exact Nat.lt_of_succ_lt v
    let y : Site size := ⟨w,⟨j,v⟩⟩
    exact ih y (C.before_of_jump r)

/-- The exact rank-existence test for one cut; other parts of the
direct limit may be ill founded. -/
theorem Coherent.rank_iff_before (C : D.Coherent size) (x : Site size) :
    (∃ a, D.Rank (.cut x.1 x.2) a) ↔ Acc D.Before x :=
  ⟨fun ⟨_,h⟩ => C.acc_before_of_jump (jump_acc h),
   fun h => rank_of_acc (C.jump_acc_of_before h)⟩

theorem Coherent.ranked_iff_before_wf (C : D.Coherent size) :
    D.Ranked size ↔ WellFounded (D.Before (size := size)) :=
  ⟨fun h => ⟨fun x => (C.rank_iff_before x).1 (h _ _ x.2.isLt)⟩,
   fun h n i v => (C.rank_iff_before ⟨n,⟨i,v⟩⟩).2 (h.apply _)⟩

/-- A computable rank certificate may take values in any chosen
well-founded relation, not just in semantic reflection coordinates. -/
theorem Coherent.rank_of_measure (C : D.Coherent size)
    {α : Type*} {r : α → α → Prop} (wf : WellFounded r) (f : Site size → α)
    (decrease : ∀ x y, D.Before x y → r (f x) (f y)) : D.Ranked size :=
  C.ranked_iff_before_wf.2 ((InvImage.wf f wf).mono decrease)

end LogicUnity.CrossRepo.Window.Machine
