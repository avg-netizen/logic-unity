import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothFill

/-!
# Moving maps along a well-order: two relations and a closure that are defined from the maps

The worlds are the ordinals α as index orders. A **mover** of α is an increasing map σ from the points of α to ordinals: it moves the points of α into a longer order (a map from the
iterate of length α into a longer one moves the points κ_i in this way). No pattern, name or copy occurs in this file.

* `move_iff`: when finitely many pairs belong to one mover.
* `Easier x x' y y'` (x ≤ x', y ≤ y'): if a mover takes y to z and y' to z' or below, z ≥ x, then a mover takes x to z and x' to z' or below. `easier_iff`: this is x' - x ≤ y' - y.
* `Tight x y` (x < y): each z with x ≤ z < y is the image of x under a mover that fixes y. `tight_iff`: this says that y = x + ω^ε for some ε.
* `Stop x y z`: z is the least point after which x cannot go if y is fixed. `stop_iff`: z = x + ω^(log (y - x)).
* `Cl S`: **S is closed under Stop.** `cl_tuple`: a finite set is closed iff each of its points is `Tight` over the one before it.
* `exists_hull`: every finite set of points lies in a least closed set, and this is finite.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainMeasBoth (exists_sum sm_app)

set_option autoImplicit false

universe u v

/-! ### Movers -/

section
variable {α : Ordinal.{u}}

/-- σ is a mover of α. -/
def Mover (σ : Iio α → Ordinal.{u}) : Prop := StrictMono σ

theorem mover_step {σ : Iio α → Ordinal.{u}} (hσ : Mover σ) (x : Iio α) : ∀ δ (h : (x : Ordinal.{u}) + δ < α), σ x + δ ≤ σ ⟨x + δ, h⟩ := by
  intro δ
  induction δ using WellFoundedLT.induction with
  | ind δ ih =>
    intro h
    refine le_of_forall_lt fun d hd => ?_
    by_cases l : d < σ x
    · exact l.trans_le (hσ.monotone (Subtype.coe_le_coe.mp le_self_add))
    · have e := Ordinal.add_sub_cancel_of_le (not_lt.mp l)
      have lt : d - σ x < δ := by rw [← e] at hd; exact (add_lt_add_iff_left _).mp hd
      have := ih _ lt (((add_lt_add_iff_left (x : Ordinal.{u})).mpr lt).trans h)
      rw [e] at this
      exact this.trans_lt (hσ (Subtype.coe_lt_coe.mp ((add_lt_add_iff_left (x : Ordinal.{u})).mpr lt)))

theorem mover_ge {σ : Iio α → Ordinal.{u}} (hσ : Mover σ) (x : Iio α) : (x : Ordinal.{u}) ≤ σ x := by
  obtain ⟨x, hx⟩ := x
  induction x using WellFoundedLT.induction with
  | ind x ih => exact le_of_forall_lt fun d hd => (ih d hd (hd.trans hx)).trans_lt (hσ (Subtype.mk_lt_mk.mpr hd))

theorem mover_gap {σ : Iio α → Ordinal.{u}} (hσ : Mover σ) {x x' : Iio α} (h : x ≤ x') : σ x + (x' - x) ≤ σ x' := by
  have e : (x : Ordinal.{u}) + (x' - x) = x' := Ordinal.add_sub_cancel_of_le h
  have := mover_step hσ x (x' - x) (by rw [e]; exact x'.2)
  have e' : (⟨x + (x' - x), by rw [e]; exact x'.2⟩ : Iio α) = x' := Subtype.ext e
  rwa [e'] at this

theorem le_pw (x : Ordinal.{u}) : x ≤ ω ^ x := right_le_opow x one_lt_omega0

/-- **Finitely many pairs belong to one mover** iff no point goes down and no distance shrinks. This can be read off from the pairs two at a time. -/
theorem move_iff {κ : Type v} [Finite κ] (x : κ → Iio α) (y : κ → Ordinal.{u}) : (∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ ∀ c, σ (x c) = y c) ↔
    ∀ c, (x c : Ordinal.{u}) ≤ y c ∧ ∀ c', x c ≤ x c' → y c + (x c' - x c) ≤ y c' := by
  constructor
  · rintro ⟨σ, hσ, H⟩ c
    exact ⟨H c ▸ mover_ge hσ _, fun c' l => by rw [← H c, ← H c']; exact mover_gap hσ l⟩
  · intro H
    classical
    have := Fintype.ofFinite κ
    let B : Ordinal.{u} := max α (Finset.univ.sup fun c => Order.succ (y c))
    have aB : α ≤ ω ^ B := (le_max_left _ _).trans (le_pw _)
    have yB (c : κ) : y c < ω ^ B := (Order.lt_succ _).trans_le (((Finset.le_sup (f := fun c => Order.succ (y c)) (Finset.mem_univ c)).trans (le_max_right _ _)).trans (le_pw _))
    obtain ⟨σ, hσ, K⟩ := (extend_iff (α := ω ^ B) (fun c => (⟨x c, (x c).2.trans_le aB⟩ : Iio (ω ^ B))) (fun c => ⟨y c, yB c⟩)).mpr fun c =>
      ⟨(H c).1, (add_le_add_right (Ordinal.sub_le_self _ _) _).trans (pw_absorb (yB c) le_rfl).le, fun c' l => (H c).2 c' l⟩
    exact ⟨fun z => (σ ⟨z, z.2.trans_le aB⟩ : Iio (ω ^ B)), fun z z' l => hσ (show (⟨z, _⟩ : Iio (ω ^ B)) < ⟨z', _⟩ from l), fun c => congrArg Subtype.val (K c)⟩

/-- Two points. -/
theorem move_two {x x' : Iio α} (h : x < x') {z z' : Ordinal.{u}} : (∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ σ x = z ∧ σ x' = z') ↔ (x : Ordinal.{u}) ≤ z ∧ z + (x' - x) ≤ z' := by
  have := move_iff (κ := Bool) (fun b => if b then x' else x) (fun b => if b then z' else z)
  constructor
  · rintro ⟨σ, hσ, rfl, rfl⟩; exact ⟨mover_ge hσ _, mover_gap hσ h.le⟩
  · rintro ⟨h1, h2⟩
    have e : (x : Ordinal.{u}) + (x' - x) = x' := Ordinal.add_sub_cancel_of_le h.le
    have pos : (0 : Ordinal.{u}) < x' - x := pos_iff_ne_zero.mpr fun k => by rw [k, add_zero] at e; exact h.ne (Subtype.ext e)
    obtain ⟨σ, hσ, K⟩ := this.mpr fun b => by
      cases b
      · refine ⟨h1, fun c' _ => ?_⟩
        cases c'
        · change z + ((x : Ordinal.{u}) - x) ≤ z; rw [Ordinal.sub_self, add_zero]
        · exact h2
      · refine ⟨?_, fun c' l => ?_⟩
        · change (x' : Ordinal.{u}) ≤ z'; rw [← e]; exact (add_le_add_left h1 _).trans h2
        · cases c'
          · exact absurd l (not_le.mpr h)
          · change z' + ((x' : Ordinal.{u}) - x') ≤ z'; rw [Ordinal.sub_self, add_zero]
    exact ⟨σ, hσ, K false, K true⟩

/-! ### The two relations -/

/-- **The pair x ≤ x' is as easy to move as the pair y ≤ y'**: wherever a mover puts y and y', not below x, there is room for x and x' too. -/
def Easier (x x' y y' : Iio α) : Prop := ∀ z z' : Ordinal.{u}, (x : Ordinal.{u}) ≤ z → (∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ σ y = z ∧ σ y' ≤ z') →
  ∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ σ x = z ∧ σ x' ≤ z'

theorem into_iff {x x' : Iio α} (h : x ≤ x') {z z' : Ordinal.{u}} : (∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ σ x = z ∧ σ x' ≤ z') ↔ (x : Ordinal.{u}) ≤ z ∧ z + (x' - x) ≤ z' := by
  constructor
  · rintro ⟨σ, hσ, rfl, k⟩; exact ⟨mover_ge hσ _, (mover_gap hσ h).trans k⟩
  · rintro ⟨h1, h2⟩
    rcases h.lt_or_eq with h | rfl
    · obtain ⟨σ, hσ, a, b⟩ := (move_two h).mpr ⟨h1, le_rfl⟩
      exact ⟨σ, hσ, a, b.trans_le h2⟩
    · obtain ⟨σ, hσ, a⟩ := (move_iff (κ := Unit) (fun _ => x) (fun _ => z)).mpr fun _ => ⟨h1, fun _ _ => by rw [Ordinal.sub_self, add_zero]⟩
      rw [Ordinal.sub_self, add_zero] at h2
      exact ⟨σ, hσ, a (), (a ()).trans_le h2⟩

/-- **It compares the distances.** -/
theorem easier_iff {x x' y y' : Iio α} (h : x ≤ x') (k : y ≤ y') : Easier x x' y y' ↔ (x' : Ordinal.{u}) - x ≤ y' - y := by
  constructor
  · intro H
    have := (into_iff h).mp (H (max x y) (max x y + (y' - y)) (le_max_left _ _) ((into_iff k).mpr ⟨le_max_right _ _, le_rfl⟩))
    exact (add_le_add_iff_left _).mp this.2
  · intro l z z' hz M
    exact (into_iff h).mpr ⟨hz, (add_le_add_right l _).trans ((into_iff k).mp M).2⟩

/-- **y is tight over x**: x can go to each point below y while y stays. -/
def Tight (x y : Iio α) : Prop := x < y ∧ ∀ z : Iio α, x ≤ z → z < y → ∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ σ x = z ∧ σ y = y

theorem lt_add_pw (x ε : Ordinal.{u}) : x < x + ω ^ ε := lt_add_of_pos_right _ (pw_pos _)

theorem tight_iff {x y : Iio α} : Tight x y ↔ ∃ ε : Ordinal.{u}, (y : Ordinal.{u}) = x + ω ^ ε := by
  constructor
  · rintro ⟨h, H⟩
    have e : (x : Ordinal.{u}) + (y - x) = y := Ordinal.add_sub_cancel_of_le h.le
    have ne : (y : Ordinal.{u}) - x ≠ 0 := fun k => by rw [k, add_zero] at e; exact h.ne (Subtype.ext e)
    have P : Ordinal.IsPrincipal (· + ·) ((y : Ordinal.{u}) - x) := by
      intro a b ha hb
      have lt : (x : Ordinal.{u}) + a < y := by
        have := (add_lt_add_iff_left (x : Ordinal.{u})).mpr ha
        rwa [e] at this
      have := ((move_two h).mp (H ⟨x + a, lt.trans y.2⟩ (Subtype.coe_le_coe.mp le_self_add) (Subtype.coe_lt_coe.mp lt))).2
      have k : a + ((y : Ordinal.{u}) - x) ≤ y - x := by
        rw [← add_le_add_iff_left (x : Ordinal.{u}), ← add_assoc, e]; exact this
      exact ((add_lt_add_iff_left a).mpr hb).trans_le k
    rcases isPrincipal_add_iff_zero_or_omega0_opow.mp P with k | ⟨ε, k⟩
    · exact absurd k ne
    · exact ⟨ε, by rw [← e, ← k]⟩
  · rintro ⟨ε, h⟩
    have l : x < y := Subtype.coe_lt_coe.mp (h ▸ lt_add_pw _ _)
    refine ⟨l, fun z hz zy => (move_two l).mpr ⟨hz, ?_⟩⟩
    have e : (x : Ordinal.{u}) + (z - x) = z := Ordinal.add_sub_cancel_of_le hz
    have d : (y : Ordinal.{u}) - x = ω ^ ε := by rw [h, Ordinal.add_sub_cancel]
    have lt : (z : Ordinal.{u}) - x < ω ^ ε := by
      have : (z : Ordinal.{u}) < y := zy
      rw [← e, h] at this; exact (add_lt_add_iff_left _).mp this
    rw [d, ← e, add_assoc, pw_absorb lt le_rfl, ← h]

/-! ### The closure -/

/-- **z is the first point where x cannot go if y stays.** -/
def Stop (x y z : Iio α) : Prop := IsLeast {z : Iio α | x ≤ z ∧ z ≤ y ∧ ¬ ∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ σ x = z ∧ σ y = y} z

/-- **Closed sets of points.** -/
def Cl (S : Set (Iio α)) : Prop := ∀ x ∈ S, ∀ y ∈ S, x < y → ∀ z, Stop x y z → z ∈ S

theorem sub_pos' {x y : Ordinal.{u}} (h : x < y) : y - x ≠ 0 := fun k => by
  have e := Ordinal.add_sub_cancel_of_le h.le
  rw [k, add_zero] at e; exact h.ne e

/-- The number of the stop. -/
noncomputable def stp (x y : Ordinal.{u}) : Ordinal.{u} := x + ω ^ log ω (y - x)

theorem stp_le {x y : Ordinal.{u}} (h : x < y) : stp x y ≤ y := by
  rw [stp]
  exact (add_le_add_right (opow_log_le_self ω (sub_pos' h)) _).trans (Ordinal.add_sub_cancel_of_le h.le).le

theorem stop_iff {x y z : Iio α} (h : x < y) : Stop x y z ↔ (z : Ordinal.{u}) = stp x y := by
  have e : (x : Ordinal.{u}) + (y - x) = y := Ordinal.add_sub_cancel_of_le h.le
  have L : IsLeast {z : Iio α | x ≤ z ∧ z ≤ y ∧ ¬ ∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ σ x = z ∧ σ y = y} ⟨stp x y, (stp_le h).trans_lt y.2⟩ := by
    refine ⟨⟨Subtype.coe_le_coe.mp le_self_add, stp_le h, fun M => ?_⟩, fun z ⟨h1, h2, h3⟩ => ?_⟩
    · have := ((move_two h).mp M).2
      change x + ω ^ log ω ((y : Ordinal.{u}) - x) + (y - x) ≤ y at this
      rw [add_assoc] at this
      conv_rhs at this => rw [← e]
      have := add_le_right_iff_mul_omega0_le.mp ((add_le_add_iff_left _).mp this)
      rw [← opow_succ] at this
      exact absurd (lt_opow_succ_log_self one_lt_omega0 _) (not_lt.mpr this)
    · refine not_lt.mp fun l => h3 ((move_two h).mpr ⟨h1, ?_⟩)
      have e' : (x : Ordinal.{u}) + (z - x) = z := Ordinal.add_sub_cancel_of_le h1
      have lt : (z : Ordinal.{u}) - x < ω ^ log ω ((y : Ordinal.{u}) - x) := by
        have : (z : Ordinal.{u}) < stp x y := l
        rw [← e', stp] at this; exact (add_lt_add_iff_left _).mp this
      rw [← e', add_assoc, pw_absorb lt (opow_log_le_self ω (sub_pos' h)), e]
  constructor
  · intro H; exact congrArg Subtype.val (H.unique L)
  · intro H
    have : z = ⟨stp x y, (stp_le h).trans_lt y.2⟩ := Subtype.ext H
    rw [this]; exact L

theorem cl_iff {S : Set (Iio α)} : Cl S ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ h : x < y, (⟨stp x y, (stp_le h).trans_lt y.2⟩ : Iio α) ∈ S := by
  refine forall₄_congr fun x _ y _ => ⟨fun H h => H h _ ((stop_iff h).mpr rfl), fun H h z hz => ?_⟩
  have : z = ⟨stp x y, (stp_le h).trans_lt y.2⟩ := Subtype.ext ((stop_iff h).mp hz)
  rw [this]; exact H h

/-- The intersection of closed sets is closed. -/
theorem cl_inter {F : Set (Set (Iio α))} (H : ∀ S ∈ F, Cl S) : Cl (⋂₀ F) := fun x hx y hy l z hz S hS => H S hS x (hx S hS) y (hy S hS) l z hz

/-- The next point is tight. -/
theorem stp_pw (x ε : Ordinal.{u}) : stp x (x + ω ^ ε) = x + ω ^ ε := by rw [stp, Ordinal.add_sub_cancel, log_opow one_lt_omega0]

end

/-! ### Sets of partial sums -/

/-- The sum of the first i powers. -/
noncomputable def ps (a : Ordinal.{u}) (L : List Ordinal.{u}) (i : ℕ) : Ordinal.{u} := a + sm id (L.take i)

theorem ps_zero (a : Ordinal.{u}) (L : List Ordinal.{u}) : ps a L 0 = a := by simp [ps, sm]

theorem ps_cons (a ε : Ordinal.{u}) (L : List Ordinal.{u}) (i : ℕ) : ps a (ε :: L) (i+1) = ps (a + ω ^ ε) L i := by
  rw [ps, List.take_succ_cons, sm, ← add_assoc]; rfl

theorem ps_succ : ∀ (a : Ordinal.{u}) (L : List Ordinal.{u}) (i : ℕ) (h : i < L.length), ps a L (i+1) = ps a L i + ω ^ L[i]
  | a, [], i, h => absurd h (Nat.not_lt_zero _)
  | a, ε :: L, 0, _ => by rw [ps_cons, ps_zero, ps_zero]; rfl
  | a, ε :: L, i+1, h => by rw [ps_cons, ps_succ _ L i (Nat.lt_of_succ_lt_succ h), ps_cons]; rfl

theorem ps_lt {a : Ordinal.{u}} {L : List Ordinal.{u}} {i j : ℕ} (h : i < j) (hj : j ≤ L.length) : ps a L i < ps a L j := by
  induction j, h using Nat.le_induction with
  | base => rw [ps_succ _ _ _ hj]; exact lt_add_pw _ _
  | succ j h ih => exact (ih (by omega)).trans (by rw [ps_succ _ _ _ hj]; exact lt_add_pw _ _)

/-- **Partial sums are closed**: the stop between two of them is one of them. -/
theorem stp_ps : ∀ (L : List Ordinal.{u}) (a : Ordinal.{u}) (i j : ℕ), i < j → j ≤ L.length → ∃ k ≤ j, i < k ∧ stp (ps a L i) (ps a L j) = ps a L k
  | [], _, _, _, h, h' => by simp at h'; omega
  | ε :: L, a, i+1, j, h, h' => by
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨k, h1, h2, h3⟩ := stp_ps L (a + ω ^ ε) i j (by omega) (by simpa using h')
    exact ⟨k+1, by omega, by omega, by rw [ps_cons, ps_cons, ps_cons]; exact h3⟩
  | ε :: L, a, 0, j, h, h' => by
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have h' : j ≤ L.length := by simpa using h'
    rw [ps_zero]
    -- the rest
    have e : ps a (ε :: L) (j+1) - a = ω ^ ε + (ps (a + ω ^ ε) L j - (a + ω ^ ε)) := by
      rw [ps_cons]
      have : ps (a + ω ^ ε) L j = a + (ω ^ ε + sm id (L.take j)) := by rw [ps, add_assoc]
      rw [this, Ordinal.add_sub_cancel, ← add_assoc, Ordinal.add_sub_cancel]
    rcases Nat.eq_zero_or_pos j with rfl | jp
    · refine ⟨1, le_rfl, one_pos, ?_⟩
      rw [ps_cons, ps_zero, stp_pw]
    have l := ps_lt (a := a + ω ^ ε) jp h'
    rw [ps_zero] at l
    set r := ps (a + ω ^ ε) L j - (a + ω ^ ε) with hr
    have r0 : r ≠ 0 := sub_pos' l
    by_cases c : ω ^ (Order.succ ε) ≤ r
    · obtain ⟨k, h1, h2, h3⟩ := stp_ps L (a + ω ^ ε) 0 j jp h'
      refine ⟨k+1, by omega, by omega, ?_⟩
      rw [ps_zero, stp, ← hr] at h3
      rw [ps_cons a ε L k, ← h3, stp, e, pw_absorb ((opow_lt_opow_iff_right one_lt_omega0).mpr (Order.lt_succ ε)) c, add_assoc]
      congr 1
      refine (pw_absorb ((opow_lt_opow_iff_right one_lt_omega0).mpr ?_) le_rfl).symm
      exact Order.succ_le_iff.mp ((opow_le_iff_le_log one_lt_omega0 r0).mp c)
    · refine ⟨1, by omega, one_pos, ?_⟩
      have lg : log ω (ω ^ ε + r) = ε := by
        refine le_antisymm ?_ ((opow_le_iff_le_log one_lt_omega0 (by have := pw_pos ε; exact (this.trans_le le_self_add).ne')).mp le_self_add)
        refine Order.lt_succ_iff.mp ((lt_opow_iff_log_lt one_lt_omega0 (by have := pw_pos ε; exact (this.trans_le le_self_add).ne')).mp ?_)
        exact isPrincipal_add_omega0_opow _ ((opow_lt_opow_iff_right one_lt_omega0).mpr (Order.lt_succ ε)) (not_le.mp c)
      rw [stp, e, lg, ps_cons, ps_zero]

section
variable {α : Ordinal.{u}}

/-- The points of α that are partial sums. -/
def Pt (a : Ordinal.{u}) (L : List Ordinal.{u}) : Set (Iio α) := {z | ∃ i ≤ L.length, (z : Ordinal.{u}) = ps a L i}

theorem pt_cl (a : Ordinal.{u}) (L : List Ordinal.{u}) : Cl (Pt (α := α) a L) := by
  refine cl_iff.mpr ?_
  rintro x ⟨i, hi, ex⟩ y ⟨j, hj, ey⟩ h
  have ij : i < j := by
    by_contra c
    rcases (not_lt.mp c).lt_or_eq with c | c
    · exact absurd h (not_lt.mpr (Subtype.coe_le_coe.mp (by rw [ex, ey]; exact (ps_lt c hi).le)))
    · exact absurd h (not_lt.mpr (Subtype.coe_le_coe.mp (by rw [ex, ey, c])))
  obtain ⟨k, k1, -, k3⟩ := stp_ps L a i j ij hj
  exact ⟨k, k1.trans hj, by rw [← k3, ← ex, ← ey]⟩

theorem pt_fin (a : Ordinal.{u}) (L : List Ordinal.{u}) : (Pt (α := α) a L).Finite := by
  refine Set.Finite.of_finite_image (f := Subtype.val) (((Set.finite_Iic L.length).image (ps a L)).subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨z, ⟨i, hi, e⟩, rfl⟩
  exact ⟨i, hi, e.symm⟩

/-- **A finite set is closed iff each point is tight over the one before it.** -/
theorem cl_tuple {n : ℕ} {x : Fin n → Iio α} (hx : StrictMono x) : Cl (Set.range x) ↔ ∀ i (h : i + 1 < n), Tight (x ⟨i, by omega⟩) (x ⟨i+1, h⟩) := by
  constructor
  · intro H i h
    have l : x ⟨i, by omega⟩ < x ⟨i+1, h⟩ := hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    obtain ⟨⟨k, hk⟩, e⟩ := cl_iff.mp H _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ l
    have e := congrArg Subtype.val e
    have a : x ⟨i, by omega⟩ < x ⟨k, hk⟩ := Subtype.coe_lt_coe.mp (by rw [e]; exact lt_add_pw _ _)
    have b : x ⟨k, hk⟩ ≤ x ⟨i+1, h⟩ := Subtype.coe_le_coe.mp (by rw [e]; exact stp_le l)
    have a := hx.lt_iff_lt.mp a
    have b := hx.le_iff_le.mp b
    have : k = i + 1 := le_antisymm b (Nat.succ_le_of_lt a)
    subst this
    exact tight_iff.mpr ⟨_, e⟩
  · intro H
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rintro _ ⟨i, -⟩; exact i.elim0
    choose ε hε using fun (i : ℕ) (h : i + 1 < n) => tight_iff.mp (H i h)
    let L : List Ordinal.{u} := List.ofFn fun i : Fin (n-1) => ε i.val (by have := i.2; omega)
    have len : L.length = n - 1 := List.length_ofFn
    have key : ∀ i (h : i < n), (x ⟨i, h⟩ : Ordinal.{u}) = ps (x ⟨0, hn⟩) L i := by
      intro i
      induction i with
      | zero => intro _; rw [ps_zero]
      | succ i ih =>
        intro h
        rw [hε i h, ps_succ _ _ _ (by omega), ih]
        simp [L]
    have : Set.range x = Pt (x ⟨0, hn⟩ : Ordinal.{u}) L := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i.val, by have := i.2; omega, key _ i.2⟩
      · rintro ⟨i, hi, e⟩; exact ⟨⟨i, by omega⟩, Subtype.ext ((key i (by omega)).trans e.symm)⟩
    rw [this]; exact pt_cl _ _

/-- A finite set of points lies among finitely many partial sums that end at its last point. -/
theorem exists_sums (F : Finset (Iio α)) (hF : F.Nonempty) : ∃ (a : Ordinal.{u}) (L : List Ordinal.{u}), ps a L L.length = (F.max' hF : Iio α) ∧ ∀ z ∈ F, z ∈ Pt a L := by
  classical
  induction F using Finset.induction_on_max with
  | empty => exact absurd hF (by simp)
  | insert y F lt ih =>
    rcases F.eq_empty_or_nonempty with rfl | hne
    · refine ⟨y, [], by simp [ps, sm], fun z hz => ?_⟩
      have : z = y := by simpa using hz
      exact ⟨0, le_rfl, by rw [this, ps_zero]⟩
    · obtain ⟨a, L, e, H⟩ := ih hne
      have m : (insert y F).max' hF = y := by
        refine le_antisymm (Finset.max'_le _ _ _ fun z hz => ?_) (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
        rcases Finset.mem_insert.mp hz with rfl | hz
        exacts [le_rfl, (lt z hz).le]
      obtain ⟨L', hL'⟩ := exists_sum ((y : Ordinal.{u}) - (F.max' hne : Iio α))
      have k : ps a (L ++ L') (L ++ L').length = y := by
        have app : ∀ l l' : List Ordinal.{u}, sm id (l ++ l') = sm id l + sm id l' := fun l l' => by
          induction l with
          | nil => exact (zero_add _).symm
          | cons a l ih => rw [List.cons_append, sm, sm, ih, add_assoc]
        rw [ps, List.take_length, app, ← add_assoc, hL']
        rw [ps, List.take_length] at e
        rw [e]
        exact Ordinal.add_sub_cancel_of_le (lt _ (Finset.max'_mem _ _)).le
      refine ⟨a, L ++ L', by rw [m]; exact k, fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨_, le_rfl, k.symm⟩
      · obtain ⟨i, hi, ei⟩ := H z hz
        exact ⟨i, by rw [List.length_append]; omega, by rw [ei, ps, ps, List.take_append_of_le_length hi]⟩

/-- **Every finite set lies in a least closed set, which is finite.** -/
theorem exists_hull (F : Set (Iio α)) (hF : F.Finite) : ∃ S : Set (Iio α), S.Finite ∧ Cl S ∧ F ⊆ S ∧ ∀ S', Cl S' → F ⊆ S' → S ⊆ S' := by
  refine ⟨⋂₀ {S | Cl S ∧ F ⊆ S}, ?_, cl_inter fun S hS => hS.1, fun z hz S hS => hS.2 hz, fun S' h1 h2 => Set.sInter_subset_of_mem ⟨h1, h2⟩⟩
  rcases F.eq_empty_or_nonempty with rfl | ne
  · refine (Set.finite_empty).subset (Set.sInter_subset_of_mem ⟨?_, Set.empty_subset _⟩)
    exact fun x hx => absurd hx (Set.notMem_empty _)
  · obtain ⟨a, L, -, H⟩ := exists_sums hF.toFinset (by simpa using ne)
    exact (pt_fin a L).subset (Set.sInter_subset_of_mem ⟨pt_cl a L, fun z hz => H z (by simpa using hz)⟩)

end

end LogicUnity.CrossRepo.MainBenchMrp
