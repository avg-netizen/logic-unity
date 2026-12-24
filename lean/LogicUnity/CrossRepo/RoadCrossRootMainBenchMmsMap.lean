import LogicUnity.CrossRepo.RoadCrossRootMainBenchMmsNo

/-!
# How far a point can go with maps that respect ω·ξ

* `Lwd y`: y, with k + 1 also k, with ω·p also p. A finite set (`low_finite`). `Hld y`: the points ω^i·d, d in `Lwd y`. Every map that keeps y keeps them (`held_fix`).
* `bld`: a map from a map ρ that is already good below x: it takes x to z.
* `far`: **let x be no multiple of ω, x ≤ z, and no point with ω·v = v between x and Λ, z < Λ. Then some map of all ordinals takes x to z, and it keeps every v for which no point of `Hld v` lies between x and z.**
* `go_far`: so x can go to z while y stays.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb Right sm_lt)

set_option autoImplicit false
universe u

/-! ### Points that are kept with y -/

/-- y, and with k + 1 also k, with ω·p also p. -/
inductive Lwd (y : Ordinal.{u}) : Ordinal.{u} → Prop
  | base : Lwd y y
  | pred {k : Ordinal.{u}} : Lwd y (k + 1) → Lwd y k
  | div {p : Ordinal.{u}} : Lwd y (ω * p) → Lwd y p

/-- The multiples ω^i·d of these. -/
def Hld (y f : Ordinal.{u}) : Prop := ∃ (d : Ordinal.{u}) (i : ℕ), Lwd y d ∧ f = (fun x => ω * x)^[i] d

section
variable {y f p k : Ordinal.{u}}

theorem Lwd.trans {d e : Ordinal.{u}} (h : Lwd y d) (h' : Lwd d e) : Lwd y e := by
  induction h' with
  | base => exact h
  | pred _ ih => exact ih.pred
  | div _ ih => exact ih.div

theorem Lwd.le {d : Ordinal.{u}} (h : Lwd y d) : d ≤ y := by
  induction h with
  | base => exact le_rfl
  | pred _ ih => exact le_self_add.trans ih
  | div _ ih => exact (le_om _).trans ih

theorem Lwd.held {d : Ordinal.{u}} (h : Lwd y d) : Hld y d := ⟨d, 0, h, rfl⟩

theorem Hld.mul (h : Hld y f) : Hld y (ω * f) := by
  obtain ⟨d, i, h, rfl⟩ := h
  exact ⟨d, i + 1, h, (Function.iterate_succ_apply' _ _ _).symm⟩

theorem Hld.pred (h : Hld y (k + 1)) : Hld y k := by
  obtain ⟨d, i, h, e⟩ := h
  cases i with
  | zero => exact (Lwd.pred (by rw [e]; exact h)).held
  | succ i => rw [Function.iterate_succ_apply'] at e; exact absurd e.symm (om_succ _ _)

theorem Hld.div (h : Hld y (ω * p)) : Hld y p := by
  obtain ⟨d, i, h, e⟩ := h
  cases i with
  | zero => exact (Lwd.div (by rw [e]; exact h)).held
  | succ i => rw [Function.iterate_succ_apply'] at e; exact ⟨d, i, h, (mul_right_inj' omega0_ne_zero).mp e⟩

theorem Hld.sub (j : ℕ) (h : Hld y (k + j)) : Hld y k := by
  induction j with
  | zero => simpa using h
  | succ j ih => exact ih (Hld.pred (by rwa [Nat.cast_succ, ← add_assoc] at h))

theorem Hld.trans {e : Ordinal.{u}} (h : Hld y f) (h' : Hld f e) : Hld y e := by
  obtain ⟨d, i, h', rfl⟩ := h'
  have : Hld y d := by
    induction h' with
    | base => exact h
    | pred _ ih => exact ih.pred
    | div _ ih => exact ih.div
  induction i with
  | zero => exact this
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.mul

theorem held_self (y : Ordinal.{u}) : Hld y y := Lwd.base.held

/-- The floor. -/
theorem held_floor (p : Ordinal.{u}) (i : ℕ) : Hld (ω * p + i) p := ((held_self _).sub i).div

theorem low_finite (y : Ordinal.{u}) : {d | Lwd y d}.Finite := by
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    have : {d | Lwd y d} ⊆ {y} ∪ (⋃ k ∈ {k | k + 1 = y}, {d | Lwd k d}) ∪ ⋃ p ∈ {p | ω * p = y ∧ p < y}, {d | Lwd p d} := by
      intro d h
      induction h with
      | base => exact Or.inl (Or.inl rfl)
      | @pred k _ ih' =>
        rcases ih' with (e | h) | h
        · exact Or.inl (Or.inr (Set.mem_biUnion (show k ∈ {k | k + 1 = y} from e) Lwd.base))
        · obtain ⟨q, hq, h⟩ := Set.mem_iUnion₂.mp h; exact Or.inl (Or.inr (Set.mem_biUnion hq (Lwd.pred h)))
        · obtain ⟨q, hq, h⟩ := Set.mem_iUnion₂.mp h; exact Or.inr (Set.mem_biUnion hq (Lwd.pred h))
      | @div p _ ih' =>
        rcases ih' with (e | h) | h
        · have e : ω * p = y := e
          rcases ((le_om p).trans_eq e).eq_or_lt with rfl | l
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Set.mem_biUnion (show p ∈ {p | ω * p = y ∧ p < y} from ⟨e, l⟩) Lwd.base)
        · obtain ⟨q, hq, h⟩ := Set.mem_iUnion₂.mp h; exact Or.inl (Or.inr (Set.mem_biUnion hq (Lwd.div h)))
        · obtain ⟨q, hq, h⟩ := Set.mem_iUnion₂.mp h; exact Or.inr (Set.mem_biUnion hq (Lwd.div h))
    refine Set.Finite.subset ((Set.finite_singleton y).union (Set.Finite.biUnion ?_ fun k (hk : k + 1 = y) => ih k (hk ▸ lt_add_of_pos_right _ zero_lt_one)) |>.union (Set.Finite.biUnion ?_ fun p hp => ih p hp.2)) this
    · exact Set.Subsingleton.finite fun a (ha : a + 1 = y) b (hb : b + 1 = y) => Order.succ_injective (ha.trans hb.symm)
    · exact Set.Subsingleton.finite fun a ha b hb => (mul_right_inj' omega0_ne_zero).mp (ha.1.trans hb.1.symm)

/-- The points with ω·x = x below y lie below `Lwd y`. -/
theorem low_ge {d l : Ordinal.{u}} (hl : ω * l = l) (h : Lwd y d) (le : l ≤ y) : l ≤ d := by
  induction h with
  | base => exact le
  | @pred k _ ih =>
    rcases ih.eq_or_lt with e | e
    · exact absurd (hl.trans e) (om_succ _ _)
    · exact Order.lt_succ_iff.mp e
  | @div p _ ih => rw [← hl] at ih; exact (mul_le_mul_iff_right₀ omega0_pos).mp ih

theorem normal_om : Order.IsNormal fun x : Ordinal.{u} => ω * x := isNormal_mul_right omega0_pos

/-- Only finitely many of the points ω^i·d are at most y. -/
theorem held_finite (y : Ordinal.{u}) : {f | Hld y f ∧ f ≤ y}.Finite := by
  have : {f | Hld y f ∧ f ≤ y} ⊆ ⋃ d ∈ {d | Lwd y d}, {f | (∃ i : ℕ, f = (fun x => ω * x)^[i] d) ∧ f ≤ y} := by
    rintro f ⟨⟨d, i, h, e⟩, l⟩; exact Set.mem_biUnion (show d ∈ {d | Lwd y d} from h) ⟨⟨i, e⟩, l⟩
  refine ((low_finite y).biUnion fun d (hd : Lwd y d) => ?_).subset this
  have mono : Monotone fun i : ℕ => (fun x : Ordinal.{u} => ω * x)^[i] d := monotone_nat_of_le_succ fun i => by
    rw [Function.iterate_succ_apply']; exact le_om _
  by_cases q : ∀ i : ℕ, (fun x : Ordinal.{u} => ω * x)^[i] d ≤ y
  · have l1 : nfp (fun x : Ordinal.{u} => ω * x) d ≤ y := nfp_le q
    have fx : ω * nfp (fun x : Ordinal.{u} => ω * x) d = nfp (fun x : Ordinal.{u} => ω * x) d := Ordinal.nfp_fp normal_om d
    have e : nfp (fun x : Ordinal.{u} => ω * x) d = d := le_antisymm (low_ge fx hd l1) (le_nfp _ _)
    rw [e] at fx
    refine (Set.finite_singleton d).subset ?_
    rintro f ⟨⟨i, rfl⟩, -⟩
    exact Function.iterate_fixed fx i
  · push Not at q
    obtain ⟨n, hn⟩ := q
    refine ((Set.finite_Iio n).image fun i : ℕ => (fun x : Ordinal.{u} => ω * x)^[i] d).subset ?_
    rintro f ⟨⟨i, rfl⟩, l⟩
    refine ⟨i, Set.mem_Iio.mpr (not_le.mp fun k => ?_), rfl⟩
    exact absurd ((hn.trans_le (mono k)).trans_le l) (lt_irrefl _)

/-- **Every map that keeps y keeps the points of `Hld y`**, for both classes. -/
theorem held_fix {α : Ordinal.{u}} {σ : Iio α → Ordinal.{u}} (hσ : Mover σ) (r : ∀ x y : Iio α, ω * (x : Ordinal.{u}) = y → x ≠ y → ω * σ x = σ y) {y : Iio α} (e : σ y = y) {f : Iio α} (h : Hld (y : Ordinal.{u}) f) : σ f = f := by
  have low : ∀ d, Lwd (y : Ordinal.{u}) d → ∀ l : d < α, σ ⟨d, l⟩ = d := by
    intro d h
    induction h with
    | base => intro _; exact e
    | @pred k h ih =>
      intro l
      have l' : k + 1 < α := h.le.trans_lt y.2
      have a := hσ (show (⟨k, l⟩ : Iio α) < ⟨k + 1, l'⟩ from Subtype.coe_lt_coe.mp (lt_add_of_pos_right _ zero_lt_one))
      rw [ih l'] at a
      exact le_antisymm (Order.lt_succ_iff.mp a) (mover_ge hσ ⟨k, l⟩)
    | @div p h ih =>
      intro l
      have l' : ω * p < α := h.le.trans_lt y.2
      by_cases q : (⟨p, l⟩ : Iio α) = ⟨ω * p, l'⟩
      · rw [q, ih l']; exact (congrArg Subtype.val q).symm
      · have := r _ _ rfl q
        rw [ih l'] at this
        exact (mul_right_inj' omega0_ne_zero).mp this
  obtain ⟨d, i, hd, ef⟩ := h
  have key : ∀ i : ℕ, ∀ l : (fun x : Ordinal.{u} => ω * x)^[i] d < α, σ ⟨_, l⟩ = (fun x : Ordinal.{u} => ω * x)^[i] d := by
    intro i
    induction i with
    | zero => exact low d hd
    | succ i ih =>
      intro l
      have es : (fun x : Ordinal.{u} => ω * x)^[i+1] d = ω * (fun x : Ordinal.{u} => ω * x)^[i] d := Function.iterate_succ_apply' _ _ _
      have l' : (fun x : Ordinal.{u} => ω * x)^[i] d < α := ((le_om _).trans_eq es.symm).trans_lt l
      by_cases q : (⟨_, l'⟩ : Iio α) = ⟨_, l⟩
      · rw [← q, ih l']
        exact congrArg Subtype.val q
      · have := r _ _ es.symm q
        rw [← this, ih l', es]
  have l := f.2
  have : f = ⟨(fun x : Ordinal.{u} => ω * x)^[i] d, ef ▸ l⟩ := Subtype.ext ef
  rw [this]; exact key i _

end

/-! ### Building maps -/

/-- A map of all ordinals that respects ω·ξ. -/
structure OHom (τ : Ordinal.{u} → Ordinal.{u}) : Prop where
  strict : StrictMono τ
  mul : ∀ v, τ (ω * v) = ω * τ v

theorem hom_id : OHom (fun v : Ordinal.{u} => v) := ⟨strictMono_id, fun _ => rfl⟩

theorem floor_lt {q a : Ordinal.{u}} (h : a < ω * (q + 1)) (h' : ω * q ≤ a) : ∃ m : ℕ, a = ω * q + m := by
  obtain ⟨r, rfl⟩ := exists_add_of_le h'
  rw [mul_add, mul_one] at h
  obtain ⟨m, rfl⟩ := lt_omega0.mp ((add_lt_add_iff_left _).mp h)
  exact ⟨m, rfl⟩

theorem exists_floor (a : Ordinal.{u}) : ∃ (q : Ordinal.{u}) (m : ℕ), a = ω * q + m := by
  obtain ⟨m, hm⟩ := lt_omega0.mp (Ordinal.mod_lt a omega0_ne_zero)
  exact ⟨a / ω, m, by rw [← hm, Ordinal.div_add_mod]⟩

theorem add_lt_om {p c : Ordinal.{u}} (h : p < c) (m : ℕ) : ω * p + m < ω * c :=
  lt_of_lt_of_le ((add_lt_add_iff_left _).mpr (natCast_lt_omega0 m)) (by
    calc ω * p + ω = ω * (p + 1) := by rw [mul_add, mul_one]
      _ ≤ _ := mul_le_mul_right (Order.succ_le_of_lt h) _)

theorem add_lt_om' {a c : Ordinal.{u}} (h : a < ω * c) (m : ℕ) : a + m < ω * c := by
  obtain ⟨q, n, rfl⟩ := exists_floor a
  have : q < c := by
    have := (le_self_add).trans_lt h
    exact (mul_lt_mul_iff_right₀ omega0_pos).mp this
  rw [add_assoc, ← Nat.cast_add]; exact add_lt_om this _

theorem floor_eq {p q : Ordinal.{u}} {m n : ℕ} (h : ω * p + m = ω * q + n) : p = q ∧ m = n := by
  have key {p q : Ordinal.{u}} {m n : ℕ} (h : ω * p + (m : Ordinal.{u}) = ω * q + n) : p ≤ q := not_lt.mp fun l => absurd ((add_lt_om l n).trans_le (le_self_add.trans_eq h)) (lt_irrefl _)
  obtain rfl := le_antisymm (key h) (key h.symm)
  exact ⟨rfl, by exact_mod_cast (add_right_inj _).mp h⟩

section Build
open Classical in
/-- **The map that takes x to z**, given a map ρ below x: x + j goes to z + j, and ω·p + i above goes to ω·τ(p) + i, below Λ. -/
noncomputable def bld (ρ : Ordinal.{u} → Ordinal.{u}) (x z L : Ordinal.{u}) (v : Ordinal.{u}) : Ordinal.{u} :=
  if v < x then ρ v else if L ≤ v then v else if v / ω = x / ω then z + (v - x) else if _h : v / ω < v then ω * bld ρ x z L (v / ω) + v % ω else v
termination_by v
decreasing_by assumption

variable {ρ : Ordinal.{u} → Ordinal.{u}} {x z L q : Ordinal.{u}} {m : ℕ}

theorem fl_div (p : Ordinal.{u}) (i : ℕ) : (ω * p + i) / ω = p := by rw [Ordinal.mul_add_div _ omega0_ne_zero, Ordinal.div_eq_zero_of_lt (natCast_lt_omega0 i), add_zero]
theorem fl_mod (p : Ordinal.{u}) (i : ℕ) : (ω * p + i) % ω = i := by rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (natCast_lt_omega0 i)]

theorem bld_low {v : Ordinal.{u}} (h : v < x) : bld ρ x z L v = ρ v := by rw [bld, if_pos h]
theorem bld_top {v : Ordinal.{u}} (xL : x < L) (h : L ≤ v) : bld ρ x z L v = v := by rw [bld, if_neg (not_lt.mpr (xL.le.trans h)), if_pos h]

variable (hL : ω * L = L) (ex : x = ω * q + (m + 1 : ℕ)) (xL : x < L) (mv : ∀ v, x ≤ v → v < L → v < ω * v)
include hL ex xL

omit ex xL in
theorem lim_L {a : Ordinal.{u}} (h : a < L) (j : ℕ) : a + j < L := by rw [← hL] at h ⊢; exact add_lt_om' h j

theorem bld_at (j : ℕ) : bld ρ x z L (x + j) = z + j := by
  have e : x + (j : Ordinal.{u}) = ω * q + ((m + 1 + j : ℕ) : Ordinal.{u}) := by rw [ex, add_assoc, ← Nat.cast_add]
  have d1 : (x + (j : Ordinal.{u})) / ω = x / ω := by rw [e, fl_div, ex, fl_div]
  rw [bld, if_neg (not_lt.mpr le_self_add), if_neg (not_le.mpr (lim_L hL xL j)), if_pos d1, Ordinal.add_sub_cancel]

include mv

omit hL xL in
theorem bld_up {p : Ordinal.{u}} (i : ℕ) (hp : q + 1 ≤ p) (l : ω * p + i < L) : bld ρ x z L (ω * p + i) = ω * bld ρ x z L p + i := by
  have xl : x < ω * p + i := by
    rw [ex]; exact (add_lt_om (Order.lt_succ_iff.mpr le_rfl |>.trans_le hp : q < p) _).trans_le le_self_add
  have pl : p < ω * p + i := by
    rcases lt_or_ge p x with h | h
    · exact h.trans xl
    · exact (mv p h (((le_om p).trans le_self_add).trans_lt l)).trans_le le_self_add
  have ne : (ω * p + (i : Ordinal.{u})) / ω ≠ x / ω := by
    rw [fl_div, ex, fl_div]; rintro rfl; exact absurd hp (not_le.mpr (lt_add_of_pos_right _ zero_lt_one))
  rw [bld, if_neg (not_lt.mpr xl.le), if_neg (not_le.mpr l), if_neg ne, dif_pos (by rw [fl_div]; exact pl), fl_div, fl_mod]

variable (hρ : OHom ρ) (xz : x ≤ z) (zL : z < L) (h1 : ρ (ω * q + m) < z) (h2 : z < ω * bld ρ x z L (q + 1))

omit hL xL mv in
/-- The four places of a point. -/
theorem places (v : Ordinal.{u}) : v < x ∨ L ≤ v ∨ (∃ j : ℕ, v = x + j) ∨ ∃ (p : Ordinal.{u}) (i : ℕ), q + 1 ≤ p ∧ v = ω * p + i ∧ v < L ∧ x ≤ v := by
  rcases lt_or_ge v x with h | h
  · exact Or.inl h
  rcases le_or_gt L v with h' | h'
  · exact Or.inr (Or.inl h')
  obtain ⟨p, i, e⟩ := exists_floor v
  have pq : q ≤ p := by
    by_contra k
    rw [ex, e] at h
    exact absurd (h.trans_lt ((add_lt_om (not_le.mp k) i).trans_le le_self_add)) (lt_irrefl _)
  rcases pq.eq_or_lt with rfl | k
  · obtain ⟨r, hr⟩ := exists_add_of_le h
    refine Or.inr (Or.inr (Or.inl ⟨i - (m + 1), ?_⟩))
    have le : m + 1 ≤ i := by
      rw [ex, e] at h; exact_mod_cast (add_le_add_iff_left _).mp h
    rw [e, ex, add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' le]
  · exact Or.inr (Or.inr (Or.inr ⟨p, i, Order.succ_le_of_lt k, e, h', h⟩))

include hρ zL h1 in
theorem bld_lt (v : Ordinal.{u}) (h : v < L) : bld ρ x z L v < L := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rcases places ex v with a | a | ⟨j, rfl⟩ | ⟨p, i, hp, rfl, a, b⟩
    · rw [bld_low a]
      refine lt_of_le_of_lt (hρ.strict.monotone ?_) (h1.trans zL)
      rw [ex, Nat.cast_succ, ← add_assoc] at a; exact Order.lt_succ_iff.mp a
    · exact absurd h (not_lt.mpr a)
    · rw [bld_at hL ex xL]; exact lim_L hL zL j
    · rw [bld_up ex mv i hp a]
      have pl : p < ω * p + i := by
        rcases lt_or_ge p x with k | k
        · exact k.trans_le b
        · exact (mv p k (((le_om p).trans le_self_add).trans_lt a)).trans_le le_self_add
      have := ih p pl (pl.trans a)
      conv_rhs => rw [← hL]
      exact add_lt_om this i

include hρ zL h1 h2 in
/-- **The map is strictly increasing and respects ω·ξ.** -/
theorem bld_hom : OHom (bld ρ x z L) := by
  have lowz {v : Ordinal.{u}} (a : v < x) : bld ρ x z L v < z := by
    rw [bld_low a]
    refine lt_of_le_of_lt (hρ.strict.monotone ?_) h1
    rw [ex, Nat.cast_succ, ← add_assoc] at a; exact Order.lt_succ_iff.mp a
  have flr {p : Ordinal.{u}} {i : ℕ} (a : ω * p + i < L) (b : x ≤ ω * p + i) : p < ω * p + i := by
    rcases lt_or_ge p x with k | k
    · exact k.trans_le b
    · exact (mv p k (((le_om p).trans le_self_add).trans_lt a)).trans_le le_self_add
  have key : ∀ v, ∀ w < v, bld ρ x z L w < bld ρ x z L v := by
    intro v
    induction v using WellFoundedLT.induction with
    | ind v ih =>
      intro w l
      rcases places ex v with a | a | ⟨j, rfl⟩ | ⟨p, i, hp, rfl, a, b⟩
      · rw [bld_low a, bld_low (l.trans a)]; exact hρ.strict l
      · rw [bld_top xL a]
        rcases lt_or_ge w L with k | k
        · exact (bld_lt hL ex xL mv hρ zL h1 w k).trans_le a
        · rwa [bld_top xL k]
      · rw [bld_at hL ex xL]
        rcases places ex w with a' | a' | ⟨j', rfl⟩ | ⟨p', i', hp', rfl, a', b'⟩
        · exact (lowz a').trans_le le_self_add
        · exact absurd (l.trans (lim_L hL xL j)) (not_lt.mpr a')
        · rw [bld_at hL ex xL]; exact (add_lt_add_iff_left _).mpr ((add_lt_add_iff_left _).mp l)
        · exfalso
          have : x + (j : Ordinal.{u}) < ω * p' := by
            rw [ex, add_assoc, ← Nat.cast_add]; exact add_lt_om (Order.succ_le_iff.mp hp') _
          exact absurd (l.trans this) (not_lt.mpr le_self_add)
      · have pl := flr a b
        rw [bld_up ex mv i hp a]
        have mono : bld ρ x z L (q + 1) ≤ bld ρ x z L p := by
          rcases hp.eq_or_lt with e | e
          · rw [e]
          · exact (ih p pl _ e).le
        have zlt : ∀ j : ℕ, z + j < ω * bld ρ x z L p := fun j => (add_lt_om' h2 j).trans_le (mul_le_mul_right mono _)
        rcases places ex w with a' | a' | ⟨j', rfl⟩ | ⟨p', i', hp', rfl, a', b'⟩
        · exact ((lowz a').trans (by simpa using zlt 0)).trans_le le_self_add
        · exact absurd (l.trans a) (not_lt.mpr a')
        · rw [bld_at hL ex xL]; exact (zlt j').trans_le le_self_add
        · rw [bld_up ex mv i' hp' a']
          rcases lt_trichotomy p' p with k | rfl | k
          · exact (add_lt_om (ih p pl _ k) i').trans_le le_self_add
          · exact (add_lt_add_iff_left _).mpr ((add_lt_add_iff_left _).mp l)
          · exact absurd (l.trans ((add_lt_om k i).trans_le le_self_add)) (lt_irrefl _)
  refine ⟨fun w v l => key v w l, fun v => ?_⟩
  rcases lt_or_ge (ω * v) x with a | a
  · rw [bld_low a, bld_low ((le_om v).trans_lt a), hρ.mul]
  rcases lt_or_ge v L with b | b
  · have c : ω * v < L := (mulS b).trans_eq hL
    have qv : q < v := by
      by_contra k
      have : ω * v ≤ ω * q := mul_le_mul_right (not_lt.mp k) _
      have h' : ω * q < x := by rw [ex]; exact lt_add_of_pos_right _ (by exact_mod_cast Nat.succ_pos m)
      exact absurd ((a.trans this).trans_lt h') (lt_irrefl _)
    have := bld_up (ρ := ρ) (z := z) ex mv 0 (Order.succ_le_of_lt qv) (by simpa using c)
    simpa using this
  · rw [bld_top xL b, bld_top xL (b.trans (le_om v))]

end Build

/-- **How far x can go.** -/
theorem far {L : Ordinal.{u}} (hL : ω * L = L) : ∀ x : Ordinal.{u}, ∀ (q : Ordinal.{u}) (m : ℕ) (z : Ordinal.{u}), x = ω * q + (m + 1 : ℕ) → x < L → (∀ v, x ≤ v → v < L → v < ω * v) → x ≤ z → z < L →
    ∃ τ : Ordinal.{u} → Ordinal.{u}, OHom τ ∧ (∀ j : ℕ, τ (x + j) = z + j) ∧ (x < z → τ (ω * q + m) + 1 < z) ∧ (∀ (p : Ordinal.{u}) (i : ℕ), q + 1 ≤ p → ω * p + i < L → τ (ω * p + i) = ω * τ p + i) ∧
      (∀ v, L ≤ v → τ v = v) ∧ ∀ v, τ v ≠ v → ∃ f, Hld v f ∧ x ≤ f ∧ f ≤ z := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro q m z ex xL mv xz zL
    obtain ⟨k, n, ez⟩ := exists_floor z
    have xe : x = ω * q + m + 1 := by rw [ex, Nat.cast_succ, add_assoc]
    have qk : q ≤ k := by
      by_contra h
      rw [ex, ez] at xz
      exact absurd (xz.trans_lt ((add_lt_om (not_le.mp h) n).trans_le le_self_add)) (lt_irrefl _)
    have q1x : q + 1 ≤ x := by rw [xe]; exact add_le_add_left ((le_om q).trans le_self_add) 1
    -- what is common to both cases
    have fin (ρ : Ordinal.{u} → Ordinal.{u}) (hρ : OHom ρ) (h1 : ρ (ω * q + m) < z) (h1' : x < z → ρ (ω * q + m) + 1 < z) (h2 : z < ω * bld ρ x z L (q + 1))
        (h3 : ∀ v < x, ρ v ≠ v → ∃ f, Hld v f ∧ x ≤ f ∧ f ≤ z) : ∃ τ : Ordinal.{u} → Ordinal.{u}, OHom τ ∧ (∀ j : ℕ, τ (x + j) = z + j) ∧ (x < z → τ (ω * q + m) + 1 < z) ∧
          (∀ (p : Ordinal.{u}) (i : ℕ), q + 1 ≤ p → ω * p + i < L → τ (ω * p + i) = ω * τ p + i) ∧ (∀ v, L ≤ v → τ v = v) ∧ ∀ v, τ v ≠ v → ∃ f, Hld v f ∧ x ≤ f ∧ f ≤ z := by
      refine ⟨bld ρ x z L, bld_hom hL ex xL mv hρ zL h1 h2, bld_at hL ex xL, fun l => ?_, fun p i hp l => bld_up ex mv i hp l, fun v => bld_top xL, ?_⟩
      · rw [bld_low (by rw [xe]; exact lt_add_of_pos_right _ zero_lt_one)]; exact h1' l
      · intro v
        induction v using WellFoundedLT.induction with
        | ind v ih' =>
          intro ne
          rcases places ex v with a | a | ⟨j, rfl⟩ | ⟨p, i, hp, rfl, a, b⟩
          · rw [bld_low a] at ne; exact h3 v a ne
          · exact absurd (bld_top xL a) ne
          · exact ⟨x, (held_self _).sub j, le_rfl, xz⟩
          · rw [bld_up ex mv i hp a] at ne
            have pl : p < ω * p + i := by
              rcases lt_or_ge p x with k | k
              · exact k.trans_le b
              · exact (mv p k (((le_om p).trans le_self_add).trans_lt a)).trans_le le_self_add
            obtain ⟨f, h, h'⟩ := ih' p pl fun e => ne (by rw [e])
            exact ⟨f, (held_floor p i).trans h, h'⟩
    have lx : ω * q + m < x := by rw [xe]; exact lt_add_of_pos_right _ zero_lt_one
    by_cases caseA : k = q ∨ q + 1 = x
    · refine fin (fun v => v) hom_id (lx.trans_le xz) (fun l => by rwa [← xe]) ?_ fun v _ h => absurd rfl h
      rcases q1x.eq_or_lt with e | l
      · have : bld (fun v => v) x z L (q + 1) = z := by rw [e]; simpa using bld_at (ρ := fun v => v) (z := z) hL ex xL 0
        rw [this]; exact mv z xz zL
      · rw [bld_low l]
        rcases caseA with rfl | h
        · rw [ez]; exact add_lt_om (lt_add_of_pos_right _ zero_lt_one) n
        · exact absurd h l.ne
    · push Not at caseA
      have qk : q < k := lt_of_le_of_ne qk (Ne.symm caseA.1)
      have q1 : q + 1 < x := lt_of_le_of_ne q1x caseA.2
      have kz : ω * k ≤ z := by rw [ez]; exact le_self_add
      have kL : k < L := ((le_om k).trans kz).trans_lt zL
      have big : x ≤ ω * k := by rw [ex]; exact (add_lt_om qk _).le
      obtain ⟨q', m', eq'⟩ := exists_floor q
      -- no point with ω·v = v between q + 1 and Λ
      have mv' : ∀ v, q + 1 ≤ v → v < L → v < ω * v := by
        intro v h l
        rcases (le_om v).eq_or_lt with e | e
        · exfalso
          have : x ≤ v := by rw [e, ex]; exact (add_lt_om (Order.succ_le_iff.mp h) _).le
          exact absurd (mv v this l) (by rw [← e]; exact lt_irrefl _)
        · exact e
      obtain ⟨ρ, hρ, a1, a2, a3, a4, a5⟩ := ih (q + 1) q1 q' m' (k + 1) (by rw [eq', Nat.cast_succ, add_assoc]) (q1.trans xL) mv' (add_le_add_left qk.le 1) (by simpa using lim_L hL kL 1)
      have ρ1 : ρ (q + 1) = k + 1 := by simpa using a1 0
      have k0 : ω * k ≠ k := (mv' k (Order.succ_le_of_lt qk) kL).ne'
      have lim (j : ℕ) : ρ (ω * q + m) + j < ω * k := by
        by_cases sf : ω * q = q
        · -- then x = q + (m + 1)
          rw [sf]
          cases m with
          | zero => exact absurd (by rw [ex, sf]; simp) caseA.2
          | succ m =>
            have : q + ((m + 1 : ℕ) : Ordinal.{u}) = q + 1 + m := by rw [Nat.cast_succ, add_assoc]; congr 1; exact_mod_cast Nat.add_comm m 1
            rw [this, a1]
            have := add_lt_om' (lt_of_le_of_ne (le_om k) (Ne.symm k0)) (1 + m + j)
            rwa [Nat.cast_add, Nat.cast_add, Nat.cast_one, ← add_assoc, ← add_assoc] at this
        · have rq : ρ q < k := by
            have := a2 (Order.succ_lt_succ qk)
            rw [← eq'] at this
            exact Order.succ_lt_succ_iff.mp this
          have le : q' + 1 ≤ q := by
            have l1 : q' ≤ q := (le_om q').trans (by rw [eq']; exact le_self_add)
            refine Order.succ_le_of_lt (lt_of_le_of_ne l1 ?_)
            rintro rfl
            exact sf (le_antisymm (le_self_add.trans_eq eq'.symm) (le_om _))
          rw [a3 q m le (lx.trans xL), add_assoc, ← Nat.cast_add]
          exact add_lt_om rq _
      refine fin ρ hρ ((by simpa using lim 0 : _ < ω * k).trans_le kz) (fun _ => (by simpa using lim 1 : _ < ω * k).trans_le kz) ?_ ?_
      · rw [bld_low q1, ρ1, ez]; exact add_lt_om (lt_add_of_pos_right _ zero_lt_one) n
      · intro v _ ne
        obtain ⟨f, h, b1, b2⟩ := a5 v ne
        obtain ⟨f', h', c1, c2⟩ : ∃ f', Hld v f' ∧ q + 1 ≤ f' ∧ f' ≤ k := by
          rcases b2.eq_or_lt with rfl | l
          · exact ⟨k, h.pred, Order.succ_le_of_lt qk, le_rfl⟩
          · exact ⟨f, h, b1, Order.lt_succ_iff.mp l⟩
        refine ⟨ω * f', h'.mul, ?_, (mul_le_mul_right c2 _).trans kz⟩
        rw [ex]; exact (add_lt_om (Order.succ_le_iff.mp c1) _).le

/-! ### Going in a world -/

theorem OHom.go {α : Ordinal.{u}} {τ : Ordinal.{u} → Ordinal.{u}} (h : OHom τ) {x y z : Iio α} (e : τ x = z) (e' : τ y = y) : GoE x y z :=
  ⟨fun v => τ v, fun _ _ l => h.strict l, fun a b k => by
    change ω * τ a = τ b
    rw [← h.mul]; exact congrArg τ k, e, e'⟩

/-- **x can go to z while y stays**, if x is no multiple of ω and no point of `Hld y` and no point with ω·v = v lies between x and z. -/
theorem go_far {α : Ordinal.{u}} {x y z : Iio α} (hx : ∀ q, ω * q ≠ (x : Ordinal.{u})) (xz : x ≤ z) (h1 : ∀ f, Hld (y : Ordinal.{u}) f → (x : Ordinal.{u}) ≤ f → ¬ f ≤ z)
    (h2 : ∀ f : Ordinal.{u}, ω * f = f → (x : Ordinal.{u}) ≤ f → ¬ f ≤ z) : GoE x y z := by
  have fx : ω * nfp (fun v : Ordinal.{u} => ω * v) x = nfp (fun v : Ordinal.{u} => ω * v) x := Ordinal.nfp_fp normal_om _
  have ge : (x : Ordinal.{u}) ≤ nfp (fun v : Ordinal.{u} => ω * v) x := le_nfp _ _
  obtain ⟨q, m, e⟩ := exists_floor (x : Ordinal.{u})
  cases m with
  | zero => exact absurd (by rw [e]; simp) (hx q)
  | succ m =>
    have xL : (x : Ordinal.{u}) < nfp (fun v : Ordinal.{u} => ω * v) x := lt_of_le_of_ne ge fun k => hx _ (fx.trans k.symm)
    obtain ⟨τ, hτ, a1, -, -, -, a5⟩ := far fx x q m z e xL (fun v h l => lt_of_le_of_ne (le_om v) fun k => absurd l (not_lt.mpr (nfp_le_fp normal_om.monotone h k.symm.le))) xz (not_le.mp (h2 _ fx ge))
    refine hτ.go (by simpa using a1 0) ?_
    by_contra no
    obtain ⟨f, h, b1, b2⟩ := a5 y no
    exact h1 f h b1 b2

end LogicUnity.CrossRepo.MainBenchMrp
