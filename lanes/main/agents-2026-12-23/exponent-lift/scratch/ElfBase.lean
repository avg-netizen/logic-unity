import LogicUnity.CrossRepo.RoadCrossRootMainBenchEnxLevel

/-!
# Sums of powers, for the step from exponents to points

Points are ordinals, tuples are functions on ℕ of which the first n values count.
* `su φ i`: the sum of ω^(φ s) for s < i. `su_pow`, `su_log`: when it is a power, and its leading term.
* `ClA`: the closure of `mrp`, for sets of ordinals. `hullA`: finite hulls. `VV T`: the sums of powers with exponents in T; `vv_cl`: this set is closed. `steps_of`: finite closed sets are sums of steps.
* `exists_ext`: an increasing map h of exponents gives a map with x + ω^ε ↦ g x + ω^(h ε).
-/

namespace LogicUnity.CrossRepo.MainBenchElf
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainBenchMrp (stp stp_le sub_pos' Cl cl_iff exists_hull lt_add_pw)
open LogicUnity.CrossRepo.MainBenchEnx (last_exp absorb_lt log_of smp_app)
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos put ltG ltG_iff ltG_primrec Right Down sm_put down_put put_primrec)

set_option autoImplicit false

universe u v

/-! ### Sums of steps -/

/-- The sum of the first i powers. -/
noncomputable def su (φ : ℕ → Ordinal.{u}) : ℕ → Ordinal.{u}
  | 0 => 0
  | i+1 => su φ i + ω ^ φ i

theorem pwlt {a b : Ordinal.{u}} : ω ^ a < ω ^ b ↔ a < b := opow_lt_opow_iff_right one_lt_omega0
theorem pwle {a b : Ordinal.{u}} : ω ^ a ≤ ω ^ b ↔ a ≤ b := opow_le_opow_iff_right one_lt_omega0

theorem su_congr {φ ψ : ℕ → Ordinal.{u}} : ∀ {n : ℕ}, (∀ s < n, φ s = ψ s) → su φ n = su ψ n
  | 0, _ => rfl
  | n+1, h => by rw [su, su, su_congr fun s hs => h s (by omega), h n (by omega)]

theorem su_mono (φ : ℕ → Ordinal.{u}) : StrictMono (su φ) := strictMono_nat_of_lt_succ fun _ => lt_add_pw _ _

theorem su_le {φ ψ : ℕ → Ordinal.{u}} : ∀ {n : ℕ}, (∀ s < n, φ s ≤ ψ s) → su φ n ≤ su ψ n
  | 0, _ => le_rfl
  | n+1, h => add_le_add (su_le fun s hs => h s (by omega)) (pwle.mpr (h n (by omega)))

theorem su_add (φ : ℕ → Ordinal.{u}) (i : ℕ) : ∀ k, su φ (i + k) = su φ i + su (fun s => φ (i + s)) k
  | 0 => (add_zero _).symm
  | k+1 => by rw [← add_assoc, su, su, su_add φ i k, add_assoc]

theorem su_lt {φ : ℕ → Ordinal.{u}} {c : Ordinal.{u}} : ∀ {n : ℕ}, su φ n < ω ^ c ↔ ∀ s < n, φ s < c
  | 0 => iff_of_true (pw_pos c) fun _ h => absurd h (Nat.not_lt_zero _)
  | n+1 => by
    constructor
    · intro h s hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
      · exact su_lt.mp ((su_mono φ (Nat.lt_succ_self n)).trans h) s hs
      · exact pwlt.mp (lt_of_le_of_lt le_add_self h)
    · intro h
      exact isPrincipal_add_omega0_opow c (su_lt.mpr fun s hs => h s (by omega)) (pwlt.mpr (h n (by omega)))

/-- When a sum is a power. -/
theorem su_pow {φ : ℕ → Ordinal.{u}} {c : Ordinal.{u}} {n : ℕ} : su φ n = ω ^ c ↔ ∃ r, n = r + 1 ∧ φ r = c ∧ ∀ q < r, φ q < c := by
  constructor
  · intro h
    rcases n with _ | r
    · exact absurd h (pw_pos c).ne
    · obtain ⟨e, l⟩ := last_exp h
      exact ⟨r, rfl, e, su_lt.mp l⟩
  · rintro ⟨r, rfl, e, l⟩
    rw [su, e]; exact absorb_lt (su_lt.mpr l)

theorem log_add {d a : Ordinal.{u}} (hd : d ≠ 0) : log ω (d + ω ^ a) = max (log ω d) a := by
  have h1 := lt_opow_succ_log_self one_lt_omega0 d
  rw [Order.succ_eq_add_one] at h1
  rcases lt_or_ge (log ω d) a with l | l
  · rw [max_eq_right l.le, absorb_lt ((lt_opow_iff_log_lt one_lt_omega0 hd).mpr l), log_opow one_lt_omega0]
  · rw [max_eq_left l]
    refine log_of (isPrincipal_add_omega0_opow _ h1 (pwlt.mpr ?_)) ((opow_log_le_self ω hd).trans le_self_add)
    rw [← Order.succ_eq_add_one]; exact Order.lt_succ_iff.mpr l

/-- The leading term of a sum, at its first place. -/
theorem su_log {φ : ℕ → Ordinal.{u}} : ∀ {n : ℕ}, 0 < n → ∃ r < n, log ω (su φ n) = φ r ∧ ∀ q < r, φ q < φ r
  | 1, _ => ⟨0, by omega, by rw [su, su, zero_add, log_opow one_lt_omega0], fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  | n+2, _ => by
    obtain ⟨r, hr, e, l⟩ := su_log (φ := φ) (Nat.succ_pos n)
    have n0 : su φ (n+1) ≠ 0 := ((su_mono φ (Nat.succ_pos n))).ne'
    rw [su, log_add n0, e]
    rcases le_or_gt (φ (n+1)) (φ r) with k | k
    · exact ⟨r, by omega, max_eq_left k, l⟩
    · refine ⟨n+1, by omega, max_eq_right k.le, su_lt.mp ((lt_opow_iff_log_lt one_lt_omega0 n0).mpr (by rw [e]; exact k))⟩

theorem su_sub (φ : ℕ → Ordinal.{u}) {i j : ℕ} (h : i ≤ j) : su φ j - su φ i = su (fun s => φ (i + s)) (j - i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [su_add, Ordinal.add_sub_cancel, Nat.add_sub_cancel_left]

/-- The step of a sum to a later one that is one power away. -/
theorem su_step {φ : ℕ → Ordinal.{u}} {i j : ℕ} {c : Ordinal.{u}} (h : su φ j = su φ i + ω ^ c) : ∃ k, j = i + k + 1 ∧ φ (i + k) = c ∧ ∀ q < k, φ (i + q) < c := by
  have ij : i < j := (su_mono φ).lt_iff_lt.mp (by rw [h]; exact lt_add_pw _ _)
  have := su_sub φ ij.le
  rw [h, Ordinal.add_sub_cancel] at this
  obtain ⟨r, e, a, b⟩ := su_pow.mp this.symm
  exact ⟨r, by omega, a, b⟩

theorem su_step' {φ : ℕ → Ordinal.{u}} {i k : ℕ} (h : ∀ q < k, φ (i + q) < φ (i + k)) : su φ (i + k + 1) = su φ i + ω ^ φ (i + k) := by
  rw [add_assoc, su_add]; exact congrArg _ (su_pow.mpr ⟨k, rfl, rfl, h⟩)

/-! ### The closure -/

/-- The closure of `mrp`, for sets of ordinals. -/
def ClA (S : Set Ordinal.{u}) : Prop := ∀ x ∈ S, ∀ y ∈ S, x < y → stp x y ∈ S

theorem clA_val {α : Ordinal.{u}} {S : Set (Iio α)} : Cl S ↔ ClA (Subtype.val '' S) := by
  rw [cl_iff]
  constructor
  · rintro H _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ l
    exact ⟨_, H x hx y hy (Subtype.coe_lt_coe.mp l), rfl⟩
  · intro H x hx y hy l
    obtain ⟨z, hz, e⟩ := H x ⟨x, hx, rfl⟩ y ⟨y, hy, rfl⟩ (Subtype.coe_lt_coe.mpr l)
    have : z = ⟨stp x y, (stp_le (Subtype.coe_lt_coe.mpr l)).trans_lt y.2⟩ := Subtype.ext e
    exact this ▸ hz

/-- **Finite sets have finite hulls.** -/
theorem hullA {F : Set Ordinal.{u}} (hF : F.Finite) : ∃ S : Set Ordinal.{u}, S.Finite ∧ ClA S ∧ F ⊆ S ∧ ∀ S', ClA S' → F ⊆ S' → S ⊆ S' := by
  obtain ⟨B, hB⟩ := hF.bddAbove
  have lt {z} (h : z ∈ F) : z < Order.succ B := Order.lt_succ_of_le (hB h)
  obtain ⟨S, s1, s2, s3, s4⟩ := exists_hull (α := Order.succ B) (Subtype.val ⁻¹' F) (hF.preimage Subtype.val_injective.injOn)
  refine ⟨Subtype.val '' S, s1.image _, clA_val.mp s2, fun z hz => ⟨⟨z, lt hz⟩, s3 hz, rfl⟩, fun S' h1 h2 => ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine s4 (Subtype.val ⁻¹' S') (cl_iff.mpr fun x hx y hy l => h1 _ hx _ hy (Subtype.coe_lt_coe.mpr l)) (fun z hz => h2 hz) hz

/-- The sums of powers with exponents in T. -/
def VV (T : Set Ordinal.{u}) : Set Ordinal.{u} := {z | ∃ (n : ℕ) (φ : ℕ → Ordinal.{u}), (∀ s < n, φ s ∈ T) ∧ su φ n = z}

theorem vv_zero (T : Set Ordinal.{u}) : 0 ∈ VV T := ⟨0, fun _ => 0, fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩

theorem vv_add {T : Set Ordinal.{u}} {z c : Ordinal.{u}} (h : z ∈ VV T) (hc : c ∈ T) : z + ω ^ c ∈ VV T := by
  obtain ⟨n, φ, k, rfl⟩ := h
  refine ⟨n+1, fun s => if s < n then φ s else c, fun s hs => ?_, ?_⟩
  · beta_reduce; split
    · next l => exact k s l
    · exact hc
  · rw [su, su_congr (ψ := φ) fun s hs => if_pos hs]; simp

theorem vv_pw {T : Set Ordinal.{u}} {c : Ordinal.{u}} (hc : c ∈ T) : ω ^ c ∈ VV T := by
  have := vv_add (vv_zero T) hc; rwa [zero_add] at this

theorem vv_mono {T T' : Set Ordinal.{u}} (h : T ⊆ T') : VV T ⊆ VV T' := fun _ ⟨n, φ, k, e⟩ => ⟨n, φ, fun s hs => h (k s hs), e⟩

/-- **The leading term of a difference is a term of the larger point.** -/
theorem log_sub {φ : ℕ → Ordinal.{u}} : ∀ {n : ℕ} {x : Ordinal.{u}}, x < su φ n → ∃ s < n, log ω (su φ n - x) = φ s
  | 0, x, h => absurd h (not_lt.mpr zero_le)
  | n+1, x, h => by
    rw [su] at h ⊢
    rcases lt_or_ge x (su φ n) with l | l
    · obtain ⟨s, hs, e⟩ := log_sub l
      have : su φ n + ω ^ φ n - x = (su φ n - x) + ω ^ φ n := by
        conv_lhs => rw [← Ordinal.add_sub_cancel_of_le l.le, add_assoc, Ordinal.add_sub_cancel]
      rw [this, log_add (sub_pos' l), e]
      rcases max_choice (φ s) (φ n) with k | k
      · exact ⟨s, by omega, k⟩
      · exact ⟨n, by omega, k⟩
    · refine ⟨n, by omega, ?_⟩
      rw [← Ordinal.add_sub_cancel_of_le l] at h ⊢
      have r := (add_lt_add_iff_left _).mp h
      have : su φ n + ω ^ φ n = su φ n + (x - su φ n) + ω ^ φ n := by rw [add_assoc, absorb_lt r]
      rw [this, Ordinal.add_sub_cancel, log_opow one_lt_omega0]

theorem vv_log {T : Set Ordinal.{u}} {x y : Ordinal.{u}} (h : y ∈ VV T) (l : x < y) : log ω (y - x) ∈ T := by
  obtain ⟨n, φ, k, rfl⟩ := h
  obtain ⟨s, hs, e⟩ := log_sub l
  rw [e]; exact k s hs

theorem vv_cl (T : Set Ordinal.{u}) : ClA (VV T) := fun _ hx _ hy l => vv_add hx (vv_log hy l)

/-- **A finite closed set with 0 is a sequence of steps.** -/
theorem steps_of {S : Set Ordinal.{u}} (hS : S.Finite) (c : ClA S) (z : 0 ∈ S) : ∃ (n : ℕ) (φ : ℕ → Ordinal.{u}), S = {z | ∃ i ≤ n, su φ i = z} := by
  obtain ⟨n, hn⟩ : ∃ n, hS.toFinset.card = n + 1 := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem (hS.mem_toFinset.mpr z))
  let x := hS.toFinset.orderEmbOfFin hn
  have rx : Set.range x = S := by rw [Finset.range_orderEmbOfFin]; simp
  have mem (i) : x i ∈ S := rx ▸ ⟨i, rfl⟩
  have key : ∀ i (hi : i < n), x ⟨i+1, by omega⟩ = x ⟨i, by omega⟩ + ω ^ log ω (x ⟨i+1, by omega⟩ - x ⟨i, by omega⟩) := by
    intro i hi
    have l : x ⟨i, by omega⟩ < x ⟨i+1, by omega⟩ := x.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    have m := c _ (mem _) _ (mem _) l
    obtain ⟨⟨k, hk⟩, e⟩ := rx.symm.subset m
    have a : x ⟨i, by omega⟩ < x ⟨k, hk⟩ := by rw [e]; exact lt_add_pw _ _
    have b : x ⟨k, hk⟩ ≤ x ⟨i+1, by omega⟩ := by rw [e]; exact stp_le l
    have a := Fin.mk_lt_mk.mp (x.lt_iff_lt.mp a)
    have b := Fin.mk_le_mk.mp (x.le_iff_le.mp b)
    obtain rfl : k = i + 1 := by omega
    exact e
  let φ : ℕ → Ordinal.{u} := fun i => if hi : i < n then log ω (x ⟨i+1, by omega⟩ - x ⟨i, by omega⟩) else 0
  have val : ∀ i (hi : i ≤ n), su φ i = x ⟨i, by omega⟩ := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨⟨k, hk⟩, e⟩ : (0 : Ordinal.{u}) ∈ Set.range x := rx ▸ z
      refine (nonpos_iff_eq_zero.mp ?_).symm
      have := x.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k) : (⟨0, by omega⟩ : Fin (n+1)) ≤ ⟨k, hk⟩)
      rwa [e] at this
    | succ i ih =>
      intro hi
      have e : φ i = log ω (x ⟨i+1, by omega⟩ - x ⟨i, by omega⟩) := dif_pos (show i < n by omega)
      rw [su, ih (by omega), e]; exact (key i (by omega)).symm
  refine ⟨n, φ, Set.ext fun y => ?_⟩
  rw [← rx]
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨i, by omega, val i (by omega)⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, by omega⟩, (val i hi).symm⟩

/-! ### Lists -/

theorem su_sm (φ : ℕ → Ordinal.{u}) : ∀ n, su φ n = sm φ (List.range n)
  | 0 => rfl
  | n+1 => by rw [List.range_succ, smp_app, su, su_sm φ n]; simp [sm]

theorem sm_map {A : Type*} {B : Type*} (φ : B → Ordinal.{u}) (f : A → B) : ∀ l : List A, sm φ (l.map f) = sm (fun a => φ (f a)) l
  | [] => rfl
  | a :: l => by rw [List.map_cons, sm, sm, sm_map φ f l]

section
variable {A : Type*} (lt : A → A → Bool)

/-- Terms before a larger one are dropped. -/
def nmG (l : List A) : List A := l.foldr (put lt) []

/-- The comparison of the sums. -/
def ltS (l l' : List A) : Bool := ltG lt (nmG lt l) (nmG lt l')

variable {lt} {φ : A → Ordinal.{u}} {P : A → Prop} (R : Right lt φ P)
include R

theorem nmG_spec : ∀ l : List A, (∀ a ∈ l, P a) → sm φ (nmG lt l) = sm φ l ∧ Down lt (nmG lt l) ∧ ∀ a ∈ nmG lt l, P a
  | [], _ => ⟨rfl, List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩
  | a :: l, h => by
    obtain ⟨h1, h2, h3⟩ := nmG_spec l fun b hb => h b (List.mem_cons_of_mem _ hb)
    have pa := h a List.mem_cons_self
    have e : nmG lt (a :: l) = put lt a (nmG lt l) := rfl
    rw [e, sm_put R pa h3, h1]
    refine ⟨rfl, down_put R pa h3 h2, fun b hb => ?_⟩
    have : b = a ∨ b ∈ nmG lt l := by
      revert hb
      cases nmG lt l with
      | nil => intro hb; exact .inl (by simpa [put] using hb)
      | cons c L =>
        simp only [put]; split
        · exact fun hb => .inr hb
        · exact fun hb => List.mem_cons.mp hb
    rcases this with rfl | hb
    exacts [pa, h3 b hb]

theorem ltS_iff {l l' : List A} (h : ∀ a ∈ l, P a) (h' : ∀ a ∈ l', P a) : ltS lt l l' = true ↔ sm φ l < sm φ l' := by
  obtain ⟨a1, a2, a3⟩ := nmG_spec R l h
  obtain ⟨b1, b2, b3⟩ := nmG_spec R l' h'
  rw [ltS, ltG_iff R a3 b3 a2 b2, a1, b1]
end

theorem ltS_primrec {A : Type*} [Primcodable A] {lt : A → A → Bool} (h : Primrec₂ lt) : Primrec₂ (ltS lt) := by
  have n : Primrec (nmG lt) :=
    Primrec.list_foldr (h := fun (_ : List A) (p : A × List A) => put lt p.1 p.2) Primrec.id (Primrec.const [])
      ((put_primrec h).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact (ltG_primrec h).comp (n.comp Primrec.fst) (n.comp Primrec.snd)

/-- Each ordinal below ω^γ is a sum of powers with exponents below γ. -/
theorem exists_sums {γ : Ordinal.{u}} (z : Ordinal.{u}) : z < ω ^ γ → ∃ l : List Ordinal.{u}, (∀ a ∈ l, a < γ) ∧ sm id l = z := by
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    intro h
    by_cases z0 : z = 0
    · exact ⟨[], fun _ h => absurd h List.not_mem_nil, z0.symm⟩
    · have e : ω ^ log ω z + (z - ω ^ log ω z) = z := Ordinal.add_sub_cancel_of_le (opow_log_le_self ω z0)
      have l : z - ω ^ log ω z < z := by
        refine lt_of_le_of_ne (Ordinal.sub_le_self _ _) fun q => ?_
        rw [q] at e
        have := (MainBenchEnx.absorb_iff (pw_pos (log ω z)).ne').mp e.le
        rw [log_opow one_lt_omega0] at this
        exact absurd ((opow_le_iff_le_log one_lt_omega0 z0).mp this) (not_le.mpr (lt_add_of_pos_right _ one_pos))
      obtain ⟨L, h1, h2⟩ := ih _ l (l.trans h)
      refine ⟨log ω z :: L, fun a ha => ?_, by rw [sm, h2]; exact e⟩
      rcases List.mem_cons.mp ha with rfl | ha
      exacts [(lt_opow_iff_log_lt one_lt_omega0 z0).mp h, h1 a ha]

/-- **An increasing map of exponents gives a map of points.** -/
theorem exists_ext {γ : Ordinal.{u}} {h : Ordinal.{u} → Ordinal.{u}} (hh : StrictMonoOn h (Iio γ)) :
    ∃ g : Ordinal.{u} → Ordinal.{u}, g 0 = 0 ∧ ∀ x ε : Ordinal.{u}, x + ω ^ ε < ω ^ γ → g (x + ω ^ ε) = g x + ω ^ h ε := by
  classical
  let lt : Ordinal.{u} → Ordinal.{u} → Bool := fun a b => decide (a < b)
  have R1 : Right lt (id : Ordinal.{u} → Ordinal.{u}) (· < γ) := fun a b _ _ => decide_eq_true_iff
  have R2 : Right lt h (· < γ) := fun a b ha hb => decide_eq_true_iff.trans (hh.lt_iff_lt ha hb).symm
  have same {l l' : List Ordinal.{u}} (k : ∀ a ∈ l, a < γ) (k' : ∀ a ∈ l', a < γ) (e : sm id l = sm id l') : sm h l = sm h l' :=
    le_antisymm (not_lt.mp fun c => ((ltS_iff R1 k' k).mp ((ltS_iff R2 k' k).mpr c)).ne e.symm) (not_lt.mp fun c => ((ltS_iff R1 k k').mp ((ltS_iff R2 k k').mpr c)).ne e)
  let g : Ordinal.{u} → Ordinal.{u} := fun z => if q : z < ω ^ γ then sm h (exists_sums z q).choose else 0
  have val {l : List Ordinal.{u}} (k : ∀ a ∈ l, a < γ) {z : Ordinal.{u}} (q : z < ω ^ γ) (e : sm id l = z) : g z = sm h l := by
    change dite _ _ _ = _
    rw [dif_pos q]
    exact same (exists_sums z q).choose_spec.1 k ((exists_sums z q).choose_spec.2.trans e.symm)
  refine ⟨g, val (l := []) (fun _ h => absurd h List.not_mem_nil) (pw_pos γ) rfl, fun x ε q => ?_⟩
  have qx : x < ω ^ γ := le_self_add.trans_lt q
  have qe : ε < γ := pwlt.mp (le_add_self.trans_lt q)
  obtain ⟨l, h1, h2⟩ := exists_sums x qx
  rw [val h1 qx h2, val (l := l ++ [ε]) (fun a ha => ?_) q (by rw [smp_app, h2]; simp [sm]), smp_app]
  · simp [sm]
  · rcases List.mem_append.mp ha with ha | ha
    · exact h1 a ha
    · rw [List.mem_singleton.mp ha]; exact qe

end LogicUnity.CrossRepo.MainBenchElf
