import LogicUnity.CrossRepo.RoadCrossRootMainMeasCalcMove

/-!
# Types of tuples of ordinals with order and addition

`tp κ k t`: the type of the tuple t in the ordinals below κ with < and the graph of +, for k further points
(k moves of the game of Ehrenfeucht and Fraïssé). There are finitely many types for given k and length.

* `prod`: ω^γ·q + b in ω^γ·κ: its type is determined by the type of b in ω^γ and that of q in κ.
* `omega_pow`: the type of ω^(γ·ω) is determined by that of ω^γ.
* `small`: if e + e' = e' for all e < Λ, then many ω^e are elementary in ω^Λ, up to k moves.
No elimination of quantifiers is used.
-/

namespace LogicUnity.CrossRepo.MainMeasSum
open Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart (sn)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-! ### Types -/

/-- The types for k moves and tuples of length n. -/
def T : ℕ → ℕ → Type
  | 0, n => (Fin n → Fin n → Prop) × (Fin n → Fin n → Fin n → Prop)
  | k+1, n => Set (T k (n+1))

theorem T_finite : ∀ k n, Finite (T k n)
  | 0, n => inferInstanceAs (Finite ((Fin n → Fin n → Prop) × (Fin n → Fin n → Fin n → Prop)))
  | k+1, n => by
    have := T_finite k (n+1)
    exact inferInstanceAs (Finite (Set (T k (n+1))))

/-- The type of a tuple in the ordinals below κ. -/
def tp (κ : Ordinal.{u}) : ∀ (k : ℕ) {n : ℕ}, (Fin n → Ordinal.{u}) → T k n
  | 0, _, t => (fun i j => t i < t j, fun i j l => t i + t j = t l)
  | k+1, _, t => {τ | ∃ y < κ, tp κ k (sn t y) = τ}

variable {κ κ' : Ordinal.{u}} {k n m : ℕ} {t t' : Fin n → Ordinal.{u}}

theorem tp_zero : tp κ 0 t = tp κ' 0 t' ↔
    (∀ i j, t i < t j ↔ t' i < t' j) ∧ ∀ i j l, t i + t j = t l ↔ t' i + t' j = t' l := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact ⟨fun i j => iff_of_eq (congrFun (congrFun h1 i) j),
      fun i j l => iff_of_eq (congrFun (congrFun (congrFun h2 i) j) l)⟩
  · rintro ⟨h1, h2⟩
    exact Prod.ext (funext fun i => funext fun j => propext (h1 i j))
      (funext fun i => funext fun j => funext fun l => propext (h2 i j l))

theorem tp_succ : tp κ (k+1) t = tp κ' (k+1) t' ↔
    (∀ y < κ, ∃ y' < κ', tp κ k (sn t y) = tp κ' k (sn t' y')) ∧
      ∀ y' < κ', ∃ y < κ, tp κ k (sn t y) = tp κ' k (sn t' y') := by
  constructor
  · intro h
    have h : ({τ | ∃ y < κ, tp κ k (sn t y) = τ} : Set (T k (n+1))) = {τ | ∃ y < κ', tp κ' k (sn t' y) = τ} := h
    refine ⟨fun y hy => ?_, fun y' hy' => ?_⟩
    · have m : tp κ k (sn t y) ∈ ({τ | ∃ y < κ, tp κ k (sn t y) = τ} : Set (T k (n+1))) := ⟨y, hy, rfl⟩
      rw [h] at m
      obtain ⟨y', hy', e⟩ := m
      exact ⟨y', hy', e.symm⟩
    · have m : tp κ' k (sn t' y') ∈ ({τ | ∃ y < κ', tp κ' k (sn t' y) = τ} : Set (T k (n+1))) :=
        ⟨y', hy', rfl⟩
      rw [← h] at m
      exact m
  · rintro ⟨h1, h2⟩
    refine Set.ext fun τ => ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨y', hy', e⟩ := h1 y hy
      exact ⟨y', hy', e.symm⟩
    · rintro ⟨y', hy', rfl⟩
      exact h2 y' hy'

theorem sn_last {Ω : Type*} (s : Fin n → Ω) (x : Ω) : sn s x (Fin.last n) = x := by simp [sn]
theorem sn_cast {Ω : Type*} (s : Fin n → Ω) (x : Ω) (i : Fin n) : sn s x i.castSucc = s i := by simp [sn]
theorem sn_init {Ω : Type*} (s : Fin n → Ω) (x : Ω) : sn s x ∘ Fin.castSucc = s := funext (sn_cast s x)

/-- A map of places with the last place kept. -/
def up (σ : Fin m → Fin n) : Fin (m+1) → Fin (n+1) := sn (Fin.castSucc ∘ σ) (Fin.last n)

theorem sn_up {Ω : Type*} (σ : Fin m → Fin n) (s : Fin n → Ω) (x : Ω) : sn s x ∘ up σ = sn (s ∘ σ) x := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [up, sn]

/-- Types pass to parts of the tuple. -/
theorem tp_vars (σ : Fin m → Fin n) (h : tp κ k t = tp κ' k t') : tp κ k (t ∘ σ) = tp κ' k (t' ∘ σ) := by
  induction k generalizing n m with
  | zero =>
    rw [tp_zero] at h ⊢
    exact ⟨fun i j => h.1 _ _, fun i j l => h.2 _ _ _⟩
  | succ k ih =>
    rw [tp_succ] at h ⊢
    refine ⟨fun y hy => ?_, fun y' hy' => ?_⟩
    · obtain ⟨y', hy', e⟩ := h.1 y hy
      exact ⟨y', hy', by rw [← sn_up, ← sn_up]; exact ih (up σ) e⟩
    · obtain ⟨y, hy, e⟩ := h.2 y' hy'
      exact ⟨y, hy, by rw [← sn_up, ← sn_up]; exact ih (up σ) e⟩

theorem tp_down (hκ : 0 < κ) (h : tp κ (k+1) t = tp κ' (k+1) t') : tp κ k t = tp κ' k t' := by
  obtain ⟨y', -, e⟩ := (tp_succ.mp h).1 0 hκ
  have := tp_vars Fin.castSucc e
  rwa [sn_init, sn_init] at this

theorem tp_mono (hκ : 0 < κ) {l : ℕ} (hl : l ≤ k) (h : tp κ k t = tp κ' k t') : tp κ l t = tp κ' l t' := by
  induction k, hl using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ih (tp_down hκ h)

/-- The type decides the order and the sums. -/
theorem tp_atoms (hκ : 0 < κ) (h : tp κ k t = tp κ' k t') :
    (∀ i j, t i < t j ↔ t' i < t' j) ∧ ∀ i j l, t i + t j = t l ↔ t' i + t' j = t' l :=
  tp_zero.mp (tp_mono hκ (Nat.zero_le k) h)

theorem zero_of_atoms (h : ∀ i j l, t i + t j = t l ↔ t' i + t' j = t' l) (i : Fin n) : t i = 0 ↔ t' i = 0 := by
  have z (a : Ordinal.{u}) : a + a = a ↔ a = 0 :=
    ⟨fun e => add_left_cancel (e.trans (add_zero a).symm), by rintro rfl; exact add_zero 0⟩
  rw [← z, ← z, h]

/-! ### Products -/

theorem lex_lt {x q r b c : Ordinal.{u}} (hb : b < x) (hc : c < x) :
    x * q + b < x * r + c ↔ q < r ∨ q = r ∧ b < c := by
  have key {q r b c : Ordinal.{u}} (hb : b < x) (l : q < r) : x * q + b < x * r + c := by
    calc x * q + b < x * q + x := (add_lt_add_iff_left _).mpr hb
      _ = x * (q + 1) := by rw [mul_add, mul_one]
      _ ≤ x * r := mul_le_mul_right (Order.add_one_le_of_lt l) _
      _ ≤ _ := le_self_add
  constructor
  · intro h
    rcases lt_trichotomy q r with l | rfl | l
    · exact .inl l
    · exact .inr ⟨rfl, (add_lt_add_iff_left _).mp h⟩
    · exact absurd (key hc l) (lt_asymm h)
  · rintro (l | ⟨rfl, l⟩)
    · exact key hb l
    · exact (add_lt_add_iff_left _).mpr l

theorem lex_eq {x q r b c : Ordinal.{u}} (hb : b < x) (hc : c < x) :
    x * q + b = x * r + c ↔ q = r ∧ b = c := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h1 := (lex_lt (q := q) (r := r) hb hc).not.mp h.not_lt
  have h2 := (lex_lt (q := r) (r := q) hc hb).not.mp h.not_gt
  push Not at h1 h2
  have e := le_antisymm h2.1 h1.1
  exact ⟨e, le_antisymm (h2.2 e.symm) (h1.2 e)⟩

theorem lex_add {γ q r b c : Ordinal.{u}} (hb : b < ω ^ γ) :
    (ω ^ γ * q + b) + (ω ^ γ * r + c) = ω ^ γ * (q + r) + if r = 0 then b + c else c := by
  split
  · next h => rw [h, mul_zero, zero_add, add_zero, add_assoc]
  · next h =>
    have l : ω ^ γ ≤ ω ^ γ * r := Ordinal.le_mul_left _ (pos_iff_ne_zero.mpr h)
    rw [add_assoc, ← add_assoc b, (isPrincipal_add_omega0_opow γ).add_eq_right_of_le hb l, ← add_assoc, mul_add]

/-- **The product theorem.** Below ω^γ·κ every ordinal is ω^γ·q + b. The type of a tuple is determined by the
type of the b's in ω^γ and the type of the q's in κ, if 0 occurs in both. -/
theorem prod {γ γ' : Ordinal.{u}} (k : ℕ) : ∀ {n : ℕ} {q q' b b' : Fin n → Ordinal.{u}}, (∀ i, b i < ω ^ γ) →
    (∀ i, b' i < ω ^ γ') → 0 < κ → (∃ z, q z = 0) → tp (ω ^ γ) k b = tp (ω ^ γ') k b' → tp κ k q = tp κ' k q' →
    tp (ω ^ γ * κ) k (fun i => ω ^ γ * q i + b i) = tp (ω ^ γ' * κ') k (fun i => ω ^ γ' * q' i + b' i) := by
  have pos (γ : Ordinal.{u}) : 0 < ω ^ γ := opow_pos _ omega0_pos
  have snf {n : ℕ} (x : Ordinal.{u}) (q b : Fin n → Ordinal.{u}) (r c : Ordinal.{u}) :
      sn (fun i => x * q i + b i) (x * r + c) = fun i => x * sn q r i + sn b c i := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [sn]
  have dec {γ κ y : Ordinal.{u}} (hy : y < ω ^ γ * κ) : ∃ r < κ, ∃ c < ω ^ γ, y = ω ^ γ * r + c :=
    ⟨y / ω ^ γ, (Ordinal.lt_mul_iff_div_lt (pos γ).ne').mp hy, y % ω ^ γ, Ordinal.mod_lt _ (pos γ).ne',
      (Ordinal.div_add_mod _ _).symm⟩
  have bd {γ κ r c : Ordinal.{u}} (hr : r < κ) (hc : c < ω ^ γ) : ω ^ γ * r + c < ω ^ γ * κ := by
    have := (lex_lt (q := r) (r := κ) (c := 0) hc (pos γ)).mpr (.inl hr)
    rwa [add_zero] at this
  induction k with
  | zero =>
    intro n q q' b b' hb hb' hκ ⟨z, hz⟩ h1 h2
    obtain ⟨b1, b2⟩ := tp_zero.mp h1
    obtain ⟨q1, q2⟩ := tp_zero.mp h2
    have eq {t t' : Fin n → Ordinal.{u}} (h : ∀ i j, t i < t j ↔ t' i < t' j) (i j) : t i = t j ↔ t' i = t' j := by
      rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt, ← not_lt, ← not_lt, h, h]
    refine tp_zero.mpr ⟨fun i j => ?_, fun i j l => ?_⟩
    · rw [lex_lt (hb i) (hb j), lex_lt (hb' i) (hb' j), q1, eq q1, b1]
    · have z0 := zero_of_atoms q2 j
      have p (i j) : b i + b j < ω ^ γ := isPrincipal_add_omega0_opow γ (hb i) (hb j)
      have p' (i j) : b' i + b' j < ω ^ γ' := isPrincipal_add_omega0_opow γ' (hb' i) (hb' j)
      rw [lex_add (hb i), lex_add (hb' i)]
      by_cases e : q j = 0
      · rw [if_pos e, if_pos (z0.mp e), lex_eq (p i j) (hb l), lex_eq (p' i j) (hb' l), q2, b2]
      · rw [if_neg e, if_neg (fun c => e (z0.mpr c)), lex_eq (hb j) (hb l), lex_eq (hb' j) (hb' l), q2, eq b1]
  | succ k ih =>
    intro n q q' b b' hb hb' hκ ⟨z, hz⟩ h1 h2
    obtain ⟨b1, b2⟩ := tp_succ.mp h1
    obtain ⟨q1, q2⟩ := tp_succ.mp h2
    have ext {γ c : Ordinal.{u}} {b : Fin n → Ordinal.{u}} (hb : ∀ i, b i < ω ^ γ) (hc : c < ω ^ γ) :
        ∀ i, sn b c i < ω ^ γ := fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [sn_last]; exact hc
      · rw [sn_cast]; exact hb i
    refine tp_succ.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨r, hr, c, hc, rfl⟩ := dec hy
      obtain ⟨r', hr', e1⟩ := q1 r hr
      obtain ⟨c', hc', e2⟩ := b1 c hc
      refine ⟨_, bd hr' hc', ?_⟩
      rw [snf, snf]
      exact ih (ext hb hc) (ext hb' hc') hκ ⟨z.castSucc, by rw [sn_cast, hz]⟩ e2 e1
    · obtain ⟨r', hr', c', hc', rfl⟩ := dec hy
      obtain ⟨r, hr, e1⟩ := q2 r' hr'
      obtain ⟨c, hc, e2⟩ := b2 c' hc'
      refine ⟨_, bd hr hc, ?_⟩
      rw [snf, snf]
      exact ih (ext hb hc) (ext hb' hc') hκ ⟨z.castSucc, by rw [sn_cast, hz]⟩ e2 e1

/-! ### ω copies -/

/-- The tuple of zeros. -/
abbrev zs (n : ℕ) : Fin n → Ordinal.{u} := fun _ => 0

theorem zeros (h : tp κ k (zs 1) = tp κ' k (zs 1)) (n : ℕ) : tp κ k (zs n) = tp κ' k (zs n) :=
  tp_vars (fun _ => 0) h

/-- Appending a factor at the top keeps types equal. -/
theorem top {γ γ' δ δ' : Ordinal.{u}} (hb : ∀ i, t i < ω ^ γ) (hb' : ∀ i, t' i < ω ^ γ') (z : Fin n)
    (h : tp (ω ^ γ) k t = tp (ω ^ γ') k t') (hd : tp (ω ^ δ) k (zs 1) = tp (ω ^ δ') k (zs 1)) :
    tp (ω ^ (γ + δ)) k t = tp (ω ^ (γ' + δ')) k t' := by
  have := prod k hb hb' (opow_pos δ omega0_pos) ⟨z, rfl⟩ h (zeros hd n)
  simpa only [mul_zero, zero_add, ← opow_add] using this

theorem lt_mul_omega {γ y : Ordinal.{u}} (h : y < ω ^ (γ * ω)) (N : ℕ) : ∃ M : ℕ, N ≤ M ∧ y < ω ^ (γ * M) := by
  by_cases z : γ = 0
  · subst z; exact ⟨N, le_rfl, by simpa using h⟩
  · have lim : Order.IsSuccLimit (γ * ω) := isSuccLimit_mul_right (pos_iff_ne_zero.mpr z) isSuccLimit_omega0
    obtain ⟨g, hg, l⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero lim).mp h
    obtain ⟨c, hc, l'⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp hg
    obtain ⟨M, rfl⟩ := lt_omega0.mp hc
    refine ⟨max N M, le_max_left _ _, l.trans_le (opow_le_opow_right omega0_pos ?_)⟩
    exact l'.le.trans (mul_le_mul_right (Nat.cast_le.mpr (le_max_right _ _)) _)

/-- **ω copies**: the type of ω^(γ·ω) is determined by the type of ω^γ. -/
theorem omega_pow {γ γ' : Ordinal.{u}} (h : tp (ω ^ γ) k (zs 1) = tp (ω ^ γ') k (zs 1)) :
    tp (ω ^ (γ * ω)) k (zs 1) = tp (ω ^ (γ' * ω)) k (zs 1) := by
  have pos (γ : Ordinal.{u}) : 0 < ω ^ γ := opow_pos _ omega0_pos
  have le (γ : Ordinal.{u}) (M : ℕ) : ω ^ (γ * M) ≤ ω ^ (γ * ω) :=
    opow_le_opow_right omega0_pos (mul_le_mul_right (natCast_lt_omega0 M).le _)
  -- more copies
  have more {l : ℕ} (hl : tp (ω ^ γ) l (zs 1) = tp (ω ^ γ') l (zs 1)) {n : ℕ} {t t' : Fin n → Ordinal.{u}} (z : Fin n)
      {N : ℕ} (b : ∀ i, t i < ω ^ (γ * N)) (b' : ∀ i, t' i < ω ^ (γ' * N))
      (e : tp (ω ^ (γ * N)) l t = tp (ω ^ (γ' * N)) l t') {M : ℕ} (hM : N ≤ M) :
      tp (ω ^ (γ * M)) l t = tp (ω ^ (γ' * M)) l t' := by
    induction M, hM using Nat.le_induction with
    | base => exact e
    | succ M hM ih =>
      have s (γ : Ordinal.{u}) : γ * ((M + 1 : ℕ) : Ordinal.{u}) = γ * M + γ := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      have w (γ : Ordinal.{u}) : ω ^ (γ * N) ≤ ω ^ (γ * M) :=
        opow_le_opow_right omega0_pos (mul_le_mul_right (Nat.cast_le.mpr hM) _)
      rw [s, s]
      exact top (fun i => (b i).trans_le (w γ)) (fun i => (b' i).trans_le (w γ')) z ih hl
  have key : ∀ (l : ℕ), l ≤ k → ∀ {n : ℕ} {t t' : Fin n → Ordinal.{u}} (_ : Fin n) (N : ℕ),
      (∀ i, t i < ω ^ (γ * N)) → (∀ i, t' i < ω ^ (γ' * N)) →
      tp (ω ^ (γ * N)) l t = tp (ω ^ (γ' * N)) l t' → tp (ω ^ (γ * ω)) l t = tp (ω ^ (γ' * ω)) l t' := by
    intro l
    induction l with
    | zero => intro _ n t t' _ N _ _ e; exact tp_zero.mpr (tp_zero.mp e)
    | succ l ih =>
      intro hl n t t' z N b b' e
      have hh := tp_mono (pos γ) hl h
      have ext {β y : Ordinal.{u}} {t : Fin n → Ordinal.{u}} {M : ℕ} (hM : N ≤ M) (b : ∀ i, t i < ω ^ (β * N))
          (hy : y < ω ^ (β * M)) : ∀ i, sn t y i < ω ^ (β * M) := fun i => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [sn_last]; exact hy
        · rw [sn_cast]
          exact (b i).trans_le (opow_le_opow_right omega0_pos (mul_le_mul_right (Nat.cast_le.mpr hM) _))
      refine tp_succ.mpr ⟨fun y hy => ?_, fun y' hy' => ?_⟩
      · obtain ⟨M, hM, l1⟩ := lt_mul_omega hy N
        obtain ⟨y', l2, e'⟩ := (tp_succ.mp (more hh z b b' e hM)).1 y l1
        exact ⟨y', l2.trans_le (le _ M), ih (by omega) (Fin.last n) M (ext hM b l1) (ext hM b' l2) e'⟩
      · obtain ⟨M, hM, l1⟩ := lt_mul_omega hy' N
        obtain ⟨y, l2, e'⟩ := (tp_succ.mp (more hh z b b' e hM)).2 y' l1
        exact ⟨y, l2.trans_le (le _ M), ih (by omega) (Fin.last n) M (ext hM b l2) (ext hM b' l1) e'⟩
  refine key k le_rfl 0 1 (fun _ => pos _) (fun _ => pos _) ?_
  simpa only [Nat.cast_one, mul_one] using h

/-! ### Small elementary parts -/

/-- Finitely many types: below some bound each type of a point occurs. -/
theorem exists_bound (κ : Ordinal.{u}) (hκ : 0 < κ) (k : ℕ) :
    ∃ β < κ, ∀ y < κ, ∃ y' ≤ β, tp κ k ![0, y] = tp κ k ![0, y'] := by
  classical
  have := T_finite k 2
  let S : Set (T k 2) := {τ | ∃ y < κ, tp κ k ![0, y] = τ}
  have hS (τ : S) : ∃ y < κ, tp κ k ![0, y] = τ.1 := τ.2
  choose f hf e using hS
  have := Fintype.ofFinite S
  refine ⟨Finset.univ.sup f, (Finset.sup_lt_iff hκ).mpr fun τ _ => hf τ, fun y hy => ?_⟩
  let τ : S := ⟨_, y, hy, rfl⟩
  exact ⟨f τ, Finset.le_sup (Finset.mem_univ τ), (e τ).symm⟩

/-- Every point below ω^e lies below some ω^g with g + e₀ ≤ e. -/
def Fill (e₀ e : Ordinal.{u}) : Prop := ∀ y < ω ^ e, ∃ g, g + e₀ ≤ e ∧ y < ω ^ g

/-- **Small elementary parts.** -/
theorem small {Λ : Ordinal.{u}} (hΛ : IsPrincipal (· + ·) Λ) (h0 : Λ ≠ 0) (lim : Order.IsSuccLimit Λ) (k : ℕ) :
    ∃ e₀ < Λ, 0 < e₀ ∧ ∀ e ≤ Λ, Fill e₀ e → ∀ {n : ℕ} (t : Fin n → Ordinal.{u}), (∀ i, t i < ω ^ e) →
      (∃ z, t z = 0) → tp (ω ^ e) k t = tp (ω ^ Λ) k t := by
  obtain ⟨β, hβ, rep⟩ := exists_bound (ω ^ Λ) (opow_pos _ omega0_pos) k
  obtain ⟨g₀, hg₀, l₀⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero lim).mp hβ
  have one : (1 : Ordinal.{u}) < Λ := by
    simpa using lim.succ_lt (pos_iff_ne_zero.mpr h0)
  refine ⟨max g₀ 1, max_lt hg₀ one, lt_max_of_lt_right one_pos, fun e he F => ?_⟩
  have key : ∀ j ≤ k, ∀ {n : ℕ} (t : Fin n → Ordinal.{u}), (∀ i, t i < ω ^ e) →
      (∃ z, t z = 0) → tp (ω ^ e) j t = tp (ω ^ Λ) j t := by
    intro j
    induction j with
    | zero => intro _ n t _ _; exact tp_zero.mpr ⟨fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
    | succ j ih =>
      intro hj n t ht ⟨z, hz⟩
      have ext {y : Ordinal.{u}} (hy : y < ω ^ e) : ∀ i, sn t y i < ω ^ e := fun i => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [sn_last]; exact hy
        · rw [sn_cast]; exact ht i
      have IH {y : Ordinal.{u}} (hy : y < ω ^ e) : tp (ω ^ e) j (sn t y) = tp (ω ^ Λ) j (sn t y) :=
        ih (by omega) _ (ext hy) ⟨z.castSucc, by rw [sn_cast, hz]⟩
      refine tp_succ.mpr ⟨fun y hy => ⟨y, hy.trans_le (opow_le_opow_right omega0_pos he), IH hy⟩, fun y hy => ?_⟩
      -- one g for the whole tuple
      choose g hg lg using fun i => F (t i) (ht i)
      obtain ⟨i₀, -, mx⟩ := Finset.exists_max_image Finset.univ g ⟨z, Finset.mem_univ z⟩
      have lt (i) : t i < ω ^ g i₀ := (lg i).trans_le (opow_le_opow_right omega0_pos (mx i (Finset.mem_univ i)))
      have gΛ : g i₀ < Λ := lt_of_lt_of_le (lt_add_of_pos_right _ (lt_max_of_lt_right one_pos)) ((hg i₀).trans he)
      have full : ω ^ g i₀ * ω ^ Λ = ω ^ Λ := by rw [← opow_add, hΛ.add_eq_right_of_le gΛ le_rfl]
      have p : 0 < ω ^ g i₀ := opow_pos _ omega0_pos
      have hq : y / ω ^ g i₀ < ω ^ Λ := (MainMeasCalc.div_le_self' _ _).trans_lt hy
      obtain ⟨q', hq', eq⟩ := rep _ hq
      have hb : y % ω ^ g i₀ < ω ^ g i₀ := Ordinal.mod_lt _ p.ne'
      have y'lt : ω ^ g i₀ * q' + y % ω ^ g i₀ < ω ^ e := by
        have q'l : q' < ω ^ g₀ := hq'.trans_lt l₀
        have := (lex_lt (q := q') (r := ω ^ g₀) (c := 0) hb p).mpr (.inl q'l)
        rw [add_zero, ← opow_add] at this
        refine this.trans_le (opow_le_opow_right omega0_pos (le_trans ?_ (hg i₀)))
        exact add_le_add_right (le_max_left _ _) _
      refine ⟨_, y'lt, (IH y'lt).trans ?_⟩
      have qq : tp (ω ^ Λ) j (sn (zs n) q') = tp (ω ^ Λ) j (sn (zs n) (y / ω ^ g i₀)) := by
        have := tp_vars (sn (fun _ : Fin n => (0 : Fin 2)) 1)
          (tp_mono (opow_pos _ omega0_pos) (show j ≤ k by omega) eq.symm)
        have f (a : Ordinal.{u}) : ![0, a] ∘ sn (fun _ : Fin n => (0 : Fin 2)) 1 = sn (zs n) a := by
          funext i
          refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [sn]
        rwa [f, f] at this
      have bb : ∀ i, sn t (y % ω ^ g i₀) i < ω ^ g i₀ := fun i => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [sn_last]; exact hb
        · rw [sn_cast]; exact lt i
      have := prod (γ := g i₀) (γ' := g i₀) (κ := ω ^ Λ) (κ' := ω ^ Λ) j bb bb (opow_pos _ omega0_pos)
        ⟨z.castSucc, by rw [sn_cast]⟩ rfl qq
      rw [full] at this
      have f (a : Ordinal.{u}) : (fun i => ω ^ g i₀ * sn (zs n) a i + sn t (y % ω ^ g i₀) i) =
          sn t (ω ^ g i₀ * a + y % ω ^ g i₀) := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [sn]
      rwa [f, f, Ordinal.div_add_mod] at this
  intro n t
  exact key k le_rfl t

end LogicUnity.CrossRepo.MainMeasSum
