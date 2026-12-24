import LogicUnity.CrossRepo.RoadCrossRootMainBenchElfIter

/-!
# Which relations between ordinals factor through sizes of steps?

A calculus of finite closed sets (`Cal γ`) sees a relation R on m-tuples if R only depends on the pattern and the places of the tuple in it.

* `Cal.Dep`, `Cal.dep_iff`: **this is the same as: the embeddings of γ keep and reflect R.**
* `Steps`: R breaks up into sizes of steps: some stage `tower n` sees R. `dep_mono`: then all later stages see it. `Steps.below`: **then each finite tuple has the same order and the same R-facts as a
  tuple below `tow n`**; `Steps.first`: so R holds somewhere below ε₀ if at all. `not_steps`: the test in the negative direction.
* `step_add`, `tower_fix`: a step map is additive, and the maps of stage n+2 fix every ordinal below `tow n`.
* Relations that break up: `steps_const` (x = c for c < ε₀), `steps_add`, `steps_indec`. `steps_shift`: **β + x = y breaks up iff β < ε₀**. `steps_mul`: ω^c·x = y for c < ε₀.
* Relations that do not: `not_steps_pow` (y = ω^x).
-/

namespace LogicUnity.CrossRepo.MainBenchBys
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainBenchElf
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos)

set_option autoImplicit false
universe u

abbrev Rl (m : ℕ) := (Fin m → Ordinal.{u}) → Prop

/-- **The calculus sees R**: R depends only on the pattern and the places. -/
def Dep {γ : Ordinal.{u}} (C : Cal γ) {m : ℕ} (R : Rl.{u} m) : Prop :=
  ∀ D c c', C.Copy D c → C.Copy D c' → ∀ s : Fin m → ℕ, (∀ i, s i < C.size D) → (R (c ∘ s) ↔ R (c' ∘ s))

section
variable {γ : Ordinal.{u}} {C : Cal γ} {m : ℕ} {R : Rl.{u} m}

theorem Dep.up (H : Dep C R) {A : Set Ordinal.{u}} (hA : IsLowerSet A) {g : Ordinal.{u} → Ordinal.{u}} (hg : C.Emb A g) {ρ : Fin m → Ordinal.{u}} (h : ∀ i, ρ i ∈ A) : R (g ∘ ρ) ↔ R ρ := by
  obtain ⟨D, c, hc, sub, bd⟩ := C.hull_in hA (Set.finite_range ρ) (Set.range_subset_iff.mpr h)
  choose s hs e using fun i => sub ⟨i, rfl⟩
  obtain rfl : c ∘ s = ρ := funext e
  exact H D (g ∘ c) c ((C.emb_iff hA).mp hg D c hc bd) hc s hs

/-- **R depends only on the pattern iff the embeddings of γ keep and reflect it.** -/
theorem dep_iff : Dep C R ↔ ∀ g, C.Emb (Iio γ) g → ∀ ρ : Fin m → Ordinal.{u}, (∀ i, ρ i < γ) → (R (g ∘ ρ) ↔ R ρ) := by
  refine ⟨fun H g hg ρ h => H.up (isLowerSet_Iio γ) hg h, fun H D c c' hc hc' s hs => ?_⟩
  have key {c : ℕ → Ordinal.{u}} (hc : C.Copy D c) : R (c ∘ s) ↔ R (C.low D ∘ s) := by
    obtain ⟨g, hg, e⟩ := C.embed hc
    have : c ∘ s = g ∘ (C.low D ∘ s) := funext fun i => (e _ (hs i)).symm
    rw [this]; exact H g hg _ fun i => C.low_lt D _ (hs i)
  exact (key hc).trans (key hc').symm

end

/-- An embedding of one stage is an embedding of the stage before. -/
theorem emb_down : ∀ (n : ℕ) {A : Set Ordinal.{u}} {g : Ordinal.{u} → Ordinal.{u}}, IsLowerSet A → (tower (n+1)).Emb A g → (tower n).Emb A g
  | 0, _, _, hA, h => (tower 1).emb_mono hA h
  | n+1, _, _, hA, ⟨h, hh, a, b⟩ => ⟨h, emb_down n (lower_exp hA) hh, a, b⟩

theorem dep_succ {n m : ℕ} {R : Rl.{u} m} (H : Dep (tower n) R) : Dep (tower (n+1)) R :=
  dep_iff.mpr fun _ hg _ h => H.up (isLowerSet_Iio _) (emb_down n (isLowerSet_Iio _) hg) h

theorem dep_mono {n k m : ℕ} {R : Rl.{u} m} (l : n ≤ k) (H : Dep (tower n) R) : Dep (tower k) R := by
  induction k, l using Nat.le_induction with
  | base => exact H
  | succ k _ ih => exact dep_succ ih

/-- **R breaks up into sizes of steps.** -/
def Steps {m : ℕ} (R : Rl.{u} m) : Prop := ∃ n, Dep (tower n) R

namespace Steps
variable {m k : ℕ} {R R' : Rl.{u} m}

theorem and (h : Steps R) (h' : Steps R') : Steps fun ρ => R ρ ∧ R' ρ := by
  obtain ⟨n, h⟩ := h; obtain ⟨n', h'⟩ := h'
  exact ⟨max n n', fun D c c' hc hc' s hs => and_congr (dep_mono (le_max_left _ _) h D c c' hc hc' s hs) (dep_mono (le_max_right _ _) h' D c c' hc hc' s hs)⟩

theorem not (h : Steps R) : Steps fun ρ => ¬ R ρ := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, fun D c c' hc hc' s hs => not_congr (h D c c' hc hc' s hs)⟩

/-- Other variables, also twice the same. -/
theorem sub (h : Steps R) (f : Fin m → Fin k) : Steps fun ρ : Fin k → Ordinal.{u} => R (ρ ∘ f) := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, fun D c c' hc hc' s hs => h D c c' hc hc' (s ∘ f) fun i => hs _⟩

theorem congr (h : Steps R) (e : ∀ ρ, R ρ ↔ R' ρ) : Steps R' := (funext fun ρ => propext (e ρ) : R = R') ▸ h

theorem lt (i j : Fin m) : Steps fun ρ : Fin m → Ordinal.{u} => ρ i < ρ j :=
  ⟨0, dep_iff.mpr fun _ hg _ h => StrictMonoOn.lt_iff_lt hg (h i) (h j)⟩

/-- **Each finite tuple is the image of a tuple below `tow n` with the same order and the same R-facts**, for any choice of m places. -/
theorem below (h : Steps R) : ∃ n, ∀ (k : ℕ) (ρ : Fin k → Ordinal.{u}), ∃ ρ' : Fin k → Ordinal.{u}, (∀ i, ρ' i < tow n) ∧ (∀ i j, ρ' i < ρ' j ↔ ρ i < ρ j) ∧ ∀ f : Fin m → Fin k, R (ρ' ∘ f) ↔ R (ρ ∘ f) := by
  obtain ⟨n, h⟩ := h
  refine ⟨n, fun k ρ => ?_⟩
  obtain ⟨g, ρ', hg, l, rfl⟩ := (tower n).from_below ρ
  exact ⟨ρ', l, fun i j => (((tower n).emb_mono (isLowerSet_Iio _) hg).lt_iff_lt (l i) (l j)).symm, fun f => (h.up (isLowerSet_Iio _) hg fun i => l (f i)).symm⟩

theorem first (h : Steps R) {ρ : Fin m → Ordinal.{u}} (r : R ρ) : ∃ ρ', (∀ i, ρ' i < ε₀) ∧ R ρ' := by
  obtain ⟨n, h⟩ := h.below
  obtain ⟨ρ', l, -, e⟩ := h m ρ
  exact ⟨ρ', fun i => (l i).trans (tow_lt n), (e id).mpr r⟩

end Steps

/-- **The test, negative direction**: a relation that occurs, but never below ε₀, does not break up into sizes of steps. -/
theorem not_steps {m : ℕ} {R : Rl.{u} m} {ρ : Fin m → Ordinal.{u}} (r : R ρ) (h : ∀ ρ', R ρ' → ∃ i, ε₀ ≤ ρ' i) : ¬ Steps R := fun H => by
  obtain ⟨ρ', l, r'⟩ := H.first r
  obtain ⟨i, hi⟩ := h ρ' r'
  exact absurd (l i) (not_lt.mpr hi)

/-! ### Step maps -/

section
variable {γ : Ordinal.{u}} {C : Cal γ} {g h : Ordinal.{u} → Ordinal.{u}}

/-- **A step map is additive.** -/
theorem step_add (H : ∀ x ε : Ordinal.{u}, x + ω ^ ε < ω ^ γ → g (x + ω ^ ε) = g x + ω ^ h ε) (g0 : g 0 = 0) {x y : Ordinal.{u}} (hx : x < ω ^ γ) (hy : y < ω ^ γ) : g (x + y) = g x + g y := by
  have add {a b : Ordinal.{u}} (ha : a < ω ^ γ) (hb : b < ω ^ γ) : a + b < ω ^ γ := isPrincipal_add_omega0_opow γ ha hb
  obtain ⟨n, φ, k, rfl⟩ : ∃ (n : ℕ) (φ : ℕ → Ordinal.{u}), (∀ s < n, φ s < γ) ∧ su φ n = y := by
    obtain ⟨l, hl, rfl⟩ := exists_sums y hy
    exact ⟨l.length, fun s => l.getD s 0, fun s hs => by simp only [List.getD_eq_getElem _ _ hs]; exact hl _ (List.getElem_mem hs), by
      rw [su_sm]
      conv_rhs => rw [← List.map_id l]
      have : l = (List.range l.length).map fun s => l.getD s 0 := List.ext_getElem (by simp) fun i h1 h2 => by simp [h1]
      conv_rhs => rw [List.map_id, this]
      rw [sm_map]; rfl⟩
  clear hy
  induction n with
  | zero => rw [su, add_zero, g0, add_zero]
  | succ n ih =>
    have l : su φ n < ω ^ γ := su_lt.mpr fun s hs => k s (by omega)
    have l' : ω ^ φ n < ω ^ γ := pwlt.mpr (k n (by omega))
    rw [su, ← add_assoc, H _ _ (add (add hx l) l'), H _ _ (add l l'), ih fun s hs => k s (by omega), add_assoc]

theorem embL_add (hg : (lift C).Emb (Iio (ω ^ γ)) g) {x y : Ordinal.{u}} (hx : x < ω ^ γ) (hy : y < ω ^ γ) : g (x + y) = g x + g y := by
  obtain ⟨h, -, g0, H⟩ := hg
  exact step_add (fun x ε l => H x ε l) (g0 (pw_pos γ)) hx hy

end

/-- **The maps of stage n+2 fix every ordinal below `tow n`.** -/
theorem tower_fix : ∀ (n : ℕ) {g : Ordinal.{u} → Ordinal.{u}}, (tower (n+2)).Emb (Iio (tow (n+2))) g → ∀ x < tow n, g x = x := by
  have low (n : ℕ) {g h : Ordinal.{u} → Ordinal.{u}} (g0 : g 0 = 0) (H : ∀ x ε : Ordinal.{u}, x + ω ^ ε < tow (n+1) → g (x + ω ^ ε) = g x + ω ^ h ε) {δ : Ordinal.{u}} (k : ∀ ε < δ, h ε = ε) (l : δ ≤ tow n) :
      ∀ x < ω ^ δ, g x = x := by
    intro x hx
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      obtain ⟨l1, hl, rfl⟩ := exists_sums x hx
      rcases List.eq_nil_or_concat l1 with rfl | ⟨t, a, rfl⟩
      · exact g0
      · have e : sm id (t ++ [a]) = sm id t + ω ^ a := by rw [LogicUnity.CrossRepo.MainBenchEnx.smp_app]; simp [sm]
        rw [List.concat_eq_append] at *
        rw [e] at hx ih ⊢
        have lt : sm id t < sm id t + ω ^ a := MainBenchMrp.lt_add_pw _ _
        rw [H _ _ (hx.trans_le (pwle.mpr l)), ih _ lt (lt.trans hx), k a (hl a (by simp))]
  intro n
  induction n with
  | zero =>
    rintro g ⟨h, ⟨h', -, h0, -⟩, g0, H⟩ x hx
    obtain ⟨m, rfl⟩ := lt_omega0.mp hx
    have h0 : h 0 = 0 := h0 (show ω ^ (0 : Ordinal.{u}) < tow 2 from pwlt.mpr (pw_pos _))
    refine low 1 (g0 (pw_pos _)) (fun x ε l => H x ε l) (δ := 1) (fun ε hε => by rw [Order.lt_one_iff.mp hε, h0]) ?_ _ (by rw [opow_one]; exact natCast_lt_omega0 m)
    exact Order.one_le_iff_pos.mpr (pw_pos _)
  | succ n ih =>
    rintro g ⟨h, hh, g0, H⟩ x hx
    have e : {ε : Ordinal.{u} | ω ^ ε ∈ Iio (tow (n+3))} = Iio (tow (n+2)) := Set.ext fun ε => pwlt
    exact low (n+2) (g0 (pw_pos _)) (fun x ε l => H x ε l) (ih (by rw [← e]; exact hh)) (tow_mono (show n < n+2 by omega)).le x hx

/-! ### Relations that break up -/

/-- A point c < ε₀ as a name. -/
theorem steps_const {c : Ordinal.{u}} (hc : c < ε₀) : Steps fun ρ : Fin 1 → Ordinal.{u} => ρ 0 = c := by
  obtain ⟨n, hn⟩ := tow_cof hc
  refine ⟨n+2, dep_iff.mpr fun g hg ρ h => ?_⟩
  have m := (tower (n+2)).emb_mono (isLowerSet_Iio _) hg
  have l : c < tow (n+2) := hn.trans (tow_mono (show n < n+2 by omega))
  have := m.injOn.eq_iff (h 0) l
  rwa [tower_fix n hg c hn] at this

/-- x + y = z. -/
theorem steps_add : Steps fun ρ : Fin 3 → Ordinal.{u} => ρ 0 + ρ 1 = ρ 2 := by
  refine ⟨1, dep_iff.mpr fun g hg ρ h => ?_⟩
  change g (ρ 0) + g (ρ 1) = g (ρ 2) ↔ _
  rw [← embL_add hg (h 0) (h 1)]
  exact ((tower 1).emb_mono (isLowerSet_Iio _) hg).injOn.eq_iff (isPrincipal_add_omega0_opow _ (h 0) (h 1)) (h 2)

/-- x = ω^e for some e. -/
theorem steps_indec : Steps fun ρ : Fin 1 → Ordinal.{u} => ∃ e : Ordinal.{u}, ρ 0 = ω ^ e := by
  refine ⟨1, dep_iff.mpr fun g hg ρ h => ?_⟩
  have m := (tower 1).emb_mono (isLowerSet_Iio _) hg
  have gg := hg
  obtain ⟨h', -, g0, H⟩ := hg
  have g0 : g 0 = 0 := g0 (pw_pos _)
  change (∃ e : Ordinal.{u}, g (ρ 0) = ω ^ e) ↔ _
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨l, hl, k⟩ := exists_sums (ρ 0) (h 0)
    rcases List.eq_nil_or_concat l with rfl | ⟨t, a, rfl⟩
    · have : ρ 0 = 0 := k.symm
      rw [this, g0] at he; exact absurd he (pw_pos e).ne
    · rw [List.concat_eq_append, LogicUnity.CrossRepo.MainBenchEnx.smp_app] at k
      have k : ρ 0 = sm id t + ω ^ a := by rw [← k]; simp [sm]
      refine ⟨a, ?_⟩
      by_contra q
      have l1 : sm id t < ρ 0 := k ▸ MainBenchMrp.lt_add_pw _ _
      have l2 : ω ^ a < ρ 0 := lt_of_le_of_ne (k ▸ le_add_self) (Ne.symm q)
      have := isPrincipal_add_omega0_opow e (he ▸ m (l1.trans (h 0)) (h 0) l1) (he ▸ m (l2.trans (h 0)) (h 0) l2)
      change g (sm id t) + g (ω ^ a) < _ at this
      rw [← embL_add gg (l1.trans (h 0)) (l2.trans (h 0)), ← k, he] at this
      exact lt_irrefl _ this
  · rintro ⟨e, he⟩
    refine ⟨h' e, ?_⟩
    have := H 0 e (by rw [zero_add, ← he]; exact h 0)
    rwa [zero_add, ← he, g0, zero_add] at this

/-- **The relation β + x = y breaks up iff β < ε₀.** -/
theorem steps_shift {β : Ordinal.{u}} : (Steps fun ρ : Fin 2 → Ordinal.{u} => β + ρ 0 = ρ 1) ↔ β < ε₀ := by
  constructor
  · intro H
    obtain ⟨ρ, l, e⟩ := H.first (ρ := ![0, β]) (by simp)
    exact lt_of_le_of_lt (le_self_add.trans e.le) (l 1)
  · intro hβ
    obtain ⟨n, hn⟩ := tow_cof hβ
    refine ⟨n+2, dep_iff.mpr fun g hg ρ h => ?_⟩
    have l : β < tow (n+2) := hn.trans (tow_mono (show n < n+2 by omega))
    change β + g (ρ 0) = g (ρ 1) ↔ _
    conv_lhs => rw [← tower_fix n hg β hn]
    rw [← embL_add hg l (h 0)]
    exact ((tower (n+2)).emb_mono (isLowerSet_Iio _) hg).injOn.eq_iff (isPrincipal_add_omega0_opow _ l (h 0)) (h 1)

/-- **ω^c·x = y**, for c < ε₀. -/
theorem steps_mul {c : Ordinal.{u}} (hc : c < ε₀) : Steps fun ρ : Fin 2 → Ordinal.{u} => ω ^ c * ρ 0 = ρ 1 := by
  obtain ⟨n, hn⟩ := tow_cof hc
  have l : c < tow (n+2) := hn.trans (tow_mono (show n < n+2 by omega))
  refine ⟨n+3, dep_iff.mpr fun g hg ρ h => ?_⟩
  have m := (tower (n+3)).emb_mono (isLowerSet_Iio _) hg
  obtain ⟨h', hh, g0, H⟩ := hg
  have g0 : g 0 = 0 := g0 (pw_pos _)
  rw [show {ε : Ordinal.{u} | ω ^ ε ∈ Iio (tow (n+3))} = Iio (tow (n+2)) from Set.ext fun ε => pwlt] at hh
  have key : ∀ x : Ordinal.{u}, x < ω ^ tow (n+2) → ω ^ c * x < ω ^ tow (n+2) ∧ g (ω ^ c * x) = ω ^ c * g x := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro hx
      obtain ⟨t, ht, rfl⟩ := exists_sums x hx
      rcases List.eq_nil_or_concat t with rfl | ⟨t, a, rfl⟩
      · rw [show sm id ([] : List Ordinal.{u}) = 0 from rfl, mul_zero, g0, mul_zero]; exact ⟨pw_pos _, rfl⟩
      · have e : sm id (t.concat a) = sm id t + ω ^ a := by rw [List.concat_eq_append, LogicUnity.CrossRepo.MainBenchEnx.smp_app]; simp [sm]
        have la : a < tow (n+2) := ht a (by simp)
        rw [e] at hx ih ⊢
        have lt : sm id t < sm id t + ω ^ a := MainBenchMrp.lt_add_pw _ _
        obtain ⟨i1, i2⟩ := ih _ lt (lt.trans hx)
        have b : ω ^ c * (sm id t + ω ^ a) = ω ^ c * sm id t + ω ^ (c + a) := by rw [mul_add, ← opow_add]
        have k : ω ^ c * sm id t + ω ^ (c + a) < ω ^ tow (n+2) := isPrincipal_add_omega0_opow _ i1 (pwlt.mpr (isPrincipal_add_omega0_opow _ l la))
        rw [b]
        refine ⟨k, ?_⟩
        rw [H _ _ k, H _ _ hx, i2, embL_add hh l la, tower_fix n hh c hn, mul_add, ← opow_add]
  change ω ^ c * g (ρ 0) = g (ρ 1) ↔ _
  rw [← (key _ (h 0)).2]
  exact m.injOn.eq_iff (key _ (h 0)).1 (h 1)

/-! ### Relations that do not -/

/-- **y = ω^x does not break up**: x = ω^x has no solution below ε₀. -/
theorem not_steps_pow : ¬ Steps fun ρ : Fin 2 → Ordinal.{u} => ρ 1 = ω ^ ρ 0 := fun H =>
  not_steps (R := fun ρ : Fin 1 → Ordinal.{u} => ρ 0 = ω ^ ρ 0) (ρ := fun _ => ε₀) (omega0_opow_epsilon 0).symm
    (fun _ r => ⟨0, epsilon_zero_le_of_omega0_opow_le r.symm.le⟩) (H.sub fun _ => 0)

end LogicUnity.CrossRepo.MainBenchBys
