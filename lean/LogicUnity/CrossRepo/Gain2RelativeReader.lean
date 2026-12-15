import LogicUnity.CrossRepo.Gain2PNUniform

/-! The relative reader on the tower of bases, and the count calculus for it
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-RELATIVE-draft.md`).

A-R1041 (`Gain2TowerBlind`) left one placement of the frame reads open, (iv): frame `c` is
read against the *actual* bottoms of the outer frames its list reads. This file builds it.

* `readAll k j n`: **deferral by recursion on the frame stack.** An object of type
  `Fn X_(k+1+j) n` whose value is chosen from the `X_k` bottom of its eventual full
  evaluation. `j = 0, n = 0` is `dg` one level down (`readAll_zero`); larger `j` pushes the
  read through every intermediate base.
* The atoms at `X_2` (`RA θ`): frame 0 is the deferred diagonal read `A0`
  (`G ↦ G^(ω^(μ₁ y))`, `y` the `X_1` bottom); frame 1 reads its `X_2` bottom `w` and the
  `X_1` bottom `y` and iterates `θ w y` times. The relative reader of A-R1041 §4 is
  `θ w y = ω^(μ₁ (w 0 S y) - μ₁ y)` (`relθ`). Every `RA θ` is a fixed functional, so
  A-R1028's limit laws hold for it by definition.
* The count calculus: `itO` (ordinal iteration), `CountsBy v c` (an `X_2` element moves
  every `X_1` bottom of count `t` to count `c t`) and `IterBy g a` (an endomap of `X_2`
  turns counts `c` into `c^(a)`). The iteration laws at levels 0, 1 and 2
  (`iterBy_itT`, `iterBy_P0_itT`, `iterBy_P1_itT`) are exact.

The counterexample built from these is in `Gain2RelativeCounter`. -/
namespace LogicUnity.CrossRepo.Gain2Relative
open Ordinal Order LogicUnity.CrossRepo.Gain2Body
open LogicUnity.CrossRepo.Gain2BodyForest LogicUnity.CrossRepo.Gain2PNUniform

/-! ### A-R1041's tower data

Verbatim copies of `Gain2TowerBlind.{T, B, Z, Sc, μ, dg, DAt}` (that module imports the
whole `DeepRequests` closure, which does not elaborate under the 8 GB address-space limit
used for this lane). `Gain2RelativeBridge` proves that the copies are the originals (`rfl`). -/

/-- The tower `X_r`. -/
abbrev T (r : ℕ) : Type 1 := Tower O r

/-- Its supremum data. -/
noncomputable abbrev B (r : ℕ) : SupBase (T r) := towerBase ordinalBase r

/-- Canonical zero. -/
noncomputable def Z : (r : ℕ) → T r
  | 0 => (0 : O)
  | _+1 => fun _ _ x => x

/-- Canonical successor. -/
noncomputable def Sc : (r : ℕ) → T r → T r
  | 0 => show O → O from fun a => Order.succ a
  | _+1 => fun N e G x => G (N e G x)

/-- The count: evaluate down the tower against the canonical zero and successor. -/
noncomputable def μ : (r : ℕ) → T r → O
  | 0 => fun a => a
  | r+1 => fun N => μ r (N 0 (Sc r) (Z r))

/-- A diagonal read: the object reads the `X_r` bottom of its own full application. -/
def dg {r : ℕ} : (e : ℕ) → (T r → Fn (T r) (e+1)) → Fn (T r) (e+1)
  | 0, h => fun x => h x x
  | e+1, h => fun a => dg e (fun y => h y a)

/-- The frame-0 atom at `X_1`: `G ↦ G^(ω^(μ 1 y))` at the bottom `y` of each application. -/
noncomputable def DAt : Atoms (T 1) := fun _ e G => dg e (fun y => itT (B 1) e G (ω ^ μ 1 y))

theorem μ_zero1 : μ 1 (Z 1) = 0 := rfl

theorem μ_succ1 (N : T 1) : μ 1 (Sc 1 N) = μ 1 N + 1 := by
  change Order.succ (μ 1 N) = _
  exact Order.succ_eq_add_one _

theorem μ_ordSup1 (l : O) (a : Set.Iio l → T 1) :
    μ 1 ((B 1).ordSup l a) = ⨆ j, μ 1 (a j) := rfl

/-- On `X_1`, transfinite iteration of the successor adds its count. -/
theorem μ_itT (β : O) (y : T 1) : μ 1 (itT (B 1) 0 (Sc 1) β y) = μ 1 y + β := by
  induction β using Ordinal.limitRecOn with
  | zero => rw [itT_zero, add_zero]
  | add_one a ih => rw [itT_succ, μ_succ1, ih, add_assoc]
  | limit l hl ih =>
    rw [itT_limit _ hl]
    change μ 1 ((B 1).ordSup l _) = _
    rw [μ_ordSup1]
    have e : (fun j : Set.Iio l => μ 1 (itT (B 1) 0 (Sc 1) j.1 y)) = fun j => μ 1 y + j.1 :=
      funext fun j => ih j.1 j.2
    change (⨆ j : Set.Iio l, μ 1 (itT (B 1) 0 (Sc 1) j.1 y)) = _
    rw [e]
    apply le_antisymm
    · exact Ordinal.iSup_le fun j => (add_lt_add_iff_left _).2 j.2 |>.le
    · refine (Ordinal.add_le_iff_of_isSuccLimit hl).2 fun b hb => ?_
      exact Ordinal.le_iSup (fun i : Set.Iio l => μ 1 y + i.1) ⟨b, hb⟩

/-! ### Ordinal iteration -/

/-- Transfinite iteration of an ordinal function (suprema at limits). -/
noncomputable def itO (c : O → O) (α : O) (t : O) : O :=
  Ordinal.limitRecOn (motive := fun _ => O) α t (fun _ s => c s)
    (fun l _ ih => ⨆ j : Set.Iio l, ih j.1 j.2)

theorem itO_zero (c : O → O) (t : O) : itO c 0 t = t := by
  unfold itO; rw [limitRecOn_zero]

theorem itO_succ (c : O → O) (α t : O) : itO c (α+1) t = c (itO c α t) := by
  unfold itO; rw [limitRecOn_add_one]

theorem itO_limit (c : O → O) {l : O} (hl : IsSuccLimit l) (t : O) :
    itO c l t = ⨆ j : Set.Iio l, itO c j.1 t := by
  unfold itO; rw [limitRecOn_limit _ _ _ _ hl]

theorem itO_one (c : O → O) (t : O) : itO c 1 t = c t := by
  simpa only [zero_add, itO_zero] using itO_succ c 0 t

theorem itO_two (c : O → O) (t : O) : itO c 2 t = c (c t) := by
  rw [← one_add_one_eq_two, itO_succ, itO_one]

/-- Monotone and inflationary. -/
def Good (c : O → O) : Prop := Monotone c ∧ ∀ t, t ≤ c t

section
variable {c : O → O} (hc : Good c)
include hc

theorem itO_count_mono {α β : O} (h : α ≤ β) (t : O) : itO c α t ≤ itO c β t := by
  induction β using Ordinal.limitRecOn generalizing α with
  | zero => rw [nonpos_iff_eq_zero.1 h]
  | add_one b ih =>
    rcases h.lt_or_eq with h' | h'
    · exact (ih (Order.lt_add_one_iff.1 h')).trans (by rw [itO_succ]; exact hc.2 _)
    · rw [h']
  | limit l hl ih =>
    rcases h.lt_or_eq with h' | rfl
    · rw [itO_limit c hl]
      exact Ordinal.le_iSup (fun j : Set.Iio l => itO c j.1 t) ⟨α, h'⟩
    · exact le_rfl

theorem itO_mono (α : O) : Monotone (itO c α) := by
  induction α using Ordinal.limitRecOn with
  | zero => intro s t h; rwa [itO_zero, itO_zero]
  | add_one b ih => intro s t h; rw [itO_succ, itO_succ]; exact hc.1 (ih h)
  | limit l hl ih =>
    intro s t h
    rw [itO_limit c hl, itO_limit c hl]
    exact Ordinal.iSup_le fun j => (ih j.1 j.2 h).trans
      (Ordinal.le_iSup (fun i : Set.Iio l => itO c i.1 t) j)

theorem itO_infl (α t : O) : t ≤ itO c α t := by
  have := itO_count_mono hc (show (0 : O) ≤ α by simp) t
  rwa [itO_zero] at this

theorem good_itO (α : O) : Good (itO c α) := ⟨itO_mono hc α, itO_infl hc α⟩

/-- **Additivity** of ordinal iteration. -/
theorem itO_add (a b t : O) : itO c (a+b) t = itO c b (itO c a t) := by
  induction b using Ordinal.limitRecOn with
  | zero => rw [add_zero, itO_zero]
  | add_one b ih => rw [← add_assoc, itO_succ, itO_succ, ih]
  | limit l hl ih =>
    have hl' : IsSuccLimit (a + l) := (isNormal_add_right a).map_isSuccLimit hl
    rw [itO_limit c hl', itO_limit c hl]
    apply le_antisymm
    · refine Ordinal.iSup_le fun j => ?_
      obtain ⟨δ, hδ, hjδ⟩ := ((isNormal_add_right a).lt_iff_exists_lt hl).1 j.2
      refine (itO_count_mono hc hjδ.le t).trans ?_
      rw [ih δ hδ]
      exact Ordinal.le_iSup (fun i : Set.Iio l => itO c i.1 (itO c a t)) ⟨δ, hδ⟩
    · refine Ordinal.iSup_le fun j => ?_
      rw [← ih j.1 j.2]
      exact Ordinal.le_iSup (fun i : Set.Iio (a + l) => itO c i.1 t)
        ⟨a + j.1, (add_lt_add_iff_left a).2 j.2⟩

/-- **Iterating an iterate** multiplies the counts. -/
theorem itO_mul {a : O} (ha : a ≠ 0) (b t : O) : itO (itO c a) b t = itO c (a*b) t := by
  induction b using Ordinal.limitRecOn with
  | zero => rw [mul_zero, itO_zero, itO_zero]
  | add_one b ih => rw [itO_succ, ih, mul_add_one, itO_add hc]
  | limit l hl ih =>
    have hm := isNormal_mul_right (pos_iff_ne_zero.2 ha)
    have hl' : IsSuccLimit (a * l) := hm.map_isSuccLimit hl
    rw [itO_limit _ hl, itO_limit c hl']
    apply le_antisymm
    · refine Ordinal.iSup_le fun j => ?_
      rw [ih j.1 j.2]
      exact Ordinal.le_iSup (fun i : Set.Iio (a * l) => itO c i.1 t)
        ⟨a * j.1, (mul_lt_mul_iff_right₀ (pos_iff_ne_zero.2 ha)).2 j.2⟩
    · refine Ordinal.iSup_le fun j => ?_
      obtain ⟨δ, hδ, hjδ⟩ := (hm.lt_iff_exists_lt hl).1 j.2
      refine (itO_count_mono hc hjδ.le t).trans ?_
      rw [← ih δ hδ]
      exact Ordinal.le_iSup (fun i : Set.Iio l => itO (itO c a) i.1 t) ⟨δ, hδ⟩

/-- A cofinal family of counts has the limit count as supremum. -/
theorem itO_iSup_cof {L : O} (hL : IsSuccLimit L) {ι : Type*} [Small.{0} ι] (g : ι → O)
    (hg : ∀ i, g i ≤ L) (hcof : ∀ γ < L, ∃ i, γ < g i) (t : O) :
    (⨆ i, itO c (g i) t) = itO c L t := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun i => itO_count_mono hc (hg i) t
  · rw [itO_limit c hL]
    refine Ordinal.iSup_le fun j => ?_
    obtain ⟨i, hi⟩ := hcof j.1 j.2
    exact (itO_count_mono hc hi.le t).trans (Ordinal.le_iSup (fun i => itO c (g i) t) i)

end

/-- Strict growth along the count, for a strictly inflationary `c`. -/
theorem itO_lt_count {c : O → O} (hc : Good c) (hs : ∀ t, t < c t) {α β : O} (h : α < β)
    (t : O) : itO c α t < itO c β t := by
  have h1 : itO c α t < itO c (α+1) t := by rw [itO_succ]; exact hs _
  exact h1.trans_le (itO_count_mono hc (Order.add_one_le_iff.2 h) t)

/-! ### Cofinality facts for the three iteration laws -/

theorem two_le_opow {a b : O} (ha : 2 ≤ a) (hb : b ≠ 0) : 2 ≤ a ^ b :=
  ha.trans (Ordinal.left_le_opow a (pos_iff_ne_zero.2 hb))

theorem one_lt_of_two_le {a : O} (ha : 2 ≤ a) : 1 < a :=
  lt_of_lt_of_le one_lt_two ha

/-- `a^ω = sup a^n`, as a cofinality statement. -/
theorem cof_pow_omega {a : O} (ha : 2 ≤ a) :
    IsSuccLimit (a ^ ω) ∧ (∀ n : ℕ, a ^ (n : O) ≤ a ^ ω) ∧
      ∀ γ < a ^ ω, ∃ n : ℕ, γ < a ^ (n : O) := by
  have h1 := one_lt_of_two_le ha
  refine ⟨isSuccLimit_opow h1 isSuccLimit_omega0, fun n =>
    opow_le_opow_right (zero_lt_one.trans h1) (natCast_lt_omega0 n).le, fun γ hγ => ?_⟩
  obtain ⟨e, he, hγe⟩ := (lt_opow_of_isSuccLimit (zero_lt_one.trans h1).ne' isSuccLimit_omega0).1 hγ
  obtain ⟨n, rfl⟩ := lt_omega0.1 he
  exact ⟨n, hγe⟩

/-- `a^l = sup_(j<l) a^j` at a limit `l`. -/
theorem cof_pow_limit {a l : O} (ha : 2 ≤ a) (hl : IsSuccLimit l) :
    IsSuccLimit (a ^ l) ∧ (∀ j : Set.Iio l, a ^ j.1 ≤ a ^ l) ∧
      ∀ γ < a ^ l, ∃ j : Set.Iio l, γ < a ^ j.1 := by
  have h1 := one_lt_of_two_le ha
  refine ⟨isSuccLimit_opow h1 hl, fun j => opow_le_opow_right (zero_lt_one.trans h1) j.2.le,
    fun γ hγ => ?_⟩
  obtain ⟨e, he, hγe⟩ := (lt_opow_of_isSuccLimit (zero_lt_one.trans h1).ne' hl).1 hγ
  exact ⟨⟨e, he⟩, hγe⟩

/-! ### Deferral by recursion on the frame stack -/

/-- **Deferred reads.** `readAll k j n h` is an object of type `Fn X_(k+1+j) n` whose value
is `h y`, where `y` is the `X_k` bottom reached when the object is fully evaluated down the
tower. Each extra level `j` defers the read through one more base. -/
noncomputable def readAll (k : ℕ) : (j n : ℕ) → (T k → Fn (T (k+1+j)) n) → Fn (T (k+1+j)) n
  | j, n+1, h => fun a => readAll k j n (fun y => h y a)
  | 0, 0, φ => show T (k+1) from fun e => dg (e+1) (fun y => φ y e)
  | j+1, 0, φ => show T (k+1+j+1) from fun e => readAll k j (e+2) (fun y => φ y e)
termination_by j n => (j, n)

/-- The one-level case is `dg` one base down. -/
theorem readAll_zero (k : ℕ) (φ : T k → T (k+1)) (e : ℕ) :
    readAll k 0 0 φ e = dg (e+1) (fun y => φ y e) := by
  rw [readAll]

theorem readAll_succ (k j n : ℕ) (h : T k → Fn (T (k+1+j)) (n+1)) (a : Fn (T (k+1+j)) n) :
    readAll k j (n+1) h a = readAll k j n (fun y => h y a) := by
  rw [readAll]

/-- At `X_2`, a deferred read of the `X_1` bottom, evaluated at level 0 against the
canonical successor from the bottom `y`, reads `y`. -/
theorem readAll_eval (φ : T 1 → T 2) (y : T 1) :
    readAll 1 0 0 φ 0 (Sc 1) y = φ y 0 (Sc 1) y := by
  rw [readAll_zero]; rfl

/-! ### The atoms at `X_2` -/

/-- Frame 0 at `X_2`: `G ↦ G^(ω^(μ₁ y))`, deferred to the `X_1` bottom `y`. -/
noncomputable def A0 : (e : ℕ) → Fn (T 2) (e+2) :=
  fun e G => readAll 1 0 (e+1) (fun y => itT (B 2) e G (ω ^ μ 1 y))

/-- Frame 1 at `X_2`, with iteration count `θ w y` read from the `X_2` bottom `w` and the
deferred `X_1` bottom `y`. -/
noncomputable def A1 (θ : T 2 → T 1 → O) : (e : ℕ) → Fn (T 2) (e+2) :=
  fun e G => dg e (fun w => readAll 1 0 (e+1) (fun y => itT (B 2) e G (θ w y)))

/-- The atom family at `X_2`. -/
noncomputable def RA (θ : T 2 → T 1 → O) : Atoms (T 2)
  | 0 => A0
  | _+1 => A1 θ

/-- The relative frame-1 value of A-R1041 §4(iv): how far `w` moves the actual bottom `y`. -/
noncomputable def rel (w : T 2) (y : T 1) : O := μ 1 (w 0 (Sc 1) y) - μ 1 y

/-- The relative reader: iterate `ω^(rel w y)` times. -/
noncomputable def relθ : T 2 → T 1 → O := fun w y => ω ^ rel w y

/-- The absolute variant (frame read against the canonical zero of `X_0` only). -/
noncomputable def absθ : T 2 → T 1 → O := fun w y => ω ^ μ 1 (w 0 (Sc 1) y)

/-! ### Counts -/

/-- `v` moves every `X_1` bottom of count `t` to count `c t`. -/
def CountsBy (v : T 2) (c : O → O) : Prop := ∀ y : T 1, μ 1 (v 0 (Sc 1) y) = c (μ 1 y)

/-- The endomap `g` of `X_2` turns counts `c` into `c^(a)`. -/
def IterBy (g : Fn (T 2) 1) (a : O) : Prop :=
  ∀ (v : T 2) (c : O → O), Good c → CountsBy v c → CountsBy (g v) (itO c a)

/-- **Doubling** `v ↦ v ⊕ v` (Church: `v` applied twice). It evaluates its second copy at the
bottom raised by the first. -/
def dbl : Fn (T 2) 1 := fun v e H x => v e H (v e H x)

theorem iterBy_dbl : IterBy dbl 2 := fun v c _ hv y => by
  change μ 1 (v 0 (Sc 1) (v 0 (Sc 1) y)) = _
  rw [hv, hv, itO_two]

/-- Countable suprema at `X_2` evaluate to suprema of counts. -/
theorem μ_sup2 (a : ℕ → T 2) (y : T 1) :
    μ 1 ((B 2).base.sup a 0 (Sc 1) y) = ⨆ n, μ 1 (a n 0 (Sc 1) y) := rfl

/-- Ordinal-indexed suprema at `X_2` evaluate to suprema of counts. -/
theorem μ_ordSup2 (l : O) (a : Set.Iio l → T 2) (y : T 1) :
    μ 1 ((B 2).ordSup l a 0 (Sc 1) y) = ⨆ j, μ 1 (a j 0 (Sc 1) y) := rfl

theorem iterBy_iterate {g : Fn (T 2) 1} {a : O} (hg : IterBy g a) (ha : a ≠ 0) (n : ℕ) :
    IterBy g^[n] (a ^ (n : O)) := by
  induction n with
  | zero =>
    intro v c hc hv y
    simp only [Function.iterate_zero, id, Nat.cast_zero, opow_zero, itO_one]
    exact hv y
  | succ n ih =>
    intro v c hc hv y
    rw [Function.iterate_succ_apply']
    have h := hg _ _ (good_itO hc _) (ih v c hc hv) y
    rw [h, itO_mul hc (opow_ne_zero _ ha), ← opow_add_one, Nat.cast_succ]

/-- **Level 0**: transfinite iteration of an `IterBy g a` map. -/
theorem iterBy_itT {g : Fn (T 2) 1} {a : O} (hg : IterBy g a) (ha : 2 ≤ a) (γ : O) :
    IterBy (itT (B 2) 0 g γ) (a ^ γ) := by
  have ha0 : a ≠ 0 := (zero_lt_two.trans_le ha).ne'
  induction γ using Ordinal.limitRecOn with
  | zero => intro v c _ hv y; rw [itT_zero, opow_zero, itO_one]; exact hv y
  | add_one b ih =>
    intro v c hc hv y
    rw [itT_succ]
    rw [hg _ _ (good_itO hc _) (ih v c hc hv) y, itO_mul hc (opow_ne_zero _ ha0), ← opow_add_one]
  | limit l hl ih =>
    intro v c hc hv y
    rw [itT_limit _ hl]
    change μ 1 ((B 2).ordSup l _ 0 (Sc 1) y) = _
    rw [μ_ordSup2]
    have e : (fun j : Set.Iio l => μ 1 (itT (B 2) 0 g j.1 v 0 (Sc 1) y)) =
        fun j => itO c (a ^ j.1) (μ 1 y) := funext fun j => ih j.1 j.2 v c hc hv y
    rw [e]
    obtain ⟨hL, hle, hcof⟩ := cof_pow_limit ha hl
    exact itO_iSup_cof hc hL _ hle hcof _

/-- `P 0` at `X_2`: ω-iteration of an `IterBy g a` map. -/
theorem iterBy_P0 {g : Fn (T 2) 1} {a : O} (hg : IterBy g a) (ha : 2 ≤ a) :
    IterBy (P (B 2).base 0 g) (a ^ ω) := by
  have ha0 : a ≠ 0 := (zero_lt_two.trans_le ha).ne'
  intro v c hc hv y
  change μ 1 ((B 2).base.sup (fun n => g^[n] v) 0 (Sc 1) y) = _
  rw [μ_sup2]
  have e : (fun n => μ 1 (g^[n] v 0 (Sc 1) y)) = fun n : ℕ => itO c (a ^ (n : O)) (μ 1 y) :=
    funext fun n => iterBy_iterate hg ha0 n v c hc hv y
  rw [e]
  obtain ⟨hL, hle, hcof⟩ := cof_pow_omega ha
  exact itO_iSup_cof hc hL _ hle hcof _

/-- **Level 1**: `(P 0)^β` turns `IterBy g a` into `IterBy (a^(ω^β))`. -/
theorem iterBy_P0_itT (β : O) : ∀ {g : Fn (T 2) 1} {a : O}, IterBy g a → 2 ≤ a →
    IterBy (itT (B 2) 1 (P (B 2).base 0) β g) (a ^ (ω ^ β)) := by
  induction β using Ordinal.limitRecOn with
  | zero => intro g a hg _; rw [itT_zero, opow_zero, opow_one]; exact hg
  | add_one b ih =>
    intro g a hg ha
    rw [itT_succ, opow_add_one, opow_mul]
    have hb : 2 ≤ a ^ (ω ^ b) := two_le_opow ha (opow_ne_zero _ omega0_ne_zero)
    exact iterBy_P0 (ih hg ha) hb
  | limit l hl ih =>
    intro g a hg ha v c hc hv y
    rw [itT_limit _ hl]
    change μ 1 ((B 2).ordSup l _ 0 (Sc 1) y) = _
    rw [μ_ordSup2]
    have e : (fun j : Set.Iio l => μ 1 (itT (B 2) 1 (P (B 2).base 0) j.1 g v 0 (Sc 1) y)) =
        fun j => itO c (a ^ (ω ^ j.1)) (μ 1 y) := funext fun j => ih j.1 j.2 hg ha v c hc hv y
    rw [e]
    have hl' : IsSuccLimit (ω ^ l) := isSuccLimit_opow one_lt_omega0 hl
    obtain ⟨hL, hle, hcof⟩ := cof_pow_limit ha hl'
    refine itO_iSup_cof hc hL (fun j : Set.Iio l => a ^ (ω ^ j.1))
      (fun j => hle ⟨_, (opow_lt_opow_iff_right one_lt_omega0).2 j.2⟩) (fun γ hγ => ?_) _
    obtain ⟨k, hk⟩ := hcof γ hγ
    obtain ⟨j, hj, hkj⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero hl).1 k.2
    exact ⟨⟨j, hj⟩, hk.trans ((opow_lt_opow_iff_right (one_lt_of_two_le ha)).2 hkj)⟩

/-- **Level 2**: `(P 1)^β (P 0)` turns `IterBy g a` into `IterBy (a^(ω^(ω^β)))`. -/
theorem iterBy_P1_itT (β : O) : ∀ {g : Fn (T 2) 1} {a : O}, IterBy g a → 2 ≤ a →
    IterBy (itT (B 2) 2 (P (B 2).base 1) β (P (B 2).base 0) g) (a ^ (ω ^ (ω ^ β))) := by
  induction β using Ordinal.limitRecOn with
  | zero =>
    intro g a hg ha
    rw [itT_zero, opow_zero, opow_one]; exact iterBy_P0 hg ha
  | add_one b ih =>
    intro g a hg ha v c hc hv y
    rw [itT_succ]
    change μ 1 ((B 2).base.sup (fun n =>
      (itT (B 2) 2 (P (B 2).base 1) b (P (B 2).base 0))^[n] g v) 0 (Sc 1) y) = _
    rw [μ_sup2]
    set B' := ω ^ (ω ^ b) with hB'
    have hB2 : (2 : O) ≤ B' := by
      have : (2 : O) ≤ ω := (natCast_lt_omega0 2).le
      exact this.trans (Ordinal.left_le_opow _ (opow_pos _ omega0_pos))
    have hit : ∀ n : ℕ, IterBy ((itT (B 2) 2 (P (B 2).base 1) b (P (B 2).base 0))^[n] g)
        (a ^ (B' ^ (n : O))) := by
      intro n
      induction n with
      | zero => simpa using hg
      | succ n ihn =>
        rw [Function.iterate_succ_apply']
        have h2 : 2 ≤ a ^ (B' ^ (n : O)) := two_le_opow ha (opow_ne_zero _ (by
          exact (zero_lt_two.trans_le hB2).ne'))
        have := ih ihn h2
        rw [Nat.cast_succ]
        rwa [← opow_mul, ← opow_add_one] at this
    have e : (fun n => μ 1 ((itT (B 2) 2 (P (B 2).base 1) b (P (B 2).base 0))^[n] g v
        0 (Sc 1) y)) = fun n : ℕ => itO c (a ^ (B' ^ (n : O))) (μ 1 y) :=
      funext fun n => hit n v c hc hv y
    rw [e]
    have hB : B' ^ ω = ω ^ (ω ^ (b+1)) := by rw [hB', ← opow_mul, ← opow_add_one]
    rw [← hB]
    obtain ⟨hL, hle, hcof⟩ := cof_pow_omega hB2
    have h1 := one_lt_of_two_le ha
    refine itO_iSup_cof hc (isSuccLimit_opow h1 hL) _
      (fun n => opow_le_opow_right (zero_lt_one.trans h1) (hle n)) (fun γ hγ => ?_) _
    obtain ⟨e', he', hγe⟩ := (lt_opow_of_isSuccLimit (zero_lt_one.trans h1).ne' hL).1 hγ
    obtain ⟨n, hn⟩ := hcof e' he'
    exact ⟨n, hγe.trans ((opow_lt_opow_iff_right h1).2 hn)⟩
  | limit l hl ih =>
    intro g a hg ha v c hc hv y
    rw [itT_limit _ hl]
    change μ 1 ((B 2).ordSup l _ 0 (Sc 1) y) = _
    rw [μ_ordSup2]
    have e : (fun j : Set.Iio l => μ 1 (itT (B 2) 2 (P (B 2).base 1) j.1 (P (B 2).base 0) g v
        0 (Sc 1) y)) = fun j => itO c (a ^ (ω ^ (ω ^ j.1))) (μ 1 y) :=
      funext fun j => ih j.1 j.2 hg ha v c hc hv y
    rw [e]
    have hl1 : IsSuccLimit (ω ^ l) := isSuccLimit_opow one_lt_omega0 hl
    have hl2 : IsSuccLimit (ω ^ (ω ^ l)) := isSuccLimit_opow one_lt_omega0 hl1
    have h1 := one_lt_of_two_le ha
    refine itO_iSup_cof hc (isSuccLimit_opow h1 hl2) _
      (fun j => opow_le_opow_right (zero_lt_one.trans h1)
        (opow_le_opow_right omega0_pos (opow_le_opow_right omega0_pos j.2.le)))
      (fun γ hγ => ?_) _
    obtain ⟨e1, he1, hγ1⟩ := (lt_opow_of_isSuccLimit (zero_lt_one.trans h1).ne' hl2).1 hγ
    obtain ⟨e2, he2, h12⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero hl1).1 he1
    obtain ⟨j, hj, h2j⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero hl).1 he2
    refine ⟨⟨j, hj⟩, hγ1.trans ((opow_lt_opow_iff_right h1).2
      (h12.trans ((opow_lt_opow_iff_right one_lt_omega0).2 h2j)))⟩

end LogicUnity.CrossRepo.Gain2Relative
