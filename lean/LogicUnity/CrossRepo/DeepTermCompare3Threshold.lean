import LogicUnity.CrossRepo.DeepTermCompare2
import LogicUnity.TrackA.MarkerBound

/-! # Markers after a nonempty forest: the threshold closed forms (component 6, step 3)

`DeepTermCompare2` handles markers `mark nil b`, whose incoming operator is `action 0`.
A marker after a nonempty forest acts on an operator `F` that is calibrated only above
a threshold. This file proves the closed forms for that case.

**Least operators.** `G o t` is the least common fixed point of the `φ_j`, `j < o`,
above `t` (`G_least`). Every operator with that property is `G o` (`eq_G`).

**Threshold operators.** `Tf o τ c x = Hier (G o) c (max x τ)`. Nodes keep this form
(`hier_Tf`: the index grows). A marker over `Tf o τ c` gives:

* `thmP`: after `k+1` markers, then one ordinary limit row,
  `Hier (MH (Tf o τ c) (k+1)) 1 x = G (o + (k+1)) (max x (max τ c))`;
* `thmL`: at a limit number `l` of markers,
  `MH (Tf o τ c) l x = G (o + l) (max x (max τ c))`.

So the new threshold is `max τ c`: the old threshold, and the index `c` reached by the
nodes before the marker. This is the content of the four-tuple state of A-R995's
addendum (`(a, τ_prev, c_prev, c)`, `Delta ↦ (a+1, max τ_prev c_prev, c, 0)`): the
pending marker remembers `τ` and `c` separately until the next row fixes the level.

**Method.** Above the threshold, `Delta (Tf o τ c)` agrees with the marker hierarchy
`MH (action 0)` one level up (`delta_agree`); agreement above a point propagates
through `Hier` and `MH` (`hier_agree`, `mh_agree`). Below the threshold, monotonicity
and one absorption step move the argument above it. -/
namespace LogicUnity.CrossRepo.DeepTermCompare3

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo.DeepTermCompare2 (Least a0_exp)

/-! ## 1. The least operator at a level -/

theorem fpc_nonempty (o t : O) : (FPc o t).Nonempty :=
  ⟨veblen o (t + 1), lt_of_lt_of_le (lt_add_one t) (right_le_veblen _ _),
    fun _ hj => veblen_veblen_of_lt hj _⟩

/-- The least common fixed point of `φ_j`, `j < o`, above `t`. -/
noncomputable def G (o t : O) : O := sInf (FPc o t)

theorem G_least (o : O) : Least o (G o) := fun t =>
  ⟨csInf_mem (fpc_nonempty o t), fun _ h => csInf_le' h⟩

theorem eq_G {o : O} {g : O → O} (hg : Least o g) : g = G o :=
  funext fun t => (hg t).unique (G_least o t)

theorem G_exp (o : O) : ∀ x, x < G o x := fun x => (G_least o x).1.1

theorem G_mono (o : O) : Monotone (G o) := fun _ _ h =>
  (G_least o _).2 ⟨lt_of_le_of_lt h (G_least o _).1.1, (G_least o _).1.2⟩

theorem G_opow {o : O} (ho : o ≠ 0) (t : O) : ω ^ G o t = G o t := by
  have h := (G_least o t).1.2 0 (pos_iff_ne_zero.2 ho)
  rwa [veblen_zero_apply] at h

theorem G_succ {o : O} (ho : o ≠ 0) (t : O) : G o (t + 1) = G o t := by
  apply le_antisymm
  · apply (G_least o (t + 1)).2
    refine ⟨?_, (G_least o t).1.2⟩
    have e := G_opow ho t
    have hprin : IsPrincipal (· + ·) (G o t) := by rw [← e]; exact isPrincipal_add_omega0_opow _
    have ht := G_exp o t
    have h1 : (1 : O) < G o t := by
      have h0 : ω ^ (0 : O) < ω ^ (G o t) :=
        (opow_lt_opow_iff_right one_lt_omega0).2 (lt_of_le_of_lt zero_le ht)
      rwa [opow_zero, e] at h0
    exact hprin ht h1
  · exact G_mono o (lt_add_one t).le

theorem one_add_ne_zero' (a : O) : (1 : O) + a ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le zero_lt_one le_self_add)

/-! ## 2. Agreement above a point -/

theorem iter_ge {g : O → O} (e : ∀ x, x < g x) : ∀ (n : ℕ) (z : O), z ≤ g^[n] z := by
  intro n
  induction n with
  | zero => intro z; exact le_rfl
  | succ n ih =>
    intro z
    rw [Function.iterate_succ_apply']
    exact (ih z).trans (e _).le

theorem lt_hier_one {g : O → O} (e : ∀ x, x < g x) (z : O) : g z < Hier g 1 z := by
  rw [Hier_one]
  exact lt_of_lt_of_le (e (g z)) (Ordinal.le_iSup (fun n : ℕ => g^[n] z) 2)

theorem le_hier_one_two {g : O → O} (z : O) : g (g z) ≤ Hier g 1 z := by
  rw [Hier_one]
  exact Ordinal.le_iSup (fun n : ℕ => g^[n] z) 2

/-- Two operators that agree above `τ` have hierarchies that agree above `τ`. -/
theorem hier_agree {g₁ g₂ : O → O} (e₁ : ∀ x, x < g₁ x) {τ : O}
    (h : ∀ y, τ < y → g₁ y = g₂ y) : ∀ c y, τ < y → Hier g₁ c y = Hier g₂ c y := by
  intro c
  induction c using Ordinal.limitRecOn with
  | zero => intro y hy; rw [Hier_zero, Hier_zero]; exact h y hy
  | add_one c ih =>
    intro y hy
    have it : ∀ n : ℕ, (Hier g₁ c)^[n] y = (Hier g₂ c)^[n] y ∧ τ < (Hier g₁ c)^[n] y := by
      intro n
      induction n with
      | zero => exact ⟨rfl, hy⟩
      | succ n ihn =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ihn.1]
        exact ⟨ih _ ihn.2, ihn.2.trans (lt_Hier e₁ c _)⟩
    rw [Hier_add_one, Hier_add_one]
    exact congrArg _ (funext fun n => (it n).1)
  | limit c hl ih =>
    intro y hy
    rw [Hier_limit g₁ hl, Hier_limit g₂ hl]
    exact congrArg _ (funext fun μ => ih μ.1 μ.2 y hy)

/-- Two operators that agree above `τ` have marker hierarchies that agree above `τ`. -/
theorem mh_agree {g₁ g₂ : O → O} (e₁ : ∀ x, x < g₁ x) {τ : O}
    (h : ∀ y, τ < y → g₁ y = g₂ y) : ∀ μ y, τ < y → MH g₁ μ y = MH g₂ μ y := by
  intro μ
  induction μ using Ordinal.limitRecOn with
  | zero => intro y hy; rw [MH_zero, MH_zero]; exact h y hy
  | add_one μ ih =>
    intro y hy
    rw [MH_add_one, MH_add_one]
    exact hier_agree (lt_MH e₁ μ) ih _ y hy
  | limit l hl ih =>
    intro y hy
    rw [MH_limit g₁ hl, MH_limit g₂ hl]
    exact congrArg _ (funext fun μ => ih μ.1 μ.2 y hy)

/-- A threshold on the argument commutes with the hierarchy. -/
theorem hier_max {g : O → O} (e : ∀ x, x < g x) (τ : O) :
    ∀ c x, Hier (fun t => g (max t τ)) c x = Hier g c (max x τ) := by
  intro c
  induction c using Ordinal.limitRecOn with
  | zero => intro x; rw [Hier_zero, Hier_zero]
  | add_one c ih =>
    intro x
    have hf : Hier (fun t => g (max t τ)) c = fun t => Hier g c (max t τ) := funext ih
    rw [Hier_add_one, Hier_add_one, hf]
    have eH : ∀ y, y < Hier g c y := lt_Hier e c
    have it : ∀ n : ℕ, (fun t => Hier g c (max t τ))^[n+1] x = (Hier g c)^[n+1] (max x τ) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [Function.iterate_succ_apply', ihn,
          max_eq_left ((le_max_right x τ).trans (iter_ge eH _ _))]
        exact (Function.iterate_succ_apply' (Hier g c) (n + 1) _).symm
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro n
      cases n with
      | zero =>
        exact (le_max_left x τ).trans (Ordinal.le_iSup (fun n : ℕ => (Hier g c)^[n] (max x τ)) 0)
      | succ n =>
        rw [it n]
        exact Ordinal.le_iSup (fun n : ℕ => (Hier g c)^[n] (max x τ)) (n + 1)
    · apply Ordinal.iSup_le
      intro n
      have step : (Hier g c)^[n] (max x τ) ≤ (Hier g c)^[n+1] (max x τ) := by
        rw [Function.iterate_succ_apply']; exact (eH _).le
      refine step.trans ?_
      rw [← it n]
      exact Ordinal.le_iSup (fun n : ℕ => (fun t => Hier g c (max t τ))^[n] x) (n + 1)
  | limit c hl ih =>
    intro x
    rw [Hier_limit _ hl, Hier_limit _ hl]
    exact congrArg _ (funext fun μ => ih μ.1 μ.2 x)

/-! ## 3. The marker hierarchy over `action 0` -/

theorem points_eq (o t : O) : Relative.Points (fun x : O => ω ^ x) o t = FPc o t := rfl

/-- `relative_main` in the language of `G`. -/
theorem U_main (i : O) :
    (¬ IsSuccLimit i → Hier (MH (action 0) i) 1 = G (1 + i)) ∧
      (IsSuccLimit i → MH (action 0) i = G (1 + i)) := by
  have h := Relative.relative_main (isNormal_opow one_lt_omega0) a0_exp (fun _ h => h)
    (calibrates 0).nextFixed i
  exact ⟨fun hi => eq_G (fun t => by rw [← points_eq]; exact h.1 hi t),
    fun hi => eq_G (fun t => by rw [← points_eq]; exact h.2 hi t)⟩

theorem U_nat (n : ℕ) : Hier (MH (action 0) n) 1 = G (1 + n) :=
  (U_main _).1 (not_isSuccLimit_natCast n)

theorem a0_mono : Monotone (action 0) := fun _ _ h =>
  add_le_add h (opow_le_opow_right omega0_pos h)

/-! ## 4. Threshold operators -/

/-- `x ↦ Hier (G o) c (max x τ)`. -/
noncomputable def Tf (o τ c : O) : O → O := fun x => Hier (G o) c (max x τ)

theorem Tf_exp (o τ c : O) : ∀ x, x < Tf o τ c x := fun x =>
  lt_of_le_of_lt (le_max_left x τ) (lt_Hier (G_exp o) c _)

theorem Tf_mono (o τ c : O) : Monotone (Tf o τ c) := fun _ _ h =>
  Hier_mono (G_mono o) c (max_le_max h le_rfl)

theorem hier_Tf (o τ c d x : O) : Hier (Tf o τ c) d x = Hier (G o) (c + d) (max x τ) := by
  rw [show Tf o τ c = fun t => Hier (G o) c (max t τ) from rfl,
    hier_max (lt_Hier (G_exp o) c), Hier_add (G_exp o)]

theorem delta_exp (o τ c : O) : ∀ x, x < Delta (Tf o τ c) x := fun x => by
  have h := lt_MH (Tf_exp o τ c) 1 x
  rwa [MH_one] at h

/-- **Above the threshold**, one marker over `Tf (1+i) τ c` is the marker hierarchy over
`action 0` at `i+1`. -/
theorem delta_agree (i τ c : O) :
    ∀ y, max τ c < y → Delta (Tf (1 + i) τ c) y = MH (action 0) (i + 1) y := by
  intro y hy
  have hτ : τ < y := lt_of_le_of_lt (le_max_left _ _) hy
  have hc : c < y := lt_of_le_of_lt (le_max_right _ _) hy
  have y1 : (1 : O) ≤ y := Order.one_le_iff_pos.2 (lt_of_le_of_lt zero_le hy)
  have hω : (ω : O) ≤ ω ^ y := by simpa using opow_le_opow_right omega0_pos y1
  have absorb : c + ω ^ y = ω ^ y :=
    add_of_omega0_opow_le (lt_of_lt_of_le hc (right_le_opow y one_lt_omega0)) le_rfl
  have e1 : Delta (Tf (1 + i) τ c) y = Hier (G (1 + i)) (ω ^ y) y := by
    show Hier (Tf (1 + i) τ c) (ω ^ y) y = _
    rw [hier_Tf, absorb, max_eq_left hτ.le]
  rw [e1, MH_add_one]
  show _ = Hier (MH (action 0) i) (ω ^ y) y
  by_cases hl : IsSuccLimit i
  · rw [← (U_main i).2 hl]
  · rw [← (U_main i).1 hl, Hier_add (lt_MH a0_exp i), one_add_of_omega0_le hω]

/-- One marker over `Tf o τ c` already lies above the threshold `max τ c`. -/
theorem delta_pos (o τ c y : O) : max τ c < Delta (Tf o τ c) y := by
  show max τ c < Hier (Tf o τ c) (ω ^ y) y
  rw [hier_Tf]
  have hlt := lt_Hier (G_exp o) (c + ω ^ y) (max y τ)
  have hge : c + ω ^ y ≤ Hier (G o) (c + ω ^ y) (max y τ) :=
    StrictMono.le_apply (f := fun d => Hier (G o) d (max y τ))
      (fun _ _ h => Hier_strict (G_exp o) _ h)
  apply max_lt
  · exact lt_of_le_of_lt (le_max_right y τ) hlt
  · exact lt_of_lt_of_le (lt_add_of_pos_right c (opow_pos y omega0_pos)) hge

theorem mh_pos (o τ c : O) {μ : O} (hμ : 1 ≤ μ) (y : O) : max τ c < MH (Tf o τ c) μ y := by
  have h := MH_idx_mono (Tf_exp o τ c) y hμ
  rw [MH_one] at h
  exact lt_of_lt_of_le (delta_pos o τ c y) h

/-- Above the threshold, `μ ≥ 1` markers over `Tf (1+i) τ c` are `MH (action 0) (i+μ)`. -/
theorem mh_Tf_agree (i τ c : O) {μ : O} (hμ : 1 ≤ μ) :
    ∀ y, max τ c < y → MH (Tf (1 + i) τ c) μ y = MH (action 0) (i + μ) y := by
  intro y hy
  obtain ⟨μ', rfl⟩ : ∃ μ', μ = 1 + μ' := ⟨μ - 1, (Ordinal.add_sub_cancel_of_le hμ).symm⟩
  rw [← MH_add (Tf_exp _ _ _) 1 μ', MH_one, ← add_assoc, ← MH_add a0_exp (i + 1) μ']
  exact mh_agree (delta_exp _ _ _) (delta_agree i τ c) μ' y hy

/-! ## 5. The closed forms -/

/-- **A successor number of markers, then a row.** -/
theorem thmP (i τ c : O) {μ : O} (hμ : 1 ≤ μ) (hl : ¬ IsSuccLimit (i + μ)) (x : O) :
    Hier (MH (Tf (1 + i) τ c) μ) 1 x = G (1 + i + μ) (max x (max τ c)) := by
  have eH : ∀ y, y < MH (Tf (1 + i) τ c) μ y := lt_MH (Tf_exp _ _ _) μ
  have hK : Hier (MH (action 0) (i + μ)) 1 = G (1 + (i + μ)) := (U_main _).1 hl
  have ag := mh_Tf_agree i τ c hμ
  have pos := mh_pos (1 + i) τ c hμ x
  have nz : (1 : O) + (i + μ) ≠ 0 := one_add_ne_zero' _
  have agH : ∀ y, max τ c < y →
      Hier (MH (Tf (1 + i) τ c) μ) 1 y = Hier (MH (action 0) (i + μ)) 1 y :=
    fun y hy => hier_agree eH ag 1 y hy
  rw [← Hier_absorb eH 1 le_rfl x, agH _ pos, hK, add_assoc]
  apply le_antisymm
  · apply (G_least _ _).2
    refine ⟨?_, (G_least _ _).1.2⟩
    have hm1 : max τ c < max x (max τ c) + 1 :=
      lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    calc MH (Tf (1 + i) τ c) μ x
        ≤ MH (Tf (1 + i) τ c) μ (max x (max τ c) + 1) :=
          MH_mono (Tf_exp _ _ _) (Tf_mono _ _ _) μ ((le_max_left _ _).trans (lt_add_one _).le)
      _ = MH (action 0) (i + μ) (max x (max τ c) + 1) := ag _ hm1
      _ < Hier (MH (action 0) (i + μ)) 1 (max x (max τ c) + 1) := lt_hier_one (lt_MH a0_exp _) _
      _ = G (1 + (i + μ)) (max x (max τ c) + 1) := by rw [hK]
      _ = G (1 + (i + μ)) (max x (max τ c)) := G_succ nz _
  · exact G_mono _ (max_le (eH x).le pos.le)

/-- **A limit number of markers.** -/
theorem thmL (i τ c : O) {l : O} (hl : IsSuccLimit l) (x : O) :
    MH (Tf (1 + i) τ c) l x = G (1 + i + l) (max x (max τ c)) := by
  have l0 : (0 : O) < l := pos_iff_ne_zero.2 hl.ne_bot
  have l1 : (1 : O) ≤ l := Order.one_le_iff_pos.2 l0
  have hil : IsSuccLimit (i + l) := (isNormal_add_right i).map_isSuccLimit hl
  have hK : MH (action 0) (i + l) = G (1 + (i + l)) := (U_main _).2 hil
  have ag := mh_Tf_agree i τ c l1
  have nz : (1 : O) + (i + l) ≠ 0 := one_add_ne_zero' _
  rw [add_assoc]
  by_cases hx : max τ c < x
  · rw [ag x hx, hK, max_eq_left hx.le]
  · have hx' : x ≤ max τ c := not_lt.1 hx
    rw [max_eq_right hx']
    apply le_antisymm
    · calc MH (Tf (1 + i) τ c) l x ≤ MH (Tf (1 + i) τ c) l (max τ c + 1) :=
            MH_mono (Tf_exp _ _ _) (Tf_mono _ _ _) l (hx'.trans (lt_add_one _).le)
        _ = MH (action 0) (i + l) (max τ c + 1) := ag _ (lt_add_one _)
        _ = G (1 + (i + l)) (max τ c + 1) := by rw [hK]
        _ = G (1 + (i + l)) (max τ c) := G_succ nz _
    · rw [← G_succ nz (max τ c), ← hK, MH_limit (action 0) hil]
      apply Ordinal.iSup_le
      rintro ⟨κ, hκ⟩
      obtain ⟨d, hd, hκd⟩ := (Ordinal.lt_add_iff hl.ne_bot).1 hκ
      have one_lt : (1 : O) < l := by simpa using hl.add_one_lt l0
      set ν := max 1 d with hν
      have ν1 : (1 : O) ≤ ν := le_max_left _ _
      have νl : ν < l := max_lt one_lt hd
      have posν := mh_pos (1 + i) τ c ν1 x
      have agν := mh_Tf_agree i τ c ν1
      calc MH (action 0) κ (max τ c + 1)
          ≤ MH (action 0) (i + ν) (max τ c + 1) :=
            MH_idx_mono a0_exp _ (hκd.trans (add_le_add le_rfl (le_max_right _ _)))
        _ ≤ MH (action 0) (i + ν) (MH (Tf (1 + i) τ c) ν x) :=
            MH_mono a0_exp a0_mono _ (Order.add_one_le_of_lt posν)
        _ = MH (Tf (1 + i) τ c) ν (MH (Tf (1 + i) τ c) ν x) := (agν _ posν).symm
        _ ≤ Hier (MH (Tf (1 + i) τ c) ν) 1 x := le_hier_one_two x
        _ ≤ Hier (MH (Tf (1 + i) τ c) ν) (ω ^ x) x :=
            Hier_idx_mono (lt_MH (Tf_exp _ _ _) ν) x
              (Order.one_le_iff_pos.2 (opow_pos x omega0_pos))
        _ = MH (Tf (1 + i) τ c) (ν + 1) x := by rw [MH_add_one]; rfl
        _ ≤ MH (Tf (1 + i) τ c) l x :=
            MH_idx_mono (Tf_exp _ _ _) x (hl.add_one_lt νl).le

/-! ## 6. The same statements at a level `o ≠ 0` -/

theorem exists_one_add {o : O} (ho : o ≠ 0) : ∃ i, o = 1 + i :=
  ⟨o - 1, (Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.2 ho)).symm⟩

theorem not_limit_add_succ (i : O) (k : ℕ) : ¬ IsSuccLimit (i + ((k + 1 : ℕ) : O)) := by
  rw [Nat.cast_succ, ← add_assoc]
  exact fun h => absurd (h.add_one_lt (lt_add_one _)) (lt_irrefl _)

/-- After `k+1` markers over `Tf o τ c`, the next row reaches level `o + (k+1)` above the
threshold `max τ c`. -/
theorem pending_row {o : O} (ho : o ≠ 0) (τ c : O) (k : ℕ) :
    Hier (MH (Tf o τ c) ((k + 1 : ℕ) : O)) 1 = Tf (o + ((k + 1 : ℕ) : O)) (max τ c) 0 := by
  obtain ⟨i, rfl⟩ := exists_one_add ho
  funext x
  rw [thmP i τ c (by exact_mod_cast Nat.succ_pos k) (not_limit_add_succ i k) x]
  simp only [Tf, Hier_zero]

/-- A limit number of markers over `Tf o τ c` is `Tf (o + l) (max τ c) 0`. -/
theorem limit_markers {o : O} (ho : o ≠ 0) (τ c : O) {l : O} (hl : IsSuccLimit l) :
    MH (Tf o τ c) l = Tf (o + l) (max τ c) 0 := by
  obtain ⟨i, rfl⟩ := exists_one_add ho
  funext x
  rw [thmL i τ c hl x]
  simp only [Tf, Hier_zero]

end LogicUnity.CrossRepo.DeepTermCompare3

#print axioms LogicUnity.CrossRepo.DeepTermCompare3.hier_max
#print axioms LogicUnity.CrossRepo.DeepTermCompare3.thmP
#print axioms LogicUnity.CrossRepo.DeepTermCompare3.thmL
#print axioms LogicUnity.CrossRepo.DeepTermCompare3.pending_row
#print axioms LogicUnity.CrossRepo.DeepTermCompare3.limit_markers
