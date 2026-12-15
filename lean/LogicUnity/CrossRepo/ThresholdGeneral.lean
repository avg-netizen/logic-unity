import LogicUnity.CrossRepo.DeepTermCompare3Threshold
import LogicUnity.CrossRepo.VeblenLinkBlocks

/-! # The threshold calculus over a general epsilon base (A-R1001 relativized)

`DeepTermCompare3Threshold` proves the closed forms of markers after nonempty forests over
the base `action 0` / `ω^·`. This file proves the same closed forms over **any** epsilon
base `Φ` (`EpsilonBase Φ`), with the base operator replaced by the next-value operator of
`Φ`. This is what a forest needs after a copy forest: the operator of a copy block sits
over a finitary Veblen section `Φ` (`VeblenLinkBlocks.block`), either stepping in the range
of `Φ` (limit count) or calibrating an `f` with `deriv f = Φ` (successor count); in both
cases nodes on it are nodes on the next-value operator of `Φ` (one step later in the
successor case, `hier_of_cal`), and its marker agrees with the marker of that operator
above `0` (`thr_of_cal`).

**Levels.** `L Φ o` = next value of `veblenWith Φ o` above the argument (`nxt`). Level `0`
is the next value of `Φ` itself (`N = L Φ 0`); for `o ≠ 0`, `L Φ o t` is the least common
fixed point of `veblenWith Φ j`, `j < o`, above `t` (`points_L`). `D Φ = Delta (L Φ 0)`
calibrates `Φ` (`D_cal`), and the marker hierarchy over it is (`U_gen`, the analogue of
`U_main`): `Hier (MH (D Φ) i) 1 = L Φ (1+i)` (`i` not a limit), `MH (D Φ) i = L Φ (1+i)`
(`i` a limit).

**Threshold operators.** `Tf Φ o τ c x = Hier (L Φ o) c (max x τ)`, now for every `o`,
including `o = 0`. The closed forms:

* `pending_row_gen` (`thmP`): `Hier (MH (Tf Φ o τ c) (k+1)) 1 = Tf Φ (o+(k+1)) (max τ c) 0`;
* `limit_markers_gen` (`thmL`): `MH (Tf Φ o τ c) l = Tf Φ (o+l) (max τ c) 0` at limits `l`;
* `hier_Tf_gen`: `Hier (Tf Φ o τ c) d = Tf Φ o τ (c+d)`.

**Method.** One general law replaces the two ad hoc proofs: an operator that agrees with
`k` above `τ`, is monotone, and exceeds `τ` everywhere (`Thr h k τ`) is preserved by
`Hier` and `MH` (`thr_Hier`, `thr_MH`); if `Hier k 1` is a level operator, so is `Hier h 1`
after `max · τ` (`thr_row`); and at a limit `MH h l` equals `MH k l` above `τ` and
`MH k l (τ+1)` below (`thr_limit`). -/
namespace LogicUnity.CrossRepo.ThresholdGeneral

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA5 (NextRange calibrate_next range_step)
open LogicUnity.Lanes.AstraA6 (EpsilonBase)
open LogicUnity.CrossRepo.DeepTermCompare3 (hier_agree mh_agree hier_max lt_hier_one
  le_hier_one_two exists_one_add one_add_ne_zero')

/-! ## 1. Next values -/

/-- The least value of `h` above `t`. -/
noncomputable def nxt (h : O → O) (t : O) : O := sInf {z | t < z ∧ z ∈ Set.range h}

theorem nxt_spec {h : O → O} (hn : IsNormal h) : NextRange h (nxt h) := fun t =>
  ⟨csInf_mem (s := {z | t < z ∧ z ∈ Set.range h})
      ⟨h (t + 1), (lt_add_one t).trans_le hn.strictMono.le_apply, ⟨_, rfl⟩⟩,
    fun _ hz => csInf_le' hz⟩

theorem eq_nxt {h g : O → O} (hn : IsNormal h) (hg : NextRange h g) : g = nxt h :=
  funext fun t => (hg t).unique (nxt_spec hn t)

theorem nextRange_mono {h g : O → O} (hg : NextRange h g) : Monotone g := fun _ _ hxy =>
  (hg _).2 ⟨lt_of_le_of_lt hxy (hg _).1.1, (hg _).1.2⟩

/-- `Hier` of a next-value operator in closed form. -/
theorem hier_nextRange {h g : O → O} (hn : IsNormal h) (hg : NextRange h g) {c : O} (hc : 1 ≤ c)
    (x ι : O) (hι : h ι = g x) : Hier g c x = h (ι + ω ^ c) := by
  rw [← Hier_absorb (fun s => (hg s).1.1) c hc x, ← hι]
  exact Hier_closed g hn (range_step hn hg) c ι

/-! ## 2. Levels over an epsilon base -/

variable {Φ : O → O} (hΦ : EpsilonBase Φ)

/-- Level `o`: the next value of `veblenWith Φ o`. -/
noncomputable def L (Φ : O → O) (o : O) : O → O := nxt (veblenWith Φ o)

/-- The marker over level 0. -/
noncomputable def D (Φ : O → O) : O → O := Delta (L Φ 0)

include hΦ

theorem L_spec (o : O) : NextRange (veblenWith Φ o) (L Φ o) :=
  nxt_spec (isNormal_veblenWith hΦ.normal o)

theorem L_exp (o : O) : ∀ x, x < L Φ o x := fun x => (L_spec hΦ o x).1.1

theorem L_mono (o : O) : Monotone (L Φ o) := nextRange_mono (L_spec hΦ o)

theorem L_le (o : O) {t z : O} (h1 : t < z) (h2 : z ∈ Set.range (veblenWith Φ o)) :
    L Φ o t ≤ z := (L_spec hΦ o t).2 ⟨h1, h2⟩

theorem L_zero : NextRange Φ (L Φ 0) := by
  have h := L_spec hΦ 0; rwa [veblenWith_zero] at h

theorem fix_of_L {o : O} (ho : o ≠ 0) (t : O) : Φ (L Φ o t) = L Φ o t := by
  have h := (mem_range_veblenWith hΦ.normal ho).1 (L_spec hΦ o t).1.2 0 (pos_iff_ne_zero.2 ho)
  rwa [veblenWith_zero] at h

/-- Above level 0 the values are epsilon numbers, so a successor argument is absorbed. -/
theorem L_succ {o : O} (ho : o ≠ 0) (t : O) : L Φ o (t + 1) = L Φ o t := by
  apply le_antisymm _ (L_mono hΦ o (lt_add_one t).le)
  apply L_le hΦ o _ (L_spec hΦ o t).1.2
  set θ := L Φ o t
  have e : ω ^ θ = θ := hΦ.epsilon _ (fix_of_L hΦ ho t)
  have hprin : IsPrincipal (· + ·) θ := by rw [← e]; exact isPrincipal_add_omega0_opow _
  have ht : t < θ := L_exp hΦ o t
  have h1 : (1 : O) < θ := by
    have h0 : ω ^ (0 : O) < ω ^ θ :=
      (opow_lt_opow_iff_right one_lt_omega0).2 (lt_of_le_of_lt zero_le ht)
    rwa [opow_zero, e] at h0
  exact hprin ht h1

/-- For `o ≠ 0`, level `o` is the least common fixed point of the lower levels. -/
theorem points_L {o : O} (ho : o ≠ 0) (t : O) :
    IsLeast (Relative.Points Φ o t) (L Φ o t) := by
  have e : ∀ z, z ∈ Relative.Points Φ o t ↔ t < z ∧ z ∈ Set.range (veblenWith Φ o) := fun z => by
    rw [Relative.Points, Set.mem_setOf_eq, mem_range_veblenWith hΦ.normal ho]
  exact ⟨(e _).2 (L_spec hΦ o t).1, fun z hz => (L_spec hΦ o t).2 ((e z).1 hz)⟩

theorem D_cal : Calibrates Φ (D Φ) :=
  calibrate_next hΦ.normal hΦ.positive hΦ.epsilon (L_zero hΦ)

theorem D_exp : ∀ x, x < D Φ x := (D_cal hΦ).expansive

omit hΦ in
theorem delta_mono {g : O → O} (ge : ∀ x, x < g x) (gm : Monotone g) : Monotone (Delta g) :=
  fun y _ h => (Hier_idx_mono ge y (opow_le_opow_right omega0_pos h)).trans
    (Hier_mono gm _ h)

theorem D_mono : Monotone (D Φ) := delta_mono (L_exp hΦ 0) (L_mono hΦ 0)

/-- **The marker hierarchy over a general base** (the analogue of `U_main`). -/
theorem U_gen (i : O) :
    (¬ IsSuccLimit i → Hier (MH (D Φ) i) 1 = L Φ (1 + i)) ∧
      (IsSuccLimit i → MH (D Φ) i = L Φ (1 + i)) := by
  have c := D_cal hΦ
  have h := Relative.relative_main c.normal c.expansive c.epsilon c.nextFixed i
  have nz : (1 : O) + i ≠ 0 := one_add_ne_zero' i
  exact ⟨fun hi => funext fun t => (h.1 hi t).unique (points_L hΦ nz t),
    fun hi => funext fun t => (h.2 hi t).unique (points_L hΦ nz t)⟩

/-- Markers after the level-0 operator are markers after `D`. -/
theorem MH_L0 (μ : O) : MH (L Φ 0) (1 + μ) = MH (D Φ) μ := by
  rw [← MH_add (L_exp hΦ 0) 1 μ, MH_one]; rfl

/-! ## 3. Agreement above a threshold -/

omit hΦ in
/-- `h` agrees with `k` above `τ`, exceeds `τ`, and is monotone and expansive. -/
structure Thr (h k : O → O) (τ : O) : Prop where
  agree : ∀ y, τ < y → h y = k y
  pos : ∀ x, τ < h x
  mono : Monotone h
  exp : ∀ x, x < h x

omit hΦ in
theorem thr_Hier {h k : O → O} {τ : O} (hT : Thr h k τ) (c : O) :
    Thr (Hier h c) (Hier k c) τ where
  agree := hier_agree hT.exp hT.agree c
  pos x := by
    have := Hier_idx_mono hT.exp x (zero_le : (0 : O) ≤ c)
    rw [Hier_zero] at this
    exact (hT.pos x).trans_le this
  mono := Hier_mono hT.mono c
  exp := lt_Hier hT.exp c

omit hΦ in
theorem thr_MH {h k : O → O} {τ : O} (hT : Thr h k τ) (μ : O) :
    Thr (MH h μ) (MH k μ) τ where
  agree := mh_agree hT.exp hT.agree μ
  pos x := by
    have := MH_idx_mono hT.exp x (zero_le : (0 : O) ≤ μ)
    rw [MH_zero] at this
    exact (hT.pos x).trans_le this
  mono := MH_mono hT.exp hT.mono μ
  exp := lt_MH hT.exp μ

/-- **Row law.** If `Hier k 1` is a level `o ≠ 0`, then `Hier h 1` is that level after
`max · τ`. -/
theorem thr_row {h k : O → O} {τ : O} (hT : Thr h k τ) (ek : ∀ x, x < k x) {o : O} (ho : o ≠ 0)
    (hk : Hier k 1 = L Φ o) (x : O) : Hier h 1 x = L Φ o (max x τ) := by
  have agH := hier_agree hT.exp hT.agree 1
  rw [← Hier_absorb hT.exp 1 le_rfl x, agH _ (hT.pos x), hk]
  apply le_antisymm
  · apply L_le hΦ o _ (L_spec hΦ o _).1.2
    have m1 : τ < max x τ + 1 := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    calc h x ≤ h (max x τ + 1) := hT.mono ((le_max_left _ _).trans (lt_add_one _).le)
      _ = k (max x τ + 1) := hT.agree _ m1
      _ < Hier k 1 (max x τ + 1) := lt_hier_one ek _
      _ = L Φ o (max x τ + 1) := by rw [hk]
      _ = L Φ o (max x τ) := L_succ hΦ ho _
  · exact L_mono hΦ o (max_le (hT.exp x).le (hT.pos x).le)

omit hΦ in
/-- **Limit law.** Below the threshold, `MH h l` is `MH k l` read just above it. -/
theorem thr_limit {h k : O → O} {τ : O} (hT : Thr h k τ) (ek : ∀ x, x < k x) (mk : Monotone k)
    {l : O} (hl : IsSuccLimit l) {x : O} (hx : x ≤ τ) : MH h l x = MH k l (τ + 1) := by
  have T := thr_MH hT
  apply le_antisymm
  · calc MH h l x ≤ MH h l (τ + 1) := (T l).mono (hx.trans (lt_add_one _).le)
      _ = MH k l (τ + 1) := (T l).agree _ (lt_add_one _)
  · rw [MH_limit k hl]
    apply Ordinal.iSup_le
    rintro ⟨κ, hκ⟩
    have hν : κ + 1 < l := hl.add_one_lt hκ
    have pos := (T (κ + 1)).pos x
    calc MH k κ (τ + 1) ≤ MH k (κ + 1) (τ + 1) := MH_idx_mono ek _ (lt_add_one κ).le
      _ ≤ MH k (κ + 1) (MH h (κ + 1) x) := MH_mono ek mk _ (Order.add_one_le_of_lt pos)
      _ = MH h (κ + 1) (MH h (κ + 1) x) := ((T (κ + 1)).agree _ pos).symm
      _ ≤ Hier (MH h (κ + 1)) 1 x := le_hier_one_two x
      _ ≤ Hier (MH h (κ + 1)) (ω ^ x) x :=
          Hier_idx_mono (lt_MH hT.exp _) x (Order.one_le_iff_pos.2 (opow_pos x omega0_pos))
      _ = MH h (κ + 1 + 1) x := by rw [MH_add_one h (κ + 1)]; rfl
      _ ≤ MH h l x := MH_idx_mono hT.exp x (hl.add_one_lt hν).le

/-! ## 4. Threshold operators over a general base -/

omit hΦ in
/-- `x ↦ Hier (L Φ o) c (max x τ)`. -/
noncomputable def Tf (Φ : O → O) (o τ c : O) : O → O := fun x => Hier (L Φ o) c (max x τ)

theorem Tf_exp (o τ c : O) : ∀ x, x < Tf Φ o τ c x := fun x =>
  lt_of_le_of_lt (le_max_left x τ) (lt_Hier (L_exp hΦ o) c _)

theorem Tf_mono (o τ c : O) : Monotone (Tf Φ o τ c) := fun _ _ h =>
  Hier_mono (L_mono hΦ o) c (max_le_max h le_rfl)

theorem hier_Tf_gen (o τ c d x : O) : Hier (Tf Φ o τ c) d x = Tf Φ o τ (c + d) x := by
  rw [show Tf Φ o τ c = fun t => Hier (L Φ o) c (max t τ) from rfl,
    hier_max (lt_Hier (L_exp hΦ o) c), Hier_add (L_exp hΦ o)]
  rfl

omit hΦ in
theorem Tf_zero_zero (o x : O) : Tf Φ o 0 0 x = L Φ o x := by
  simp [Tf, Hier_zero]

omit hΦ in
theorem not_limit_add_nat {j : O} (hj : ¬ IsSuccLimit j) (k : ℕ) : ¬ IsSuccLimit (j + (k : O)) := by
  cases k with
  | zero => simpa using hj
  | succ k =>
    rw [Nat.cast_succ, ← add_assoc]
    exact fun h => absurd (h.add_one_lt (lt_add_one _)) (lt_irrefl _)

/-- **One marker over a threshold operator** agrees above `max τ c` with a marker level
over `D Φ`; the level `j` satisfies `1 + j = o + 1`. -/
theorem delta_Tf (o τ c : O) : ∃ j, 1 + j = o + 1 ∧ ¬ IsSuccLimit j ∧
    Thr (Delta (Tf Φ o τ c)) (MH (D Φ) j) (max τ c) := by
  have value : ∀ y, max τ c < y → Delta (Tf Φ o τ c) y = Hier (L Φ o) (ω ^ y) y := by
    intro y hy
    have hτ : τ < y := lt_of_le_of_lt (le_max_left _ _) hy
    have hc : c < y := lt_of_le_of_lt (le_max_right _ _) hy
    have absorb : c + ω ^ y = ω ^ y :=
      add_of_omega0_opow_le (lt_of_lt_of_le hc (right_le_opow y one_lt_omega0)) le_rfl
    show Hier (Tf Φ o τ c) (ω ^ y) y = _
    rw [hier_Tf_gen hΦ, Tf, absorb, max_eq_left hτ.le]
  have thr : ∀ j, (∀ y, max τ c < y → MH (D Φ) j y = Hier (L Φ o) (ω ^ y) y) →
      Thr (Delta (Tf Φ o τ c)) (MH (D Φ) j) (max τ c) := fun j hj =>
    { agree := fun y hy => (value y hy).trans (hj y hy).symm
      pos := fun y => by
        show max τ c < Hier (Tf Φ o τ c) (ω ^ y) y
        rw [hier_Tf_gen hΦ]
        have hlt := lt_Hier (L_exp hΦ o) (c + ω ^ y) (max y τ)
        have hge : c + ω ^ y ≤ Hier (L Φ o) (c + ω ^ y) (max y τ) :=
          StrictMono.le_apply (f := fun d => Hier (L Φ o) d (max y τ))
            (fun _ _ h => Hier_strict (L_exp hΦ o) _ h)
        apply max_lt
        · exact lt_of_le_of_lt (le_max_right y τ) hlt
        · exact lt_of_lt_of_le (lt_add_of_pos_right c (opow_pos y omega0_pos)) hge
      mono := delta_mono (Tf_exp hΦ o τ c) (Tf_mono hΦ o τ c)
      exp := fun y => lt_Hier (Tf_exp hΦ o τ c) _ y }
  rcases eq_or_ne o 0 with rfl | ho
  · refine ⟨0, by simp, fun h => h.ne_bot rfl, thr 0 fun y _ => ?_⟩
    rw [MH_zero]; rfl
  · obtain ⟨i, rfl⟩ := exists_one_add ho
    refine ⟨i + 1, by rw [add_assoc],
      fun h => absurd (h.add_one_lt (lt_add_one _)) (lt_irrefl _), thr _ fun y _ => ?_⟩
    rw [MH_add_one]
    show Hier (MH (D Φ) i) (ω ^ y) y = _
    have hω : (ω : O) ≤ ω ^ y := by
      have := opow_le_opow_right omega0_pos
        (Order.one_le_iff_pos.2 (lt_of_le_of_lt zero_le (by assumption : max τ c < y)))
      simpa using this
    by_cases hl : IsSuccLimit i
    · rw [(U_gen hΦ i).2 hl]
    · rw [← (U_gen hΦ i).1 hl, Hier_add (lt_MH (D_exp hΦ) i), one_add_of_omega0_le hω]

/-- **A successor number of markers, then a row** (`thmP` over a general base). -/
theorem pending_row_gen (o τ c : O) (k : ℕ) :
    Hier (MH (Tf Φ o τ c) ((k + 1 : ℕ) : O)) 1 = Tf Φ (o + ((k + 1 : ℕ) : O)) (max τ c) 0 := by
  obtain ⟨j, hj, nl, T⟩ := delta_Tf hΦ o τ c
  have e1 : MH (Tf Φ o τ c) ((k + 1 : ℕ) : O) = MH (Delta (Tf Φ o τ c)) k := by
    rw [← MH_one (Tf Φ o τ c), MH_add (Tf_exp hΦ o τ c), one_add_nat_cast k]
  have T' := thr_MH T (k : O)
  rw [MH_add (D_exp hΦ)] at T'
  have row := (U_gen hΦ (j + k)).1 (not_limit_add_nat nl k)
  have lev : (1 : O) + (j + k) = o + ((k + 1 : ℕ) : O) := by
    rw [← add_assoc, hj, add_assoc, one_add_nat_cast]
  rw [lev] at row
  funext x
  rw [e1, thr_row hΦ T' (lt_MH (D_exp hΦ) _) ?_ row x]
  · simp [Tf, Hier_zero]
  · rw [← lev]; exact one_add_ne_zero' _
where
  one_add_nat_cast (k : ℕ) : (1 : O) + (k : O) = ((k + 1 : ℕ) : O) := by
    norm_cast; rw [Nat.add_comm]

/-- **A limit number of markers** (`thmL` over a general base). -/
theorem limit_markers_gen (o τ c : O) {l : O} (hl : IsSuccLimit l) :
    MH (Tf Φ o τ c) l = Tf Φ (o + l) (max τ c) 0 := by
  obtain ⟨j, hj, -, T⟩ := delta_Tf hΦ o τ c
  have l1 : (1 : O) + l = l := one_add_of_omega0_le (omega0_le_of_isSuccLimit hl)
  have e1 : MH (Tf Φ o τ c) l = MH (Delta (Tf Φ o τ c)) l := by
    rw [← MH_one (Tf Φ o τ c), MH_add (Tf_exp hΦ o τ c), l1]
  have ek : ∀ x, x < MH (D Φ) j x := lt_MH (D_exp hΦ) j
  have mk : Monotone (MH (D Φ) j) := MH_mono (D_exp hΦ) (D_mono hΦ) j
  have hjl : IsSuccLimit (j + l) := (isNormal_add_right j).map_isSuccLimit hl
  have lim : MH (MH (D Φ) j) l = L Φ (o + l) := by
    rw [MH_add (D_exp hΦ), (U_gen hΦ _).2 hjl, ← add_assoc, hj, add_assoc, l1]
  have nz : o + l ≠ 0 := fun h => hl.ne_bot (le_zero_iff.1 (h ▸ le_add_self))
  rw [e1]
  funext x
  simp only [Tf, Hier_zero]
  by_cases hx : max τ c < x
  · rw [(thr_MH T l).agree x hx, lim, max_eq_left hx.le]
  · have hx' := not_lt.1 hx
    rw [thr_limit T ek mk hl hx', lim, max_eq_right hx', L_succ hΦ nz]

/-- **Row law at a marker level**: `k` markers over an operator that agrees with `MH (D Φ) j`
above `τ`, then one row. -/
theorem thr_row_L {h : O → O} {j τ : O} (hT : Thr h (MH (D Φ) j) τ) (nl : ¬ IsSuccLimit j) (k : ℕ) :
    Hier (MH h k) 1 = Tf Φ (1 + j + k) τ 0 := by
  have T' := thr_MH hT (k : O)
  rw [MH_add (D_exp hΦ)] at T'
  have row := (U_gen hΦ (j + k)).1 (not_limit_add_nat nl k)
  rw [← add_assoc] at row
  funext x
  rw [thr_row hΦ T' (lt_MH (D_exp hΦ) _) (by rw [add_assoc]; exact one_add_ne_zero' _) row x]
  simp [Tf, Hier_zero]

/-- **Limit law at a marker level.** -/
theorem thr_limit_L {h : O → O} {j τ : O} (hT : Thr h (MH (D Φ) j) τ) {l : O}
    (hl : IsSuccLimit l) : MH h l = Tf Φ (1 + j + l) τ 0 := by
  have ek : ∀ x, x < MH (D Φ) j x := lt_MH (D_exp hΦ) j
  have mk : Monotone (MH (D Φ) j) := MH_mono (D_exp hΦ) (D_mono hΦ) j
  have hjl : IsSuccLimit (j + l) := (isNormal_add_right j).map_isSuccLimit hl
  have lim : MH (MH (D Φ) j) l = L Φ (1 + j + l) := by
    rw [MH_add (D_exp hΦ), (U_gen hΦ _).2 hjl, add_assoc]
  have nz : 1 + j + l ≠ 0 := by rw [add_assoc]; exact one_add_ne_zero' _
  funext x
  simp only [Tf, Hier_zero]
  by_cases hx : τ < x
  · rw [(thr_MH hT l).agree x hx, lim, max_eq_left hx.le]
  · have hx' := not_lt.1 hx
    rw [thr_limit hT ek mk hl hx', lim, max_eq_right hx', L_succ hΦ nz]

/-! ## 5. Copy-block operators sit over the level-0 operator -/

omit hΦ in
/-- A calibrated operator of a base whose fixed points are enumerated by `Φ`: its first row
steps in the range of `Φ`. -/
theorem nextRange_of_cal_deriv {f g : O → O} (c : Calibrates f g) (hd : deriv f = Φ) :
    NextRange Φ (Hier g 1) := by
  intro t
  have e : ∀ z, f z = z ↔ z ∈ Set.range Φ := fun z => by
    rw [← hd, ← mem_range_deriv c.normal]
  exact ⟨⟨(c.nextFixed t).1.1, (e _).1 (c.nextFixed t).1.2⟩,
    fun z hz => (c.nextFixed t).2 ⟨hz.1, (e z).2 hz.2⟩⟩

/-- **Case of a calibrated copy block** (`deriv f = Φ`): nodes read the level-0 operator
one step later. -/
theorem hier_of_cal {f g : O → O} (c : Calibrates f g) (hd : deriv f = Φ) (d : O) :
    Hier g (1 + d) = Hier (L Φ 0) d := by
  have e : Hier g 1 = L Φ 0 := by
    have h := eq_nxt hΦ.normal (nextRange_of_cal_deriv c hd)
    rw [h, L, veblenWith_zero]
  funext x
  rw [← Hier_add c.expansive, e]

/-- Its marker agrees with `D Φ` above `0`. -/
theorem thr_of_cal {f g : O → O} (c : Calibrates f g) (hd : deriv f = Φ) :
    Thr (Delta g) (D Φ) 0 := by
  have e := hier_of_cal hΦ c hd
  have e1 : Hier g 1 = L Φ 0 := by have := e 0; rwa [add_zero, Hier_zero] at this
  have agree : ∀ y, 0 < y → Delta g y = D Φ y := by
    intro y hy
    have hω : (ω : O) ≤ ω ^ y := by
      have := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 hy)
      simpa using this
    show Hier g (ω ^ y) y = Hier (L Φ 0) (ω ^ y) y
    rw [← e, one_add_of_omega0_le hω]
  have at0 : Delta g 0 = L Φ 0 0 := by
    show Hier g (ω ^ (0 : O)) 0 = _
    rw [opow_zero, e1]
  refine ⟨agree, fun x => lt_of_le_of_lt zero_le (lt_Hier c.expansive _ x), ?_,
    fun x => lt_Hier c.expansive _ x⟩
  intro y y' h
  rcases eq_or_ne y 0 with rfl | hy
  · rw [at0]
    rcases eq_or_ne y' 0 with rfl | hy'
    · rw [at0]
    · rw [agree y' (pos_iff_ne_zero.2 hy')]
      have h1 := Hier_idx_mono (L_exp hΦ 0) y' (zero_le : (0 : O) ≤ ω ^ y')
      rw [Hier_zero] at h1
      exact (L_mono hΦ 0 zero_le).trans h1
  · have hy' : y' ≠ 0 := fun h0 => hy (le_zero_iff.1 (h0 ▸ h))
    rw [agree y (pos_iff_ne_zero.2 hy), agree y' (pos_iff_ne_zero.2 hy')]
    exact D_mono hΦ h

end LogicUnity.CrossRepo.ThresholdGeneral

#print axioms LogicUnity.CrossRepo.ThresholdGeneral.U_gen
#print axioms LogicUnity.CrossRepo.ThresholdGeneral.thr_row
#print axioms LogicUnity.CrossRepo.ThresholdGeneral.thr_limit
#print axioms LogicUnity.CrossRepo.ThresholdGeneral.pending_row_gen
#print axioms LogicUnity.CrossRepo.ThresholdGeneral.limit_markers_gen
#print axioms LogicUnity.CrossRepo.ThresholdGeneral.thr_row_L
#print axioms LogicUnity.CrossRepo.ThresholdGeneral.thr_limit_L
#print axioms LogicUnity.CrossRepo.ThresholdGeneral.hier_of_cal
#print axioms LogicUnity.CrossRepo.ThresholdGeneral.thr_of_cal
