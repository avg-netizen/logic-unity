import LogicUnity.CrossRepo.Gain2NestedPosition

/-! **The head-chain family `Gm n` stays below depth 1 over `Λ 1`**
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-LEVEL2-draft.md`).

General laws on the Γ-transform `Gam F = deriv (diagonal F)` (the Γ-points over `F`):

* `vW_range_mono`: `range A ⊆ range B` lifts to every Veblen level over `A`, `B`
  (`vW_deriv_range` of A-R1023 is the case `A = deriv B`).
* `vW_deriv_shift`: `veblenWith (deriv f) a = veblenWith f (1 + a)`.
* `Gam_deriv`: `Gam (deriv f) = Gam f` (the shift `1 + a` disappears at the
  fixed points, which are all infinite).
* `Gam_iter`: `Gam^[n+1] f = deriv (diagonal^[n+1] f)`: iterating Γ is iterating the
  diagonal and taking fixed points once.

Application to the head chains (`Gm 0 = id`, `Gm (n+1) = Dg (Gm n) = Gam (f0 ∘ Gm n)`):

* `Gam_iter_sub_Gm`: `range (Gam^[n] f0) ⊆ range (Gm n)`, so `Gm n ≤ Gam^[n] f0`.
* **`mem_Gm_of_diag`**: every `w` fixed by all finite diagonal iterates over `Λ 1`
  lies in the range of every `Gm n`.
* **`Gm_le_Wd`**: `Gm n 0 ≤ Wd := Lv diagonal (Λ 1) ω 0 = D 1 (Λ 1) 1`, the least common
  fixed point of the `diagonal^[k] (Λ 1)`.
* **`gain2_level2_upper`**: `sup_n Gm n 0 ≤ Wd < nextType (Λ 1) 0 ≤ Λ 2 0`, and every
  point closed over `Λ 1` lies in every `range (Gm n)`.

Exactness:

* `f0_comp_Gm`: `f0 ∘ Gm (n+1) = Gm (n+1)`; hence **`Gm_eq_Gam`**: `Gm (n+1) = Gam^[n+1] f0`,
  and `Gm (n+1) = deriv (diagonal^[n+1] f0) = deriv (diagonal^[n+1] (Λ 1))`.
* **`sup_Gm_eq_Wd`**: `sup_n Gm n 0 = Wd`; `Wd_eq_f0`: `Wd = Lv diagonal f0 ω 0`.
* **`gain2_level2_position`**: `sup_n Gm n 0 = Wd = D 1 (Λ 1) 1 = Lv diagonal f0 ω 0`,
  `Wd ≤ gain 2`, `Wd < nextType (Λ 1) 0 ≤ Λ 2 0`. -/
namespace LogicUnity.CrossRepo.Gain2Level2Upper

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo DepthHierarchy Gain2ClosedTypes TransfiniteClosedTypes
open LogicUnity.CrossRepo.LevelReachOps LogicUnity.CrossRepo.LevelReach
open LogicUnity.CrossRepo.Gain2NestedDiag LogicUnity.CrossRepo.Gain2NestedPosition

private abbrev O := Ordinal.{0}

/-! ### Normal functions with positive value at zero -/

/-- Normal with a positive value at `0`. -/
structure NP (F : O → O) : Prop where
  normal : Order.IsNormal F
  pos : 0 < F 0

theorem NP.diag {F : O → O} (h : NP F) : NP (diagonal F) :=
  ⟨isNormal_veblenWith_zero h.normal h.pos, by
    change 0 < veblenWith F 0 0; rw [veblenWith_zero]; exact h.pos⟩

theorem NP.der {F : O → O} (h : NP F) : NP (deriv F) :=
  ⟨isNormal_deriv F, h.pos.trans_le (by
    rw [← deriv_fp h.normal 0]; exact h.normal.monotone zero_le)⟩

theorem NP.diagIter {F : O → O} (h : NP F) : ∀ n : ℕ, NP (diagonal^[n] F)
  | 0 => h
  | n+1 => by rw [Function.iterate_succ_apply']; exact (h.diagIter n).diag

/-- A normal function with positive value at `0` has no finite fixed points. -/
theorem nat_lt {F : O → O} (h : NP F) : ∀ n : ℕ, (n : O) < F n
  | 0 => by simpa using h.pos
  | n+1 => by
    have ih := nat_lt h n
    push_cast
    exact (Order.add_one_le_of_lt ih).trans_lt (h.normal.strictMono (lt_add_one (n : O)))

theorem omega_le_of_fixed {F : O → O} (h : NP F) {x : O} (hx : F x = x) : (ω : O) ≤ x := by
  by_contra hc
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 (lt_of_not_ge hc)
  exact (nat_lt h n).ne' hx

/-- Two strictly monotone functions with the same range are equal. -/
theorem eq_of_range_eq {f g : O → O} (hf : StrictMono f) (hg : StrictMono g)
    (e : Set.range f = Set.range g) : f = g :=
  funext fun x => le_antisymm (le_of_range_sub hf hg e.symm.le x) (le_of_range_sub hg hf e.le x)

/-! ### Range monotonicity of the Veblen hierarchy -/

/-- Range inclusion of the base lifts to every Veblen level. -/
theorem vW_range_mono {A B : O → O} (hA : Order.IsNormal A) (hB : Order.IsNormal B)
    (sub : Set.range A ⊆ Set.range B) :
    ∀ o : O, Set.range (veblenWith A o) ⊆ Set.range (veblenWith B o) := by
  intro o
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    rintro x ⟨y, rfl⟩
    by_cases ho : o = 0
    · subst ho
      simp only [veblenWith_zero]
      exact sub ⟨y, rfl⟩
    · refine (mem_range_veblenWith hB ho).2 fun b hb => ?_
      have fx := (mem_range_veblenWith hA ho).1 ⟨y, rfl⟩ b hb
      have le := le_of_range_sub (isNormal_veblenWith hB b).strictMono
        (isNormal_veblenWith hA b).strictMono (ih b hb) (veblenWith A o y)
      rw [fx] at le
      exact le_antisymm le (right_le_veblenWith hB b _)

/-- Fixed points of the diagonal transfer along range inclusion. -/
theorem diag_fix_mono {A B : O → O} (hA : Order.IsNormal A) (hB : NP B)
    (sub : Set.range A ⊆ Set.range B) {w : O} (hw : diagonal A w = w) : diagonal B w = w := by
  have le := le_of_range_sub (isNormal_veblenWith hB.normal w).strictMono
    (isNormal_veblenWith hA w).strictMono (vW_range_mono hA hB.normal sub w) 0
  change veblenWith A w 0 = w at hw
  rw [hw] at le
  exact le_antisymm le (left_le_veblenWith hB.normal hB.pos w 0)

/-! ### The Γ-transform -/

/-- The Γ-points over `F`. -/
noncomputable def Gam (F : O → O) : O → O := deriv (diagonal F)

theorem NP.gam {F : O → O} (h : NP F) : NP (Gam F) := h.diag.der

theorem NP.gamIter {F : O → O} (h : NP F) : ∀ n : ℕ, NP (Gam^[n] F)
  | 0 => h
  | n+1 => by rw [Function.iterate_succ_apply']; exact (h.gamIter n).gam

theorem mem_range_Gam {F : O → O} (h : NP F) (w : O) :
    w ∈ Set.range (Gam F) ↔ diagonal F w = w :=
  mem_range_deriv h.diag.normal

theorem Gam_range_mono {A B : O → O} (hA : NP A) (hB : NP B)
    (sub : Set.range A ⊆ Set.range B) : Set.range (Gam A) ⊆ Set.range (Gam B) := fun w hw =>
  (mem_range_Gam hB w).2 (diag_fix_mono hA.1 hB sub ((mem_range_Gam hA w).1 hw))

theorem Gam_iter_range_mono {A B : O → O} (hA : NP A) (hB : NP B)
    (sub : Set.range A ⊆ Set.range B) :
    ∀ n : ℕ, Set.range (Gam^[n] A) ⊆ Set.range (Gam^[n] B)
  | 0 => sub
  | n+1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Gam_range_mono (hA.gamIter n) (hB.gamIter n) (Gam_iter_range_mono hA hB sub n)

theorem range_deriv_sub {F : O → O} (hF : Order.IsNormal F) :
    Set.range (deriv F) ⊆ Set.range F := by
  rintro x ⟨y, rfl⟩
  exact ⟨deriv F y, deriv_fp hF y⟩

/-! ### The shift `veblenWith (deriv f) a = veblenWith f (1 + a)` -/

theorem vW_deriv_shift {f : O → O} (hf : Order.IsNormal f) :
    ∀ a : O, veblenWith (deriv f) a = veblenWith f (1 + a) := by
  have hg : Order.IsNormal (deriv f) := isNormal_deriv f
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha
      rw [veblenWith_zero, add_zero, veblenWith_one hf]
    · have ha' : (1 : O) + a ≠ 0 := by
        intro e; exact one_ne_zero (le_antisymm (e ▸ (le_self_add : (1 : O) ≤ 1 + a)) zero_le)
      refine eq_of_range_eq (isNormal_veblenWith hg a).strictMono
        (isNormal_veblenWith hf _).strictMono (Set.ext fun z => ?_)
      rw [mem_range_veblenWith hg ha, mem_range_veblenWith hf ha']
      constructor
      · intro H e he
        rcases eq_or_ne e 0 with rfl | e0
        · have h0 := H 0 (pos_iff_ne_zero.2 ha)
          rw [ih 0 (pos_iff_ne_zero.2 ha)] at h0
          exact veblenWith_eq_self_of_le hf zero_le h0
        · have e1 : (1 : O) ≤ e := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 e0)
          have ee : (1 : O) + (e - 1) = e := Ordinal.add_sub_cancel_of_le e1
          have lt : e - 1 < a := by
            rw [← ee] at he; exact (add_lt_add_iff_left 1).1 he
          have h1 := H (e - 1) lt
          rw [ih _ lt, ee] at h1
          exact h1
      · intro H b hb
        rw [ih b hb]
        exact H _ ((add_lt_add_iff_left 1).2 hb)

theorem diag_deriv_eq {f : O → O} (hf : Order.IsNormal f) {w : O} (hw : (ω : O) ≤ w) :
    diagonal (deriv f) w = diagonal f w := by
  change veblenWith (deriv f) w 0 = veblenWith f w 0
  rw [vW_deriv_shift hf, Ordinal.one_add_of_omega0_le hw]

/-- **`Gam (deriv f) = Gam f`.** -/
theorem Gam_deriv {f : O → O} (hf : NP f) : Gam (deriv f) = Gam f := by
  have hd : NP (deriv f) := hf.der
  refine eq_of_range_eq hd.gam.normal.strictMono hf.gam.normal.strictMono (Set.ext fun w => ?_)
  rw [mem_range_Gam hd, mem_range_Gam hf]
  constructor
  · intro e
    rwa [diag_deriv_eq hf.normal (omega_le_of_fixed hd.diag e)] at e
  · intro e
    rwa [diag_deriv_eq hf.normal (omega_le_of_fixed hf.diag e)]

/-- **Iterating Γ is iterating the diagonal**: `Gam^[n+1] f = deriv (diagonal^[n+1] f)`. -/
theorem Gam_iter {f : O → O} (hf : NP f) :
    ∀ n : ℕ, Gam^[n+1] f = deriv (diagonal^[n+1] f)
  | 0 => rfl
  | n+1 => by
    rw [Function.iterate_succ_apply', Gam_iter hf n, Gam_deriv (hf.diagIter (n+1)),
      Function.iterate_succ_apply' diagonal (n+1)]
    rfl

theorem mem_Gam_iter {f : O → O} (hf : NP f) (n : ℕ) (w : O) :
    w ∈ Set.range (Gam^[n+1] f) ↔ diagonal^[n+1] f w = w := by
  rw [Gam_iter hf n]; exact mem_range_deriv (hf.diagIter (n+1)).normal

/-! ### The head chains `Gm n` -/

theorem np_f0 : NP f0 := ⟨f0_normal, Gain2NestedLevels.f0_pos 0⟩

theorem np_f0_comp (n : ℕ) : NP (f0 ∘ Gm n) :=
  ⟨Gain2NestedLevels.baseN (Gm_normal n), Gain2NestedLevels.base_pos⟩

theorem Gm_succ (n : ℕ) : Gm (n+1) = Gam (f0 ∘ Gm n) := rfl

/-- Points of `Gm (n+1)` are fixed by `f0`; so `range Gm (n+1) ⊆ range (f0 ∘ Gm (n+1))`. -/
theorem range_Gm_sub (n : ℕ) : Set.range (Gm (n+1)) ⊆ Set.range (f0 ∘ Gm (n+1)) := by
  rintro z ⟨μ, rfl⟩
  set z := Gm (n+1) μ with hz
  have hb := np_f0_comp n
  have fix : diagonal (f0 ∘ Gm n) z = z := (mem_range_Gam hb z).1 ⟨μ, hz.symm⟩
  have zpos : z ≠ 0 := by
    have := (omega_le_of_fixed hb.diag fix)
    exact (omega0_pos.trans_le this).ne'
  have mem : z ∈ Set.range (veblenWith (f0 ∘ Gm n) z) := ⟨0, fix⟩
  have f1 := (mem_range_veblenWith hb.normal zpos).1 mem 0 (pos_iff_ne_zero.2 zpos)
  rw [veblenWith_zero] at f1
  change f0 (Gm n z) = z at f1
  have g1 : Gm n z = z :=
    le_antisymm ((le_f0 _).trans f1.le) (Gm_normal n).strictMono.le_apply
  rw [g1] at f1
  exact ⟨μ, by change f0 z = z; exact f1⟩

/-- `range (Gam^[n] f0) ⊆ range (f0 ∘ Gm n)`. -/
theorem Gam_iter_sub_f0Gm : ∀ n : ℕ, Set.range (Gam^[n] f0) ⊆ Set.range (f0 ∘ Gm n)
  | 0 => fun _ h => h
  | n+1 => by
    rw [Function.iterate_succ_apply']
    exact (Gam_range_mono (np_f0.gamIter n) (np_f0_comp n) (Gam_iter_sub_f0Gm n)).trans
      (range_Gm_sub n)

/-- **`range (Gam^[n] f0) ⊆ range (Gm n)`**, hence `Gm n ≤ Gam^[n] f0` pointwise. -/
theorem Gam_iter_sub_Gm : ∀ n : ℕ, Set.range (Gam^[n] f0) ⊆ Set.range (Gm n)
  | 0 => fun x _ => ⟨x, rfl⟩
  | n+1 => by
    rw [Function.iterate_succ_apply']
    exact Gam_range_mono (np_f0.gamIter n) (np_f0_comp n) (Gam_iter_sub_f0Gm n)

theorem Gm_le_Gam_iter (n : ℕ) (x : O) : Gm n x ≤ (Gam^[n] f0) x :=
  le_of_range_sub (Gm_normal n).strictMono (np_f0.gamIter n).normal.strictMono (Gam_iter_sub_Gm n) x

/-! ### Comparison with the diagonal iterates over `Λ 1` -/

theorem Λ1_eq : Λ 1 = deriv f0 := Λ_one

theorem np_Λ1 : NP (Λ 1) := by rw [Λ1_eq]; exact np_f0.der

/-- **Every common fixed point of the finite diagonal iterates over `Λ 1` lies in the range of
every head chain `Gm n`.** -/
theorem mem_Gm_of_diag {w : O} (hw : ∀ k : ℕ, diagonal^[k] (Λ 1) w = w) :
    ∀ n : ℕ, w ∈ Set.range (Gm n)
  | 0 => ⟨w, rfl⟩
  | n+1 => by
    have m : w ∈ Set.range (Gam^[n+1] (Λ 1)) := (mem_Gam_iter np_Λ1 n w).2 (hw (n+1))
    have sub : Set.range (Λ 1) ⊆ Set.range f0 := by rw [Λ1_eq]; exact range_deriv_sub f0_normal
    exact Gam_iter_sub_Gm (n+1) (Gam_iter_range_mono np_Λ1 np_f0 sub (n+1) m)

theorem Gm_zero_le_of_diag {w : O} (hw : ∀ k : ℕ, diagonal^[k] (Λ 1) w = w) (n : ℕ) :
    Gm n 0 ≤ w := by
  obtain ⟨μ, hμ⟩ := mem_Gm_of_diag hw n
  rw [← hμ]; exact (Gm_normal n).monotone zero_le

/-! ### The bound `Wd` -/

open LogicUnity.Lanes.OpusA4 (Lv Lv_nat Sx Sx_fixed_iff Sx_strict Lv_least_common good_base
  JointG)

/-- The least common fixed point of the finite diagonal iterates over `Λ 1`
(`= Sx diagonal (Λ 1) 1 = D 1 (Λ 1) 1`). -/
noncomputable def Wd : O := Lv diagonal (Λ 1) ω 0


theorem Wd_fixed (k : ℕ) : diagonal^[k] (Λ 1) Wd = Wd := by
  have L := (Lv_least_common good_base (Λ_fine 1).cal isSuccLimit_omega0).1
    k (Ordinal.natCast_lt_omega0 k)
  rwa [Lv_nat] at L

/-- **`Gm n 0 ≤ Wd` for every `n`.** -/
theorem Gm_le_Wd (n : ℕ) : Gm n 0 ≤ Wd := Gm_zero_le_of_diag Wd_fixed n

theorem sup_Gm_le_Wd : (⨆ n : ℕ, Gm n 0) ≤ Wd := Ordinal.iSup_le Gm_le_Wd


theorem D_one : DepthHierarchy.D 1 = Sx diagonal := by
  rw [show (1 : O) = 0 + 1 from (zero_add 1).symm, D_succ, D_zero]

/-- A point closed over `Λ 1` is fixed by `D 1 (Λ 1)`. -/
theorem D1_of_closed {w : O} (hw : ClosedOver (Λ 1) w) : (ω : O) ≤ w ∧ Sx diagonal (Λ 1) w = w := by
  have wpos : 0 < w := by rw [← hw.1]; exact opow_pos _ omega0_pos
  have d0 := hw.2 0 wpos
  rw [D_zero] at d0
  have wω : (ω : O) ≤ w := omega_le_of_fixed np_Λ1.diag d0
  have d1 := hw.2 1 (one_lt_omega0.trans_le wω)
  rw [D_one] at d1
  exact ⟨wω, d1⟩

/-- A point closed over `Λ 1` is fixed by all finite diagonal iterates over `Λ 1`. -/
theorem diag_of_closed {w : O} (hw : ClosedOver (Λ 1) w) : ∀ k : ℕ, diagonal^[k] (Λ 1) w = w := by
  obtain ⟨wω, d1⟩ := D1_of_closed hw
  have J := (Sx_fixed_iff good_base (Λ_fine 1).cal w).1 d1
  intro k
  have := J.2 k ((Ordinal.natCast_lt_omega0 k).trans_le wω)
  rwa [Lv_nat] at this

theorem Wd_eq_Sx : Wd = Sx diagonal (Λ 1) 1 := by unfold Wd Sx; rw [mul_one]

/-- **`Wd` lies strictly below the first point closed over `Λ 1`.** -/
theorem Wd_lt_nextType : Wd < nextType (Λ 1) 0 := by
  set W := nextType (Λ 1) 0
  have cl : ClosedOver (Λ 1) W := ((mem_range_nextType (Λ_fine 1).cal W).1 ⟨0, rfl⟩)
  obtain ⟨wω, d1⟩ := D1_of_closed cl
  have s := Sx_strict good_base (Λ_fine 1).cal (one_lt_omega0.trans_le wω)
  rw [d1] at s
  rw [Wd_eq_Sx]; exact s

theorem nextType_le_Λ2 : nextType (Λ 1) 0 ≤ Λ 2 0 := by
  obtain ⟨μ, hμ⟩ := lift_sub_nextType 2 (Λ_fine 1) ⟨0, rfl⟩
  change nextType (Λ 1) 0 ≤ Lift 2 (Λ 1) 0
  rw [← hμ]; exact (nextType_normal (Λ_fine 1).cal).monotone zero_le

/-- **Upper placement of the head-chain family.**
`sup_n Gm n 0 ≤ Wd < nextType (Λ 1) 0 ≤ Λ 2 0`, and every point closed over `Λ 1` lies in the
range of every `Gm n`. -/
theorem gain2_level2_upper :
    (⨆ n : ℕ, Gm n 0) ≤ Wd ∧ Wd < nextType (Λ 1) 0 ∧ nextType (Λ 1) 0 ≤ Λ 2 0 ∧
      (∀ w, ClosedOver (Λ 1) w → ∀ n, w ∈ Set.range (Gm n)) :=
  ⟨sup_Gm_le_Wd, Wd_lt_nextType, nextType_le_Λ2, fun _ hw => mem_Gm_of_diag (diag_of_closed hw)⟩

/-! ### Exactness: the head chains are the iterated Γ-transforms -/

/-- A diagonal fixed point is a fixed point of the base. -/
theorem down_diag {F : O → O} (h : NP F) {z : O} (hz : diagonal F z = z) : F z = z := by
  have zpos : z ≠ 0 := (omega0_pos.trans_le (omega_le_of_fixed h.diag hz)).ne'
  have f1 := (mem_range_veblenWith h.normal zpos).1 ⟨0, hz⟩ 0 (pos_iff_ne_zero.2 zpos)
  rwa [veblenWith_zero] at f1

theorem down_iter {F : O → O} (h : NP F) {z : O} :
    ∀ j : ℕ, diagonal^[j] F z = z → ∀ i ≤ j, diagonal^[i] F z = z
  | 0, hz, i, hi => by rwa [Nat.le_zero.1 hi]
  | j+1, hz, i, hi => by
    rcases Nat.lt_or_ge i (j+1) with lt | ge
    · rw [Function.iterate_succ_apply'] at hz
      exact down_iter h j (down_diag (h.diagIter j) hz) i (Nat.lt_succ_iff.1 lt)
    · rwa [le_antisymm hi ge]

/-- Points of `Gm (n+1)` are fixed by `f0`. -/
theorem f0_fix_Gm (n : ℕ) {z : O} (hz : z ∈ Set.range (Gm (n+1))) : f0 z = z := by
  have hb := np_f0_comp n
  have fix : diagonal (f0 ∘ Gm n) z = z := (mem_range_Gam hb z).1 hz
  have f1 : f0 (Gm n z) = z := down_diag hb fix
  have g1 : Gm n z = z :=
    le_antisymm ((le_f0 _).trans f1.le) (Gm_normal n).strictMono.le_apply
  rwa [g1] at f1

theorem f0_comp_Gm (n : ℕ) : f0 ∘ Gm (n+1) = Gm (n+1) :=
  funext fun x => f0_fix_Gm n ⟨x, rfl⟩

/-- **The head chains are exactly the iterated Γ-transforms**: `Gm (n+1) = Gam^[n+1] f0`. -/
theorem Gm_eq_Gam : ∀ n : ℕ, Gm (n+1) = Gam^[n+1] f0
  | 0 => rfl
  | n+1 => by
    rw [Gm_succ, f0_comp_Gm n, Gm_eq_Gam n, Function.iterate_succ_apply' Gam (n+1)]

theorem Gam_iter_Λ1 (n : ℕ) : Gam^[n+1] (Λ 1) = Gam^[n+1] f0 := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Λ1_eq, Gam_deriv np_f0]

theorem fine_f0 : Fine f0 := ⟨f0_normal, fun i => TF_eps i 0⟩

/-- `Gm (n+1)` enumerates the fixed points of `diagonal^[n+1] F`, for `F = f0` and `F = Λ 1`. -/
theorem Gm_eq_deriv_f0 (n : ℕ) : Gm (n+1) = deriv (diagonal^[n+1] f0) := by
  rw [Gm_eq_Gam, Gam_iter np_f0]

theorem Gm_eq_deriv_Λ1 (n : ℕ) : Gm (n+1) = deriv (diagonal^[n+1] (Λ 1)) := by
  rw [Gm_eq_Gam, ← Gam_iter_Λ1, Gam_iter np_Λ1]

theorem Gm_zero_mono : Monotone (fun n : ℕ => Gm n 0) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rcases n with _ | n
  · exact zero_le
  · have e : diagonal^[n+1+1] f0 (Gm (n+1+1) 0) = Gm (n+1+1) 0 := by
      rw [Gm_eq_deriv_f0 (n+1)]; exact deriv_fp (np_f0.diagIter (n+1+1)).normal 0
    have e' := down_iter np_f0 (n+1+1) e (n+1) (Nat.le_succ _)
    have m : Gm (n+1+1) 0 ∈ Set.range (Gm (n+1)) := by
      rw [Gm_eq_deriv_f0 n, mem_range_deriv (np_f0.diagIter (n+1)).normal]; exact e'
    obtain ⟨μ, hμ⟩ := m
    rw [← hμ]; exact (Gm_normal (n+1)).monotone zero_le

/-- **Exact supremum.** For a calibrated base `F` whose diagonal iterates have the `Gm (n+1)`
as fixed-point enumerations, `sup_n Gm n 0` is the least common fixed point of all
`diagonal^[k] F`. -/
theorem sup_Gm_eq {F : O → O} (hF : Fine F) (hp : NP F)
    (hG : ∀ n : ℕ, Gm (n+1) = deriv (diagonal^[n+1] F)) :
    (⨆ n : ℕ, Gm n 0) = Lv diagonal F ω 0 := by
  set a : ℕ → O := fun n => Gm n 0 with ha
  have fixa : ∀ k n : ℕ, k ≤ n+1 → diagonal^[k] F (a (n+1)) = a (n+1) := by
    intro k n hk
    have e : diagonal^[n+1] F (a (n+1)) = a (n+1) := by
      simp only [ha]; rw [hG n]; exact deriv_fp (hp.diagIter (n+1)).normal 0
    exact down_iter hp (n+1) e k hk
  have bdd : BddAbove (Set.range a) := Ordinal.bddAbove_of_small
  have fixs : ∀ k : ℕ, diagonal^[k] F (⨆ n, a n) = ⨆ n, a n := by
    intro k
    have N := (hp.diagIter k).normal
    refine le_antisymm ?_ N.strictMono.le_apply
    rw [N.map_iSup bdd]
    refine Ordinal.iSup_le fun n => ?_
    have m : a n ≤ a (n + k + 1) := Gm_zero_mono (by omega)
    calc diagonal^[k] F (a n) ≤ diagonal^[k] F (a (n + k + 1)) := N.monotone m
      _ = a (n + k + 1) := fixa k (n + k) (by omega)
      _ ≤ ⨆ n, a n := Ordinal.le_iSup a _
  refine le_antisymm ?_ ?_
  · refine Ordinal.iSup_le fun n => ?_
    rcases n with _ | n
    · exact zero_le
    · have L := (Lv_least_common good_base hF.cal isSuccLimit_omega0).1
      have mem : Lv diagonal F ω 0 ∈ Set.range (Gm (n+1)) := by
        rw [hG n, mem_range_deriv (hp.diagIter (n+1)).normal]
        have := L ((n+1 : ℕ) : O) (Ordinal.natCast_lt_omega0 (n+1))
        rwa [Lv_nat] at this
      obtain ⟨μ, hμ⟩ := mem
      change Gm (n+1) 0 ≤ _
      rw [← hμ]; exact (Gm_normal (n+1)).monotone zero_le
  · refine (Lv_least_common good_base hF.cal isSuccLimit_omega0).2 fun j hj => ?_
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hj
    rw [Lv_nat]; exact fixs k

/-- **The head-chain family has supremum exactly `Wd = D 1 (Λ 1) 1`**, which is also the least
common fixed point of the diagonal iterates over `f0`. -/
theorem sup_Gm_eq_Wd : (⨆ n : ℕ, Gm n 0) = Wd := sup_Gm_eq (Λ_fine 1) np_Λ1 Gm_eq_deriv_Λ1

theorem Wd_eq_f0 : Wd = Lv diagonal f0 ω 0 :=
  sup_Gm_eq_Wd.symm.trans (sup_Gm_eq fine_f0 np_f0 Gm_eq_deriv_f0)

theorem Wd_eq_D1 : Wd = DepthHierarchy.D 1 (Λ 1) 1 := by rw [D_one, Wd_eq_Sx]

/-- **Gain 2 is at least `Wd`** (the head-chain witnesses `d (n+1)` of A-R1023). -/
theorem Wd_le_gain : Wd ≤ BOCutSeries.gain 2 := sup_Gm_eq_Wd ▸ sup_Gm_le_gain

/-- **Position of the head-chain family.** Its supremum is exactly
`Wd = D 1 (Λ 1) 1 = Lv diagonal f0 ω 0` (the least common fixed point of the finite diagonal
iterates over `f0`, equivalently over `Λ 1`); `Wd ≤ gain 2`; and
`Wd < nextType (Λ 1) 0 ≤ Λ 2 0`. -/
theorem gain2_level2_position :
    (⨆ n : ℕ, Gm n 0) = Wd ∧ Wd = DepthHierarchy.D 1 (Λ 1) 1 ∧ Wd = Lv diagonal f0 ω 0 ∧
      Wd ≤ BOCutSeries.gain 2 ∧ Wd < nextType (Λ 1) 0 ∧ nextType (Λ 1) 0 ≤ Λ 2 0 :=
  ⟨sup_Gm_eq_Wd, Wd_eq_D1, Wd_eq_f0, Wd_le_gain, Wd_lt_nextType, nextType_le_Λ2⟩

end LogicUnity.CrossRepo.Gain2Level2Upper

#print axioms LogicUnity.CrossRepo.Gain2Level2Upper.vW_deriv_shift
#print axioms LogicUnity.CrossRepo.Gain2Level2Upper.Gam_iter
#print axioms LogicUnity.CrossRepo.Gain2Level2Upper.mem_Gm_of_diag
#print axioms LogicUnity.CrossRepo.Gain2Level2Upper.gain2_level2_upper
#print axioms LogicUnity.CrossRepo.Gain2Level2Upper.Gm_eq_Gam
#print axioms LogicUnity.CrossRepo.Gain2Level2Upper.sup_Gm_eq_Wd
#print axioms LogicUnity.CrossRepo.Gain2Level2Upper.Wd_eq_f0
#print axioms LogicUnity.CrossRepo.Gain2Level2Upper.gain2_level2_position
