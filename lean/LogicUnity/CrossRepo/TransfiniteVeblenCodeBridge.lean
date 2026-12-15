import LogicUnity.CrossRepo.TransfiniteVeblenCodeFinite
import LogicUnity.CrossRepo.TransfiniteContexts

/-! The transfinite Veblen notation against the repository's depth hierarchy.

`DepthHierarchy.D δ` acts on calibrated normal functions; `longMinimum 1` is the least epsilon
number fixed by every `D δ (ω^·)` with `δ` below it (`TransfiniteContexts.longMinimum_one_depths`).

Proved here:

* `D_le_sec`: for every depth `δ` and calibrated `f`, `D δ f x ≤ Sec (δ+1) f 1 x` for all `x`.
  The successor step bounds the iterates `Lv (D δ) f j ≤ Sec (δ+1) f j` (`Lv_le_sec`), using
  monotonicity of the sections in the base (`sec_mono_base`) and the one-step inequality
  `Sec p (Sec p f j) 1 ≤ Sec p f (j+1)` (`sec_step_le`). Hence `longMinimum 1 ≤ LV`.
* `D_fix_closed`: a fixed point of `D δ f` is a common fixed point of `f` and of every
  diagonal `Diag q f`, `q < δ`. The successor step (`iter_closure`) shows, by induction on
  `b`, that `Sec δ f b ≤ Lv (D δ) f (ω·b)` pointwise and that common fixed points of the
  iterates below `ω·(b+1)` are closed for the sections up to `b`. Hence `LV ≤ longMinimum 1`.
* `LV_eq_longMinimum_one`: **the bound of the notation is `longMinimum 1`**; so normal forms
  evaluate below `L(1)` (`eval_lt_L1`), every ordinal below `L(1)` has one (`surj_below_L1`),
  and `eval` is an order isomorphism onto `L(1)` (`orderIsoL1`, `orderIsoL1_less`). -/
namespace LogicUnity.CrossRepo.TransfiniteVeblenCodeBridge

open Ordinal Order LogicUnity.CrossRepo.TransfiniteVeblenCodeSem
  LogicUnity.CrossRepo.TransfiniteVeblenCode LogicUnity.CrossRepo.TransfiniteVeblenCodeSurj
  LogicUnity.CrossRepo.TransfiniteVeblenCodeFinite
open LogicUnity.Lanes.AstraA hiding O
open LogicUnity.Lanes.OpusA4 LogicUnity.CrossRepo.DepthHierarchy
open scoped Ordinal

/-! ### Comparing normal functions through ranges -/

/-- The enumeration of a larger range is pointwise smaller. -/
theorem le_of_range_subset {G H : O → O} (hG : IsNormal G) (hH : IsNormal H)
    (sub : Set.range H ⊆ Set.range G) (x : O) : G x ≤ H x := by
  choose y hy using fun x => sub ⟨x, rfl⟩
  have ys : StrictMono y := fun a b hab => by
    have := hH.strictMono hab
    rw [← hy a, ← hy b] at this
    exact hG.strictMono.lt_iff_lt.1 this
  exact (hG.monotone ys.le_apply).trans (hy x).le

/-- A normal function fixing every value of `H` lies below `H`. -/
theorem le_of_range_fixed {G H : O → O} (hG : IsNormal G) (hH : IsNormal H)
    (fix : ∀ x, G (H x) = H x) (x : O) : G x ≤ H x :=
  (hG.monotone hH.strictMono.le_apply).trans (fix x).le

/-- Fixed points of a larger normal function are fixed by a smaller one. -/
theorem fix_of_le {G H : O → O} (hG : IsNormal G) (le : ∀ x, G x ≤ H x) {z : O} (hz : H z = z) :
    G z = z :=
  le_antisymm ((le z).trans hz.le) hG.strictMono.le_apply

theorem derivFamily_mono {ι : Type 1} [Small.{0} ι] {F1 F2 : ι → O → O}
    (h1 : ∀ i, IsNormal (F1 i)) (h2 : ∀ i, IsNormal (F2 i)) (le : ∀ i x, F1 i x ≤ F2 i x) (x : O) :
    derivFamily F1 x ≤ derivFamily F2 x := by
  apply le_of_range_subset (isNormal_derivFamily _) (isNormal_derivFamily _)
  intro z hz
  rw [mem_range_derivFamily h2] at hz
  rw [mem_range_derivFamily h1]
  exact fun i => fix_of_le (h1 i) (le i) (hz i)

/-! ### Monotonicity of the sections -/

variable {f : O → O}

/-- Sections are monotone in the base. -/
theorem sec_mono_base : ∀ (p : O) {h h' : O → O}, IsNormal h → 0 < h 0 → IsNormal h' → 0 < h' 0 →
    (∀ x, h x ≤ h' x) → ∀ a x, Sec p h a x ≤ Sec p h' a x := by
  intro p
  induction p using WellFoundedLT.induction with
  | _ p ihp =>
  intro h h' hn hp hn' hp' le a
  induction a using WellFoundedLT.induction with
  | _ a iha =>
  intro x
  rcases eq_or_ne a 0 with rfl | ha
  · rw [sec_zero_coef, sec_zero_coef]; exact le x
  rw [sec_of_ne p h ha, sec_of_ne p h' ha]
  refine derivFamily_mono (fam_normal (fun q _ _ => diag_normal q) hn hp a)
    (fam_normal (fun q _ _ => diag_normal q) hn' hp' a) (fun i y => ?_) x
  rcases i with ⟨b, _ | q⟩
  · exact iha b.1 b.2 y
  · exact ihp q.1 q.2 (sec_normal p hn hp b.1) (sec_pos p hn hp b.1)
      (sec_normal p hn' hp' b.1) (sec_pos p hn' hp' b.1) (iha b.1 b.2) y 0

/-- First sections are monotone in the position. -/
theorem sec_one_mono_pos (hn : IsNormal f) (hp : 0 < f 0) {q p : O} (hqp : q ≤ p) (x : O) :
    Sec q f 1 x ≤ Sec p f 1 x := by
  apply le_of_range_subset (sec_normal q hn hp 1) (sec_normal p hn hp 1)
  intro z hz
  have fa := sec_fix p hn hp zero_lt_one hz
  rw [sec_zero_coef] at fa
  refine (mem_range_sec q hn hp one_ne_zero).2 fun b hb => ?_
  rw [Order.lt_one_iff.1 hb, sec_zero_coef]
  exact ⟨fa.1, fun q' hq' => fa.2 q' (hq'.trans_le hqp)⟩

/-- One more first section over a section is below the next section. -/
theorem sec_step_le (p : O) (hn : IsNormal f) (hp : 0 < f 0) (j x : O) :
    Sec p (Sec p f j) 1 x ≤ Sec p f (j+1) x := by
  have sn := sec_normal p hn hp j
  have sp := sec_pos p hn hp j
  apply le_of_range_subset (sec_normal p sn sp 1) (sec_normal p hn hp (j+1))
  intro z hz
  have fa := sec_fix p hn hp (lt_add_one j) hz
  refine (mem_range_sec p sn sp one_ne_zero).2 fun b hb => ?_
  rw [Order.lt_one_iff.1 hb, sec_zero_coef]
  exact fa

/-- A value of a section with coefficient at least two is fixed by the first section. -/
theorem first_fix (p : O) (hn : IsNormal f) (hp : 0 < f 0) {z : O} (two : (2 : O) ≤ z)
    (hz : Diag p f z = z) : Sec p f 1 z = z := by
  have zpos : 0 < z := (zero_lt_two).trans_le two
  have mem := range_sec_mono p hn hp two ((diag_eq_self_iff p hn hp zpos).1 hz)
  exact (sec_fix p hn hp one_lt_two mem).1

theorem two_le_of_eps {z : O} (ez : (ω : O) ^ z = z) : (2 : O) ≤ z :=
  ((Ordinal.lt_omega0.2 ⟨2, rfl⟩).trans (Proofs.Dec8.omega_lt_of_epsilon ez)).le

theorem omega_mul_eps {z : O} (ez : (ω : O) ^ z = z) : (ω : O) * z = z := by
  have hz : (ω : O) ≤ z := (Proofs.Dec8.omega_lt_of_epsilon ez).le
  calc (ω : O) * z = ω ^ (1 : O) * ω ^ z := by rw [opow_one, ez]
    _ = ω ^ (1 + z) := (opow_add _ _ _).symm
    _ = z := by rw [one_add_of_omega0_le hz, ez]

/-! ### The depth hierarchy below the sections -/

/-- The iterates of a depth below the sections, given the bound at that depth. -/
theorem Lv_le_sec {δ : O}
    (ub : ∀ {h g : O → O}, Calibrates h g → ∀ x, D δ h x ≤ Sec (δ+1) h 1 x)
    {g : O → O} (c : Calibrates f g) : ∀ (j x : O), Lv (D δ) f j x ≤ Sec (δ+1) f j x := by
  have G := good_depth δ
  intro j
  induction j using Ordinal.limitRecOn with
  | zero => intro x; rw [Lv_zero, sec_zero_coef]
  | add_one j ih =>
    intro x
    obtain ⟨cj, -, -⟩ := calibrationG G c j
    rw [Lv_succ]
    refine (ub cj x).trans ?_
    refine (sec_mono_base (δ+1) cj.normal cj.positive (sec_normal _ c.normal c.positive j)
      (sec_pos _ c.normal c.positive j) ih 1 x).trans ?_
    exact sec_step_le (δ+1) c.normal c.positive j x
  | limit l hl ih =>
    have cl := (calibrationG G c l).1
    apply le_of_range_subset cl.normal (sec_normal _ c.normal c.positive l)
    intro z hz
    refine (range_Lv_limit G c hl).2 fun j hj => ?_
    have cj := (calibrationG G c j).1
    exact fix_of_le cj.normal (ih j hj) (sec_fix _ c.normal c.positive hj hz).1

/-- **Every depth lies below the first section one position higher.** -/
theorem D_le_sec : ∀ (δ : O) {h g : O → O}, Calibrates h g → ∀ x, D δ h x ≤ Sec (δ+1) h 1 x := by
  intro δ
  induction δ using Ordinal.limitRecOn with
  | zero =>
    intro h g c x
    rw [← diag_zero_eq_D_zero c.normal c.positive, zero_add]
    apply le_of_range_fixed (diag_normal 0 c.normal c.positive) (sec_normal 1 c.normal c.positive 1)
    intro y
    have fa := sec_fix 1 c.normal c.positive zero_lt_one ⟨y, rfl⟩
    rw [sec_zero_coef] at fa
    exact fa.2 0 zero_lt_one
  | add_one δ ih =>
    intro h g c x
    have G := good_depth δ
    have cD := (good_depth (δ+1)).cal c
    apply le_of_range_fixed cD.normal (sec_normal _ c.normal c.positive 1)
    intro y
    set z := Sec (δ+1+1) h 1 y
    have fa := sec_fix (δ+1+1) c.normal c.positive zero_lt_one ⟨y, rfl⟩
    rw [sec_zero_coef] at fa
    have ez : (ω : O) ^ z = z := c.epsilon z fa.1
    have zl : IsSuccLimit z := Proofs.N61.epsilon_is_limit ez
    have dz : Diag (δ+1) h z = z := fa.2 (δ+1) (lt_add_one _)
    have mem : z ∈ Set.range (Sec (δ+1) h z) :=
      (diag_eq_self_iff _ c.normal c.positive (Proofs.N61.epsilon_pos ez)).1 dz
    have fixes : ∀ j < z, Lv (D δ) h j z = z := by
      intro j hj
      have cj := (calibrationG G c j).1
      exact fix_of_le cj.normal (Lv_le_sec (fun c' x' => ih c' x') c j)
        (sec_fix _ c.normal c.positive hj mem).1
    have least := (Lv_least_common G c zl).2 fixes
    apply le_antisymm _ cD.normal.strictMono.le_apply
    rw [D_succ]
    change Lv (D δ) h (ω * z) 0 ≤ z
    rw [omega_mul_eps ez]
    exact least
  | limit l hl ih =>
    intro h g c x
    have cl := (good_depth l).cal c
    refine (le_of_range_subset cl.normal (sec_normal l c.normal c.positive 1) ?_ x).trans
      (sec_one_mono_pos c.normal c.positive (lt_add_one l).le x)
    intro z hz
    have fa := sec_fix l c.normal c.positive zero_lt_one hz
    rw [sec_zero_coef] at fa
    have ez : (ω : O) ^ z = z := c.epsilon z fa.1
    refine (range_limit hl c z).2 fun j hj => ?_
    have cj := (good_depth j).cal c
    have dz : Diag (j+1) h z = z := fa.2 (j+1) (hl.add_one_lt hj)
    exact fix_of_le cj.normal (ih j hj c)
      (first_fix (j+1) c.normal c.positive (two_le_of_eps ez) dz)

/-! ### Fixed points of the depths are closed under the sections -/

/-- Closure transfers down along pointwise domination of bases. -/
theorem fixAll_of_le (π : O) {h h' : O → O} (hn : IsNormal h) (hp : 0 < h 0) (hn' : IsNormal h')
    (hp' : 0 < h' 0) (le : ∀ x, h x ≤ h' x) {z : O} (hz : FixAll π h' z) : FixAll π h z := by
  refine ⟨fix_of_le hn le hz.1, fun q hq => ?_⟩
  exact fix_of_le (diag_normal q hn hp) (fun x => sec_mono_base q hn hp hn' hp' le x 0)
    (hz.2 q hq)

/-- Given closure at depth `δ` for every calibrated base: the sections at position `δ` lie
below the `ω·b`-th iterate of `D δ`, and common fixed points of the iterates below `ω·(b+1)`
are closed for the sections up to `b`. -/
theorem iter_closure {δ : O}
    (A : ∀ {h g : O → O}, Calibrates h g → ∀ w, D δ h w = w → FixAll δ h w)
    {g : O → O} (c : Calibrates f g) : ∀ b : O,
      (∀ x, Sec δ f b x ≤ Lv (D δ) f (ω * b) x) ∧
      (∀ z, (∀ j < ω * (b+1), Lv (D δ) f j z = z) → ∀ b' ≤ b, FixAll δ (Sec δ f b') z) := by
  have G := good_depth δ
  intro b
  induction b using WellFoundedLT.induction with
  | _ b ih =>
  have P : ∀ x, Sec δ f b x ≤ Lv (D δ) f (ω * b) x := by
    rcases eq_or_ne b 0 with rfl | hb
    · intro x; rw [mul_zero, Lv_zero, sec_zero_coef]
    have lim : IsSuccLimit ((ω : O) * b) :=
      isSuccLimit_mul_left isSuccLimit_omega0 (pos_iff_ne_zero.2 hb)
    apply le_of_range_subset (sec_normal δ c.normal c.positive b)
      (calibrationG G c (ω * b)).1.normal
    intro z hz
    have fz := (range_Lv_limit G c lim).1 hz
    refine (mem_range_sec δ c.normal c.positive hb).2 fun b' hb' => ?_
    refine (ih b' hb').2 z (fun j hj => fz j (hj.trans_le ?_)) b' le_rfl
    exact mul_le_mul_right (Order.add_one_le_of_lt hb') _
  refine ⟨P, fun z hz b' hb' => ?_⟩
  rcases hb'.lt_or_eq with lt | rfl
  · refine (ih b' lt).2 z (fun j hj => hz j (hj.trans_le ?_)) b' le_rfl
    exact mul_le_mul_right ((Order.add_one_le_of_lt lt).trans le_self_add) _
  · have ch := (calibrationG G c (ω * b')).1
    have step : D δ (Lv (D δ) f (ω * b')) z = z := by
      have := hz (ω * b' + 1) (by
        rw [mul_add_one]
        exact (_root_.add_lt_add_iff_left _).2 one_lt_omega0)
      rwa [Lv_succ] at this
    exact fixAll_of_le δ (sec_normal δ c.normal c.positive b') (sec_pos δ c.normal c.positive b')
      ch.normal ch.positive P (A ch z step)

/-- **A fixed point of a depth is closed under every diagonal below that depth.** -/
theorem D_fix_closed : ∀ (δ : O) {h g : O → O}, Calibrates h g → ∀ w, D δ h w = w →
    FixAll δ h w := by
  intro δ
  induction δ using Ordinal.limitRecOn with
  | zero =>
    intro h g c w hw
    exact ⟨(good_depth 0).down c w hw, fun q hq => absurd hq (not_lt_zero)⟩
  | add_one δ ih =>
    intro h g c w hw
    have G := good_depth δ
    have hf : h w = w := (good_depth (δ+1)).down c w hw
    have ew : (ω : O) ^ w = w := c.epsilon w hf
    have wl : IsSuccLimit w := Proofs.N61.epsilon_is_limit ew
    have hw' : Lv (D δ) h w 0 = w := by
      rw [D_succ] at hw
      change Lv (D δ) h (ω * w) 0 = w at hw
      rwa [omega_mul_eps ew] at hw
    have fixes : ∀ j < w, Lv (D δ) h j w = w :=
      (range_Lv_limit G c wl).1 ⟨0, hw'⟩
    have cl := iter_closure (fun c' w' hw'' => ih c' w' hw'') c
    have mem : w ∈ Set.range (Sec δ h w) := by
      refine (mem_range_sec δ c.normal c.positive (Proofs.N61.epsilon_pos ew).ne').2 fun b hb => ?_
      refine (cl b).2 w (fun j hj => fixes j (hj.trans ?_)) b le_rfl
      rw [← omega_mul_eps ew]
      exact (isNormal_mul_right omega0_pos).strictMono (wl.add_one_lt hb)
    have dδ : Diag δ h w = w := by
      obtain ⟨y, hy⟩ := mem
      apply le_antisymm _ (diag_normal δ c.normal c.positive).strictMono.le_apply
      exact ((sec_normal δ c.normal c.positive w).monotone zero_le).trans hy.le
    have one : D δ h w = w := by
      have := fixes 1 (one_lt_omega0.trans (Proofs.Dec8.omega_lt_of_epsilon ew))
      rwa [show (1 : O) = 0 + 1 from (zero_add 1).symm, Lv_succ, Lv_zero] at this
    have low := ih c w one
    refine ⟨hf, fun q hq => ?_⟩
    rcases (Order.lt_add_one_iff.1 hq).lt_or_eq with lt | rfl
    · exact low.2 q lt
    · exact dδ
  | limit l hl ih =>
    intro h g c w hw
    have fall := (range_limit hl c w).1 ⟨w, hw⟩
    refine ⟨(good_depth l).down c w hw, fun q hq => ?_⟩
    exact (ih (q+1) (hl.add_one_lt hq) c w (fall (q+1) (hl.add_one_lt hq))).2 q (lt_add_one q)

/-! ### The bound -/

theorem scale_zero_eq : scale 0 = F := rfl

/-- `longMinimum 1` is at most the bound `LV` of the notation. -/
theorem longMinimum_one_le_LV : LogicUnity.CrossRepo.longMinimum 1 ≤ LV := by
  apply LogicUnity.CrossRepo.TransfiniteContexts.longMinimum_one_depths.2
  refine ⟨LV_eps, fun δ hδ => ?_⟩
  have lim := Proofs.N61.epsilon_is_limit LV_eps
  have dz : Diag (δ+1) F LV = LV := LV_mem.2 (δ+1) (lim.add_one_lt hδ)
  have fx := first_fix (δ+1) F_normal F_pos (two_le_of_eps LV_eps) dz
  have c := calibrates 0
  exact fix_of_le ((good_depth δ).cal c).normal (D_le_sec δ c) fx

/-- `LV` is at most `longMinimum 1`. -/
theorem LV_le_longMinimum_one : LV ≤ LogicUnity.CrossRepo.longMinimum 1 := by
  obtain ⟨⟨eL, fixL⟩, -⟩ := LogicUnity.CrossRepo.TransfiniteContexts.longMinimum_one_depths
  apply csInf_le' (s := LVset)
  refine ⟨Proofs.N61.epsilon_pos eL, fun q hq => ?_⟩
  have lim := Proofs.N61.epsilon_is_limit eL
  exact (D_fix_closed (q+1) (calibrates 0) _ (fixL (q+1) (lim.add_one_lt hq))).2 q (lt_add_one q)

/-- **The bound of the notation is `L(1)`.** -/
theorem LV_eq_longMinimum_one : LV = LogicUnity.CrossRepo.longMinimum 1 :=
  le_antisymm LV_le_longMinimum_one longMinimum_one_le_LV

/-- Every normal form evaluates below `longMinimum 1`. -/
theorem eval_lt_L1 (t : Code) (ht : t.Good) : eval t < LogicUnity.CrossRepo.longMinimum 1 :=
  LV_eq_longMinimum_one ▸ eval_lt_LV t ht

/-- The values of the normal forms are exactly the ordinals below `longMinimum 1`. -/
theorem range_iff_L1 (α : O) :
    α < LogicUnity.CrossRepo.longMinimum 1 ↔ ∃ c : Code, c.Good ∧ eval c = α := by
  rw [← LV_eq_longMinimum_one]; exact range_iff α

/-- `eval` is an order isomorphism from the normal forms, ordered by the executable `less`,
onto the ordinals below `longMinimum 1`. -/
noncomputable def orderIsoL1 :
    {c : Code // c.Good} ≃ Set.Iio (LogicUnity.CrossRepo.longMinimum 1 : O) :=
  orderIso.trans (Equiv.setCongr (by rw [LV_eq_longMinimum_one]))

theorem orderIsoL1_less {a b : {c : Code // c.Good}} :
    less a.1 b.1 = true ↔ orderIsoL1 a < orderIsoL1 b :=
  less_spec a.2 b.2

/-- **Completeness below `L(1)`.** Every ordinal below `longMinimum 1` is the value of a
normal form of the transfinite Veblen notation. -/
theorem surj_below_L1 (α : O) (hα : α < LogicUnity.CrossRepo.longMinimum 1) :
    ∃ c : Code, c.Good ∧ eval c = α :=
  surj α (hα.trans_le longMinimum_one_le_LV)

end LogicUnity.CrossRepo.TransfiniteVeblenCodeBridge

#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeBridge.D_le_sec
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeBridge.longMinimum_one_le_LV
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeBridge.surj_below_L1
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeBridge.D_fix_closed
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeBridge.LV_eq_longMinimum_one
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeBridge.range_iff_L1
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeBridge.orderIsoL1_less
