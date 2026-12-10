import LogicUnity.Lanes.AstraA5.SecondGadget
import LogicUnity.Lanes.AstraA5.Sequences

/-! The A5 calibration (`Levels`, `Calibration`, `SecondGadget`) relativised to an
arbitrary calibrated pair (f, g). For `Calibrates f g`:

* `lev f a` is the base hierarchy over f (lev f 0 = f, successor = diagonal, limit =
  common fixed points);
* `B 2 g s` is the least z > s fixed by every `lev f j`, j < ω^ω^s (`B2_next`);
* `Hier (B 2 g) 1 t` is the least f-joint point above t (`B2_hier_least`), where
  `JointW f z` means 0 < z ∧ ∀ j < z, lev f j z = z;
* `B 2 g 0 = lev f ω 0`.

With f = ω^·, g = g₀ this is exactly the A5 development (`lev_base`). -/
namespace LogicUnity.Lanes.OpusA4

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.AstraA5

noncomputable def lev (f : Op) (a : O) : Op :=
  Ordinal.limitRecOn a f (fun _ F => diagonal F)
    (fun l _ ih => derivFamily fun j : Set.Iio l => ih j.1 j.2)

section
variable (f : Op)
theorem lev_zero : lev f 0 = f := by unfold lev; rw [limitRecOn_zero]
theorem lev_succ (a : O) : lev f (a+1) = diagonal (lev f a) := by
  unfold lev; rw [limitRecOn_add_one]
theorem lev_limit {l : O} (hl : IsSuccLimit l) :
    lev f l = derivFamily (fun j : Set.Iio l => lev f j.1) := by
  unfold lev; rw [limitRecOn_limit _ _ _ _ hl]
end

/-- Over the base ω^· the relativised hierarchy is the A5 one. -/
theorem lev_base : lev (scale 0) = level := by
  funext a
  induction a using Ordinal.limitRecOn with
  | zero => rw [lev_zero,level_zero]
  | add_one a ih => rw [lev_succ,level_succ,ih]
  | limit l hl ih =>
    rw [lev_limit _ hl,level_limit hl]
    congr 1

variable {f g : Op}

theorem lev_properties (c : Calibrates f g) (a : O) : IsNormal (lev f a) ∧ 0 < lev f a 0 := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [lev_zero]; exact ⟨c.normal,c.positive⟩
  | add_one a ih =>
    rw [lev_succ]
    exact ⟨isNormal_veblenWith_zero ih.1 ih.2,veblenWith_pos ih.1 ih.2⟩
  | limit l hl ih =>
    rw [lev_limit _ hl]
    refine ⟨isNormal_derivFamily _,pos_iff_ne_zero.2 ?_⟩
    intro e
    have fix := (mem_range_derivFamily (fun j : Set.Iio l => (ih j.1 j.2).1)).1
      (show (0 : O) ∈ Set.range (derivFamily (fun j : Set.Iio l => lev f j.1)) from ⟨0,e⟩)
      ⟨0,pos_iff_ne_zero.2 hl.ne_bot⟩
    exact c.positive.ne' (lev_zero f ▸ fix)

theorem range_lev_limit (c : Calibrates f g) {l z : O} (hl : IsSuccLimit l) :
    z ∈ Set.range (lev f l) ↔ ∀ j < l, lev f j z = z := by
  rw [lev_limit _ hl,mem_range_derivFamily (fun j : Set.Iio l => (lev_properties c j.1).1)]
  exact Subtype.forall

theorem lev_fixed_down (c : Calibrates f g) {a z : O} (hz : lev f a z = z) :
    ∀ j ≤ a, lev f j z = z := by
  induction a using Ordinal.limitRecOn with
  | zero => intro j hj; simpa only [le_zero_iff.1 hj] using hz
  | add_one a ih =>
    intro j hj
    rcases hj.lt_or_eq with hlt | rfl
    · have hp := lev_properties c a
      have pos : 0 < z := ((lev_properties c (a+1)).2.trans_le
        ((lev_properties c (a+1)).1.monotone zero_le)).trans_eq hz
      have h := veblenWith_veblenWith_of_lt hp.1 pos (0 : O)
      rw [veblenWith_zero] at h
      change lev f a (diagonal (lev f a) z) = diagonal (lev f a) z at h
      rw [lev_succ] at hz
      rw [hz] at h
      exact ih h j (Order.lt_add_one_iff.1 hlt)
    · exact hz
  | limit l hl _ =>
    intro j hj
    rcases hj.lt_or_eq with h | rfl
    · exact (range_lev_limit c hl).1 ⟨z,hz⟩ j h
    · exact hz

theorem lev_epsilon (c : Calibrates f g) {a z : O} (hz : lev f a z = z) : ω^z = z := by
  have h := lev_fixed_down c hz 0 zero_le
  rw [lev_zero] at h
  exact c.epsilon _ h

noncomputable def stg (g : Op) (a : O) : Op := it (B 1) a g

theorem stg_exp (c : Calibrates f g) (a : O) : Exp (stg g a) :=
  it_exp (raises_B 1) c.expansive a

theorem stg_normal (c : Calibrates f g) (s : O) : IsNormal (fun a => stg g a s) :=
  iter_normal (raises_B 1) c.expansive s

theorem stg_zero : stg g 0 = g := iter_zero ..
theorem stg_succ (a : O) : stg g (a+1) = push (stg g a) := iter_succ ..
theorem stg_limit {l : O} (hl : IsSuccLimit l) (s : O) :
    stg g l s = ⨆ j : Set.Iio l, stg g j.1 s := iter_limit _ _ hl s

open scoped Classical in
noncomputable def wrk (g : Op) (a : O) : Op :=
  if IsSuccLimit a then Delta (stg g a) else stg g a

theorem wrk_limit {l : O} (hl : IsSuccLimit l) : wrk g l = Delta (stg g l) := if_pos hl
theorem wrk_other {a : O} (ha : ¬ IsSuccLimit a) : wrk g a = stg g a := if_neg ha

theorem stg_push (c : Calibrates f g) (a : O) : stg g (a+1) = push (wrk g a) := by
  rw [stg_succ]
  by_cases h : IsSuccLimit a
  · rw [wrk_limit h,push_delta (stg_exp c a)]
  · rw [wrk_other h]

theorem stg_le_wrk (c : Calibrates f g) (a s : O) : stg g a s ≤ wrk g a s := by
  by_cases h : IsSuccLimit a
  · rw [wrk_limit h]
    change stg g a s ≤ Hier (stg g a) (ω^s) s
    have H := Hier_idx_mono (stg_exp c a) s (zero_le : 0 ≤ ω^s)
    rwa [Hier_zero] at H
  · rw [wrk_other h]

/-- Relativised `transfinite_calibration`. -/
theorem calibration_rel (c : Calibrates f g) (a : O) :
    Calibrates (lev f a) (wrk g a) ∧ (IsSuccLimit a → NextRange (lev f a) (stg g a)) := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    have h : ¬ IsSuccLimit (0 : O) := fun h => h.ne_bot rfl
    rw [wrk_other h,stg_zero,lev_zero]
    exact ⟨c,fun hl => (h hl).elim⟩
  | add_one a ih =>
    rw [wrk_other (not_limit_succ a),stg_push c,lev_succ]
    exact ⟨push_calibrates ih.1,fun hl => (not_limit_succ a hl).elim⟩
  | limit l hl ih =>
    have next : NextRange (lev f l) (stg g l) := by
      intro s
      refine ⟨⟨stg_exp c l s,(range_lev_limit c hl).2 ?_⟩,?_⟩
      · intro j hj
        have hn := (lev_properties c j).1
        haveI : Nonempty (Set.Iio l) := ⟨⟨j,hj⟩⟩
        apply le_antisymm _ hn.strictMono.le_apply
        rw [stg_limit hl,hn.map_iSup Ordinal.bddAbove_of_small]
        apply Ordinal.iSup_le
        intro i
        let k := max i.1 j
        have hk : k < l := max_lt i.2 hj
        have hnext := (push_value (ih k hk).1 s).1.2 0 (opow_pos _ omega0_pos)
        rw [veblenWith_zero,← stg_push c] at hnext
        have hfix := lev_fixed_down c hnext j (le_max_right _ _)
        have hle := (stg_normal c s).monotone
          ((le_max_left i.1 j).trans (lt_add_one k).le)
        exact (hn.monotone hle).trans (hfix.le.trans
          (Ordinal.le_iSup (fun i : Set.Iio l => stg g i.1 s) ⟨k+1,hl.add_one_lt hk⟩))
      · rintro z ⟨hz,hz'⟩
        have fix := (range_lev_limit c hl).1 hz'
        rw [stg_limit hl]
        apply Ordinal.iSup_le
        intro i
        have ci := (ih i.1 i.2).1
        have le := Hier_idx_mono ci.expansive s (zero_le : (0 : O) ≤ 1)
        rw [Hier_zero] at le
        exact (stg_le_wrk c _ _).trans (le.trans ((ci.nextFixed s).2 ⟨hz,fix _ i.2⟩))
    refine ⟨?_,fun _ => next⟩
    rw [wrk_limit hl]
    exact calibrate_next (lev_properties c l).1 (lev_properties c l).2
      (fun _ => lev_epsilon c) next

theorem stg_limit_least (c : Calibrates f g) {l : O} (hl : IsSuccLimit l) (s : O) :
    IsLeast {z : O | s < z ∧ ∀ j < l, lev f j z = z} (stg g l s) := by
  have h := (calibration_rel c l).2 hl s
  exact ⟨⟨h.1.1,(range_lev_limit c hl).1 h.1.2⟩,
    fun z hz => h.2 ⟨hz.1,(range_lev_limit c hl).2 hz.2⟩⟩

theorem stg_limit_zero (c : Calibrates f g) {l : O} (hl : IsSuccLimit l) :
    stg g l 0 = lev f l 0 := by
  apply ((calibration_rel c l).2 hl 0).unique
  refine ⟨⟨(lev_properties c l).2,⟨0,rfl⟩⟩,?_⟩
  rintro z ⟨_,⟨b,rfl⟩⟩
  exact (lev_properties c l).1.monotone zero_le

/-- The B₂ step over any calibrated pair: the next point above s fixed by every
base level below ω^ω^s. -/
theorem B2_next (c : Calibrates f g) (s : O) :
    IsLeast {z : O | s < z ∧ ∀ j < ω^ω^s, lev f j z = z} (B 2 g s) :=
  stg_limit_least c (isSuccLimit_opow_left isSuccLimit_omega0 (opow_pos _ omega0_pos).ne') s

theorem B2_zero (c : Calibrates f g) : B 2 g 0 = lev f ω 0 := by
  have h := stg_limit_zero c (g := g) isSuccLimit_omega0
  change it (B 1) (ω^ω^(0 : O)) g 0 = _
  rw [opow_zero,opow_one]
  exact h

def JointW (f : Op) (z : O) : Prop := 0 < z ∧ ∀ j < z, lev f j z = z

theorem B2_below (c : Calibrates f g) {s z : O} (hz : JointW f z) (hs : s < z) :
    B 2 g s < z := by
  have eps : ω^z = z := lev_epsilon c (hz.2 0 hz.1)
  have pw {y : O} (h : y < z) : ω^y < z := ((isNormal_opow one_lt_omega0).strictMono h).trans_eq eps
  let v := ω^ω^s
  have hv : IsSuccLimit v :=
    isSuccLimit_opow_left isSuccLimit_omega0 (opow_pos _ omega0_pos).ne'
  have fix := hz.2 v (pw (pw hs))
  have h1 : 1 < z := by simpa using pw hz.1
  have princ : IsPrincipal (· + ·) z := by rw [← eps]; exact isPrincipal_add_omega0_opow _
  have hn := (lev_properties c v).1
  have above : s < lev f v (s+1) := (lt_add_one s).trans_le hn.strictMono.le_apply
  have range := (range_lev_limit c hv).1 (show lev f v (s+1) ∈ Set.range (lev f v) from ⟨_,rfl⟩)
  exact ((B2_next c s).2 ⟨above,range⟩).trans_lt ((hn.strictMono (princ hs h1)).trans_eq fix)

/-- Relativised `jointAbove_least`: one Hier step over B₂ g is the next f-joint point. -/
theorem B2_hier_least (c : Calibrates f g) (s : O) :
    IsLeast {z : O | s < z ∧ JointW f z} (Hier (B 2 g) 1 s) := by
  let d := B 2 g
  let u := fun n : ℕ => d^[n] s
  have step (n : ℕ) : u (n+1) = d (u n) := Function.iterate_succ_apply' ..
  have exp : Exp d := fun x => (B2_next c x).1.1
  have mono : StrictMono u := strictMono_nat_of_lt_succ fun n => by rw [step]; exact exp _
  have sup : Hier d 1 s = ⨆ n, u n := Hier_one _ _
  have inc : s < Hier d 1 s := lt_Hier exp _ _
  refine ⟨⟨inc,zero_le.trans_lt inc,?_⟩,?_⟩
  · intro j hj
    rw [sup] at hj
    obtain ⟨k,hk⟩ := Ordinal.lt_iSup_iff.1 hj
    have hn := (lev_properties c j).1
    apply le_antisymm _ hn.strictMono.le_apply
    rw [sup,hn.map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro n
    let m := max n k
    have bound : j < ω^ω^(u m) :=
      ((hk.trans_le (mono.monotone (le_max_right n k))).trans_le (right_le_opow _ one_lt_omega0)).trans_le
        (right_le_opow _ one_lt_omega0)
    have fixed : lev f j (u (m+1)) = u (m+1) := by
      rw [step]; exact (B2_next c (u m)).1.2 j bound
    exact (hn.monotone (mono.monotone ((le_max_left n k).trans (Nat.le_succ m)))).trans
      (fixed.le.trans (Ordinal.le_iSup u (m+1)))
  · rintro z ⟨hs,hz⟩
    rw [sup]
    apply Ordinal.iSup_le
    intro n
    have bound : u n < z := by
      induction n with
      | zero => exact hs
      | succ n ih => rw [step]; exact B2_below c hz ih
    exact bound.le

/-- Recalibration: any normal f' with 0 < f' 0 whose fixed points are exactly the
f-joint points calibrates B₂ g. This is the inductive step of the level-d hierarchy. -/
theorem recalibrate (c : Calibrates f g) {f' : Op} (hn : IsNormal f') (hp : 0 < f' 0)
    (hfix : ∀ z, f' z = z ↔ JointW f z) : Calibrates f' (B 2 g) := by
  refine ⟨hn,hp,fun z hz => lev_epsilon c (((hfix z).1 hz).2 0 ((hfix z).1 hz).1),
    fun x => (B2_next c x).1.1,fun t => ?_⟩
  have H := B2_hier_least c t
  exact ⟨⟨H.1.1,(hfix _).2 H.1.2⟩,fun z hz => H.2 ⟨hz.1,(hfix _).1 hz.2⟩⟩

end LogicUnity.Lanes.OpusA4

#print axioms LogicUnity.Lanes.OpusA4.lev_base
#print axioms LogicUnity.Lanes.OpusA4.calibration_rel
#print axioms LogicUnity.Lanes.OpusA4.B2_next
#print axioms LogicUnity.Lanes.OpusA4.B2_zero
#print axioms LogicUnity.Lanes.OpusA4.B2_hier_least
#print axioms LogicUnity.Lanes.OpusA4.recalibrate
