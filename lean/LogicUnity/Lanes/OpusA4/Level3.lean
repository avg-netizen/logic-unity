import LogicUnity.Lanes.OpusA4.Chain

/-! Calibration of B₃ over any calibrated pair: the transfinite B₂-iteration.

`LEV f a`: LEV f 0 = f, LEV f (a+1) = jcal (LEV f a), limits = common fixed points.
For `Calibrates f g`, the stages `it (B 2) a g` (with `Delta` at limit stages) are
calibrated by `LEV f a` (`calibration3`), so
  B 3 g s = least z > s fixed by every LEV f j, j < ω^ω^s      (`B3_next`),
  B 3 g 0 = LEV f ω 0                                          (`B3_zero`),
the exact analogue of `B2_next`/`B2_zero` with `diagonal` replaced by `jcal`. -/
namespace LogicUnity.Lanes.OpusA4

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.AstraA5

/-- B₂ ignores a preceding transfer marker (analogue of `push_delta`). -/
theorem B2_delta {g : Op} (hg : Exp g) : B 2 (Delta g) = B 2 g := by
  have hd : Exp (Delta g) := fun s => lt_Hier hg _ _
  funext s
  change it (B 1) (ω^ω^s) (Delta g) s = it (B 1) (ω^ω^s) g s
  have hl : IsSuccLimit (ω^ω^s) :=
    isSuccLimit_opow_left isSuccLimit_omega0 (opow_pos _ omega0_pos).ne'
  have e : 1 + ω^ω^s = ω^ω^s := one_add_of_omega0_le (omega0_le_of_isSuccLimit hl)
  have k {h : Op} (hh : Exp h) : it (B 1) (ω^ω^s) h = it (B 1) (ω^ω^s) (B 1 h) := by
    rw [← iter_one (B 1) h,iter_add (raises_B 1) hh,e]
  rw [k hd,k hg,one_eq,push_delta hg]

noncomputable def LEV (f : Op) (a : O) : Op :=
  Ordinal.limitRecOn a f (fun _ F => jcal F)
    (fun l _ ih => derivFamily fun j : Set.Iio l => ih j.1 j.2)

section
variable (f : Op)
theorem LEV_zero : LEV f 0 = f := by unfold LEV; rw [limitRecOn_zero]
theorem LEV_succ (a : O) : LEV f (a+1) = jcal (LEV f a) := by
  unfold LEV; rw [limitRecOn_add_one]
theorem LEV_limit {l : O} (hl : IsSuccLimit l) :
    LEV f l = derivFamily (fun j : Set.Iio l => LEV f j.1) := by
  unfold LEV; rw [limitRecOn_limit _ _ _ _ hl]
end

theorem LEV_nat (n : ℕ) : LEV (scale 0) n = fam n := by
  induction n with
  | zero => exact LEV_zero _
  | succ n ih => rw [Nat.cast_succ,LEV_succ,ih]; rfl

variable {f g : Op}

noncomputable def stg3 (g : Op) (a : O) : Op := it (B 2) a g

theorem stg3_exp (c : Calibrates f g) (a : O) : Exp (stg3 g a) :=
  it_exp (raises_B 2) c.expansive a
theorem stg3_normal (c : Calibrates f g) (s : O) : IsNormal (fun a => stg3 g a s) :=
  iter_normal (raises_B 2) c.expansive s
theorem stg3_zero : stg3 g 0 = g := iter_zero ..
theorem stg3_succ (a : O) : stg3 g (a+1) = B 2 (stg3 g a) := iter_succ ..
theorem stg3_limit {l : O} (hl : IsSuccLimit l) (s : O) :
    stg3 g l s = ⨆ j : Set.Iio l, stg3 g j.1 s := iter_limit _ _ hl s

open scoped Classical in
noncomputable def wrk3 (g : Op) (a : O) : Op :=
  if IsSuccLimit a then Delta (stg3 g a) else stg3 g a

theorem wrk3_limit {l : O} (hl : IsSuccLimit l) : wrk3 g l = Delta (stg3 g l) := if_pos hl
theorem wrk3_other {a : O} (ha : ¬ IsSuccLimit a) : wrk3 g a = stg3 g a := if_neg ha

theorem stg3_succ_wrk (c : Calibrates f g) (a : O) : stg3 g (a+1) = B 2 (wrk3 g a) := by
  rw [stg3_succ]
  by_cases h : IsSuccLimit a
  · rw [wrk3_limit h,B2_delta (stg3_exp c a)]
  · rw [wrk3_other h]

theorem stg3_le_wrk3 (c : Calibrates f g) (a s : O) : stg3 g a s ≤ wrk3 g a s := by
  by_cases h : IsSuccLimit a
  · rw [wrk3_limit h]
    change stg3 g a s ≤ Hier (stg3 g a) (ω^s) s
    have H := Hier_idx_mono (stg3_exp c a) s (zero_le : 0 ≤ ω^s)
    rwa [Hier_zero] at H
  · rw [wrk3_other h]

theorem calibration3 (c : Calibrates f g) (a : O) :
    Calibrates (LEV f a) (wrk3 g a) ∧ (IsSuccLimit a → NextRange (LEV f a) (stg3 g a)) ∧
    (∀ z, LEV f a z = z → ∀ j ≤ a, LEV f j z = z) := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    have h : ¬ IsSuccLimit (0 : O) := fun h => h.ne_bot rfl
    rw [wrk3_other h,stg3_zero,LEV_zero]
    refine ⟨c,fun hl => (h hl).elim,fun z hz j hj => ?_⟩
    rw [le_zero_iff.1 hj,LEV_zero]; exact hz
  | add_one a ih =>
    obtain ⟨ca,_,down⟩ := ih
    rw [wrk3_other (not_limit_succ a),stg3_succ_wrk c,LEV_succ]
    refine ⟨recalibrate ca (jcal_normal ca) (jcal_pos ca) (jcal_fixed_iff ca),
      fun hl => (not_limit_succ a hl).elim,?_⟩
    intro z hz j hj
    rcases hj.lt_or_eq with hlt | rfl
    · have hw := (jcal_fixed_iff ca z).1 hz
      have h0 : LEV f a z = z := by have := hw.2 0 hw.1; rwa [lev_zero] at this
      exact down z h0 j (Order.lt_add_one_iff.1 hlt)
    · rw [LEV_succ]; exact hz
  | limit l hl ih =>
    have hnorm : ∀ j : Set.Iio l, IsNormal (LEV f j.1) := fun j => (ih j.1 j.2).1.normal
    have range : ∀ z, z ∈ Set.range (LEV f l) ↔ ∀ j < l, LEV f j z = z := by
      intro z; rw [LEV_limit _ hl,mem_range_derivFamily hnorm]; exact Subtype.forall
    have down : ∀ z, LEV f l z = z → ∀ j ≤ l, LEV f j z = z := by
      intro z hz j hj
      rcases hj.lt_or_eq with h | rfl
      · exact (range z).1 ⟨z,hz⟩ j h
      · exact hz
    have normal : IsNormal (LEV f l) := by rw [LEV_limit _ hl]; exact isNormal_derivFamily _
    have pos : 0 < LEV f l 0 := by
      apply pos_iff_ne_zero.2; intro e
      have fix := (range 0).1 ⟨0,e⟩ 0 (pos_iff_ne_zero.2 hl.ne_bot)
      rw [LEV_zero] at fix
      exact c.positive.ne' fix
    have eps : ∀ z, LEV f l z = z → ω^z = z := by
      intro z hz
      have := down z hz 0 zero_le
      rw [LEV_zero] at this
      exact c.epsilon _ this
    have next : NextRange (LEV f l) (stg3 g l) := by
      intro s
      refine ⟨⟨stg3_exp c l s,(range _).2 ?_⟩,?_⟩
      · intro j hj
        have hn : IsNormal (LEV f j) := (ih j hj).1.normal
        haveI : Nonempty (Set.Iio l) := ⟨⟨j,hj⟩⟩
        apply le_antisymm _ hn.strictMono.le_apply
        rw [stg3_limit hl,hn.map_iSup Ordinal.bddAbove_of_small]
        apply Ordinal.iSup_le
        intro i
        let k := max i.1 j
        have hk : k < l := max_lt i.2 hj
        obtain ⟨ck,_,downk⟩ := ih k hk
        have hnext : LEV f k (stg3 g (k+1) s) = stg3 g (k+1) s := by
          rw [stg3_succ_wrk c]
          have := (B2_next ck s).1.2 0 (opow_pos _ omega0_pos)
          rwa [lev_zero] at this
        have hfix := downk _ hnext j (le_max_right _ _)
        have hle := (stg3_normal c s).monotone ((le_max_left i.1 j).trans (lt_add_one k).le)
        exact (hn.monotone hle).trans (hfix.le.trans
          (Ordinal.le_iSup (fun i : Set.Iio l => stg3 g i.1 s) ⟨k+1,hl.add_one_lt hk⟩))
      · rintro z ⟨hz,hz'⟩
        have fix := (range z).1 hz'
        rw [stg3_limit hl]
        apply Ordinal.iSup_le
        intro i
        have ci := (ih i.1 i.2).1
        have le := Hier_idx_mono ci.expansive s (zero_le : (0 : O) ≤ 1)
        rw [Hier_zero] at le
        exact (stg3_le_wrk3 c _ _).trans (le.trans ((ci.nextFixed s).2 ⟨hz,fix _ i.2⟩))
    refine ⟨?_,fun _ => next,down⟩
    rw [wrk3_limit hl]
    exact calibrate_next normal pos eps next

theorem range_LEV_limit (c : Calibrates f g) {l z : O} (hl : IsSuccLimit l) :
    z ∈ Set.range (LEV f l) ↔ ∀ j < l, LEV f j z = z := by
  rw [LEV_limit _ hl,mem_range_derivFamily (fun j : Set.Iio l => (calibration3 c j.1).1.normal)]
  exact Subtype.forall

/-- The B₃ step over any calibrated pair. -/
theorem B3_next (c : Calibrates f g) (s : O) :
    IsLeast {z : O | s < z ∧ ∀ j < ω^ω^s, LEV f j z = z} (B 3 g s) := by
  have hl : IsSuccLimit (ω^ω^s) :=
    isSuccLimit_opow_left isSuccLimit_omega0 (opow_pos _ omega0_pos).ne'
  have h := (calibration3 c (ω^ω^s)).2.1 hl s
  exact ⟨⟨h.1.1,(range_LEV_limit c hl).1 h.1.2⟩,
    fun z hz => h.2 ⟨hz.1,(range_LEV_limit c hl).2 hz.2⟩⟩

theorem B3_zero (c : Calibrates f g) : B 3 g 0 = LEV f ω 0 := by
  have h := (calibration3 c ω).2.1 isSuccLimit_omega0 0
  change it (B 2) (ω^ω^(0 : O)) g 0 = _
  rw [opow_zero,opow_one]
  apply h.unique
  refine ⟨⟨(calibration3 c ω).1.positive,⟨0,rfl⟩⟩,?_⟩
  rintro z ⟨_,⟨b,rfl⟩⟩
  exact (calibration3 c ω).1.normal.monotone zero_le

/-- Consistency with Recalib: P₃ = LEV (ω^·) ω 0, the ω-th level of the jcal-hierarchy. -/
theorem P3_eq_LEV : B 3 (action 0) 0 = LEV (scale 0) ω 0 := B3_zero (calibrates 0)

end LogicUnity.Lanes.OpusA4

#print axioms LogicUnity.Lanes.OpusA4.B2_delta
#print axioms LogicUnity.Lanes.OpusA4.LEV_nat
#print axioms LogicUnity.Lanes.OpusA4.calibration3
#print axioms LogicUnity.Lanes.OpusA4.B3_next
#print axioms LogicUnity.Lanes.OpusA4.B3_zero
#print axioms LogicUnity.Lanes.OpusA4.P3_eq_LEV
