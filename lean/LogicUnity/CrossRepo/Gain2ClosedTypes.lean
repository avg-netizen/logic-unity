import LogicUnity.CrossRepo.Gain2ExactClosed1

/-! The hierarchy of closed types, and gain 2 above all of them
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-CLOSED-TYPES-draft.md`).

**Closed types.** Over a calibrated enumerator `f`, `ClosedOver f w` says `ω^w = w` and
`D δ f w = w` for all `δ < w`. `nextType f` enumerates these points. `Fk 0 = F₀`
(A-R1007) and `Fk (k+1) = nextType (Fk k)`; `Fk 1` enumerates A-R1011's `Closed1`.

* `cal_F`: every `Fk k` is calibrated (`Calibrates (Fk k) (Delta (nxt (Fk k)))`, with
  `nxt f s` the least point of the range of `f` above `s`); in particular normal.
* `Fk_lt_succ`: `x < Fk (k+1) b → Fk k x < Fk (k+1) b`; `range_succ_subset`.
* `closedType_of_hier`: the supremum of the iterates of any expansive operator that
  dominates `x ↦ supE (ω^x) g x` (the least point above `x` fixed by the depths
  `D i f`, `i < ω^x`) is a point of the next closed type. This is A-R1011's
  `closed1_sup`, made general.

**Gain 2.** With `T = X 0` the single point-dependent copy head over
`k' = req 0 (unit nil nil) nil` (A-R1011), put `hs j = T^[j] kfop`.
* `step_le`: a copy head over `Delta` sees its operator only through `Delta h`
  (`lit_delta`), and `Delta h ≥ Hier h 1`. So if `Hier h 1` dominates the next-point
  function of `Fk j`, then `T h x ≥ supE (ω^x) (Delta (nxt (Fk j))) x` at every `x > 0`.
* `inv`: hence `nxt (Fk j) ≤ Hier (hs j) 1` for every `j`: each application of `T`
  lifts the operator by one closed type.
* `F_le_hs`: `Fk j 0 ≤ hs (j+1) 0`.
* `hs_le_y`: one more copy head (`X 1`, the term `d 1 = c13`) iterates `T` ω times
  on `kfop` at 0, so `hs j 0 ≤ y 1`.
* **`F_le_gain`**: `Fk k 0 ≤ gain 2` for every `k`;
  **`sup_F_lt_gain`**: `⨆ k, Fk k 0 < gain 2`. -/
namespace LogicUnity.CrossRepo.Gain2ClosedTypes

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer iter_zero iter_one iter_succ)
open LogicUnity.Lanes.AstraA5 (NextRange calibrate_next)
open LogicUnity.CrossRepo.DeepStem LogicUnity.CrossRepo.DeepRequestsValue
open LogicUnity.CrossRepo.DeepRequestsBound
open LogicUnity.CrossRepo DepthHierarchy DepthLimits DeepCalibration Gain2Calibration
open LogicUnity.CrossRepo.DeepForestPointer (OM lt_OM)
open LogicUnity.CrossRepo.Gain2ExactClosed1 (X X_zero X_succ X_raises δ δ_ge y y_le_gain
  y_strict omega_opow_limit)

private abbrev O := Ordinal.{0}

/-! ### The next closed type over a calibrated enumerator -/

/-- Points of the next closed type over `f`. -/
def ClosedOver (f : Op) (w : O) : Prop := (ω:O)^w = w ∧ ∀ i<w, D i f w = w

/-- The least point of the range of `f` above `s`. -/
noncomputable def nxt (f : Op) (s : O) : O := sInf {z : O | s<z ∧ z ∈ Set.range f}

theorem nextRange_nxt {f : Op} (hf : Order.IsNormal f) : NextRange f (nxt f) := by
  intro s
  have ne : {z : O | s<z ∧ z ∈ Set.range f}.Nonempty :=
    ⟨f (s+1),(lt_add_one s).trans_le hf.strictMono.le_apply,⟨_,rfl⟩⟩
  exact ⟨csInf_mem ne,fun z hz => csInf_le' hz⟩

theorem nxt_good {f : Op} (hf : Order.IsNormal f) : DeepRequestsBound.Good (nxt f) := by
  have N := nextRange_nxt hf
  exact ⟨fun s => (N s).1.1,fun s t st => (N s).2 ⟨st.trans_lt (N t).1.1,(N t).1.2⟩⟩

/-- Any calibrated enumerator is calibrated with the marker over its next-point function. -/
theorem cal_nxt {f g : Op} (c : Calibrates f g) : Calibrates f (Delta (nxt f)) :=
  calibrate_next c.normal c.positive c.epsilon (nextRange_nxt c.normal)

theorem hier_one_eq (h : Op) (s : O) : Hier h 1 s = ⨆ n : ℕ, h^[n] s := by
  have e := Hier_add_one h 0 s
  rwa [zero_add,Hier_zero] at e

/-- **Closure.** The iterates of an expansive operator dominating the depth-`ω^x` step
over a calibrated `f` climb to a point of the next closed type over `f`. -/
theorem closedType_of_hier {f g : Op} (c : Calibrates f g) {h : Op} (hh : Exp h)
    (step : ∀ x, 0<x → supE (ω^x) g x ≤ h x) (s : O) :
    s<Hier h 1 s ∧ ClosedOver f (Hier h 1 s) := by
  let w : ℕ → O := fun n => h^[n] s
  have wsucc : ∀ n, w (n+1) = h (w n) := fun n => Function.iterate_succ_apply' h n s
  have wmono : StrictMono w := strictMono_nat_of_lt_succ fun n => by rw [wsucc]; exact hh _
  have ze : Hier h 1 s = ⨆ n, w n := hier_one_eq h s
  have sz : s<Hier h 1 s := by
    rw [ze]
    exact (show w 0<w 1 from wmono Nat.zero_lt_one).trans_le (Ordinal.le_iSup w 1)
  have fix : ∀ i<Hier h 1 s,D i f (Hier h 1 s) = Hier h 1 s := by
    intro i hi
    have nf := ((good_depth i).cal c).normal
    rw [ze] at hi ⊢
    obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.1 hi
    apply le_antisymm _ nf.strictMono.le_apply
    rw [nf.map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro m
    have wk : 0<w (max n m+1) := zero_le.trans_lt (wmono (Nat.succ_pos _))
    have lim := omega_opow_limit wk
    have ik : i<ω^(w (max n m+1)) :=
      (hn.trans_le (wmono.monotone (by omega))).trans_le (right_le_opow _ one_lt_omega0)
    calc D i f (w m) ≤ D i f (supE (ω^(w (max n m+1))) g (w (max n m+1))) :=
          nf.monotone ((wmono.monotone (show m ≤ max n m+1 by omega)).trans
            (lt_supE c lim _).le)
      _ = supE (ω^(w (max n m+1))) g (w (max n m+1)) := supE_fixed c lim _ ik
      _ ≤ h (w (max n m+1)) := step _ wk
      _ = w (max n m+1+1) := (wsucc _).symm
      _ ≤ ⨆ n, w n := Ordinal.le_iSup w _
  have pos : 0<Hier h 1 s := zero_le.trans_lt sz
  exact ⟨sz,((good_depth 0).cal c).epsilon _ (fix 0 pos),fix⟩

theorem supE_le_supE {l l' : O} (ll : l ≤ l') (g : Op) (s : O) : supE l g s ≤ supE l' g s := by
  apply Ordinal.iSup_le
  intro j
  exact E_le_supE (lt_of_lt_of_le j.2 ll) g s

theorem closedOver_sSup {f g : Op} (c : Calibrates f g) :
    ∀ t ⊆ {w | ClosedOver f w},t.Nonempty → BddAbove t → sSup t ∈ {w | ClosedOver f w} := by
  intro t ht ne bdd
  obtain ⟨z0,z0t⟩ := ne
  have pos : 0<sSup t := (Proofs.N61.epsilon_pos (ht z0t).1).trans_le (le_csSup bdd z0t)
  refine ⟨fixed_sSup (isNormal_opow one_lt_omega0) ⟨z0,z0t⟩ bdd pos
    (fun z zt _ => (ht zt).1),fun i hi => ?_⟩
  exact fixed_sSup ((good_depth i).cal c).normal ⟨z0,z0t⟩ bdd hi
    (fun z zt dz => (ht zt).2 i dz)

theorem closedOver_unbounded {f g : Op} (c : Calibrates f g) :
    ¬ BddAbove {w | ClosedOver f w} := by
  rintro ⟨b,hb⟩
  let h : Op := fun x => supE (ω^(x+1)) g x
  have hh : Exp h := fun x => lt_supE c (omega_opow_limit (zero_le.trans_lt (lt_add_one x))) x
  have step : ∀ x, 0<x → supE (ω^x) g x ≤ h x := fun x _ =>
    supE_le_supE (opow_le_opow_right omega0_pos le_self_add) g x
  obtain ⟨sz,cl⟩ := closedType_of_hier c hh step b
  exact (hb cl).not_gt sz

/-- The enumerator of the next closed type over `f`. -/
noncomputable def nextType (f : Op) : Op := enumOrd {w | ClosedOver f w}

theorem nextType_normal {f g : Op} (c : Calibrates f g) : Order.IsNormal (nextType f) :=
  isNormal_enumOrd (closedOver_sSup c) (closedOver_unbounded c)

theorem mem_range_nextType {f g : Op} (c : Calibrates f g) (w : O) :
    w ∈ Set.range (nextType f) ↔ ClosedOver f w := by
  unfold nextType; rw [range_enumOrd (closedOver_unbounded c)]; rfl

theorem nextType_cal {f g : Op} (c : Calibrates f g) :
    Calibrates (nextType f) (Delta (nxt (nextType f))) := by
  have hn := nextType_normal c
  refine calibrate_next hn ?_ ?_ (nextRange_nxt hn)
  · exact Proofs.N61.epsilon_pos ((mem_range_nextType c _).1 ⟨0,rfl⟩).1
  · intro θ hθ; exact ((mem_range_nextType c θ).1 ⟨θ,hθ⟩).1

/-- Every point of the next type is fixed by `f`. -/
theorem nextType_fixed {f g : Op} (c : Calibrates f g) (b : O) :
    f (nextType f b) = nextType f b := by
  have h := (mem_range_nextType c _).1 ⟨b,rfl⟩
  exact (good_depth 0).down c _ (h.2 0 (Proofs.N61.epsilon_pos h.1))

theorem lt_nextType {f g : Op} (c : Calibrates f g) (b : O) {x : O}
    (hx : x<nextType f b) : f x<nextType f b :=
  (c.normal.strictMono hx).trans_eq (nextType_fixed c b)

/-! ### The hierarchy `F_k` -/

/-- The closed types: `Fk 0 = F₀`, `Fk (k+1)` enumerates the next closed type. -/
noncomputable def Fk : ℕ → Op
  | 0 => F0
  | k+1 => nextType (Fk k)

theorem cal_F : ∀ k, Calibrates (Fk k) (Delta (nxt (Fk k)))
  | 0 => cal_nxt calibrates_F0
  | k+1 => nextType_cal (cal_F k)

theorem Fk_normal (k : ℕ) : Order.IsNormal (Fk k) := (cal_F k).normal

theorem range_Fk_succ (k : ℕ) (w : O) : w ∈ Set.range (Fk (k+1)) ↔ ClosedOver (Fk k) w :=
  mem_range_nextType (cal_F k) w

/-- `Fk 1` enumerates A-R1011's `Closed1`. -/
theorem range_Fk_one (w : O) : w ∈ Set.range (Fk 1) ↔ Closed1 w := range_Fk_succ 0 w

theorem Fk_succ_fixed (k : ℕ) (b : O) : Fk k (Fk (k+1) b) = Fk (k+1) b :=
  nextType_fixed (cal_F k) b

/-- **`F_(k+1)(b) > F_k(x)` for every `x < F_(k+1)(b)`.** -/
theorem Fk_lt_succ (k : ℕ) (b : O) {x : O} (hx : x<Fk (k+1) b) : Fk k x<Fk (k+1) b :=
  lt_nextType (cal_F k) b hx

theorem range_succ_subset (k : ℕ) : Set.range (Fk (k+1)) ⊆ Set.range (Fk k) := by
  rintro _ ⟨b,rfl⟩
  exact ⟨_,Fk_succ_fixed k b⟩

theorem Fk_zero_lt_succ (k : ℕ) : Fk k 0<Fk (k+1) 0 :=
  Fk_lt_succ k 0 (cal_F (k+1)).positive

theorem Fk_zero_strictMono : StrictMono (fun k => Fk k 0) :=
  strictMono_nat_of_lt_succ Fk_zero_lt_succ

/-! ### Each point-dependent copy head lifts the operator by one closed type -/

/-- The operators `T^j kfop`, `T = X 0` the single point-dependent head over `k'`. -/
noncomputable def hs (j : ℕ) : Op := (X 0)^[j] kfop

theorem hs_succ (j : ℕ) : hs (j+1) = X 0 (hs j) := by
  simp only [hs,Function.iterate_succ_apply']

/-- **The step.** If `Hier h 1` dominates the next-point function of a calibrated `f`,
the head over `h` dominates the depth-`ω^x` step over `f` at every `x > 0`. -/
theorem step_le {f : Op} (c : Calibrates f (Delta (nxt f))) {h : Op} (hh : Exp h)
    (hN : ∀ s, nxt f s ≤ Hier h 1 s) {x : O} (hx : 0<x) :
    supE (ω^x) (Delta (nxt f)) x ≤ X 0 h x := by
  have N := nxt_good c.normal
  have lim := omega_opow_limit hx
  have one : (1:O) ≤ ω^x := (Ordinal.one_lt_of_isSuccLimit lim).le
  have hD : Exp (Delta h) := fun t => lt_Hier hh _ t
  have e1 : supE (ω^x) (Delta (nxt f)) x = deepStem x Delta 0 (nxt f) x := by
    have e := deepStem_lit x 0 N.1
    rw [lit_zero,zero_add] at e
    rw [e,← lit_delta (ω^x) one (nxt f) N.1,(lit_E (ω^x) c).2 lim]
  have e2 : deepStem x Delta 0 (Delta h) x = deepStem x Delta 0 h x := by
    have e := deepStem_lit x 0 hD
    have e' := deepStem_lit x 0 hh
    rw [lit_zero,zero_add] at e e'
    rw [e,e',lit_delta (ω^x) one h hh]
  have le : LeFrom 0 (nxt f) (Delta h) := fun s _ =>
    (hN s).trans (Hier_idx_mono hh s (Order.one_le_iff_pos.2 (opow_pos s omega0_pos)))
  rw [e1,X_zero]
  calc deepStem x Delta 0 (nxt f) x ≤ deepStem x Delta 0 (Delta h) x :=
        deepStem_le le_rfl Delta_good (raises_B 0) (raises_B 0) (Delta_le 0) le_rfl
          (nxt f) (Delta h) N hD le x zero_le
    _ = deepStem x Delta 0 h x := e2
    _ ≤ deepStem (δ x) Delta 0 h x := stem_mono (raises_B 0) 0 hh x (δ x) (δ_ge x)

/-- **Invariant.** `Hier (T^j kfop) 1` dominates the next-point function of `F_j`. -/
theorem inv : ∀ j, Exp (hs j) ∧ ∀ s, nxt (Fk j) s ≤ Hier (hs j) 1 s
  | 0 => by
    refine ⟨kfop_good.1,fun s => ?_⟩
    have h := (nextRange_F0 s).1
    rw [← kfop_eq] at h
    exact csInf_le' h
  | j+1 => by
    obtain ⟨hh,hN⟩ := inv j
    have hh' : Exp (hs (j+1)) := by
      intro x; rw [hs_succ]; exact (hh x).trans (X_raises 0 _ hh x)
    refine ⟨hh',fun s => ?_⟩
    have c := cal_F j
    have step : ∀ x, 0<x → supE (ω^x) (Delta (nxt (Fk j))) x ≤ hs (j+1) x := by
      intro x hx; rw [hs_succ]; exact step_le c hh hN hx
    obtain ⟨sz,cl⟩ := closedType_of_hier c hh' step s
    exact csInf_le' ⟨sz,(range_Fk_succ j _).2 cl⟩

theorem F_le_hs (j : ℕ) : Fk j 0 ≤ hs (j+1) 0 := by
  obtain ⟨hh,hN⟩ := inv j
  have c := cal_F j
  have a : Fk j 0 ≤ nxt (Fk j) 0 := by
    obtain ⟨b,hb⟩ := (nextRange_nxt c.normal 0).1.2
    rw [← hb]; exact c.normal.monotone zero_le
  have b : Hier (hs j) 1 0 = Delta (hs j) 0 := by
    change _ = Hier (hs j) ((ω:O)^(0:O)) 0; rw [opow_zero]
  have d : Delta (hs j) 0 ≤ X 0 (hs j) 0 := by
    rw [X_zero]
    calc Delta (hs j) 0 = it Delta 1 (hs j) 0 := by rw [iter_one]
      _ ≤ it Delta ((ω:O)^((0:O)+ω^(0:O))) (hs j) 0 :=
          (it_strict (raises_B 0) hh 0).monotone (Order.one_le_iff_pos.2 (opow_pos _ omega0_pos))
      _ = deepStem 0 Delta 0 (hs j) 0 := by rw [deepStem_zero]; rfl
      _ ≤ deepStem (δ 0) Delta 0 (hs j) 0 := stem_mono (raises_B 0) 0 hh 0 (δ 0) zero_le
  rw [hs_succ]
  exact a.trans ((hN 0).trans (b.le.trans d))

theorem it_nat (T : Transformer) (g : Op) : ∀ n : ℕ, it T (n : O) g = T^[n] g
  | 0 => by rw [Nat.cast_zero,iter_zero]; rfl
  | n+1 => by rw [Nat.cast_succ,iter_succ,it_nat T g n,Function.iterate_succ_apply']

/-- **One copy head over the head iterates it ω times.** -/
theorem hs_le_y (j : ℕ) : hs j 0 ≤ y 1 := by
  have r := X_raises 0
  have e : y 1 = deepStem (δ 0) (X 0) 0 kfop 0 := X_succ 0 kfop 0
  have jw : (j : O) ≤ (ω:O)^((0:O)+ω^(0:O)) := by
    rw [opow_zero,zero_add,opow_one]; exact (natCast_lt_omega0 j).le
  rw [e]
  calc hs j 0 = it (X 0) (j : O) kfop 0 := by rw [it_nat]; rfl
    _ ≤ it (X 0) ((ω:O)^((0:O)+ω^(0:O))) kfop 0 := (it_strict r kfop_good.1 0).monotone jw
    _ = deepStem 0 (X 0) 0 kfop 0 := by rw [deepStem_zero]; rfl
    _ ≤ deepStem (δ 0) (X 0) 0 kfop 0 := stem_mono r 0 kfop_good.1 0 (δ 0) zero_le

theorem F_le_y_one (k : ℕ) : Fk k 0 ≤ y 1 := (F_le_hs k).trans (hs_le_y (k+1))

/-- **Gain 2 reaches every closed type: `F_k(0) ≤ gain 2` for all `k`.** -/
theorem F_le_gain (k : ℕ) : Fk k 0 ≤ BOCutSeries.gain 2 := (F_le_y_one k).trans (y_le_gain 1)

theorem sup_F_le_y_one : (⨆ k : ℕ, Fk k 0) ≤ y 1 := Ordinal.iSup_le F_le_y_one

/-- **The supremum of the closed types is strictly below gain 2.** -/
theorem sup_F_lt_gain : (⨆ k : ℕ, Fk k 0) < BOCutSeries.gain 2 :=
  sup_F_le_y_one.trans_lt ((y_strict (Nat.lt_succ_self 1)).trans_le (y_le_gain 2))

/-- The witness is the second child `d 1` of the copy leaf, i.e. A-R1008's `c13`. -/
theorem d_one_eq : Gain2ExactClosed1.d 1 = Gain2CalibrationChain.c13 := rfl

theorem sup_F_le_ev_c13 :
    (⨆ k : ℕ, Fk k 0) ≤ (ev Gain2CalibrationChain.c13 []).val 0 := by
  rw [← d_one_eq,Gain2ExactClosed1.d_val]
  exact sup_F_le_y_one.trans ((right_le_opow _ one_lt_omega0).trans
    ((isNormal_opow one_lt_omega0).monotone (right_le_opow _ one_lt_omega0)))

end LogicUnity.CrossRepo.Gain2ClosedTypes

#print axioms LogicUnity.CrossRepo.Gain2ClosedTypes.closedType_of_hier
#print axioms LogicUnity.CrossRepo.Gain2ClosedTypes.cal_F
#print axioms LogicUnity.CrossRepo.Gain2ClosedTypes.range_Fk_one
#print axioms LogicUnity.CrossRepo.Gain2ClosedTypes.Fk_lt_succ
#print axioms LogicUnity.CrossRepo.Gain2ClosedTypes.Fk_zero_strictMono
#print axioms LogicUnity.CrossRepo.Gain2ClosedTypes.step_le
#print axioms LogicUnity.CrossRepo.Gain2ClosedTypes.inv
#print axioms LogicUnity.CrossRepo.Gain2ClosedTypes.F_le_gain
#print axioms LogicUnity.CrossRepo.Gain2ClosedTypes.sup_F_lt_gain
#print axioms LogicUnity.CrossRepo.Gain2ClosedTypes.sup_F_le_ev_c13
