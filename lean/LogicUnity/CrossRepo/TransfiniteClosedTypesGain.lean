import LogicUnity.CrossRepo.TransfiniteClosedTypes

/-! **Gain 2 above transfinite closed types**
(draft `tracks/A-reflection-algebra/notes/drafts/I1-TRANSFINITE-CLOSED-TYPES-draft.md`).

`Ty h α` (the operator `h` *has type `α`*): the iterates of `h` from any `s` climb to a
point of type `α` above `s`, i.e. `nxt (TF α) ≤ Hier h 1`.

General laws:
* `closedOver_tail`: `closedType_of_hier` needs the depth step only above a threshold
  passed by the iterates.
* `Ty_of_steps`: an operator dominating the depth steps of every type below `α ≠ 0` has
  type `α`.
* `Ty_iter`: if a raising transformer `U ≥ X 0` lifts type `L γ` to `L (γ+1)` (`L` normal),
  its transfinite iterates lift `L γ₀` to `L (γ₀+β)`.
* `diag`: a transformer `V` with `V h x ≥ it U (β+1) h' x` for `β < x` (a point-dependent
  iteration count) drives `Hier (V h) 1 s` to a fixed point of `f0 ∘ L`.

The levels: `Lv 0 = id`, `Lv (n+1) = deriv (f0 ∘ Lv n)`. So `Lv 1` enumerates the fixed
points of `α ↦ F_α(0)` and `Lv (n+1)` (n ≥ 1) the fixed points of `Lv n`.

* `level`: the `n`-th copy-head chain `X n` lifts type `Lv n γ` to `Lv n (γ+1)` and
  lifts type `0` to `Lv n 0`.
* **`Lv_lt_gain`**: `F_(Lv n 0)(0) < gain 2` for every `n`, witnessed by `y (n+1)`, the value
  of the Step0-descendant `d (n+1)` of `block` (A-R1011's chain children of `c12`).
* **`TF_lt_gain`**: `F_α(0) < gain 2` for every `α < sup_n Lv n 0`. -/
namespace LogicUnity.CrossRepo.TransfiniteClosedTypesGain

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer iter_zero iter_one iter_succ iter_add)
open LogicUnity.Lanes.AstraA5 (NextRange)
open LogicUnity.CrossRepo.DeepStem LogicUnity.CrossRepo.DeepRequestsBound
open LogicUnity.CrossRepo DepthHierarchy DepthLimits DeepCalibration Gain2Calibration
open LogicUnity.CrossRepo.Gain2ClosedTypes LogicUnity.CrossRepo.TransfiniteClosedTypes
open LogicUnity.CrossRepo.Gain2ExactClosed1 (X X_zero X_succ X_raises X_ge X_exp δ y
  y_strict y_le_gain omega_opow_limit)

private abbrev O := Ordinal.{0}

/-! ### Operators of a given type -/

/-- `h` has type `α`: its iterates from `s` reach a point of type `α` above `s`. -/
def Ty (h : Op) (α : O) : Prop := ∀ s, nxt (TF α) s ≤ Hier h 1 s

theorem nxt_anti {β α : O} (h : β ≤ α) (s : O) : nxt (TF β) s ≤ nxt (TF α) s := by
  have N := (nextRange_nxt (TF_normal α) s).1
  exact csInf_le' ⟨N.1,range_TF_anti h N.2⟩

theorem Ty_anti {h : Op} {β α : O} (hT : Ty h α) (hβ : β ≤ α) : Ty h β :=
  fun s => (nxt_anti hβ s).trans (hT s)

theorem lt_hier {h : Op} (hh : Exp h) (s : O) : s<Hier h 1 s := by
  rw [hier_one_eq]
  exact (hh s).trans_le (Ordinal.le_iSup (fun n : ℕ => h^[n] s) 1)

/-- The depth step of every type up to the type of `h` is dominated by the head over `h`. -/
theorem step_of_Ty {h : Op} (hh : Exp h) {α ξ : O} (hT : Ty h α) (hξ : ξ ≤ α) {x : O}
    (hx : 0<x) : supE (ω^x) (Delta (nxt (TF ξ))) x ≤ X 0 h x :=
  step_le (TF_cal ξ) hh (fun s => (nxt_anti hξ s).trans (hT s)) hx

/-- **Closure from a tail.** The step is needed only above a threshold `x0` that the iterates
pass. -/
theorem closedOver_tail {f g : Op} (c : Calibrates f g) {h : Op} (hh : Exp h) {x0 s : O}
    (step : ∀ x, x0<x → supE (ω^x) g x ≤ h x) (hx0 : x0<Hier h 1 s) :
    ClosedOver f (Hier h 1 s) := by
  let w : ℕ → O := fun n => h^[n] s
  have wsucc : ∀ n, w (n+1) = h (w n) := fun n => Function.iterate_succ_apply' h n s
  have wmono : StrictMono w := strictMono_nat_of_lt_succ fun n => by rw [wsucc]; exact hh _
  have ze : Hier h 1 s = ⨆ n, w n := hier_one_eq h s
  rw [ze] at hx0 ⊢
  obtain ⟨N,hN⟩ := Ordinal.lt_iSup_iff.1 hx0
  have fix : ∀ i<⨆ n, w n,D i f (⨆ n, w n) = ⨆ n, w n := by
    intro i hi
    have nf := ((good_depth i).cal c).normal
    obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.1 hi
    apply le_antisymm _ nf.strictMono.le_apply
    rw [nf.map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro m
    set k := max (max n m) N
    have xk : x0<w (k+1) := hN.trans (wmono (show N<k+1 by omega))
    have wk : 0<w (k+1) := zero_le.trans_lt xk
    have lim := omega_opow_limit wk
    have ik : i<ω^(w (k+1)) :=
      (hn.trans_le (wmono.monotone (by omega))).trans_le (right_le_opow _ one_lt_omega0)
    calc D i f (w m) ≤ D i f (supE (ω^(w (k+1))) g (w (k+1))) :=
          nf.monotone ((wmono.monotone (show m ≤ k+1 by omega)).trans (lt_supE c lim _).le)
      _ = supE (ω^(w (k+1))) g (w (k+1)) := supE_fixed c lim _ ik
      _ ≤ h (w (k+1)) := step _ xk
      _ = w (k+1+1) := (wsucc _).symm
      _ ≤ ⨆ n, w n := Ordinal.le_iSup w _
  have pos : 0<⨆ n, w n := zero_le.trans_lt hx0
  exact ⟨((good_depth 0).cal c).epsilon _ (fix 0 pos),fix⟩

/-- **Steps give a type.** -/
theorem Ty_of_steps {h : Op} (hh : Exp h) {α : O} (hα : α ≠ 0)
    (st : ∀ ξ<α, ∀ x, 0<x → supE (ω^x) (Delta (nxt (TF ξ))) x ≤ h x) : Ty h α := by
  intro s
  refine csInf_le' ⟨lt_hier hh s,(range_TF hα _).2 fun ξ hξ => ?_⟩
  exact closedOver_tail (TF_cal ξ) hh (x0:=0) (fun x hx => st ξ hξ x hx)
    (zero_le.trans_lt (lt_hier hh s))

theorem Ty_kfop : Ty kfop 0 := fun s => by
  rw [TF_zero]; exact (inv 0).2 s

theorem X_exp' (n : ℕ) {h : Op} (hh : Exp h) : Exp (X n h) :=
  fun x => (hh x).trans (X_raises n h hh x)

/-- **One head lifts one type**, now for every ordinal type. -/
theorem Ty_X0 {h : Op} (hh : Exp h) {α : O} (hT : Ty h α) : Ty (X 0 h) (α+1) :=
  Ty_of_steps (X_exp' 0 hh) (by simp) fun _ hξ _ hx =>
    step_of_Ty hh hT (Order.lt_add_one_iff.1 hξ) hx

/-! ### Iterating a type-lifting transformer -/

theorem f0_lt_of_closed {μ w : O} (h : ClosedOver (TF μ) w) : f0 μ<w := by
  obtain ⟨b,hb⟩ := (range_TF_succ μ w).2 h
  exact (f0_strictMono (lt_add_one μ)).trans_le ((TF_zero_le _ b).trans_eq hb)


section Lift
variable {U : Transformer} (hU : Raises U) (dom : ∀ h, Exp h → ∀ x, X 0 h x ≤ U h x)
  {L : O → O} (hL : Order.IsNormal L)
  (S : ∀ h γ, Exp h → Ty h (L γ) → Ty (U h) (L (γ+1)))
include hU dom hL S

/-- **Iterates lift types along `L`.** -/
theorem Ty_iter {h : Op} (hh : Exp h) {γ0 : O} (h0 : Ty h (L γ0)) :
    ∀ β, Ty (it U β h) (L (γ0+β)) := by
  intro β
  induction β using Ordinal.limitRecOn with
  | zero => rw [iter_zero,add_zero]; exact h0
  | add_one β ih => rw [iter_succ,← add_assoc]; exact S _ _ (it_exp hU hh β) ih
  | limit l hl ih =>
    have hlim : IsSuccLimit (γ0+l) := (isNormal_add_right γ0).map_isSuccLimit hl
    have ne : L (γ0+l) ≠ 0 :=
      (zero_le.trans_lt (hL.strictMono (pos_iff_ne_zero.2 hlim.ne_bot))).ne'
    refine Ty_of_steps (it_exp hU hh l) ne fun ξ hξ x hx => ?_
    obtain ⟨μ,hμ,ξμ⟩ := (hL.lt_iff_exists_lt hlim).1 hξ
    obtain ⟨β,hβ,μβ⟩ := ((isNormal_add_right γ0).lt_iff_exists_lt hl).1 hμ
    have hs := hl.succ_lt hβ
    rw [Order.succ_eq_add_one] at hs
    calc supE (ω^x) (Delta (nxt (TF ξ))) x ≤ X 0 (it U β h) x :=
          step_of_Ty (it_exp hU hh β) (ih β hβ) (ξμ.le.trans (hL.strictMono μβ).le) hx
      _ ≤ U (it U β h) x := dom _ (it_exp hU hh β) x
      _ = it U (β+1) h x := by rw [iter_succ]
      _ ≤ it U l h x := (it_strict hU hh x).monotone hs.le

/-- **The diagonal.** If `H` iterates `U` on `h'` more than `β` times at every point `x > β`,
then every iterate supremum of `H` is closed over each type `L (γ0+β)`, `β` below it. -/
theorem diag_closed {h' : Op} (hh' : Exp h') {γ0 : O} (h0 : Ty h' (L γ0)) {H : Op} (hH : Exp H)
    (hV : ∀ β x, β<x → it U (β+1) h' x ≤ H x) (s : O) :
    ∀ β<Hier H 1 s, ClosedOver (TF (L (γ0+β))) (Hier H 1 s) := by
  intro β hβ
  refine closedOver_tail (TF_cal _) hH (x0:=β) (fun x hx => ?_) hβ
  calc supE (ω^x) (Delta (nxt (TF (L (γ0+β))))) x ≤ X 0 (it U β h') x :=
        step_of_Ty (it_exp hU hh' β) (Ty_iter hU dom hL S hh' h0 β) le_rfl (zero_le.trans_lt hx)
    _ ≤ U (it U β h') x := dom _ (it_exp hU hh' β) x
    _ = it U (β+1) h' x := by rw [iter_succ]
    _ ≤ H x := hV β x hx

/-- **The diagonal point.** The iterate supremum `w` of `H` lies above `s` and `γ0`, is a
fixed point of `f0 ∘ L`, and is a point of its own type. -/
theorem diag {h' : Op} (hh' : Exp h') {γ0 : O} (h0 : Ty h' (L γ0)) {H : Op} (hH : Exp H)
    (hV : ∀ β x, β<x → it U (β+1) h' x ≤ H x) (s : O) :
    s<Hier H 1 s ∧ γ0<Hier H 1 s ∧ f0 (L (Hier H 1 s)) = Hier H 1 s ∧
      Hier H 1 s ∈ Set.range (TF (Hier H 1 s)) := by
  set w := Hier H 1 s with hw
  have C := diag_closed hU dom hL S hh' h0 hH hV s
  have sw : s<w := lt_hier hH s
  have wpos : 0<w := zero_le.trans_lt sw
  have ew : (ω:O)^w = w := (C 0 wpos).1
  have wlim : IsSuccLimit w := by have := omega_opow_limit wpos; rwa [ew] at this
  have Lid : ∀ μ, μ ≤ L μ := fun μ => hL.strictMono.le_apply
  have lt1 : ∀ β<w, f0 (L (γ0+β))<w := fun β hβ => f0_lt_of_closed (C β hβ)
  have γw : γ0<w := by
    have := lt1 0 wpos
    rw [add_zero] at this
    exact ((Lid γ0).trans (le_f0 _)).trans_lt this
  have absorb : γ0+w = w := by
    have := add_omega0_opow (b:=w) (by rw [ew]; exact γw)
    rwa [ew] at this
  have hF : Order.IsNormal (f0 ∘ L ∘ (γ0+·)) := f0_normal.comp (hL.comp (isNormal_add_right γ0))
  have fixw : f0 (L w) = w := by
    apply le_antisymm
    · have := (hF.le_iff_forall_le wlim).2 fun β hβ => (lt1 β hβ).le
      simpa only [Function.comp,absorb] using this
    · exact (Lid w).trans (le_f0 _)
  refine ⟨sw,γw,fixw,(range_TF wlim.ne_bot w).2 fun ξ hξ => ?_⟩
  have ξle : ξ ≤ L (γ0+ξ) := (le_add_self : ξ ≤ γ0+ξ).trans (Lid _)
  have m := range_TF_anti (add_le_add_left ξle 1) ((range_TF_succ _ w).2 (C ξ hξ))
  exact (range_TF_succ ξ w).1 m

end Lift

/-! ### The levels and the copy-head chains -/

/-- `Lv 0 = id`; `Lv (n+1)` enumerates the fixed points of `f0 ∘ Lv n`. -/
noncomputable def Lv : ℕ → O → O
  | 0 => id
  | n+1 => deriv (f0 ∘ Lv n)

theorem Lv_normal : ∀ n, Order.IsNormal (Lv n)
  | 0 => Order.IsNormal.id
  | _+1 => isNormal_deriv _

theorem Lv_fp (n : ℕ) (γ : O) : f0 (Lv n (Lv (n+1) γ)) = Lv (n+1) γ :=
  deriv_fp (f0_normal.comp (Lv_normal n)) γ

theorem mem_range_Lv (n : ℕ) (w : O) : w ∈ Set.range (Lv (n+1)) ↔ f0 (Lv n w) = w :=
  mem_range_deriv (f0_normal.comp (Lv_normal n))

/-- For `n ≥ 0`, values of `Lv (n+1)` are fixed by `Lv n` (and by `f0`). -/
theorem Lv_fixed (n : ℕ) (γ : O) : Lv n (Lv (n+1) γ) = Lv (n+1) γ := by
  have e := Lv_fp n γ
  apply le_antisymm _ (Lv_normal n).strictMono.le_apply
  calc Lv n (Lv (n+1) γ) ≤ f0 (Lv n (Lv (n+1) γ)) := le_f0 _
    _ = _ := e

/-- The next head chain iterates the previous one `ω^ω^x` times at `x`. -/
theorem it_le_Xsucc (n : ℕ) {h : Op} (hh : Exp h) {β x : O} (hβ : β<x) :
    it (X n) (β+1) h x ≤ X (n+1) h x := by
  have b : β+1 ≤ ω^((0:O)+ω^x) := by
    rw [zero_add]
    exact (Order.add_one_le_of_lt hβ).trans ((right_le_opow _ one_lt_omega0).trans
      (right_le_opow _ one_lt_omega0))
  rw [X_succ]
  calc it (X n) (β+1) h x ≤ it (X n) (ω^((0:O)+ω^x)) h x := (it_strict (X_raises n) hh x).monotone b
    _ = deepStem 0 (X n) 0 h x := by rw [deepStem_zero]; rfl
    _ ≤ deepStem (δ x) (X n) 0 h x := stem_mono (X_raises n) 0 hh x (δ x) zero_le

theorem it_le_Xsucc' (n : ℕ) {h : Op} (hh : Exp h) {β x : O} (hβ : β<x) :
    it (X n) (β+1) (X n h) x ≤ X (n+1) h x := by
  have r := X_raises n
  have xpos : 0<x := zero_le.trans_lt hβ
  have lim : IsSuccLimit ((ω:O)^((0:O)+ω^x)) := by
    rw [zero_add]; exact omega_opow_limit (opow_pos x omega0_pos)
  have bx : β<ω^((0:O)+ω^x) := by
    rw [zero_add]
    exact hβ.trans_le ((right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0))
  have b1 : β+1<ω^((0:O)+ω^x) := by
    have := lim.succ_lt bx; rwa [Order.succ_eq_add_one] at this
  have one : (1:O)<ω^((0:O)+ω^x) := by
    have := lim.succ_lt (pos_iff_ne_zero.2 lim.ne_bot); rwa [Order.succ_eq_add_one,zero_add] at this
  have b : 1+(β+1) ≤ ω^((0:O)+ω^x) := (isPrincipal_add_omega0_opow _ one b1).le
  have e : it (X n) (β+1) (X n h) = it (X n) (1+(β+1)) h := by
    rw [← iter_add r hh,iter_one]
  rw [e,X_succ]
  calc it (X n) (1+(β+1)) h x ≤ it (X n) (ω^((0:O)+ω^x)) h x := (it_strict r hh x).monotone b
    _ = deepStem 0 (X n) 0 h x := by rw [deepStem_zero]; rfl
    _ ≤ deepStem (δ x) (X n) 0 h x := stem_mono r 0 hh x (δ x) zero_le

/-- **The level law.** The `n`-th head chain lifts type `0` to `Lv n 0` and type `Lv n γ`
to `Lv n (γ+1)`. -/
theorem level : ∀ n : ℕ,
    (∀ h, Exp h → Ty h 0 → Ty (X n h) (Lv n 0)) ∧
    (∀ h γ, Exp h → Ty h (Lv n γ) → Ty (X n h) (Lv n (γ+1)))
  | 0 => ⟨fun _ hh hT => Ty_anti (Ty_X0 hh hT) zero_le,fun _ _ hh hT => Ty_X0 hh hT⟩
  | n+1 => by
    obtain ⟨B,S⟩ := level n
    have dom : ∀ h, Exp h → ∀ x, X 0 h x ≤ X n h x := fun h hh x => (X_ge n hh x).2
    have hL := Lv_normal n
    have hU := X_raises n
    refine ⟨fun h hh hT s => ?_,fun h γ hh hT s => ?_⟩
    · obtain ⟨sw,-,fw,mw⟩ := diag hU dom hL S (X_exp' n hh) (γ0:=0) (B h hh hT)
        (X_exp' (n+1) hh) (fun β x hβ => it_le_Xsucc' n hh hβ) s
      have hle : Lv (n+1) 0 ≤ Hier (X (n+1) h) 1 s := by
        obtain ⟨μ,hμ⟩ := (mem_range_Lv n _).2 fw
        rw [← hμ]; exact (Lv_normal (n+1)).monotone zero_le
      exact csInf_le' ⟨sw,range_TF_anti hle mw⟩
    · set ρ := Lv (n+1) γ
      have h0 : Ty h (Lv n ρ) := by rw [Lv_fixed]; exact hT
      obtain ⟨sw,ρw,fw,mw⟩ := diag hU dom hL S hh h0 (X_exp' (n+1) hh)
        (fun β x hβ => it_le_Xsucc n hh hβ) s
      have hle : Lv (n+1) (γ+1) ≤ Hier (X (n+1) h) 1 s := by
        obtain ⟨μ,hμ⟩ := (mem_range_Lv n _).2 fw
        rw [← hμ] at ρw ⊢
        exact (Lv_normal (n+1)).monotone
          (Order.add_one_le_of_lt ((Lv_normal (n+1)).strictMono.lt_iff_lt.1 ρw))
      exact csInf_le' ⟨sw,range_TF_anti hle mw⟩

/-! ### Gain 2 -/

theorem f0_le_nxt (α : O) : f0 α ≤ nxt (TF α) 0 := by
  obtain ⟨b,hb⟩ := (nextRange_nxt (TF_normal α) 0).1.2
  exact (TF_zero_le α b).trans_eq hb

/-- **`F_(Lv n 0)(0)` is at most the value of the `(n+1)`-th chain child.** -/
theorem Lv_le_y (n : ℕ) : f0 (Lv n 0) ≤ y (n+1) := by
  have T := (level n).1 kfop kfop_good.1 Ty_kfop
  have hx := X_exp n
  have b : Hier (X n kfop) 1 0 = Delta (X n kfop) 0 := by
    change _ = Hier (X n kfop) ((ω:O)^(0:O)) 0; rw [opow_zero]
  have a : X n (X n kfop) 0 ≤ y (n+1) := by
    change X n (X n kfop) 0 ≤ X (n+1) kfop 0
    rw [X_succ]
    exact twice_le (δ 0) (X_raises n) 0 kfop_good.1 0
  calc f0 (Lv n 0) ≤ nxt (TF (Lv n 0)) 0 := f0_le_nxt _
    _ ≤ Hier (X n kfop) 1 0 := T 0
    _ = Delta (X n kfop) 0 := b
    _ ≤ X n (X n kfop) 0 := (X_ge n hx 0).1
    _ ≤ y (n+1) := a

/-- **Gain 2 is above every level:** `F_(Lv n 0)(0) < gain 2`. -/
theorem Lv_lt_gain (n : ℕ) : f0 (Lv n 0)<BOCutSeries.gain 2 :=
  (Lv_le_y n).trans_lt ((y_strict (Nat.lt_succ_self (n+1))).trans_le (y_le_gain (n+2)))

/-- **Every transfinite closed type below `sup_n Lv n 0` lies below gain 2.** -/
theorem TF_lt_gain {α : O} (hα : α<⨆ n : ℕ, Lv n 0) : f0 α<BOCutSeries.gain 2 := by
  obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.1 hα
  exact (f0_strictMono hn).trans (Lv_lt_gain n)

theorem sup_Lv_le_gain : (⨆ n : ℕ, Lv n 0) ≤ BOCutSeries.gain 2 :=
  Ordinal.iSup_le fun n => (le_f0 _).trans (Lv_lt_gain n).le

/-- Level 1 is the least fixed point of `α ↦ F_α(0)`: `Lv 1 0 = F_(Lv 1 0)(0)`. -/
theorem Lv_one_fixed : f0 (Lv 1 0) = Lv 1 0 := Lv_fp 0 0

theorem Lv_one_least {w : O} (hw : f0 w = w) : Lv 1 0 ≤ w := by
  obtain ⟨μ,hμ⟩ := (mem_range_Lv 0 w).2 hw
  rw [← hμ]; exact (Lv_normal 1).monotone zero_le

end LogicUnity.CrossRepo.TransfiniteClosedTypesGain

#print axioms LogicUnity.CrossRepo.TransfiniteClosedTypesGain.closedOver_tail
#print axioms LogicUnity.CrossRepo.TransfiniteClosedTypesGain.Ty_iter
#print axioms LogicUnity.CrossRepo.TransfiniteClosedTypesGain.diag
#print axioms LogicUnity.CrossRepo.TransfiniteClosedTypesGain.level
#print axioms LogicUnity.CrossRepo.TransfiniteClosedTypesGain.Lv_le_y
#print axioms LogicUnity.CrossRepo.TransfiniteClosedTypesGain.Lv_lt_gain
#print axioms LogicUnity.CrossRepo.TransfiniteClosedTypesGain.TF_lt_gain
#print axioms LogicUnity.CrossRepo.TransfiniteClosedTypesGain.sup_Lv_le_gain
