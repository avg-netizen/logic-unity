import LogicUnity.CrossRepo.TransfiniteClosedTypesGain

/-! The level operators on normal functions
(draft `tracks/A-reflection-algebra/notes/drafts/I1-LEVEL-REACH-draft.md`).

`Fine f`: `f` is normal with epsilon values (hence calibrated, `Fine.cal`).
`GoodOp S`: `S` preserves `Fine` and every point of `S f` is a fixed point of `f`.

For a good `S`, the transfinite iteration `LogicUnity.Lanes.OpusA4.Lv S f γ` (common fixed points at
limits) has nested ranges (`lv_fixed`), and `γ ↦ Lv S f γ 0` is normal (`g_normal`);
its fixed points are the diagonal points `w ∈ range (Lv S f w)` (`g_fixed_iff`).
`Up S f := deriv (γ ↦ Lv S f γ 0)` enumerates them, and `Up S` is again good.

* `Lift 0 = nextType` (closure), `Lift (n+1) = Up (Lift n)`.
* `Λ 0 = F₀`, `Λ (n+1) = Lift (n+1) (Λ n)`.

Comparison with the levels `Lv n` of `TransfiniteClosedTypesGain`:
`Lv nextType F₀ γ = TF γ` (`lv_nextType_F0`), hence `Λ 1 = Lv 1` (`Λ_one`), and
`range Λ n ⊆ range (Lv n)` (`range_Λ_sub_Lv`), so `Lv n x ≤ Λ n x` (`Lv_le_Λ`). -/
namespace LogicUnity.CrossRepo.LevelReachOps

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA5 (calibrate_next)
open LogicUnity.CrossRepo DepthHierarchy Gain2Calibration Gain2ClosedTypes TransfiniteClosedTypes

private abbrev O := Ordinal.{0}

/-- Normal with epsilon values. -/
def Fine (f : O → O) : Prop := Order.IsNormal f ∧ ∀ i,(ω:O)^(f i)=f i

theorem Fine.cal {f : O → O} (h : Fine f) : Calibrates f (Delta (nxt f)) :=
  calibrate_next h.1 (Proofs.N61.epsilon_pos (h.2 0)) (fun z hz=>hz ▸ h.2 z) (nextRange_nxt h.1)

theorem Fine.eps_of_mem {f : O → O} (h : Fine f) {z : O} (hz : z∈Set.range f) : (ω:O)^z=z := by
  obtain ⟨i,rfl⟩ := hz; exact h.2 i

/-- A good operator. -/
def GoodOp (S : (O → O) → (O → O)) : Prop :=
  ∀ f,Fine f → Fine (S f) ∧ ∀ z∈Set.range (S f),f z=z

section
variable {S : (O → O) → (O → O)} (hS : GoodOp S) {f : O → O} (hf : Fine f)
include hS hf

theorem lv_fine : ∀ c,Fine (LogicUnity.Lanes.OpusA4.Lv S f c) := by
  intro c
  induction c using Ordinal.limitRecOn with
  | zero => rw [LogicUnity.Lanes.OpusA4.Lv_zero]; exact hf
  | add_one c ih => rw [LogicUnity.Lanes.OpusA4.Lv_succ]; exact (hS _ ih).1
  | limit l hl ih =>
    have h0 : (0:O)<l := pos_iff_ne_zero.2 hl.ne_bot
    rw [LogicUnity.Lanes.OpusA4.Lv_limit _ _ hl]
    have hn : ∀ j : Set.Iio l,Order.IsNormal (LogicUnity.Lanes.OpusA4.Lv S f j.1) := fun j=>(ih j.1 j.2).1
    refine ⟨isNormal_derivFamily _,fun i=>?_⟩
    have m := (mem_range_derivFamily hn).1 ⟨i,rfl⟩ ⟨0,h0⟩
    change LogicUnity.Lanes.OpusA4.Lv S f 0 _=_ at m
    rw [LogicUnity.Lanes.OpusA4.Lv_zero] at m
    exact hf.eps_of_mem ⟨_,m⟩

/-- Points of a later stage are fixed by every earlier stage. -/
theorem lv_fixed : ∀ α,∀ z∈Set.range (LogicUnity.Lanes.OpusA4.Lv S f α),∀ β<α,LogicUnity.Lanes.OpusA4.Lv S f β z=z := by
  intro α
  induction α using Ordinal.limitRecOn with
  | zero => intro z _ β hβ; exact (not_lt_zero hβ).elim
  | add_one γ ih =>
    intro z hz β hβ
    rw [LogicUnity.Lanes.OpusA4.Lv_succ] at hz
    have fz := (hS _ (lv_fine hS hf γ)).2 z hz
    rcases (Order.lt_add_one_iff.1 hβ).lt_or_eq with lt|rfl
    · exact ih z ⟨z,fz⟩ β lt
    · exact fz
  | limit l hl ih =>
    intro z hz β hβ
    rw [LogicUnity.Lanes.OpusA4.Lv_limit _ _ hl] at hz
    exact (mem_range_derivFamily (fun j : Set.Iio l=>(lv_fine hS hf j.1).1)).1 hz ⟨β,hβ⟩

theorem lv_range_anti {β α : O} (h : β≤α) :
    Set.range (LogicUnity.Lanes.OpusA4.Lv S f α)⊆Set.range (LogicUnity.Lanes.OpusA4.Lv S f β) := by
  intro z hz
  rcases h.lt_or_eq with lt|rfl
  · exact ⟨z,lv_fixed hS hf α z hz β lt⟩
  · exact hz

theorem lv_rangeFix (j a : O) (h : a∈Set.range (S (LogicUnity.Lanes.OpusA4.Lv S f j))) :
    LogicUnity.Lanes.OpusA4.Lv S f j a=a := (hS _ (lv_fine hS hf j)).2 a h

/-- The least point of each stage. -/
noncomputable def g (S : (O → O) → (O → O)) (f : O → O) (γ : O) : O := LogicUnity.Lanes.OpusA4.Lv S f γ 0

theorem g_strictMono : StrictMono (g S f) := by
  intro β α h
  have z := lv_fixed hS hf α (g S f α) ⟨0,rfl⟩ β h
  have pos : (0:O)<g S f α := Proofs.N61.epsilon_pos ((lv_fine hS hf α).2 0)
  calc g S f β=LogicUnity.Lanes.OpusA4.Lv S f β 0 := rfl
    _ < LogicUnity.Lanes.OpusA4.Lv S f β (g S f α) := (lv_fine hS hf β).1.strictMono pos
    _ = g S f α := z

theorem g_limit {l : O} (hl : IsSuccLimit l) {y : O} (hy : ∀ β<l,g S f β≤y) : g S f l≤y := by
  have h0 : (0:O)<l := pos_iff_ne_zero.2 hl.ne_bot
  haveI : Nonempty (Set.Iio l) := ⟨⟨0,h0⟩⟩
  let s := ⨆ β : Set.Iio l,g S f β.1
  have le_s (β : O) (hβ : β<l) : g S f β≤s :=
    Ordinal.le_iSup (fun β : Set.Iio l=>g S f β.1) ⟨β,hβ⟩
  have hn : ∀ j : Set.Iio l,Order.IsNormal (LogicUnity.Lanes.OpusA4.Lv S f j.1) := fun j=>(lv_fine hS hf j.1).1
  have fix : ∀ j : Set.Iio l,LogicUnity.Lanes.OpusA4.Lv S f j.1 s=s := by
    intro j
    apply le_antisymm _ (hn j).strictMono.le_apply
    rw [(hn j).map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro β
    have js : j.1+1<l := by
      have := hl.succ_lt j.2; rwa [Order.succ_eq_add_one] at this
    let m := max β.1 (j.1+1)
    have ml : m<l := max_lt β.2 js
    have jm : j.1<m := (lt_add_one j.1).trans_le (le_max_right _ _)
    calc LogicUnity.Lanes.OpusA4.Lv S f j.1 (g S f β.1)≤LogicUnity.Lanes.OpusA4.Lv S f j.1 (g S f m) :=
          (hn j).monotone ((g_strictMono hS hf).monotone (le_max_left _ _))
      _ = g S f m := lv_fixed hS hf m _ ⟨0,rfl⟩ j.1 jm
      _ ≤ s := le_s m ml
  have mem : s∈Set.range (LogicUnity.Lanes.OpusA4.Lv S f l) := by
    rw [LogicUnity.Lanes.OpusA4.Lv_limit _ _ hl]
    exact (mem_range_derivFamily hn).2 fix
  obtain ⟨b,hb⟩ := mem
  calc g S f l=LogicUnity.Lanes.OpusA4.Lv S f l 0 := rfl
    _ ≤ LogicUnity.Lanes.OpusA4.Lv S f l b := (lv_fine hS hf l).1.monotone zero_le
    _ = s := hb
    _ ≤ y := Ordinal.iSup_le fun β=>hy β.1 β.2

theorem g_normal : Order.IsNormal (g S f) :=
  isNormal_iff.2 ⟨g_strictMono hS hf,fun _ hl _ hy=>g_limit hS hf hl hy⟩

/-- Diagonal points. -/
theorem g_fixed_iff (w : O) : g S f w=w ↔ w∈Set.range (LogicUnity.Lanes.OpusA4.Lv S f w) := by
  refine ⟨fun h=>⟨0,h⟩,fun ⟨b,hb⟩=>?_⟩
  have h1 : g S f w≤w := ((lv_fine hS hf w).1.monotone zero_le).trans_eq hb
  exact le_antisymm h1 (g_strictMono hS hf).le_apply

end

/-- The diagonal of the iteration of `S`. -/
noncomputable def Up (S : (O → O) → (O → O)) (f : O → O) : O → O := deriv (g S f)

theorem mem_range_Up {S : (O → O) → (O → O)} (hS : GoodOp S) {f : O → O} (hf : Fine f)
    (w : O) : w∈Set.range (Up S f)↔w∈Set.range (LogicUnity.Lanes.OpusA4.Lv S f w) := by
  rw [Up,mem_range_deriv (g_normal hS hf),g_fixed_iff hS hf]

theorem up_good {S : (O → O) → (O → O)} (hS : GoodOp S) : GoodOp (Up S) := by
  intro f hf
  have dia (w : O) (hw : w∈Set.range (Up S f)) : w∈Set.range (LogicUnity.Lanes.OpusA4.Lv S f w) :=
    (mem_range_Up hS hf w).1 hw
  have eps (w : O) (hw : w∈Set.range (Up S f)) : (ω:O)^w=w := by
    have m := lv_range_anti hS hf (zero_le : (0:O)≤w) (dia w hw)
    rw [LogicUnity.Lanes.OpusA4.Lv_zero] at m
    exact hf.eps_of_mem m
  refine ⟨⟨isNormal_deriv _,fun i=>eps _ ⟨i,rfl⟩⟩,fun w hw=>?_⟩
  have one : (1:O)≤w := Order.one_le_iff_pos.2 (Proofs.N61.epsilon_pos (eps w hw))
  have m := lv_range_anti hS hf one (dia w hw)
  rw [show (1:O)=0+1 by rw [zero_add],LogicUnity.Lanes.OpusA4.Lv_succ,LogicUnity.Lanes.OpusA4.Lv_zero] at m
  exact (hS f hf).2 w m

theorem nextType_good : GoodOp nextType := by
  intro f hf
  have c := hf.cal
  refine ⟨⟨nextType_normal c,fun i=>((mem_range_nextType c _).1 ⟨i,rfl⟩).1⟩,fun z hz=>?_⟩
  have h := (mem_range_nextType c z).1 hz
  exact (good_depth 0).down c z (h.2 0 (Proofs.N61.epsilon_pos h.1))

/-- The level operators. -/
noncomputable def Lift : ℕ → (O → O) → (O → O)
  | 0 => nextType
  | n+1 => Up (Lift n)

theorem lift_good : ∀ n,GoodOp (Lift n)
  | 0 => nextType_good
  | n+1 => up_good (lift_good n)

/-- `Λ n` enumerates the epsilon numbers `a` with `R₁(a, a^(a+n))` (`LevelReach.level_iff`). -/
noncomputable def Λ : ℕ → O → O
  | 0 => F0
  | n+1 => Lift (n+1) (Λ n)

theorem fine_F0 : Fine F0 :=
  ⟨calibrates_F0.normal,fun i=>by have := TF_eps 0 i; rwa [TF_zero] at this⟩

theorem Λ_fine : ∀ n,Fine (Λ n)
  | 0 => fine_F0
  | n+1 => (lift_good (n+1) _ (Λ_fine n)).1

theorem Λ_normal (n : ℕ) : Order.IsNormal (Λ n) := (Λ_fine n).1

theorem range_Λ_succ_fixed (n : ℕ) (z : O) (hz : z∈Set.range (Λ (n+1))) : Λ n z=z :=
  (lift_good (n+1) _ (Λ_fine n)).2 z hz

theorem range_Λ_succ (n : ℕ) : Set.range (Λ (n+1))⊆Set.range (Λ n) :=
  fun z hz=>⟨z,range_Λ_succ_fixed n z hz⟩

theorem range_Λ_anti {m n : ℕ} (h : m≤n) : Set.range (Λ n)⊆Set.range (Λ m) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (range_Λ_succ _).trans ih

/-! ### Comparison with `TF` and with the levels `Lv` -/

theorem lv_nextType_F0 : ∀ γ : O,LogicUnity.Lanes.OpusA4.Lv nextType F0 γ=TF γ := by
  intro γ
  induction γ using Ordinal.limitRecOn with
  | zero => rw [LogicUnity.Lanes.OpusA4.Lv_zero,TF_zero]
  | add_one γ ih =>
    rw [LogicUnity.Lanes.OpusA4.Lv_succ,ih,TF_ne (show γ+1≠0 by simp)]
    change enumOrd {w | ClosedOver (TF γ) w}=_
    congr 1
    ext w
    change _ ↔ (∀ β<γ+1,ClosedOver (TF β) w)
    rw [S_succ_iff]; rfl
  | limit l hl ih =>
    have hn : ∀ j : Set.Iio l,Order.IsNormal (LogicUnity.Lanes.OpusA4.Lv nextType F0 j.1) :=
      fun j=>(lv_fine nextType_good fine_F0 j.1).1
    rw [LogicUnity.Lanes.OpusA4.Lv_limit _ _ hl]
    have rng : Set.range (derivFamily fun j : Set.Iio l=>LogicUnity.Lanes.OpusA4.Lv nextType F0 j.1)=S l := by
      ext w
      rw [mem_range_derivFamily hn]
      constructor
      · intro h β hβ
        have hs : β+1<l := by have := hl.succ_lt hβ; rwa [Order.succ_eq_add_one] at this
        have m : w∈Set.range (TF (β+1)) := ⟨w,by have := h ⟨β+1,hs⟩; rwa [ih _ hs] at this⟩
        exact (range_TF_succ β w).1 m
      · intro h j
        rw [ih j.1 j.2]
        have c := h j.1 j.2
        exact (good_depth 0).down (TF_cal j.1) w (c.2 0 (Proofs.N61.epsilon_pos c.1))
    rw [TF_ne hl.ne_bot]
    symm
    exact (eq_enumOrd _ (S_unbounded hl.ne_bot fun β _=>TF_cal β)).2
      ⟨(isNormal_derivFamily _).strictMono,rng⟩

/-- **Level one agrees:** `Λ 1 = Lv 1`. -/
theorem Λ_one : Λ 1=TransfiniteClosedTypesGain.Lv 1 := by
  change Up nextType F0=deriv (f0 ∘ id)
  rw [Up]
  congr 1
  funext γ
  change LogicUnity.Lanes.OpusA4.Lv nextType F0 γ 0=f0 γ
  rw [lv_nextType_F0]; rfl

/-- Pointwise comparison of normal functions from inclusion of ranges. -/
theorem le_of_range_sub {f h : O → O} (hf : StrictMono f) (hh : StrictMono h)
    (sub : Set.range h⊆Set.range f) (x : O) : f x≤h x := by
  choose k hk using fun y=>sub ⟨y,rfl⟩
  have km : StrictMono k := by
    intro u v uv
    have := hh uv
    rw [← hk u,← hk v] at this
    exact hf.lt_iff_lt.1 this
  calc f x≤f (k x) := hf.monotone km.le_apply
    _ = h x := hk x

/-- **The levels `Lv n` are dominated by `Λ n`.** -/
theorem range_Λ_sub_Lv : ∀ n : ℕ,Set.range (Λ n)⊆Set.range (TransfiniteClosedTypesGain.Lv n)
  | 0 => fun z _=>⟨z,rfl⟩
  | 1 => by rw [Λ_one]
  | n+2 => by
    intro w hw
    have ih := range_Λ_sub_Lv (n+1)
    have fixΛ : Λ (n+1) w=w := range_Λ_succ_fixed (n+1) w hw
    have le := le_of_range_sub (TransfiniteClosedTypesGain.Lv_normal (n+1)).strictMono
      (Λ_normal (n+1)).strictMono ih w
    have eqL : TransfiniteClosedTypesGain.Lv (n+1) w=w :=
      le_antisymm (le.trans_eq fixΛ) (TransfiniteClosedTypesGain.Lv_normal (n+1)).strictMono.le_apply
    have w1 : w∈Set.range (Λ 1) := range_Λ_anti (by omega : 1≤n+2) hw
    rw [Λ_one,TransfiniteClosedTypesGain.mem_range_Lv 0] at w1
    rw [TransfiniteClosedTypesGain.mem_range_Lv (n+1),eqL]
    exact w1

theorem Lv_le_Λ (n : ℕ) (x : O) : TransfiniteClosedTypesGain.Lv n x≤Λ n x :=
  le_of_range_sub (TransfiniteClosedTypesGain.Lv_normal n).strictMono (Λ_normal n).strictMono
    (range_Λ_sub_Lv n) x

end LogicUnity.CrossRepo.LevelReachOps

#print axioms LogicUnity.CrossRepo.LevelReachOps.up_good
#print axioms LogicUnity.CrossRepo.LevelReachOps.lift_good
#print axioms LogicUnity.CrossRepo.LevelReachOps.Λ_one
#print axioms LogicUnity.CrossRepo.LevelReachOps.Lv_le_Λ
