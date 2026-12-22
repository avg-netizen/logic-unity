import LogicUnity.CrossRepo.ImageCoreOrdinalDepth

/-!
# General ordinal exponent law for nested triples at every width level

Extends `ImageCoreOrdinalDepth` (`Depth`, `Forces`, `Depth.height`) with the
width-indexed family `WDepth reg n α x` (agreeing with `Depth reg α x` at `n = 0`)
and proves the unconditional transfinite exponent law:

  `Width reg (n + 1) a b → WDepth reg n β b → WForces reg n α a H →`
  `  (∀ y ∈ H, y < b) → WDepth reg n (α + ω ^ β) a`

together with its finite-support forcing partner `Width.wforces_exp` and direct
specializations to `Double` and Codex's `Depth` / `Forces` (`Double.exp_depth`,
`Double.depth_opow`, `Double.forces_exp`, `Double.height_opow`).
-/

namespace LogicUnity.CrossRepo.ImageCoreOrdinal

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open Ordinal
open scoped Ordinal

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t w x y : Ω} {l n m : ℕ}
variable {A F G K L R H : Finset Ω} {f g h : Ω → Ω}
variable {α β γ θ δ η : Ordinal.{u}}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "S" => stageOneI reg
local notation "K₀" => leastCoreI reg
local notation "O" => botI reg

/-- Parameter weakening of any positive copy down to `botI reg`. -/
theorem posCopy_bot (k : PosCopy a F f) : PosCopy O F f :=
  ⟨k.1, fun x _ lt => (lt.not_ge (botI_le reg x)).elim, k.2.2⟩

/-- Width-`n` transfinite depth: at every smaller ordinal `β < α`, cofinally
below `x` there is a width-`n` pin `r` into `x` with a finite support strictly
below `x` forcing `WDepth n β` at `r` under all positive copies. -/
def WDepth (n : ℕ) (α : Ordinal.{u}) (x : Ω) : Prop :=
  ∀ β < α, ∀ p < x, ∃ r, p < r ∧ r < x ∧ Width reg n r x ∧
    ∃ H : Finset Ω, r ∈ H ∧ (∀ z ∈ H, z < x) ∧
      ∀ f, PosCopy O H f → WDepth n β (f r)
termination_by α
decreasing_by assumption

/-- Finite support forcing `WDepth reg n α` at `a` under all positive copies. -/
def WForces (n : ℕ) (α : Ordinal.{u}) (a : Ω) (H : Finset Ω) : Prop :=
  a ∈ H ∧ ∀ f, PosCopy O H f → WDepth reg n α (f a)

theorem wdepth_iff : WDepth reg n α x ↔
    ∀ β < α, ∀ p < x, ∃ r, p < r ∧ r < x ∧ Width reg n r x ∧
      ∃ H, (∀ z ∈ H, z < x) ∧ WForces reg n β r H := by
  rw [WDepth]
  simp only [WForces, and_left_comm]

theorem WDepth.zero (n : ℕ) (x : Ω) : WDepth reg n 0 x := by
  rw [WDepth]
  exact fun _ e => (not_lt_of_ge bot_le e).elim

theorem WDepth.mono (v : WDepth reg n α x) (le : β ≤ α) : WDepth reg n β x := by
  rw [wdepth_iff] at v ⊢
  exact fun _ q => v _ (q.trans_le le)

theorem WDepth.of_forall_lt (h : ∀ β < α, ∃ γ < α, β < γ ∧ WDepth reg n γ x) :
    WDepth reg n α x := by
  rw [wdepth_iff]
  intro β hβ p hp
  obtain ⟨γ, _, hβγ, hγ⟩ := h β hβ
  exact (wdepth_iff reg).mp hγ β hβγ p hp

theorem WForces.here (h : WForces reg n α a H) : WDepth reg n α a :=
  h.2 id (posCopy_of_copy (copy_id _ _))

theorem WForces.zero (n : ℕ) (a : Ω) : WForces reg n 0 a {a} :=
  ⟨Finset.mem_singleton_self a, fun _ _ => WDepth.zero reg n _⟩

theorem WForces.mono (h : WForces reg n α a H) (le : β ≤ α) : WForces reg n β a H :=
  ⟨h.1, fun f k => (h.2 f k).mono reg le⟩

theorem WForces.weaken (h : WForces reg n α a H) (s : H ⊆ G) : WForces reg n α a G :=
  ⟨s h.1, fun _ t => h.2 _ (posCopy_mono_subset t s)⟩

theorem WForces.image [DecidableEq Ω] (h : WForces reg n α a H) (k : PosCopy O H f) :
    WForces reg n α (f a) (H.image f) := by
  refine ⟨Finset.mem_image_of_mem f h.1, fun g kg => ?_⟩
  exact h.2 (g ∘ f) (posCopy_comp le_rfl k (fun _ i => Finset.mem_image_of_mem f i) kg)

theorem Forces.zero (a : Ω) : Forces reg 0 a {a} :=
  ⟨Finset.mem_singleton_self a, fun _ _ => Depth.zero reg _⟩

theorem Forces.mono (h : Forces reg α a H) (le : β ≤ α) : Forces reg β a H :=
  ⟨h.1, fun f k => (h.2 f k).mono reg le⟩

theorem Forces.image [DecidableEq Ω] (h : Forces reg α a H) (k : PosCopy O H f) :
    Forces reg α (f a) (H.image f) := by
  refine ⟨Finset.mem_image_of_mem f h.1, fun g kg => ?_⟩
  exact h.2 (g ∘ f) (posCopy_comp le_rfl k (fun _ i => Finset.mem_image_of_mem f i) kg)

/-- Level-0 `WDepth` coincides exactly with `Depth`. -/
theorem wdepth_zero_iff (α : Ordinal.{u}) (x : Ω) :
    WDepth reg 0 α x ↔ Depth reg α x := by
  induction α using Ordinal.lt_wf.induction generalizing x with
  | h α ih =>
    rw [wdepth_iff, depth_iff]
    constructor <;> intro h β hβ p hp
    · obtain ⟨r, pr, rx, wrx, H, hH, hr, hf⟩ := h β hβ p hp
      exact ⟨r, pr, rx, wrx.pin, H, hH, hr, fun f kf => (ih β hβ (f r)).mp (hf f kf)⟩
    · obtain ⟨r, pr, rx, prx, H, hH, hr, hf⟩ := h β hβ p hp
      exact ⟨r, pr, rx, (pin_iff_width reg).mp prx, H, hH, hr,
        fun f kf => (ih β hβ (f r)).mpr (hf f kf)⟩

theorem wforces_zero_iff (α : Ordinal.{u}) (a : Ω) (H : Finset Ω) :
    WForces reg 0 α a H ↔ Forces reg α a H := by
  constructor <;> rintro ⟨ha, hf⟩
  · exact ⟨ha, fun f kf => (wdepth_zero_iff reg α (f a)).mp (hf f kf)⟩
  · exact ⟨ha, fun f kf => (wdepth_zero_iff reg α (f a)).mpr (hf f kf)⟩

/-- Helper: `run reg r m < y` whenever `r < y` and `y` has no immediate predecessor. -/
theorem run_lt_of_limit (ry : r < y) (lim : ∀ t, ¬ t ⋖ y) (m : ℕ) :
    run reg r m < y :=
  run_below reg ry lim m

/-- Single reflection step (`β = 0`): a width-`(n+1)` pin above a finite support `H`
forcing `WDepth n α` at `a` lifts `a` to `WDepth n (α + 1)`. -/
theorem Width.step_wdepth (w : Width reg (n + 1) a b)
    (hH : WForces reg n α a H) (ltH : ∀ y ∈ H, y < b) :
    WDepth reg n (α + 1) a := by
  classical
  rw [wdepth_iff]
  intro η hη p hp
  have hηα : η ≤ α := Order.le_of_lt_succ hη
  have hrow : Fact [a, b, run reg b (n + 1)] 1 := (w.mono (Nat.le_succ n)).row
  obtain ⟨z, rtz, htri⟩ := w
  obtain ⟨ab, bz⟩ := triple_shape htri
  let G : Finset Ω := insert p (H ∪ (Finset.range (n + 2)).image (run reg b))
  have subH : H ⊆ G := fun _ i => Finset.mem_insert_of_mem (Finset.mem_union_left _ i)
  have hpG : p ∈ G := Finset.mem_insert_self _ _
  have haG : a ∈ G := subH hH.1
  have ir : ∀ i ≤ n + 1, run reg b i ∈ G := fun i hi =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem (run reg b) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))))
  have hbG : b ∈ G := ir 0 (Nat.zero_le _)
  have low : ∀ y ∈ G, y < z := by
    intro y hy
    simp only [G, Finset.mem_insert, Finset.mem_union] at hy
    rcases hy with rfl | hy | hy
    · exact hp.trans (ab.trans bz)
    · exact (ltH y hy).trans bz
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact ((run_strict reg b).monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans_lt rtz
  obtain ⟨f, kf, fb, _⟩ := (triple_iff ab bz).mp htri G hbG low
  have pr : p < f a :=
    (kf.2.1 p hpG hp).symm.trans_lt (kf.1 p hpG a haG hp)
  have ra : f a < a :=
    (kf.1 a haG b hbG ab).trans_eq fb
  have hfac : Fact [f a, a, f (run reg b (n + 1))] 1 := by
    have t := kf.2.2 [a, b, run reg b (n + 1)] 1
      (by simp [haG, hbG, ir (n + 1) le_rfl]) hrow
    simpa only [List.map_cons, List.map_nil, fb] using t
  have hrun : run reg a (n + 1) ≤ f (run reg b (n + 1)) :=
    run_le_of_map reg (fun i hi =>
      kf.1 _ (ir i hi.le) _ (ir (i + 1) hi) (run_cov reg b i).1) fb.ge
  have wra : Width reg n (f a) a :=
    ⟨f (run reg b (n + 1)), (run_cov reg a n).1.trans_le hrun, hfac⟩
  have kfH : PosCopy O H f := posCopy_bot reg (posCopy_mono_subset kf subH)
  refine ⟨f a, pr, ra, wra, H.image f, ?_, (hH.image reg kfH).mono reg hηα⟩
  intro y hy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
  exact (kf.1 u (subH hu) b hbG (ltH u hu)).trans_eq fb

/-- Finite-support wrapper: once `Width.exp_wdepth` is established at exponent `β`,
a finite support witnessing `Width reg (n + 1) a b` together with `H` and `K`
forces `WDepth reg n (α + ω ^ β)` at `a`. -/
private theorem wforces_exp_of_step [DecidableEq Ω]
    (step : ∀ (α : Ordinal.{u}) (a b : Ω) (H : Finset Ω),
      Width reg (n + 1) a b → WDepth reg n β b →
      WForces reg n α a H → (∀ y ∈ H, y < b) → WDepth reg n (α + ω ^ β) a)
    (h : Fact [a, b, z] 1) (rtz : run reg b (n + 1) < z)
    (hK : WForces reg n β b K) (hH : WForces reg n α a H) (ltH : ∀ y ∈ H, y < b) :
    WForces reg n (α + ω ^ β) a
      (H ∪ K ∪ insert z ((Finset.range (n + 2)).image (run reg b))) := by
  let S₀ : Finset Ω := H ∪ K ∪ insert z ((Finset.range (n + 2)).image (run reg b))
  have subH : H ⊆ S₀ := fun _ i => Finset.mem_union_left _ (Finset.mem_union_left _ i)
  have subK : K ⊆ S₀ := fun _ i => Finset.mem_union_left _ (Finset.mem_union_right _ i)
  have haS : a ∈ S₀ := subH hH.1
  have hbS : b ∈ S₀ := subK hK.1
  have hzS : z ∈ S₀ := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have ir : ∀ i ≤ n + 1, run reg b i ∈ S₀ := fun i hi =>
    Finset.mem_union_right _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (run reg b) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))))
  refine ⟨haS, fun g kg => ?_⟩
  have kg' : PosCopy O S₀ g := kg
  have hfac : Fact [g a, g b, g z] 1 := by
    simpa only [List.map_cons, List.map_nil] using
      kg'.2.2 [a, b, z] 1 (by simp [haS, hbS, hzS]) h
  have hrun : run reg (g b) (n + 1) ≤ g (run reg b (n + 1)) :=
    run_le_of_map reg (fun i hi =>
      kg.1 _ (ir i hi.le) _ (ir (i + 1) hi) (run_cov reg b i).1) le_rfl
  have hw : Width reg (n + 1) (g a) (g b) :=
    ⟨g z, hrun.trans_lt (kg.1 _ (ir (n + 1) le_rfl) _ hzS rtz), hfac⟩
  have hgb : WDepth reg n β (g b) := hK.2 g (posCopy_mono_subset kg subK)
  have hgH : WForces reg n α (g a) (H.image g) :=
    hH.image reg (posCopy_mono_subset kg subH)
  have hltg : ∀ y ∈ H.image g, y < g b := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    exact kg.1 u (subH hu) b hbS (ltH u hu)
  exact step α (g a) (g b) (H.image g) hw hgb hgH hltg

/-- **General ordinal exponent law at every width level `n`:**
A width-`(n+1)` pin from `a` to `b`, with `WDepth reg n β b` and a finite support
`H < b` forcing `WDepth reg n α a`, produces `WDepth reg n (α + ω ^ β) a`. -/
theorem Width.exp_wdepth (n : ℕ) (β : Ordinal.{u}) :
    ∀ (α : Ordinal.{u}) (a b : Ω) (H : Finset Ω),
      Width reg (n + 1) a b → WDepth reg n β b →
      WForces reg n α a H → (∀ y ∈ H, y < b) →
      WDepth reg n (α + ω ^ β) a := by
  classical
  induction β using Ordinal.limitRecOn with
  | zero =>
    intro α a b H w _ hH ltH
    rw [Ordinal.opow_zero]
    exact Width.step_wdepth reg w hH ltH
  | add_one β ih =>
    intro α a b H w hb hH ltH
    have stepN : ∀ m : ℕ, ∃ Hm : Finset Ω,
        (∀ y ∈ Hm, y < b) ∧ WForces reg n (α + ω ^ β * (m : Ordinal.{u})) a Hm := by
      intro m
      induction m with
      | zero =>
        exact ⟨H, ltH, by simpa using hH⟩
      | succ m ihm =>
        obtain ⟨Hm, ltHm, hHm⟩ := ihm
        have neHm : Hm.Nonempty := ⟨a, hHm.1⟩
        let pm := Hm.max' neHm
        have hpm : pm < b := ltHm pm (Hm.max'_mem neHm)
        obtain ⟨r, pmr, rb, wrb, K, ltK, hK⟩ :=
          (wdepth_iff reg).mp hb β (Order.lt_succ β) pm hpm
        obtain ⟨r', rr', r'b, wr'b, _, _, _⟩ :=
          (wdepth_iff reg).mp hb 0 (bot_le.trans_lt (Order.lt_succ β)) r rb
        have ar : a < r := (Hm.le_max' a hHm.1).trans_lt pmr
        have war : Width reg (n + 1) a r := w.tree_step wrb ar
        have hfac : Fact [a, r, run reg r (n + 2)] 1 := war.row
        have hrtz : run reg r (n + 1) < run reg r (n + 2) := (run_cov reg r (n + 1)).1
        have hF := wforces_exp_of_step reg ih hfac hrtz hK hHm
          (fun y hy => (Hm.le_max' y hy).trans_lt pmr)
        have hEq : α + ω ^ β * (m : Ordinal.{u}) + ω ^ β =
            α + ω ^ β * ((m + 1 : ℕ) : Ordinal.{u}) := by
          rw [Nat.cast_succ, mul_add_one, add_assoc]
        rw [hEq] at hF
        refine ⟨_, ?_, hF⟩
        intro y hy
        simp only [Finset.mem_union, Finset.mem_insert] at hy
        rcases hy with (hy | hy) | rfl | hy
        · exact ltHm y hy
        · exact ltK y hy
        · exact (run_lt_of_limit reg rr' wr'b.pin.no_prev (n + 2)).trans r'b
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
          exact (run_lt_of_limit reg rr' wr'b.pin.no_prev i).trans r'b
    apply WDepth.of_forall_lt
    intro η hη
    rw [Ordinal.opow_add_one] at hη ⊢
    have hN : Order.IsNormal (fun ξ : Ordinal.{u} => α + ω ^ β * ξ) :=
      (Ordinal.isNormal_add_right α).comp
        (Ordinal.isNormal_mul_right (Ordinal.opow_pos β Ordinal.omega0_pos))
    obtain ⟨ξ, hξω, hηξ⟩ := (hN.lt_iff_exists_lt Ordinal.isSuccLimit_omega0).mp hη
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hξω
    obtain ⟨Hm, _, hHm⟩ := stepN m
    exact ⟨α + ω ^ β * (m : Ordinal.{u}),
      hN.strictMono (Ordinal.natCast_lt_omega0 m), hηξ, hHm.here reg⟩
  | limit β hlim ih =>
    intro α a b H w hb hH ltH
    apply WDepth.of_forall_lt
    intro η hη
    have hN : Order.IsNormal (fun ξ : Ordinal.{u} => α + ω ^ ξ) :=
      (Ordinal.isNormal_add_right α).comp
        (Ordinal.isNormal_opow (Ordinal.one_lt_omega0 : (1 : Ordinal.{u}) < ω))
    obtain ⟨γ, hγβ, hηγ⟩ := (hN.lt_iff_exists_lt hlim).mp hη
    exact ⟨α + ω ^ γ, hN.strictMono hγβ, hηγ,
      ih γ hγβ α a b H w (hb.mono reg hγβ.le) hH ltH⟩

/-- Finite-support version of `Width.exp_wdepth`. -/
theorem Width.wforces_exp [DecidableEq Ω] (h : Fact [a, b, z] 1) (rtz : run reg b (n + 1) < z)
    (hK : WForces reg n β b K) (hH : WForces reg n α a H) (ltH : ∀ y ∈ H, y < b) :
    WForces reg n (α + ω ^ β) a
      (H ∪ K ∪ insert z ((Finset.range (n + 2)).image (run reg b))) :=
  wforces_exp_of_step reg (Width.exp_wdepth reg n β) h rtz hK hH ltH

/-- Pure exponent form at width `n`: `Width (n+1) a b → WDepth n β b → WDepth n (ω ^ β) a`. -/
theorem Width.wdepth_opow (w : Width reg (n + 1) a b) (hb : WDepth reg n β b) :
    WDepth reg n (ω ^ β) a := by
  simpa only [zero_add] using
    Width.exp_wdepth reg n β 0 a b {a} w hb (WForces.zero reg n a)
      (by simp [w.lt])

/-! ## Direct specializations to Codex's `Depth` and `Forces` (`n = 0`) -/

/-- **General exponent law for `Double` and `Depth`:**
`Double a b → Depth reg β b → Forces reg α a H → (∀ y ∈ H, y < b) → Depth reg (α + ω ^ β) a`. -/
theorem Double.exp_depth (d : Double a b) (hb : Depth reg β b)
    (hH : Forces reg α a H) (ltH : ∀ y ∈ H, y < b) :
    Depth reg (α + ω ^ β) a :=
  (wdepth_zero_iff reg _ a).mp <|
    Width.exp_wdepth reg 0 β α a b H ((double_iff_width reg).mp d)
      ((wdepth_zero_iff reg β b).mpr hb)
      ((wforces_zero_iff reg α a H).mpr hH) ltH

/-- Pure exponent law for `Double`: `Double a b → Depth reg β b → Depth reg (ω ^ β) a`. -/
theorem Double.depth_opow (d : Double a b) (hb : Depth reg β b) :
    Depth reg (ω ^ β) a := by
  simpa only [zero_add] using
    Double.exp_depth reg d hb (Forces.zero reg a) (by simp [d.pin.lt])

/-- Finite-support exponent law for `Double` (`Fact [a, b, z] 1` with `b < w < z`). -/
theorem Double.forces_exp [DecidableEq Ω] (h : Fact [a, b, z] 1) (bw : b < w) (wz : w < z)
    (hK : Forces reg β b K) (hH : Forces reg α a H) (ltH : ∀ y ∈ H, y < b) :
    Forces reg (α + ω ^ β) a (H ∪ K ∪ {w, z}) := by
  let S₀ : Finset Ω := H ∪ K ∪ {w, z}
  have subH : H ⊆ S₀ := fun _ i => Finset.mem_union_left _ (Finset.mem_union_left _ i)
  have subK : K ⊆ S₀ := fun _ i => Finset.mem_union_left _ (Finset.mem_union_right _ i)
  have haS : a ∈ S₀ := subH hH.1
  have hbS : b ∈ S₀ := subK hK.1
  have hwS : w ∈ S₀ := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hzS : z ∈ S₀ := Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  refine ⟨haS, fun g kg => ?_⟩
  have kg' : PosCopy O S₀ g := kg
  have hfac : Fact [g a, g b, g z] 1 := by
    simpa only [List.map_cons, List.map_nil] using
      kg'.2.2 [a, b, z] 1 (by simp [haS, hbS, hzS]) h
  have hd : Double (g a) (g b) :=
    ⟨g z, hfac, fun cov => cov.2 (kg.1 b hbS w hwS bw) (kg.1 w hwS z hzS wz)⟩
  have hgb : Depth reg β (g b) := hK.2 g (posCopy_mono_subset kg subK)
  have hgH : Forces reg α (g a) (H.image g) := hH.image reg (posCopy_mono_subset kg subH)
  have hltg : ∀ y ∈ H.image g, y < g b := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    exact kg.1 u (subH hu) b hbS (ltH u hu)
  exact Double.exp_depth reg hd hgb hgH hltg

/-- Ordinal height consequence of `Double.depth_opow`. -/
theorem Double.height_opow (d : Double a b) (hb : Depth reg β b) (pa : p < a) :
    position p + ω ^ (ω ^ β) ≤ position a :=
  (Double.depth_opow reg d hb).height reg pa

#print axioms wdepth_zero_iff
#print axioms Width.exp_wdepth
#print axioms Width.wforces_exp
#print axioms Double.exp_depth
#print axioms Double.depth_opow
#print axioms Double.forces_exp
#print axioms Double.height_opow

end LogicUnity.CrossRepo.ImageCoreOrdinal
