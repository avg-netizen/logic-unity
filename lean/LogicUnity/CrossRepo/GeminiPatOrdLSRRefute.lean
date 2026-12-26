import LogicUnity.CrossRepo.GeminiPatOrdLSRIncomplete

/-!
# Row 35 (`pattern-order`, §§8–9): Incompleteness of `(D, W, R, T, T⁺, LSR₁)` at Order 3

Completes the syntactic half left open in `LogicUnity.CrossRepo.GeminiPatOrdLSRIncomplete`:
proves `¬ DerivesLSR BStar PStar`, hence `¬ DecidesLSR` and `¬ CN_LSR`.

Together with `PStar_derivesLSR_BStar` and `PStar_not_derivesLSR_plus_BStar` from
`GeminiPatOrdLSRIncomplete`, this settles the Row 35 question for the 1-point `LSR₁`-extended
order-3 pattern calculus `(D, W, R, T, T⁺, LSR₁)`: the pair `(P*, B*)` is semantically equivalent
across every pure and additive presentation (`HasPatCoverTop R PStar γ ↔ HasPatCoverTop R BStar γ`),
satisfies `P* ⊢_{LSR₁} B*`, and satisfies neither `P* ⊢_{LSR₁} B* ⊕ •` nor `B* ⊢_{LSR₁} P*`.

(Added when filed, N:integrate-evening: row 35 itself, a program that compares patterns of order 3, stays open.
Only `N = 3` is treated, and only the rule with one point.)
-/

namespace LogicUnity.CrossRepo.GeminiPatOrdLSRRefute

open LogicUnity.CrossRepo.GeminiPatOrdRefuteAllCN (Pat)
open LogicUnity.CrossRepo.GeminiPatOrdRefuteAllCN.Pat
open LogicUnity.CrossRepo.RoadPatOrdNotCN
open LogicUnity.CrossRepo.GeminiPatOrdLSRIncomplete

/-! ### Part 1: Triangles and Basic Step/LSR Helpers -/

/-- A triangle `(u, v, w)` in a `Pat 3`: `u < v < w`, `u ≤₃ w`, and `v ≤₂ w`. -/
def Tri (S : Pat 3) (u v w : Fin S.size) : Prop :=
  u < v ∧ v < w ∧ S.rel u w = 3 ∧ 2 ≤ S.rel v w

lemma Tri.rel_uv {S : Pat 3} {u v w : Fin S.size} (h : Tri S u v w) : S.rel u v = 3 := by
  rcases h with ⟨huv, hvw, h3, h2⟩
  have hr := S.respect huv.le hvw.le
  have hle := S.le_N u v
  omega

lemma Tri.rel_vx_ge1 {S : Pat 3} {u v w x : Fin S.size} (h : Tri S u v w)
    (hvx : v < x) (hxw : x ≤ w) : 1 ≤ S.rel v x := by
  rcases h with ⟨-, -, -, h2⟩
  rcases hxw.eq_or_lt with rfl | hlt
  · omega
  · have hr := S.respect hvx.le hlt.le
    omega

lemma step_emb_le_iff {S : Pat 3} (sd : StepData S) {x y : Fin S.size} :
    sd.emb x ≤ sd.emb y ↔ x ≤ y :=
  StrictMono.le_iff_le (fun _ _ h => sd.emb_strictMono h)

lemma step_emb_inj {S : Pat 3} (sd : StepData S) {x y : Fin S.size} (h : sd.emb x = sd.emb y) :
    x = y :=
  StrictMono.injective (fun _ _ h => sd.emb_strictMono h) h

lemma step_ins_le_iff {S : Pat 3} (sd : StepData S) {i j : Fin sd.q} :
    sd.ins i ≤ sd.ins j ↔ i ≤ j :=
  StrictMono.le_iff_le (fun _ _ h => sd.ins_lt_ins_iff.mpr h)

lemma step_hY_le {S : Pat 3} (sd : StepData S) {i j : Fin sd.q} (h : i ≤ j) :
    sd.Y i ≤ sd.Y j :=
  StrictMono.monotone (fun _ _ h => sd.hY_mono h) h

/-- Helper: `sd.topVal ≤ 2` always for `Pat 3`. -/
lemma topVal_le_2 {S : Pat 3} (sd : StepData S) : sd.topVal ≤ 2 := by
  have h1 := sd.topVal_le_k_sub
  have h2 := S.le_N sd.a sd.c
  omega

/-- Helper: `2 ≤ sd.stepRel (sd.ins i) (sd.emb v)` forces `sd.d = sd.a`, `S.rel sd.a sd.c = 3`,
`2 ≤ S.rel (sd.Y i) sd.c`, and `2 ≤ S.rel sd.a v`. -/
lemma stepRel_ins_emb_ge2 {S : Pat 3} (sd : StepData S) {i : Fin sd.q} {v : Fin S.size}
    (hdv : sd.d ≤ v) (h2 : 2 ≤ sd.stepRel (sd.ins i) (sd.emb v)) :
    sd.d = sd.a ∧ S.rel sd.a sd.c = 3 ∧ 2 ≤ S.rel (sd.Y i) sd.c ∧ 2 ≤ S.rel sd.a v := by
  rw [sd.stepRel_ins_emb hdv] at h2
  have ht : 2 ≤ sd.topVal := by omega
  have hda : sd.d = sd.a := by
    by_contra hne
    have hlt : sd.a < sd.d := lt_of_le_of_ne sd.had (Ne.symm hne)
    have hsub := sd.topVal_le_h_sub hlt
    have hle := S.le_N sd.a sd.d
    omega
  have hk := sd.topVal_le_k_sub
  have hle := S.le_N sd.a sd.c
  refine ⟨hda, by omega, by omega, ?_⟩
  rw [← hda]; omega

/-- Helper: `sd.stepRel (sd.ins i) (sd.emb v) ≤ 2` when `sd.d ≤ v`. -/
lemma stepRel_ins_emb_le2 {S : Pat 3} (sd : StepData S) {i : Fin sd.q} {v : Fin S.size}
    (hdv : sd.d ≤ v) : sd.stepRel (sd.ins i) (sd.emb v) ≤ 2 := by
  rw [sd.stepRel_ins_emb hdv]
  have := topVal_le_2 sd
  omega

/-- Helper: `sd.stepRel (sd.emb x) (sd.ins j) ≤ 2` when `sd.a ≤ x < sd.d`. -/
lemma stepRel_emb_ins_ge_le2 {S : Pat 3} (sd : StepData S) {x : Fin S.size} {j : Fin sd.q}
    (hax : sd.a ≤ x) (hxd : x < sd.d) : sd.stepRel (sd.emb x) (sd.ins j) ≤ 2 := by
  rw [sd.stepRel_emb_ins_ge hax hxd]
  have := S.le_N sd.a sd.d
  omega

/-- Helper: `2 ≤ sd.stepRel (sd.emb x) (sd.ins j)` (for `sd.a ≤ x < sd.d`) forces
`S.rel sd.a sd.d = 3`, `2 ≤ S.rel sd.a (sd.Y j)`, and `2 ≤ S.rel x sd.d`. -/
lemma stepRel_emb_ins_ge_ge2 {S : Pat 3} (sd : StepData S) {x : Fin S.size} {j : Fin sd.q}
    (hax : sd.a ≤ x) (hxd : x < sd.d) (h2 : 2 ≤ sd.stepRel (sd.emb x) (sd.ins j)) :
    S.rel sd.a sd.d = 3 ∧ 2 ≤ S.rel sd.a (sd.Y j) ∧ 2 ≤ S.rel x sd.d := by
  rw [sd.stepRel_emb_ins_ge hax hxd] at h2
  have := S.le_N sd.a sd.d
  omega

/-! ### Part 2: Individual Invariant Predicates -/

def No3_3 (S : Pat 3) : Prop :=
  ∀ x y z : Fin S.size, x < y → y < z → S.rel x y = 3 → S.rel y z = 3 → False

def TopInLe2 (S : Pat 3) : Prop :=
  ∀ x : Fin S.size, x < S.top → S.rel x S.top ≤ 2

def A0Le1 (S : Pat 3) (a₀ : Fin S.size) : Prop :=
  ∀ y : Fin S.size, a₀ ≤ y → 1 ≤ S.rel a₀ y

def No2AboveA0ToTop (S : Pat 3) (a₀ : Fin S.size) : Prop :=
  ∀ x : Fin S.size, a₀ < x → x < S.top → S.rel x S.top ≤ 1

def NoTriTopLe2 (S : Pat 3) : Prop :=
  ∀ u v w d : Fin S.size, Tri S u v w → w < d → S.rel w d ≤ 1

def TriUniqMid (S : Pat 3) : Prop :=
  ∀ u v w q : Fin S.size, Tri S u v w → v < q → q < w → S.rel q w ≤ 1

def InvH (S : Pat 3) : Prop :=
  ∀ a q c x y : Fin S.size, Tri S a q c → a < x → x < q → q < y →
    1 ≤ S.rel q y → S.rel x y ≤ 1

def BStarAtA0Top (S : Pat 3) (a₀ : Fin S.size) : Prop :=
  ∀ x y z w : Fin S.size, Tri S x y z → z < w → 1 ≤ S.rel z w → 2 ≤ S.rel x w →
    x = a₀ ∧ w = S.top

def TriangleJ (S : Pat 3) (a₀ : Fin S.size) : Prop :=
  ∀ u v w q : Fin S.size, Tri S u v w → v < q → q ≤ w →
    (q = a₀ ∨ (q < a₀ ∧ 2 ≤ S.rel q a₀)) → False

/-- Bundled invariant for stages reachable from `BStar` under `(R, T, T⁺, LSR₁)`. -/
structure Inv (S : Pat 3) (a₀ : Fin S.size) : Prop where
  no33 : No3_3 S
  topLe2 : TopInLe2 S
  a0Le1 : A0Le1 S a₀
  no2Above : No2AboveA0ToTop S a₀
  noTriTop : NoTriTopLe2 S
  uniqMid : TriUniqMid S
  invH : InvH S
  bstarAt : BStarAtA0Top S a₀
  triJ : TriangleJ S a₀

/-- Corollary of `InvH` + `No3_3`: no two triangles satisfy `a ≤ v < q < w < c`. -/
lemma triangleG_inside {S : Pat 3} (h33 : No3_3 S) (hH : InvH S)
    {u v w a q c : Fin S.size} (ht1 : Tri S u v w) (ht2 : Tri S a q c)
    (hav : a ≤ v) (hvq : v < q) (hqw : q < w) (hwc : w < c) : False := by
  rcases hav.eq_or_lt with rfl | hlt
  · exact h33 u a c ht1.1 (ht2.1.trans ht2.2.1) ht1.rel_uv ht2.2.2.1
  · have h1 := ht2.rel_vx_ge1 hqw hwc.le
    have h2 := hH a q c v w ht2 hlt hvq hqw h1
    have := ht1.2.2.2
    omega

/-! ### Part 3: Base Case `BStar` and Basic Closures -/

private lemma tri_BStar_eq {u v w : Fin BStar.size} (ht : Tri BStar u v w) :
    u = ⟨0, by decide⟩ ∧ v = ⟨1, by decide⟩ ∧ w = ⟨2, by decide⟩ := by
  rcases ht with ⟨huv, hvw, h3, h2⟩
  fin_cases u <;> fin_cases v <;> fin_cases w <;>
    (try exact absurd huv (by decide)) <;>
    (try exact absurd hvw (by decide)) <;>
    (try exact absurd h3 (by decide))
  exact ⟨rfl, rfl, rfl⟩

lemma inv_BStar : Inv BStar ⟨0, by decide⟩ where
  no33 x y z hxy hyz h1 h2 := by
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      (try exact absurd hxy (by decide)) <;>
      (try exact absurd hyz (by decide)) <;>
      (try exact absurd h1 (by decide)) <;>
      exact absurd h2 (by decide)
  topLe2 x hx := by
    fin_cases x <;> (try exact absurd hx (by decide)) <;> decide
  a0Le1 y hy := by
    fin_cases y <;> decide
  no2Above x hx1 hx2 := by
    fin_cases x <;> (try exact absurd hx1 (by decide)) <;>
      (try exact absurd hx2 (by decide)) <;> decide
  noTriTop u v w d ht hwd := by
    obtain ⟨rfl, rfl, rfl⟩ := tri_BStar_eq ht
    fin_cases d <;> (try exact absurd hwd (by decide))
    decide
  uniqMid u v w q ht hvq hqw := by
    obtain ⟨rfl, rfl, rfl⟩ := tri_BStar_eq ht
    fin_cases q <;> (try exact absurd hvq (by decide)) <;> exact absurd hqw (by decide)
  invH a q c x y ht hax hxq hqy h1 := by
    obtain ⟨rfl, rfl, rfl⟩ := tri_BStar_eq ht
    have h1' : (0 : ℕ) < x.val := hax
    have h2' : x.val < 1 := hxq
    omega
  bstarAt x y z w ht hzw h1 h2 := by
    obtain ⟨rfl, rfl, rfl⟩ := tri_BStar_eq ht
    fin_cases w <;> (try exact absurd hzw (by decide))
    exact ⟨rfl, rfl⟩
  triJ u v w q ht hvq hqw hq := by
    obtain ⟨rfl, rfl, rfl⟩ := tri_BStar_eq ht
    fin_cases q <;> (try exact absurd hvq (by decide)) <;>
      rcases hq with h | ⟨h, -⟩ <;> exact absurd h (by decide)

lemma no33_step {S : Pat 3} (sd : StepData S) (h33 : No3_3 S) : No3_3 sd.apply := by
  intro x y z hxy hyz h1 h2
  change sd.stepRel x y = 3 at h1
  change sd.stepRel y z = 3 at h2
  rcases sd.classify_spec x with ⟨x₀, rfl⟩ | ⟨ix, rfl⟩ <;>
  rcases sd.classify_spec y with ⟨y₀, rfl⟩ | ⟨iy, rfl⟩ <;>
  rcases sd.classify_spec z with ⟨z₀, rfl⟩ | ⟨iz, rfl⟩
  · rw [sd.stepRel_emb_emb] at h1 h2
    exact h33 x₀ y₀ z₀ (sd.emb_lt_emb_iff.mp hxy) (sd.emb_lt_emb_iff.mp hyz) h1 h2
  · have hxy' := sd.emb_lt_emb_iff.mp hxy
    have hyd := sd.emb_lt_ins_iff.mp hyz
    rw [sd.stepRel_emb_emb] at h1
    by_cases hya : y₀ < sd.a
    · rw [sd.stepRel_emb_ins_lt hya] at h2
      exact h33 x₀ y₀ (sd.Y iz) hxy' (lt_of_lt_of_le hya (sd.hY_lo iz)) h1 h2
    · have := stepRel_emb_ins_ge_le2 sd (j := iz) (le_of_not_gt hya) hyd; omega
  · have hdz := sd.ins_lt_emb_iff.mp hyz
    have := stepRel_ins_emb_le2 sd (i := iy) hdz; omega
  · have hxd := sd.emb_lt_ins_iff.mp hxy
    have hiyz := sd.ins_lt_ins_iff.mp hyz
    rw [sd.stepRel_ins_ins] at h2
    by_cases hxa : x₀ < sd.a
    · rw [sd.stepRel_emb_ins_lt hxa] at h1
      exact h33 x₀ (sd.Y iy) (sd.Y iz) (lt_of_lt_of_le hxa (sd.hY_lo iy)) (sd.hY_mono hiyz) h1 h2
    · have := stepRel_emb_ins_ge_le2 sd (j := iy) (le_of_not_gt hxa) hxd; omega
  · have hdy := sd.ins_lt_emb_iff.mp hxy
    have := stepRel_ins_emb_le2 sd (i := ix) hdy; omega
  · have hdy := sd.ins_lt_emb_iff.mp hxy
    have := stepRel_ins_emb_le2 sd (i := ix) hdy; omega
  · have hdz := sd.ins_lt_emb_iff.mp hyz
    have := stepRel_ins_emb_le2 sd (i := iy) hdz; omega
  · rw [sd.stepRel_ins_ins] at h1 h2
    exact h33 (sd.Y ix) (sd.Y iy) (sd.Y iz) (sd.hY_mono (sd.ins_lt_ins_iff.mp hxy))
      (sd.hY_mono (sd.ins_lt_ins_iff.mp hyz)) h1 h2

lemma no33_lsr {S : Pat 3} (lsd : LSRData S) (h33 : No3_3 S) : No3_3 lsd.apply := by
  intro x y z hxy hyz h1 h2
  change lsd.lsrRel x y = 3 at h1
  change lsd.lsrRel y z = 3 at h2
  rcases lsd.classify_spec x with ⟨x₀, rfl⟩ | rfl | rfl <;>
  rcases lsd.classify_spec y with ⟨y₀, rfl⟩ | rfl | rfl <;>
  rcases lsd.classify_spec z with ⟨z₀, rfl⟩ | rfl | rfl
  · rw [lsd.lsrRel_emb_emb (lsd.emb_lt_emb_iff.mp hxy).le] at h1
    rw [lsd.lsrRel_emb_emb (lsd.emb_lt_emb_iff.mp hyz).le] at h2
    exact h33 x₀ y₀ z₀ (lsd.emb_lt_emb_iff.mp hxy) (lsd.emb_lt_emb_iff.mp hyz) h1 h2
  · have hxy' := lsd.emb_lt_emb_iff.mp hxy
    have hya := lsd.emb_lt_p0_iff.mp hyz
    rw [lsd.lsrRel_emb_emb hxy'.le] at h1
    rw [lsd.lsrRel_emb_p0 hya] at h2
    exact h33 x₀ y₀ lsd.a hxy' hya h1 h2
  · have hxy' := lsd.emb_lt_emb_iff.mp hxy
    have hyu := lsd.emb_lt_dl_iff.mp hyz
    rw [lsd.lsrRel_emb_emb hxy'.le] at h1
    by_cases hya : y₀ < lsd.a
    · rw [lsd.lsrRel_emb_dl_lt hya] at h2
      exact h33 x₀ y₀ lsd.a hxy' hya h1 h2
    · rw [lsd.lsrRel_emb_dl_ge (le_of_not_gt hya) hyu] at h2; omega
  · have hay := lsd.p0_lt_emb_iff.mp hyz
    rw [lsd.lsrRel_p0_emb hay] at h2; omega
  · exact absurd hyz (lt_irrefl _)
  · have hxa := lsd.emb_lt_p0_iff.mp hxy
    rw [lsd.lsrRel_emb_p0 hxa] at h1
    exact h33 x₀ lsd.a lsd.c hxa lsd.hac h1 lsd.h3
  · rw [lsd.lsrRel_dl_emb (lsd.dl_lt_emb_iff.mp hyz)] at h2; omega
  · exact absurd (hyz.trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd hyz (lt_irrefl _)
  · rw [lsd.lsrRel_p0_emb (lsd.p0_lt_emb_iff.mp hxy)] at h1; omega
  · exact absurd (hxy.trans hyz) (lt_irrefl _)
  · rw [lsd.lsrRel_p0_emb (lsd.p0_lt_emb_iff.mp hxy)] at h1; omega
  · exact absurd hxy (lt_irrefl _)
  · exact absurd hxy (lt_irrefl _)
  · exact absurd hxy (lt_irrefl _)
  · rw [lsd.lsrRel_dl_emb (lsd.dl_lt_emb_iff.mp hyz)] at h2; omega
  · exact absurd (hyz.trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd hyz (lt_irrefl _)
  · rw [lsd.lsrRel_dl_emb (lsd.dl_lt_emb_iff.mp hxy)] at h1; omega
  · exact absurd ((hxy.trans hyz).trans lsd.p0_lt_dl) (lt_irrefl _)
  · rw [lsd.lsrRel_dl_emb (lsd.dl_lt_emb_iff.mp hxy)] at h1; omega
  · exact absurd (hxy.trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd (hxy.trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd (hxy.trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd hxy (lt_irrefl _)
  · exact absurd hxy (lt_irrefl _)
  · exact absurd hxy (lt_irrefl _)

lemma topLe2_step {S : Pat 3} (sd : StepData S) (htop : TopInLe2 S) : TopInLe2 sd.apply := by
  intro x hx
  rw [sd.apply_top] at hx ⊢
  change sd.stepRel x (sd.emb S.top) ≤ 2
  rcases sd.classify_spec x with ⟨x₀, rfl⟩ | ⟨ix, rfl⟩
  · rw [sd.stepRel_emb_emb]
    exact htop x₀ (sd.emb_lt_emb_iff.mp hx)
  · exact stepRel_ins_emb_le2 sd (S.le_top sd.d)

lemma topLe2_lsr {S : Pat 3} (lsd : LSRData S) (htop : TopInLe2 S) : TopInLe2 lsd.apply := by
  intro x hx
  rw [lsd.apply_top] at hx ⊢
  change lsd.lsrRel x (lsd.emb S.top) ≤ 2
  rcases lsd.classify_spec x with ⟨x₀, rfl⟩ | rfl | rfl
  · rw [lsd.lsrRel_emb_emb (S.le_top x₀)]
    exact htop x₀ (lsd.emb_lt_emb_iff.mp hx)
  · rw [lsd.lsrRel_p0_emb (S.le_top lsd.a)]; omega
  · rw [lsd.lsrRel_dl_emb (S.le_top lsd.u)]; omega

lemma a0Le1_step {S : Pat 3} (sd : StepData S) {a₀ : Fin S.size} (ha0 : A0Le1 S a₀) :
    A0Le1 sd.apply (sd.emb a₀) := by
  intro y hy
  change 1 ≤ sd.stepRel (sd.emb a₀) y
  rcases sd.classify_spec y with ⟨y₀, rfl⟩ | ⟨iy, rfl⟩
  · rw [sd.stepRel_emb_emb]
    exact ha0 y₀ ((step_emb_le_iff sd).mp hy)
  · have ha0d : a₀ < sd.d := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hy (fun h => by
      have := congrArg sd.classify h; simp [sd.classify_emb, sd.classify_ins] at this))
    have h1ac : 1 ≤ S.rel sd.a sd.c := sd.hk
    have h1ay : 1 ≤ S.rel sd.a (sd.Y iy) := by
      rcases (sd.hY_lo iy).eq_or_lt with heq | hlt
      · rw [← heq, S.refl]; omega
      · have hr := S.respect hlt.le (sd.hY_hi iy).le; omega
    by_cases hlt : a₀ < sd.a
    · rw [sd.stepRel_emb_ins_lt hlt]
      exact ha0 (sd.Y iy) (le_trans hlt.le (sd.hY_lo iy))
    · have hge : sd.a ≤ a₀ := le_of_not_gt hlt
      rw [sd.stepRel_emb_ins_ge hge ha0d]
      have h2ad : 2 ≤ S.rel sd.a sd.d := sd.hh (lt_of_le_of_lt hge ha0d)
      have h1a0d : 1 ≤ S.rel a₀ sd.d := ha0 sd.d ha0d.le
      omega

lemma a0Le1_lsr {S : Pat 3} (lsd : LSRData S) {a₀ : Fin S.size} (ha0 : A0Le1 S a₀) :
    A0Le1 lsd.apply (lsd.emb a₀) := by
  intro y hy
  change 1 ≤ lsd.lsrRel (lsd.emb a₀) y
  rcases lsd.classify_spec y with ⟨y₀, rfl⟩ | rfl | rfl
  · have hle := lsd.emb_strictMono.le_iff_le.mp hy
    rw [lsd.lsrRel_emb_emb hle]
    exact ha0 y₀ hle
  · have hlt : a₀ < lsd.a := lsd.emb_lt_p0_iff.mp (lt_of_le_of_ne hy (fun h => by
      have := congrArg lsd.classify h; simp [lsd.classify_emb, lsd.classify_p0] at this))
    rw [lsd.lsrRel_emb_p0 hlt]
    exact ha0 lsd.a hlt.le
  · have hlt : a₀ < lsd.u := lsd.emb_lt_dl_iff.mp (lt_of_le_of_ne hy (fun h => by
      have := congrArg lsd.classify h; simp [lsd.classify_emb, lsd.classify_dl] at this))
    by_cases ha : a₀ < lsd.a
    · rw [lsd.lsrRel_emb_dl_lt ha]
      exact ha0 lsd.a ha.le
    · rw [lsd.lsrRel_emb_dl_ge (le_of_not_gt ha) hlt]
      have := ha0 lsd.u hlt.le
      omega

lemma no2Above_step {S : Pat 3} (sd : StepData S) {a₀ : Fin S.size}
    (htop : TopInLe2 S) (hno2 : No2AboveA0ToTop S a₀) :
    No2AboveA0ToTop sd.apply (sd.emb a₀) := by
  intro x hx1 hx2
  rw [sd.apply_top] at hx2 ⊢
  change sd.stepRel x (sd.emb S.top) ≤ 1
  rcases sd.classify_spec x with ⟨x₀, rfl⟩ | ⟨ix, rfl⟩
  · rw [sd.stepRel_emb_emb]
    exact hno2 x₀ (sd.emb_lt_emb_iff.mp hx1) (sd.emb_lt_emb_iff.mp hx2)
  · have ha0d : a₀ < sd.d := sd.emb_lt_ins_iff.mp hx1
    rw [sd.stepRel_ins_emb (S.le_top sd.d)]
    rcases (S.le_top sd.d).eq_or_lt with hdt | hdt
    · have had : sd.a < sd.d := lt_of_lt_of_le sd.hac (hdt ▸ S.le_top sd.c)
      have hsub := sd.topVal_le_h_sub had
      have hle := htop sd.a (hdt ▸ had)
      rw [hdt] at hsub; omega
    · have := hno2 sd.d ha0d hdt; omega

lemma no2Above_lsr {S : Pat 3} (lsd : LSRData S) {a₀ : Fin S.size}
    (hno2 : No2AboveA0ToTop S a₀) :
    No2AboveA0ToTop lsd.apply (lsd.emb a₀) := by
  intro x hx1 hx2
  rw [lsd.apply_top] at hx2 ⊢
  change lsd.lsrRel x (lsd.emb S.top) ≤ 1
  rcases lsd.classify_spec x with ⟨x₀, rfl⟩ | rfl | rfl
  · rw [lsd.lsrRel_emb_emb (S.le_top x₀)]
    exact hno2 x₀ (lsd.emb_lt_emb_iff.mp hx1) (lsd.emb_lt_emb_iff.mp hx2)
  · have ha0a : a₀ < lsd.a := lsd.emb_lt_p0_iff.mp hx1
    have hat : lsd.a < S.top := lt_of_lt_of_le (lsd.hac.trans lsd.hcd) (S.le_top lsd.d)
    rw [lsd.lsrRel_p0_emb (S.le_top lsd.a)]
    have := hno2 lsd.a ha0a hat; omega
  · rw [lsd.lsrRel_dl_emb (S.le_top lsd.u)]; omega

/-! ### Part 4: Triangle Classification under `LSRData` and `StepData` -/

lemma lsr_no_new_tri {S : Pat 3} (lsd : LSRData S) (h33 : No3_3 S)
    {u v w : Fin (S.size + 2)} (ht : Tri lsd.apply u v w) :
    ∃ u₀ v₀ w₀, u = lsd.emb u₀ ∧ v = lsd.emb v₀ ∧ w = lsd.emb w₀ ∧ Tri S u₀ v₀ w₀ := by
  rcases ht with ⟨huv, hvw, h3, h2⟩
  change lsd.lsrRel u w = 3 at h3
  change 2 ≤ lsd.lsrRel v w at h2
  rcases lsd.classify_spec u with ⟨u₀, rfl⟩ | rfl | rfl <;>
  rcases lsd.classify_spec v with ⟨v₀, rfl⟩ | rfl | rfl <;>
  rcases lsd.classify_spec w with ⟨w₀, rfl⟩ | rfl | rfl
  · have huv' := lsd.emb_lt_emb_iff.mp huv
    have hvw' := lsd.emb_lt_emb_iff.mp hvw
    rw [lsd.lsrRel_emb_emb (huv'.trans hvw').le] at h3
    rw [lsd.lsrRel_emb_emb hvw'.le] at h2
    exact ⟨u₀, v₀, w₀, rfl, rfl, rfl, huv', hvw', h3, h2⟩
  · have hua := lsd.emb_lt_p0_iff.mp (huv.trans hvw)
    rw [lsd.lsrRel_emb_p0 hua] at h3
    exact absurd (h33 u₀ lsd.a lsd.c hua lsd.hac h3 lsd.h3) id
  · have huu := lsd.emb_lt_dl_iff.mp (huv.trans hvw)
    by_cases hua : u₀ < lsd.a
    · rw [lsd.lsrRel_emb_dl_lt hua] at h3
      exact absurd (h33 u₀ lsd.a lsd.c hua lsd.hac h3 lsd.h3) id
    · rw [lsd.lsrRel_emb_dl_ge (le_of_not_gt hua) huu] at h3; omega
  · have hua := lsd.emb_lt_p0_iff.mp huv
    have haw := lsd.p0_lt_emb_iff.mp hvw
    rw [lsd.lsrRel_emb_emb (lt_of_lt_of_le hua haw).le] at h3
    rw [lsd.lsrRel_p0_emb haw] at h2
    have h3ua : S.rel u₀ lsd.a = 3 := by
      rcases haw.eq_or_lt with rfl | hlt
      · exact h3
      · have hr := S.respect hua.le hlt.le; have hle := S.le_N u₀ lsd.a; omega
    exact absurd (h33 u₀ lsd.a lsd.c hua lsd.hac h3ua lsd.h3) id
  · exact absurd hvw (lt_irrefl _)
  · have hua := lsd.emb_lt_p0_iff.mp huv
    rw [lsd.lsrRel_emb_dl_lt hua] at h3
    exact absurd (h33 u₀ lsd.a lsd.c hua lsd.hac h3 lsd.h3) id
  · rw [lsd.lsrRel_dl_emb (lsd.dl_lt_emb_iff.mp hvw)] at h2; omega
  · exact absurd (hvw.trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd hvw (lt_irrefl _)
  · rw [lsd.lsrRel_p0_emb (lsd.p0_lt_emb_iff.mp (huv.trans hvw))] at h3; omega
  · exact absurd (huv.trans hvw) (lt_irrefl _)
  · have hav := lsd.p0_lt_emb_iff.mp huv
    have hvu := lsd.emb_lt_dl_iff.mp hvw
    rw [lsd.lsrRel_emb_dl_ge hav hvu] at h2; omega
  · exact absurd huv (lt_irrefl _)
  · exact absurd huv (lt_irrefl _)
  · exact absurd huv (lt_irrefl _)
  · rw [lsd.lsrRel_dl_emb (lsd.dl_lt_emb_iff.mp hvw)] at h2; omega
  · exact absurd (hvw.trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd hvw (lt_irrefl _)
  · rw [lsd.lsrRel_dl_emb (lsd.dl_lt_emb_iff.mp (huv.trans hvw))] at h3; omega
  · exact absurd ((huv.trans hvw).trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd (huv.trans hvw) (lt_irrefl _)
  · exact absurd (huv.trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd (huv.trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd (huv.trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd huv (lt_irrefl _)
  · exact absurd huv (lt_irrefl _)
  · exact absurd huv (lt_irrefl _)

lemma step_tri_cases {S : Pat 3} (sd : StepData S) (h33 : No3_3 S)
    {u v w : Fin (S.size + sd.q)} (ht : Tri sd.apply u v w) :
    (∃ u₀ v₀ w₀, u = sd.emb u₀ ∧ v = sd.emb v₀ ∧ w = sd.emb w₀ ∧ Tri S u₀ v₀ w₀) ∨
    (∃ iu iv iw, u = sd.ins iu ∧ v = sd.ins iv ∧ w = sd.ins iw ∧
      Tri S (sd.Y iu) (sd.Y iv) (sd.Y iw)) ∨
    (∃ u₀ v₀ iw, u = sd.emb u₀ ∧ v = sd.emb v₀ ∧ w = sd.ins iw ∧
      u₀ < v₀ ∧ v₀ < sd.a ∧ Tri S u₀ v₀ (sd.Y iw)) ∨
    (∃ u₀ iv iw, u = sd.emb u₀ ∧ v = sd.ins iv ∧ w = sd.ins iw ∧
      u₀ < sd.a ∧ Tri S u₀ (sd.Y iv) (sd.Y iw)) := by
  rcases ht with ⟨huv, hvw, h3, h2⟩
  change sd.stepRel u w = 3 at h3
  change 2 ≤ sd.stepRel v w at h2
  rcases sd.classify_spec u with ⟨u₀, rfl⟩ | ⟨iu, rfl⟩ <;>
  rcases sd.classify_spec v with ⟨v₀, rfl⟩ | ⟨iv, rfl⟩ <;>
  rcases sd.classify_spec w with ⟨w₀, rfl⟩ | ⟨iw, rfl⟩
  · -- OO
    rw [sd.stepRel_emb_emb] at h3 h2
    exact .inl ⟨u₀, v₀, w₀, rfl, rfl, rfl,
      sd.emb_lt_emb_iff.mp huv, sd.emb_lt_emb_iff.mp hvw, h3, h2⟩
  · -- OI
    have huv' := sd.emb_lt_emb_iff.mp huv
    have hvd := sd.emb_lt_ins_iff.mp hvw
    have hud := huv'.trans hvd
    by_cases hua : u₀ < sd.a
    · rw [sd.stepRel_emb_ins_lt hua] at h3
      by_cases hva : v₀ < sd.a
      · rw [sd.stepRel_emb_ins_lt hva] at h2
        exact .inr (.inr (.inl ⟨u₀, v₀, iw, rfl, rfl, rfl, huv', hva,
          huv', lt_of_lt_of_le hva (sd.hY_lo iw), h3, h2⟩))
      · obtain ⟨h3ad, h2ay, _⟩ := stepRel_emb_ins_ge_ge2 sd (le_of_not_gt hva) hvd h2
        have h3ua : S.rel u₀ sd.a = 3 := by
          rcases (sd.hY_lo iw).eq_or_lt with heq | hlt
          · rwa [heq]
          · have hr := S.respect hua.le hlt.le; have hle := S.le_N u₀ sd.a; omega
        exact absurd (h33 u₀ sd.a sd.d hua (lt_of_le_of_lt (le_of_not_gt hva) hvd) h3ua h3ad) id
    · have := stepRel_emb_ins_ge_le2 sd (j := iw) (le_of_not_gt hua) hud; omega
  · -- OIO: impossible
    have hud := sd.emb_lt_ins_iff.mp huv
    have hdw := sd.ins_lt_emb_iff.mp hvw
    obtain ⟨hda, h3ac, _, h2aw⟩ := stepRel_ins_emb_ge2 sd hdw h2
    rw [sd.stepRel_emb_emb] at h3
    have hua : u₀ < sd.a := hda ▸ hud
    have h3ua : S.rel u₀ sd.a = 3 := by
      rcases (hda ▸ hdw : sd.a ≤ w₀).eq_or_lt with rfl | hlt
      · exact h3
      · have hr := S.respect hua.le hlt.le; have hle := S.le_N u₀ sd.a; omega
    exact absurd (h33 u₀ sd.a sd.c hua sd.hac h3ua h3ac) id
  · -- OII
    have hud := sd.emb_lt_ins_iff.mp huv
    have hvw' := sd.ins_lt_ins_iff.mp hvw
    rw [sd.stepRel_ins_ins] at h2
    by_cases hua : u₀ < sd.a
    · rw [sd.stepRel_emb_ins_lt hua] at h3
      exact .inr (.inr (.inr ⟨u₀, iv, iw, rfl, rfl, rfl, hua,
        lt_of_lt_of_le hua (sd.hY_lo iv), sd.hY_mono hvw', h3, h2⟩))
    · have := stepRel_emb_ins_ge_le2 sd (j := iw) (le_of_not_gt hua) hud; omega
  · -- IOO: impossible
    have := stepRel_ins_emb_le2 sd (i := iu) (sd.ins_lt_emb_iff.mp (huv.trans hvw)); omega
  · -- IOI: impossible
    have hdv := sd.ins_lt_emb_iff.mp huv
    have hvd := sd.emb_lt_ins_iff.mp hvw
    exact absurd (lt_of_le_of_lt hdv hvd) (lt_irrefl _)
  · -- IIO: impossible
    have := stepRel_ins_emb_le2 sd (i := iu) (sd.ins_lt_emb_iff.mp (huv.trans hvw)); omega
  · -- II
    rw [sd.stepRel_ins_ins] at h3 h2
    exact .inr (.inl ⟨iu, iv, iw, rfl, rfl, rfl,
      sd.hY_mono (sd.ins_lt_ins_iff.mp huv), sd.hY_mono (sd.ins_lt_ins_iff.mp hvw), h3, h2⟩)

/-! ### Part 5: Closures of `NoTriTopLe2`, `TriUniqMid`, and `InvH` -/

lemma noTriTop_lsr {S : Pat 3} (lsd : LSRData S) (h33 : No3_3 S) (hnt : NoTriTopLe2 S) :
    NoTriTopLe2 lsd.apply := by
  intro u v w d ht hwd
  obtain ⟨u₀, v₀, w₀, rfl, rfl, rfl, ht₀⟩ := lsr_no_new_tri lsd h33 ht
  change lsd.lsrRel (lsd.emb w₀) d ≤ 1
  rcases lsd.classify_spec d with ⟨d₀, rfl⟩ | rfl | rfl
  · have hwd₀ := lsd.emb_lt_emb_iff.mp hwd
    rw [lsd.lsrRel_emb_emb hwd₀.le]
    exact hnt u₀ v₀ w₀ d₀ ht₀ hwd₀
  · have hwa := lsd.emb_lt_p0_iff.mp hwd
    rw [lsd.lsrRel_emb_p0 hwa]
    exact hnt u₀ v₀ w₀ lsd.a ht₀ hwa
  · have hwu := lsd.emb_lt_dl_iff.mp hwd
    by_cases hwa : w₀ < lsd.a
    · rw [lsd.lsrRel_emb_dl_lt hwa]
      exact hnt u₀ v₀ w₀ lsd.a ht₀ hwa
    · rw [lsd.lsrRel_emb_dl_ge (le_of_not_gt hwa) hwu]; omega

lemma noTriTop_step {S : Pat 3} (sd : StepData S) (h33 : No3_3 S) (hnt : NoTriTopLe2 S) :
    NoTriTopLe2 sd.apply := by
  intro u v w d ht hwd
  change sd.stepRel w d ≤ 1
  rcases step_tri_cases sd h33 ht with
    ⟨u₀, v₀, w₀, rfl, rfl, rfl, ht₀⟩ |
    ⟨iu, iv, iw, rfl, rfl, rfl, ht₀⟩ |
    ⟨u₀, v₀, iw, rfl, rfl, rfl, -, -, ht₀⟩ |
    ⟨u₀, iv, iw, rfl, rfl, rfl, -, ht₀⟩
  · -- OO
    rcases sd.classify_spec d with ⟨d₀, rfl⟩ | ⟨id, rfl⟩
    · rw [sd.stepRel_emb_emb]
      exact hnt u₀ v₀ w₀ d₀ ht₀ (sd.emb_lt_emb_iff.mp hwd)
    · have hwd' := sd.emb_lt_ins_iff.mp hwd
      by_cases hwa : w₀ < sd.a
      · rw [sd.stepRel_emb_ins_lt hwa]
        exact hnt u₀ v₀ w₀ (sd.Y id) ht₀ (lt_of_lt_of_le hwa (sd.hY_lo id))
      · rw [sd.stepRel_emb_ins_ge (le_of_not_gt hwa) hwd']
        have := hnt u₀ v₀ w₀ sd.d ht₀ hwd'; omega
  · -- II
    rcases sd.classify_spec d with ⟨d₀, rfl⟩ | ⟨id, rfl⟩
    · rw [sd.stepRel_ins_emb (sd.ins_lt_emb_iff.mp hwd)]
      have := hnt (sd.Y iu) (sd.Y iv) (sd.Y iw) sd.c ht₀ (sd.hY_hi iw); omega
    · rw [sd.stepRel_ins_ins]
      exact hnt (sd.Y iu) (sd.Y iv) (sd.Y iw) (sd.Y id) ht₀ (sd.hY_mono (sd.ins_lt_ins_iff.mp hwd))
  · -- OI
    rcases sd.classify_spec d with ⟨d₀, rfl⟩ | ⟨id, rfl⟩
    · rw [sd.stepRel_ins_emb (sd.ins_lt_emb_iff.mp hwd)]
      have := hnt u₀ v₀ (sd.Y iw) sd.c ht₀ (sd.hY_hi iw); omega
    · rw [sd.stepRel_ins_ins]
      exact hnt u₀ v₀ (sd.Y iw) (sd.Y id) ht₀ (sd.hY_mono (sd.ins_lt_ins_iff.mp hwd))
  · -- OII
    rcases sd.classify_spec d with ⟨d₀, rfl⟩ | ⟨id, rfl⟩
    · rw [sd.stepRel_ins_emb (sd.ins_lt_emb_iff.mp hwd)]
      have := hnt u₀ (sd.Y iv) (sd.Y iw) sd.c ht₀ (sd.hY_hi iw); omega
    · rw [sd.stepRel_ins_ins]
      exact hnt u₀ (sd.Y iv) (sd.Y iw) (sd.Y id) ht₀ (sd.hY_mono (sd.ins_lt_ins_iff.mp hwd))

lemma uniqMid_lsr {S : Pat 3} (lsd : LSRData S) (h33 : No3_3 S) (hnt : NoTriTopLe2 S)
    (hum : TriUniqMid S) : TriUniqMid lsd.apply := by
  intro u v w q ht hvq hqw
  obtain ⟨u₀, v₀, w₀, rfl, rfl, rfl, ht₀⟩ := lsr_no_new_tri lsd h33 ht
  change lsd.lsrRel q (lsd.emb w₀) ≤ 1
  rcases lsd.classify_spec q with ⟨q₀, rfl⟩ | rfl | rfl
  · have hqw₀ := lsd.emb_lt_emb_iff.mp hqw
    rw [lsd.lsrRel_emb_emb hqw₀.le]
    exact hum u₀ v₀ w₀ q₀ ht₀ (lsd.emb_lt_emb_iff.mp hvq) hqw₀
  · have hva := lsd.emb_lt_p0_iff.mp hvq
    have haw := lsd.p0_lt_emb_iff.mp hqw
    rw [lsd.lsrRel_p0_emb haw]
    rcases haw.eq_or_lt with rfl | hlt
    · have := hnt u₀ v₀ lsd.a lsd.c ht₀ lsd.hac; rw [lsd.h3] at this; omega
    · have := hum u₀ v₀ w₀ lsd.a ht₀ hva hlt; omega
  · rw [lsd.lsrRel_dl_emb (lsd.dl_lt_emb_iff.mp hqw)]; omega

lemma uniqMid_step {S : Pat 3} (sd : StepData S) (h33 : No3_3 S) (hnt : NoTriTopLe2 S)
    (hum : TriUniqMid S) : TriUniqMid sd.apply := by
  intro u v w q ht hvq hqw
  change sd.stepRel q w ≤ 1
  by_contra hgt
  have h2 : 2 ≤ sd.stepRel q w := by omega
  rcases step_tri_cases sd h33 ht with
    ⟨u₀, v₀, w₀, rfl, rfl, rfl, ht₀⟩ |
    ⟨iu, iv, iw, rfl, rfl, rfl, ht₀⟩ |
    ⟨u₀, v₀, iw, rfl, rfl, rfl, -, hva, ht₀⟩ |
    ⟨u₀, iv, iw, rfl, rfl, rfl, -, ht₀⟩
  · -- OO
    rcases sd.classify_spec q with ⟨q₀, rfl⟩ | ⟨iq, rfl⟩
    · rw [sd.stepRel_emb_emb] at h2
      have := hum u₀ v₀ w₀ q₀ ht₀ (sd.emb_lt_emb_iff.mp hvq) (sd.emb_lt_emb_iff.mp hqw); omega
    · have hvd := sd.emb_lt_ins_iff.mp hvq
      have hdw := sd.ins_lt_emb_iff.mp hqw
      obtain ⟨hda, h3ac, -, h2aw⟩ := stepRel_ins_emb_ge2 sd hdw h2
      have hva' : v₀ < sd.a := hda ▸ hvd
      have haw' : sd.a ≤ w₀ := hda ▸ hdw
      rcases haw'.eq_or_lt with rfl | hlt
      · have := hnt u₀ v₀ sd.a sd.c ht₀ sd.hac; omega
      · have := hum u₀ v₀ w₀ sd.a ht₀ hva' hlt; omega
  · -- II
    rcases sd.classify_spec q with ⟨q₀, rfl⟩ | ⟨iq, rfl⟩
    · exact absurd (lt_of_le_of_lt (sd.ins_lt_emb_iff.mp hvq) (sd.emb_lt_ins_iff.mp hqw)) (lt_irrefl _)
    · rw [sd.stepRel_ins_ins] at h2
      have := hum (sd.Y iu) (sd.Y iv) (sd.Y iw) (sd.Y iq) ht₀
        (sd.hY_mono (sd.ins_lt_ins_iff.mp hvq)) (sd.hY_mono (sd.ins_lt_ins_iff.mp hqw)); omega
  · -- OI
    rcases sd.classify_spec q with ⟨q₀, rfl⟩ | ⟨iq, rfl⟩
    · have hvq' := sd.emb_lt_emb_iff.mp hvq
      have hqd := sd.emb_lt_ins_iff.mp hqw
      by_cases hqa : q₀ < sd.a
      · rw [sd.stepRel_emb_ins_lt hqa] at h2
        have := hum u₀ v₀ (sd.Y iw) q₀ ht₀ hvq' (lt_of_lt_of_le hqa (sd.hY_lo iw)); omega
      · obtain ⟨h3ad, h2ay, -⟩ := stepRel_emb_ins_ge_ge2 sd (le_of_not_gt hqa) hqd h2
        rcases (sd.hY_lo iw).eq_or_lt with heq | hlt
        · have := hnt u₀ v₀ (sd.Y iw) sd.d ht₀ (heq ▸ lt_of_le_of_lt (le_of_not_gt hqa) hqd)
          rw [← heq] at this; omega
        · have := hum u₀ v₀ (sd.Y iw) sd.a ht₀ hva hlt; omega
    · rw [sd.stepRel_ins_ins] at h2
      have := hum u₀ v₀ (sd.Y iw) (sd.Y iq) ht₀
        (lt_of_lt_of_le hva (sd.hY_lo iq)) (sd.hY_mono (sd.ins_lt_ins_iff.mp hqw)); omega
  · -- OII
    rcases sd.classify_spec q with ⟨q₀, rfl⟩ | ⟨iq, rfl⟩
    · exact absurd (lt_of_le_of_lt (sd.ins_lt_emb_iff.mp hvq) (sd.emb_lt_ins_iff.mp hqw)) (lt_irrefl _)
    · rw [sd.stepRel_ins_ins] at h2
      have := hum u₀ (sd.Y iv) (sd.Y iw) (sd.Y iq) ht₀
        (sd.hY_mono (sd.ins_lt_ins_iff.mp hvq)) (sd.hY_mono (sd.ins_lt_ins_iff.mp hqw)); omega

lemma invH_lsr {S : Pat 3} (lsd : LSRData S) (h33 : No3_3 S) (hH : InvH S) :
    InvH lsd.apply := by
  intro a q c x y ht hax hxq hqy h1
  obtain ⟨a₀, q₀, c₀, rfl, rfl, rfl, ht₀⟩ := lsr_no_new_tri lsd h33 ht
  change 1 ≤ lsd.lsrRel (lsd.emb q₀) y at h1
  change lsd.lsrRel x y ≤ 1
  by_contra hgt
  have h2 : 2 ≤ lsd.lsrRel x y := by omega
  rcases lsd.classify_spec x with ⟨x₀, rfl⟩ | rfl | rfl <;>
  rcases lsd.classify_spec y with ⟨y₀, rfl⟩ | rfl | rfl
  · -- emb, emb
    have hax₀ := lsd.emb_lt_emb_iff.mp hax
    have hxq₀ := lsd.emb_lt_emb_iff.mp hxq
    have hqy₀ := lsd.emb_lt_emb_iff.mp hqy
    rw [lsd.lsrRel_emb_emb hqy₀.le] at h1
    rw [lsd.lsrRel_emb_emb (hxq₀.trans hqy₀).le] at h2
    have := hH a₀ q₀ c₀ x₀ y₀ ht₀ hax₀ hxq₀ hqy₀ h1; omega
  · -- emb, p0
    have hax₀ := lsd.emb_lt_emb_iff.mp hax
    have hxq₀ := lsd.emb_lt_emb_iff.mp hxq
    have hqa := lsd.emb_lt_p0_iff.mp hqy
    rw [lsd.lsrRel_emb_p0 hqa] at h1
    rw [lsd.lsrRel_emb_p0 (hxq₀.trans hqa)] at h2
    have := hH a₀ q₀ c₀ x₀ lsd.a ht₀ hax₀ hxq₀ hqa h1; omega
  · -- emb, dl
    have hax₀ := lsd.emb_lt_emb_iff.mp hax
    have hxq₀ := lsd.emb_lt_emb_iff.mp hxq
    have hqu := lsd.emb_lt_dl_iff.mp hqy
    by_cases hxa : x₀ < lsd.a
    · rw [lsd.lsrRel_emb_dl_lt hxa] at h2
      rcases lt_trichotomy q₀ lsd.a with hqa | rfl | haq
      · rw [lsd.lsrRel_emb_dl_lt hqa] at h1
        have := hH a₀ q₀ c₀ x₀ lsd.a ht₀ hax₀ hxq₀ hqa h1; omega
      · exact h33 a₀ lsd.a lsd.c ht₀.1 lsd.hac ht₀.rel_uv lsd.h3
      · rw [lsd.lsrRel_emb_dl_ge haq.le hqu] at h1
        have := hH a₀ q₀ c₀ lsd.a lsd.u ht₀ (hax₀.trans hxa) haq hqu (by omega)
        have := lsd.h2; omega
    · rw [lsd.lsrRel_emb_dl_ge (le_of_not_gt hxa) (hxq₀.trans hqu)] at h2; omega
  · -- p0, emb
    have haa := lsd.emb_lt_p0_iff.mp hax
    have haq := lsd.p0_lt_emb_iff.mp hxq
    have hqy₀ := lsd.emb_lt_emb_iff.mp hqy
    rw [lsd.lsrRel_emb_emb hqy₀.le] at h1
    rw [lsd.lsrRel_p0_emb (haq.trans hqy₀.le)] at h2
    rcases haq.eq_or_lt with rfl | hlt
    · exact h33 a₀ lsd.a lsd.c ht₀.1 lsd.hac ht₀.rel_uv lsd.h3
    · have := hH a₀ q₀ c₀ lsd.a y₀ ht₀ haa hlt hqy₀ h1; omega
  · exact absurd (hxq.trans hqy) (lt_irrefl _)
  · -- p0, dl
    have haa := lsd.emb_lt_p0_iff.mp hax
    have haq := lsd.p0_lt_emb_iff.mp hxq
    have hqu := lsd.emb_lt_dl_iff.mp hqy
    rw [lsd.lsrRel_emb_dl_ge haq hqu] at h1
    rcases haq.eq_or_lt with rfl | hlt
    · exact h33 a₀ lsd.a lsd.c ht₀.1 lsd.hac ht₀.rel_uv lsd.h3
    · have := hH a₀ q₀ c₀ lsd.a lsd.u ht₀ haa hlt hqu (by omega)
      have := lsd.h2; omega
  · rw [lsd.lsrRel_dl_emb (lsd.dl_lt_emb_iff.mp (hxq.trans hqy))] at h2; omega
  · exact absurd ((hxq.trans hqy).trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd (hxq.trans hqy) (lt_irrefl _)

lemma invH_step {S : Pat 3} (sd : StepData S) (h33 : No3_3 S) (hH : InvH S) :
    InvH sd.apply := by
  intro a q c x y ht hax hxq hqy h1
  change 1 ≤ sd.stepRel q y at h1
  change sd.stepRel x y ≤ 1
  by_contra hgt
  have h2 : 2 ≤ sd.stepRel x y := by omega
  rcases step_tri_cases sd h33 ht with
    ⟨a₀, q₀, c₀, rfl, rfl, rfl, ht₀⟩ |
    ⟨ia, iq, ic, rfl, rfl, rfl, ht₀⟩ |
    ⟨a₀, q₀, ic, rfl, rfl, rfl, -, hqa, ht₀⟩ |
    ⟨a₀, iq, ic, rfl, rfl, rfl, haa, ht₀⟩
  · -- OO
    rcases sd.classify_spec x with ⟨x₀, rfl⟩ | ⟨ix, rfl⟩ <;>
    rcases sd.classify_spec y with ⟨y₀, rfl⟩ | ⟨iy, rfl⟩
    · rw [sd.stepRel_emb_emb] at h1 h2
      have := hH a₀ q₀ c₀ x₀ y₀ ht₀ (sd.emb_lt_emb_iff.mp hax)
        (sd.emb_lt_emb_iff.mp hxq) (sd.emb_lt_emb_iff.mp hqy) h1; omega
    · have hax₀ := sd.emb_lt_emb_iff.mp hax
      have hxq₀ := sd.emb_lt_emb_iff.mp hxq
      have hqd := sd.emb_lt_ins_iff.mp hqy
      by_cases hxa : x₀ < sd.a
      · rw [sd.stepRel_emb_ins_lt hxa] at h2
        rcases lt_trichotomy q₀ sd.a with hqa' | rfl | haq'
        · rw [sd.stepRel_emb_ins_lt hqa'] at h1
          have := hH a₀ q₀ c₀ x₀ (sd.Y iy) ht₀ hax₀ hxq₀ (lt_of_lt_of_le hqa' (sd.hY_lo iy)) h1
          omega
        · rw [sd.stepRel_emb_ins_ge le_rfl hqd] at h1
          rcases (sd.hY_lo iy).eq_or_lt with heq | hlt
          · have h2qd : 2 ≤ S.rel sd.a sd.d := sd.hh hqd
            have h2xd : 2 ≤ S.rel x₀ sd.d := by
              have ht := S.trans hxq₀.le hqd.le; rw [← heq] at h2; omega
            have := hH a₀ sd.a c₀ x₀ sd.d ht₀ hax₀ hxq₀ hqd (by omega); omega
          · have := hH a₀ sd.a c₀ x₀ (sd.Y iy) ht₀ hax₀ hxq₀ hlt (by omega); omega
        · rw [sd.stepRel_emb_ins_ge haq'.le hqd] at h1
          have h2ad : 2 ≤ S.rel sd.a sd.d := sd.hh (haq'.trans hqd)
          have := hH a₀ q₀ c₀ sd.a sd.d ht₀ (hax₀.trans hxa) haq' hqd (by omega); omega
      · have hax_ge : sd.a ≤ x₀ := le_of_not_gt hxa
        obtain ⟨-, -, h2xd⟩ := stepRel_emb_ins_ge_ge2 sd hax_ge (hxq₀.trans hqd) h2
        rw [sd.stepRel_emb_ins_ge (hax_ge.trans hxq₀.le) hqd] at h1
        have := hH a₀ q₀ c₀ x₀ sd.d ht₀ hax₀ hxq₀ hqd (by omega); omega
    · have had := sd.emb_lt_ins_iff.mp hax
      have hdq := sd.ins_lt_emb_iff.mp hxq
      have hqy₀ := sd.emb_lt_emb_iff.mp hqy
      rw [sd.stepRel_emb_emb] at h1
      obtain ⟨hda, h3ac, -, h2ay⟩ := stepRel_ins_emb_ge2 sd (hdq.trans hqy₀.le) h2
      have haa' : a₀ < sd.a := hda ▸ had
      have haq' : sd.a ≤ q₀ := hda ▸ hdq
      rcases haq'.eq_or_lt with rfl | hlt
      · exact h33 a₀ sd.a sd.c ht₀.1 sd.hac ht₀.rel_uv h3ac
      · have := hH a₀ q₀ c₀ sd.a y₀ ht₀ haa' hlt hqy₀ h1; omega
    · exact absurd (lt_of_le_of_lt (sd.ins_lt_emb_iff.mp hxq) (sd.emb_lt_ins_iff.mp hqy)) (lt_irrefl _)
  · -- II
    rcases sd.classify_spec x with ⟨x₀, rfl⟩ | ⟨ix, rfl⟩
    · exact absurd (lt_of_le_of_lt (sd.ins_lt_emb_iff.mp hax) (sd.emb_lt_ins_iff.mp hxq)) (lt_irrefl _)
    · have hax' := sd.hY_mono (sd.ins_lt_ins_iff.mp hax)
      have hxq' := sd.hY_mono (sd.ins_lt_ins_iff.mp hxq)
      rcases sd.classify_spec y with ⟨y₀, rfl⟩ | ⟨iy, rfl⟩
      · have hdy := sd.ins_lt_emb_iff.mp hqy
        rw [sd.stepRel_ins_emb hdy] at h1
        obtain ⟨-, -, h2xc, -⟩ := stepRel_ins_emb_ge2 sd hdy h2
        have := hH (sd.Y ia) (sd.Y iq) (sd.Y ic) (sd.Y ix) sd.c ht₀
          hax' hxq' (sd.hY_hi iq) (by omega); omega
      · rw [sd.stepRel_ins_ins] at h1 h2
        have := hH (sd.Y ia) (sd.Y iq) (sd.Y ic) (sd.Y ix) (sd.Y iy) ht₀
          hax' hxq' (sd.hY_mono (sd.ins_lt_ins_iff.mp hqy)) h1; omega
  · -- OI
    rcases sd.classify_spec x with ⟨x₀, rfl⟩ | ⟨ix, rfl⟩
    · have hax₀ := sd.emb_lt_emb_iff.mp hax
      have hxq₀ := sd.emb_lt_emb_iff.mp hxq
      have hxa : x₀ < sd.a := hxq₀.trans hqa
      rcases sd.classify_spec y with ⟨y₀, rfl⟩ | ⟨iy, rfl⟩
      · rw [sd.stepRel_emb_emb] at h1 h2
        have := hH a₀ q₀ (sd.Y ic) x₀ y₀ ht₀ hax₀ hxq₀ (sd.emb_lt_emb_iff.mp hqy) h1; omega
      · rw [sd.stepRel_emb_ins_lt hqa] at h1
        rw [sd.stepRel_emb_ins_lt hxa] at h2
        have := hH a₀ q₀ (sd.Y ic) x₀ (sd.Y iy) ht₀ hax₀ hxq₀
          (lt_of_lt_of_le hqa (sd.hY_lo iy)) h1; omega
    · exact absurd (lt_of_le_of_lt (sd.had.trans (sd.ins_lt_emb_iff.mp hxq)) hqa) (lt_irrefl _)
  · -- OII
    rcases sd.classify_spec y with ⟨y₀, rfl⟩ | ⟨iy, rfl⟩
    · -- y = emb y₀
      have hdy := sd.ins_lt_emb_iff.mp hqy
      rw [sd.stepRel_ins_emb hdy] at h1
      have h1top : 1 ≤ sd.topVal := by omega
      have h1qc : 1 ≤ S.rel (sd.Y iq) sd.c := by omega
      have h1dy : 1 ≤ S.rel sd.d y₀ := by omega
      have h2ac : 2 ≤ S.rel sd.a sd.c := by have := sd.topVal_le_k_sub; omega
      rcases sd.classify_spec x with ⟨x₀, rfl⟩ | ⟨ix, rfl⟩
      · have hax₀ := sd.emb_lt_emb_iff.mp hax
        have hxd := sd.emb_lt_ins_iff.mp hxq
        rw [sd.stepRel_emb_emb] at h2
        rcases (sd.hY_lo iq).eq_or_lt with heq | hlt
        · rcases sd.had.eq_or_lt with hda | had
          · have hxq₀ : x₀ < sd.Y iq := by rw [← heq, hda]; exact hxd
            have hqy₀ : sd.Y iq ≤ y₀ := by rw [← heq, hda]; exact hdy
            rcases hqy₀.eq_or_lt with rfl | hqylt
            · have h2xc : 2 ≤ S.rel x₀ sd.c := by
                have ht' := S.trans hxq₀.le (sd.hY_hi iq).le; rw [heq] at h2ac; omega
              have := hH a₀ (sd.Y iq) (sd.Y ic) x₀ sd.c ht₀ hax₀ hxq₀ (sd.hY_hi iq) h1qc; omega
            · have h1qy : 1 ≤ S.rel (sd.Y iq) y₀ := by rw [← heq, hda]; exact h1dy
              have := hH a₀ (sd.Y iq) (sd.Y ic) x₀ y₀ ht₀ hax₀ hxq₀ hqylt h1qy; omega
          · have h3ad : S.rel sd.a sd.d = 3 := by
              have := sd.topVal_le_h_sub had; have := S.le_N sd.a sd.d; omega
            have h3aq : S.rel a₀ sd.a = 3 := by rw [heq]; exact ht₀.rel_uv
            exact h33 a₀ sd.a sd.d haa had h3aq h3ad
        · have := hH a₀ (sd.Y iq) (sd.Y ic) sd.a sd.c ht₀ haa hlt (sd.hY_hi iq) h1qc; omega
      · obtain ⟨-, -, h2xc, -⟩ := stepRel_ins_emb_ge2 sd hdy h2
        have hxq' := sd.hY_mono (sd.ins_lt_ins_iff.mp hxq)
        have := hH a₀ (sd.Y iq) (sd.Y ic) (sd.Y ix) sd.c ht₀
          (lt_of_lt_of_le haa (sd.hY_lo ix)) hxq' (sd.hY_hi iq) h1qc; omega
    · -- y = ins iy
      have hqy' := sd.hY_mono (sd.ins_lt_ins_iff.mp hqy)
      rw [sd.stepRel_ins_ins] at h1
      rcases sd.classify_spec x with ⟨x₀, rfl⟩ | ⟨ix, rfl⟩
      · have hax₀ := sd.emb_lt_emb_iff.mp hax
        have hxd := sd.emb_lt_ins_iff.mp hxq
        by_cases hxa : x₀ < sd.a
        · rw [sd.stepRel_emb_ins_lt hxa] at h2
          have := hH a₀ (sd.Y iq) (sd.Y ic) x₀ (sd.Y iy) ht₀
            hax₀ (lt_of_lt_of_le hxa (sd.hY_lo iq)) hqy' h1; omega
        · obtain ⟨h3ad, h2ay, -⟩ := stepRel_emb_ins_ge_ge2 sd (le_of_not_gt hxa) hxd h2
          rcases (sd.hY_lo iq).eq_or_lt with heq | hlt
          · have h3aq : S.rel a₀ sd.a = 3 := by rw [heq]; exact ht₀.rel_uv
            exact h33 a₀ sd.a sd.d haa (lt_of_le_of_lt (le_of_not_gt hxa) hxd) h3aq h3ad
          · have := hH a₀ (sd.Y iq) (sd.Y ic) sd.a (sd.Y iy) ht₀ haa hlt hqy' h1; omega
      · rw [sd.stepRel_ins_ins] at h2
        have := hH a₀ (sd.Y iq) (sd.Y ic) (sd.Y ix) (sd.Y iy) ht₀
          (lt_of_lt_of_le haa (sd.hY_lo ix)) (sd.hY_mono (sd.ins_lt_ins_iff.mp hxq)) hqy' h1; omega

/-! ### Part 6: Closures of `BStarAtA0Top` and `TriangleJ`, and Main Incompleteness Theorems -/

lemma bstarAt_lsr {S : Pat 3} (lsd : LSRData S) {a₀ : Fin S.size} (hI : Inv S a₀) :
    BStarAtA0Top lsd.apply (lsd.emb a₀) := by
  intro x y z w ht hzw h1 h2
  obtain ⟨x₀, y₀, z₀, rfl, rfl, rfl, ht₀⟩ := lsr_no_new_tri lsd hI.no33 ht
  rw [lsd.apply_top]
  change 1 ≤ lsd.lsrRel (lsd.emb z₀) w at h1
  change 2 ≤ lsd.lsrRel (lsd.emb x₀) w at h2
  rcases lsd.classify_spec w with ⟨w₀, rfl⟩ | rfl | rfl
  · have hzw₀ := lsd.emb_lt_emb_iff.mp hzw
    rw [lsd.lsrRel_emb_emb hzw₀.le] at h1
    rw [lsd.lsrRel_emb_emb (ht₀.1.trans (ht₀.2.1.trans hzw₀)).le] at h2
    obtain ⟨hx, hw⟩ := hI.bstarAt x₀ y₀ z₀ w₀ ht₀ hzw₀ h1 h2
    exact ⟨congrArg lsd.emb hx, congrArg lsd.emb hw⟩
  · have hza := lsd.emb_lt_p0_iff.mp hzw
    rw [lsd.lsrRel_emb_p0 hza] at h1
    rw [lsd.lsrRel_emb_p0 (ht₀.1.trans (ht₀.2.1.trans hza))] at h2
    obtain ⟨-, ha_top⟩ := hI.bstarAt x₀ y₀ z₀ lsd.a ht₀ hza h1 h2
    have hlt : lsd.a < S.top := lt_of_lt_of_le (lsd.hac.trans lsd.hcd) (S.le_top lsd.d)
    exact absurd ha_top (ne_of_lt hlt)
  · have hzu := lsd.emb_lt_dl_iff.mp hzw
    by_cases hza : z₀ < lsd.a
    · rw [lsd.lsrRel_emb_dl_lt hza] at h1
      rw [lsd.lsrRel_emb_dl_lt (ht₀.1.trans (ht₀.2.1.trans hza))] at h2
      obtain ⟨-, ha_top⟩ := hI.bstarAt x₀ y₀ z₀ lsd.a ht₀ hza h1 h2
      have hlt : lsd.a < S.top := lt_of_lt_of_le (lsd.hac.trans lsd.hcd) (S.le_top lsd.d)
      exact absurd ha_top (ne_of_lt hlt)
    · have haz : lsd.a ≤ z₀ := le_of_not_gt hza
      rw [lsd.lsrRel_emb_dl_ge haz hzu] at h1
      by_cases hxa : x₀ < lsd.a
      · rw [lsd.lsrRel_emb_dl_lt hxa] at h2
        have h2xu : 2 ≤ S.rel x₀ lsd.u := by
          have ht' := S.trans hxa.le lsd.hau; have := lsd.h2; omega
        obtain ⟨rfl, hu_top⟩ := hI.bstarAt x₀ y₀ z₀ lsd.u ht₀ hzu (by omega) h2xu
        have hat : lsd.a < S.top := lt_of_lt_of_le (lsd.hac.trans lsd.hcd) (S.le_top lsd.d)
        have hno2 := hI.no2Above lsd.a hxa hat
        have := lsd.h2; rw [hu_top] at this; omega
      · rw [lsd.lsrRel_emb_dl_ge (le_of_not_gt hxa) (ht₀.1.trans (ht₀.2.1.trans hzu))] at h2; omega

lemma bstarAt_step {S : Pat 3} (sd : StepData S) {a₀ : Fin S.size} (hI : Inv S a₀) :
    BStarAtA0Top sd.apply (sd.emb a₀) := by
  intro x y z w ht hzw h1 h2
  rw [sd.apply_top]
  change 1 ≤ sd.stepRel z w at h1
  change 2 ≤ sd.stepRel x w at h2
  rcases step_tri_cases sd hI.no33 ht with
    ⟨x₀, y₀, z₀, rfl, rfl, rfl, ht₀⟩ |
    ⟨ix, iy, iz, rfl, rfl, rfl, ht₀⟩ |
    ⟨x₀, y₀, iz, rfl, rfl, rfl, -, hya, ht₀⟩ |
    ⟨x₀, iy, iz, rfl, rfl, rfl, hxa, ht₀⟩
  · -- OO
    rcases sd.classify_spec w with ⟨w₀, rfl⟩ | ⟨iw, rfl⟩
    · rw [sd.stepRel_emb_emb] at h1 h2
      obtain ⟨hx, hw⟩ := hI.bstarAt x₀ y₀ z₀ w₀ ht₀ (sd.emb_lt_emb_iff.mp hzw) h1 h2
      exact ⟨congrArg sd.emb hx, congrArg sd.emb hw⟩
    · have hzd := sd.emb_lt_ins_iff.mp hzw
      by_cases hxa' : x₀ < sd.a
      · rw [sd.stepRel_emb_ins_lt hxa'] at h2
        by_cases hza' : z₀ < sd.a
        · rw [sd.stepRel_emb_ins_lt hza'] at h1
          obtain ⟨-, htop⟩ := hI.bstarAt x₀ y₀ z₀ (sd.Y iw) ht₀
            (lt_of_lt_of_le hza' (sd.hY_lo iw)) h1 h2
          exact absurd htop (ne_of_lt (lt_of_lt_of_le (sd.hY_hi iw) (S.le_top sd.c)))
        · have haz : sd.a ≤ z₀ := le_of_not_gt hza'
          rw [sd.stepRel_emb_ins_ge haz hzd] at h1
          have h2ad : 2 ≤ S.rel sd.a sd.d := sd.hh (lt_of_le_of_lt haz hzd)
          have h1zd : 1 ≤ S.rel z₀ sd.d := by omega
          rcases haz.eq_or_lt with rfl | haz_lt
          · have := hI.noTriTop x₀ y₀ sd.a sd.d ht₀ hzd; omega
          · have h2az : 2 ≤ S.rel sd.a z₀ := by
              have hr := S.respect haz_lt.le hzd.le; omega
            rcases lt_trichotomy sd.a y₀ with hay | rfl | hya'
            · have := hI.invH x₀ y₀ z₀ sd.a z₀ ht₀ hxa' hay ht₀.2.1 (by have := ht₀.2.2.2; omega)
              omega
            · have h2xd : 2 ≤ S.rel x₀ sd.d := by
                have ht' := S.trans ht₀.1.le (ht₀.2.1.trans hzd).le
                have h3xy := ht₀.rel_uv; omega
              obtain ⟨rfl, hd_top⟩ := hI.bstarAt x₀ sd.a z₀ sd.d ht₀ hzd h1zd h2xd
              have hat : sd.a < S.top := hd_top ▸ (ht₀.2.1.trans hzd)
              have hno2 := hI.no2Above sd.a hxa' hat
              rw [hd_top] at h2ad; omega
            · have := hI.uniqMid x₀ y₀ z₀ sd.a ht₀ hya' haz_lt; omega
      · have hax : sd.a ≤ x₀ := le_of_not_gt hxa'
        obtain ⟨h3ad, -, h2xd⟩ := stepRel_emb_ins_ge_ge2 sd hax (ht₀.1.trans (ht₀.2.1.trans hzd)) h2
        rw [sd.stepRel_emb_ins_ge (hax.trans (ht₀.1.trans ht₀.2.1).le) hzd] at h1
        obtain ⟨-, hd_top⟩ := hI.bstarAt x₀ y₀ z₀ sd.d ht₀ hzd (by omega) h2xd
        have hat : sd.a < S.top := hd_top ▸ lt_of_le_of_lt hax (ht₀.1.trans (ht₀.2.1.trans hzd))
        have htop2 := hI.topLe2 sd.a hat
        rw [hd_top] at h3ad; omega
  · -- II
    rcases sd.classify_spec w with ⟨w₀, rfl⟩ | ⟨iw, rfl⟩
    · have hdw := sd.ins_lt_emb_iff.mp hzw
      rw [sd.stepRel_ins_emb hdw] at h1
      obtain ⟨-, h3ac, h2xc, -⟩ := stepRel_ins_emb_ge2 sd hdw h2
      obtain ⟨-, hc_top⟩ := hI.bstarAt (sd.Y ix) (sd.Y iy) (sd.Y iz) sd.c ht₀ (sd.hY_hi iz)
        (by omega) h2xc
      have htop2 := hI.topLe2 sd.a (hc_top ▸ sd.hac)
      rw [hc_top] at h3ac; omega
    · rw [sd.stepRel_ins_ins] at h1 h2
      obtain ⟨-, htop⟩ := hI.bstarAt (sd.Y ix) (sd.Y iy) (sd.Y iz) (sd.Y iw) ht₀
        (sd.hY_mono (sd.ins_lt_ins_iff.mp hzw)) h1 h2
      exact absurd htop (ne_of_lt (lt_of_lt_of_le (sd.hY_hi iw) (S.le_top sd.c)))
  · -- OI
    rcases sd.classify_spec w with ⟨w₀, rfl⟩ | ⟨iw, rfl⟩
    · have hdw := sd.ins_lt_emb_iff.mp hzw
      rw [sd.stepRel_ins_emb hdw] at h1
      have h2ac : 2 ≤ S.rel sd.a sd.c := by have := sd.topVal_le_k_sub; omega
      have h1zc : 1 ≤ S.rel (sd.Y iz) sd.c := by omega
      rcases (sd.hY_lo iz).eq_or_lt with heq | hlt
      · have := hI.noTriTop x₀ y₀ (sd.Y iz) sd.c ht₀ (sd.hY_hi iz)
        rw [← heq] at this; omega
      · have h2az : 2 ≤ S.rel sd.a (sd.Y iz) := by
          have hr := S.respect hlt.le (sd.hY_hi iz).le; omega
        have := hI.uniqMid x₀ y₀ (sd.Y iz) sd.a ht₀ hya hlt; omega
    · rw [sd.stepRel_ins_ins] at h1
      rw [sd.stepRel_emb_ins_lt (ht₀.1.trans hya)] at h2
      obtain ⟨-, htop⟩ := hI.bstarAt x₀ y₀ (sd.Y iz) (sd.Y iw) ht₀
        (sd.hY_mono (sd.ins_lt_ins_iff.mp hzw)) h1 h2
      exact absurd htop (ne_of_lt (lt_of_lt_of_le (sd.hY_hi iw) (S.le_top sd.c)))
  · -- OII
    rcases sd.classify_spec w with ⟨w₀, rfl⟩ | ⟨iw, rfl⟩
    · have hdw := sd.ins_lt_emb_iff.mp hzw
      rw [sd.stepRel_ins_emb hdw] at h1
      have h1top : 1 ≤ sd.topVal := by omega
      have h1zc : 1 ≤ S.rel (sd.Y iz) sd.c := by omega
      have h2ac : 2 ≤ S.rel sd.a sd.c := by have := sd.topVal_le_k_sub; omega
      rcases (sd.hY_lo iy).eq_or_lt with heq | hlt
      · rcases sd.had.eq_or_lt with hda | had
        · have h2xc : 2 ≤ S.rel x₀ sd.c := by
            have ht' := S.trans hxa.le sd.hac.le
            have h3xy : S.rel x₀ sd.a = 3 := by rw [heq]; exact ht₀.rel_uv
            omega
          obtain ⟨rfl, hc_top⟩ := hI.bstarAt x₀ (sd.Y iy) (sd.Y iz) sd.c ht₀ (sd.hY_hi iz) h1zc h2xc
          have hno2 := hI.no2Above sd.a hxa (hc_top ▸ sd.hac)
          rw [hc_top] at h2ac; omega
        · have h3ad : S.rel sd.a sd.d = 3 := by
            have := sd.topVal_le_h_sub had; have := S.le_N sd.a sd.d; omega
          have h3xy : S.rel x₀ sd.a = 3 := by rw [heq]; exact ht₀.rel_uv
          exact absurd (hI.no33 x₀ sd.a sd.d hxa had h3xy h3ad) id
      · have h1yc : 1 ≤ S.rel (sd.Y iy) sd.c := by
          have ht' := S.trans ht₀.2.1.le (sd.hY_hi iz).le; have := ht₀.2.2.2; omega
        have := hI.invH x₀ (sd.Y iy) (sd.Y iz) sd.a sd.c ht₀ hxa hlt (sd.hY_hi iy) h1yc
        omega
    · rw [sd.stepRel_ins_ins] at h1
      rw [sd.stepRel_emb_ins_lt hxa] at h2
      obtain ⟨-, htop⟩ := hI.bstarAt x₀ (sd.Y iy) (sd.Y iz) (sd.Y iw) ht₀
        (sd.hY_mono (sd.ins_lt_ins_iff.mp hzw)) h1 h2
      exact absurd htop (ne_of_lt (lt_of_lt_of_le (sd.hY_hi iw) (S.le_top sd.c)))

lemma triJ_lsr {S : Pat 3} (lsd : LSRData S) {a₀ : Fin S.size} (hI : Inv S a₀) :
    TriangleJ lsd.apply (lsd.emb a₀) := by
  intro u v w q ht hvq hqw hq
  obtain ⟨u₀, v₀, w₀, rfl, rfl, rfl, ht₀⟩ := lsr_no_new_tri lsd hI.no33 ht
  rcases lsd.classify_spec q with ⟨q₀, rfl⟩ | rfl | rfl
  · have hvq₀ := lsd.emb_lt_emb_iff.mp hvq
    have hqw₀ := lsd.emb_strictMono.le_iff_le.mp hqw
    rcases hq with heq | ⟨hlt, h2⟩
    · exact hI.triJ u₀ v₀ w₀ q₀ ht₀ hvq₀ hqw₀ (.inl (lsd.emb_strictMono.injective heq))
    · have hlt₀ := lsd.emb_lt_emb_iff.mp hlt
      change 2 ≤ lsd.lsrRel (lsd.emb q₀) (lsd.emb a₀) at h2
      rw [lsd.lsrRel_emb_emb hlt₀.le] at h2
      exact hI.triJ u₀ v₀ w₀ q₀ ht₀ hvq₀ hqw₀ (.inr ⟨hlt₀, h2⟩)
  · have hva := lsd.emb_lt_p0_iff.mp hvq
    have haw : lsd.a ≤ w₀ := lsd.p0_lt_emb_iff.mp (lt_of_le_of_ne hqw (fun h => by
      have := congrArg lsd.classify h; simp [lsd.classify_p0, lsd.classify_emb] at this))
    rcases hq with heq | ⟨hlt, h2⟩
    · have := congrArg lsd.classify heq; simp [lsd.classify_p0, lsd.classify_emb] at this
    · have haa : lsd.a ≤ a₀ := lsd.p0_lt_emb_iff.mp hlt
      change 2 ≤ lsd.lsrRel lsd.p0 (lsd.emb a₀) at h2
      rw [lsd.lsrRel_p0_emb haa] at h2
      rcases haa.eq_or_lt with rfl | hlt'
      · exact hI.triJ u₀ v₀ w₀ lsd.a ht₀ hva haw (.inl rfl)
      · exact hI.triJ u₀ v₀ w₀ lsd.a ht₀ hva haw (.inr ⟨hlt', by omega⟩)
  · rcases hq with heq | ⟨hlt, h2⟩
    · have := congrArg lsd.classify heq; simp [lsd.classify_dl, lsd.classify_emb] at this
    · change 2 ≤ lsd.lsrRel lsd.dl (lsd.emb a₀) at h2
      rw [lsd.lsrRel_dl_emb (lsd.dl_lt_emb_iff.mp hlt)] at h2; omega

lemma triJ_step {S : Pat 3} (sd : StepData S) {a₀ : Fin S.size} (hI : Inv S a₀) :
    TriangleJ sd.apply (sd.emb a₀) := by
  intro u v w q ht hvq hqw hq
  rcases sd.classify_spec q with ⟨q₀, rfl⟩ | ⟨jq, rfl⟩
  · -- Case Q1: q = emb q₀
    have hq₀ : q₀ = a₀ ∨ (q₀ < a₀ ∧ 2 ≤ S.rel q₀ a₀) := by
      rcases hq with heq | ⟨hlt, h2⟩
      · exact .inl (step_emb_inj sd heq)
      · change 2 ≤ sd.stepRel (sd.emb q₀) (sd.emb a₀) at h2
        rw [sd.stepRel_emb_emb] at h2
        exact .inr ⟨sd.emb_lt_emb_iff.mp hlt, h2⟩
    rcases step_tri_cases sd hI.no33 ht with
      ⟨u₀, v₀, w₀, rfl, rfl, rfl, ht₀⟩ |
      ⟨iu, iv, iw, rfl, rfl, rfl, -⟩ |
      ⟨u₀, v₀, iw, rfl, rfl, rfl, -, hva, ht₀⟩ |
      ⟨u₀, iv, iw, rfl, rfl, rfl, -, -⟩
    · exact hI.triJ u₀ v₀ w₀ q₀ ht₀ (sd.emb_lt_emb_iff.mp hvq)
        ((step_emb_le_iff sd).mp hqw) hq₀
    · have h1 := sd.ins_lt_emb_iff.mp hvq
      have h2 := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hqw (fun h => by
        have := congrArg sd.classify h; simp [sd.classify_emb, sd.classify_ins] at this))
      exact lt_irrefl _ (lt_of_le_of_lt h1 h2)
    · have hvq₀ := sd.emb_lt_emb_iff.mp hvq
      have hqd := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hqw (fun h => by
        have := congrArg sd.classify h; simp [sd.classify_emb, sd.classify_ins] at this))
      rcases le_or_gt q₀ (sd.Y iw) with hle | hgt
      · exact hI.triJ u₀ v₀ (sd.Y iw) q₀ ht₀ hvq₀ hle hq₀
      · have had : sd.a < sd.d := lt_of_le_of_lt (sd.hY_lo iw) (hgt.trans hqd)
        have h2ad : 2 ≤ S.rel sd.a sd.d := sd.hh had
        have h2aa0 : sd.a = a₀ ∨ (sd.a < a₀ ∧ 2 ≤ S.rel sd.a a₀) := by
          rcases hq₀ with rfl | ⟨hqlt, h2qa0⟩
          · have haa0 : sd.a < q₀ := lt_of_le_of_lt (sd.hY_lo iw) hgt
            have h1a0d : 1 ≤ S.rel q₀ sd.d := hI.a0Le1 sd.d hqd.le
            have hr := S.respect haa0.le hqd.le
            exact .inr ⟨haa0, by omega⟩
          · have haa0 : sd.a < a₀ := (lt_of_le_of_lt (sd.hY_lo iw) hgt).trans hqlt
            rcases lt_trichotomy sd.d a₀ with hda0 | rfl | ha0d
            · have h1qd : 1 ≤ S.rel q₀ sd.d := by
                have hr := S.respect hqd.le hda0.le; omega
              have h2aq : 2 ≤ S.rel sd.a q₀ := by
                have hr := S.respect (lt_of_le_of_lt (sd.hY_lo iw) hgt).le hqd.le; omega
              have h2aa : 2 ≤ S.rel sd.a a₀ := by
                have ht' := S.trans (lt_of_le_of_lt (sd.hY_lo iw) hgt).le hqlt.le; omega
              exact .inr ⟨haa0, h2aa⟩
            · exact .inr ⟨haa0, h2ad⟩
            · have h1a0d : 1 ≤ S.rel a₀ sd.d := hI.a0Le1 sd.d ha0d.le
              have hr := S.respect haa0.le ha0d.le
              exact .inr ⟨haa0, by omega⟩
        exact hI.triJ u₀ v₀ (sd.Y iw) sd.a ht₀ hva (sd.hY_lo iw) h2aa0
    · have h1 := sd.ins_lt_emb_iff.mp hvq
      have h2 := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hqw (fun h => by
        have := congrArg sd.classify h; simp [sd.classify_emb, sd.classify_ins] at this))
      exact lt_irrefl _ (lt_of_le_of_lt h1 h2)
  · -- Case Q2: q = ins jq
    rcases hq with heq | ⟨hlt, h2⟩
    · have := congrArg sd.classify heq; simp [sd.classify_ins, sd.classify_emb] at this
    · have hda0 := sd.ins_lt_emb_iff.mp hlt
      change 2 ≤ sd.stepRel (sd.ins jq) (sd.emb a₀) at h2
      obtain ⟨hda, h3ac, h2qc, h2aa0⟩ := stepRel_ins_emb_ge2 sd hda0 h2
      have ha_cond : sd.a = a₀ ∨ (sd.a < a₀ ∧ 2 ≤ S.rel sd.a a₀) := by
        rcases (hda ▸ hda0 : sd.a ≤ a₀).eq_or_lt with rfl | hlt'
        · exact .inl rfl
        · exact .inr ⟨hlt', h2aa0⟩
      rcases step_tri_cases sd hI.no33 ht with
        ⟨u₀, v₀, w₀, rfl, rfl, rfl, ht₀⟩ |
        ⟨iu, iv, iw, rfl, rfl, rfl, ht₀⟩ |
        ⟨u₀, v₀, iw, rfl, rfl, rfl, -, hva, ht₀⟩ |
        ⟨u₀, iv, iw, rfl, rfl, rfl, -, ht₀⟩
      · have hvd := sd.emb_lt_ins_iff.mp hvq
        have hdw := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hqw (fun h => by
          have := congrArg sd.classify h; simp [sd.classify_ins, sd.classify_emb] at this))
        exact hI.triJ u₀ v₀ w₀ sd.a ht₀ (hda ▸ hvd) (hda ▸ hdw) ha_cond
      · have hvq' := sd.hY_mono (sd.ins_lt_ins_iff.mp hvq)
        have hqw' : sd.Y jq ≤ sd.Y iw := step_hY_le sd ((step_ins_le_iff sd).mp hqw)
        rcases hqw'.eq_or_lt with heq | hlt'
        · have := hI.noTriTop (sd.Y iu) (sd.Y iv) (sd.Y iw) sd.c ht₀ (sd.hY_hi iw)
          rw [← heq] at this; omega
        · have ht2 : Tri S sd.a (sd.Y jq) sd.c :=
            ⟨lt_of_le_of_lt (sd.hY_lo iv) hvq', sd.hY_hi jq, h3ac, h2qc⟩
          exact triangleG_inside hI.no33 hI.invH ht₀ ht2 (sd.hY_lo iv) hvq' hlt' (sd.hY_hi iw)
      · exact hI.triJ u₀ v₀ (sd.Y iw) sd.a ht₀ hva (sd.hY_lo iw) ha_cond
      · have hvq' := sd.hY_mono (sd.ins_lt_ins_iff.mp hvq)
        have hqw' : sd.Y jq ≤ sd.Y iw := step_hY_le sd ((step_ins_le_iff sd).mp hqw)
        rcases hqw'.eq_or_lt with heq | hlt'
        · have := hI.noTriTop u₀ (sd.Y iv) (sd.Y iw) sd.c ht₀ (sd.hY_hi iw)
          rw [← heq] at this; omega
        · have ht2 : Tri S sd.a (sd.Y jq) sd.c :=
            ⟨lt_of_le_of_lt (sd.hY_lo iv) hvq', sd.hY_hi jq, h3ac, h2qc⟩
          exact triangleG_inside hI.no33 hI.invH ht₀ ht2 (sd.hY_lo iv) hvq' hlt' (sd.hY_hi iw)

lemma inv_step {S : Pat 3} (sd : StepData S) {a₀ : Fin S.size} (hI : Inv S a₀) :
    Inv sd.apply (sd.emb a₀) where
  no33 := no33_step sd hI.no33
  topLe2 := topLe2_step sd hI.topLe2
  a0Le1 := a0Le1_step sd hI.a0Le1
  no2Above := no2Above_step sd hI.topLe2 hI.no2Above
  noTriTop := noTriTop_step sd hI.no33 hI.noTriTop
  uniqMid := uniqMid_step sd hI.no33 hI.noTriTop hI.uniqMid
  invH := invH_step sd hI.no33 hI.invH
  bstarAt := bstarAt_step sd hI
  triJ := triJ_step sd hI

lemma inv_lsr {S : Pat 3} (lsd : LSRData S) {a₀ : Fin S.size} (hI : Inv S a₀) :
    Inv lsd.apply (lsd.emb a₀) where
  no33 := no33_lsr lsd hI.no33
  topLe2 := topLe2_lsr lsd hI.topLe2
  a0Le1 := a0Le1_lsr lsd hI.a0Le1
  no2Above := no2Above_lsr lsd hI.no2Above
  noTriTop := noTriTop_lsr lsd hI.no33 hI.noTriTop
  uniqMid := uniqMid_lsr lsd hI.no33 hI.noTriTop hI.uniqMid
  invH := invH_lsr lsd hI.no33 hI.invH
  bstarAt := bstarAt_lsr lsd hI
  triJ := triJ_lsr lsd hI

lemma stageLSR_BStar_inv {S : Pat 3} (hS : StageLSR BStar S) : ∃ a₀ : Fin S.size, Inv S a₀ := by
  induction hS with
  | refl => exact ⟨⟨0, by decide⟩, inv_BStar⟩
  | step _ sd ih =>
    obtain ⟨a₀, hI⟩ := ih
    exact ⟨sd.emb a₀, inv_step sd hI⟩
  | lsr _ lsd ih =>
    obtain ⟨a₀, hI⟩ := ih
    exact ⟨lsd.emb a₀, inv_lsr lsd hI⟩

/-- **Syntactic half (`B* ⊬_{LSR₁} P*`)**: no `(D, W, R, T, T⁺, LSR₁)` derivation from `B*`
reaches `P*`. -/
theorem BStar_not_derivesLSR_PStar : ¬ DerivesLSR BStar PStar := by
  intro hd
  obtain ⟨S, hS, f, hf_mono, hf_rel⟩ := derivesLSR_iff_covered.mp hd
  obtain ⟨a₀, hI⟩ := stageLSR_BStar_inv hS
  have hlt01 : f ⟨0, by decide⟩ < f ⟨1, by decide⟩ := hf_mono (by decide)
  have hlt12 : f ⟨1, by decide⟩ < f ⟨2, by decide⟩ := hf_mono (by decide)
  have hlt23 : f ⟨2, by decide⟩ < f ⟨3, by decide⟩ := hf_mono (by decide)
  have hlt34 : f ⟨3, by decide⟩ < f ⟨4, by decide⟩ := hf_mono (by decide)
  have hlt45 : f ⟨4, by decide⟩ < f ⟨5, by decide⟩ := hf_mono (by decide)
  have hlt46 : f ⟨4, by decide⟩ < f ⟨6, by decide⟩ := hf_mono (by decide)
  have hlt15 : f ⟨1, by decide⟩ < f ⟨5, by decide⟩ := hf_mono (by decide)
  have hlt25 : f ⟨2, by decide⟩ < f ⟨5, by decide⟩ := hf_mono (by decide)
  have h3_24 : S.rel (f ⟨2, by decide⟩) (f ⟨4, by decide⟩) = 3 := by
    have h1 := hf_rel (i := ⟨2, by decide⟩) (j := ⟨4, by decide⟩) (by decide)
    have h2 := S.le_N (f ⟨2, by decide⟩) (f ⟨4, by decide⟩)
    change 3 ≤ S.rel _ _ at h1; omega
  have h2_34 : 2 ≤ S.rel (f ⟨3, by decide⟩) (f ⟨4, by decide⟩) :=
    hf_rel (i := ⟨3, by decide⟩) (j := ⟨4, by decide⟩) (by decide)
  have h1_46 : 1 ≤ S.rel (f ⟨4, by decide⟩) (f ⟨6, by decide⟩) :=
    hf_rel (i := ⟨4, by decide⟩) (j := ⟨6, by decide⟩) (by decide)
  have h2_26 : 2 ≤ S.rel (f ⟨2, by decide⟩) (f ⟨6, by decide⟩) :=
    hf_rel (i := ⟨2, by decide⟩) (j := ⟨6, by decide⟩) (by decide)
  have h3_05 : S.rel (f ⟨0, by decide⟩) (f ⟨5, by decide⟩) = 3 := by
    have h1 := hf_rel (i := ⟨0, by decide⟩) (j := ⟨5, by decide⟩) (by decide)
    have h2 := S.le_N (f ⟨0, by decide⟩) (f ⟨5, by decide⟩)
    change 3 ≤ S.rel _ _ at h1; omega
  have h2_15 : 2 ≤ S.rel (f ⟨1, by decide⟩) (f ⟨5, by decide⟩) :=
    hf_rel (i := ⟨1, by decide⟩) (j := ⟨5, by decide⟩) (by decide)
  have htri_B : Tri S (f ⟨2, by decide⟩) (f ⟨3, by decide⟩) (f ⟨4, by decide⟩) :=
    ⟨hlt23, hlt34, h3_24, h2_34⟩
  obtain ⟨hf2_eq, -⟩ := hI.bstarAt _ _ _ _ htri_B hlt46 h1_46 h2_26
  have htri_P : Tri S (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) (f ⟨5, by decide⟩) :=
    ⟨hlt01, hlt15, h3_05, h2_15⟩
  exact hI.triJ _ _ _ _ htri_P hlt12 hlt25.le (.inl hf2_eq)

/-- `B* ⊬_{LSR₁} P* ⊕ •`: immediate corollary of `BStar_not_derivesLSR_PStar`. -/
theorem BStar_not_derivesLSR_plus_PStar : ¬ DerivesLSR BStar (plus PStar) :=
  fun h => BStar_not_derivesLSR_PStar (derivesLSR_of_plus h)

/-- Full undecided-pair theorem for `(D, W, R, T, T⁺, LSR₁)` at order 3:
`P* ⊢_{LSR₁} B*`, `P* ⊬_{LSR₁} B* ⊕ •`, and `B* ⊬_{LSR₁} P*`. -/
theorem PStar_BStar_undecided_LSR :
    DerivesLSR PStar BStar ∧ ¬ DerivesLSR PStar (plus BStar) ∧ ¬ DerivesLSR BStar PStar :=
  ⟨PStar_derivesLSR_BStar, PStar_not_derivesLSR_plus_BStar, BStar_not_derivesLSR_PStar⟩

/-- **Incompleteness of `(D, W, R, T, T⁺, LSR₁)` at order 3**: the pair `(P*, B*)` is left
undecided. -/
theorem not_decidesLSR : ¬ DecidesLSR := by
  intro h
  obtain ⟨-, h2, h3⟩ := PStar_BStar_undecided_LSR
  rcases h PStar BStar with h | h | h
  · exact h2 h
  · exact h3 (derivesLSR_of_plus h)
  · exact h3 h.2

/-- **Failure of trichotomy `C₃` for `(D, W, R, T, T⁺, LSR₁)`**. -/
theorem not_CN_LSR : ¬ CN_LSR := fun h => not_decidesLSR fun P Q => by
  rcases h P Q with h | h | h
  · exact .inl h.1
  · exact .inr (.inl h.2.1)
  · exact .inr (.inr h.2.2)

end LogicUnity.CrossRepo.GeminiPatOrdLSRRefute

#print axioms LogicUnity.CrossRepo.GeminiPatOrdLSRRefute.BStar_not_derivesLSR_PStar
#print axioms LogicUnity.CrossRepo.GeminiPatOrdLSRRefute.BStar_not_derivesLSR_plus_PStar
#print axioms LogicUnity.CrossRepo.GeminiPatOrdLSRRefute.PStar_BStar_undecided_LSR
#print axioms LogicUnity.CrossRepo.GeminiPatOrdLSRRefute.not_decidesLSR
#print axioms LogicUnity.CrossRepo.GeminiPatOrdLSRRefute.not_CN_LSR
