import LogicUnity.CrossRepo.JointPinsStageOne
import LogicUnity.CrossRepo.JointPinsCoreHardWalls
import LogicUnity.CrossRepo.JointPinsZfcEps0Calibration
import LogicUnity.CrossRepo.JointPinsPointwiseLeast
import R1Calculator.Correctness

/-!
# JOINTPINS (`E`-Side): Unconditional ZFC `CutLowerData ε₀`, `< ε₀` Stage-1 Parameter Closure at `S_E`, All-Roof Interior No-Move Through `≤ ε₀`, and Exact `[ε₀, ε₀ + ω]` Band Classification

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `E`-side):
*"Does the closure stop at stage one (`S_E = C_E`)?"*

All theorems are **unconditional in ZFC** (no normal measure, no large-cardinal hypothesis,
no `PLAll`) and compile directly against the unmodified repository (`d9c248f`).

Sections 1 and 2 include the standalone prerequisites (`CutLowerData` engine from
`JointPinsCutPrefixLowering` and `< ε₀` pure-`R₁` collapse from `JointPinsBelowEps0Collapse`)
so that this module compiles directly against the repository without external inbox `.olean`s.

## Main new results (Sections 3–5)

1. **`CutLowerData ε₀` and `< ε₀` Stage-1 Parameter Closure (`Section 3: Eps0Cut`):**
   - `pinnedDownIn_eps0 : PinnedDownIn eps0`
   - `E_lower_below_eps0` & `cutLowerData_eps0 : CutLowerData eps0`
   - `E_lower_prefix_lt_eps0`: all-roof fixed-prefix lowering for every strictly increasing prefix `< ε₀`
   - `ordinal_eq_of_le_eps0`: **all-roof interior no-move through `≤ ε₀`** — for every `E n x y`
     at ANY roof `y n : Ordinal.{0}`, `i < n → x i ≤ ε₀ → x i = y i` (raising the barrier from `≤ ω²`)
   - `leastTopParam_lt_stageOne_of_lt_eps0`: every realizable `ParamDemand ε₀ (k + 1)` has `LeastTopParam < S_E`
   - `stepCore_eq_stageOne_of_le_eps0` & `stepCore_eps0_eq_stageOne`: `(stepCore ordinal_omegaRegular a _).1 = S_E`
     for every `a ≤ ε₀`
   - `stageOne_Er_of_lt_eps0` & `stageOne_E1_coreLimit_of_lt_eps0`:
     `E r (q₀, …, q_{r-1}, S_E) (q₀, …, q_{r-1}, b)` for all `q₀ < … < q_{r-1} < ε₀` and `b ≥ S_E`
     (in particular `∀ p < ε₀, E 1 (p, S_E) (p, C_E)`)
   - `stageOne_lt_coreLimit_exists_eps0_le_param`:
     `S_E < C_E → ∃ p, ε₀ ≤ p ∧ p < S_E ∧ ¬ E 1 (p, S_E) (p, C_E)`

2. **Crossing `ε₀` through `ε₀ + ω` unconditionally in ZFC (`Section 4: AboveEps0`):**
   - `pureR1_omegaTower_add_nat`: `∀ M j : ℕ, PureR1.R1 (omegaTower (M + 2)) (omegaTower (M + 2) + j)`
   - `reach_eps0_add_nat`: `∀ k : ℕ, Reach ε₀ (ε₀ + k)` (including `reach_eps0_succ : Reach ε₀ (ε₀ + 1)`)
   - `reach_eps0_add_omega`: `Reach ε₀ (ε₀ + ω)`
   - `E_eq_below_top_of_lt_eps0_add_omega`: for every `E n x y` with `y n < ε₀ + ω`, `∀ i < n, x i = y i`
   - `E_zero_eps0_band_iff`: for `ε₀ ≤ y < ε₀ + ω`, `Reach x y ↔ x = y ∨ x = ε₀`
   - `E_succ_eps0_band_iff`: for `ε₀ ≤ y (k + 1) < ε₀ + ω`,
     `E (k + 1) x y ↔ Shape (k + 1) x y ∧ (∀ i ≤ k, x i = y i) ∧ (x (k + 1) = y (k + 1) ∨ y k < ε₀)`
   - `E_succ_eps0_add_omega_of_lt_eps0`: exact `E (k + 1)` witness at roof `ε₀ + ω` for any prefix `< ε₀`

3. **`R1Calculator` `< ε₀` kernel checks (`by decide`, `Section 5: R1Checks`).**
-/

namespace LogicUnity.CrossRepo.JointPinsEps0StageOneClosure

open Ordinal Order
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsCoreHardWalls
  (core_of_reach_core fin_no_move reach_omega_succ reach_refl reach_trans reach_le)
open LogicUnity.CrossRepo.JointPinsZfcEps0Calibration
open LogicUnity.CrossRepo.JointPinsPointwiseLeast
open scoped Ordinal

set_option linter.unusedSectionVars false

universe u

/-! ### Section 1: General Cut-Prefix Lowering Engine -/

section GeneralCut

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `p` is pinned from below by an unparameterized finite positive `E`-demand witnessed
strictly below `B`. -/
def PinnedBelowIn (B p : Ω) : Prop :=
  ∃ (k : ℕ) (D : PosDemand (k + 1)) (i : Fin (k + 1)),
    LeastCoord D i p ∧ ∃ v : Fin (k + 1) → Ω, Realizes D v ∧ v i = p ∧ v (Fin.last k) < B

/-- Every point strictly below `B` is `PinnedBelowIn B`. -/
def PinnedDownIn (B : Ω) : Prop :=
  ∀ a < B, PinnedBelowIn B a

theorem PinnedBelowIn.mono {B₁ B₂ p : Ω} (hB : B₁ ≤ B₂) (h : PinnedBelowIn B₁ p) :
    PinnedBelowIn B₂ p := by
  obtain ⟨k, D, i, hlc, v, hv, hvi, htop⟩ := h
  exact ⟨k, D, i, hlc, v, hv, hvi, htop.trans_le hB⟩

theorem PinnedBelowIn.to_pinnedBelow {B p : Ω} (h : PinnedBelowIn B p) : PinnedBelow p := by
  obtain ⟨k, D, i, hlc, _⟩ := h
  exact ⟨k, D, i, hlc⟩

/-- Any `PinnedBelowIn (y n)` point lies strictly below `x n` for every `E n x y`. -/
theorem lt_left_top_of_pinnedBelowIn {n : ℕ} {x y : ℕ → Ω} (hE : E n x y)
    {b : Ω} (hb : PinnedBelowIn (y n) b) : b < x n := by
  classical
  obtain ⟨k, D, i, hlc, v, hv, hvi, htop⟩ := hb
  let F : Finset Ω := Finset.univ.image v
  have sub (j : Fin (k + 1)) : v j ∈ F := Finset.mem_image_of_mem v (Finset.mem_univ j)
  have low : ∀ p ∈ F, p < y n := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact (hv.1.monotone (Fin.le_last j)).trans_lt htop
  obtain ⟨f, rf⟩ := hE.respond F low
  have hreal : Realizes D (f ∘ v) := hv.map sub rf.mono rf.keep
  have hle : b ≤ f (v i) := hlc.2 (f ∘ v) hreal
  rw [hvi] at hle
  exact hle.trans_lt (rf.bound b (hvi ▸ sub i))

/-- If `PinnedDownIn B` holds, then `E n x y` with `B ≤ y n` forces `B ≤ x n`. -/
theorem cut_le_left_top_of_pinnedDownIn {B : Ω} (hB : PinnedDownIn B)
    {n : ℕ} {x y : ℕ → Ω} (hE : E n x y) (hy : B ≤ y n) : B ≤ x n := by
  by_contra! hlt
  exact lt_irrefl (x n) (lt_left_top_of_pinnedBelowIn hE ((hB (x n) hlt).mono hy))

/-- No `E n x y` moves an interior coordinate `y i` that is `PinnedBelowIn (y n)`. -/
theorem eq_of_pinnedBelowIn {n : ℕ} {x y : ℕ → Ω} (hE : E n x y)
    {i : ℕ} (hi : i < n) (hp : PinnedBelowIn (y n) (y i)) : x i = y i := by
  classical
  apply le_antisymm (hE.shape.le i hi.le)
  obtain ⟨k, D, j, hlc, v, hv, hvj, htop⟩ := hp
  let F : Finset Ω := Finset.univ.image v
  have sub (l : Fin (k + 1)) : v l ∈ F := Finset.mem_image_of_mem v (Finset.mem_univ l)
  have low : ∀ p ∈ F, p < y n := by
    intro p hp'
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hp'
    exact (hv.1.monotone (Fin.le_last l)).trans_lt htop
  obtain ⟨f, rf⟩ := hE.respond F low
  have hreal : Realizes D (f ∘ v) := hv.map sub rf.mono rf.keep
  have hle : y i ≤ f (v j) := hlc.2 (f ∘ v) hreal
  rw [hvj] at hle
  have hpin : f (y i) = x i := rf.pin i hi.le (hvj ▸ sub j)
  rwa [hpin] at hle

/-- Any `PinnedBelowIn (y n)` point strictly below an interior coordinate `y i` stays
strictly below `x i`. -/
theorem lt_of_pinnedBelowIn {n : ℕ} {x y : ℕ → Ω} (hE : E n x y)
    {i : ℕ} (hi : i < n) {b : Ω} (hby : b < y i) (hb : PinnedBelowIn (y n) b) :
    b < x i := by
  classical
  obtain ⟨k, D, j, hlc, v, hv, hvj, htop⟩ := hb
  let F : Finset Ω := insert (y i) (Finset.univ.image v)
  have sub (l : Fin (k + 1)) : v l ∈ F :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem v (Finset.mem_univ l))
  have low : ∀ p ∈ F, p < y n := by
    intro p hp'
    rcases Finset.mem_insert.mp hp' with rfl | hp''
    · exact hE.shape.right i n hi le_rfl
    · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hp''
      exact (hv.1.monotone (Fin.le_last l)).trans_lt htop
  obtain ⟨f, rf⟩ := hE.respond F low
  have hreal : Realizes D (f ∘ v) := hv.map sub rf.mono rf.keep
  have hle : b ≤ f b := by
    have := hlc.2 (f ∘ v) hreal
    simpa [Function.comp_apply, hvj] using this
  have hlt : f b < f (y i) := rf.mono b (hvj ▸ sub j) (y i) (Finset.mem_insert_self _ _) hby
  rw [rf.pin i hi.le (Finset.mem_insert_self _ _)] at hlt
  exact hle.trans_lt hlt

/-- If `PinnedBelowIn (y n)` points are cofinal below an interior coordinate `y i`, then `x i = y i`. -/
theorem eq_of_limit_pinnedBelowIn {n : ℕ} {x y : ℕ → Ω} (hE : E n x y)
    {i : ℕ} (hi : i < n)
    (hcof : ∀ z < y i, ∃ b, z < b ∧ b < y i ∧ PinnedBelowIn (y n) b) :
    x i = y i := by
  apply le_antisymm (hE.shape.le i hi.le)
  by_contra! hlt
  obtain ⟨b, hxb, hby, hb⟩ := hcof (x i) hlt
  exact lt_irrefl (x i) (hxb.trans (lt_of_pinnedBelowIn hE hi hby hb))

/-- Replace the first `r` entries of `x` by `q`. -/
def replacePrefix (x : ℕ → Ω) (r : ℕ) (q : ℕ → Ω) : ℕ → Ω :=
  fun i => if i < r then q i else x i

/-- Axiomatic package for a cut `B` supporting global fixed-prefix lowering and stage-1
parameter elimination below `B`. -/
structure CutLowerData (B : Ω) : Prop where
  pinnedDownIn : PinnedDownIn B
  eqBelowTop : ∀ n x y, E n x y → y n < B → ∀ i < n, x i = y i
  lowerBelow : ∀ n x y, E n x y → y n < B → ∀ r ≤ n, (∀ i < r, x i = y i) →
    ∀ q : ℕ → Ω, (∀ i j, i < j → j < r → q i < q j) →
      (∀ i < r, q i < B) → (∀ i < r, q i ≤ x i) →
      E n (replacePrefix x r q) (replacePrefix y r q)

/-- Under `CutLowerData B`, no `E n x y` (with any roof) moves an interior coordinate `< B`. -/
theorem eq_of_lt_cut {B : Ω} (hB : CutLowerData B) {n : ℕ} {x y : ℕ → Ω} (hE : E n x y)
    {i : ℕ} (hi : i < n) (hyi : y i < B) : x i = y i := by
  rcases lt_or_ge (y n) B with htop | htop
  · exact hB.eqBelowTop n x y hE htop i hi
  · exact eq_of_pinnedBelowIn hE hi ((hB.pinnedDownIn (y i) hyi).mono htop)

/-- Under `CutLowerData B` for a limit cut `B`, no `E n x y` (with any roof) moves an
interior coordinate `≤ B`. -/
theorem eq_of_le_cut_of_limit {B : Ω} (hB : CutLowerData B)
    (hlim : ∀ z < B, ∃ b, z < b ∧ b < B)
    {n : ℕ} {x y : ℕ → Ω} (hE : E n x y) {i : ℕ} (hi : i < n) (hyi : y i ≤ B) :
    x i = y i := by
  rcases hyi.eq_or_lt with heq | hlt
  · have htop : B ≤ y n := heq ▸ (hE.shape.right i n hi le_rfl).le
    refine eq_of_limit_pinnedBelowIn hE hi fun z hz => ?_
    rw [heq] at hz
    obtain ⟨b, hzb, hbB⟩ := hlim z hz
    exact ⟨b, hzb, heq ▸ hbB, (hB.pinnedDownIn b hbB).mono htop⟩
  · exact eq_of_lt_cut hB hE hi hlt

/-- **General Cut-Prefix Lowering Theorem:** Under `CutLowerData B`, any fixed prefix
`x i = y i` (`i < r ≤ n`) of an `E n x y` row (with **arbitrary** roof `y n`) can be lowered
to any strictly increasing prefix `q` below `B` with `q i ≤ x i`. -/
theorem E_lower_prefix_of_cut {B : Ω} (hB : CutLowerData B) :
    ∀ (top : Ω) (n : ℕ) (x y : ℕ → Ω), y n = top → E n x y →
      ∀ (r : ℕ), r ≤ n → (∀ i < r, x i = y i) →
      ∀ (q : ℕ → Ω), (∀ i j, i < j → j < r → q i < q j) →
        (∀ i < r, q i < B) → (∀ i < r, q i ≤ x i) →
        E n (replacePrefix x r q) (replacePrefix y r q) := by
  intro top
  induction top using WellFoundedLT.induction with
  | ind top ih =>
  intro n x y htop hE r hr hfix q hqmono hqB hqle
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · exact hE.congr (fun _ _ => by simp [replacePrefix]) (fun _ _ => by simp [replacePrefix])
  · rcases lt_or_ge (y n) B with hynB | hByn
    · exact hB.lowerBelow n x y hE hynB r hr hfix q hqmono hqB hqle
    · have hBxn : B ≤ x n := cut_le_left_top_of_pinnedDownIn hB.pinnedDownIn hE hByn
      refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
      · intro i j hij jn
        dsimp only [replacePrefix]
        split_ifs with hi hj hj
        · exact hqmono i j hij hj
        · exact (hqle i hi).trans_lt (hE.shape.left i j hij jn)
        · omega
        · exact hE.shape.left i j hij jn
      · intro i j hij jn
        dsimp only [replacePrefix]
        split_ifs with hi hj hj
        · exact hqmono i j hij hj
        · exact ((hqle i hi).trans_eq (hfix i hi)).trans_lt (hE.shape.right i j hij jn)
        · omega
        · exact hE.shape.right i j hij jn
      · intro i hi
        dsimp only [replacePrefix]
        split_ifs with hir
        · exact le_rfl
        · exact hE.shape.le i hi
      · have hyn' : replacePrefix y r q n = y n := by simp [replacePrefix, not_lt.mpr hr]
        have hxn' : replacePrefix x r q n = x n := by simp [replacePrefix, not_lt.mpr hr]
        rw [hyn'] at low
        let Flow := F.filter (· < B)
        have witness (p : {a // a ∈ Flow}) :
            ∃ (k : ℕ) (D : PosDemand (k + 1)) (i : Fin (k + 1)) (v : Fin (k + 1) → Ω),
              LeastCoord D i p.1 ∧ Realizes D v ∧ v i = p.1 ∧ v (Fin.last k) < B := by
          obtain ⟨k, D, i, hlc, v, hv, hvi, hvt⟩ :=
            hB.pinnedDownIn p.1 (Finset.mem_filter.mp p.2).2
          exact ⟨k, D, i, v, hlc, hv, hvi, hvt⟩
        choose kp Dp ip vp hlcp hRp heqp htopp using witness
        let Fplus : Finset Ω :=
          F ∪ Flow.attach.biUnion (fun p => Finset.univ.image (vp p))
        have hF_sub : F ⊆ Fplus := Finset.subset_union_left
        have hvp_sub (p : {a // a ∈ Flow}) (j : Fin (kp p + 1)) : vp p j ∈ Fplus :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨p, Finset.mem_attach _ p, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
        have hlowPlus : ∀ a ∈ Fplus, a < y n := by
          intro a ha
          rcases Finset.mem_union.mp ha with haF | haW
          · exact low a haF
          · obtain ⟨p, _, hap⟩ := Finset.mem_biUnion.mp haW
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hap
            exact ((hRp p).1.monotone (Fin.le_last j)).trans_lt ((htopp p).trans_le hByn)
        obtain ⟨f, rf⟩ := hE.respond Fplus hlowPlus
        have hle_below : ∀ a ∈ F, a < B → a ≤ f a := by
          intro a haF haB
          let p : {a // a ∈ Flow} := ⟨a, Finset.mem_filter.mpr ⟨haF, haB⟩⟩
          have hrealp : Realizes (Dp p) (f ∘ vp p) :=
            (hRp p).map (hvp_sub p) rf.mono rf.keep
          have := (hlcp p).2 (f ∘ vp p) hrealp
          simpa [Function.comp_apply, heqp p] using this
        let f' : Ω → Ω := fun a => if a < B then a else f a
        refine ⟨f', ?_, ?_, ?_, ?_, ?_⟩
        · intro a ha b hb hab
          dsimp only [f']
          split_ifs with haB hbB hbB
          · exact hab
          · exact (hle_below a ha haB).trans_lt (rf.mono a (hF_sub ha) b (hF_sub hb) hab)
          · exact absurd (hab.trans hbB) haB
          · exact rf.mono a (hF_sub ha) b (hF_sub hb) hab
        · intro a ha ha0
          have h0B : replacePrefix x r q 0 < B := by
            simp only [replacePrefix, if_pos hrpos]
            exact hqB 0 hrpos
          simp only [f', if_pos (ha0.trans h0B)]
        · intro i hi hyF
          dsimp only [replacePrefix] at hyF ⊢
          split_ifs at hyF ⊢ with hir
          · simp only [f', if_pos (hqB i hir)]
          · rcases lt_or_ge (y i) B with hyiB | hByi
            · have hxyi : x i = y i := by
                rcases hi.eq_or_lt with rfl | hilt
                · exact absurd hyiB (not_lt.mpr hByn)
                · exact eq_of_pinnedBelowIn hE hilt ((hB.pinnedDownIn (y i) hyiB).mono hByn)
              simp only [f', if_pos hyiB, hxyi]
            · simp only [f', if_neg (not_lt.mpr hByi)]
              exact rf.pin i hi (hF_sub hyF)
        · intro a ha
          rw [hxn']
          dsimp only [f']
          split_ifs with haB
          · exact haB.trans_le hBxn
          · exact rf.bound a (hF_sub ha)
        · intro m u v hEuv inF
          rcases lt_or_ge (v m) B with hvmB | hBvm
          · refine hEuv.congr (fun i hi => ?_) (fun i hi => ?_)
            · have huiB : u i < B := by
                rcases hi.eq_or_lt with rfl | hilt
                · exact (hEuv.shape.le _ le_rfl).trans_lt hvmB
                · exact ((hEuv.shape.le i hi).trans_lt (hEuv.shape.right i m hilt le_rfl)).trans hvmB
              simp [Function.comp_apply, f', if_pos huiB]
            · have hviB : v i < B := by
                rcases hi.eq_or_lt with rfl | hilt
                · exact hvmB
                · exact (hEuv.shape.right i m hilt le_rfl).trans hvmB
              simp [Function.comp_apply, f', if_pos hviB]
          · have hBum : B ≤ u m := cut_le_left_top_of_pinnedDownIn hB.pinnedDownIn hEuv hBvm
            have hEfu : E m (f ∘ u) (f ∘ v) :=
              rf.keep m u v hEuv (fun i hi => ⟨hF_sub (inF i hi).1, hF_sub (inF i hi).2⟩)
            have htop_lt : (f ∘ v) m < top := by
              rw [← htop]
              exact (rf.bound (v m) (hF_sub (inF m le_rfl).2)).trans_le (hE.shape.le n le_rfl)
            have hex : ∃ i, B ≤ u i := ⟨m, hBum⟩
            let t : ℕ := Nat.find hex
            have ht_le : t ≤ m := Nat.find_min' hex hBum
            have hu_lt : ∀ i < t, u i < B := fun i hi => not_le.mp (Nat.find_min hex hi)
            have hu_ge : ∀ i, t ≤ i → i ≤ m → B ≤ u i := by
              intro i hti him
              rcases hti.eq_or_lt with rfl | hlt
              · exact Nat.find_spec hex
              · exact (Nat.find_spec hex).trans (hEuv.shape.left t i hlt him).le
            have huv_eq : ∀ i < t, u i = v i := by
              intro i hi
              have hilt : i < m := hi.trans_le ht_le
              rcases lt_or_ge (v i) B with hviB | hBvi
              · exact eq_of_pinnedBelowIn hEuv hilt ((hB.pinnedDownIn (v i) hviB).mono hBvm)
              · exact absurd
                  (lt_of_pinnedBelowIn hEuv hilt ((hu_lt i hi).trans_le hBvi)
                    ((hB.pinnedDownIn (u i) (hu_lt i hi)).mono hBvm))
                  (lt_irrefl (u i))
            have hstep := ih ((f ∘ v) m) htop_lt m (f ∘ u) (f ∘ v) rfl hEfu t ht_le
              (fun i hi => by simp [Function.comp_apply, huv_eq i hi])
              u
              (fun i j hij hjt => hEuv.shape.left i j hij (hjt.le.trans ht_le))
              hu_lt
              (fun i hi => hle_below (u i) (inF i (hi.le.trans ht_le)).1 (hu_lt i hi))
            refine hstep.congr (fun i hi => ?_) (fun i hi => ?_)
            · dsimp only [replacePrefix, Function.comp_apply, f']
              split_ifs with hit huiB huiB
              · rfl
              · exact absurd (hu_lt i hit) huiB
              · exact absurd huiB (not_lt.mpr (hu_ge i (not_lt.mp hit) hi))
              · rfl
            · dsimp only [replacePrefix, Function.comp_apply, f']
              split_ifs with hit hviB hviB
              · exact huv_eq i hit
              · exact absurd (huv_eq i hit ▸ hu_lt i hit) hviB
              · exact absurd hviB (not_lt.mpr ((hu_ge i (not_lt.mp hit) hi).trans (hEuv.shape.le i hi)))
              · rfl

end GeneralCut

section StageOneCut

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- If `PinnedDownIn B` holds, then `B ≤ S_E` (`(iterCore hreg 1).1`). -/
theorem cut_le_stageOne_of_pinnedDownIn (hreg : OmegaRegular Ω) {B : Ω} (hB : PinnedDownIn B) :
    B ≤ (iterCore hreg 1).1 := by
  by_contra! hlt
  exact lt_irrefl _ (pinnedBelow_lt_stageOne hreg (hB _ hlt).to_pinnedBelow)

/-- If `PinnedDownIn B` holds, then `Set.Iio B` is countable. -/
theorem Iio_cut_countable_of_pinnedDownIn (hreg : OmegaRegular Ω) {B : Ω} (hB : PinnedDownIn B) :
    (Set.Iio B).Countable :=
  (iterCore hreg 1).2.mono fun _ hx => hx.trans_le (cut_le_stageOne_of_pinnedDownIn hreg hB)

/-- **Stage-1 parameter elimination below a cut `B`:** Under `CutLowerData B`, every
realizable finite positive `E`-demand with parameters strictly below `B` has its
`LeastTopParam` strictly below `S_E` (`(iterCore hreg 1).1`). -/
theorem leastTopParam_lt_stageOne_of_cut (hreg : OmegaRegular Ω) {B : Ω} (hB : CutLowerData B)
    {k : ℕ} (q : ParamDemand B (k + 1)) {t : Ω} (ht : LeastTopParam q t) :
    t < (iterCore hreg 1).1 := by
  classical
  obtain ⟨v, ⟨hvR, hvP⟩, _⟩ := ht.1
  let V : Finset Ω := Finset.univ.image v
  let Vlow : Finset Ω := V.filter (· < B)
  have witness (p : {a // a ∈ Vlow}) :
      ∃ (kp : ℕ) (Dp : PosDemand (kp + 1)) (ip : Fin (kp + 1)) (vp : Fin (kp + 1) → Ω),
        LeastCoord Dp ip p.1 ∧ Realizes Dp vp ∧ vp ip = p.1 ∧ vp (Fin.last kp) < B := by
    obtain ⟨kp, Dp, ip, hlc, vp, hvp, hvpi, hvpt⟩ :=
      hB.pinnedDownIn p.1 (Finset.mem_filter.mp p.2).2
    exact ⟨kp, Dp, ip, vp, hlc, hvp, hvpi, hvpt⟩
  choose kp Dp ip vp hlcp hRp heqp htopp using witness
  let G : Finset Ω := V ∪ Vlow.attach.biUnion (fun p => Finset.univ.image (vp p))
  have hv_mem (i : Fin (k + 1)) : v i ∈ G :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem v (Finset.mem_univ i))
  have hvp_mem (p : {a // a ∈ Vlow}) (j : Fin (kp p + 1)) : vp p j ∈ G :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_attach _ p, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
  have hneG : G.Nonempty := ⟨v (Fin.last k), hv_mem (Fin.last k)⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hneG)
  let g : Fin (m + 1) ↪o Ω := G.orderEmbOfFin hm
  have hg_mem (j : Fin (m + 1)) : g j ∈ G := Finset.orderEmbOfFin_mem G hm j
  have hg_surj : ∀ a ∈ G, ∃ j : Fin (m + 1), g j = a := by
    intro a ha
    have hmem : a ∈ Set.range g := by rw [Finset.range_orderEmbOfFin]; exact ha
    exact hmem
  let ι : Fin (k + 1) → Fin (m + 1) := fun i => (hg_surj (v i) (hv_mem i)).choose
  have hgι (i : Fin (k + 1)) : g (ι i) = v i := (hg_surj (v i) (hv_mem i)).choose_spec
  let DG : PosDemand (m + 1) :=
    Finset.univ.filter (fun r : RowReq (m + 1) =>
      E r.1.1 (padIdx g (g ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.1)
        (padIdx g (g ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.2))
  have hrealG : Realizes DG g := ⟨g.strictMono, fun r hr => (Finset.mem_filter.mp hr).2⟩
  obtain ⟨tG, htG⟩ := exists_leastTop ⟨g, hrealG⟩
  obtain ⟨u, huR, huTop⟩ := htG.1
  have htG_lt : tG < (iterCore hreg 1).1 := by
    have hmem : tG ∈ Set.Iio (iterCore hreg 1).1 := by
      rw [Iio_iterCore_one_eq_leastTops hreg]
      exact Set.mem_iUnion.mpr ⟨⟨m, DG⟩, tG, htG, le_rfl⟩
    exact hmem
  -- Every `g j < B` in `V` satisfies `g j ≤ u j` because its `LeastCoord` witness lives in `G`.
  -- For any `a ∈ G` with `a < B`, we can actually check `g j ≤ u j` for `g j ∈ Vlow`;
  -- even cleaner: adjoin witnesses for ALL `a ∈ G`? Wait: `vp p l < B` might not be in `Vlow`,
  -- so define `u'` using `g j < B`? Only need `g j ≤ u j` for ALL `j` with `g j < B`!
  -- Wait: if `g j < B`, is `g j ≤ u j`? Only if `g j`'s witness is in `G`!
  -- Let's check: we only need `u'` on `im(v)` — no, `u'` must realize `DG` on ALL of `G`?
  -- No! We only need `u' ∘ ι` to realize `q`, so we only need `E_lower_prefix_of_cut` on `q.2`,
  -- whose entries are ALL in `V = im(v)`!
  let w : Fin (k + 1) → Ω := fun i => if v i < B then v i else u (ι i)
  have hv_le_u : ∀ i : Fin (k + 1), v i < B → v i ≤ u (ι i) := by
    intro i hviB
    let p : {a // a ∈ Vlow} :=
      ⟨v i, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem v (Finset.mem_univ i), hviB⟩⟩
    let φ : Fin (kp p + 1) → Fin (m + 1) :=
      fun l => (hg_surj (vp p l) (hvp_mem p l)).choose
    have hgφ (l : Fin (kp p + 1)) : g (φ l) = vp p l :=
      (hg_surj (vp p l) (hvp_mem p l)).choose_spec
    have hφmono : StrictMono φ := by
      intro a b hab
      apply g.strictMono.lt_iff_lt.mp
      rw [hgφ a, hgφ b]
      exact (hRp p).1 hab
    have huφ : Realizes (Dp p) (u ∘ φ) := by
      refine ⟨huR.1.comp hφmono, fun r hr => ?_⟩
      let r' : RowReq (m + 1) := ⟨⟨r.1.1, by
        have hle : kp p + 1 ≤ m + 1 := by simpa using Fintype.card_le_of_injective φ hφmono.injective
        exact r.1.2.trans_le hle⟩, (φ ∘ r.2.1, φ ∘ r.2.2)⟩
      have hr' : r' ∈ DG := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ r', ?_⟩
        refine ((hRp p).2 r hr).congr (fun l hl => ?_) (fun l hl => ?_)
        · simp only [r', padIdx, dif_pos (Nat.lt_succ_of_le hl), Function.comp_apply]
          exact (hgφ _).symm
        · simp only [r', padIdx, dif_pos (Nat.lt_succ_of_le hl), Function.comp_apply]
          exact (hgφ _).symm
      refine (huR.2 r' hr').congr (fun l hl => ?_) (fun l hl => ?_)
      · simp only [r', padIdx, dif_pos (Nat.lt_succ_of_le hl), Function.comp_apply]
      · simp only [r', padIdx, dif_pos (Nat.lt_succ_of_le hl), Function.comp_apply]
    have hge := (hlcp p).2 (u ∘ φ) huφ
    have hφip : φ (ip p) = ι i := by
      apply g.injective
      rw [hgφ (ip p), heqp p, hgι i]
    simpa [Function.comp_apply, hφip, p] using hge
  have hιmono : StrictMono ι := by
    intro a b hab
    apply g.strictMono.lt_iff_lt.mp
    rw [hgι a, hgι b]
    exact hvR.1 hab
  have hw_mono : StrictMono w := by
    intro a b hab
    dsimp only [w]
    split_ifs with ha hb hb
    · exact hvR.1 hab
    · exact (hv_le_u a ha).trans_lt (huR.1 (hιmono hab))
    · exact absurd ((hvR.1 hab).trans hb) ha
    · exact huR.1 (hιmono hab)
  have hw_real : Realizes q.2 w := by
    refine ⟨hw_mono, fun r hr => ?_⟩
    have hEv : E r.1.1 (padIdx v (v ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.1)
        (padIdx v (v ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.2) := hvR.2 r hr
    let rv : ℕ → Ω := padIdx v (v ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.2
    let lv : ℕ → Ω := padIdx v (v ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.1
    rcases lt_or_ge (rv r.1.1) B with htopB | hBtop
    · refine hEv.congr (fun l hl => ?_) (fun l hl => ?_)
      · simp only [padIdx, dif_pos (Nat.lt_succ_of_le hl)]
        have hlB : v (r.2.1 ⟨l, Nat.lt_succ_of_le hl⟩) < B := by
          have hlvB : lv l < B := by
            rcases hl.eq_or_lt with rfl | hlt
            · exact (hEv.shape.le r.1.1 le_rfl).trans_lt htopB
            · exact ((hEv.shape.le l hl).trans_lt (hEv.shape.right l r.1.1 hlt le_rfl)).trans htopB
          simpa only [lv, padIdx, dif_pos (Nat.lt_succ_of_le hl)] using hlvB
        simp [w, if_pos hlB]
      · simp only [padIdx, dif_pos (Nat.lt_succ_of_le hl)]
        have hlB : v (r.2.2 ⟨l, Nat.lt_succ_of_le hl⟩) < B := by
          have hrvB : rv l < B := by
            rcases hl.eq_or_lt with rfl | hlt
            · exact htopB
            · exact (hEv.shape.right l r.1.1 hlt le_rfl).trans htopB
          simpa only [rv, padIdx, dif_pos (Nat.lt_succ_of_le hl)] using hrvB
        simp [w, if_pos hlB]
    · have hBleft : B ≤ lv r.1.1 := cut_le_left_top_of_pinnedDownIn hB.pinnedDownIn hEv hBtop
      let r' : RowReq (m + 1) := ⟨⟨r.1.1, by
        have hle : k + 1 ≤ m + 1 := by simpa using Fintype.card_le_of_injective ι hιmono.injective
        exact r.1.2.trans_le hle⟩, (ι ∘ r.2.1, ι ∘ r.2.2)⟩
      have hr' : r' ∈ DG := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ r', ?_⟩
        refine hEv.congr (fun l hl => ?_) (fun l hl => ?_)
        · simp only [r', padIdx, dif_pos (Nat.lt_succ_of_le hl), Function.comp_apply]
          exact (hgι _).symm
        · simp only [r', padIdx, dif_pos (Nat.lt_succ_of_le hl), Function.comp_apply]
          exact (hgι _).symm
      have hEu : E r.1.1 (padIdx u (u ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r'.1.isLt⟩) (ι ∘ r.2.1))
          (padIdx u (u ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r'.1.isLt⟩) (ι ∘ r.2.2)) :=
        huR.2 r' hr'
      have hex : ∃ l, B ≤ lv l := ⟨r.1.1, hBleft⟩
      let s : ℕ := Nat.find hex
      have hs_le : s ≤ r.1.1 := Nat.find_min' hex hBleft
      have hlv_lt : ∀ l < s, lv l < B := fun l hl => not_le.mp (Nat.find_min hex hl)
      have hlv_ge : ∀ l, s ≤ l → l ≤ r.1.1 → B ≤ lv l := by
        intro l hsl hlr
        rcases hsl.eq_or_lt with rfl | hlt
        · exact Nat.find_spec hex
        · exact (Nat.find_spec hex).trans (hEv.shape.left s l hlt hlr).le
      have hlr_eq : ∀ l < s, lv l = rv l := by
        intro l hl
        have hlt : l < r.1.1 := hl.trans_le hs_le
        rcases lt_or_ge (rv l) B with hrvB | hBrv
        · exact eq_of_pinnedBelowIn hEv hlt ((hB.pinnedDownIn (rv l) hrvB).mono hBtop)
        · exact absurd
            (lt_of_pinnedBelowIn hEv hlt ((hlv_lt l hl).trans_le hBrv)
              ((hB.pinnedDownIn (lv l) (hlv_lt l hl)).mono hBtop))
            (lt_irrefl (lv l))
      have hstep := E_lower_prefix_of_cut hB _ r.1.1 _ _ rfl hEu s hs_le
        (fun l hl => by
          have hle : l ≤ r.1.1 := (hl.trans_le hs_le).le
          simp only [padIdx, dif_pos (Nat.lt_succ_of_le hle), Function.comp_apply]
          have hveq : v (r.2.1 ⟨l, Nat.lt_succ_of_le hle⟩) = v (r.2.2 ⟨l, Nat.lt_succ_of_le hle⟩) := by
            have := hlr_eq l hl
            simpa only [lv, rv, padIdx, dif_pos (Nat.lt_succ_of_le hle)] using this
          rw [hvR.1.injective hveq])
        lv
        (fun i j hij hjs => hEv.shape.left i j hij (hjs.le.trans hs_le))
        hlv_lt
        (fun l hl => by
          have hle : l ≤ r.1.1 := (hl.trans_le hs_le).le
          simp only [lv, padIdx, dif_pos (Nat.lt_succ_of_le hle), Function.comp_apply]
          have hltB : v (r.2.1 ⟨l, Nat.lt_succ_of_le hle⟩) < B := by
            simpa only [lv, padIdx, dif_pos (Nat.lt_succ_of_le hle)] using hlv_lt l hl
          exact hv_le_u _ hltB)
      refine hstep.congr (fun l hl => ?_) (fun l hl => ?_)
      · dsimp only [replacePrefix]
        simp only [padIdx, dif_pos (Nat.lt_succ_of_le hl), Function.comp_apply, lv, w]
        split_ifs with hls hB' hB'
        · rfl
        · exact absurd (by simpa only [lv, padIdx, dif_pos (Nat.lt_succ_of_le hl)] using hlv_lt l hls) hB'
        · exact absurd hB' (not_lt.mpr (by simpa only [lv, padIdx, dif_pos (Nat.lt_succ_of_le hl)] using hlv_ge l (not_lt.mp hls) hl))
        · rfl
      · dsimp only [replacePrefix]
        simp only [padIdx, dif_pos (Nat.lt_succ_of_le hl), Function.comp_apply, lv, w]
        split_ifs with hls hB' hB'
        · have := hlr_eq l hls
          simpa only [lv, rv, padIdx, dif_pos (Nat.lt_succ_of_le hl)] using this
        · have := hlr_eq l hls
          have hltB := hlv_lt l hls
          rw [this] at hltB
          exact absurd (by simpa only [rv, padIdx, dif_pos (Nat.lt_succ_of_le hl)] using hltB) hB'
        · have hgeB := (hlv_ge l (not_lt.mp hls) hl).trans (hEv.shape.le l hl)
          exact absurd hB' (not_lt.mpr (by simpa only [rv, padIdx, dif_pos (Nat.lt_succ_of_le hl)] using hgeB))
        · rfl
  have hw_param : RealizesParam q w := by
    refine ⟨hw_real, fun i p hp => ?_⟩
    have hvi : v i = p.1 := hvP i p hp
    have hpB : (p : Ω) < B := p.2
    dsimp only [w]
    rw [hvi, if_pos hpB]
  have ht_le_w : t ≤ w (Fin.last k) := ht.2 w hw_param
  have hw_le_u : w (Fin.last k) ≤ u (ι (Fin.last k)) := by
    dsimp only [w]
    split_ifs with hB'
    · exact hv_le_u (Fin.last k) hB'
    · exact le_rfl
  have hu_le_top : u (ι (Fin.last k)) ≤ tG :=
    huTop ▸ huR.1.monotone (Fin.le_last (ι (Fin.last k)))
  exact (ht_le_w.trans (hw_le_u.trans hu_le_top)).trans_lt htG_lt

/-- Under `CutLowerData B`, `(stepCore hreg a ha).1 = S_E` for every `a ≤ B`. -/
theorem stepCore_eq_stageOne_of_le_cut (hreg : OmegaRegular Ω) {B : Ω} (hB : CutLowerData B)
    {a : Ω} (ha : (Set.Iio a).Countable) (haB : a ≤ B) :
    (stepCore hreg a ha).1 = (iterCore hreg 1).1 := by
  haveI : Uncountable Ω := hreg.uncountable
  apply le_antisymm
  · refine leastStrictBound_le hreg (stepCoreSet_countable ha) fun x hx => ?_
    rcases hx with hxa | hdem
    · exact hxa.trans_le (haB.trans (cut_le_stageOne_of_pinnedDownIn hreg hB.pinnedDownIn))
    · obtain ⟨_, ⟨⟨k, q⟩, rfl⟩, t, ht, hxt⟩ := hdem
      let qB : ParamDemand B (k + 1) :=
        (fun i => (q.1 i).map (fun p => ⟨p.1, p.2.trans_le haB⟩), q.2)
      have hreal : ∀ v, RealizesParam q v ↔ RealizesParam qB v := by
        intro v
        constructor
        · rintro ⟨hv, hp⟩
          refine ⟨hv, fun i p' hp' => ?_⟩
          simp only [qB, Option.map_eq_some_iff] at hp'
          obtain ⟨p, hqp, rfl⟩ := hp'
          exact hp i p hqp
        · rintro ⟨hv, hp⟩
          refine ⟨hv, fun i p hqp => ?_⟩
          exact hp i ⟨p.1, p.2.trans_le haB⟩ (by simp [qB, hqp])
      have htB : LeastTopParam qB t :=
        ⟨let ⟨v, hv, hvt⟩ := ht.1; ⟨v, (hreal v).mp hv, hvt⟩,
         fun v hv => ht.2 v ((hreal v).mpr hv)⟩
      exact hxt.trans_lt (leastTopParam_lt_stageOne_of_cut hreg hB qB htB)
  · refine leastStrictBound_le hreg (stepCoreSet_countable (iterCore hreg 0).2) fun x hx => ?_
    rcases hx with hx0 | hdem
    · change x ∈ Set.Iio (botElem hreg) at hx0
      rw [Iio_botElem_empty hreg] at hx0; exact False.elim hx0
    · obtain ⟨_, ⟨⟨k, q⟩, rfl⟩, t, ht, hxt⟩ := hdem
      let q' : ParamDemand a (k + 1) :=
        (fun i => (q.1 i).map (fun p => ⟨p.1, by
          have : p.1 ∈ Set.Iio (botElem hreg) := p.2
          rw [Iio_botElem_empty hreg] at this
          exact False.elim this⟩), q.2)
      have hreal : ∀ v, RealizesParam q v ↔ RealizesParam q' v := by
        intro v
        constructor
        · rintro ⟨hv, hp⟩
          refine ⟨hv, fun i p' hp' => ?_⟩
          simp only [q', Option.map_eq_some_iff] at hp'
          obtain ⟨p, hqp, rfl⟩ := hp'
          exact hp i p hqp
        · rintro ⟨hv, hp⟩
          refine ⟨hv, fun i p hqp => ?_⟩
          have : p.1 ∈ Set.Iio (botElem hreg) := p.2
          rw [Iio_botElem_empty hreg] at this
          exact False.elim this
      have ht' : LeastTopParam q' t :=
        ⟨let ⟨v, hv, hvt⟩ := ht.1; ⟨v, (hreal v).mp hv, hvt⟩,
         fun v hv => ht.2 v ((hreal v).mpr hv)⟩
      have hmem : x ∈ stepCoreSet a :=
        Or.inr (Set.mem_iUnion.mpr ⟨⟨k, q'⟩, t, ht', hxt⟩)
      exact leastStrictBound_gt hreg (stepCoreSet_countable ha) x hmem

/-- Under `CutLowerData B`, for any strictly increasing `q₀ < … < q_{r-1} < B` (`r ≥ 1`)
and any `b ≥ S_E`, `E r (q₀, …, q_{r-1}, S_E) (q₀, …, q_{r-1}, b)` holds. -/
theorem stageOne_Er_of_cut (hreg : OmegaRegular Ω) {B : Ω} (hB : CutLowerData B)
    {r : ℕ} (hr : 0 < r) (q : ℕ → Ω)
    (hqmono : ∀ i j, i < j → j < r → q i < q j) (hqB : ∀ i < r, q i < B)
    {b : Ω} (hb : (iterCore hreg 1).1 ≤ b) :
    E r (replacePrefix (fun _ => (iterCore hreg 1).1) r q)
      (replacePrefix (fun _ => b) r q) := by
  classical
  set s := (iterCore hreg 1).1
  have hBs : B ≤ s := cut_le_stageOne_of_pinnedDownIn hreg hB.pinnedDownIn
  have hshape : Shape r (replacePrefix (fun _ => s) r q) (replacePrefix (fun _ => b) r q) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij jr
      dsimp only [replacePrefix]
      split_ifs with hi hj hj
      · exact hqmono i j hij hj
      · exact (hqB i hi).trans_le hBs
      · omega
      · omega
    · intro i j hij jr
      dsimp only [replacePrefix]
      split_ifs with hi hj hj
      · exact hqmono i j hij hj
      · exact (hqB i hi).trans_le (hBs.trans hb)
      · omega
      · omega
    · intro i hi
      dsimp only [replacePrefix]
      split_ifs with hir
      · exact le_rfl
      · exact hb
  refine unfold_E.mpr ⟨hshape, fun F low => ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | hneF
  · exact ⟨id, by simp, by simp, by simp, by simp, fun _ _ _ h _ => h⟩
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hneF)
    let e : Fin (k + 1) ↪o Ω := F.orderEmbOfFin hk
    have he_mem (i : Fin (k + 1)) : e i ∈ F := Finset.orderEmbOfFin_mem F hk i
    have he_surj : ∀ p ∈ F, ∃ i : Fin (k + 1), e i = p := by
      intro p hp
      have hmem : p ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hp
      exact hmem
    let DF : PosDemand (k + 1) :=
      Finset.univ.filter (fun row : RowReq (k + 1) =>
        E row.1.1 (padIdx e (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) row.1.isLt⟩) row.2.1)
          (padIdx e (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) row.1.isLt⟩) row.2.2))
    let qF : ParamDemand B (k + 1) :=
      (fun i => if hlt : e i < B then some ⟨e i, hlt⟩ else none, DF)
    have hreal : RealizesParam qF e := by
      refine ⟨⟨e.strictMono, fun row hrow => (Finset.mem_filter.mp hrow).2⟩, fun i p hp => ?_⟩
      dsimp only [qF] at hp
      split_ifs at hp with hlt
      exact congrArg Subtype.val (Option.some.inj hp)
    obtain ⟨t, ht⟩ := exists_leastTopParam ⟨e, hreal⟩
    have ht_lt : t < s := leastTopParam_lt_stageOne_of_cut hreg hB qF ht
    obtain ⟨w, ⟨hwR, hwP⟩, hwt⟩ := ht.1
    let f : Ω → Ω := fun p => if hp : p ∈ F then w (he_surj p hp).choose else p
    have hf_e (i : Fin (k + 1)) : f (e i) = w i := by
      have hp : e i ∈ F := he_mem i
      simp only [f, dif_pos hp]
      rw [e.injective (he_surj (e i) hp).choose_spec]
    refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp p' hp' hpp'
      obtain ⟨i, rfl⟩ := he_surj p hp
      obtain ⟨j, rfl⟩ := he_surj p' hp'
      rw [hf_e i, hf_e j]
      exact hwR.1 (e.strictMono.lt_iff_lt.mp hpp')
    · intro p hp hp0
      have h0B : replacePrefix (fun _ => s) r q 0 < B := by
        simp only [replacePrefix, if_pos hr]; exact hqB 0 hr
      have hpB : p < B := hp0.trans h0B
      obtain ⟨i, rfl⟩ := he_surj p hp
      rw [hf_e i]
      exact hwP i ⟨e i, hpB⟩ (by simp [qF, hpB])
    · intro i hi hyF
      dsimp only [replacePrefix] at hyF ⊢
      split_ifs at hyF ⊢ with hir
      · obtain ⟨j, hj⟩ := he_surj (q i) hyF
        rw [← hj, hf_e j]
        have hlt : e j < B := hj.symm ▸ hqB i hir
        exact hwP j ⟨e j, hlt⟩ (by simp [qF, hlt])
      · have : i = r := by omega
        subst this
        have hlow := low b hyF
        simp only [replacePrefix, lt_irrefl, ↓reduceIte] at hlow
    · intro p hp
      obtain ⟨i, rfl⟩ := he_surj p hp
      rw [hf_e i]
      simp only [replacePrefix, lt_irrefl, ↓reduceIte]
      exact (hwR.1.monotone (Fin.le_last i)).trans_lt (hwt.symm ▸ ht_lt)
    · intro m u v hEuv inF
      have mk : m < k + 1 := by
        let g' : Fin (m + 1) → Fin (k + 1) :=
          fun i => (he_surj (u i.1) (inF i.1 (Nat.le_of_lt_succ i.2)).1).choose
        have ginj : Function.Injective g' := by
          intro i j hij
          have eq1 := (he_surj (u i.1) (inF i.1 (Nat.le_of_lt_succ i.2)).1).choose_spec
          have eq2 := (he_surj (u j.1) (inF j.1 (Nat.le_of_lt_succ j.2)).1).choose_spec
          have ueq : u i.1 = u j.1 := by rw [← eq1, ← eq2]; exact congrArg e hij
          by_contra hne'
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hlt
          · exact (hEuv.shape.left i.1 j.1 hlt (Nat.le_of_lt_succ j.2)).ne ueq
          · exact (hEuv.shape.left j.1 i.1 hlt (Nat.le_of_lt_succ i.2)).ne ueq.symm
        simpa using Fintype.card_le_of_injective g' ginj
      let φ : Fin (m + 1) → Fin (k + 1) :=
        fun i => (he_surj (u i.1) (inF i.1 (Nat.le_of_lt_succ i.2)).1).choose
      let ψ : Fin (m + 1) → Fin (k + 1) :=
        fun i => (he_surj (v i.1) (inF i.1 (Nat.le_of_lt_succ i.2)).2).choose
      have eφ (i : ℕ) (hi : i ≤ m) : e (φ ⟨i, Nat.lt_succ_of_le hi⟩) = u i :=
        (he_surj (u i) (inF i hi).1).choose_spec
      have eψ (i : ℕ) (hi : i ≤ m) : e (ψ ⟨i, Nat.lt_succ_of_le hi⟩) = v i :=
        (he_surj (v i) (inF i hi).2).choose_spec
      let row : RowReq (k + 1) := ⟨⟨m, mk⟩, (φ, ψ)⟩
      have hrow : row ∈ DF := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ row, ?_⟩
        refine hEuv.congr (fun i hi => ?_) (fun i hi => ?_)
        · simp only [row, padIdx, dif_pos (Nat.lt_succ_of_le hi)]; exact (eφ i hi).symm
        · simp only [row, padIdx, dif_pos (Nat.lt_succ_of_le hi)]; exact (eψ i hi).symm
      refine (hwR.2 row hrow).congr (fun i hi => ?_) (fun i hi => ?_)
      · simp only [row, padIdx, dif_pos (Nat.lt_succ_of_le hi), Function.comp_apply]
        rw [← eφ i hi, hf_e]
      · simp only [row, padIdx, dif_pos (Nat.lt_succ_of_le hi), Function.comp_apply]
        rw [← eψ i hi, hf_e]

/-- Under `CutLowerData B`, `E 1 (p, S_E) (p, C_E)` holds for every `p < B`. -/
theorem stageOne_E1_coreLimit_of_cut (hreg : OmegaRegular Ω) {B : Ω} (hB : CutLowerData B)
    {p : Ω} (hp : p < B) :
    E 1 (cons p (fun _ => (iterCore hreg 1).1)) (cons p (fun _ => coreLimit hreg)) := by
  have hE := stageOne_Er_of_cut hreg hB (r := 1) Nat.one_pos (fun _ => p)
    (fun _ _ hij hj => by omega) (fun _ _ => hp)
    (iterCore_le_core hreg (coreLimit_isCore hreg) 1)
  refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
  · rcases i with _ | i <;> simp [replacePrefix, cons]
  · rcases i with _ | i <;> simp [replacePrefix, cons]

/-- `S_E = C_E ↔ ∀ p < S_E, E 1 (p, S_E) (p, C_E)`. -/
theorem stageOne_eq_coreLimit_iff_forall_E1 (hreg : OmegaRegular Ω) :
    (iterCore hreg 1).1 = coreLimit hreg ↔
      ∀ p < (iterCore hreg 1).1,
        E 1 (cons p (fun _ => (iterCore hreg 1).1)) (cons p (fun _ => coreLimit hreg)) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  set s := (iterCore hreg 1).1
  set c := coreLimit hreg
  have hsc : s ≤ c := iterCore_le_core hreg (coreLimit_isCore hreg) 1
  constructor
  · intro heq p hp
    rw [heq] at hp ⊢
    exact E.refl fun i j hij j1 => by
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 1 := by omega
      simpa [cons] using hp
  · intro hall
    rw [iterCore_eq_coreLimit_iff_core hreg 1]
    refine core_of_reach_core ?_ (coreLimit_isCore hreg)
    refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => hsc⟩, fun F low => ?_⟩
    classical
    let Flow := F.filter (· < s)
    rcases Flow.eq_empty_or_nonempty with hEmp | hNe
    · haveI : Uncountable Ω := hreg.uncountable
      have h0s : botElem hreg < s := by
        refine leastStrictBound_gt hreg (stepCoreSet_countable (iterCore hreg 0).2) (botElem hreg) ?_
        refine Or.inr ⟨_, ⟨⟨0, (fun _ => none, ∅)⟩, rfl⟩, botElem hreg, ?_, le_rfl⟩
        exact ⟨⟨fun _ => botElem hreg,
          ⟨⟨fun (a b : Fin 1) h => by
              have ha := a.2; have hb := b.2; have hab := Fin.lt_def.mp h; omega,
            fun _ h => False.elim (Finset.notMem_empty _ h)⟩,
           fun _ _ h => by cases h⟩, rfl⟩,
          fun v _ => botElem_le hreg _⟩
      obtain ⟨f, rf⟩ := (hall (botElem hreg) h0s).respond F (fun a ha => low a ha)
      refine ⟨f, rf.mono, fun a ha has => ?_, fun i hi ha => ?_, rf.bound, rf.keep⟩
      · exact False.elim (Finset.notMem_empty a (hEmp ▸ Finset.mem_filter.mpr ⟨ha, has⟩))
      · obtain rfl : i = 0 := by omega
        exact absurd (low _ ha) (lt_irrefl _)
    · let p := Flow.max' hNe
      have hp_lt : p < s := (Finset.mem_filter.mp (Flow.max'_mem hNe)).2
      obtain ⟨f, rf⟩ := (hall p hp_lt).respond F (fun a ha => low a ha)
      refine ⟨f, rf.mono, fun a ha has => ?_, fun i hi ha => ?_, rf.bound, rf.keep⟩
      · have haFlow : a ∈ Flow := Finset.mem_filter.mpr ⟨ha, has⟩
        have hap : a ≤ p := Flow.le_max' a haFlow
        rcases hap.eq_or_lt with rfl | hlt
        · exact rf.pin 0 (Nat.zero_le 1) ha
        · exact rf.fix a ha hlt
      · obtain rfl : i = 0 := by omega
        exact absurd (low _ ha) (lt_irrefl _)

/-- Under `CutLowerData B`, if `S_E < C_E`, then there exists a parameter `p` with
`B ≤ p < S_E` such that `¬ E 1 (p, S_E) (p, C_E)`. -/
theorem stageOne_lt_coreLimit_exists_ge_of_cut (hreg : OmegaRegular Ω) {B : Ω}
    (hB : CutLowerData B) (hlt : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ p, B ≤ p ∧ p < (iterCore hreg 1).1 ∧
      ¬ E 1 (cons p (fun _ => (iterCore hreg 1).1)) (cons p (fun _ => coreLimit hreg)) := by
  have hne : (iterCore hreg 1).1 ≠ coreLimit hreg := ne_of_lt hlt
  rw [ne_eq, stageOne_eq_coreLimit_iff_forall_E1 hreg] at hne
  push Not at hne
  obtain ⟨p, hps, hnot⟩ := hne
  refine ⟨p, ?_, hps, hnot⟩
  by_contra! hpB
  exact hnot (stageOne_E1_coreLimit_of_cut hreg hB hpB)

end StageOneCut

private abbrev O := Ordinal.{0}

/-! ### 1. Exact positive-reflection `PosTree` lower bound -/

section ExactPosTree

mutual
/-- Exact positive realization of a `PosTree` inside `(a, b]`:
leaves require only `a < b`; internal nodes require `a < r < d ≤ b`, `R r d`, and an exact
realization of the child forest inside `(r, d]`. -/
def ExactTreeIn (R : O → O → Prop) (S : Finset O) : PosTree → O → O → Prop
  | .node [], a, b => a < b
  | .node (t :: ts), a, b =>
      ∃ r ∈ S, ∃ d ∈ S, a < r ∧ r < d ∧ d ≤ b ∧ R r d ∧ ExactForestIn R S (t :: ts) r d

/-- Exact positive realization of a `PosTree` forest inside `(a, b]`. -/
def ExactForestIn (R : O → O → Prop) (S : Finset O) : List PosTree → O → O → Prop
  | [], a, b => a ≤ b
  | [t], a, b => ExactTreeIn R S t a b
  | t :: t' :: ts, a, b =>
      ∃ m ∈ S, a < m ∧ m < b ∧ ExactTreeIn R S t a m ∧ ExactForestIn R S (t' :: ts) m b
end

/-- `ExactTree R T a b`: `T` has an exact realization with all witness points in `(a, b]`. -/
def ExactTree (R : O → O → Prop) (T : PosTree) (a b : O) : Prop :=
  ∃ S : Finset O, (∀ p ∈ S, a < p ∧ p ≤ b) ∧ ExactTreeIn R S T a b

/-- `ExactForest R fs a b`: `fs` has an exact realization with all witness points in `(a, b]`. -/
def ExactForest (R : O → O → Prop) (fs : List PosTree) (a b : O) : Prop :=
  ∃ S : Finset O, (∀ p ∈ S, a < p ∧ p ≤ b) ∧ ExactForestIn R S fs a b

mutual
theorem exactTreeIn_mono_set {R : O → O → Prop} {S S' : Finset O} (hSS' : S ⊆ S') :
    ∀ {T : PosTree} {a b : O}, ExactTreeIn R S T a b → ExactTreeIn R S' T a b
  | .node [], _, _, hab => hab
  | .node (_ :: _), _, _, ⟨r, hr, d, hd, har, hrd, hdb, hR, hf⟩ =>
      ⟨r, hSS' hr, d, hSS' hd, har, hrd, hdb, hR, exactForestIn_mono_set hSS' hf⟩

theorem exactForestIn_mono_set {R : O → O → Prop} {S S' : Finset O} (hSS' : S ⊆ S') :
    ∀ {fs : List PosTree} {a b : O}, ExactForestIn R S fs a b → ExactForestIn R S' fs a b
  | [], _, _, hab => hab
  | [_], _, _, ht => exactTreeIn_mono_set hSS' ht
  | _ :: _ :: _, _, _, ⟨m, hm, ham, hmb, ht, hf⟩ =>
      ⟨m, hSS' hm, ham, hmb, exactTreeIn_mono_set hSS' ht, exactForestIn_mono_set hSS' hf⟩
end

mutual
theorem exactTreeIn_filter {R : O → O → Prop} {S : Finset O} :
    ∀ {T : PosTree} {a b : O}, ExactTreeIn R S T a b →
      ExactTreeIn R (S.filter fun x => a < x ∧ x ≤ b) T a b
  | .node [], _, _, hab => hab
  | .node (_ :: _), a, b, ⟨r, hr, d, hd, har, hrd, hdb, hR, hf⟩ => by
      refine ⟨r, Finset.mem_filter.mpr ⟨hr, har, hrd.le.trans hdb⟩,
        d, Finset.mem_filter.mpr ⟨hd, har.trans hrd, hdb⟩, har, hrd, hdb, hR, ?_⟩
      have hsub : (S.filter fun x => r < x ∧ x ≤ d) ⊆ (S.filter fun x => a < x ∧ x ≤ b) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxS, hrx, hxd⟩
        exact Finset.mem_filter.mpr ⟨hxS, har.trans hrx, hxd.trans hdb⟩
      exact exactForestIn_mono_set hsub (exactForestIn_filter hf)

theorem exactForestIn_filter {R : O → O → Prop} {S : Finset O} :
    ∀ {fs : List PosTree} {a b : O}, ExactForestIn R S fs a b →
      ExactForestIn R (S.filter fun x => a < x ∧ x ≤ b) fs a b
  | [], _, _, hab => hab
  | [_], _, _, ht => exactTreeIn_filter ht
  | _ :: _ :: _, a, b, ⟨m, hm, ham, hmb, ht, hf⟩ => by
      refine ⟨m, Finset.mem_filter.mpr ⟨hm, ham, hmb.le⟩, ham, hmb, ?_, ?_⟩
      · have hsub : (S.filter fun x => a < x ∧ x ≤ m) ⊆ (S.filter fun x => a < x ∧ x ≤ b) := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxS, hax, hxm⟩
          exact Finset.mem_filter.mpr ⟨hxS, hax, hxm.trans hmb.le⟩
        exact exactTreeIn_mono_set hsub (exactTreeIn_filter ht)
      · have hsub : (S.filter fun x => m < x ∧ x ≤ b) ⊆ (S.filter fun x => a < x ∧ x ≤ b) := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxS, hmx, hxb⟩
          exact Finset.mem_filter.mpr ⟨hxS, ham.trans hmx, hxb⟩
        exact exactForestIn_mono_set hsub (exactForestIn_filter hf)
end

mutual
theorem exactTreeIn_map {R : O → O → Prop} {S F : Finset O} {h : O → O}
    (hmono : ∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q)
    (hkeep : ∀ u ∈ F, ∀ v ∈ F, R u v → R (h u) (h v))
    (hSF : S ⊆ F) :
    ∀ {T : PosTree} {a b : O}, a ∈ F → b ∈ F → ExactTreeIn R S T a b →
      ExactTreeIn R (S.image h) T (h a) (h b)
  | .node [], a, b, haF, hbF, hab => hmono a haF b hbF hab
  | .node (_ :: _), a, b, haF, hbF, ⟨r, hr, d, hd, har, hrd, hdb, hR, hf⟩ => by
      have hle : h d ≤ h b := by
        rcases hdb.lt_or_eq with hlt | rfl
        · exact (hmono d (hSF hd) b hbF hlt).le
        · exact le_rfl
      exact ⟨h r, Finset.mem_image_of_mem h hr, h d, Finset.mem_image_of_mem h hd,
        hmono a haF r (hSF hr) har, hmono r (hSF hr) d (hSF hd) hrd, hle,
        hkeep r (hSF hr) d (hSF hd) hR,
        exactForestIn_map hmono hkeep hSF (hSF hr) (hSF hd) hf⟩

theorem exactForestIn_map {R : O → O → Prop} {S F : Finset O} {h : O → O}
    (hmono : ∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q)
    (hkeep : ∀ u ∈ F, ∀ v ∈ F, R u v → R (h u) (h v))
    (hSF : S ⊆ F) :
    ∀ {fs : List PosTree} {a b : O}, a ∈ F → b ∈ F → ExactForestIn R S fs a b →
      ExactForestIn R (S.image h) fs (h a) (h b)
  | [], a, b, haF, hbF, hab => by
      rcases hab.lt_or_eq with hlt | rfl
      · exact (hmono a haF b hbF hlt).le
      · exact le_rfl
  | [_], _, _, haF, hbF, ht => exactTreeIn_map hmono hkeep hSF haF hbF ht
  | _ :: _ :: _, a, b, haF, hbF, ⟨m, hm, ham, hmb, ht, hf⟩ =>
      ⟨h m, Finset.mem_image_of_mem h hm,
        hmono a haF m (hSF hm) ham, hmono m (hSF hm) b hbF hmb,
        exactTreeIn_map hmono hkeep hSF haF (hSF hm) ht,
        exactForestIn_map hmono hkeep hSF (hSF hm) hbF hf⟩
end

theorem exactTreeIn_mono_right {R : O → O → Prop} {S : Finset O} :
    ∀ {T : PosTree} {a b b' : O}, b ≤ b' → ExactTreeIn R S T a b → ExactTreeIn R S T a b'
  | .node [], _, _, _, hbb', hab => by
      change _ < _ at hab ⊢
      exact hab.trans_le hbb'
  | .node (_ :: _), _, _, _, hbb', ⟨r, hr, d, hd, har, hrd, hdb, hR, hf⟩ =>
      ⟨r, hr, d, hd, har, hrd, hdb.trans hbb', hR, hf⟩

theorem exactTree_mono_interval {R : O → O → Prop} {T : PosTree} {a a' b b' : O}
    (haa' : a' ≤ a) (hbb' : b ≤ b') (h : ExactTree R T a b) :
    ExactTree R T a' b' := by
  obtain ⟨S, hS, hT⟩ := h
  refine ⟨S, fun p hp => ⟨haa'.trans_lt (hS p hp).1, (hS p hp).2.trans hbb'⟩, ?_⟩
  cases T with
  | node cs =>
    cases cs with
    | nil => exact haa'.trans_lt (hT.trans_le hbb')
    | cons t ts =>
      rcases hT with ⟨r, hr, d, hd, har, hrd, hdb, hR, hf⟩
      exact ⟨r, hr, d, hd, haa'.trans_lt har, hrd, hdb.trans hbb', hR, hf⟩

theorem exactForestIn_append_of_split {R : O → O → Prop} {S : Finset O}
    {us vs : List PosTree} (hus : us ≠ []) (hvs : vs ≠ [])
    {a m b : O} (hm : m ∈ S) (ham : a < m) (hmb : m < b)
    (hu : ExactForestIn R S us a m) (hv : ExactForestIn R S vs m b) :
    ExactForestIn R S (us ++ vs) a b := by
  induction us generalizing a with
  | nil => exact (hus rfl).elim
  | cons u us' ih =>
    cases us' with
    | nil =>
      cases vs with
      | nil => exact (hvs rfl).elim
      | cons v vs' =>
        exact ⟨m, hm, ham, hmb, hu, hv⟩
    | cons u' us'' =>
      rcases hu with ⟨m₁, hm₁, ham₁, hm₁m, htu, hfu⟩
      have hrec := ih (by simp) hm₁m hfu
      exact ⟨m₁, hm₁, ham₁, hm₁m.trans hmb, htu, hrec⟩

theorem exactForestIn_split_concat {R : O → O → Prop} {S : Finset O}
    {us : List PosTree} (hus : us ≠ []) {last : PosTree} {a b : O}
    (h : ExactForestIn R S (us ++ [last]) a b) :
    ∃ m ∈ S, a < m ∧ m < b ∧ ExactForestIn R S us a m ∧ ExactTreeIn R S last m b := by
  induction us generalizing a with
  | nil => exact (hus rfl).elim
  | cons u us' ih =>
    cases us' with
    | nil =>
      rcases h with ⟨m, hm, ham, hmb, htu, htl⟩
      exact ⟨m, hm, ham, hmb, htu, htl⟩
    | cons u' us'' =>
      rcases h with ⟨m₁, hm₁, ham₁, hm₁b, htu, hrest⟩
      obtain ⟨m, hm, hm₁m, hmb, hfu', htl⟩ := ih (by simp) hrest
      exact ⟨m, hm, ham₁.trans hm₁m, hmb, ⟨m₁, hm₁, ham₁, hm₁m, htu, hfu'⟩, htl⟩

theorem exactForest_replicate_of_step {R : O → O → Prop} {T : PosTree} {r : O}
    (hstep : ∀ cur < r, ∃ next, cur < next ∧ next < r ∧ ExactTree R T cur next) :
    ∀ (n : ℕ) {a : O}, a < r → ExactForest R (List.replicate (n + 1) T) a r
  | 0, a, har => by
    obtain ⟨next, _, hnr, hT⟩ := hstep a har
    rw [List.replicate_one]
    exact exactTree_mono_interval le_rfl hnr.le hT
  | n + 1, a, har => by
    obtain ⟨next, han, hnr, ⟨S₁, hS₁, hT₁⟩⟩ := hstep a har
    obtain ⟨S₂, hS₂, hF₂⟩ := exactForest_replicate_of_step hstep n hnr
    let S : Finset O := insert next (S₁ ∪ S₂)
    refine ⟨S, ?_, ?_⟩
    · intro p hp
      simp only [S, Finset.mem_insert, Finset.mem_union] at hp
      rcases hp with rfl | hp | hp
      · exact ⟨han, hnr.le⟩
      · exact ⟨(hS₁ p hp).1, (hS₁ p hp).2.trans hnr.le⟩
      · exact ⟨han.trans (hS₂ p hp).1, (hS₂ p hp).2⟩
    · rw [List.replicate_succ]
      change ∃ m ∈ S, a < m ∧ m < r ∧ ExactTreeIn R S T a m ∧
        ExactForestIn R S (List.replicate (n + 1) T) m r
      refine ⟨next, Finset.mem_insert_self _ _, han, hnr, ?_, ?_⟩
      · exact exactTreeIn_mono_set
          (Finset.subset_union_left.trans (Finset.subset_insert _ _)) hT₁
      · exact exactForestIn_mono_set
          (Finset.subset_union_right.trans (Finset.subset_insert _ _)) hF₂

/-- Core reflection step for `ExactTree`: given `a < r < d`, `R r d`, and an exact realization of
a nonempty child forest `cs` in `(r, d]`, every `predForest cs n` is realized inside `(a, r]`. -/
theorem exactTree_predForest {R : O → O → Prop} (hR : PosReflect R) :
    ∀ (cs : List PosTree), cs ≠ [] →
      ∀ {S : Finset O} {a r d : O},
        a < r → r < d → R r d → ExactForestIn R S cs r d →
        ∀ n : ℕ, ExactForest R (predForest cs n) a r := by
  suffices ∀ N : ℕ, ∀ cs : List PosTree, sizeOf cs = N → cs ≠ [] →
      ∀ {S : Finset O} {a r d : O},
        a < r → r < d → R r d → ExactForestIn R S cs r d →
        ∀ n : ℕ, ExactForest R (predForest cs n) a r from
    fun cs hcs => this (sizeOf cs) cs rfl hcs
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro cs hN hcs S a r d har hrd hRrd hFcs n
    have hconcat : ∃ us last, cs = us ++ [last] :=
      ⟨cs.dropLast, cs.getLast hcs, (List.dropLast_append_getLast hcs).symm⟩
    obtain ⟨us, last, rfl⟩ := hconcat
    rw [predForest_eq_append]
    cases last with
    | node ds =>
      cases ds with
      | nil =>
        -- `last = .node []`: produce `replicate (n + 1) (.node us)` inside `(a, r]`.
        cases us with
        | nil =>
          -- `cs = [.node []]`: any `cur < r` has `cur < h r < r` via `R r d`.
          refine exactForest_replicate_of_step (fun cur hcur => ?_) n har
          let F : Finset O := {cur, r}
          have hlow : ∀ p ∈ F, p < d := by
            intro p hp
            simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact hcur.trans hrd
            · exact hrd
          obtain ⟨h, hmF, hfixF, hbdF, _⟩ := hR.reflect hRrd F hlow
          have hcur_fix : h cur = cur := hfixF cur (by simp [F]) hcur
          have hlt1 : cur < h r := by
            rw [← hcur_fix]; exact hmF cur (by simp [F]) r (by simp [F]) hcur
          have hlt2 : h r < r := hbdF r (by simp [F])
          exact ⟨h r, hlt1, hlt2, ⟨∅, by simp, hlt1⟩⟩
        | cons u us' =>
          -- `cs = (u :: us') ++ [.node []]`: split at `m < d` and reflect `u :: us'` into `< r`.
          obtain ⟨m, hm, hrm, hmd, hFus, _⟩ := exactForestIn_split_concat (by simp) hFcs
          have hRrm : R r m := hR.down hRrd hrm.le hmd.le
          let S' : Finset O := S.filter fun x => r < x ∧ x ≤ m
          have hFus' : ExactForestIn R S' (u :: us') r m := exactForestIn_filter hFus
          refine exactForest_replicate_of_step (fun cur hcur => ?_) n har
          let F : Finset O := insert cur (insert r (insert m S'))
          have hlow : ∀ p ∈ F, p < d := by
            intro p hp
            simp only [F, Finset.mem_insert] at hp
            rcases hp with rfl | rfl | rfl | hp
            · exact hcur.trans hrd
            · exact hrd
            · exact hmd
            · exact (Finset.mem_filter.mp hp).2.2.trans_lt hmd
          obtain ⟨h, hmF, hfixF, hbdF, hkeepF⟩ := hR.reflect hRrd F hlow
          have mcur : cur ∈ F := Finset.mem_insert_self _ _
          have mr : r ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have mm : m ∈ F :=
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          have hS'F : S' ⊆ F := fun p hp =>
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp))
          have hcur_fix : h cur = cur := hfixF cur mcur hcur
          have hcr' : cur < h r := by rw [← hcur_fix]; exact hmF cur mcur r mr hcur
          have hr'm' : h r < h m := hmF r mr m mm hrm
          have hm'r : h m < r := hbdF m mm
          have hRr'm' : R (h r) (h m) := hkeepF r mr m mm hRrm
          have hFimg : ExactForestIn R (S'.image h) (u :: us') (h r) (h m) :=
            exactForestIn_map hmF hkeepF hS'F mr mm hFus'
          let Snew : Finset O := insert (h r) (insert (h m) (S'.image h))
          refine ⟨h m, hcr'.trans hr'm', hm'r, ⟨Snew, ?_, ?_⟩⟩
          · intro p hp
            simp only [Snew, Finset.mem_insert, Finset.mem_image] at hp
            rcases hp with rfl | rfl | ⟨q, hq, rfl⟩
            · exact ⟨hcr', hr'm'.le⟩
            · exact ⟨hcr'.trans hr'm', le_rfl⟩
            · rcases Finset.mem_filter.mp hq with ⟨_, hrq, hqm⟩
              have hq_lt : h r < h q := hmF r mr q (hS'F hq) hrq
              have hq_le : h q ≤ h m := by
                rcases hqm.lt_or_eq with hlt | rfl
                · exact (hmF q (hS'F hq) m mm hlt).le
                · exact le_rfl
              exact ⟨hcr'.trans hq_lt, hq_le⟩
          · refine ⟨h r, Finset.mem_insert_self _ _,
              h m, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              hcr', hr'm', le_rfl, hRr'm', ?_⟩
            exact exactForestIn_mono_set
              (fun p hp => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)) hFimg
      | cons e es =>
        -- `last = .node (e :: es)`: use IH on `e :: es` (strictly smaller `sizeOf`), then reflect `< r`.
        have hlt_size : sizeOf (e :: es) < N := by
          have hmem : PosTree.node (e :: es) ∈ us ++ [.node (e :: es)] := by simp
          have h1 := List.sizeOf_lt_of_mem hmem
          simp only [PosTree.node.sizeOf_spec] at h1
          omega
        have hne_pf : predForest (e :: es) n ≠ [] := predForest_ne_nil (by simp) n
        -- Extract `(m, hFus_opt, r', d')` where `r < r' < d' ≤ d`, `R r' d'`, and `e :: es` in `(r', d']`.
        cases us with
        | nil =>
          -- `cs = [.node (e :: es)]`: `hFcs : ExactTreeIn R S (.node (e :: es)) r d`.
          rcases hFcs with ⟨r', _, d', _, hrr', hr'd', hd'd, hRr'd', hFes⟩
          have hr'd : r' < d := hr'd'.trans_le hd'd
          have hRrr' : R r r' := hR.down hRrd hrr'.le hr'd.le
          obtain ⟨Spf, hSpf, hFpf⟩ :=
            ih (sizeOf (e :: es)) hlt_size (e :: es) rfl (by simp) hrr' hr'd' hRr'd' hFes n
          -- Reflect `{a, r, r'} ∪ Spf ⊂ d` into `< r` using `R r d`.
          let F : Finset O := insert a (insert r (insert r' Spf))
          have hlow : ∀ p ∈ F, p < d := by
            intro p hp
            simp only [F, Finset.mem_insert] at hp
            rcases hp with rfl | rfl | rfl | hp
            · exact har.trans hrd
            · exact hrd
            · exact hr'd
            · exact (hSpf p hp).2.trans_lt hr'd
          obtain ⟨h, hmF, hfixF, hbdF, hkeepF⟩ := hR.reflect hRrd F hlow
          have ma : a ∈ F := Finset.mem_insert_self _ _
          have mr : r ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have mr' : r' ∈ F :=
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          have hSpfF : Spf ⊆ F := fun p hp =>
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp))
          have ha_fix : h a = a := hfixF a ma har
          have har1 : a < h r := by rw [← ha_fix]; exact hmF a ma r mr har
          have hr1r2 : h r < h r' := hmF r mr r' mr' hrr'
          have hr2r : h r' < r := hbdF r' mr'
          have hRr1r2 : R (h r) (h r') := hkeepF r mr r' mr' hRrr'
          have hFimg : ExactForestIn R (Spf.image h) (predForest (e :: es) n) (h r) (h r') :=
            exactForestIn_map hmF hkeepF hSpfF mr mr' hFpf
          let Snew : Finset O := insert (h r) (insert (h r') (Spf.image h))
          refine ⟨Snew, ?_, ?_⟩
          · intro p hp
            simp only [Snew, Finset.mem_insert, Finset.mem_image] at hp
            rcases hp with rfl | rfl | ⟨q, hq, rfl⟩
            · exact ⟨har1, (hr1r2.trans hr2r).le⟩
            · exact ⟨har1.trans hr1r2, hr2r.le⟩
            · have hq1 : h r < h q := hmF r mr q (hSpfF hq) (hSpf q hq).1
              have hq2 : h q ≤ h r' := by
                rcases (hSpf q hq).2.lt_or_eq with hlt | rfl
                · exact (hmF q (hSpfF hq) r' mr' hlt).le
                · exact le_rfl
              exact ⟨har1.trans hq1, hq2.trans hr2r.le⟩
          · change ExactTreeIn R Snew (.node (predForest (e :: es) n)) a r
            cases hpf : predForest (e :: es) n with
            | nil => exact (hne_pf hpf).elim
            | cons p ps =>
              rw [hpf] at hFimg
              refine ⟨h r, Finset.mem_insert_self _ _,
                h r', Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                har1, hr1r2, hr2r.le, hRr1r2, ?_⟩
              exact exactForestIn_mono_set
                (fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)) hFimg
        | cons u us' =>
          -- `cs = (u :: us') ++ [.node (e :: es)]`: split at `m`, use IH on `e :: es`, combine, reflect.
          obtain ⟨m, hm, hrm, hmd, hFus, hTlast⟩ := exactForestIn_split_concat (by simp) hFcs
          rcases hTlast with ⟨r', _, d', _, hmr', hr'd', hd'd, hRr'd', hFes⟩
          have hr'd : r' < d := hr'd'.trans_le hd'd
          have hrr' : r < r' := hrm.trans hmr'
          have hRrr' : R r r' := hR.down hRrd hrr'.le hr'd.le
          obtain ⟨Spf, hSpf, hFpf⟩ :=
            ih (sizeOf (e :: es)) hlt_size (e :: es) rfl (by simp) hmr' hr'd' hRr'd' hFes n
          let Sus : Finset O := S.filter fun x => r < x ∧ x ≤ m
          have hFus' : ExactForestIn R Sus (u :: us') r m := exactForestIn_filter hFus
          let Scomb : Finset O := insert m (Sus ∪ Spf)
          have hFcomb : ExactForestIn R Scomb ((u :: us') ++ predForest (e :: es) n) r r' :=
            exactForestIn_append_of_split (by simp) hne_pf (Finset.mem_insert_self _ _) hrm hmr'
              (exactForestIn_mono_set
                (Finset.subset_union_left.trans (Finset.subset_insert _ _)) hFus')
              (exactForestIn_mono_set
                (Finset.subset_union_right.trans (Finset.subset_insert _ _)) hFpf)
          have hScomb_bounds : ∀ p ∈ Scomb, r < p ∧ p ≤ r' := by
            intro p hp
            simp only [Scomb, Finset.mem_insert, Finset.mem_union] at hp
            rcases hp with rfl | hp | hp
            · exact ⟨hrm, hmr'.le⟩
            · rcases Finset.mem_filter.mp hp with ⟨_, hrp, hpm⟩
              exact ⟨hrp, hpm.trans hmr'.le⟩
            · exact ⟨hrm.trans (hSpf p hp).1, (hSpf p hp).2⟩
          -- Reflect `{a, r, r'} ∪ Scomb ⊂ d` into `< r` using `R r d`.
          let F : Finset O := insert a (insert r (insert r' Scomb))
          have hlow : ∀ p ∈ F, p < d := by
            intro p hp
            simp only [F, Finset.mem_insert] at hp
            rcases hp with rfl | rfl | rfl | hp
            · exact har.trans hrd
            · exact hrd
            · exact hr'd
            · exact (hScomb_bounds p hp).2.trans_lt hr'd
          obtain ⟨h, hmF, hfixF, hbdF, hkeepF⟩ := hR.reflect hRrd F hlow
          have ma : a ∈ F := Finset.mem_insert_self _ _
          have mr : r ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have mr' : r' ∈ F :=
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          have hScombF : Scomb ⊆ F := fun p hp =>
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp))
          have ha_fix : h a = a := hfixF a ma har
          have har1 : a < h r := by rw [← ha_fix]; exact hmF a ma r mr har
          have hr1r2 : h r < h r' := hmF r mr r' mr' hrr'
          have hr2r : h r' < r := hbdF r' mr'
          have hRr1r2 : R (h r) (h r') := hkeepF r mr r' mr' hRrr'
          have hFimg : ExactForestIn R (Scomb.image h)
              ((u :: us') ++ predForest (e :: es) n) (h r) (h r') :=
            exactForestIn_map hmF hkeepF hScombF mr mr' hFcomb
          let Snew : Finset O := insert (h r) (insert (h r') (Scomb.image h))
          refine ⟨Snew, ?_, ?_⟩
          · intro p hp
            simp only [Snew, Finset.mem_insert, Finset.mem_image] at hp
            rcases hp with rfl | rfl | ⟨q, hq, rfl⟩
            · exact ⟨har1, (hr1r2.trans hr2r).le⟩
            · exact ⟨har1.trans hr1r2, hr2r.le⟩
            · have hq1 : h r < h q := hmF r mr q (hScombF hq) (hScomb_bounds q hq).1
              have hq2 : h q ≤ h r' := by
                rcases (hScomb_bounds q hq).2.lt_or_eq with hlt | rfl
                · exact (hmF q (hScombF hq) r' mr' hlt).le
                · exact le_rfl
              exact ⟨har1.trans hq1, hq2.trans hr2r.le⟩
          · change ExactTreeIn R Snew (.node ((u :: us') ++ predForest (e :: es) n)) a r
            refine ⟨h r, Finset.mem_insert_self _ _,
              h r', Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              har1, hr1r2, hr2r.le, hRr1r2, ?_⟩
            exact exactForestIn_mono_set
              (fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)) hFimg

/-- **Exact positive-reflection lower bound:** under `PosReflect R`, any exact realization of `T`
inside `(a, b]` forces `a + T.val ≤ b`, and for an internal node `.node (c :: cs)` with root `r`,
even `a + (PosTree.node (c :: cs)).val ≤ r`. -/
theorem exactTree_le {R : O → O → Prop} (hR : PosReflect R) :
    ∀ {T : PosTree} {a b : O}, ExactTree R T a b → a + T.val ≤ b := by
  have hmain : ∀ α : O, ∀ (T : PosTree) (a b : O), T.val = α → ExactTree R T a b → a + α ≤ b := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      have hforest : ∀ (fs : List PosTree), (∀ t ∈ fs, t.val < α) →
          ∀ a b : O, ExactForest R fs a b → a + PosTree.valF fs ≤ b := by
        intro fs
        induction fs with
        | nil =>
          intro _ a b ⟨_, _, hab⟩
          change a ≤ b at hab
          simpa using hab
        | cons t ts ihf =>
          intro hlt a b hF
          cases ts with
          | nil =>
            simpa using ih t.val (hlt t (by simp)) t a b rfl hF
          | cons t' ts' =>
            obtain ⟨S, hS, m, hm, ham, hmb, hTt, hFrest⟩ := hF
            have h1 : a + t.val ≤ m :=
              ih t.val (hlt t (by simp)) t a m rfl
                ⟨S.filter fun x => a < x ∧ x ≤ m, fun x hx => (Finset.mem_filter.mp hx).2,
                  exactTreeIn_filter hTt⟩
            have h2 : m + PosTree.valF (t' :: ts') ≤ b :=
              ihf (fun u hu => hlt u (List.mem_cons_of_mem _ hu)) m b
                ⟨S.filter fun x => m < x ∧ x ≤ b, fun x hx => (Finset.mem_filter.mp hx).2,
                  exactForestIn_filter hFrest⟩
            rw [PosTree.valF_cons, ← add_assoc]
            exact (add_le_add h1 le_rfl).trans h2
      intro T a b hval hT
      cases T with
      | node cs =>
        cases cs with
        | nil =>
          rw [← hval, PosTree.val_leaf]
          obtain ⟨_, _, hab⟩ := hT
          change a < b at hab
          exact Order.add_one_le_of_lt hab
        | cons c cs' =>
          obtain ⟨S, _, r, _, d, _, har, hrd, hdb, hRrd, hFcs⟩ := hT
          obtain ⟨hlt_pf, hsup_pf⟩ := valF_predForest_lt_and_iSup (c :: cs') (by simp)
          have hbound (n : ℕ) : a + PosTree.valF (predForest (c :: cs') n) ≤ r := by
            refine hforest (predForest (c :: cs') n) (fun t ht => ?_) a r
              (exactTree_predForest hR (c :: cs') (by simp) har hrd hRrd hFcs n)
            rw [← hval]
            exact (PosTree.val_le_valF_of_mem ht).trans_lt (hlt_pf n)
          have hle_r : a + α ≤ r := by
            rw [← hval, ← hsup_pf,
              (Ordinal.isNormal_add_right a).map_iSup Ordinal.bddAbove_of_small]
            exact Ordinal.iSup_le hbound
          exact hle_r.trans (hrd.le.trans hdb)
  intro T a b hT
  exact hmain T.val T a b rfl hT

/-- Root-level sharpening of `exactTree_le`: for a nonempty child forest `c :: cs`, `a + ω^(valF (c :: cs)) ≤ r`. -/
theorem exactTree_root_le {R : O → O → Prop} (hR : PosReflect R)
    {S : Finset O} {c : PosTree} {cs : List PosTree} {a r d : O}
    (har : a < r) (hrd : r < d) (hRrd : R r d)
    (hFcs : ExactForestIn R S (c :: cs) r d) :
    a + (PosTree.node (c :: cs)).val ≤ r := by
  obtain ⟨hlt_pf, hsup_pf⟩ := valF_predForest_lt_and_iSup (c :: cs) (by simp)
  have hforest : ∀ (fs : List PosTree) (a' b' : O), ExactForest R fs a' b' →
      a' + PosTree.valF fs ≤ b' := by
    intro fs
    induction fs with
    | nil =>
      intro a' b' ⟨_, _, hab⟩
      change a' ≤ b' at hab
      simpa using hab
    | cons t ts ihf =>
      intro a' b' hF
      cases ts with
      | nil => simpa using exactTree_le hR hF
      | cons t' ts' =>
        obtain ⟨S', _, m, _, ham, hmb, hTt, hFrest⟩ := hF
        have h1 : a' + t.val ≤ m :=
          exactTree_le hR ⟨S'.filter fun x => a' < x ∧ x ≤ m,
            fun x hx => (Finset.mem_filter.mp hx).2, exactTreeIn_filter hTt⟩
        have h2 : m + PosTree.valF (t' :: ts') ≤ b' :=
          ihf m b' ⟨S'.filter fun x => m < x ∧ x ≤ b',
            fun x hx => (Finset.mem_filter.mp hx).2, exactForestIn_filter hFrest⟩
        rw [PosTree.valF_cons, ← add_assoc]
        exact (add_le_add h1 le_rfl).trans h2
  rw [← hsup_pf, (Ordinal.isNormal_add_right a).map_iSup Ordinal.bddAbove_of_small]
  exact Ordinal.iSup_le fun n =>
    hforest (predForest (c :: cs) n) a r
      (exactTree_predForest hR (c :: cs) (by simp) har hrd hRrd hFcs n)

end ExactPosTree

/-! ### 2. `ONote` coverage of `< ε₀`, exact greedy `PureR1` realization, and positive `R₁`-rigidity -/

section GreedyPureR1

/-- Normal notation for `ω ↑↑ n` (`omegaTower n`). -/
def towerNote : ℕ → NONote
  | 0 => ⟨ONote.oadd 0 1 0, ONote.NF.zero.oadd 1 ONote.NFBelow.zero⟩
  | n + 1 =>
      let t := towerNote n
      ⟨ONote.oadd t.val 1 0, t.2.oadd 1 ONote.NFBelow.zero⟩

theorem towerNote_repr : ∀ n : ℕ, (towerNote n).repr = omegaTower n
  | 0 => by simp [towerNote, omegaTower, NONote.repr, ONote.repr]
  | n + 1 => by
      change (ONote.oadd (towerNote n).val 1 0).repr = ω ^ omegaTower n
      rw [← towerNote_repr n]
      simp [ONote.repr, NONote.repr]

/-- Every ordinal strictly below `ε₀` is denoted by a normal notation `a : NONote`. -/
theorem exists_nonote_of_lt_eps0 {α : O} (hα : α < eps0) :
    ∃ a : NONote, a.repr = α := by
  have hlt : ∃ n : ℕ, α < omegaTower n := by
    by_contra! hall
    exact not_le_of_gt hα (Ordinal.iSup_le hall)
  obtain ⟨n, hn⟩ := hlt
  rw [← towerNote_repr n] at hn
  exact R1Calculator.exists_nonote_repr_of_lt (towerNote n) hn

/-- Every `ONote` denotes an ordinal strictly below `ε₀`. -/
theorem onote_repr_lt_eps0 : ∀ a : ONote, a.repr < eps0
  | .zero => eps0_pos
  | .oadd e n t => by
      have he : e.repr < eps0 := onote_repr_lt_eps0 e
      have ht : t.repr < eps0 := onote_repr_lt_eps0 t
      have hpow : ω ^ e.repr < eps0 := by
        rw [← omega_opow_eps0]
        exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono he
      have hmul : ω ^ e.repr * (n : O) < eps0 := by
        have h1 : ω ^ e.repr * (n : O) < ω ^ e.repr * ω :=
          (Ordinal.isNormal_mul_right (Ordinal.opow_pos _ Ordinal.omega0_pos)).strictMono
            (Ordinal.natCast_lt_omega0 n)
        have h2 : ω ^ e.repr * ω = ω ^ (e.repr + 1) := by
          rw [Ordinal.opow_add, Ordinal.opow_one]
        have h3 : e.repr + 1 < eps0 := by
          have hlim : Order.IsSuccLimit eps0 := by
            rw [← omega_opow_eps0]
            exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 eps0_pos.ne'
          exact hlim.add_one_lt he
        have h4 : ω ^ (e.repr + 1) < eps0 := by
          rw [← omega_opow_eps0]
          exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h3
        exact h1.trans (h2 ▸ h4)
      have hadd : ω ^ e.repr * (n : O) + t.repr < eps0 := by
        rw [← omega_opow_eps0]
        exact Ordinal.isPrincipal_add_omega0_opow eps0 (by simpa [omega_opow_eps0] using hmul)
          (by simpa [omega_opow_eps0] using ht)
      simpa [ONote.repr] using hadd

theorem nonote_repr_lt_eps0 (a : NONote) : a.repr < eps0 :=
  onote_repr_lt_eps0 a.val

/-- Convert any `ONote` into a `PosTree` forest whose `PosTree.valF` equals `a.repr`. -/
def forestOfONote : ONote → List PosTree
  | .zero => []
  | .oadd e n t => List.replicate n.1 (.node (forestOfONote e)) ++ forestOfONote t

theorem valF_forestOfONote : ∀ a : ONote, PosTree.valF (forestOfONote a) = a.repr
  | .zero => by simp [forestOfONote]
  | .oadd e n t => by
      simp [forestOfONote, PosTree.valF_append, PosTree.valF_replicate, PosTree.val_node,
        valF_forestOfONote e, valF_forestOfONote t, ONote.repr]
      rfl

theorem forestOfONote_ne_nil {a : ONote} (ha : a ≠ 0) : forestOfONote a ≠ [] := by
  cases a with
  | zero => exact (ha rfl).elim
  | oadd e n t =>
    simp only [forestOfONote, ne_eq, List.append_eq_nil_iff, List.replicate_eq_nil_iff, not_and]
    intro hn
    exact absurd hn n.pos.ne'

/-- Helper: concatenate two `ExactForest` witnesses on consecutive intervals `(a, m]` and `(m, b]`. -/
theorem exactForest_append {R : O → O → Prop} {us vs : List PosTree} {a m b : O}
    (ham : a ≤ m) (hmb : m ≤ b)
    (hu : ExactForest R us a m) (hv : ExactForest R vs m b) :
    ExactForest R (us ++ vs) a b := by
  cases us with
  | nil =>
    obtain ⟨Sv, hSv, hFv⟩ := hv
    refine ⟨Sv, fun p hp => ⟨ham.trans_lt (hSv p hp).1, (hSv p hp).2⟩, ?_⟩
    cases vs with
    | nil => exact ham.trans hmb
    | cons v vs' =>
      cases vs' with
      | nil =>
        have h : ExactTree R v m b := ⟨Sv, hSv, hFv⟩
        exact (exactTree_mono_interval ham le_rfl h).choose_spec.2 |> fun _ =>
          by
            -- directly adjust `a ≤ m` on `ExactTreeIn`
            cases v with
            | node cs =>
              cases cs with
              | nil => change m < b at hFv; exact ham.trans_lt hFv
              | cons c cs' =>
                rcases hFv with ⟨r, hr, d, hd, hmr, hrd, hdb, hR, hf⟩
                exact ⟨r, hr, d, hd, ham.trans_lt hmr, hrd, hdb, hR, hf⟩
      | cons v' vs'' =>
        rcases hFv with ⟨m', hm', hmm', hm'b, htv, hfv⟩
        refine ⟨m', hm', ham.trans_lt hmm', hm'b, ?_, hfv⟩
        cases v with
        | node cs =>
          cases cs with
          | nil => change m < m' at htv; exact ham.trans_lt htv
          | cons c cs' =>
            rcases htv with ⟨r, hr, d, hd, hmr, hrd, hdm', hR, hf⟩
            exact ⟨r, hr, d, hd, ham.trans_lt hmr, hrd, hdm', hR, hf⟩
  | cons u us' =>
    cases vs with
    | nil =>
      rw [List.append_nil]
      obtain ⟨Su, hSu, hFu⟩ := hu
      refine ⟨Su, fun p hp => ⟨(hSu p hp).1, (hSu p hp).2.trans hmb⟩, ?_⟩
      -- lift `m ≤ b` on `ExactForestIn`
      have lift : ∀ (fs : List PosTree) (x y z : O), y ≤ z →
          ExactForestIn R Su fs x y → ExactForestIn R Su fs x z := by
        intro fs
        induction fs with
        | nil => intro x y z hyz hxy; change x ≤ y at hxy; exact hxy.trans hyz
        | cons t ts ih =>
          intro x y z hyz hF
          cases ts with
          | nil => exact exactTreeIn_mono_right hyz hF
          | cons t' ts' =>
            rcases hF with ⟨m', hm', hxm', hm'y, htt, hft⟩
            exact ⟨m', hm', hxm', hm'y.trans_le hyz, htt, ih m' y z hyz hft⟩
      exact lift (u :: us') a m b hmb hFu
    | cons v vs' =>
      obtain ⟨Su, hSu, hFu⟩ := hu
      obtain ⟨Sv, hSv, hFv⟩ := hv
      -- Since `u :: us'` and `v :: vs'` are nonempty, `a < m` and `m < b` follow from `hFu`, `hFv`.
      have hne_lt : ∀ (fs : List PosTree) (S : Finset O) (x y : O), fs ≠ [] →
          ExactForestIn R S fs x y → x < y := by
        intro fs S x y hne hF
        cases fs with
        | nil => exact (hne rfl).elim
        | cons t ts =>
          cases ts with
          | nil =>
            cases t with
            | node cs =>
              cases cs with
              | nil => exact hF
              | cons c cs' =>
                rcases hF with ⟨r, _, d, _, hxr, hrd, hdy, _, _⟩
                exact hxr.trans (hrd.trans_le hdy)
          | cons t' ts' =>
            rcases hF with ⟨m', _, hxm', hm'y, _, _⟩
            exact hxm'.trans hm'y
      have ham_lt : a < m := hne_lt (u :: us') Su a m (by simp) hFu
      have hmb_lt : m < b := hne_lt (v :: vs') Sv m b (by simp) hFv
      let S : Finset O := insert m (Su ∪ Sv)
      refine ⟨S, ?_, ?_⟩
      · intro p hp
        simp only [S, Finset.mem_insert, Finset.mem_union] at hp
        rcases hp with rfl | hp | hp
        · exact ⟨ham_lt, hmb⟩
        · exact ⟨(hSu p hp).1, (hSu p hp).2.trans hmb⟩
        · exact ⟨ham_lt.trans (hSv p hp).1, (hSv p hp).2⟩
      · exact exactForestIn_append_of_split (by simp) (by simp)
          (Finset.mem_insert_self _ _) ham_lt hmb_lt
          (exactForestIn_mono_set
            (Finset.subset_union_left.trans (Finset.subset_insert _ _)) hFu)
          (exactForestIn_mono_set
            (Finset.subset_union_right.trans (Finset.subset_insert _ _)) hFv)

/-- **Exact greedy realization in `PureR1.R1`:** for every normal notation `a` and every normal
base `r`, `forestOfONote a` is realized by `PureR1.R1` inside `(r.repr, r.repr + (principalSum a).repr]`. -/
theorem exactForest_pureR1_greedy :
    ∀ {a : ONote}, a.NF → ∀ (r : NONote),
      ExactForest R1Calculator.PureR1.R1 (forestOfONote a)
        r.repr (r.repr + (R1Calculator.principalSum a).repr)
  | .zero, _, r => by
      refine ⟨∅, by simp, ?_⟩
      change r.repr ≤ r.repr + (R1Calculator.principalSum 0).repr
      simp [R1Calculator.principalSum]
  | .oadd e n t, ha, r => by
      haveI : ONote.NF r.val := r.2
      haveI : ONote.NF e := ha.fst
      haveI : ONote.NF t := ha.snd
      haveI : ONote.NF (R1Calculator.principalSum e) := R1Calculator.principalSum_nf ha.fst
      -- Step block for one copy of `.node (forestOfONote e)` starting at any `b : NONote`:
      let block : ONote := ONote.oadd e 1 0 + R1Calculator.principalSum e
      have hblock_nf : ONote.NF block := ONote.add_nf _ _
      have hblock_repr : block.repr = ω ^ e.repr + (R1Calculator.principalSum e).repr := by
        simp [block, ONote.repr_add, ONote.repr]
      have hstep_copy : ∀ (b : NONote),
          ExactTree R1Calculator.PureR1.R1 (.node (forestOfONote e))
            b.repr (b.repr + block.repr) := by
        intro b
        haveI : ONote.NF b.val := b.2
        by_cases he0 : e = 0
        · subst he0
          refine ⟨∅, by simp, ?_⟩
          change b.repr < b.repr + block.repr
          rw [hblock_repr]
          simp [R1Calculator.principalSum]
        · haveI : ONote.NF (ONote.oadd e 1 0) := ha.fst.oadd 1 ONote.NFBelow.zero
          let r1 : NONote := ⟨b.val + ONote.oadd e 1 0, ONote.add_nf b.val (ONote.oadd e 1 0)⟩
          have hr1_repr : r1.repr = b.repr + ω ^ e.repr := by
            simp [r1, NONote.repr, ONote.repr_add, ONote.repr]
          have hd_eq : (R1Calculator.endpointNF r1).repr = b.repr + block.repr := by
            have h := R1Calculator.endpoint_add_right_repr b.2
              (ha.fst.oadd 1 ONote.NFBelow.zero) (by intro h; cases h)
            have hep : (R1Calculator.endpoint (ONote.oadd e 1 0)).repr =
                ω ^ e.repr + (R1Calculator.principalSum e).repr := by
              rw [R1Calculator.endpoint_principal_repr e ha.fst]
              simp [ONote.repr]
            change (R1Calculator.endpoint (b.val + ONote.oadd e 1 0)).repr = _
            rw [h, hep, hblock_repr]
            rfl
          have hR1 : R1Calculator.PureR1.R1 r1.repr (b.repr + block.repr) := by
            rw [← hd_eq]
            exact (R1Calculator.PureR1.endpoint_isGreatest r1).1
          have hbr1 : b.repr < r1.repr := by
            rw [hr1_repr]
            exact lt_add_of_pos_right _ (Ordinal.opow_pos _ Ordinal.omega0_pos)
          have hr1d : r1.repr < b.repr + block.repr := by
            rw [hr1_repr, hblock_repr, ← add_assoc]
            exact lt_add_of_pos_right _ (R1Calculator.principalSum_repr_pos ha.fst he0)
          obtain ⟨Se, hSe, hFe⟩ := exactForest_pureR1_greedy ha.fst r1
          have hFe_eq : r1.repr + (R1Calculator.principalSum e).repr = b.repr + block.repr := by
            rw [hr1_repr, hblock_repr, add_assoc]
          rw [hFe_eq] at hSe hFe
          let S : Finset O := insert r1.repr (insert (b.repr + block.repr) Se)
          refine ⟨S, ?_, ?_⟩
          · intro p hp
            simp only [S, Finset.mem_insert] at hp
            rcases hp with rfl | rfl | hp
            · exact ⟨hbr1, hr1d.le⟩
            · exact ⟨hbr1.trans hr1d, le_rfl⟩
            · exact ⟨hbr1.trans (hSe p hp).1, (hSe p hp).2⟩
          · cases hfe : forestOfONote e with
            | nil => exact (forestOfONote_ne_nil he0 hfe).elim
            | cons c cs =>
              rw [hfe] at hFe
              exact ⟨r1.repr, Finset.mem_insert_self _ _,
                b.repr + block.repr, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                hbr1, hr1d, le_rfl, hR1,
                exactForestIn_mono_set
                  (fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)) hFe⟩
      -- Iterate `k` copies of `block`:
      have hiter : ∀ (k : ℕ) (b : NONote),
          ∃ (b' : NONote),
            b'.repr = b.repr + block.repr * (k : O) ∧
            ExactForest R1Calculator.PureR1.R1
              (List.replicate k (.node (forestOfONote e))) b.repr b'.repr := by
        intro k
        induction k with
        | zero =>
          intro b
          exact ⟨b, by simp, ⟨∅, by simp, le_rfl⟩⟩
        | succ k ih =>
          intro b
          let b1 : NONote := ⟨b.val + block, ONote.add_nf b.val block⟩
          have hb1_repr : b1.repr = b.repr + block.repr := by
            simp [b1, NONote.repr, ONote.repr_add]
          have h1 : ExactForest R1Calculator.PureR1.R1
              [.node (forestOfONote e)] b.repr b1.repr := by
            rw [hb1_repr]
            exact hstep_copy b
          obtain ⟨b2, hb2_repr, h2⟩ := ih b1
          refine ⟨b2, ?_, ?_⟩
          · rw [hb2_repr, hb1_repr, add_assoc]
            congr 1
            calc block.repr + block.repr * (k : O)
                = block.repr * 1 + block.repr * (k : O) := by rw [mul_one]
              _ = block.repr * (1 + (k : O)) := by rw [← mul_add]
              _ = block.repr * ((k + 1 : ℕ) : O) := by
                  congr 1; rw [← Nat.cast_one, ← Nat.cast_add, add_comm]
          · have hrep : List.replicate (k + 1) (PosTree.node (forestOfONote e)) =
                [PosTree.node (forestOfONote e)] ++ List.replicate k (PosTree.node (forestOfONote e)) := rfl
            rw [hrep]
            exact exactForest_append
              (by rw [hb1_repr]; exact le_self_add)
              (by rw [hb2_repr]; exact le_self_add) h1 h2
      obtain ⟨bn, hbn_repr, hFn⟩ := hiter n.1 r
      have hFt := exactForest_pureR1_greedy ha.snd bn
      have hsum : bn.repr + (R1Calculator.principalSum t).repr =
          r.repr + (R1Calculator.principalSum (.oadd e n t)).repr := by
        rw [hbn_repr, R1Calculator.principalSum_step_repr n ha, hblock_repr, add_assoc]
        rfl
      rw [hsum] at hFt
      simpa [forestOfONote] using
        exactForest_append (by rw [hbn_repr]; exact le_self_add)
          (by rw [← hsum]; exact le_self_add) hFn hFt

/-- Drop the last unit `ω^(lastExponent a)` from a normal `ONote` `a`. -/
def initPart : ONote → ONote
  | .zero => .zero
  | .oadd e n .zero =>
      if h : 1 < n.1 then .oadd e ⟨n.1 - 1, by omega⟩ .zero else .zero
  | .oadd e n (.oadd f m t) => .oadd e n (initPart (.oadd f m t))

theorem initPart_nfBelow : ∀ {a : ONote} {d : O}, ONote.NFBelow a d →
    ONote.NFBelow (initPart a) d
  | .zero, _, _ => ONote.NFBelow.zero
  | .oadd e n .zero, d, h => by
      simp only [initPart]
      split_ifs with h1
      · exact ONote.NFBelow.oadd h.fst ONote.NFBelow.zero h.lt
      · exact ONote.NFBelow.zero
  | .oadd e n (.oadd f m t), d, h => by
      simp only [initPart]
      exact ONote.NFBelow.oadd h.fst (initPart_nfBelow h.snd) h.lt

theorem initPart_nf : ∀ {a : ONote}, a.NF → (initPart a).NF
  | .zero, _ => ONote.NF.zero
  | .oadd e n .zero, h => by
      simp only [initPart]
      split_ifs with h1
      · exact h.fst.oadd _ ONote.NFBelow.zero
      · exact ONote.NF.zero
  | .oadd e n (.oadd f m t), h => by
      simp only [initPart]
      exact h.fst.oadd n (initPart_nfBelow h.snd')

theorem initPart_add_lastExponent : ∀ {a : ONote}, a.NF → a ≠ 0 →
    (initPart a).repr + ω ^ (R1Calculator.lastExponent a).repr = a.repr
  | .zero, _, ha0 => (ha0 rfl).elim
  | .oadd e n .zero, _, _ => by
      simp only [initPart, R1Calculator.lastExponent, ONote.repr, add_zero]
      split_ifs with h1
      · simp only [ONote.repr, add_zero]
        calc ω ^ e.repr * ((n.1 - 1 : ℕ) : O) + ω ^ e.repr
            = ω ^ e.repr * ((n.1 - 1 : ℕ) : O) + ω ^ e.repr * 1 := by rw [mul_one]
          _ = ω ^ e.repr * (((n.1 - 1 : ℕ) : O) + 1) := by rw [← mul_add]
          _ = ω ^ e.repr * (n.1 : O) := by
              congr 1
              have : (n.1 - 1) + 1 = n.1 := by omega
              exact_mod_cast this
      · have hpos : 0 < n.1 := n.pos
        have hn1 : n.1 = 1 := by omega
        have hn1' : (n : ℕ) = 1 := hn1
        simp [hn1']
  | .oadd e n (.oadd f m t), h, _ => by
      simp only [initPart, R1Calculator.lastExponent, ONote.repr]
      rw [add_assoc, initPart_add_lastExponent h.snd (by intro hz; cases hz)]
      rfl

theorem initPart_repr_lt {a : ONote} (ha : a.NF) (ha0 : a ≠ 0) :
    (initPart a).repr < a.repr := by
  rw [← initPart_add_lastExponent ha ha0]
  exact lt_add_of_pos_right _ (Ordinal.opow_pos _ Ordinal.omega0_pos)

/-- `PosReflect` instance for `PureR1.R1`. -/
theorem posReflect_pureR1 : PosReflect R1Calculator.PureR1.R1 where
  down h hab hbc := R1Calculator.PureR1.R1_between h hab hbc
  reflect h F hlow := by
    have href := (R1Calculator.PureR1.R1_iff_finiteReflection _ _).mp h
    obtain ⟨f, hbd, hfix, hpres⟩ := href.2 F hlow
    exact ⟨f, fun p hp q hq hpq => (hpres.2.1 p hp q hq).mpr hpq, hfix, hbd,
      fun u hu v hv huv => (hpres.2.2 u hu v hv).mpr huv⟩

/-- **Relative positive `R₁`-isominimality below `c`:**
if `b < α < c < ε₀` and every `s ∈ (b, α]` has `endpoint s < c`, then there is a finite
`U ⊂ c` containing `{b, α}` such that every strictly increasing `PureR1.R1`-preserving map
`h : U → O` with `b ≤ h b` satisfies `α ≤ h α`. -/
theorem exists_relative_isominimal {b α c : O}
    (hbα : b < α) (hαc : α < c) (hc : c < eps0)
    (hend : ∀ s, b < s → s ≤ α → ∀ r : NONote, r.repr = s →
      (R1Calculator.endpointNF r).repr < c) :
    ∃ U : Finset O, (∀ x ∈ U, x < c) ∧ b ∈ U ∧ α ∈ U ∧
      ∀ h : O → O,
        (∀ x ∈ U, ∀ y ∈ U, x < y → h x < h y) →
        (∀ x ∈ U, ∀ y ∈ U, R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (h x) (h y)) →
        b ≤ h b → α ≤ h α := by
  induction α using WellFoundedLT.induction generalizing b with
  | ind α ih =>
    obtain ⟨a, ha_eq⟩ := exists_nonote_of_lt_eps0 (hαc.trans hc)
    have ha0 : a.val ≠ 0 := by
      intro hz
      have : α = 0 := by rw [← ha_eq]; simp [NONote.repr, hz]
      exact not_lt_zero (this ▸ hbα)
    let σ : O := (initPart a.val).repr
    let e : ONote := R1Calculator.lastExponent a.val
    have he_nf : e.NF := R1Calculator.lastExponent_nf a.2
    have hσα : σ + ω ^ e.repr = α := by
      rw [← ha_eq]; exact initPart_add_lastExponent a.2 ha0
    have hσ_lt : σ < α := by
      rw [← ha_eq]; exact initPart_repr_lt a.2 ha0
    have hep_lt : (R1Calculator.endpointNF a).repr < c := hend α hbα le_rfl a ha_eq
    have hep_eq : (R1Calculator.endpointNF a).repr = α + (R1Calculator.principalSum e).repr := by
      change (R1Calculator.endpoint a.val).repr = _
      haveI : ONote.NF a.val := a.2
      haveI : ONote.NF (R1Calculator.principalSum e) := R1Calculator.principalSum_nf he_nf
      rw [R1Calculator.endpoint, ONote.repr_add]
      change a.repr + _ = _
      rw [ha_eq]
    -- Helper: build a finite witness `U_T ⊆ [α, endpoint a]` giving `base < h α → base + ω^e ≤ h α`.
    have htree_step : ∀ (base : O), base < α → base + ω ^ e.repr = α →
        ∃ UT : Finset O, (∀ x ∈ UT, x < c) ∧ α ∈ UT ∧
          ∀ h : O → O,
            (∀ x ∈ UT, ∀ y ∈ UT, x < y → h x < h y) →
            (∀ x ∈ UT, ∀ y ∈ UT, R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (h x) (h y)) →
            base < h α → α ≤ h α := by
      intro base hbase_lt hbase_eq
      by_cases he0 : e = 0
      · refine ⟨{α}, fun x hx => by simp at hx; rwa [hx], Finset.mem_singleton_self _,
          fun h _ _ hlt => ?_⟩
        have h1 : base + 1 = α := by rw [← hbase_eq, he0]; simp
        have h2 := Order.add_one_le_of_lt hlt
        rwa [h1] at h2
      · obtain ⟨Se, hSe, hFe⟩ := exactForest_pureR1_greedy he_nf a
        rw [ha_eq, ← hep_eq] at hSe hFe
        have hR1 : R1Calculator.PureR1.R1 α (R1Calculator.endpointNF a).repr := by
          rw [← ha_eq]; exact (R1Calculator.PureR1.endpoint_isGreatest a).1
        have hα_lt_ep : α < (R1Calculator.endpointNF a).repr := by
          rw [hep_eq]
          exact lt_add_of_pos_right _ (R1Calculator.principalSum_repr_pos he_nf he0)
        let UT : Finset O := insert α (insert (R1Calculator.endpointNF a).repr Se)
        refine ⟨UT, ?_, Finset.mem_insert_self _ _, fun h hmono hkeep hbase_hα => ?_⟩
        · intro x hx
          simp only [UT, Finset.mem_insert] at hx
          rcases hx with rfl | rfl | hx
          · exact hαc
          · exact hep_lt
          · exact (hSe x hx).2.trans_lt hep_lt
        · have mα : α ∈ UT := Finset.mem_insert_self _ _
          have mep : (R1Calculator.endpointNF a).repr ∈ UT :=
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have hSeUT : Se ⊆ UT := fun x hx =>
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
          have hFimg : ExactForestIn R1Calculator.PureR1.R1 (Se.image h)
              (forestOfONote e) (h α) (h (R1Calculator.endpointNF a).repr) :=
            exactForestIn_map hmono hkeep hSeUT mα mep hFe
          have hRh : R1Calculator.PureR1.R1 (h α) (h (R1Calculator.endpointNF a).repr) :=
            hkeep α mα _ mep hR1
          have hlt_h : h α < h (R1Calculator.endpointNF a).repr :=
            hmono α mα _ mep hα_lt_ep
          cases hfe : forestOfONote e with
          | nil => exact (forestOfONote_ne_nil he0 hfe).elim
          | cons t ts =>
            rw [hfe] at hFimg
            have hle := exactTree_root_le posReflect_pureR1 hbase_hα hlt_h hRh hFimg
            rw [PosTree.val_node, ← hfe, valF_forestOfONote, hbase_eq] at hle
            exact hle
    by_cases hσb : σ ≤ b
    · -- Subcase 1: `σ ≤ b < α = σ + ω^e`, so `b + ω^e = α`.
      have hb_eq : b + ω ^ e.repr = α := by
        have hsub_lt : b - σ < ω ^ e.repr := by
          have := Ordinal.add_sub_cancel_of_le hσb
          rw [← hσα] at hbα
          rw [← this] at hbα
          exact (add_lt_add_iff_left σ).mp hbα
        calc b + ω ^ e.repr = (σ + (b - σ)) + ω ^ e.repr := by
              rw [Ordinal.add_sub_cancel_of_le hσb]
          _ = σ + ((b - σ) + ω ^ e.repr) := by rw [add_assoc]
          _ = σ + ω ^ e.repr := by rw [Ordinal.add_of_omega0_opow_le hsub_lt le_rfl]
          _ = α := hσα
      obtain ⟨UT, hUTc, hαUT, hUT⟩ := htree_step b hbα hb_eq
      let U : Finset O := insert b UT
      refine ⟨U, ?_, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hαUT,
        fun h hmono hkeep hbh => ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hbα.trans hαc
        · exact hUTc x hx
      · have hsub : UT ⊆ U := Finset.subset_insert _ _
        have hbhα : b < h α := hbh.trans_lt
          (hmono b (Finset.mem_insert_self _ _) α (Finset.mem_insert_of_mem hαUT) hbα)
        exact hUT h (fun x hx y hy => hmono x (hsub hx) y (hsub hy))
          (fun x hx y hy => hkeep x (hsub hx) y (hsub hy)) hbhα
    · -- Subcase 2: `b < σ < α < c`.
      have hbσ : b < σ := lt_of_not_ge hσb
      obtain ⟨Uσ, hUσc, hbUσ, hσUσ, hUσ⟩ := ih σ hσ_lt hbσ (hσ_lt.trans hαc)
        (fun s hbs hsσ r hr => hend s hbs (hsσ.trans hσ_lt.le) r hr)
      obtain ⟨UT, hUTc, hαUT, hUT⟩ := htree_step σ hσ_lt hσα
      let U : Finset O := Uσ ∪ UT
      refine ⟨U, ?_, Finset.mem_union_left _ hbUσ, Finset.mem_union_right _ hαUT,
        fun h hmono hkeep hbh => ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact hUσc x hx
        · exact hUTc x hx
      · have hσh : σ ≤ h σ := hUσ h
          (fun x hx y hy => hmono x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy))
          (fun x hx y hy => hkeep x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy))
          hbh
        have hσhα : σ < h α := hσh.trans_lt
          (hmono σ (Finset.mem_union_left _ hσUσ) α (Finset.mem_union_right _ hαUT) hσ_lt)
        exact hUT h
          (fun x hx y hy => hmono x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy))
          (fun x hx y hy => hkeep x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy))
          hσhα

/-- **Unanchored positive `R₁`-isominimality below `c`:**
if `α < c < ε₀` and every `s ≤ α` has `endpoint s < c`, then there is a finite `U ⊂ c`
with `α ∈ U` such that every strictly increasing `PureR1.R1`-preserving `h : U → O`
satisfies `α ≤ h α`. -/
theorem exists_isominimal_below {α c : O} (hαc : α < c) (hc : c < eps0)
    (hend : ∀ s ≤ α, ∀ r : NONote, r.repr = s →
      (R1Calculator.endpointNF r).repr < c) :
    ∃ U : Finset O, (∀ x ∈ U, x < c) ∧ α ∈ U ∧
      ∀ h : O → O,
        (∀ x ∈ U, ∀ y ∈ U, x < y → h x < h y) →
        (∀ x ∈ U, ∀ y ∈ U, R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (h x) (h y)) →
        α ≤ h α := by
  by_cases hα0 : α = 0
  · subst hα0
    exact ⟨{0}, fun x hx => by simp at hx; rwa [hx], Finset.mem_singleton_self _,
      fun _ _ _ => zero_le⟩
  · have hpos : (0 : O) < α := pos_iff_ne_zero.mpr hα0
    obtain ⟨U, hUc, _, hαU, hU⟩ :=
      exists_relative_isominimal hpos hαc hc (fun s _ hs r hr => hend s hs r hr)
    exact ⟨U, hUc, hαU, fun h hmono hkeep => hU h hmono hkeep (zero_le)⟩

/-- Shift invariance of `PureR1.R1` on positive offsets below `ε₀`:
for any `r, u : NONote` with `u ≠ 0` and any `v : O`, `R1 (r + u) (r + v) ↔ R1 u v`. -/
theorem pureR1_add_left_iff (r u : NONote) (hu0 : u.val ≠ 0) (v : O) :
    R1Calculator.PureR1.R1 (r.repr + u.repr) (r.repr + v) ↔
      R1Calculator.PureR1.R1 u.repr v := by
  let ru : NONote := ⟨r.val + u.val, ONote.add_nf r.val u.val⟩
  have hru_repr : ru.repr = r.repr + u.repr := by
    simp [ru, NONote.repr, ONote.repr_add]
  have hep : (R1Calculator.endpointNF ru).repr = r.repr + (R1Calculator.endpointNF u).repr := by
    change (R1Calculator.endpoint (r.val + u.val)).repr = _
    exact R1Calculator.endpoint_add_right_repr r.2 u.2 hu0
  rw [← hru_repr, R1Calculator.PureR1.endpoint_semantic ru, R1Calculator.PureR1.endpoint_semantic u,
    hru_repr, hep, add_le_add_iff_left, add_le_add_iff_left]

/-- **Positive `R₁`-rigidity for pinned non-top moves:**
for every `α < β < ε₀`, there exists a finite `F ⊂ β + 1` with `β ∈ F` such that no
strictly increasing `PureR1.R1`-preserving map `h : F → O` can send `h β = α`. -/
theorem not_eq_of_R1_preserving {α β : O} (hαβ : α < β) (hβ : β < eps0) :
    ∃ F : Finset O, (∀ x ∈ F, x ≤ β) ∧ β ∈ F ∧
      ∀ h : O → O,
        (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) →
        (∀ x ∈ F, ∀ y ∈ F, R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (h x) (h y)) →
        h β ≠ α := by
  induction α using WellFoundedLT.induction generalizing β with
  | ind α ih =>
    by_cases hreach : ∃ r ≤ α, R1Calculator.PureR1.R1 r β
    · -- Case I: some `r ≤ α` satisfies `R1 r β`. Take the least such `r`.
      let r : O := WellFounded.min Ordinal.lt_wf {r : O | r ≤ α ∧ R1Calculator.PureR1.R1 r β} hreach
      have hr_mem : r ≤ α ∧ R1Calculator.PureR1.R1 r β :=
        WellFounded.min_mem Ordinal.lt_wf _ hreach
      have hr_min : ∀ u < r, ¬ (u ≤ α ∧ R1Calculator.PureR1.R1 u β) :=
        fun u hu hmem => WellFounded.not_lt_min Ordinal.lt_wf _ hmem hu
      have hr_min_alpha : ∀ u < r, ¬ R1Calculator.PureR1.R1 u α := by
        intro u hur huα
        have hu_le_r : u ≤ r := hur.le
        have hu_le_α : u ≤ α := hu_le_r.trans hr_mem.1
        have hu_r : R1Calculator.PureR1.R1 u r :=
          R1Calculator.PureR1.R1_between huα hu_le_r hr_mem.1
        exact hr_min u hur ⟨hu_le_α, R1Calculator.PureR1.R1_trans hu_r hr_mem.2⟩
      rcases hr_mem.1.eq_or_lt with hreq | hrα
      · -- Subcase Ia: `r = α`, so `α` is `Min1` and `R1 α β`.
        refine ⟨{α, β}, ?_, by simp, fun h hmono hkeep hEq => ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hαβ.le
          · exact le_rfl
        · have hlt : h α < α := hEq ▸ hmono α (by simp) β (by simp) hαβ
          have hR : R1Calculator.PureR1.R1 (h α) α :=
            hEq ▸ hkeep α (by simp) β (by simp) (hreq ▸ hr_mem.2)
          exact hr_min_alpha (h α) (hreq.symm ▸ hlt) hR
      · -- Subcase Ib: `r < α < β` and `R1 r β`. Shift down by `r`!
        obtain ⟨rn, hrn_eq⟩ := exists_nonote_of_lt_eps0 (hrα.trans (hαβ.trans hβ))
        have hr_ne0 : r ≠ 0 := by
          intro hz
          have h0 : R1Calculator.PureR1.R1 0 β := hz ▸ hr_mem.2
          have h0_eq : β = 0 := by
            have := (R1Calculator.PureR1.endpoint_semantic ⟨0, ONote.NF.zero⟩ β).mp
              (by simpa [NONote.repr] using h0)
            have hep0 : (R1Calculator.endpointNF ⟨0, ONote.NF.zero⟩).repr = 0 := by
              simp [R1Calculator.endpointNF, R1Calculator.endpoint, NONote.repr]
            rw [hep0] at this
            exact le_antisymm this.2 (zero_le)
          exact not_lt_zero (h0_eq ▸ hαβ)
        have hrn_ne0 : rn.val ≠ 0 := by
          intro hz; apply hr_ne0; rw [← hrn_eq]; simp [NONote.repr, hz]
        let e : ONote := R1Calculator.lastExponent rn.val
        have he_nf : e.NF := R1Calculator.lastExponent_nf rn.2
        have hβ_le_ep : β ≤ (R1Calculator.endpointNF rn).repr :=
          ((R1Calculator.PureR1.endpoint_semantic rn β).mp (hrn_eq.symm ▸ hr_mem.2)).2
        have hep_eq : (R1Calculator.endpointNF rn).repr = r + (R1Calculator.principalSum e).repr := by
          change (R1Calculator.endpoint rn.val).repr = _
          haveI : ONote.NF rn.val := rn.2
          haveI : ONote.NF (R1Calculator.principalSum e) := R1Calculator.principalSum_nf he_nf
          rw [R1Calculator.endpoint, ONote.repr_add]
          change rn.repr + _ = _
          rw [hrn_eq]
        have hβ_lt_add : β < r + ω ^ e.repr := by
          refine hβ_le_ep.trans_lt ?_
          rw [hep_eq]
          exact (Ordinal.isNormal_add_right r).strictMono
            (R1Calculator.principalSum_repr_lt_omega_opow he_nf)
        have he_le_r : ω ^ e.repr ≤ r := by
          rw [← hrn_eq]
          change ω ^ e.repr ≤ rn.val.repr
          rw [← initPart_add_lastExponent rn.2 hrn_ne0]
          exact le_add_self
        let α' : O := α - r
        let β' : O := β - r
        have hα'_add : r + α' = α := Ordinal.add_sub_cancel_of_le hrα.le
        have hβ'_add : r + β' = β := Ordinal.add_sub_cancel_of_le (hrα.le.trans hαβ.le)
        have hα'β' : α' < β' := by
          rw [← add_lt_add_iff_left r, hα'_add, hβ'_add]
          exact hαβ
        have hα'_lt_α : α' < α := by
          have h1 : α' < ω ^ e.repr := by
            rw [← add_lt_add_iff_left r, hα'_add]
            exact hαβ.trans hβ_lt_add
          exact h1.trans_le (he_le_r.trans hrα.le)
        have hβ'_lt_eps0 : β' < eps0 := (Ordinal.sub_le_self β r).trans_lt hβ
        obtain ⟨F', hF'le, hβ'F', hF'⟩ := ih α' hα'_lt_α hα'β' hβ'_lt_eps0
        let F : Finset O := insert r (F'.image (r + ·))
        refine ⟨F, ?_, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨β', hβ'F', hβ'_add⟩),
          fun h hmono hkeep hEq => ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hrα.le.trans hαβ.le
          · rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
            calc r + u ≤ r + β' := add_le_add_right (hF'le u hu) r
              _ = β := hβ'_add
        · have mr : r ∈ F := Finset.mem_insert_self _ _
          have mβ : β ∈ F := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨β', hβ'F', hβ'_add⟩)
          have hr_le_hr : r ≤ h r := by
            by_contra! hlt
            exact hr_min_alpha (h r) hlt (hEq ▸ hkeep r mr β mβ hr_mem.2)
          let h' : O → O := fun u => h (r + u) - r
          have hh'_add : ∀ u ∈ F', r + h' u = h (r + u) := by
            intro u hu
            have hle : r ≤ h (r + u) := by
              by_cases hu0 : u = 0
              · simpa [hu0] using hr_le_hr
              · have hru_gt : r < r + u :=
                  lt_add_of_pos_right r (pos_iff_ne_zero.mpr hu0)
                have mru : r + u ∈ F :=
                  Finset.mem_insert_of_mem (Finset.mem_image_of_mem (r + ·) hu)
                exact hr_le_hr.trans (hmono r mr (r + u) mru hru_gt).le
            exact Ordinal.add_sub_cancel_of_le hle
          have hh'_mono : ∀ u ∈ F', ∀ v ∈ F', u < v → h' u < h' v := by
            intro u hu v hv huv
            have mu : r + u ∈ F := Finset.mem_insert_of_mem (Finset.mem_image_of_mem (r + ·) hu)
            have mv : r + v ∈ F := Finset.mem_insert_of_mem (Finset.mem_image_of_mem (r + ·) hv)
            rw [← add_lt_add_iff_left r, hh'_add u hu, hh'_add v hv]
            exact hmono (r + u) mu (r + v) mv ((Ordinal.isNormal_add_right r).strictMono huv)
          have hh'_keep : ∀ u ∈ F', ∀ v ∈ F',
              R1Calculator.PureR1.R1 u v → R1Calculator.PureR1.R1 (h' u) (h' v) := by
            intro u hu v hv huv
            by_cases hu0 : u = 0
            · subst hu0
              have hv0 : v = 0 := by
                have := (R1Calculator.PureR1.endpoint_semantic ⟨0, ONote.NF.zero⟩ v).mp
                  (by simpa [NONote.repr] using huv)
                have hep0 : (R1Calculator.endpointNF ⟨0, ONote.NF.zero⟩).repr = 0 := by
                  simp [R1Calculator.endpointNF, R1Calculator.endpoint, NONote.repr]
                rw [hep0] at this
                exact le_antisymm this.2 (zero_le)
              subst hv0
              exact R1Calculator.PureR1.R1_refl _
            · obtain ⟨un, hun_eq⟩ := exists_nonote_of_lt_eps0
                ((hF'le u hu).trans_lt hβ'_lt_eps0)
              have hun_ne0 : un.val ≠ 0 := by
                intro hz; apply hu0; rw [← hun_eq]; simp [NONote.repr, hz]
              have hRru : R1Calculator.PureR1.R1 (r + u) (r + v) := by
                rw [← hrn_eq, ← hun_eq]
                exact (pureR1_add_left_iff rn un hun_ne0 v).mpr (hun_eq.symm ▸ huv)
              have mu : r + u ∈ F := Finset.mem_insert_of_mem (Finset.mem_image_of_mem (r + ·) hu)
              have mv : r + v ∈ F := Finset.mem_insert_of_mem (Finset.mem_image_of_mem (r + ·) hv)
              have hRh : R1Calculator.PureR1.R1 (h (r + u)) (h (r + v)) :=
                hkeep (r + u) mu (r + v) mv hRru
              have hh'u_pos : (0 : O) < h' u := by
                have hru_gt : r < r + u :=
                  lt_add_of_pos_right r (pos_iff_ne_zero.mpr hu0)
                have hlt : r < h (r + u) := hr_le_hr.trans_lt (hmono r mr (r + u) mu hru_gt)
                rw [← hh'_add u hu] at hlt
                by_contra! hle0
                have h0 : h' u = 0 := le_antisymm hle0 (zero_le)
                rw [h0, add_zero] at hlt
                exact lt_irrefl _ hlt
              have hh'u_lt_eps0 : h' u < eps0 := by
                have h1 : h (r + u) ≤ h β := by
                  rcases (hF'le u hu).lt_or_eq with hlt | heq
                  · exact (hmono (r + u) mu β mβ
                      (by rw [← hβ'_add]; exact (Ordinal.isNormal_add_right r).strictMono hlt)).le
                  · rw [heq, hβ'_add]
                have h2 : r + h' u ≤ α := by rw [hh'_add u hu, ← hEq]; exact h1
                exact le_add_self.trans_lt (h2.trans_lt (hαβ.trans hβ))
              obtain ⟨h'un, hh'un_eq⟩ := exists_nonote_of_lt_eps0 hh'u_lt_eps0
              have hh'un_ne0 : h'un.val ≠ 0 := by
                intro hz; apply hh'u_pos.ne'; rw [← hh'un_eq]; simp [NONote.repr, hz]
              rw [← hh'_add u hu, ← hh'_add v hv, ← hrn_eq, ← hh'un_eq] at hRh
              exact hh'un_eq ▸ (pureR1_add_left_iff rn h'un hh'un_ne0 (h' v)).mp hRh
          have hh'β' : h' β' = α' := by
            have h1 : r + h' β' = r + α' := by
              rw [hh'_add β' hβ'F', hβ'_add, hEq, hα'_add]
            exact (Ordinal.isNormal_add_right r).strictMono.injective h1
          exact hF' h' hh'_mono hh'_keep hh'β'
    · -- Case II: no `r ≤ α` satisfies `R1 r β`, so every `r ≤ α` has `endpoint r < β`.
      push Not at hreach
      have hend : ∀ s ≤ α, ∀ rn : NONote, rn.repr = s →
          (R1Calculator.endpointNF rn).repr < β := by
        intro s hs rn hrn
        by_contra! hge
        exact hreach s hs ((R1Calculator.PureR1.endpoint_semantic rn β).mpr
          ⟨hrn.symm ▸ (hs.trans hαβ.le), hge⟩ |> fun h => hrn ▸ h)
      obtain ⟨U, hUβ, hαU, hU⟩ := exists_isominimal_below hαβ hβ hend
      let F : Finset O := insert β U
      refine ⟨F, ?_, Finset.mem_insert_self _ _, fun h hmono hkeep hEq => ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact le_rfl
        · exact (hUβ x hx).le
      · have hsub : U ⊆ F := Finset.subset_insert _ _
        have hα_le : α ≤ h α := hU h (fun x hx y hy => hmono x (hsub hx) y (hsub hy))
          (fun x hx y hy => hkeep x (hsub hx) y (hsub hy))
        have hlt : h α < h β :=
          hmono α (Finset.mem_insert_of_mem hαU) β (Finset.mem_insert_self _ _) hαβ
        exact not_lt_of_ge hα_le (hEq ▸ hlt)

end GreedyPureR1

/-! ### 3. Exact below-`ε₀` characterization of `JointPins.E` for all widths -/

section BelowEps0Collapse

/-- **General bridge lemma (all ordinals):** if `Shape (k + 1) x y`, all non-top entries are
fixed (`∀ i ≤ k, x i = y i`), and some `r ∈ (y k, x (k + 1)]` satisfies `Reach r (y (k + 1))`,
then `E (k + 1) x y` holds. -/
theorem E_of_reach_between {k : ℕ} {x y : ℕ → O} (hsh : Shape (k + 1) x y)
    (heq : ∀ i ≤ k, x i = y i) {r : O} (hyr : y k < r) (hrx : r ≤ x (k + 1))
    (hreach : Reach r (y (k + 1))) :
    E (k + 1) x y := by
  refine unfold_E.mpr ⟨hsh, fun F hlow => ?_⟩
  obtain ⟨h, hr⟩ := hreach.respond F hlow
  refine ⟨h, hr.mono, ?_, ?_, ?_, hr.keep⟩
  · intro p hp hpx0
    have hx0_lt_r : x 0 < r := by
      rw [heq 0 (Nat.zero_le k)]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact hyr
      · exact (hsh.right 0 k hk (by omega)).trans hyr
    exact hr.fix p hp (hpx0.trans hx0_lt_r)
  · intro i hi hyiF
    have hlt_top : i ≤ k := by
      by_contra hge
      have hEq : i = k + 1 := by omega
      exact lt_irrefl _ (hEq ▸ hlow (y i) hyiF)
    have hyi_lt_r : y i < r := by
      rcases lt_or_eq_of_le hlt_top with hlt | rfl
      · exact (hsh.right i k hlt (by omega)).trans hyr
      · exact hyr
    rw [hr.fix (y i) hyiF hyi_lt_r, heq i hlt_top]
  · intro p hp
    exact (hr.bound p hp).trans_le hrx

/-- Exact specification of `JointPins.E n x y` below `ε₀`. -/
def BelowEps0Spec : ℕ → (ℕ → O) → (ℕ → O) → Prop
  | 0, x, y => R1Calculator.PureR1.R1 (x 0) (y 0)
  | k + 1, x, y =>
      Shape (k + 1) x y ∧ (∀ i ≤ k, x i = y i) ∧
        ∃ r : O, y k < r ∧ r ≤ x (k + 1) ∧ R1Calculator.PureR1.R1 r (y (k + 1))

/-- **Main Exact Below-`ε₀` Collapse Theorem (unconditional in ZFC):**
for every `c < ε₀`, every width `n : ℕ`, and all `x, y : ℕ → O` with `y n = c`,
`E n x y ↔ BelowEps0Spec n x y`. -/
theorem E_below_eps0_iff :
    ∀ c : O, c < eps0 → ∀ (n : ℕ) (x y : ℕ → O), y n = c →
      (E n x y ↔ BelowEps0Spec n x y) := by
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro hc
    -- Helper: `Reach ↔ PureR1.R1` for all `d < c`.
    have ih_reach : ∀ {a d : O}, d < c → (Reach a d ↔ R1Calculator.PureR1.R1 a d) := by
      intro a d hdc
      exact ih d hdc (hdc.trans hc) 0 (fun _ => a) (fun _ => d) rfl
    -- Step A: `PureR1.R1 a c → Reach a c`.
    have hR1_to_reach : ∀ {a : O}, R1Calculator.PureR1.R1 a c → Reach a c := by
      classical
      intro a hR1
      have hac : a ≤ c := R1Calculator.PureR1.R1_le hR1
      refine unfold_E.mpr ⟨⟨fun i j ij j0 => by omega, fun i j ij j0 => by omega,
        fun i hi => hac⟩, fun F hlow => ?_⟩
      -- Enlarge `F` to `F'` by adding one `PureR1`-witness `r` for every `(m+1)`-tuple in `F`
      -- satisfying `BelowEps0Spec`. Since `F` is finite, there are only finitely many such pairs
      -- `(y k, y (k + 1))` in `F × F` with `y k < x (k + 1) ≤ y (k + 1)`.
      let witnessSet : Finset O :=
        ((F ×ˢ F) ×ˢ F).biUnion fun ⟨⟨yk, xtop⟩, ytop⟩ =>
          if h : ∃ r : O, yk < r ∧ r ≤ xtop ∧ R1Calculator.PureR1.R1 r ytop then
            {Classical.choose h}
          else ∅
      let F' : Finset O := F ∪ witnessSet
      have hFF' : F ⊆ F' := Finset.subset_union_left
      have hlow' : ∀ p ∈ F', p < c := by
        intro p hp
        rcases Finset.mem_union.mp hp with hp | hp
        · exact hlow p hp
        · rcases Finset.mem_biUnion.mp hp with ⟨⟨⟨yk, xtop⟩, ytop⟩, hmem, hp'⟩
          dsimp only at hp'
          split_ifs at hp' with h
          · simp only [Finset.mem_singleton] at hp'
            subst hp'
            have hspec := Classical.choose_spec h
            have hxtopF : xtop ∈ F := (Finset.mem_product.mp (Finset.mem_product.mp hmem).1).2
            exact hspec.2.1.trans_lt (hlow xtop hxtopF)
          · exact absurd hp' (Finset.notMem_empty _)
      have href := (R1Calculator.PureR1.R1_iff_finiteReflection a c).mp hR1
      obtain ⟨h, hbd, hfix, hpres⟩ := href.2 F' hlow'
      refine ⟨h, fun p hp q hq hpq => (hpres.2.1 p (hFF' hp) q (hFF' hq)).mpr hpq,
        fun p hp hpa => hfix p (hFF' hp) hpa,
        fun i hi hyiF => by
          have : i = 0 := by omega
          subst this
          exact absurd (hlow _ hyiF) (lt_irrefl _),
        fun p hp => hbd p (hFF' hp), ?_⟩
      intro m u v hEuv hinF
      have hvm_lt_c : v m < c := hlow (v m) (hinF m le_rfl).2
      have hspec := (ih (v m) hvm_lt_c (hvm_lt_c.trans hc) m u v rfl).mp hEuv
      have hhvm_lt_c : h (v m) < c := (hbd (v m) (hFF' (hinF m le_rfl).2)).trans_le hac
      refine (ih (h (v m)) hhvm_lt_c (hhvm_lt_c.trans hc) m (h ∘ u) (h ∘ v) rfl).mpr ?_
      cases m with
      | zero =>
        exact (hpres.2.2 (u 0) (hFF' (hinF 0 le_rfl).1) (v 0) (hFF' (hinF 0 le_rfl).2)).mpr hspec
      | succ k =>
        rcases hspec with ⟨hsh, heq, hex⟩
        have hmem_triple : ((v k, u (k + 1)), v (k + 1)) ∈ (F ×ˢ F) ×ˢ F :=
          Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨(hinF k (by omega)).2, (hinF (k + 1) le_rfl).1⟩,
              (hinF (k + 1) le_rfl).2⟩
        let r : O := Classical.choose hex
        have hr_spec : v k < r ∧ r ≤ u (k + 1) ∧ R1Calculator.PureR1.R1 r (v (k + 1)) :=
          Classical.choose_spec hex
        have hrF' : r ∈ F' := by
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨((v k, u (k + 1)), v (k + 1)),
            hmem_triple, ?_⟩)
          simp [hex, r]
        refine ⟨⟨fun i j ij jk => (hpres.2.1 _ (hFF' (hinF i (by omega)).1) _
            (hFF' (hinF j jk).1)).mpr (hsh.left i j ij jk),
          fun i j ij jk => (hpres.2.1 _ (hFF' (hinF i (by omega)).2) _
            (hFF' (hinF j jk).2)).mpr (hsh.right i j ij jk),
          fun i hi => by
            rcases (hsh.le i hi).lt_or_eq with hlt | heqi
            · exact ((hpres.2.1 _ (hFF' (hinF i hi).1) _ (hFF' (hinF i hi).2)).mpr hlt).le
            · simp [Function.comp_apply, heqi]⟩,
          fun i hi => by simp [Function.comp_apply, heq i hi],
          ⟨h r, (hpres.2.1 _ (hFF' (hinF k (by omega)).2) _ hrF').mpr hr_spec.1,
            by
              rcases hr_spec.2.1.lt_or_eq with hlt | heqr
              · exact ((hpres.2.1 _ hrF' _ (hFF' (hinF (k + 1) le_rfl).1)).mpr hlt).le
              · rw [heqr]; exact le_rfl,
            (hpres.2.2 _ hrF' _ (hFF' (hinF (k + 1) le_rfl).2)).mpr hr_spec.2.2⟩⟩
    -- Step B: `Reach a c → PureR1.R1 a c`.
    have hreach_to_R1 : ∀ {a : O}, Reach a c → R1Calculator.PureR1.R1 a c := by
      intro a hreach
      have hac : a ≤ c := hreach.shape.le 0 le_rfl
      rcases hac.eq_or_lt with rfl | hac_lt
      · exact R1Calculator.PureR1.R1_refl _
      · obtain ⟨an, han_eq⟩ := exists_nonote_of_lt_eps0 (hac_lt.trans hc)
        refine (R1Calculator.PureR1.endpoint_semantic an c).mpr ⟨han_eq.symm ▸ hac, ?_⟩ |>
          fun h => han_eq ▸ h
        by_contra! hep_lt
        have han0 : an.val ≠ 0 := by
          intro hz
          have ha0 : a = 0 := by rw [← han_eq]; simp [NONote.repr, hz]
          subst ha0
          -- `Reach 0 c` with `0 < c` contradicts `reach_add_one_add_omega_le` (via `0 + ω ≤ 0`).
          have h01 : Reach (0 : O) 1 :=
            posReflect_reach.down hreach (zero_le) (Order.one_le_iff_pos.mpr hac_lt)
          have hlim : ∀ x < (0 : O), x + ω ≤ 0 := by
            intro x hx; exact absurd hx (not_lt_zero)
          -- Directly reflect `F = {0}` below `1` into `< 0`:
          obtain ⟨f, rf⟩ := h01.respond {0} (fun p hp => by simp at hp; rw [hp]; exact zero_lt_one)
          exact not_lt_zero (rf.bound 0 (Finset.mem_singleton_self 0))
        let σ : O := (initPart an.val).repr
        let e : ONote := R1Calculator.lastExponent an.val
        have he_nf : e.NF := R1Calculator.lastExponent_nf an.2
        have hσα : σ + ω ^ e.repr = a := by
          rw [← han_eq]; exact initPart_add_lastExponent an.2 han0
        have hσ_lt : σ < a := by
          rw [← han_eq]; exact initPart_repr_lt an.2 han0
        by_cases he0 : e = 0
        · -- `a = σ + 1` is a successor, impossible since `Reach a c` with `a < c` gives `a + 1 ≤ c`.
          have h1 : σ + 1 = a := by rw [← hσα, he0]; simp
          have ha1 : Reach a (a + 1) :=
            posReflect_reach.down hreach le_self_add (Order.add_one_le_of_lt hac_lt)
          obtain ⟨f, rf⟩ := ha1.respond {σ, a} (fun p hp => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with hp | hp
            · rw [hp]; exact hσ_lt.trans (lt_add_one a)
            · rw [hp]; exact lt_add_one a)
          have hfixσ : f σ = σ := rf.fix σ (by simp) hσ_lt
          have hlt1 : σ < f a := by rw [← hfixσ]; exact rf.mono σ (by simp) a (by simp) hσ_lt
          have hlt2 : f a < a := rf.bound a (by simp)
          exact not_le_of_gt hlt2 (h1.symm.le.trans (Order.add_one_le_of_lt hlt1))
        · -- `e ≠ 0`: build `ExactForest PureR1.R1 (forestOfONote e) a (endpoint an)` strictly `< c`.
          have hep_eq : (R1Calculator.endpointNF an).repr = a + (R1Calculator.principalSum e).repr := by
            change (R1Calculator.endpoint an.val).repr = _
            haveI : ONote.NF an.val := an.2
            haveI : ONote.NF (R1Calculator.principalSum e) := R1Calculator.principalSum_nf he_nf
            rw [R1Calculator.endpoint, ONote.repr_add]
            change an.repr + _ = _
            rw [han_eq]
          obtain ⟨Se, hSe, hFe⟩ := exactForest_pureR1_greedy he_nf an
          rw [han_eq, ← hep_eq] at hSe hFe
          have ha_lt_ep : a < (R1Calculator.endpointNF an).repr := by
            rw [hep_eq]
            exact lt_add_of_pos_right _ (R1Calculator.principalSum_repr_pos he_nf he0)
          -- Convert `PureR1.R1` inside `hFe` to `Reach` using `ih_reach` (all points ≤ `endpoint an < c`).
          have hSe_lt_c : ∀ p ∈ Se, p < c := fun p hp => (hSe p hp).2.trans_lt hep_lt
          have hFe_reach : ExactForestIn Reach Se (forestOfONote e) a (R1Calculator.endpointNF an).repr := by
            -- Map along `id` using `ih_reach` on `F0 = insert a (insert (endpoint an) Se) ⊂ c`.
            let F0 : Finset O := insert a (insert (R1Calculator.endpointNF an).repr Se)
            have hconv : ∀ {fs : List PosTree} {u v : O},
                u ∈ F0 → v ∈ F0 → ExactForestIn R1Calculator.PureR1.R1 Se fs u v →
                ExactForestIn Reach Se fs u v := by
              have hboth :
                  (∀ (T : PosTree) (u v : O), u ∈ F0 → v ∈ F0 →
                    ExactTreeIn R1Calculator.PureR1.R1 Se T u v → ExactTreeIn Reach Se T u v) ∧
                  (∀ (fs : List PosTree) (u v : O), u ∈ F0 → v ∈ F0 →
                    ExactForestIn R1Calculator.PureR1.R1 Se fs u v → ExactForestIn Reach Se fs u v) := by
                suffices ∀ N : ℕ,
                    (∀ (T : PosTree), sizeOf T ≤ N → ∀ (u v : O), u ∈ F0 → v ∈ F0 →
                      ExactTreeIn R1Calculator.PureR1.R1 Se T u v → ExactTreeIn Reach Se T u v) ∧
                    (∀ (fs : List PosTree), sizeOf fs ≤ N → ∀ (u v : O), u ∈ F0 → v ∈ F0 →
                      ExactForestIn R1Calculator.PureR1.R1 Se fs u v → ExactForestIn Reach Se fs u v) from
                  ⟨fun T => (this (sizeOf T)).1 T le_rfl, fun fs => (this (sizeOf fs)).2 fs le_rfl⟩
                intro N
                induction N using Nat.strongRecOn with
                | ind N ihN =>
                  constructor
                  · intro T hTN u v hu hv hT
                    cases T with
                    | node cs =>
                      cases cs with
                      | nil => exact hT
                      | cons t ts =>
                        rcases hT with ⟨r, hr, d, hd, hur, hrd, hdv, hRrd, hFcs⟩
                        have hd_lt_c : d < c := hSe_lt_c d hd
                        have hsub : sizeOf (t :: ts) < N := by
                          simp only [PosTree.node.sizeOf_spec] at hTN; omega
                        exact ⟨r, hr, d, hd, hur, hrd, hdv, (ih_reach hd_lt_c).mpr hRrd,
                          (ihN _ hsub).2 (t :: ts) le_rfl r d
                            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr))
                            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd)) hFcs⟩
                  · intro fs hfsN u v hu hv hF
                    cases fs with
                    | nil => exact hF
                    | cons t ts =>
                      cases ts with
                      | nil =>
                        have hsub : sizeOf t < N := by
                          simp only [List.cons.sizeOf_spec] at hfsN; omega
                        exact (ihN _ hsub).1 t le_rfl u v hu hv hF
                      | cons t' ts' =>
                        rcases hF with ⟨m, hm, hum, hmv, hTt, hFts⟩
                        have hsub1 : sizeOf t < N := by
                          simp only [List.cons.sizeOf_spec] at hfsN; omega
                        have hsub2 : sizeOf (t' :: ts') < N := by
                          rw [List.cons.sizeOf_spec] at hfsN; omega
                        have hmF0 : m ∈ F0 :=
                          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)
                        exact ⟨m, hm, hum, hmv,
                          (ihN _ hsub1).1 t le_rfl u m hu hmF0 hTt,
                          (ihN _ hsub2).2 (t' :: ts') le_rfl m v hmF0 hv hFts⟩
              exact fun {fs u v} hu hv hF => hboth.2 fs u v hu hv hF
            exact hconv (Finset.mem_insert_self _ _)
              (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hFe
          -- Reflect `F = insert σ (insert a (insert (endpoint an) Se)) ⊂ c` into `< a` using `Reach a c`!
          let F : Finset O := insert σ (insert a (insert (R1Calculator.endpointNF an).repr Se))
          have hlowF : ∀ p ∈ F, p < c := by
            intro p hp
            simp only [F, Finset.mem_insert] at hp
            rcases hp with rfl | rfl | rfl | hp
            · exact hσ_lt.trans hac_lt
            · exact hac_lt
            · exact hep_lt
            · exact hSe_lt_c p hp
          obtain ⟨h, hr⟩ := hreach.respond F hlowF
          have mσ : σ ∈ F := Finset.mem_insert_self _ _
          have ma : a ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have mep : (R1Calculator.endpointNF an).repr ∈ F :=
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          have hSeF : Se ⊆ F := fun p hp =>
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp))
          have hfixσ : h σ = σ := hr.fix σ mσ hσ_lt
          have hσha : σ < h a := by rw [← hfixσ]; exact hr.mono σ mσ a ma hσ_lt
          have hha_ep : h a < h (R1Calculator.endpointNF an).repr := hr.mono a ma _ mep ha_lt_ep
          have hha_lt_a : h a < a := hr.bound a ma
          have hRa_ep : Reach a (R1Calculator.endpointNF an).repr :=
            posReflect_reach.down hreach ha_lt_ep.le hep_lt.le
          have hRh : Reach (h a) (h (R1Calculator.endpointNF an).repr) :=
            hr.keep 0 (fun _ => a) (fun _ => (R1Calculator.endpointNF an).repr) hRa_ep
              (fun _ _ => ⟨ma, mep⟩)
          have hFimg : ExactForestIn Reach (Se.image h) (forestOfONote e)
              (h a) (h (R1Calculator.endpointNF an).repr) :=
            exactForestIn_map hr.mono
              (fun u hu v hv huv => hr.keep 0 (fun _ => u) (fun _ => v) huv (fun _ _ => ⟨hu, hv⟩))
              hSeF ma mep hFe_reach
          cases hfe : forestOfONote e with
          | nil => exact (forestOfONote_ne_nil he0 hfe).elim
          | cons t ts =>
            rw [hfe] at hFimg
            have hle := exactTree_root_le posReflect_reach hσha hha_ep hRh hFimg
            rw [PosTree.val_node, ← hfe, valF_forestOfONote, hσα] at hle
            exact not_lt_of_ge hle hha_lt_a
    -- Now prove the main equivalence for arbitrary width `n` with `y n = c`.
    intro n x y hyc
    cases n with
    | zero =>
      have hE0 : E 0 x y ↔ Reach (x 0) (y 0) :=
        ⟨fun h => h.congr (fun i hi => by rw [Nat.eq_zero_of_le_zero hi])
          (fun i hi => by rw [Nat.eq_zero_of_le_zero hi]),
         fun h => h.congr (fun i hi => by rw [Nat.eq_zero_of_le_zero hi])
          (fun i hi => by rw [Nat.eq_zero_of_le_zero hi])⟩
      change E 0 x y ↔ R1Calculator.PureR1.R1 (x 0) (y 0)
      rw [hE0, hyc]
      exact ⟨hreach_to_R1, hR1_to_reach⟩
    | succ k =>
      constructor
      · intro hE
        have hsh : Shape (k + 1) x y := hE.shape
        -- Step 1: prove `∀ i ≤ k, x i = y i` using `not_eq_of_R1_preserving`.
        have heq : ∀ i ≤ k, x i = y i := by
          intro i hi
          rcases (hsh.le i (by omega)).lt_or_eq with hlt | heqi
          · exfalso
            have hyi_lt_c : y i < c := hyc ▸ hsh.right i (k + 1) (by omega) le_rfl
            obtain ⟨F, hFle, hyiF, hF⟩ := not_eq_of_R1_preserving hlt (hyi_lt_c.trans hc)
            have hlowF : ∀ p ∈ F, p < y (k + 1) := fun p hp =>
              (hFle p hp).trans_lt (hyc.symm ▸ hyi_lt_c)
            obtain ⟨h, hr⟩ := hE.respond F hlowF
            have hkeepR1 : ∀ u ∈ F, ∀ v ∈ F,
                R1Calculator.PureR1.R1 u v → R1Calculator.PureR1.R1 (h u) (h v) := by
              intro u hu v hv huv
              have hv_lt_c : v < c := (hFle v hv).trans_lt hyi_lt_c
              have hRuv : Reach u v := (ih_reach hv_lt_c).mpr huv
              have hRh : Reach (h u) (h v) :=
                hr.keep 0 (fun _ => u) (fun _ => v) hRuv (fun _ _ => ⟨hu, hv⟩)
              have hhv_lt_c : h v < c :=
                (hr.bound v hv).trans_le (hyc ▸ hsh.le (k + 1) le_rfl)
              exact (ih_reach hhv_lt_c).mp hRh
            exact hF h hr.mono hkeepR1 (hr.pin i (by omega) hyiF)
          · exact heqi
        -- Step 2: prove `∃ r, y k < r ∧ r ≤ x (k + 1) ∧ PureR1.R1 r (y (k + 1))`.
        refine ⟨hsh, heq, ?_⟩
        by_contra! hno
        have hxk_lt : x (k + 1) < y (k + 1) := by
          rcases (hsh.le (k + 1) le_rfl).lt_or_eq with hlt | heqtop
          · exact hlt
          · exfalso
            have hyk_lt : y k < x (k + 1) := by
              rw [heqtop]; exact hsh.right k (k + 1) (by omega) le_rfl
            exact hno (x (k + 1)) hyk_lt le_rfl (heqtop ▸ R1Calculator.PureR1.R1_refl _)
        have hyk_lt_xtop : y k < x (k + 1) := by
          rw [← heq k le_rfl]; exact hsh.left k (k + 1) (by omega) le_rfl
        have hend : ∀ s, y k < s → s ≤ x (k + 1) → ∀ rn : NONote, rn.repr = s →
            (R1Calculator.endpointNF rn).repr < c := by
          intro s hs1 hs2 rn hrn
          by_contra! hge
          have hR1 : R1Calculator.PureR1.R1 s (y (k + 1)) := by
            rw [← hrn, hyc]
            exact (R1Calculator.PureR1.endpoint_semantic rn c).mpr
              ⟨hrn.symm ▸ (hs2.trans hxk_lt.le |> fun h => hyc ▸ h), hge⟩
          exact hno s hs1 hs2 hR1
        obtain ⟨U, hUc, hykU, hxtopU, hU⟩ :=
          exists_relative_isominimal hyk_lt_xtop (hyc ▸ hxk_lt) hc hend
        have hlowU : ∀ p ∈ U, p < y (k + 1) := fun p hp => hyc.symm ▸ hUc p hp
        obtain ⟨h, hr⟩ := hE.respond U hlowU
        have hkeepR1 : ∀ u ∈ U, ∀ v ∈ U,
            R1Calculator.PureR1.R1 u v → R1Calculator.PureR1.R1 (h u) (h v) := by
          intro u hu v hv huv
          have hRuv : Reach u v := (ih_reach (hUc v hv)).mpr huv
          have hRh : Reach (h u) (h v) :=
            hr.keep 0 (fun _ => u) (fun _ => v) hRuv (fun _ _ => ⟨hu, hv⟩)
          have hhv_lt_c : h v < c := (hr.bound v hv).trans_le (hyc ▸ hsh.le (k + 1) le_rfl)
          exact (ih_reach hhv_lt_c).mp hRh
        have hpin_yk : y k ≤ h (y k) := by
          rw [hr.pin k (by omega) hykU, heq k le_rfl]
        have hxtop_le : x (k + 1) ≤ h (x (k + 1)) := hU h hr.mono hkeepR1 hpin_yk
        exact not_lt_of_ge hxtop_le (hr.bound (x (k + 1)) hxtopU)
      · rintro ⟨hsh, heq, r, hyr, hrx, hR1⟩
        exact E_of_reach_between hsh heq hyr hrx (by rw [hyc]; exact hR1_to_reach (hyc ▸ hR1))

/-- **Exact equivalence `Reach ↔ PureR1.R1` below `ε₀` (unconditional in ZFC).** -/
theorem reach_iff_pureR1_of_lt_eps0 {a b : O} (hb : b < eps0) :
    Reach a b ↔ R1Calculator.PureR1.R1 a b :=
  E_below_eps0_iff b hb 0 (fun _ => a) (fun _ => b) rfl

/-- **Exact characterization of `E (k + 1)` below `ε₀` (unconditional in ZFC).** -/
theorem E_succ_iff_of_lt_eps0 {k : ℕ} {x y : ℕ → O} (hy : y (k + 1) < eps0) :
    E (k + 1) x y ↔
      Shape (k + 1) x y ∧ (∀ i ≤ k, x i = y i) ∧
        ∃ r : O, y k < r ∧ r ≤ x (k + 1) ∧ R1Calculator.PureR1.R1 r (y (k + 1)) :=
  E_below_eps0_iff (y (k + 1)) hy (k + 1) x y rfl

/-- **No non-top entry of `E n x y` moves below `ε₀` (unconditional in ZFC).** -/
theorem E_eq_below_top_of_lt_eps0 {n : ℕ} {x y : ℕ → O} (hE : E n x y) (hy : y n < eps0) :
    ∀ i < n, x i = y i := by
  cases n with
  | zero => intro i hi; omega
  | succ k =>
    intro i hi
    exact ((E_succ_iff_of_lt_eps0 hy).mp hE).2.1 i (by omega)

/-- **Concrete sharpness witness:** `E 1 (0, ω² + 1) (0, ω² + 2)` holds unconditionally in ZFC,
even though `¬ PureR1.R1 (ω² + 1) (ω² + 2)` (showing why the intermediate root `r = ω²` in
`E_succ_iff_of_lt_eps0` cannot be replaced by `PureR1.R1 (x (k + 1)) (y (k + 1))`). -/
theorem E_one_omega_sq_succ_not_pureR1 :
    E 1 (fun i => if i = 0 then (0 : O) else ω ^ (2 : O) + 1)
        (fun i => if i = 0 then (0 : O) else ω ^ (2 : O) + 2) ∧
    ¬ R1Calculator.PureR1.R1 (ω ^ (2 : O) + 1) (ω ^ (2 : O) + 2) := by
  let w2 : NONote := ⟨ONote.oadd (ONote.oadd 0 2 0) 1 0, by decide⟩
  let w2p1 : NONote := ⟨ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 1 0), by decide⟩
  let w2p2 : NONote := ⟨ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 2 0), by decide⟩
  have hw2 : w2.repr = ω ^ (2 : O) := by
    change (ONote.oadd (ONote.oadd 0 2 0) 1 0).repr = ω ^ (2 : O)
    simp [ONote.repr]
  have hw2p1 : w2p1.repr = ω ^ (2 : O) + 1 := by
    change (ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 1 0)).repr = ω ^ (2 : O) + 1
    simp [ONote.repr]
  have hw2p2 : w2p2.repr = ω ^ (2 : O) + 2 := by
    change (ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 2 0)).repr = ω ^ (2 : O) + 2
    simp [ONote.repr]
  have hR1_w2 : R1Calculator.PureR1.R1 (ω ^ (2 : O)) (ω ^ (2 : O) + 2) := by
    rw [← hw2p2, ← hw2]
    exact (R1Calculator.PureR1.intervalCheck_iff_R1 w2 w2p2).mp (by decide)
  have hnot_R1 : ¬ R1Calculator.PureR1.R1 (ω ^ (2 : O) + 1) (ω ^ (2 : O) + 2) := by
    rw [← hw2p1, ← hw2p2, ← R1Calculator.PureR1.intervalCheck_iff_R1 w2p1 w2p2]
    decide
  refine ⟨?_, hnot_R1⟩
  have hy_lt : (ω ^ (2 : O) + 2) < eps0 := hw2p2 ▸ nonote_repr_lt_eps0 w2p2
  refine (E_succ_iff_of_lt_eps0 (by simpa using hy_lt)).mpr ?_
  have hw2_pos : (0 : O) < ω ^ (2 : O) := Ordinal.opow_pos _ Ordinal.omega0_pos
  have h12 : (1 : O) < 2 := by norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ω ^ (2 : O), ?_, ?_, hR1_w2⟩
  · intro i j ij j1
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst hi; subst hj; simp [hw2_pos.trans (lt_add_one _)]
  · intro i j ij j1
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst hi; subst hj
    simp only [↓reduceIte, one_ne_zero]
    exact hw2_pos.trans (lt_add_of_pos_right _ (by norm_num))
  · intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp
    · have : i = 1 := by omega
      subst this
      simp only [one_ne_zero, ↓reduceIte]
      exact add_le_add_right h12.le _
  · intro i hi
    have : i = 0 := by omega
    subst this; rfl
  · simpa using hw2_pos
  · simp

end BelowEps0Collapse

/-! ### 4. Unconditional ZFC `PinnedDown ε₀`, `ε₀ ≤ S_PL`, and exact `LeastTop` characterization below `ε₀` -/

section PinnedDownEps0

/-- Build a width-0 (`Reach`-only) `PosDemand` encoding all `Reach` pairs held by a strictly
increasing tuple `v : Fin (k + 1) → O`. -/
noncomputable def reachDemandOfTuple {k : ℕ} (v : Fin (k + 1) → O) : PosDemand (k + 1) := by
  classical
  exact (((Finset.univ : Finset (Fin (k + 1))) ×ˢ (Finset.univ : Finset (Fin (k + 1)))).filter
    (fun p : Fin (k + 1) × Fin (k + 1) => Reach (v p.1) (v p.2))).image
    (fun p => ⟨0, fun _ => p.1, fun _ => p.2⟩)

theorem reachDemandOfTuple_isWidthZero {k : ℕ} (v : Fin (k + 1) → O) :
    IsWidthZero (reachDemandOfTuple v) := by
  classical
  intro r hr
  rcases Finset.mem_image.mp hr with ⟨p, _, rfl⟩
  rfl

theorem realizes_reachDemandOfTuple_iff {k : ℕ} {v : Fin (k + 1) → O} (_ : StrictMono v)
    (w : Fin (k + 1) → O) :
    Realizes (reachDemandOfTuple v) w ↔
      StrictMono w ∧ ∀ i j : Fin (k + 1), Reach (v i) (v j) → Reach (w i) (w j) := by
  classical
  constructor
  · rintro ⟨hw, hrows⟩
    refine ⟨hw, fun i j hR => ?_⟩
    have hmem : ⟨0, (fun _ => i, fun _ => j)⟩ ∈ reachDemandOfTuple v := by
      refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hR⟩, rfl⟩
    have hE := hrows _ hmem
    exact hE.congr
      (fun m hm => by rw [Nat.eq_zero_of_le_zero hm]; simp [padIdx])
      (fun m hm => by rw [Nat.eq_zero_of_le_zero hm]; simp [padIdx])
  · rintro ⟨hw, hkeep⟩
    refine ⟨hw, fun r hr => ?_⟩
    rcases Finset.mem_image.mp hr with ⟨⟨i, j⟩, hmem, rfl⟩
    have hR : Reach (v i) (v j) := (Finset.mem_filter.mp hmem).2
    exact (hkeep i j hR).congr
      (fun m hm => by rw [Nat.eq_zero_of_le_zero hm]; simp [padIdx])
      (fun m hm => by rw [Nat.eq_zero_of_le_zero hm]; simp [padIdx])

theorem realizes_reachDemandOfTuple_self {k : ℕ} {v : Fin (k + 1) → O} (hv : StrictMono v) :
    Realizes (reachDemandOfTuple v) v :=
  (realizes_reachDemandOfTuple_iff hv v).mpr ⟨hv, fun _ _ h => h⟩

/-- Any ordinal `< ε₀` is realized as a coordinate of a `PointwiseLeast` width-0 `PosDemand`
in ZFC, and its witness top lies strictly below `ε₀`. -/
theorem exists_pointwiseLeast_coord_of_lt_eps0 {α : O} (hα : α < eps0) :
    ∃ (k : ℕ) (D : PosDemand (k + 1)) (v : Fin (k + 1) → O) (i : Fin (k + 1)),
      IsWidthZero D ∧ PointwiseLeast D v ∧ v i = α ∧ v (Fin.last k) < eps0 := by
  -- Choose `c < ε₀` strictly above `endpoint s` for all `s ≤ α`:
  -- pick `n : ℕ` with `α < omegaTower n`, then `endpoint s < omegaTower (n + 1)` for all `s ≤ α`.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, α < omegaTower n := by
    by_contra! hall
    exact not_le_of_gt hα (Ordinal.iSup_le hall)
  let c : O := omegaTower (n + 1)
  have hc_lt_eps0 : c < eps0 := omegaTower_lt_eps0 (n + 1)
  have hαc : α < c := hn.trans (omegaTower_strictMono (Nat.lt_succ_self n))
  have hend : ∀ s ≤ α, ∀ rn : NONote, rn.repr = s → (R1Calculator.endpointNF rn).repr < c := by
    intro s hs rn hrn
    have hs_lt : rn.repr < ω ^ omegaTower n := by
      rw [hrn]; exact (hs.trans_lt hn).trans (omegaTower_strictMono (Nat.lt_succ_self n))
    change (R1Calculator.endpoint rn.val).repr < ω ^ omegaTower n
    exact R1Calculator.endpoint_lt_principal_bound rn.2 hs_lt
  obtain ⟨U, hUc, hαU, hU⟩ := exists_isominimal_below hαc hc_lt_eps0 hend
  have hUne : U.Nonempty := ⟨α, hαU⟩
  have hcard : 0 < U.card := Finset.card_pos.mpr hUne
  obtain ⟨k, hk⟩ : ∃ k : ℕ, U.card = k + 1 := ⟨U.card - 1, by omega⟩
  let e : Fin (k + 1) ≃o U := (U.orderIsoOfFin hk)
  let vU : Fin (k + 1) → O := fun j => (e j).1
  have hvU_mono : StrictMono vU := fun i j hij => e.strictMono hij
  have hvU_mem : ∀ j, vU j ∈ U := fun j => (e j).2
  have hvU_lt_c : ∀ j, vU j < c := fun j => hUc _ (hvU_mem j)
  let iα : Fin (k + 1) := e.symm ⟨α, hαU⟩
  have hvU_iα : vU iα = α := by simp [vU, iα]
  let D : PosDemand (k + 1) := reachDemandOfTuple vU
  have hD0 : IsWidthZero D := reachDemandOfTuple_isWidthZero vU
  have hself : Realizes D vU := realizes_reachDemandOfTuple_self hvU_mono
  obtain ⟨v, hv⟩ := exists_pointwiseLeast_widthZero hD0 ⟨vU, hself⟩
  -- Show `α ≤ v iα` using `hU` (since `v j ≤ vU j < c < ε₀`, `Reach ↔ PureR1.R1` on both!).
  have hv_le_vU : ∀ j, v j ≤ vU j := hv.2 vU hself
  have hv_lt_c : ∀ j, v j < c := fun j => (hv_le_vU j).trans_lt (hvU_lt_c j)
  let h : O → O := fun x => if hx : x ∈ U then v (e.symm ⟨x, hx⟩) else 0
  have hh_eq : ∀ j, h (vU j) = v j := by
    intro j
    have hm : vU j ∈ U := hvU_mem j
    simp only [h, dif_pos hm]
    congr 1
    exact e.symm_apply_apply j
  have hh_mono : ∀ x ∈ U, ∀ y ∈ U, x < y → h x < h y := by
    intro x hx y hy hxy
    have h1 : x = vU (e.symm ⟨x, hx⟩) := by simp [vU]
    have h2 : y = vU (e.symm ⟨y, hy⟩) := by simp [vU]
    rw [h1, h2, hh_eq, hh_eq]
    have hlt : e.symm ⟨x, hx⟩ < e.symm ⟨y, hy⟩ := by
      simpa using hxy
    exact hv.1.1 hlt
  have hh_keep : ∀ x ∈ U, ∀ y ∈ U,
      R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (h x) (h y) := by
    intro x hx y hy hxy
    let ix := e.symm ⟨x, hx⟩
    let iy := e.symm ⟨y, hy⟩
    have hx_eq : vU ix = x := by simp [vU, ix]
    have hy_eq : vU iy = y := by simp [vU, iy]
    have hR : Reach (vU ix) (vU iy) := by
      rw [hx_eq, hy_eq]
      exact (reach_iff_pureR1_of_lt_eps0 ((hUc y hy).trans hc_lt_eps0)).mpr hxy
    have hRh : Reach (v ix) (v iy) :=
      ((realizes_reachDemandOfTuple_iff hvU_mono v).mp hv.1).2 ix iy hR
    have hhx : h x = v ix := by rw [← hx_eq, hh_eq]
    have hhy : h y = v iy := by rw [← hy_eq, hh_eq]
    rw [hhx, hhy]
    exact (reach_iff_pureR1_of_lt_eps0 ((hv_lt_c iy).trans hc_lt_eps0)).mp hRh
  have hα_le : α ≤ v iα := by
    have := hU h hh_mono hh_keep
    rw [← hvU_iα, hh_eq] at this
    exact hvU_iα ▸ this
  have hviα_eq : v iα = α := le_antisymm (hvU_iα ▸ hv_le_vU iα) hα_le
  exact ⟨k, D, v, iα, hD0, hv, hviα_eq, (hv_lt_c (Fin.last k)).trans hc_lt_eps0⟩

/-- **Unconditional ZFC `PinnedBelow` for all ordinals `< ε₀`:**
every `α < ε₀` is `PinnedBelow` in `Ordinal.{0}`. -/
theorem pinnedBelow_of_lt_eps0 {α : O} (hα : α < eps0) : PinnedBelow α := by
  obtain ⟨k, D, v, i, _, hv, hvi, _⟩ := exists_pointwiseLeast_coord_of_lt_eps0 hα
  exact hvi ▸ pinnedBelow_of_pointwiseLeast hv i

/-- **Unconditional ZFC `PinnedDown ε₀`:** sharpens `JointPinsStageOne.pinnedDown_omega_mul_two`
from `ω * 2` all the way to `ε₀`. -/
theorem pinnedDown_eps0 : PinnedDown eps0 :=
  fun _ hα => pinnedBelow_of_lt_eps0 hα

/-- Pointwise-least supremum `S_PL` on `Ordinal.{0}`: the supremum of all tops of
`PointwiseLeast` realizations of unparameterized finite positive `E`-demands. -/
noncomputable def plBound : O := by
  classical
  exact ⨆ (p : Σ k : ℕ, PosDemand (k + 1)),
    if h : ∃ v : Fin (p.1 + 1) → O, PointwiseLeast p.2 v then
      (Classical.choose h) (Fin.last p.1)
    else 0

/-- **Unconditional ZFC calibration of `S_PL`:** `ε₀ ≤ S_PL ≤ S_top ≤ S_min ≤ C_E`. -/
theorem eps0_le_plBound_le_stageOne :
    eps0 ≤ plBound ∧
    plBound ≤ (iterCore ordinal_omegaRegular 1).1 ∧
    (iterCore ordinal_omegaRegular 1).1 ≤ coordMinBound ordinal_omegaRegular ∧
    coordMinBound ordinal_omegaRegular ≤ coreLimit ordinal_omegaRegular := by
  classical
  refine ⟨?_, ?_, stageOne_le_coordMinBound ordinal_omegaRegular,
    coordMinBound_le_coreLimit ordinal_omegaRegular⟩
  · -- `eps0 ≤ plBound`: every `α < eps0` is `≤` some `PointwiseLeast` top `v (last k) ≤ plBound`.
    rw [eps0]
    refine Ordinal.iSup_le fun n => ?_
    obtain ⟨k, D, v, i, _, hv, hvi, _⟩ := exists_pointwiseLeast_coord_of_lt_eps0 (omegaTower_lt_eps0 n)
    have hle_top : omegaTower n ≤ v (Fin.last k) := by
      rw [← hvi]
      rcases (Fin.le_last i).lt_or_eq with hlt | rfl
      · exact (hv.1.1 hlt).le
      · exact le_rfl
    have hex : ∃ v' : Fin (k + 1) → O, PointwiseLeast D v' := ⟨v, hv⟩
    have hchoose_eq : (Classical.choose hex) (Fin.last k) = v (Fin.last k) := by
      have hspec := Classical.choose_spec hex
      exact le_antisymm (hspec.2 v hv.1 (Fin.last k)) (hv.2 _ hspec.1 (Fin.last k))
    have hle_pl : v (Fin.last k) ≤ plBound := by
      have h1 := Ordinal.le_iSup
        (fun p : Σ k : ℕ, PosDemand (k + 1) =>
          if h : ∃ v : Fin (p.1 + 1) → O, PointwiseLeast p.2 v then
            (Classical.choose h) (Fin.last p.1)
          else 0)
        ⟨k, D⟩
      simp only [dif_pos hex, hchoose_eq] at h1
      exact h1
    exact hle_top.trans hle_pl
  · -- `plBound ≤ S_top`: every `PointwiseLeast` top is a `LeastTop`, hence `< S_top`.
    refine Ordinal.iSup_le fun ⟨k, D⟩ => ?_
    split_ifs with h
    · have hspec := Classical.choose_spec h
      have hlt : LeastTop D ((Classical.choose h) (Fin.last k)) :=
        ⟨⟨Classical.choose h, hspec.1, rfl⟩, fun w hw => hspec.2 w hw (Fin.last k)⟩
      exact (pinnedBelow_lt_stageOne ordinal_omegaRegular (pinnedBelow_of_leastTop hlt)).le
    · exact zero_le

/-- **Exact characterization of `LeastTop` below `ε₀` (unconditional in ZFC):**
an ordinal `α < ε₀` is the `LeastTop` of an unparameterized finite positive `E`-demand iff
it is a pure-`R₁` hard wall (`∀ r ≤ α, ¬ PureR1.R1 r (α + 1)`). -/
theorem leastTop_iff_r1HardWall_of_lt_eps0 {α : O} (hα : α < eps0) :
    (∃ (k : ℕ) (D : PosDemand (k + 1)), LeastTop D α) ↔
      ∀ r ≤ α, ¬ R1Calculator.PureR1.R1 r (α + 1) := by
  have hlim_eps0 : Order.IsSuccLimit eps0 := by
    rw [← omega_opow_eps0]
    exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 eps0_pos.ne'
  have hα1_lt : α + 1 < eps0 := hlim_eps0.add_one_lt hα
  constructor
  · rintro ⟨k, D, hlt⟩ r hrα hR1
    have hreach : Reach r (α + 1) := (reach_iff_pureR1_of_lt_eps0 hα1_lt).mpr hR1
    obtain ⟨v, hv, hvtop⟩ := hlt.1
    let F : Finset O := Finset.univ.image v
    have hlowF : ∀ p ∈ F, p < α + 1 := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
      have hj : v j ≤ v (Fin.last k) := by
        rcases (Fin.le_last j).lt_or_eq with hltj | rfl
        · exact (hv.1 hltj).le
        · exact le_rfl
      exact (hj.trans_eq hvtop).trans_lt (lt_add_one α)
    obtain ⟨h, hresp⟩ := hreach.respond F hlowF
    have hsub : ∀ j, v j ∈ F := fun j => Finset.mem_image_of_mem v (Finset.mem_univ j)
    have hreal : Realizes D (h ∘ v) := hv.map hsub hresp.mono hresp.keep
    have htop_le : α ≤ h (v (Fin.last k)) := hlt.2 (h ∘ v) hreal
    have htop_lt : h (v (Fin.last k)) < r := hresp.bound (v (Fin.last k)) (hsub (Fin.last k))
    exact not_lt_of_ge (hrα.trans htop_le) htop_lt
  · intro hwall
    have hend : ∀ s ≤ α, ∀ rn : NONote, rn.repr = s → (R1Calculator.endpointNF rn).repr < α + 1 := by
      intro s hs rn hrn
      by_contra! hge
      have hR1 : R1Calculator.PureR1.R1 s (α + 1) := by
        rw [← hrn]
        exact (R1Calculator.PureR1.endpoint_semantic rn (α + 1)).mpr
          ⟨hrn.symm ▸ (hs.trans (le_self_add)), hge⟩
      exact hwall s hs hR1
    obtain ⟨U, hUα1, hαU, hU⟩ := exists_isominimal_below (lt_add_one α) hα1_lt hend
    have hUne : U.Nonempty := ⟨α, hαU⟩
    have hcard : 0 < U.card := Finset.card_pos.mpr hUne
    obtain ⟨k, hk⟩ : ∃ k : ℕ, U.card = k + 1 := ⟨U.card - 1, by omega⟩
    let e : Fin (k + 1) ≃o U := U.orderIsoOfFin hk
    let vU : Fin (k + 1) → O := fun j => (e j).1
    have hvU_mono : StrictMono vU := fun i j hij => e.strictMono hij
    have hvU_mem : ∀ j, vU j ∈ U := fun j => (e j).2
    have hvU_le : ∀ j, vU j ≤ α := fun j => Order.le_of_lt_add_one (hUα1 _ (hvU_mem j))
    let iα : Fin (k + 1) := e.symm ⟨α, hαU⟩
    have hvU_iα : vU iα = α := by simp [vU, iα]
    have hvU_last : vU (Fin.last k) = α := by
      apply le_antisymm (hvU_le (Fin.last k))
      rw [← hvU_iα]
      rcases (Fin.le_last iα).lt_or_eq with hlt | heq
      · exact (hvU_mono hlt).le
      · rw [heq]
    let D : PosDemand (k + 1) := reachDemandOfTuple vU
    refine ⟨k, D, ⟨vU, realizes_reachDemandOfTuple_self hvU_mono, hvU_last⟩, fun w hw => ?_⟩
    -- Either `w (last k) ≥ α` directly, or `w (last k) < α < ε₀` and `hU` gives `α ≤ w (last k)`!
    by_contra! hw_lt
    have hw_lt_eps0 : ∀ j, w j < eps0 := by
      intro j
      have hj : w j ≤ w (Fin.last k) := by
        rcases (Fin.le_last j).lt_or_eq with hlt | rfl
        · exact (hw.1 hlt).le
        · exact le_rfl
      exact (hj.trans_lt hw_lt).trans hα
    let h : O → O := fun x => if hx : x ∈ U then w (e.symm ⟨x, hx⟩) else 0
    have hh_eq : ∀ j, h (vU j) = w j := by
      intro j
      have hm : vU j ∈ U := hvU_mem j
      simp only [h, dif_pos hm]
      congr 1
      exact e.symm_apply_apply j
    have hh_mono : ∀ x ∈ U, ∀ y ∈ U, x < y → h x < h y := by
      intro x hx y hy hxy
      have h1 : x = vU (e.symm ⟨x, hx⟩) := by simp [vU]
      have h2 : y = vU (e.symm ⟨y, hy⟩) := by simp [vU]
      rw [h1, h2, hh_eq, hh_eq]
      exact hw.1 (by simpa using hxy)
    have hh_keep : ∀ x ∈ U, ∀ y ∈ U,
        R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (h x) (h y) := by
      intro x hx y hy hxy
      let ix := e.symm ⟨x, hx⟩
      let iy := e.symm ⟨y, hy⟩
      have hx_eq : vU ix = x := by simp [vU, ix]
      have hy_eq : vU iy = y := by simp [vU, iy]
      have hR : Reach (vU ix) (vU iy) := by
        rw [hx_eq, hy_eq]
        exact (reach_iff_pureR1_of_lt_eps0 ((Order.le_of_lt_add_one (hUα1 y hy)).trans_lt hα)).mpr hxy
      have hRh : Reach (w ix) (w iy) :=
        ((realizes_reachDemandOfTuple_iff hvU_mono w).mp hw).2 ix iy hR
      have hhx : h x = w ix := by rw [← hx_eq, hh_eq]
      have hhy : h y = w iy := by rw [← hy_eq, hh_eq]
      rw [hhx, hhy]
      exact (reach_iff_pureR1_of_lt_eps0 (hw_lt_eps0 iy)).mp hRh
    have hα_le : α ≤ w iα := by
      have := hU h hh_mono hh_keep
      rw [← hvU_iα, hh_eq] at this
      exact hvU_iα ▸ this
    have hiα_le : w iα ≤ w (Fin.last k) := by
      rcases (Fin.le_last iα).lt_or_eq with hlt | heq
      · exact (hw.1 hlt).le
      · rw [heq]
    exact not_lt_of_ge (hα_le.trans hiα_le) hw_lt

/-- **No nonzero limit ordinal `< ε₀` is a `LeastTop` of any unparameterized `PosDemand`**
(generalizing `JointPinsStageOne.not_leastTop_omega` to all nonzero limits `< ε₀`). -/
theorem not_leastTop_of_isSuccLimit_lt_eps0 {α : O} (hα : α < eps0)
    (hlim : Order.IsSuccLimit α) :
    ¬ ∃ (k : ℕ) (D : PosDemand (k + 1)), LeastTop D α := by
  rw [leastTop_iff_r1HardWall_of_lt_eps0 hα]
  intro hwall
  obtain ⟨an, han_eq⟩ := exists_nonote_of_lt_eps0 hα
  have han0 : an.val ≠ 0 := by
    intro hz
    have h0 : α = 0 := by rw [← han_eq]; simp [NONote.repr, hz]
    exact hlim.ne_bot (by simpa [Order.IsSuccLimit] using h0)
  let e : ONote := R1Calculator.lastExponent an.val
  have he_nf : e.NF := R1Calculator.lastExponent_nf an.2
  have he0 : e ≠ 0 := by
    intro hz
    have hσα : (initPart an.val).repr + ω ^ e.repr = an.repr :=
      initPart_add_lastExponent an.2 han0
    rw [han_eq, hz] at hσα
    have h1 : (initPart an.val).repr + 1 = α := by simpa using hσα
    exact not_le_of_gt (hlim.add_one_lt (han_eq ▸ initPart_repr_lt an.2 han0)) h1.ge
  have h1_le_ps : (1 : O) ≤ (R1Calculator.principalSum e).repr :=
    Order.one_le_iff_pos.mpr (R1Calculator.principalSum_repr_pos he_nf he0)
  have hR1 : R1Calculator.PureR1.R1 α (α + 1) := by
    rw [← han_eq]
    refine (R1Calculator.PureR1.endpoint_semantic an (an.repr + 1)).mpr ⟨le_self_add, ?_⟩
    change an.repr + 1 ≤ (R1Calculator.endpoint an.val).repr
    haveI : ONote.NF an.val := an.2
    haveI : ONote.NF (R1Calculator.principalSum e) := R1Calculator.principalSum_nf he_nf
    rw [R1Calculator.endpoint, ONote.repr_add]
    exact add_le_add_right h1_le_ps an.repr
  exact hwall α le_rfl hR1

/-- **Even successor non-walls `< ε₀` fail to be `LeastTop`:** `ω² + 1` is `PinnedBelow`
(in fact a coordinate of a `PointwiseLeast` width-0 demand) yet is NOT the `LeastTop` of any
unparameterized finite positive `E`-demand. -/
theorem not_leastTop_omega_sq_add_one :
    PinnedBelow (ω ^ (2 : O) + 1) ∧
    ¬ ∃ (k : ℕ) (D : PosDemand (k + 1)), LeastTop D (ω ^ (2 : O) + 1) := by
  let w2 : NONote := ⟨ONote.oadd (ONote.oadd 0 2 0) 1 0, by decide⟩
  let w2p1 : NONote := ⟨ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 1 0), by decide⟩
  let w2p2 : NONote := ⟨ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 2 0), by decide⟩
  have hw2 : w2.repr = ω ^ (2 : O) := by
    change (ONote.oadd (ONote.oadd 0 2 0) 1 0).repr = ω ^ (2 : O); simp [ONote.repr]
  have hw2p1 : w2p1.repr = ω ^ (2 : O) + 1 := by
    change (ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 1 0)).repr = ω ^ (2 : O) + 1
    simp [ONote.repr]
  have hw2p2 : w2p2.repr = ω ^ (2 : O) + 2 := by
    change (ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 2 0)).repr = ω ^ (2 : O) + 2
    simp [ONote.repr]
  have hlt : ω ^ (2 : O) + 1 < eps0 := hw2p1 ▸ nonote_repr_lt_eps0 w2p1
  refine ⟨pinnedBelow_of_lt_eps0 hlt, ?_⟩
  rw [leastTop_iff_r1HardWall_of_lt_eps0 hlt]
  intro hwall
  have hR1 : R1Calculator.PureR1.R1 (ω ^ (2 : O)) (ω ^ (2 : O) + 1 + 1) := by
    have h2 : (ω ^ (2 : O) + 1 + 1 : O) = ω ^ (2 : O) + 2 := by
      rw [add_assoc]; norm_num
    rw [h2, ← hw2p2, ← hw2]
    exact (R1Calculator.PureR1.intervalCheck_iff_R1 w2 w2p2).mp (by decide)
  exact hwall (ω ^ (2 : O)) le_self_add hR1

end PinnedDownEps0


/-! ### Section 3: Unconditional ZFC `CutLowerData ε₀` and `< ε₀` Stage-1 Parameter Closure -/

section Eps0Cut

private lemma eps0_isSuccLimit : Order.IsSuccLimit eps0 := by
  rw [← omega_opow_eps0]
  exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 eps0_pos.ne'

private lemma eps0_limit_witness : ∀ a < eps0, ∃ b, a < b ∧ b < eps0 :=
  fun a ha => ⟨a + 1, lt_add_one a, eps0_isSuccLimit.add_one_lt ha⟩

/-- **Unconditional ZFC `PinnedDownIn ε₀`:** every `α < ε₀` is pinned from below by an
unparameterized finite positive `E`-demand witnessed strictly below `ε₀`. -/
theorem pinnedDownIn_eps0 : PinnedDownIn eps0 := by
  intro α hα
  obtain ⟨k, D, v, i, _, hv, hvi, htop⟩ := exists_pointwiseLeast_coord_of_lt_eps0 hα
  exact ⟨k, D, i, ⟨⟨v, hv.1, hvi⟩, fun w hw => hvi ▸ hv.2 w hw i⟩, v, hv.1, hvi, htop⟩

/-- **Fixed-prefix lowering below `ε₀`:** direct consequence of the exact `PureR1` root
characterization `E_succ_iff_of_lt_eps0`. -/
theorem E_lower_below_eps0 {n : ℕ} {x y : ℕ → O} (hE : E n x y) (hy : y n < eps0)
    {r : ℕ} (hr : r ≤ n) (hfix : ∀ i < r, x i = y i)
    (q : ℕ → O) (hq_mono : ∀ i j, i < j → j < r → q i < q j)
    (_hq_lt : ∀ i < r, q i < eps0) (hq_le : ∀ i < r, q i ≤ x i) :
    E n (replacePrefix x r q) (replacePrefix y r q) := by
  cases n with
  | zero =>
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr
    exact hE.congr (fun i _ => by simp [replacePrefix]) (fun i _ => by simp [replacePrefix])
  | succ k =>
    obtain ⟨hsh, heq, root, hroot_gt, hroot_le, hR1⟩ := (E_succ_iff_of_lt_eps0 hy).mp hE
    have hy'_top : replacePrefix y r q (k + 1) = y (k + 1) := by
      simp [replacePrefix, Nat.not_lt.mpr hr]
    have hx'_top : replacePrefix x r q (k + 1) = x (k + 1) := by
      simp [replacePrefix, Nat.not_lt.mpr hr]
    refine (E_succ_iff_of_lt_eps0 (hy'_top ▸ hy)).mpr ⟨?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro i j hij hj
        by_cases hjr : j < r
        · have hir : i < r := hij.trans hjr
          simpa [replacePrefix, hir, hjr] using hq_mono i j hij hjr
        · by_cases hir : i < r
          · simp only [replacePrefix, hir, hjr, ↓reduceIte]
            exact (hq_le i hir).trans_lt (hsh.left i j hij hj)
          · simp only [replacePrefix, hir, hjr, ↓reduceIte]
            exact hsh.left i j hij hj
      · intro i j hij hj
        by_cases hjr : j < r
        · have hir : i < r := hij.trans hjr
          simpa [replacePrefix, hir, hjr] using hq_mono i j hij hjr
        · by_cases hir : i < r
          · simp only [replacePrefix, hir, hjr, ↓reduceIte]
            exact ((hq_le i hir).trans_eq (hfix i hir)).trans_lt (hsh.right i j hij hj)
          · simp only [replacePrefix, hir, hjr, ↓reduceIte]
            exact hsh.right i j hij hj
      · intro i hi
        by_cases hir : i < r
        · simp [replacePrefix, hir]
        · simp only [replacePrefix, hir, ↓reduceIte]
          exact hsh.le i hi
    · intro i hi
      by_cases hir : i < r
      · simp [replacePrefix, hir]
      · simp only [replacePrefix, hir, ↓reduceIte]
        exact heq i hi
    · refine ⟨root, ?_, hx'_top ▸ hroot_le, hy'_top ▸ hR1⟩
      by_cases hkr : k < r
      · simp only [replacePrefix, hkr, ↓reduceIte]
        exact ((hq_le k hkr).trans_eq (hfix k hkr)).trans_lt hroot_gt
      · simp only [replacePrefix, hkr, ↓reduceIte]
        exact hroot_gt

/-- **Unconditional ZFC `CutLowerData ε₀` on `Ordinal.{0}`.** -/
theorem cutLowerData_eps0 : CutLowerData eps0 where
  pinnedDownIn := pinnedDownIn_eps0
  eqBelowTop := fun _ _ _ hE hy i hi => E_eq_below_top_of_lt_eps0 hE hy i hi
  lowerBelow := fun _ _ _ hE hy _ hr hfix q hq_mono hq_lt hq_le =>
    E_lower_below_eps0 hE hy hr hfix q hq_mono hq_lt hq_le

/-- **All-roof fixed-prefix lowering below `ε₀`:** for ANY `E n x y` (at any roof `y n : O`),
any fixed prefix `< ε₀` can be lowered to any strictly increasing tuple `q ≤ x`. -/
theorem E_lower_prefix_lt_eps0 {n : ℕ} {x y : ℕ → O} (hE : E n x y)
    (r : ℕ) (hr : r ≤ n) (hfix : ∀ i < r, x i = y i)
    (q : ℕ → O) (hq_mono : ∀ i j, i < j → j < r → q i < q j)
    (hq_lt : ∀ i < r, q i < eps0) (hq_le : ∀ i < r, q i ≤ x i) :
    E n (replacePrefix x r q) (replacePrefix y r q) :=
  E_lower_prefix_of_cut cutLowerData_eps0 (y n) n x y rfl hE r hr hfix q hq_mono hq_lt hq_le

/-- **All-roof interior no-move through `≤ ε₀`:** no `E n`-row (at ANY roof `y n : O`)
moves any interior coordinate `y i ≤ ε₀`. Raises the barrier from `≤ ω²` to `≤ ε₀`. -/
theorem ordinal_eq_of_le_eps0 {n : ℕ} {x y : ℕ → O} (hE : E n x y)
    {i : ℕ} (hi : i < n) (hyi : y i ≤ eps0) : x i = y i :=
  eq_of_le_cut_of_limit cutLowerData_eps0 eps0_limit_witness hE hi hyi

/-- **All-roof left-interior no-move below `ε₀`:** no `E n`-row (at ANY roof `y n : O`)
can map an interior coordinate `y i` down to `x i < ε₀`. -/
theorem ordinal_eq_of_x_lt_eps0 {n : ℕ} {x y : ℕ → O} (hE : E n x y)
    {i : ℕ} (hi : i < n) (hxi : x i < eps0) : x i = y i := by
  by_contra hne
  have hlt : x i < y i := (hE.shape.le i hi.le).lt_of_ne hne
  have hlt_top : y i < y n := hE.shape.right i n hi le_rfl
  obtain ⟨k, D, j, hlc, v, hv, hvj, htop⟩ := pinnedDownIn_eps0 (x i) hxi
  classical
  let F : Finset O := insert (y i) (Finset.univ.image v)
  have hsub : ∀ l : Fin (k + 1), v l ∈ F := fun l =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem v (Finset.mem_univ l))
  have hlow : ∀ p ∈ F, p < y n := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact hlt_top
    · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hp'
      have hvl : v l < eps0 := (hv.1.monotone (Fin.le_last l)).trans_lt htop
      rcases lt_or_ge (y n) eps0 with hyn | hyn
      · -- if `y n < eps0`, `E_eq_below_top_of_lt_eps0` already contradicts `hne`
        exact absurd (E_eq_below_top_of_lt_eps0 hE hyn i hi) hne
      · exact hvl.trans_le hyn
  obtain ⟨f, rf⟩ := hE.respond F hlow
  have hreal : Realizes D (f ∘ v) := hv.map hsub rf.mono rf.keep
  have hle : x i ≤ f (x i) := hvj ▸ hlc.2 (f ∘ v) hreal
  have hf_yi : f (y i) = x i := rf.pin i hi.le (Finset.mem_insert_self _ _)
  have hmono : f (x i) < f (y i) :=
    rf.mono (x i) (hvj ▸ hsub j) (y i) (Finset.mem_insert_self _ _) hlt
  exact not_lt_of_ge hle (hf_yi ▸ hmono)

/-- Every realizable `ParamDemand eps0 (k + 1)` has `LeastTopParam < S_E` unconditionally in ZFC. -/
theorem leastTopParam_lt_stageOne_of_lt_eps0 {k : ℕ} (q : ParamDemand eps0 (k + 1))
    {t : O} (ht : LeastTopParam q t) :
    t < (iterCore ordinal_omegaRegular 1).1 :=
  leastTopParam_lt_stageOne_of_cut ordinal_omegaRegular cutLowerData_eps0 q ht

/-- For every `a ≤ ε₀`, `stepCore` at `a` equals stage-1 `S_E` unconditionally in ZFC. -/
theorem stepCore_eq_stageOne_of_le_eps0 {a : O} (hcnt : (Set.Iio a).Countable) (ha : a ≤ eps0) :
    (stepCore ordinal_omegaRegular a hcnt).1 = (iterCore ordinal_omegaRegular 1).1 :=
  stepCore_eq_stageOne_of_le_cut ordinal_omegaRegular cutLowerData_eps0 hcnt ha

/-- `stepCore` at `ε₀` equals stage-1 `S_E` unconditionally in ZFC. -/
theorem stepCore_eps0_eq_stageOne (hcnt : (Set.Iio eps0).Countable) :
    (stepCore ordinal_omegaRegular eps0 hcnt).1 = (iterCore ordinal_omegaRegular 1).1 :=
  stepCore_eq_stageOne_of_le_eps0 hcnt le_rfl

/-- For every strictly increasing `q₀ < … < q_{r-1} < ε₀` and every `b ≥ S_E`,
`E r (q₀, …, q_{r-1}, S_E) (q₀, …, q_{r-1}, b)` holds unconditionally in ZFC. -/
theorem stageOne_Er_of_lt_eps0 {r : ℕ} (hr : 0 < r)
    (q : ℕ → O) (hq_mono : ∀ i j, i < j → j < r → q i < q j)
    (hq_lt : ∀ i < r, q i < eps0)
    {b : O} (hb : (iterCore ordinal_omegaRegular 1).1 ≤ b) :
    E r (replacePrefix (fun _ => (iterCore ordinal_omegaRegular 1).1) r q)
        (replacePrefix (fun _ => b) r q) :=
  stageOne_Er_of_cut ordinal_omegaRegular cutLowerData_eps0 hr q hq_mono hq_lt hb

/-- For every `p < ε₀`, `E 1 (p, S_E) (p, C_E)` holds unconditionally in ZFC. -/
theorem stageOne_E1_coreLimit_of_lt_eps0 {p : O} (hp : p < eps0) :
    E 1 (cons p (fun _ => (iterCore ordinal_omegaRegular 1).1))
        (cons p (fun _ => coreLimit ordinal_omegaRegular)) :=
  stageOne_E1_coreLimit_of_cut ordinal_omegaRegular cutLowerData_eps0 hp

/-- If stage two exceeds stage one (`S_E < C_E`), any separating parameter `p` for
`¬ E 1 (p, S_E) (p, C_E)` must satisfy `ε₀ ≤ p < S_E`. -/
theorem stageOne_lt_coreLimit_exists_eps0_le_param
    (hlt : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular) :
    ∃ p, eps0 ≤ p ∧ p < (iterCore ordinal_omegaRegular 1).1 ∧
      ¬ E 1 (cons p (fun _ => (iterCore ordinal_omegaRegular 1).1))
            (cons p (fun _ => coreLimit ordinal_omegaRegular)) :=
  stageOne_lt_coreLimit_exists_ge_of_cut ordinal_omegaRegular cutLowerData_eps0 hlt

end Eps0Cut

/-! ### Section 4: Crossing `ε₀` — Unconditional ZFC Classification of `[ε₀, ε₀ + ω]` -/

section AboveEps0

private lemma not_proper_reach_of_covBy_left {a b c : O} (hca : c ⋖ a) (hab : a < b) :
    ¬ Reach a b := by
  intro hE
  let F : Finset O := {c, a}
  have hlow : ∀ x ∈ F, x < b := by
    intro x hx
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hca.lt.trans hab
    · exact hab
  obtain ⟨f, rf⟩ := hE.respond F hlow
  have hfc : f c = c := rf.fix c (by simp [F]) hca.lt
  have hlt1 : c < f a := hfc ▸ rf.mono c (by simp [F]) a (by simp [F]) hca.lt
  have hlt2 : f a < a := rf.bound a (by simp [F])
  exact hca.2 hlt1 hlt2

private lemma ordinal_covBy_add_one (α : O) : α ⋖ α + 1 :=
  ⟨lt_add_one α, fun _ h1 h2 => not_le_of_gt h2 (by
    rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt h1)⟩

private lemma omega_le_omegaTower_succ (M : ℕ) : (ω : O) ≤ omegaTower (M + 1) := by
  induction M with
  | zero =>
    simp [omegaTower]
  | succ M ih =>
    exact ih.trans (omegaTower_strictMono (Nat.lt_succ_self (M + 1))).le

private lemma shape_right_le {n : ℕ} {u v : ℕ → O} (h : Shape n u v) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ n) : v i ≤ v j :=
  hij.eq_or_lt.elim (fun heq => heq ▸ le_rfl) (fun hlt => (h.right i j hlt hj).le)

private lemma repr_le_principalSum_of_oadd (e : ONote) (he : e.NF) :
    ω ^ e.repr ≤ (R1Calculator.principalSum (ONote.oadd e 1 0)).repr := by
  haveI : e.NF := he
  have hstep := R1Calculator.principalSum_step_repr (e := e) (a := 0) 1
    (he.oadd 1 ONote.NFBelow.zero)
  rw [hstep]
  simp

/-- For every `M, j : ℕ`, `PureR1.R1 (omegaTower (M + 2)) (omegaTower (M + 2) + j)` holds. -/
theorem pureR1_omegaTower_add_nat (M j : ℕ) :
    R1Calculator.PureR1.R1 (omegaTower (M + 2)) (omegaTower (M + 2) + (j : O)) := by
  have hrepr : (towerNote (M + 2)).repr = omegaTower (M + 2) := towerNote_repr (M + 2)
  rw [← hrepr, R1Calculator.PureR1.endpoint_semantic]
  refine ⟨le_self_add, ?_⟩
  have hep : (R1Calculator.endpointNF (towerNote (M + 2))).repr =
      (towerNote (M + 2)).repr + (R1Calculator.principalSum (towerNote (M + 1)).val).repr := by
    change (R1Calculator.endpoint (ONote.oadd (towerNote (M + 1)).val 1 0)).repr = _
    rw [R1Calculator.endpoint_principal_repr (towerNote (M + 1)).val (towerNote (M + 1)).2]
    rfl
  rw [hep]
  apply add_le_add_right
  have hj_lt : (j : O) < ω := Ordinal.natCast_lt_omega0 j
  have h1 : (ω : O) ≤ omegaTower (M + 1) := omega_le_omegaTower_succ M
  have h2 : omegaTower (M + 1) ≤ (R1Calculator.principalSum (towerNote (M + 1)).val).repr := by
    change omegaTower (M + 1) ≤ (R1Calculator.principalSum (ONote.oadd (towerNote M).val 1 0)).repr
    have h3 : omegaTower (M + 1) = ω ^ (towerNote M).repr := by
      rw [towerNote_repr M]; rfl
    rw [h3]
    exact repr_le_principalSum_of_oadd (towerNote M).val (towerNote M).2
  exact (hj_lt.le.trans h1).trans h2

private lemma lt_eps0_add_nat_iff {α : O} {k : ℕ} (hα : eps0 ≤ α) :
    α < eps0 + (k : O) ↔ ∃ j : ℕ, j < k ∧ α = eps0 + (j : O) := by
  constructor
  · intro hlt
    have hsub : α - eps0 < (k : O) := by
      have h1 : eps0 + (α - eps0) < eps0 + (k : O) := by
        rwa [Ordinal.add_sub_cancel_of_le hα]
      exact (add_lt_add_iff_left eps0).mp h1
    obtain ⟨j, hj⟩ := Ordinal.lt_omega0.mp (hsub.trans (Ordinal.natCast_lt_omega0 k))
    have hjk : j < k := by
      rw [hj] at hsub
      exact Nat.cast_lt.mp hsub
    exact ⟨j, hjk, by rw [← hj, Ordinal.add_sub_cancel_of_le hα]⟩
  · rintro ⟨j, hjk, rfl⟩
    exact add_lt_add_right (Nat.cast_lt.mpr hjk) eps0

private lemma le_eps0_add_nat_iff {α : O} {k : ℕ} (hα : eps0 ≤ α) :
    α ≤ eps0 + (k : O) ↔ ∃ j : ℕ, j ≤ k ∧ α = eps0 + (j : O) := by
  have h1 : α ≤ eps0 + (k : O) ↔ α < eps0 + ((k + 1 : ℕ) : O) := by
    have hk : eps0 + ((k + 1 : ℕ) : O) = eps0 + (k : O) + 1 := by
      push_cast; rw [add_assoc]
    rw [hk, ← Order.succ_eq_add_one, Order.lt_succ_iff]
  rw [h1, lt_eps0_add_nat_iff hα]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, Nat.lt_succ_iff.mp hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, Nat.lt_succ_of_le hj, rfl⟩

private lemma lt_eps0_add_omega_iff {α : O} (hα : eps0 ≤ α) :
    α < eps0 + ω ↔ ∃ j : ℕ, α = eps0 + (j : O) := by
  constructor
  · intro hlt
    have hsub : α - eps0 < ω := by
      have h1 : eps0 + (α - eps0) < eps0 + ω := by
        rwa [Ordinal.add_sub_cancel_of_le hα]
      exact (add_lt_add_iff_left eps0).mp h1
    obtain ⟨j, hj⟩ := Ordinal.lt_omega0.mp hsub
    exact ⟨j, by rw [← hj, Ordinal.add_sub_cancel_of_le hα]⟩
  · rintro ⟨j, rfl⟩
    exact add_lt_add_right (Ordinal.natCast_lt_omega0 j) eps0

/-- Simultaneous induction proving `∀ k : ℕ, Reach eps0 (eps0 + k)` together with interior
no-move and left-endpoint rigidity on `[eps0, eps0 + k]`. -/
private theorem reach_eps0_add_nat_aux :
    ∀ k : ℕ, ∀ l ≤ k, Reach eps0 (eps0 + (l : O)) := by
  intro k
  induction k with
  | zero =>
    intro l hl
    obtain rfl : l = 0 := Nat.eq_zero_of_le_zero hl
    simpa using reach_refl eps0
  | succ k ih =>
    -- First deduce interior no-move for all `E m u v` with `v m ≤ eps0 + k`.
    have hno_move : ∀ {m : ℕ} {u v : ℕ → O}, E m u v → v m ≤ eps0 + (k : O) →
        ∀ i < m, u i = v i := by
      intro m u v hE hv_le i hi
      by_contra hne
      have hlt_uv : u i < v i := (hE.shape.le i hi.le).lt_of_ne hne
      have hge_eps0 : eps0 ≤ u i := by
        by_contra! hlt
        exact hne (ordinal_eq_of_x_lt_eps0 hE hi hlt)
      have hv_lt : v i < v m := hE.shape.right i m hi le_rfl
      obtain ⟨a, ha_le, hua⟩ := (le_eps0_add_nat_iff hge_eps0).mp
        (hlt_uv.le.trans (hv_lt.le.trans hv_le))
      obtain ⟨b, hb_le, hvb⟩ := (le_eps0_add_nat_iff (hge_eps0.trans hlt_uv.le)).mp
        (hv_lt.le.trans hv_le)
      have hab : a < b := by
        rw [hua, hvb] at hlt_uv
        exact Nat.cast_lt.mp ((add_lt_add_iff_left eps0).mp hlt_uv)
      let F : Finset O := (Finset.range (b + 1)).image (fun j : ℕ => eps0 + (j : O))
      have hmemF : ∀ j ≤ b, eps0 + (j : O) ∈ F := fun j hj =>
        Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
      have hlowF : ∀ p ∈ F, p < v m := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
        have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact (add_le_add_right (Nat.cast_le.mpr hjb) eps0).trans_lt (hvb ▸ hv_lt)
      obtain ⟨f, rf⟩ := hE.respond F hlowF
      have hf_b : f (eps0 + (b : O)) = eps0 + (a : O) := by
        rw [← hvb, ← hua]
        exact rf.pin i hi.le (hvb ▸ hmemF b le_rfl)
      have hR_b : Reach eps0 (eps0 + (b : O)) := ih b hb_le
      have hR_f : Reach (f eps0) (f (eps0 + (b : O))) := by
        have hkeep := rf.keep 0 (fun _ => eps0) (fun _ => eps0 + (b : O)) hR_b
          (fun _ _ => ⟨by simpa using hmemF 0 (Nat.zero_le b), hmemF b le_rfl⟩)
        exact hkeep.congr (fun _ _ => rfl) (fun _ _ => rfl)
      rw [hf_b] at hR_f
      have hfeps0 : eps0 ≤ f eps0 :=
        cut_le_left_top_of_pinnedDownIn pinnedDownIn_eps0 hR_f le_self_add
      have hge : ∀ j ≤ b, eps0 + (j : O) ≤ f (eps0 + (j : O)) := by
        intro j
        induction j with
        | zero => intro _; simpa using hfeps0
        | succ j ihj =>
          intro hjs
          have hj_le : j ≤ b := Nat.le_of_succ_le hjs
          have hstep : f (eps0 + (j : O)) < f (eps0 + ((j + 1 : ℕ) : O)) :=
            rf.mono _ (hmemF j hj_le) _ (hmemF (j + 1) hjs)
              (add_lt_add_right (Nat.cast_lt.mpr (Nat.lt_succ_self j)) eps0)
          have hlt' : eps0 + (j : O) < f (eps0 + ((j + 1 : ℕ) : O)) :=
            (ihj hj_le).trans_lt hstep
          have hsucc : eps0 + ((j + 1 : ℕ) : O) = Order.succ (eps0 + (j : O)) := by
            rw [Order.succ_eq_add_one]; push_cast; rw [add_assoc]
          have hle := Order.succ_le_of_lt hlt'
          rwa [← hsucc] at hle
      have hcontra := hge b le_rfl
      rw [hf_b] at hcontra
      exact not_lt_of_ge hcontra (add_lt_add_right (Nat.cast_lt.mpr hab) eps0)
    -- Next deduce rigidity of the last-but-one entry when `u m < v m ≤ eps0 + k`.
    have hrigid_succ : ∀ {r : ℕ} {u v : ℕ → O}, E (r + 1) u v →
        v (r + 1) ≤ eps0 + (k : O) → u (r + 1) < v (r + 1) → v r < eps0 := by
      intro r u v hE hv_le huv
      by_contra! hvr_ge
      have hur_eq : u r = v r := hno_move hE hv_le r (Nat.lt_succ_self r)
      have hvr_lt : v r < u (r + 1) := hur_eq ▸ hE.shape.left r (r + 1) (Nat.lt_succ_self r) le_rfl
      obtain ⟨a, _, hva⟩ := (le_eps0_add_nat_iff hvr_ge).mp
        (hvr_lt.le.trans (huv.le.trans hv_le))
      obtain ⟨b, _, hub⟩ := (le_eps0_add_nat_iff (hvr_ge.trans hvr_lt.le)).mp
        (huv.le.trans hv_le)
      have hab : a < b := by
        rw [hva, hub] at hvr_lt
        exact Nat.cast_lt.mp ((add_lt_add_iff_left eps0).mp hvr_lt)
      let F : Finset O := (Finset.range (b + 1)).image (fun j : ℕ => eps0 + (j : O))
      have hmemF : ∀ j ≤ b, eps0 + (j : O) ∈ F := fun j hj =>
        Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
      have hlowF : ∀ p ∈ F, p < v (r + 1) := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
        have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact (add_le_add_right (Nat.cast_le.mpr hjb) eps0).trans_lt (hub ▸ huv)
      obtain ⟨f, rf⟩ := hE.respond F hlowF
      have hf_a : f (eps0 + (a : O)) = eps0 + (a : O) := by
        have hpin := rf.pin r (Nat.le_succ r) (hva ▸ hmemF a hab.le)
        rw [hur_eq, hva] at hpin
        exact hpin
      have hge : ∀ t ≤ b - a, eps0 + ((a + t : ℕ) : O) ≤ f (eps0 + ((a + t : ℕ) : O)) := by
        intro t
        induction t with
        | zero => intro _; simpa using hf_a.ge
        | succ t iht =>
          intro hts
          have ht_le : t ≤ b - a := Nat.le_of_succ_le hts
          have hstep : f (eps0 + ((a + t : ℕ) : O)) < f (eps0 + ((a + (t + 1) : ℕ) : O)) :=
            rf.mono _ (hmemF (a + t) (by omega)) _ (hmemF (a + (t + 1)) (by omega))
              (add_lt_add_right (Nat.cast_lt.mpr (by omega)) eps0)
          have hlt' : eps0 + ((a + t : ℕ) : O) < f (eps0 + ((a + (t + 1) : ℕ) : O)) :=
            (iht ht_le).trans_lt hstep
          have hsucc : eps0 + ((a + (t + 1) : ℕ) : O) = Order.succ (eps0 + ((a + t : ℕ) : O)) := by
            rw [Order.succ_eq_add_one]; push_cast; rw [add_assoc, add_assoc]
          have hle := Order.succ_le_of_lt hlt'
          rwa [← hsucc] at hle
      have hcontra := hge (b - a) le_rfl
      have hba : a + (b - a) = b := Nat.add_sub_of_le hab.le
      rw [hba] at hcontra
      have hbd : f (eps0 + (b : O)) < eps0 + (b : O) :=
        hub ▸ rf.bound (eps0 + (b : O)) (hmemF b le_rfl)
      exact not_lt_of_ge hcontra hbd
    -- Now prove `Reach eps0 (eps0 + (k + 1))` (and hence all `l ≤ k + 1`).
    intro l hl
    rcases hl.eq_or_lt with rfl | hlt_l
    · refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => le_self_add⟩, fun F hlow => ?_⟩
      classical
      -- Bound `F ∩ Iio eps0` below `γ := omegaTower (M + 2)`.
      let Flow : Finset O := F.filter (· < eps0)
      have hM : ∃ M : ℕ, ∀ p ∈ Flow, p < omegaTower (M + 2) := by
        rcases Flow.eq_empty_or_nonempty with hEmp | hNe
        · exact ⟨0, fun p hp => (Finset.notMem_empty p (hEmp ▸ hp)).elim⟩
        · have hmax_lt : Flow.max' hNe < eps0 := (Finset.mem_filter.mp (Flow.max'_mem hNe)).2
          have hex : ∃ n : ℕ, Flow.max' hNe < omegaTower n := by
            by_contra! hall
            exact not_le_of_gt hmax_lt (Ordinal.iSup_le hall)
          obtain ⟨n, hn⟩ := hex
          refine ⟨n, fun p hp => (Flow.le_max' p hp).trans_lt (hn.trans ?_)⟩
          exact omegaTower_strictMono (by omega)
      obtain ⟨M, hM⟩ := hM
      let γ : O := omegaTower (M + 2)
      have hγ_lt : γ < eps0 := omegaTower_lt_eps0 (M + 2)
      let f : O → O := fun x => if x < eps0 then x else γ + (x - eps0)
      have hf_lt : ∀ p ∈ F, p < eps0 → f p < γ := fun p hp hpe => by
        simp only [f, if_pos hpe]
        exact hM p (Finset.mem_filter.mpr ⟨hp, hpe⟩)
      have hf_ge_val : ∀ p, eps0 ≤ p → p < eps0 + ((k + 1 : ℕ) : O) →
          ∃ j ≤ k, p = eps0 + (j : O) ∧ f p = γ + (j : O) := by
        intro p hpe hplt
        obtain ⟨j, hjk, rfl⟩ := (lt_eps0_add_nat_iff hpe).mp hplt
        refine ⟨j, Nat.lt_succ_iff.mp hjk, rfl, ?_⟩
        simp only [f, if_neg (not_lt_of_ge (le_self_add : eps0 ≤ eps0 + (j : O)))]
        rw [Ordinal.add_sub_cancel]
      have hf_bound : ∀ p ∈ F, f p < eps0 := by
        intro p hp
        by_cases hpe : p < eps0
        · simp [f, hpe]
        · obtain ⟨j, _, _, hfp⟩ := hf_ge_val p (not_lt.mp hpe) (hlow p hp)
          rw [hfp]
          have h1 : γ + (j : O) < γ + ω := add_lt_add_right (Ordinal.natCast_lt_omega0 j) γ
          have h2 : γ + ω < eps0 := by
            have hω_lt : (ω : O) < eps0 := by
              have := omegaTower_lt_eps0 1
              simpa [omegaTower] using this
            rw [← omega_opow_eps0]
            exact Ordinal.isPrincipal_add_omega0_opow eps0
              (by simpa [omega_opow_eps0] using hγ_lt)
              (by simpa [omega_opow_eps0] using hω_lt)
          exact h1.trans h2
      refine ⟨f, ?_, ?_, ?_, hf_bound, ?_⟩
      · -- strict monotonicity on `F`
        intro a ha b hb hab
        by_cases hbe : b < eps0
        · have hae : a < eps0 := hab.trans hbe
          simpa [f, hae, hbe] using hab
        · by_cases hae : a < eps0
          · obtain ⟨j, _, _, hfb⟩ := hf_ge_val b (not_lt.mp hbe) (hlow b hb)
            rw [hfb]
            exact (hf_lt a ha hae).trans_le le_self_add
          · obtain ⟨ja, _, rfl, hfa⟩ := hf_ge_val a (not_lt.mp hae) (hlow a ha)
            obtain ⟨jb, _, rfl, hfb⟩ := hf_ge_val b (not_lt.mp hbe) (hlow b hb)
            rw [hfa, hfb]
            have hjab : ja < jb := Nat.cast_lt.mp ((add_lt_add_iff_left eps0).mp hab)
            exact add_lt_add_right (Nat.cast_lt.mpr hjab) γ
      · -- fix below `eps0`
        intro a _ hae
        simp [f, hae]
      · -- pin (vacuous for `n = 0`)
        intro i hi ha
        obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
        exact absurd (hlow _ ha) (lt_irrefl _)
      · -- preserve `E m u v` on `F`
        intro m u v hEuv hin
        have hvm_lt : v m < eps0 + ((k + 1 : ℕ) : O) := hlow (v m) (hin m le_rfl).2
        by_cases hvm_e : v m < eps0
        · -- Everything is `< eps0`, so `f` is identity on `u` and `v`.
          refine hEuv.congr (fun i hi => ?_) (fun i hi => ?_)
          · have hui : u i < eps0 :=
              ((hEuv.shape.le i hi).trans (shape_right_le hEuv.shape hi le_rfl)).trans_lt hvm_e
            simp [f, hui]
          · have hvi : v i < eps0 := (shape_right_le hEuv.shape hi le_rfl).trans_lt hvm_e
            simp [f, hvi]
        · have hvm_ge : eps0 ≤ v m := not_lt.mp hvm_e
          have hvm_le_k : v m ≤ eps0 + (k : O) := by
            have hk : eps0 + ((k + 1 : ℕ) : O) = eps0 + (k : O) + 1 := by
              push_cast; rw [add_assoc]
            rw [hk, ← Order.succ_eq_add_one, Order.lt_succ_iff] at hvm_lt
            exact hvm_lt
          have hu_eq_below : ∀ i < m, u i = v i := hno_move hEuv hvm_le_k
          rcases (hEuv.shape.le m le_rfl).eq_or_lt with htop_eq | htop_lt
          · -- Diagonal row (`u i = v i` for all `i ≤ m`): `E.refl`!
            have heq_all : ∀ i ≤ m, f (u i) = f (v i) := fun i hi => by
              rcases hi.eq_or_lt with rfl | hlt_i
              · rw [htop_eq]
              · rw [hu_eq_below i hlt_i]
            have hfu_mono : ∀ i j, i < j → j ≤ m → f (u i) < f (u j) := fun i j hij hj => by
              have hu_in := hin i (hij.le.trans hj)
              have hj_in := hin j hj
              by_cases hje : u j < eps0
              · have hie : u i < eps0 := (hEuv.shape.left i j hij hj).trans hje
                simpa [f, hie, hje] using hEuv.shape.left i j hij hj
              · by_cases hie : u i < eps0
                · obtain ⟨j', _, _, hfuj⟩ := hf_ge_val (u j) (not_lt.mp hje) (hlow _ hj_in.1)
                  rw [hfuj]; exact (hf_lt _ hu_in.1 hie).trans_le le_self_add
                · obtain ⟨ja, _, hua_eq, hfa⟩ := hf_ge_val (u i) (not_lt.mp hie) (hlow _ hu_in.1)
                  obtain ⟨jb, _, hub_eq, hfb⟩ := hf_ge_val (u j) (not_lt.mp hje) (hlow _ hj_in.1)
                  rw [hfa, hfb]
                  have hlt_ij : u i < u j := hEuv.shape.left i j hij hj
                  rw [hua_eq, hub_eq] at hlt_ij
                  have hjab : ja < jb :=
                    Nat.cast_lt.mp ((add_lt_add_iff_left eps0).mp hlt_ij)
                  exact add_lt_add_right (Nat.cast_lt.mpr hjab) γ
            exact (E.refl hfu_mono).congr (fun _ _ => rfl) (fun i hi => heq_all i hi)
          · -- Proper top jump `u m < v m ≤ eps0 + k`.
            have hum_ge : eps0 ≤ u m :=
              cut_le_left_top_of_pinnedDownIn pinnedDownIn_eps0 hEuv hvm_ge
            obtain ⟨jb, _, hv_eq, hfv⟩ := hf_ge_val (v m) hvm_ge hvm_lt
            obtain ⟨ja, _, hu_eq, hfu⟩ := hf_ge_val (u m) hum_ge (htop_lt.trans hvm_lt)
            have hR1_γ : R1Calculator.PureR1.R1 γ (γ + (jb : O)) :=
              pureR1_omegaTower_add_nat M jb
            have hfv_lt_eps0 : f (v m) < eps0 := hf_bound (v m) (hin m le_rfl).2
            cases m with
            | zero =>
              -- `u 0 = eps0` because successors cannot move properly under `Reach`.
              have hja0 : ja = 0 := by
                by_contra hne0
                obtain ⟨ja', rfl⟩ : ∃ ja', ja = ja' + 1 := Nat.exists_eq_succ_of_ne_zero hne0
                have hcov : eps0 + (ja' : O) ⋖ u 0 := by
                  rw [hu_eq]
                  have : eps0 + ((ja' + 1 : ℕ) : O) = eps0 + (ja' : O) + 1 := by
                    push_cast; rw [add_assoc]
                  rw [this]
                  exact ordinal_covBy_add_one _
                exact not_proper_reach_of_covBy_left hcov htop_lt
                  (hEuv.congr (fun i hi => by obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi; rfl)
                    (fun i hi => by obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi; rfl))
              subst hja0
              have hfu_eq : f (u 0) = γ := by simpa using hfu
              have hreach_γ : Reach (f (u 0)) (f (v 0)) := by
                rw [hfu_eq, hfv]
                exact (reach_iff_pureR1_of_lt_eps0 (hfv ▸ hfv_lt_eps0)).mpr hR1_γ
              exact hreach_γ.congr
                (fun i hi => by obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi; rfl)
                (fun i hi => by obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi; rfl)
            | succ r =>
              have hvr_lt : v r < eps0 := hrigid_succ hEuv hvm_le_k htop_lt
              have hfv_r_lt_γ : f (v r) < γ := hf_lt (v r) (hin r (Nat.le_succ r)).2 hvr_lt
              have hγ_le_fu : γ ≤ f (u (r + 1)) := hfu ▸ le_self_add
              have hR1_fv : R1Calculator.PureR1.R1 γ ((f ∘ v) (r + 1)) := by
                change R1Calculator.PureR1.R1 γ (f (v (r + 1)))
                rw [hfv]; exact hR1_γ
              refine (E_succ_iff_of_lt_eps0 hfv_lt_eps0).mpr ⟨?_, ?_, γ, hfv_r_lt_γ, hγ_le_fu, hR1_fv⟩
              · -- `Shape (r + 1) (f ∘ u) (f ∘ v)`
                refine ⟨?_, ?_, ?_⟩
                · intro i j hij hj
                  have hi_in := hin i (hij.le.trans hj)
                  by_cases hjr : j ≤ r
                  · have hje : u j < eps0 := by
                      rw [hu_eq_below j (Nat.lt_succ_of_le hjr)]
                      exact (shape_right_le hEuv.shape hjr (Nat.le_succ r)).trans_lt hvr_lt
                    have hie : u i < eps0 := (hEuv.shape.left i j hij hj).trans hje
                    simpa [f, hie, hje] using hEuv.shape.left i j hij hj
                  · obtain rfl : j = r + 1 := by omega
                    have hir : i ≤ r := Nat.lt_succ_iff.mp hij
                    have hie : u i < eps0 := by
                      rw [hu_eq_below i hij]
                      exact (shape_right_le hEuv.shape hir (Nat.le_succ r)).trans_lt hvr_lt
                    exact (hf_lt _ hi_in.1 hie).trans_le hγ_le_fu
                · intro i j hij hj
                  have hi_in := hin i (hij.le.trans hj)
                  by_cases hjr : j ≤ r
                  · have hje : v j < eps0 := (shape_right_le hEuv.shape hjr (Nat.le_succ r)).trans_lt hvr_lt
                    have hie : v i < eps0 := (hEuv.shape.right i j hij hj).trans hje
                    simpa [f, hie, hje] using hEuv.shape.right i j hij hj
                  · obtain rfl : j = r + 1 := by omega
                    have hir : i ≤ r := Nat.lt_succ_iff.mp hij
                    have hie : v i < eps0 := (shape_right_le hEuv.shape hir (Nat.le_succ r)).trans_lt hvr_lt
                    have hγ_le_fv : γ ≤ (f ∘ v) (r + 1) := by
                      change γ ≤ f (v (r + 1)); rw [hfv]; exact le_self_add
                    exact (hf_lt _ hi_in.2 hie).trans_le hγ_le_fv
                · intro i hi
                  dsimp only [Function.comp_apply]
                  rcases hi.eq_or_lt with rfl | hlt_i
                  · rw [hfu, hfv]
                    have hjab : ja < jb := by
                      rw [hu_eq, hv_eq] at htop_lt
                      exact Nat.cast_lt.mp ((add_lt_add_iff_left eps0).mp htop_lt)
                    exact add_le_add_right (Nat.cast_le.mpr hjab.le) γ
                  · rw [hu_eq_below i hlt_i]
              · intro i hi
                exact congrArg f (hu_eq_below i (Nat.lt_succ_of_le hi))
    · exact ih l (Nat.lt_succ_iff.mp hlt_l)

/-- **Unconditional ZFC:** `Reach ε₀ (ε₀ + k)` holds for every finite `k : ℕ`. -/
theorem reach_eps0_add_nat (k : ℕ) : Reach eps0 (eps0 + (k : O)) :=
  reach_eps0_add_nat_aux k k le_rfl

/-- **Unconditional ZFC:** `Reach ε₀ (ε₀ + 1)`. -/
theorem reach_eps0_succ : Reach eps0 (eps0 + 1) := by
  simpa using reach_eps0_add_nat 1

/-- **Unconditional ZFC:** `Reach ε₀ (ε₀ + ω)` (finite-compactness corollary of
`reach_eps0_add_nat`). -/
theorem reach_eps0_add_omega : Reach eps0 (eps0 + ω) := by
  refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => le_self_add⟩, fun F hlow => ?_⟩
  classical
  have hk : ∃ k : ℕ, ∀ p ∈ F, p < eps0 + (k : O) := by
    rcases F.eq_empty_or_nonempty with hEmp | hNe
    · exact ⟨0, fun p hp => (Finset.notMem_empty p (hEmp ▸ hp)).elim⟩
    · have hmax_lt : F.max' hNe < eps0 + ω := hlow _ (F.max'_mem hNe)
      by_cases hge : eps0 ≤ F.max' hNe
      · obtain ⟨j, hj⟩ := (lt_eps0_add_omega_iff hge).mp hmax_lt
        refine ⟨j + 1, fun p hp => (F.le_max' p hp).trans_lt ?_⟩
        rw [hj]
        exact add_lt_add_right (Nat.cast_lt.mpr (Nat.lt_succ_self j)) eps0
      · exact ⟨0, fun p hp => by simpa using (F.le_max' p hp).trans_lt (not_le.mp hge)⟩
  obtain ⟨k, hk⟩ := hk
  obtain ⟨f, rf⟩ := (reach_eps0_add_nat k).respond F hk
  exact ⟨f, rf.mono, rf.fix, fun i hi ha => by
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    exact absurd (hlow _ ha) (lt_irrefl _), rf.bound, rf.keep⟩

/-- **Unconditional ZFC interior no-move below `ε₀ + ω`:**
no `E n`-row with roof `< ε₀ + ω` moves any interior coordinate. -/
theorem E_eq_below_top_of_lt_eps0_add_omega {n : ℕ} {x y : ℕ → O}
    (hE : E n x y) (hy : y n < eps0 + ω) {i : ℕ} (hi : i < n) : x i = y i := by
  by_cases hye : y n < eps0
  · exact E_eq_below_top_of_lt_eps0 hE hye i hi
  · by_contra hne
    have hlt_uv : x i < y i := (hE.shape.le i hi.le).lt_of_ne hne
    have hge_eps0 : eps0 ≤ x i := by
      by_contra! hlt
      exact hne (ordinal_eq_of_x_lt_eps0 hE hi hlt)
    have hy_lt : y i < y n := hE.shape.right i n hi le_rfl
    obtain ⟨a, ha⟩ := (lt_eps0_add_omega_iff hge_eps0).mp
      (hlt_uv.trans (hy_lt.trans hy))
    obtain ⟨b, hb⟩ := (lt_eps0_add_omega_iff (hge_eps0.trans hlt_uv.le)).mp (hy_lt.trans hy)
    have hab : a < b := by
      rw [ha, hb] at hlt_uv
      exact Nat.cast_lt.mp ((add_lt_add_iff_left eps0).mp hlt_uv)
    let F : Finset O := (Finset.range (b + 1)).image (fun j : ℕ => eps0 + (j : O))
    have hmemF : ∀ j ≤ b, eps0 + (j : O) ∈ F := fun j hj =>
      Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
    have hlowF : ∀ p ∈ F, p < y n := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
      have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact (add_le_add_right (Nat.cast_le.mpr hjb) eps0).trans_lt (hb ▸ hy_lt)
    obtain ⟨f, rf⟩ := hE.respond F hlowF
    have hf_b : f (eps0 + (b : O)) = eps0 + (a : O) := by
      rw [← hb, ← ha]
      exact rf.pin i hi.le (hb ▸ hmemF b le_rfl)
    have hR_f : Reach (f eps0) (f (eps0 + (b : O))) := by
      have hkeep := rf.keep 0 (fun _ => eps0) (fun _ => eps0 + (b : O))
        (reach_eps0_add_nat b)
        (fun _ _ => ⟨by simpa using hmemF 0 (Nat.zero_le b), hmemF b le_rfl⟩)
      exact hkeep.congr (fun _ _ => rfl) (fun _ _ => rfl)
    rw [hf_b] at hR_f
    have hfeps0 : eps0 ≤ f eps0 :=
      cut_le_left_top_of_pinnedDownIn pinnedDownIn_eps0 hR_f le_self_add
    have hge : ∀ j ≤ b, eps0 + (j : O) ≤ f (eps0 + (j : O)) := by
      intro j
      induction j with
      | zero => intro _; simpa using hfeps0
      | succ j ihj =>
        intro hjs
        have hj_le : j ≤ b := Nat.le_of_succ_le hjs
        have hstep : f (eps0 + (j : O)) < f (eps0 + ((j + 1 : ℕ) : O)) :=
          rf.mono _ (hmemF j hj_le) _ (hmemF (j + 1) hjs)
            (add_lt_add_right (Nat.cast_lt.mpr (Nat.lt_succ_self j)) eps0)
        have hlt' : eps0 + (j : O) < f (eps0 + ((j + 1 : ℕ) : O)) := (ihj hj_le).trans_lt hstep
        have hsucc : eps0 + ((j + 1 : ℕ) : O) = Order.succ (eps0 + (j : O)) := by
          rw [Order.succ_eq_add_one]; push_cast; rw [add_assoc]
        have hle := Order.succ_le_of_lt hlt'
        rwa [← hsucc] at hle
    have hcontra := hge b le_rfl
    rw [hf_b] at hcontra
    exact not_lt_of_ge hcontra (add_lt_add_right (Nat.cast_lt.mpr hab) eps0)

/-- **Exact width-0 classification on `[ε₀, ε₀ + ω)`:**
for `ε₀ ≤ y < ε₀ + ω`, `Reach x y ↔ x = y ∨ x = ε₀`. -/
theorem E_zero_eps0_band_iff {x y : O} (hye : eps0 ≤ y) (hy : y < eps0 + ω) :
    Reach x y ↔ x = y ∨ x = eps0 := by
  obtain ⟨k, rfl⟩ := (lt_eps0_add_omega_iff hye).mp hy
  constructor
  · intro hR
    rcases (reach_le hR).eq_or_lt with rfl | hlt
    · exact Or.inl rfl
    · right
      have hxe : eps0 ≤ x := cut_le_left_top_of_pinnedDownIn pinnedDownIn_eps0 hR hye
      obtain ⟨j, rfl⟩ := (lt_eps0_add_omega_iff hxe).mp (hlt.trans hy)
      cases j with
      | zero => simp
      | succ j =>
        have hcov : eps0 + (j : O) ⋖ eps0 + ((j + 1 : ℕ) : O) := by
          have : eps0 + ((j + 1 : ℕ) : O) = eps0 + (j : O) + 1 := by push_cast; rw [add_assoc]
          rw [this]; exact ordinal_covBy_add_one _
        exact (not_proper_reach_of_covBy_left hcov hlt hR).elim
  · rintro (rfl | rfl)
    · exact reach_refl _
    · exact reach_eps0_add_nat k

/-- **Exact higher-width classification on `[ε₀, ε₀ + ω)`:**
for `ε₀ ≤ y (k + 1) < ε₀ + ω`, `E (k + 1) x y` holds iff `Shape (k + 1) x y`,
`∀ i ≤ k, x i = y i`, `ε₀ ≤ x (k + 1)`, and either `x (k + 1) = y (k + 1)` or `y k < ε₀`. -/
theorem E_succ_eps0_band_iff {k : ℕ} {x y : ℕ → O}
    (hye : eps0 ≤ y (k + 1)) (hy : y (k + 1) < eps0 + ω) :
    E (k + 1) x y ↔
      Shape (k + 1) x y ∧ (∀ i ≤ k, x i = y i) ∧ eps0 ≤ x (k + 1) ∧
        (x (k + 1) = y (k + 1) ∨ y k < eps0) := by
  constructor
  · intro hE
    have heq : ∀ i ≤ k, x i = y i := fun i hi =>
      E_eq_below_top_of_lt_eps0_add_omega hE hy (Nat.lt_succ_of_le hi)
    have hxe : eps0 ≤ x (k + 1) := cut_le_left_top_of_pinnedDownIn pinnedDownIn_eps0 hE hye
    refine ⟨hE.shape, heq, hxe, ?_⟩
    rcases (hE.shape.le (k + 1) le_rfl).eq_or_lt with htop | htop
    · exact Or.inl htop
    · right
      by_contra! hyk_ge
      have hxk_eq : x k = y k := heq k le_rfl
      have hyk_lt : y k < x (k + 1) := hxk_eq ▸ hE.shape.left k (k + 1) (Nat.lt_succ_self k) le_rfl
      obtain ⟨a, ha⟩ := (lt_eps0_add_omega_iff hyk_ge).mp (hyk_lt.trans (htop.trans hy))
      obtain ⟨b, hb⟩ := (lt_eps0_add_omega_iff (hyk_ge.trans hyk_lt.le)).mp (htop.trans hy)
      have hab : a < b := by
        rw [ha, hb] at hyk_lt
        exact Nat.cast_lt.mp ((add_lt_add_iff_left eps0).mp hyk_lt)
      let F : Finset O := (Finset.range (b + 1)).image (fun j : ℕ => eps0 + (j : O))
      have hmemF : ∀ j ≤ b, eps0 + (j : O) ∈ F := fun j hj =>
        Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
      have hlowF : ∀ p ∈ F, p < y (k + 1) := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
        have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact (add_le_add_right (Nat.cast_le.mpr hjb) eps0).trans_lt (hb ▸ htop)
      obtain ⟨f, rf⟩ := hE.respond F hlowF
      have hf_a : f (eps0 + (a : O)) = eps0 + (a : O) := by
        have hpin := rf.pin k (Nat.le_succ k) (ha ▸ hmemF a hab.le)
        rw [hxk_eq, ha] at hpin
        exact hpin
      have hge : ∀ t ≤ b - a, eps0 + ((a + t : ℕ) : O) ≤ f (eps0 + ((a + t : ℕ) : O)) := by
        intro t
        induction t with
        | zero => intro _; simpa using hf_a.ge
        | succ t iht =>
          intro hts
          have ht_le : t ≤ b - a := Nat.le_of_succ_le hts
          have hstep : f (eps0 + ((a + t : ℕ) : O)) < f (eps0 + ((a + (t + 1) : ℕ) : O)) :=
            rf.mono _ (hmemF (a + t) (by omega)) _ (hmemF (a + (t + 1)) (by omega))
              (add_lt_add_right (Nat.cast_lt.mpr (by omega)) eps0)
          have hlt' : eps0 + ((a + t : ℕ) : O) < f (eps0 + ((a + (t + 1) : ℕ) : O)) :=
            (iht ht_le).trans_lt hstep
          have hsucc : eps0 + ((a + (t + 1) : ℕ) : O) = Order.succ (eps0 + ((a + t : ℕ) : O)) := by
            rw [Order.succ_eq_add_one]; push_cast; rw [add_assoc, add_assoc]
          have hle := Order.succ_le_of_lt hlt'
          rwa [← hsucc] at hle
      have hcontra := hge (b - a) le_rfl
      have hba : a + (b - a) = b := Nat.add_sub_of_le hab.le
      rw [hba] at hcontra
      exact not_lt_of_ge hcontra (hb ▸ rf.bound (eps0 + (b : O)) (hmemF b le_rfl))
  · rintro ⟨hsh, heq, hx_ge, htop | hyk⟩
    · exact (E.refl hsh.left).congr (fun _ _ => rfl) (fun i hi => by
        rcases hi.eq_or_lt with rfl | hlt
        · exact htop
        · exact heq i (Nat.lt_succ_iff.mp hlt))
    · obtain ⟨j, hj⟩ := (lt_eps0_add_omega_iff hye).mp hy
      exact E_of_reach_between hsh heq hyk hx_ge (hj ▸ reach_eps0_add_nat j)

/-- **Unconditional ZFC `E (k + 1)` witness at roof `ε₀ + ω`:**
for any strictly increasing prefix `< ε₀` and `ε₀ ≤ x (k + 1) ≤ ε₀ + ω`, `E (k + 1) x y` holds
at `y (k + 1) = ε₀ + ω`. -/
theorem E_succ_eps0_add_omega_of_lt_eps0 {k : ℕ} {x y : ℕ → O}
    (hsh : Shape (k + 1) x y) (heq : ∀ i ≤ k, x i = y i)
    (hyk : y k < eps0) (hx_ge : eps0 ≤ x (k + 1)) (hy_top : y (k + 1) = eps0 + ω) :
    E (k + 1) x y :=
  E_of_reach_between hsh heq hyk hx_ge (hy_top ▸ reach_eps0_add_omega)

end AboveEps0

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1Checks

private def nOmega : ONote := ONote.oadd (ONote.oadd 0 1 0) 1 0
private def nOmegaSq : ONote := ONote.oadd (ONote.oadd 0 2 0) 1 0
private def nOmegaPowOmega : ONote := ONote.oadd nOmega 1 0
private def nTower3 : ONote := ONote.oadd nOmegaPowOmega 1 0

theorem r1calc_eps0_band_checks :
    R1Calculator.endpoint nOmegaSq = ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 2 0) ∧
    R1Calculator.intervalCheck ⟨nOmegaSq, by decide⟩
      ⟨ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 2 0), by decide⟩ = true ∧
    R1Calculator.intervalCheck ⟨ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 1 0), by decide⟩
      ⟨ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 2 0), by decide⟩ = false ∧
    R1Calculator.endpoint nOmegaPowOmega = ONote.oadd nOmega 1 (ONote.oadd (ONote.oadd 0 1 0) 1 (ONote.oadd 0 1 0)) ∧
    R1Calculator.intervalCheck ⟨nOmegaPowOmega, by decide⟩
      ⟨ONote.oadd nOmega 1 (ONote.oadd 0 5 0), by decide⟩ = true ∧
    R1Calculator.intervalCheck ⟨nTower3, by decide⟩
      ⟨ONote.oadd nOmegaPowOmega 1 (ONote.oadd 0 10 0), by decide⟩ = true := by
  decide

end R1Checks

end LogicUnity.CrossRepo.JointPinsEps0StageOneClosure

#print axioms LogicUnity.CrossRepo.JointPinsEps0StageOneClosure.pinnedDownIn_eps0
#print axioms LogicUnity.CrossRepo.JointPinsEps0StageOneClosure.E_lower_below_eps0
#print axioms LogicUnity.CrossRepo.JointPinsEps0StageOneClosure.cutLowerData_eps0
#print axioms LogicUnity.CrossRepo.JointPinsEps0StageOneClosure.E_lower_prefix_lt_eps0
#print axioms LogicUnity.CrossRepo.JointPinsEps0StageOneClosure.ordinal_eq_of_le_eps0
#print axioms LogicUnity.CrossRepo.JointPinsEps0StageOneClosure.ordinal_eq_of_x_lt_eps0
#print axioms LogicUnity.CrossRepo.JointPinsEps0StageOneClosure.leastTopParam_lt_stageOne_of_lt_eps0
#print axioms LogicUnity.CrossRepo.JointPinsEps0StageOneClosure.stepCore_eq_stageOne_of_le_eps0
#print axioms LogicUnity.CrossRepo.JointPinsEps0StageOneClosure.stepCore_eps0_eq_stageOne
#print axioms LogicUnity.CrossRepo.JointPinsEps0StageOneClosure.stageOne_Er_of_lt_eps0
#print axioms LogicUnity.CrossRepo.JointPinsEps0StageOneClosure.stageOne_E1_coreLimit_of_lt_eps0
#print axioms LogicUnity.CrossRepo.JointPinsEps0StageOneClosure.stageOne_lt_coreLimit_exists_eps0_le_param
#print axioms LogicUnity.CrossRepo.JointPinsEps0StageOneClosure.pureR1_omegaTower_add_nat
#print axioms LogicUnity.CrossRepo.JointPinsEps0StageOneClosure.reach_eps0_add_nat
#print axioms LogicUnity.CrossRepo.JointPinsEps0StageOneClosure.reach_eps0_succ
#print axioms LogicUnity.CrossRepo.JointPinsEps0StageOneClosure.reach_eps0_add_omega
#print axioms LogicUnity.CrossRepo.JointPinsEps0StageOneClosure.E_eq_below_top_of_lt_eps0_add_omega
#print axioms LogicUnity.CrossRepo.JointPinsEps0StageOneClosure.E_zero_eps0_band_iff
#print axioms LogicUnity.CrossRepo.JointPinsEps0StageOneClosure.E_succ_eps0_band_iff
#print axioms LogicUnity.CrossRepo.JointPinsEps0StageOneClosure.E_succ_eps0_add_omega_of_lt_eps0
#print axioms LogicUnity.CrossRepo.JointPinsEps0StageOneClosure.r1calc_eps0_band_checks
