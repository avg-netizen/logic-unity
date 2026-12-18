import LogicUnity.CrossRepo.JointPinsStageOne
import LogicUnity.CrossRepo.JointPinsCoreHardWalls
import R1Calculator

/-!
# JOINTPINS: General Cut-Prefix Lowering and Unconditional `< ω²` Stage-1 Parameter Closure

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `E`-side):
"Does the closure stop at stage one (`S_E = C_E`)?"

All theorems are unconditional in ZFC (no normal measure, no large-cardinal hypothesis,
no `PLAll`).

## Main results

1. **General cut-prefix lowering engine (`CutLowerData B`, Section 1):**
   In any well-order `[LinearOrder Ω] [WellFoundedLT Ω]`, if a cut `B : Ω` satisfies:
   - `pinnedDownIn : ∀ a < B, PinnedBelowIn B a` (every `a < B` is pinned from below by an
     unparameterized finite positive `E`-demand with witness top `< B`),
   - `eqBelowTop` (no interior coordinate moves when the roof is `< B`), and
   - `lowerBelow` (fixed-prefix lowering for prefixes `< B` when the roof is `< B`),
   then **without any roof bound**:
   - `cut_le_left_top_of_pinnedDownIn`: `E n x y → B ≤ y n → B ≤ x n` (in particular `B` is
     `Reach`-closed);
   - `eq_of_lt_cut` and `eq_of_le_cut_of_limit`: no `E n`-row moves any interior coordinate `< B`
     (or `≤ B` when `B` is a limit);
   - `E_lower_prefix_of_cut`: fixed-prefix lowering holds for **all** roofs `y n` (not only `< B`);
   - `leastTopParam_lt_stageOne_of_cut`: in any `OmegaRegular Ω`, every realizable
     `ParamDemand B (k + 1)` has `LeastTopParam < S_E` (`(iterCore hreg 1).1`);
   - `stepCore_eq_stageOne_of_le_cut`: `(stepCore hreg a ha).1 = S_E` for every `a ≤ B`;
   - `stageOne_Er_of_cut` & `stageOne_E1_coreLimit_of_cut`: `E r (q₀, …, q_{r-1}, S_E) (q₀, …, q_{r-1}, b)`
     for every strictly increasing `q₀ < … < q_{r-1} < B` and `b ≥ S_E`;
   - `stageOne_lt_coreLimit_exists_ge_of_cut`: `S_E < C_E → ∃ p, B ≤ p ∧ p < S_E ∧ ¬ E 1 (p, S_E) (p, C_E)`.

2. **Unconditional ZFC instantiation at `B = ω²` on `Ordinal.{0}` (Section 2):**
   - `omega_mul_succ_reach_succ`: `∀ n : ℕ, Reach (ω * (n + 1)) (ω * (n + 1) + 1)`;
   - `pinnedDownIn_omega_sq`: every `α < ω ^ 2` is `PinnedBelowIn (ω ^ 2)`;
   - `E_lt_omega_sq_iff`: exact classification of `E n x y` for `y n < ω ^ 2`;
   - `cutLowerData_omega_sq`: `CutLowerData ((ω : Ordinal.{0}) ^ (2 : Ordinal.{0}))`;
   - Concrete corollaries at `S_E`: `E_lower_prefix_lt_omega_sq`,
     `leastTopParam_lt_stageOne_of_lt_omega_sq`, `stepCore_omega_sq_eq_stageOne`,
     `stageOne_Er_of_lt_omega_sq`, `stageOne_E1_coreLimit_of_lt_omega_sq`,
     `stageOne_lt_coreLimit_exists_omega_sq_le_param`, and `ordinal_eq_of_le_omega_sq`.

3. **`R1Calculator` `< ε₀` corroboration (`by decide`, Section 3).**
-/

namespace LogicUnity.CrossRepo.JointPinsCutPrefixLowering

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsCoreHardWalls
  (core_of_reach_core fin_no_move reach_omega_succ reach_refl reach_trans reach_le)
open Ordinal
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

/-! ### Section 2: Unconditional ZFC Instantiation at `B = ω ^ 2` on `Ordinal.{0}` -/

section OmegaSqCut

private abbrev O := Ordinal.{0}

private lemma omega_sq_eq : (ω : O) ^ (2 : O) = ω * ω := by
  have h2 : (2 : O) = ((2 : ℕ) : O) := by norm_num
  rw [h2, Ordinal.opow_natCast, pow_two]

private lemma omega_mul_add_lt_mul_succ (n m : ℕ) :
    (ω : O) * (n : O) + (m : O) < ω * ((n + 1 : ℕ) : O) := by
  have h1 : (ω : O) * ((n + 1 : ℕ) : O) = ω * (n : O) + ω := by
    push_cast
    rw [mul_add, mul_one]
  rw [h1]
  exact add_lt_add_right (Ordinal.natCast_lt_omega0 m) _

private lemma omega_mul_lt_omega_sq (n : ℕ) :
    (ω : O) * (n : O) < ω ^ (2 : O) := by
  rw [omega_sq_eq]
  exact mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 n) Ordinal.omega0_pos

private lemma omega_mul_add_lt_omega_sq (n m : ℕ) :
    (ω : O) * (n : O) + (m : O) < ω ^ (2 : O) :=
  (omega_mul_add_lt_mul_succ n m).trans (omega_mul_lt_omega_sq (n + 1))

private lemma lt_omega_sq_iff {α : O} :
    α < (ω : O) ^ (2 : O) ↔ ∃ n m : ℕ, α = ω * (n : O) + (m : O) := by
  constructor
  · intro h
    rw [omega_sq_eq] at h
    have hq : α / ω < ω := (Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero).mp h
    have hr : α % ω < ω := Ordinal.mod_lt α Ordinal.omega0_ne_zero
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hq
    obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hr
    refine ⟨n, m, ?_⟩
    rw [← hn, ← hm, Ordinal.div_add_mod]
  · rintro ⟨n, m, rfl⟩
    exact omega_mul_add_lt_omega_sq n m

private lemma ordinal_add_one_le_of_lt {a b : O} (h : a < b) : a + 1 ≤ b := by
  rw [← Order.succ_eq_add_one]
  exact Order.succ_le_of_lt h

private lemma ordinal_le_of_lt_add_one {a b : O} (h : a < b + 1) : a ≤ b := by
  rw [← Order.succ_eq_add_one] at h
  exact Order.le_of_lt_succ h

private lemma ordinal_covBy_add_one (α : O) : α ⋖ α + 1 :=
  ⟨lt_add_one α, fun _ h1 h2 => not_le_of_gt h2 (ordinal_add_one_le_of_lt h1)⟩

private lemma add_one_lt_omega_mul_succ {n : ℕ} {β : O}
    (hβ : β < (ω : O) * ((n + 1 : ℕ) : O)) : β + 1 < ω * ((n + 1 : ℕ) : O) := by
  obtain ⟨q, r, rfl⟩ := lt_omega_sq_iff.mp (hβ.trans (omega_mul_lt_omega_sq (n + 1)))
  have hqn : q ≤ n := by
    by_contra! hgt
    have h1 : (ω : O) * ((n + 1 : ℕ) : O) ≤ ω * (q : O) :=
      mul_le_mul_right (Nat.cast_le.mpr hgt) ω
    exact not_le_of_gt hβ (h1.trans le_self_add)
  have h2 : (ω : O) * (q : O) + (r : O) + 1 = ω * (q : O) + ((r + 1 : ℕ) : O) := by
    rw [add_assoc]; push_cast; rfl
  rw [h2]
  exact (omega_mul_add_lt_mul_succ q (r + 1)).trans_le
    (mul_le_mul_right (Nat.cast_le.mpr (Nat.add_le_add_right hqn 1)) ω)

private lemma add_one_lt_omega_sq {β : O} (hβ : β < (ω : O) ^ (2 : O)) :
    β + 1 < ω ^ (2 : O) := by
  obtain ⟨q, r, rfl⟩ := lt_omega_sq_iff.mp hβ
  exact (add_one_lt_omega_mul_succ (omega_mul_add_lt_mul_succ q r)).trans
    (omega_mul_lt_omega_sq (q + 1))

private lemma not_proper_reach_of_covBy_left {a b c : O} (hca : c ⋖ a) (hab : a < b) :
    ¬ E 0 (fun _ => a) (fun _ => b) := by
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

private lemma not_proper_reach_zero {b : O} (hb : (0 : O) < b) :
    ¬ E 0 (fun _ => (0 : O)) (fun _ => b) := by
  intro hE
  obtain ⟨f, rf⟩ := hE.respond {0} (by simp [hb])
  exact not_lt_of_ge (bot_le : (0 : O) ≤ f 0) (rf.bound 0 (by simp))

private lemma omega_mul_succ_le_of_proper_reach {n : ℕ} {a b : O}
    (hab : a < b) (hE : E 0 (fun _ => a) (fun _ => b))
    (hgt : n = 0 ∨ (ω : O) * (n : O) < a) :
    (ω : O) * ((n + 1 : ℕ) : O) ≤ a := by
  by_contra! hlt
  obtain ⟨q, r, rfl⟩ := lt_omega_sq_iff.mp (hlt.trans (omega_mul_lt_omega_sq (n + 1)))
  rcases r with _ | r
  · simp only [Nat.cast_zero, add_zero] at hlt hgt hE hab
    rcases hgt with rfl | hgt
    · have hq0 : q = 0 := by
        by_contra hq
        have h1 : (ω : O) * ((0 + 1 : ℕ) : O) ≤ ω * (q : O) :=
          mul_le_mul_right (Nat.cast_le.mpr (Nat.pos_of_ne_zero hq)) ω
        exact not_le_of_gt hlt h1
      subst hq0
      simp only [Nat.cast_zero, mul_zero] at hab hE
      exact not_proper_reach_zero hab hE
    · have hqn : q ≤ n := by
        by_contra! hqgt
        have h1 : (ω : O) * ((n + 1 : ℕ) : O) ≤ ω * (q : O) :=
          mul_le_mul_right (Nat.cast_le.mpr hqgt) ω
        exact not_le_of_gt hlt h1
      have h1 : (ω : O) * (q : O) ≤ ω * (n : O) :=
        mul_le_mul_right (Nat.cast_le.mpr hqn) ω
      exact not_le_of_gt hgt h1
  · have hcov : (ω : O) * (q : O) + (r : O) ⋖ ω * (q : O) + ((r + 1 : ℕ) : O) := by
      have heq : (ω : O) * (q : O) + ((r + 1 : ℕ) : O) = (ω * (q : O) + (r : O)) + 1 := by
        rw [add_assoc]; push_cast; rfl
      rw [heq]
      exact ordinal_covBy_add_one _
    exact not_proper_reach_of_covBy_left hcov hab hE

private lemma strictMono_nat_le {k : ℕ} {v : Fin (k + 1) → O} (hv : StrictMono v) :
    ∀ i : Fin (k + 1), (i.1 : O) ≤ v i := by
  intro ⟨i, hi⟩
  induction i with
  | zero => exact bot_le
  | succ i ih =>
    have hlt : v ⟨i, Nat.lt_of_succ_lt hi⟩ < v ⟨i + 1, hi⟩ := hv (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    have h1 : (i : O) < v ⟨i + 1, hi⟩ := (ih (Nat.lt_of_succ_lt hi)).trans_lt hlt
    have h2 : ((i + 1 : ℕ) : O) = (i : O) + 1 := by push_cast; rfl
    rw [h2]
    exact ordinal_add_one_le_of_lt h1

private lemma strictMono_add_le {k : ℕ} {v : Fin (k + 1) → O} (hv : StrictMono v)
    {base : ℕ} {α : O} (hb : base < k + 1) (hbase : α ≤ v ⟨base, hb⟩) :
    ∀ t : ℕ, (ht : base + t < k + 1) → α + (t : O) ≤ v ⟨base + t, ht⟩ := by
  intro t
  induction t with
  | zero =>
    intro ht
    simpa using hbase
  | succ t ih =>
    intro ht
    have ht' : base + t < k + 1 := by omega
    have hlt : v ⟨base + t, ht'⟩ < v ⟨base + (t + 1), ht⟩ :=
      hv (Fin.mk_lt_mk.mpr (by omega))
    have h1 : α + (t : O) < v ⟨base + (t + 1), ht⟩ := (ih ht').trans_lt hlt
    have h2 : α + ((t + 1 : ℕ) : O) = (α + (t : O)) + 1 := by
      rw [add_assoc]; push_cast; rfl
    rw [h2]
    exact ordinal_add_one_le_of_lt h1

private lemma pin_fin_below {r : ℕ} {B : O} (hrB : (r : O) < B) :
    PinnedBelowIn B (r : O) := by
  refine ⟨r, ∅, Fin.last r, ?_, fun i => (i.1 : O), ?_, rfl, hrB⟩
  · refine ⟨⟨fun i => (i.1 : O),
      ⟨fun a b h => Nat.cast_lt.mpr h, fun _ h => False.elim (Finset.notMem_empty _ h)⟩, rfl⟩,
      fun v hv => strictMono_nat_le hv.1 (Fin.last r)⟩
  · exact ⟨fun a b h => Nat.cast_lt.mpr h, fun _ h => False.elim (Finset.notMem_empty _ h)⟩

/-- Construct an unparameterized finite positive `E`-demand pinning `ω * (j + 1) + r`
with witness top `ω * (j + 1) + r + 1`. -/
private lemma pin_omega_mul_succ_add {j r : ℕ} {B : O}
    (hreach : ∀ l ≤ j, E 0 (fun _ => (ω : O) * ((l + 1 : ℕ) : O))
      (fun _ => (ω : O) * ((l + 1 : ℕ) : O) + 1))
    (htop : (ω : O) * ((j + 1 : ℕ) : O) + (r : O) + 1 < B) :
    PinnedBelowIn B ((ω : O) * ((j + 1 : ℕ) : O) + (r : O)) := by
  let N : ℕ := 2 * j + 1 + r
  let v : Fin (N + 1) → O := fun i =>
    if i.1 < 2 * j then
      (ω : O) * (((i.1 / 2) + 1 : ℕ) : O) + ((i.1 % 2 : ℕ) : O)
    else
      (ω : O) * ((j + 1 : ℕ) : O) + ((i.1 - 2 * j : ℕ) : O)
  have hv_mono : StrictMono v := by
    intro a b hab
    dsimp only [v]
    split_ifs with ha hb hb
    · rcases lt_or_eq_of_le (Nat.div_le_div_right (le_of_lt hab) (c := 2)) with hdiv | hdiv
      · have h1 := omega_mul_add_lt_mul_succ (a.1 / 2 + 1) (a.1 % 2)
        have h2 : (ω : O) * (((a.1 / 2 + 1) + 1 : ℕ) : O) ≤ ω * ((b.1 / 2 + 1 : ℕ) : O) :=
          mul_le_mul_right (Nat.cast_le.mpr (by omega)) ω
        exact h1.trans_le (h2.trans le_self_add)
      · have hmod : a.1 % 2 < b.1 % 2 := by omega
        rw [hdiv]
        exact add_lt_add_right (Nat.cast_lt (α := O) |>.mpr hmod) _
    · have h1 := omega_mul_add_lt_mul_succ (a.1 / 2 + 1) (a.1 % 2)
      have h2 : (ω : O) * (((a.1 / 2 + 1) + 1 : ℕ) : O) ≤ ω * ((j + 1 : ℕ) : O) :=
        mul_le_mul_right (Nat.cast_le.mpr (by omega)) ω
      exact h1.trans_le (h2.trans le_self_add)
    · omega
    · exact add_lt_add_right (Nat.cast_lt (α := O) |>.mpr (by omega)) _
  let req (l : Fin (j + 1)) : RowReq (N + 1) :=
    ⟨⟨0, Nat.succ_pos N⟩,
     (fun _ => ⟨2 * l.1, by omega⟩, fun _ => ⟨2 * l.1 + 1, by omega⟩)⟩
  let D : PosDemand (N + 1) := Finset.univ.image req
  have hv_even : ∀ (l : Fin (j + 1)) (hlN : 2 * l.1 < N + 1),
      v ⟨2 * l.1, hlN⟩ = (ω : O) * ((l.1 + 1 : ℕ) : O) := by
    intro l hlN
    dsimp only [v]
    split_ifs with h
    · have h1 : (2 * l.1) / 2 = l.1 := by omega
      have h2 : (2 * l.1) % 2 = 0 := by omega
      rw [h1, h2]
      simp
    · have hlj : l.1 = j := by omega
      have hsub : 2 * l.1 - 2 * j = 0 := by omega
      rw [hsub, hlj]
      simp
  have hv_odd : ∀ (l : Fin (j + 1)) (hlN : 2 * l.1 + 1 < N + 1),
      v ⟨2 * l.1 + 1, hlN⟩ = (ω : O) * ((l.1 + 1 : ℕ) : O) + 1 := by
    intro l hlN
    dsimp only [v]
    split_ifs with h
    · have h1 : (2 * l.1 + 1) / 2 = l.1 := by omega
      have h2 : (2 * l.1 + 1) % 2 = 1 := by omega
      rw [h1, h2]
      simp
    · have hlj : l.1 = j := by omega
      have hsub : 2 * l.1 + 1 - 2 * j = 1 := by omega
      rw [hsub, hlj]
      simp
  have hv_real : Realizes D v := by
    refine ⟨hv_mono, fun row hrow => ?_⟩
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hrow
    refine (hreach l.1 (Nat.le_of_lt_succ l.2)).congr (fun i hi => ?_) (fun i hi => ?_)
    · obtain rfl : i = 0 := by omega
      simp [req, padIdx, hv_even l _]
    · obtain rfl : i = 0 := by omega
      simp [req, padIdx, hv_odd l _]
  have hlower : ∀ u, Realizes D u →
      ∀ l : ℕ, (hl : l ≤ j) → (ω : O) * ((l + 1 : ℕ) : O) ≤ u ⟨2 * l, by omega⟩ := by
    intro u hu l
    induction l with
    | zero =>
      intro hl
      have hrow : req ⟨0, Nat.succ_pos j⟩ ∈ D := Finset.mem_image.mpr ⟨⟨0, Nat.succ_pos j⟩, Finset.mem_univ _, rfl⟩
      have hE0 : E 0 (fun _ => u ⟨0, by omega⟩) (fun _ => u ⟨1, by omega⟩) := by
        refine (hu.2 _ hrow).congr (fun i hi => ?_) (fun i hi => ?_)
        · dsimp only [req] at hi
          obtain rfl : i = 0 := by omega
          simp [req, padIdx]
        · dsimp only [req] at hi
          obtain rfl : i = 0 := by omega
          simp [req, padIdx]
      have hlt : u ⟨0, by omega⟩ < u ⟨1, by omega⟩ := hu.1 (Fin.mk_lt_mk.mpr (by omega))
      exact omega_mul_succ_le_of_proper_reach hlt hE0 (Or.inl rfl)
    | succ l ih =>
      intro hl
      have hprev := ih (Nat.le_of_succ_le hl)
      have hgt : (ω : O) * ((l + 1 : ℕ) : O) < u ⟨2 * (l + 1), by omega⟩ :=
        hprev.trans_lt (hu.1 (Fin.mk_lt_mk.mpr (by omega)))
      have hrow : req ⟨l + 1, Nat.lt_succ_of_le hl⟩ ∈ D :=
        Finset.mem_image.mpr ⟨⟨l + 1, Nat.lt_succ_of_le hl⟩, Finset.mem_univ _, rfl⟩
      have hE0 : E 0 (fun _ => u ⟨2 * (l + 1), by omega⟩) (fun _ => u ⟨2 * (l + 1) + 1, by omega⟩) := by
        refine (hu.2 _ hrow).congr (fun i hi => ?_) (fun i hi => ?_)
        · dsimp only [req] at hi
          obtain rfl : i = 0 := by omega
          simp [req, padIdx]
        · dsimp only [req] at hi
          obtain rfl : i = 0 := by omega
          simp [req, padIdx]
      have hlt : u ⟨2 * (l + 1), by omega⟩ < u ⟨2 * (l + 1) + 1, by omega⟩ :=
        hu.1 (Fin.mk_lt_mk.mpr (by omega))
      exact omega_mul_succ_le_of_proper_reach hlt hE0 (Or.inr hgt)
  let idx : Fin (N + 1) := ⟨2 * j + r, by omega⟩
  have hv_idx : v idx = (ω : O) * ((j + 1 : ℕ) : O) + (r : O) := by
    dsimp only [v, idx]
    rw [if_neg (by omega)]
    have hsub : 2 * j + r - 2 * j = r := by omega
    rw [hsub]
  have hv_last : v (Fin.last N) < B := by
    dsimp only [v, Fin.last, N]
    rw [if_neg (by omega)]
    have hsub : 2 * j + 1 + r - 2 * j = r + 1 := by omega
    rw [hsub]
    have hcast : ((r + 1 : ℕ) : O) = (r : O) + 1 := by push_cast; rfl
    rw [hcast, ← add_assoc]
    exact htop
  refine ⟨N, D, idx, ?_, v, hv_real, hv_idx, hv_last⟩
  refine ⟨⟨v, hv_real, hv_idx⟩, fun u hu => ?_⟩
  have hbase := hlower u hu j le_rfl
  exact strictMono_add_le hu.1 (by omega) hbase r (by omega)

/-- Any positive limit cut `B : Ordinal.{0}` with `PinnedDownIn B` satisfies `Reach B (B + 1)`. -/
private lemma reach_of_pinnedDownIn_limit {B : O} (hBpos : (0 : O) < B)
    (hBlim : ∀ α < B, α + 1 < B) (hP : PinnedDownIn B) :
    E 0 (fun _ => B) (fun _ => B + 1) := by
  refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => (lt_add_one B).le⟩, fun F low => ?_⟩
  classical
  let Flt := F.filter (· < B)
  let δ : O := if hne : Flt.Nonempty then Flt.max' hne + 1 else 0
  have hδB : δ < B := by
    dsimp only [δ]
    split_ifs with hne
    · exact hBlim _ (Finset.mem_filter.mp (Flt.max'_mem hne)).2
    · exact hBpos
  have hlt_δ : ∀ a ∈ F, a < B → a < δ := by
    intro a ha haB
    have haFlt : a ∈ Flt := Finset.mem_filter.mpr ⟨ha, haB⟩
    have hne : Flt.Nonempty := ⟨a, haFlt⟩
    dsimp only [δ]
    rw [dif_pos hne]
    exact (Flt.le_max' a haFlt).trans_lt (lt_add_one _)
  let f : O → O := fun a => if a < B then a else δ
  have hF_le : ∀ a ∈ F, a ≤ B := fun a ha => ordinal_le_of_lt_add_one (low a ha)
  have hf_mono : ∀ a ∈ F, ∀ b ∈ F, a < b → f a < f b := by
    intro a ha b hb hab
    have haB : a < B := hab.trans_le (hF_le b hb)
    dsimp only [f]
    rw [if_pos haB]
    split_ifs with hbB
    · exact hab
    · exact hlt_δ a ha haB
  refine ⟨f, hf_mono, ?_, ?_, ?_, ?_⟩
  · intro a ha haB
    simp [f, if_pos haB]
  · intro i hi hyF
    obtain rfl : i = 0 := by omega
    exact absurd (low _ hyF) (lt_irrefl _)
  · intro a ha
    dsimp only [f]
    split_ifs with haB
    · exact haB
    · exact hδB
  · intro m u v hEuv inF
    rcases lt_or_ge (v m) B with hvmB | hBvm
    · refine hEuv.congr (fun i hi => ?_) (fun i hi => ?_)
      · have huiB : u i < B := by
          rcases hi.eq_or_lt with rfl | hilt
          · exact (hEuv.shape.le _ le_rfl).trans_lt hvmB
          · exact ((hEuv.shape.le i hi).trans_lt (hEuv.shape.right i m hilt le_rfl)).trans hvmB
        simp [Function.comp_apply, f, if_pos huiB]
      · have hviB : v i < B := by
          rcases hi.eq_or_lt with rfl | hilt
          · exact hvmB
          · exact (hEuv.shape.right i m hilt le_rfl).trans hvmB
        simp [Function.comp_apply, f, if_pos hviB]
    · have hBum : B ≤ u m := cut_le_left_top_of_pinnedDownIn hP hEuv hBvm
      have hum_eq : u m = B := le_antisymm (hF_le (u m) (inF m le_rfl).1) hBum
      have hvm_eq : v m = B := le_antisymm (hF_le (v m) (inF m le_rfl).2) hBvm
      have huv_eq : ∀ i ≤ m, u i = v i := by
        intro i hi
        rcases hi.eq_or_lt with rfl | hilt
        · exact hum_eq.trans hvm_eq.symm
        · have hviB : v i < B := hvm_eq ▸ hEuv.shape.right i m hilt le_rfl
          exact eq_of_pinnedBelowIn hEuv hilt ((hP (v i) hviB).mono hBvm)
      have hfu_mono : ∀ i j, i < j → j ≤ m → (f ∘ u) i < (f ∘ u) j := by
        intro i j hij hjm
        exact hf_mono (u i) (inF i (hij.le.trans hjm)).1 (u j) (inF j hjm).1
          (hEuv.shape.left i j hij hjm)
      refine (E.refl hfu_mono).congr (fun _ _ => rfl) (fun i hi => ?_)
      simp [Function.comp_apply, huv_eq i hi]

private lemma omega_mul_succ_ind (n : ℕ) :
    (∀ l ≤ n, E 0 (fun _ => (ω : O) * ((l + 1 : ℕ) : O))
      (fun _ => (ω : O) * ((l + 1 : ℕ) : O) + 1)) ∧
    PinnedDownIn ((ω : O) * ((n + 1 : ℕ) : O)) := by
  induction n with
  | zero =>
    have hP0 : PinnedDownIn ((ω : O) * ((0 + 1 : ℕ) : O)) := by
      intro α hα
      have hα' : α < ω := by simpa using hα
      obtain ⟨r, rfl⟩ := Ordinal.lt_omega0.mp hα'
      exact pin_fin_below hα
    have hR0 : E 0 (fun _ => (ω : O) * ((0 + 1 : ℕ) : O))
        (fun _ => (ω : O) * ((0 + 1 : ℕ) : O) + 1) := by
      refine reach_of_pinnedDownIn_limit ?_ (fun _ h => add_one_lt_omega_mul_succ h) hP0
      simp [Ordinal.omega0_pos]
    refine ⟨fun l hl => ?_, hP0⟩
    obtain rfl : l = 0 := by omega
    exact hR0
  | succ n ih =>
    have hPn : PinnedDownIn ((ω : O) * ((n + 1 + 1 : ℕ) : O)) := by
      intro α hα
      obtain ⟨q, r, rfl⟩ := lt_omega_sq_iff.mp (hα.trans (omega_mul_lt_omega_sq (n + 2)))
      rcases q with _ | j
      · simp only [Nat.cast_zero, mul_zero, zero_add] at hα ⊢
        exact pin_fin_below hα
      · have hjle : j ≤ n := by
          by_contra! hjgt
          have h1 : (ω : O) * ((n + 1 + 1 : ℕ) : O) ≤ ω * ((j + 1 : ℕ) : O) :=
            mul_le_mul_right (Nat.cast_le.mpr (by omega)) ω
          exact not_le_of_gt hα (h1.trans le_self_add)
        exact pin_omega_mul_succ_add (fun l hl => ih.1 l (hl.trans hjle))
          (add_one_lt_omega_mul_succ hα)
    have hRn : E 0 (fun _ => (ω : O) * ((n + 1 + 1 : ℕ) : O))
        (fun _ => (ω : O) * ((n + 1 + 1 : ℕ) : O) + 1) := by
      refine reach_of_pinnedDownIn_limit ?_ (fun _ h => add_one_lt_omega_mul_succ h) hPn
      exact mul_pos Ordinal.omega0_pos (by simp)
    refine ⟨fun l hl => ?_, hPn⟩
    rcases Nat.eq_or_lt_of_le hl with rfl | hlt
    · exact hRn
    · exact ih.1 l (Nat.le_of_lt_succ hlt)

/-- Every positive finite multiple of `ω` reaches its successor in `JointPins.E` on `Ordinal.{0}`. -/
theorem omega_mul_succ_reach_succ (n : ℕ) :
    E 0 (fun _ => (ω : O) * ((n + 1 : ℕ) : O))
      (fun _ => (ω : O) * ((n + 1 : ℕ) : O) + 1) :=
  (omega_mul_succ_ind n).1 n le_rfl

/-- Every `α < ω ^ 2` is pinned from below by an unparameterized finite positive `E`-demand
with witness top strictly below any `β > α + 1`. -/
theorem pinnedBelowIn_of_add_one_lt {α β : O} (hα : α < (ω : O) ^ (2 : O))
    (hβ : α + 1 < β) : PinnedBelowIn β α := by
  obtain ⟨q, r, rfl⟩ := lt_omega_sq_iff.mp hα
  rcases q with _ | j
  · simp only [Nat.cast_zero, mul_zero, zero_add] at hβ ⊢
    exact pin_fin_below ((lt_add_one _).trans hβ)
  · exact pin_omega_mul_succ_add (fun l _ => omega_mul_succ_reach_succ l) hβ

/-- Every ordinal strictly below `ω ^ 2` is `PinnedBelowIn (ω ^ 2)`. -/
theorem pinnedDownIn_omega_sq : PinnedDownIn ((ω : O) ^ (2 : O)) :=
  fun _ hα => pinnedBelowIn_of_add_one_lt hα (add_one_lt_omega_sq hα)

/-- `ω ^ 2` also reaches `ω ^ 2 + 1` in `JointPins.E` on `Ordinal.{0}`. -/
theorem omega_sq_reach_succ :
    E 0 (fun _ => (ω : O) ^ (2 : O)) (fun _ => (ω : O) ^ (2 : O) + 1) := by
  refine reach_of_pinnedDownIn_limit ?_ (fun _ h => add_one_lt_omega_sq h) pinnedDownIn_omega_sq
  rw [omega_sq_eq]
  exact mul_pos Ordinal.omega0_pos Ordinal.omega0_pos

/-- No interior coordinate moves in any `E n x y` with roof `y n < ω ^ 2`. -/
theorem E_lt_omega_sq_eq_init {n : ℕ} {x y : ℕ → O} (hE : E n x y)
    (hyn : y n < (ω : O) ^ (2 : O)) {i : ℕ} (hi : i < n) : x i = y i := by
  refine le_antisymm (hE.shape.le i hi.le) ?_
  by_contra! hlt
  have hxi_sq : x i < (ω : O) ^ (2 : O) :=
    (hlt.trans (hE.shape.right i n hi le_rfl)).trans hyn
  have hadd : x i + 1 < y n :=
    (ordinal_add_one_le_of_lt hlt).trans_lt (hE.shape.right i n hi le_rfl)
  exact (lt_of_pinnedBelowIn hE hi hlt (pinnedBelowIn_of_add_one_lt hxi_sq hadd)).false

/-- Whenever `E n x y` and `y n < ω ^ 2`, either `x n = y n`, or `x n = ω * (j + 1)` and
`y n = ω * (j + 1) + 1` for some `j : ℕ`. -/
theorem E_lt_omega_sq_top_cases {n : ℕ} {x y : ℕ → O} (hE : E n x y)
    (hyn : y n < (ω : O) ^ (2 : O)) :
    x n = y n ∨ ∃ j : ℕ, x n = (ω : O) * ((j + 1 : ℕ) : O) ∧
      y n = (ω : O) * ((j + 1 : ℕ) : O) + 1 := by
  rcases (hE.shape.le n le_rfl).eq_or_lt with heq | hlt
  · exact Or.inl heq
  · have hxn_sq : x n < (ω : O) ^ (2 : O) := hlt.trans hyn
    have hyn_eq : y n = x n + 1 := by
      refine le_antisymm ?_ (ordinal_add_one_le_of_lt hlt)
      by_contra! hgt
      have hpin := pinnedBelowIn_of_add_one_lt hxn_sq hgt
      exact (lt_left_top_of_pinnedBelowIn hE hpin).false
    obtain ⟨q, r, hxn_form⟩ := lt_omega_sq_iff.mp hxn_sq
    rcases r with _ | r
    · simp only [Nat.cast_zero, add_zero] at hxn_form
      rcases q with _ | j
      · exfalso
        simp only [Nat.cast_zero, mul_zero] at hxn_form
        have hyn1 : y n = 1 := by rw [hyn_eq, hxn_form, zero_add]
        obtain ⟨f, rf⟩ := hE.respond {0} (by simp [hyn1])
        have hlt0 : f 0 < 0 := hxn_form ▸ rf.bound 0 (by simp)
        exact not_lt_of_ge (bot_le : (0 : O) ≤ f 0) hlt0
      · exact Or.inr ⟨j, hxn_form, by rw [hyn_eq, hxn_form]⟩
    · exfalso
      let c : O := (ω : O) * (q : O) + (r : O)
      have hxn_c : x n = c + 1 := by
        rw [hxn_form, add_assoc]; push_cast; rfl
      have hc_sq : c < (ω : O) ^ (2 : O) := omega_mul_add_lt_omega_sq q r
      have hc_add : c + 1 < y n := by rw [← hxn_c]; exact hlt
      obtain ⟨k, D, idx, hlc, v, hvR, hv_idx, hv_top⟩ := pinnedBelowIn_of_add_one_lt hc_sq hc_add
      classical
      let F : Finset O := (Finset.univ.image v) ∪ {x n}
      have hlow : ∀ a ∈ F, a < y n := by
        intro a ha
        simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton] at ha
        rcases ha with ⟨j, rfl⟩ | rfl
        · exact (hvR.1.monotone (Fin.le_last j)).trans_lt hv_top
        · exact hlt
      obtain ⟨f, rf⟩ := hE.respond F hlow
      have hfv : Realizes D (f ∘ v) := by
        refine ⟨fun a b hab => rf.mono _ (Finset.mem_union_left _ (Finset.mem_image_of_mem v (Finset.mem_univ a)))
          _ (Finset.mem_union_left _ (Finset.mem_image_of_mem v (Finset.mem_univ b))) (hvR.1 hab),
          fun row hrow => ?_⟩
        have hkeep := rf.keep row.1.1
          (padIdx v (v ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) row.1.isLt⟩) row.2.1)
          (padIdx v (v ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) row.1.isLt⟩) row.2.2)
          (hvR.2 row hrow)
          (fun l hl => by
            simp only [padIdx, dif_pos (Nat.lt_succ_of_le hl)]
            exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem v (Finset.mem_univ _)),
                   Finset.mem_union_left _ (Finset.mem_image_of_mem v (Finset.mem_univ _))⟩)
        refine hkeep.congr (fun l hl => ?_) (fun l hl => ?_)
        · simp only [padIdx, Function.comp_apply, dif_pos (Nat.lt_succ_of_le hl)]
        · simp only [padIdx, Function.comp_apply, dif_pos (Nat.lt_succ_of_le hl)]
      have hc_le : c ≤ f c := by
        simpa [Function.comp_apply, hv_idx] using hlc.2 (f ∘ v) hfv
      have hc_mem : c ∈ F := Finset.mem_union_left _ (hv_idx ▸ Finset.mem_image_of_mem v (Finset.mem_univ idx))
      have hxn_mem : x n ∈ F := Finset.mem_union_right _ (Finset.mem_singleton_self _)
      have hlt1 : c < f (x n) := hc_le.trans_lt (rf.mono c hc_mem (x n) hxn_mem (hxn_c ▸ lt_add_one c))
      have hlt2 : f (x n) < c + 1 := hxn_c ▸ rf.bound (x n) hxn_mem
      exact (ordinal_covBy_add_one c).2 hlt1 hlt2

/-- Building an `E n` row with identical initial coordinates `< n` from a top `Reach` step
via `E.param`. -/
private lemma E_of_eq_init_reach {n : ℕ} {x y : ℕ → O}
    (hx : ∀ i j, i < j → j ≤ n → x i < x j)
    (heq : ∀ i < n, x i = y i)
    (hreach : E 0 (fun _ => x n) (fun _ => y n)) : E n x y := by
  induction n generalizing x y with
  | zero =>
    refine hreach.congr (fun i hi => ?_) (fun i hi => ?_)
    · obtain rfl : i = 0 := by omega
      rfl
    · obtain rfl : i = 0 := by omega
      rfl
  | succ n ih =>
    have htail : E n (fun i => x (i + 1)) (fun i => y (i + 1)) :=
      ih (fun i j hij hjn => hx (i + 1) (j + 1) (Nat.add_lt_add_right hij 1) (Nat.add_le_add_right hjn 1))
         (fun i hi => heq (i + 1) (Nat.add_lt_add_right hi 1))
         hreach
    have h0 : x 0 < x 1 := hx 0 1 (by omega) (by omega)
    refine (htail.param h0).congr (fun i hi => ?_) (fun i hi => ?_)
    · cases i with
      | zero => rfl
      | succ i => rfl
    · cases i with
      | zero => exact heq 0 (Nat.succ_pos n)
      | succ i => rfl

/-- Exact characterization of `JointPins.E n x y` on `Ordinal.{0}` whenever the roof `y n < ω ^ 2`. -/
theorem E_lt_omega_sq_iff {n : ℕ} {x y : ℕ → O} (hyn : y n < (ω : O) ^ (2 : O)) :
    E n x y ↔
      Shape n x y ∧ (∀ i < n, x i = y i) ∧
        (x n = y n ∨ ∃ j : ℕ, x n = (ω : O) * ((j + 1 : ℕ) : O) ∧
          y n = (ω : O) * ((j + 1 : ℕ) : O) + 1) := by
  constructor
  · intro hE
    exact ⟨hE.shape, fun _ hi => E_lt_omega_sq_eq_init hE hyn hi, E_lt_omega_sq_top_cases hE hyn⟩
  · rintro ⟨hS, heq, htop⟩
    rcases htop with hxy | ⟨j, hxj, hyj⟩
    · refine (E.refl hS.left).congr (fun _ _ => rfl) (fun i hi => ?_)
      rcases hi.eq_or_lt with rfl | hlt
      · exact hxy
      · exact heq i hlt
    · refine E_of_eq_init_reach hS.left heq ?_
      rw [hxj, hyj]
      exact omega_mul_succ_reach_succ j

/-- `CutLowerData (ω ^ 2)` holds unconditionally in ZFC on `Ordinal.{0}`. -/
theorem cutLowerData_omega_sq : CutLowerData ((ω : O) ^ (2 : O)) where
  pinnedDownIn := pinnedDownIn_omega_sq
  eqBelowTop := fun _ _ _ hE hyn _ hi => E_lt_omega_sq_eq_init hE hyn hi
  lowerBelow := by
    intro n x y hE hyn r hrn hxy q hqmono _ hqle
    have hx_mono : ∀ i j, i < j → j ≤ n → replacePrefix x r q i < replacePrefix x r q j := by
      intro i j hij hjn
      dsimp only [replacePrefix]
      split_ifs with hi hj hj
      · exact hqmono i j hij hj
      · exact (hqle i hi).trans_lt (hE.shape.left i j hij hjn)
      · omega
      · exact hE.shape.left i j hij hjn
    have hinit : ∀ i < n, replacePrefix x r q i = replacePrefix y r q i := by
      intro i hi
      dsimp only [replacePrefix]
      split_ifs with hir
      · rfl
      · exact E_lt_omega_sq_eq_init hE hyn hi
    rcases E_lt_omega_sq_top_cases hE hyn with htop | ⟨j, hxj, hyj⟩
    · refine (E.refl hx_mono).congr (fun _ _ => rfl) (fun i hi => ?_)
      rcases hi.eq_or_lt with rfl | hlt
      · dsimp only [replacePrefix]
        split_ifs with hnr
        · omega
        · exact htop
      · exact hinit i hlt
    · refine E_of_eq_init_reach hx_mono hinit ?_
      have hnr : ¬ n < r := not_lt.mpr hrn
      simp only [replacePrefix, if_neg hnr, hxj, hyj]
      exact omega_mul_succ_reach_succ j

/-! ### Concrete `< ω ^ 2` Stage-1 Corollaries on `Ordinal.{0}` -/

/-- Full-roof prefix lowering on `Ordinal.{0}` for prefixes strictly below `ω ^ 2`. -/
theorem E_lower_prefix_lt_omega_sq {n : ℕ} {x y : ℕ → O} (hE : E n x y)
    (r : ℕ) (hrn : r ≤ n) (hxy : ∀ i < r, x i = y i)
    (q : ℕ → O) (hqmono : ∀ i j, i < j → j < r → q i < q j)
    (hqsq : ∀ i < r, q i < (ω : O) ^ (2 : O))
    (hqle : ∀ i < r, q i ≤ x i) :
    E n (replacePrefix x r q) (replacePrefix y r q) :=
  E_lower_prefix_of_cut cutLowerData_omega_sq (y n) n x y rfl hE r hrn hxy q hqmono hqsq hqle

/-- All-roof interior no-move through `≤ ω ^ 2` on `Ordinal.{0}`:
for any `E n x y` (with arbitrary roof `y n : Ordinal.{0}`) and any `i < n`,
if `y i ≤ ω ^ 2` then `x i = y i`. -/
theorem ordinal_eq_of_le_omega_sq {n : ℕ} {x y : ℕ → O} (hE : E n x y)
    {i : ℕ} (hi : i < n) (hyi : y i ≤ (ω : O) ^ (2 : O)) : x i = y i :=
  eq_of_le_cut_of_limit cutLowerData_omega_sq
    (fun a h => ⟨a + 1, lt_add_one a, add_one_lt_omega_sq h⟩) hE hi hyi

/-- Every realizable `ParamDemand (ω ^ 2) (k + 1)` on `Ordinal.{0}` has its least realizing top
strictly below stage one `S_E = (iterCore ordinal_omegaRegular 1).1`. -/
theorem leastTopParam_lt_stageOne_of_lt_omega_sq {k : ℕ}
    (q : ParamDemand ((ω : O) ^ (2 : O)) (k + 1)) {t : O} (ht : LeastTopParam q t) :
    t < (iterCore ordinal_omegaRegular 1).1 :=
  leastTopParam_lt_stageOne_of_cut ordinal_omegaRegular cutLowerData_omega_sq q ht

/-- For every `a ≤ ω ^ 2` on `Ordinal.{0}`, `stepCore` at `a` equals stage one `S_E`. -/
theorem stepCore_eq_stageOne_of_le_omega_sq {a : O} (ha : (Set.Iio a).Countable)
    (ha_le : a ≤ (ω : O) ^ (2 : O)) :
    (stepCore ordinal_omegaRegular a ha).1 = (iterCore ordinal_omegaRegular 1).1 :=
  stepCore_eq_stageOne_of_le_cut ordinal_omegaRegular cutLowerData_omega_sq ha ha_le

/-- `stepCore` at `ω ^ 2` equals stage one `S_E` on `Ordinal.{0}`. -/
theorem stepCore_omega_sq_eq_stageOne
    (hcnt : (Set.Iio ((ω : O) ^ (2 : O))).Countable) :
    (stepCore ordinal_omegaRegular ((ω : O) ^ (2 : O)) hcnt).1 =
      (iterCore ordinal_omegaRegular 1).1 :=
  stepCore_eq_stageOne_of_le_omega_sq hcnt le_rfl

/-- For every `r ≥ 1`, every strictly increasing `q 0 < … < q (r - 1) < ω ^ 2`, and every
`b ≥ S_E` on `Ordinal.{0}`, `E r (q 0, …, q (r - 1), S_E) (q 0, …, q (r - 1), b)`. -/
theorem stageOne_Er_of_lt_omega_sq {r : ℕ} (hr : 0 < r)
    (q : ℕ → O) (hqmono : ∀ i j, i < j → j < r → q i < q j)
    (hqsq : ∀ i < r, q i < (ω : O) ^ (2 : O))
    {b : O} (hb : (iterCore ordinal_omegaRegular 1).1 ≤ b) :
    E r (replacePrefix (fun _ => (iterCore ordinal_omegaRegular 1).1) r q)
        (replacePrefix (fun _ => b) r q) :=
  stageOne_Er_of_cut ordinal_omegaRegular cutLowerData_omega_sq hr q hqmono hqsq hb

/-- For every `q < ω ^ 2` on `Ordinal.{0}`, `E 1 (q, S_E) (q, C_E)`. -/
theorem stageOne_E1_coreLimit_of_lt_omega_sq {q : O} (hq : q < (ω : O) ^ (2 : O)) :
    E 1 (cons q (fun _ => (iterCore ordinal_omegaRegular 1).1))
        (cons q (fun _ => coreLimit ordinal_omegaRegular)) :=
  stageOne_E1_coreLimit_of_cut ordinal_omegaRegular cutLowerData_omega_sq hq

/-- If `S_E < C_E` on `Ordinal.{0}`, then any separating parameter `p < S_E` for
`¬ E 1 (p, S_E) (p, C_E)` must satisfy `ω ^ 2 ≤ p < S_E`. -/
theorem stageOne_lt_coreLimit_exists_omega_sq_le_param
    (hlt : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular) :
    ∃ p : O, (ω : O) ^ (2 : O) ≤ p ∧ p < (iterCore ordinal_omegaRegular 1).1 ∧
      ¬ E 1 (cons p (fun _ => (iterCore ordinal_omegaRegular 1).1))
            (cons p (fun _ => coreLimit ordinal_omegaRegular)) :=
  stageOne_lt_coreLimit_exists_ge_of_cut ordinal_omegaRegular cutLowerData_omega_sq hlt

end OmegaSqCut

/-! ### Section 3: `R1Calculator` Corroboration Below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

private def oOne : ONote := .oadd .zero 1 .zero
private def oTwo : ONote := .oadd .zero 2 .zero
private def oThree : ONote := .oadd .zero 3 .zero
private def oOmega : ONote := .oadd oOne 1 .zero
private def oOmega2 : ONote := .oadd oOne 2 .zero
private def oOmega3 : ONote := .oadd oOne 3 .zero
private def oOmegaSq : ONote := .oadd oTwo 1 .zero

/-- `R1Calculator` checks below `ε₀` corroborating both the `< ω ^ 2` movement law and the exact
sharpness boundary at `ω ^ 2`:
- `lh(ω) = ω + 1`, `lh(ω * 2) = ω * 2 + 1`, `lh(ω * 3) = ω * 3 + 1`;
- successor ordinals `ω + 1`, `ω * 2 + 1`, `ω ^ 2 + 1` have trivial endpoints;
- at `ω ^ 2`, the endpoint jumps to `lh(ω ^ 2) = ω ^ 2 + 2` (`ω ^ 2 ≤₁ ω ^ 2 + 1`,
  `ω ^ 2 ≤₁ ω ^ 2 + 2`, `¬ (ω ^ 2 ≤₁ ω ^ 2 + 3)`), showing that the `< ω ^ 2` classification
  `x n = ω * (j + 1) ∧ y n = ω * (j + 1) + 1` is sharp at `ω ^ 2`. -/
theorem r1Calculator_omega_sq_checks :
    endpoint oOmega = .oadd oOne 1 oOne ∧
    endpoint oOmega2 = .oadd oOne 2 oOne ∧
    endpoint oOmega3 = .oadd oOne 3 oOne ∧
    endpoint (.oadd oOne 1 oOne) = .oadd oOne 1 oOne ∧
    endpoint (.oadd oOne 2 oOne) = .oadd oOne 2 oOne ∧
    endpoint oOmegaSq = .oadd oTwo 1 oTwo ∧
    endpoint (.oadd oTwo 1 oOne) = .oadd oTwo 1 oOne ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨.oadd oOne 1 oOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨.oadd oOne 1 oTwo, by decide⟩ = false ∧
    intervalCheck ⟨oOmega2, by decide⟩ ⟨.oadd oOne 2 oOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmega2, by decide⟩ ⟨.oadd oOne 2 oTwo, by decide⟩ = false ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨.oadd oTwo 1 oOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨.oadd oTwo 1 oTwo, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨.oadd oTwo 1 oThree, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.JointPinsCutPrefixLowering

#print axioms LogicUnity.CrossRepo.JointPinsCutPrefixLowering.cut_le_left_top_of_pinnedDownIn
#print axioms LogicUnity.CrossRepo.JointPinsCutPrefixLowering.E_lower_prefix_of_cut
#print axioms LogicUnity.CrossRepo.JointPinsCutPrefixLowering.eq_of_le_cut_of_limit
#print axioms LogicUnity.CrossRepo.JointPinsCutPrefixLowering.leastTopParam_lt_stageOne_of_cut
#print axioms LogicUnity.CrossRepo.JointPinsCutPrefixLowering.stepCore_eq_stageOne_of_le_cut
#print axioms LogicUnity.CrossRepo.JointPinsCutPrefixLowering.stageOne_Er_of_cut
#print axioms LogicUnity.CrossRepo.JointPinsCutPrefixLowering.stageOne_lt_coreLimit_exists_ge_of_cut
#print axioms LogicUnity.CrossRepo.JointPinsCutPrefixLowering.omega_mul_succ_reach_succ
#print axioms LogicUnity.CrossRepo.JointPinsCutPrefixLowering.pinnedDownIn_omega_sq
#print axioms LogicUnity.CrossRepo.JointPinsCutPrefixLowering.omega_sq_reach_succ
#print axioms LogicUnity.CrossRepo.JointPinsCutPrefixLowering.E_lt_omega_sq_iff
#print axioms LogicUnity.CrossRepo.JointPinsCutPrefixLowering.cutLowerData_omega_sq
#print axioms LogicUnity.CrossRepo.JointPinsCutPrefixLowering.E_lower_prefix_lt_omega_sq
#print axioms LogicUnity.CrossRepo.JointPinsCutPrefixLowering.ordinal_eq_of_le_omega_sq
#print axioms LogicUnity.CrossRepo.JointPinsCutPrefixLowering.leastTopParam_lt_stageOne_of_lt_omega_sq
#print axioms LogicUnity.CrossRepo.JointPinsCutPrefixLowering.stepCore_omega_sq_eq_stageOne
#print axioms LogicUnity.CrossRepo.JointPinsCutPrefixLowering.stageOne_Er_of_lt_omega_sq
#print axioms LogicUnity.CrossRepo.JointPinsCutPrefixLowering.stageOne_E1_coreLimit_of_lt_omega_sq
#print axioms LogicUnity.CrossRepo.JointPinsCutPrefixLowering.stageOne_lt_coreLimit_exists_omega_sq_le_param
#print axioms LogicUnity.CrossRepo.JointPinsCutPrefixLowering.r1Calculator_omega_sq_checks
