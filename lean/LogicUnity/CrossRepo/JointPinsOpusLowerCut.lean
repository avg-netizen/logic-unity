import LogicUnity.CrossRepo.JointPinsCutPrefixLowering
import LogicUnity.CrossRepo.JointPinsStageOne

/-!
# JOINTPINS (`E` side): the cut engine needs no interior no-move, and applies at `S_E` itself

`JointPinsCutPrefixLowering.CutLowerData B` packages three properties of a cut `B`:
`pinnedDownIn` (every point below `B` is the least coordinate of some unparameterized demand
with a witness below `B`), `eqBelowTop` (no row with roof `< B` moves an interior
coordinate), and `lowerBelow` (fixed prefixes of rows with roof `< B` can be lowered).
The closure theorems of that module (`E_lower_prefix_of_cut`,
`leastTopParam_lt_stageOne_of_cut`, `stageOne_Er_of_cut`) **never use `eqBelowTop`**.

This module states the engine for the two remaining fields (`LowerCut B`) and draws the
consequences.

* `leastTopParam_lt_stageOne_of_lowerCut`, `stageOne_E1_coreLimit_of_lowerCut`: under
  `LowerCut B`, every parameter demand with parameters below `B` has least top `< S_E`, and
  `E 1 (p, S_E) (p, C_E)` for every `p < B`.  (ZFC, any `OmegaRegular` well-order.)
* `lowerCut_of_cutLowerData`: every `CutLowerData` cut is a `LowerCut`, so every threshold
  proved with the old engine is an instance.
* `lowerCut_le_stageOne`: a `LowerCut` lies at or below `S_E`; the largest possible one is
  `S_E` itself, and **`stageOne_eq_coreLimit_of_lowerCut`: `LowerCut S_E → S_E = C_E`.**
* (`JointPinsOpusMovingRow`) under a normal measure there is a row with roof `< S_E` that moves
  an interior pin, so `CutLowerData B` fails for every `B` above its roof, in particular at `S_E`.
  `eqBelowTop` is the field that dies; `LowerCut` does not mention it.
* `pinnedDownIn_stageOne_of_eq`: if `S_E = C_E`, then `PinnedDown S_E ↔ PinnedDownIn S_E`.
* `stageOne_eq_coreLimit_of_pinnedDown_of_eq_coordMinBound`: `PinnedDown S_E` and
  `S_E = S_min` also give `S_E = C_E` (from `core_of_pinnedDown`).
* `lower_of_lt_head`: lowering is automatic when the new prefix lies below the old first
  coordinate; a failure of `lowerBelow` needs an interleaved prefix of length `≥ 2`.
-/

namespace LogicUnity.CrossRepo.JointPinsOpusLowerCut

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsCutPrefixLowering

set_option linter.unusedSectionVars false

universe u

section GeneralCut

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Fixed prefixes of rows with roof `< B` can be lowered to any increasing prefix below `B`
that is pointwise at most the old one. -/
def LowerBelow (B : Ω) : Prop :=
  ∀ n x y, E n x y → y n < B → ∀ r ≤ n, (∀ i < r, x i = y i) →
    ∀ q : ℕ → Ω, (∀ i j, i < j → j < r → q i < q j) →
      (∀ i < r, q i < B) → (∀ i < r, q i ≤ x i) →
      E n (replacePrefix x r q) (replacePrefix y r q)

/-- `CutLowerData` without its `eqBelowTop` field. -/
structure LowerCut (B : Ω) : Prop where
  pinnedDownIn : PinnedDownIn B
  lowerBelow : ∀ n x y, E n x y → y n < B → ∀ r ≤ n, (∀ i < r, x i = y i) →
    ∀ q : ℕ → Ω, (∀ i j, i < j → j < r → q i < q j) →
      (∀ i < r, q i < B) → (∀ i < r, q i ≤ x i) →
      E n (replacePrefix x r q) (replacePrefix y r q)

theorem LowerCut.mk' {B : Ω} (h1 : PinnedDownIn B) (h2 : LowerBelow B) : LowerCut B :=
  ⟨h1, h2⟩

theorem LowerCut.lowerBelow' {B : Ω} (h : LowerCut B) : LowerBelow B := h.lowerBelow

/-- Every cut of the old engine is a `LowerCut`. -/
theorem lowerCut_of_cutLowerData {B : Ω} (h : CutLowerData B) : LowerCut B :=
  ⟨h.pinnedDownIn, h.lowerBelow⟩

/-- **General Cut-Prefix Lowering Theorem:** Under `LowerCut B`, any fixed prefix
`x i = y i` (`i < r ≤ n`) of an `E n x y` row (with **arbitrary** roof `y n`) can be lowered
to any strictly increasing prefix `q` below `B` with `q i ≤ x i`. -/
theorem E_lower_prefix_of_lowerCut {B : Ω} (hB : LowerCut B) :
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


/-- Lowering is automatic when the new prefix lies entirely below the old first coordinate:
the old responses fix everything below `x 0`.  So a failure of `LowerBelow` needs a new prefix
that interleaves with the old one (`q (r - 1) ≥ x 0`, hence `r ≥ 2` unless `q 0 = x 0`). -/
theorem lower_of_lt_head {n r : ℕ} {x y : ℕ → Ω} (hE : E n x y) (hr : r ≤ n)
    (hfix : ∀ i < r, x i = y i) (q : ℕ → Ω) (hqmono : ∀ i j, i < j → j < r → q i < q j)
    (hqle : ∀ i < r, q i ≤ x i) (hhead : ∀ i < r, q i < x 0 ∨ (i = 0 ∧ q 0 = x 0)) :
    E n (replacePrefix x r q) (replacePrefix y r q) := by
  classical
  have hx0y0 : r = 0 ∨ x 0 = y 0 := by
    rcases Nat.eq_zero_or_pos r with h | h
    · exact Or.inl h
    · exact Or.inr (hfix 0 h)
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
  · have hyn' : replacePrefix y r q n = y n := by
      simp [replacePrefix, not_lt.mpr hr]
    rw [hyn'] at low
    -- respond to the old row on `F` together with the new prefix points
    let G : Finset Ω := F ∪ (Finset.range r).image q
    have hG : ∀ p ∈ G, p < y n := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact low p hp
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
        have hi' : i < r := Finset.mem_range.mp hi
        have hin : i < n ∨ i = n := by omega
        rcases hin with hin | rfl
        · exact ((hqle i hi').trans_eq (hfix i hi')).trans_lt (hE.shape.right i n hin le_rfl)
        · omega
    obtain ⟨f, rf⟩ := hE.respond G hG
    have hsub : ∀ p ∈ F, p ∈ G := fun p hp => Finset.mem_union_left _ hp
    have hqG : ∀ i < r, q i ∈ G := fun i hi =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem q (Finset.mem_range.mpr hi))
    have hfq : ∀ i < r, f (q i) = q i := by
      intro i hi
      rcases hhead i hi with h | ⟨rfl, h⟩
      · exact rf.fix _ (hqG i hi) h
      · rw [h]
        have h0 : 0 ≤ n := Nat.zero_le n
        have hy0 : y 0 ∈ G := by rw [← hfix 0 hi, ← h]; exact hqG 0 hi
        rw [hfix 0 hi]
        rw [rf.pin 0 h0 hy0, hfix 0 hi]
    refine ⟨f, fun p hp q' hq' pq => rf.mono p (hsub p hp) q' (hsub q' hq') pq, ?_, ?_, ?_,
      fun m u v hEuv inF => rf.keep m u v hEuv fun i hi => ⟨hsub _ (inF i hi).1, hsub _ (inF i hi).2⟩⟩
    · intro p hp hpq
      rcases Nat.eq_zero_or_pos r with hr0 | hr0
      · simp only [replacePrefix, hr0, Nat.not_lt_zero, if_false] at hpq
        exact rf.fix p (hsub p hp) hpq
      · simp only [replacePrefix, if_pos hr0] at hpq
        exact rf.fix p (hsub p hp) (hpq.trans_le (hqle 0 hr0))
    · intro i hi hyF
      dsimp only [replacePrefix] at hyF ⊢
      split_ifs with hir
      · rw [if_pos hir] at hyF; exact hfq i hir
      · rw [if_neg hir] at hyF; exact rf.pin i hi (hsub _ hyF)
    · intro p hp
      have hxn : replacePrefix x r q n = x n := by simp [replacePrefix, not_lt.mpr hr]
      rw [hxn]
      exact rf.bound p (hsub p hp)


end GeneralCut

section StageOneCut

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- A `LowerCut` lies at or below `S_E`. -/
theorem lowerCut_le_stageOne (hreg : OmegaRegular Ω) {B : Ω} (hB : LowerCut B) :
    B ≤ (iterCore hreg 1).1 :=
  cut_le_stageOne_of_pinnedDownIn hreg hB.pinnedDownIn

/-- **Stage-1 parameter elimination below a cut `B`:** Under `LowerCut B`, every
realizable finite positive `E`-demand with parameters strictly below `B` has its
`LeastTopParam` strictly below `S_E` (`(iterCore hreg 1).1`). -/
theorem leastTopParam_lt_stageOne_of_lowerCut (hreg : OmegaRegular Ω) {B : Ω} (hB : LowerCut B)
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
  -- No! We only need `u' ∘ ι` to realize `q`, so we only need `E_lower_prefix_of_lowerCut` on `q.2`,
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
      have hstep := E_lower_prefix_of_lowerCut hB _ r.1.1 _ _ rfl hEu s hs_le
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

/-- Under `LowerCut B`, for any strictly increasing `q₀ < … < q_{r-1} < B` (`r ≥ 1`)
and any `b ≥ S_E`, `E r (q₀, …, q_{r-1}, S_E) (q₀, …, q_{r-1}, b)` holds. -/
theorem stageOne_Er_of_lowerCut (hreg : OmegaRegular Ω) {B : Ω} (hB : LowerCut B)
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
    have ht_lt : t < s := leastTopParam_lt_stageOne_of_lowerCut hreg hB qF ht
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

/-- Under `LowerCut B`, `E 1 (p, S_E) (p, C_E)` holds for every `p < B`. -/
theorem stageOne_E1_coreLimit_of_lowerCut (hreg : OmegaRegular Ω) {B : Ω} (hB : LowerCut B)
    {p : Ω} (hp : p < B) :
    E 1 (cons p (fun _ => (iterCore hreg 1).1)) (cons p (fun _ => coreLimit hreg)) := by
  have hE := stageOne_Er_of_lowerCut hreg hB (r := 1) Nat.one_pos (fun _ => p)
    (fun _ _ hij hj => by omega) (fun _ _ => hp)
    (iterCore_le_core hreg (coreLimit_isCore hreg) 1)
  refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
  · rcases i with _ | i <;> simp [replacePrefix, cons]
  · rcases i with _ | i <;> simp [replacePrefix, cons]


/-- **The cut engine at `S_E` itself.**  If `S_E` is a `LowerCut` (every point below `S_E` is
pinned by a demand with a witness below `S_E`, and fixed prefixes of rows with roof `< S_E` can
be lowered), then `S_E = C_E`.  ZFC, any `OmegaRegular` well-order. -/
theorem stageOne_eq_coreLimit_of_lowerCut (hreg : OmegaRegular Ω)
    (hB : LowerCut (iterCore hreg 1).1) :
    (iterCore hreg 1).1 = coreLimit hreg :=
  (stageOne_eq_coreLimit_iff_param_closed hreg).mpr fun _ q _ ht =>
    leastTopParam_lt_stageOne_of_lowerCut hreg hB q ht

/-- The same with the two fields separated. -/
theorem stageOne_eq_coreLimit_of_pinnedDownIn_lowerBelow (hreg : OmegaRegular Ω)
    (h1 : PinnedDownIn (iterCore hreg 1).1) (h2 : LowerBelow (iterCore hreg 1).1) :
    (iterCore hreg 1).1 = coreLimit hreg :=
  stageOne_eq_coreLimit_of_lowerCut hreg ⟨h1, h2⟩

/-- Contrapositive: a strict gap `S_E < C_E` with every point below `S_E` pinned inside `S_E`
forces a failure of prefix lowering for some row with roof `< S_E`. -/
theorem not_lowerBelow_of_gap (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) (h1 : PinnedDownIn (iterCore hreg 1).1) :
    ¬ LowerBelow (iterCore hreg 1).1 := fun h2 =>
  hgap.ne (stageOne_eq_coreLimit_of_pinnedDownIn_lowerBelow hreg h1 h2)

/-- **Partial converse.**  If `S_E = C_E`, then every point below `S_E` that is pinned at all is
pinned by a witness below `S_E`: `PinnedDown S_E ↔ PinnedDownIn S_E`. -/
theorem pinnedDownIn_stageOne_of_eq (hreg : OmegaRegular Ω)
    (heq : (iterCore hreg 1).1 = coreLimit hreg) :
    PinnedDown (iterCore hreg 1).1 ↔ PinnedDownIn (iterCore hreg 1).1 := by
  classical
  constructor
  · intro hpd p hp
    obtain ⟨k, D, i, hlc⟩ := hpd p hp
    obtain ⟨v, hv, hvi⟩ := hlc.1
    let q : ParamDemand (iterCore hreg 1).1 (k + 1) :=
      (fun j => if j = i then some ⟨p, hp⟩ else none, D)
    have hq : RealizesParam q v := by
      refine ⟨hv, fun j p' hj => ?_⟩
      by_cases hji : j = i
      · subst hji
        simp only [q, if_pos] at hj
        have := Option.some.inj hj
        rw [← this]; exact hvi
      · simp [q, hji] at hj
    obtain ⟨t, ht⟩ := exists_leastTopParam ⟨v, hq⟩
    have hclosed := (stageOne_eq_coreLimit_iff_param_closed hreg).mp heq
    have htlt := hclosed k q t ht
    obtain ⟨w, hw, hwt⟩ := ht.1
    refine ⟨k, D, i, hlc, w, hw.1, ?_, hwt ▸ htlt⟩
    exact hw.2 i ⟨p, hp⟩ (by simp [q])
  · intro hpi p hp
    exact (hpi p hp).to_pinnedBelow

/-- Second route: `PinnedDown S_E` together with `S_E = S_min` gives `S_E = C_E`
(through `core_of_pinnedDown`, which needs no lowering because coordinatewise-minimal copies
fix pinned points). -/
theorem stageOne_eq_coreLimit_of_pinnedDown_of_eq_coordMinBound (hreg : OmegaRegular Ω)
    (hpd : PinnedDown (iterCore hreg 1).1)
    (hmin : (iterCore hreg 1).1 = coordMinBound hreg) :
    (iterCore hreg 1).1 = coreLimit hreg := by
  rw [hmin] at hpd ⊢
  exact coordMinBound_eq_coreLimit_of_pinnedDown hreg hpd

/-- So under `PinnedDown S_E`, a strict gap needs **both** `S_E < S_min` and a failure of
`PinnedDownIn S_E ∧ LowerBelow S_E`. -/
theorem gap_anatomy (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg) (hpd : PinnedDown (iterCore hreg 1).1) :
    (iterCore hreg 1).1 < coordMinBound hreg ∧
      ¬ (PinnedDownIn (iterCore hreg 1).1 ∧ LowerBelow (iterCore hreg 1).1) := by
  refine ⟨lt_of_le_of_ne (stageOne_le_coordMinBound hreg) fun h => hgap.ne ?_, fun ⟨h1, h2⟩ =>
    hgap.ne (stageOne_eq_coreLimit_of_pinnedDownIn_lowerBelow hreg h1 h2)⟩
  exact stageOne_eq_coreLimit_of_pinnedDown_of_eq_coordMinBound hreg hpd h

end StageOneCut

end LogicUnity.CrossRepo.JointPinsOpusLowerCut

open LogicUnity.CrossRepo.JointPinsOpusLowerCut in
#print axioms lower_of_lt_head
open LogicUnity.CrossRepo.JointPinsOpusLowerCut in
#print axioms E_lower_prefix_of_lowerCut
open LogicUnity.CrossRepo.JointPinsOpusLowerCut in
#print axioms leastTopParam_lt_stageOne_of_lowerCut
open LogicUnity.CrossRepo.JointPinsOpusLowerCut in
#print axioms stageOne_E1_coreLimit_of_lowerCut
open LogicUnity.CrossRepo.JointPinsOpusLowerCut in
#print axioms stageOne_eq_coreLimit_of_lowerCut
open LogicUnity.CrossRepo.JointPinsOpusLowerCut in
#print axioms pinnedDownIn_stageOne_of_eq
open LogicUnity.CrossRepo.JointPinsOpusLowerCut in
#print axioms gap_anatomy
