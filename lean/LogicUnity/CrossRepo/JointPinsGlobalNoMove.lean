import LogicUnity.CrossRepo.JointPinsStageOne
import LogicUnity.CrossRepo.JointPinsCoreHardWalls
import R1Calculator.Correctness

/-! # Global All-Width `E`-No-Move Laws, Successor Closure of `PinnedBelow`, and Unpinned Anatomy

Addresses active target `JOINTPINS` (`E`-side) in `ROADMAP.md`, building directly on
`JointPinsCoreLocation`, `JointPinsStageOne`, and `JointPinsCoreHardWalls`:

1. **Witness-bounded pinning (`PinnedBelowIn`) and successor closure (`pinnedBelow_succ`,
   `pinnedBelowIn_succ`):**
   For any well-ordered type `[LinearOrder Ω] [WellFoundedLT Ω]`, if `q ⋖ p` and `PinnedBelow q`,
   then `PinnedBelow p` (and if `PinnedBelowIn B q` with `p < B`, then `PinnedBelowIn B p`).
   In particular, on `Ordinal.{0}`, `PinnedBelow α → PinnedBelow (α + n)`.

2. **Global all-width `E`-no-move laws (`lt_of_pinnedBelowIn`, `eq_of_pinnedBelowIn`,
   `eq_of_limit_pinnedBelowIn`, `not_move_to_min1E_of_reach`, `eq_of_min1E_limit_pinned_succ`):**
   For any `n : ℕ`, `E n x y`, and `i < n`:
   - `PinnedBelowIn (y n) (y i) → x i = y i`.
   - `b < y i → PinnedBelowIn (y n) b → b < x i`.
   - If `PinnedBelowIn (y n)` points are cofinal below `y i`, then `x i = y i`.
   - If `Min1E a`, `Reach a b`, `a < b`, and `y i = b`, then `x i ≠ a`; if moreover `a ⋖ b` and
     `PinnedBelowIn (y n)` points are cofinal below `a`, then `x i = b`.

3. **`OmegaRegular` global no-move at `S_min` (`coordMinBound`) and `C_E` (`coreLimit`):**
   Every `PinnedBelow p` has a `CoordMinimal` witness with top `< S_min`
   (`pinnedBelow_imp_pinnedBelowIn_coordMinBound`). Hence every `E n x y` with `S_min ≤ y n`
   (in particular `y n = C_E`) fixes every `PinnedBelow` coordinate `y i` (`i < n`), respects
   `b < y i → b < x i` for all `PinnedBelow b`, and fixes every limit `y i` with `PinnedDown (y i)`.

4. **Anatomy of the least unpinned point `p₀` when `S_min < C_E`:**
   Whenever `coordMinBound hreg < coreLimit hreg`, there is a unique least `p₀` with
   `¬ PinnedBelow p₀` (`exists_least_unpinned_of_coordMinBound_lt_coreLimit`), and it satisfies:
   - `botElem hreg < p₀`, `p₀ ≤ (iterCore hreg 1).1`, and `p₀ < coordMinBound hreg`;
   - `PinnedDown p₀` and `∀ q, ¬ (q ⋖ p₀)` (`p₀` is a limit point);
   - `p₀` is neither a `LeastTop` nor any coordinate of a `PointwiseLeast` demand;
   - every `E n x y` with `S_min ≤ y n` fixes every coordinate `y i ≤ p₀` (`i < n`);
   - on `Ordinal.{0}`, `Order.IsSuccLimit p₀` and `ω * 2 ≤ p₀`.

5. **Unconditional all-roof no-move through `ω * 2` on `Ordinal.{0}` + `R1Calculator` checks:**
   For ANY `n : ℕ`, ANY `E n x y` in `Ordinal.{0}` (with no roof bound), and ANY `i < n`:
   `y i ≤ ω * 2 → x i = y i`, and `x i < y i → ω * 2 ≤ x i ∧ ω * 2 < y i`.
   Followed by kernel-verified `R1Calculator` `by decide` checks at `ω`, `ω + 1`, `ω · 2`, `ω · 2 + 1`.
-/

namespace LogicUnity.CrossRepo.JointPinsGlobalNoMove

open Ordinal
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsCoreHardWalls (Min1E)

set_option linter.unusedSectionVars false

universe u

/-! ### 1. Witness-bounded pinning (`PinnedBelowIn`) and successor closure -/

section WitnessBoundedPinning
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `p` is pinned from below by an unparameterized finite positive `E`-demand that admits a
realization attaining `p` at index `i` with top strictly below `B`. -/
def PinnedBelowIn (B p : Ω) : Prop :=
  ∃ (k : ℕ) (D : PosDemand (k + 1)) (i : Fin (k + 1)),
    LeastCoord D i p ∧ ∃ v : Fin (k + 1) → Ω, Realizes D v ∧ v i = p ∧ v (Fin.last k) < B

theorem PinnedBelowIn.pinnedBelow {B p : Ω} (h : PinnedBelowIn B p) : PinnedBelow p := by
  obtain ⟨k, D, i, hlc, _⟩ := h
  exact ⟨k, D, i, hlc⟩

theorem PinnedBelowIn.lt {B p : Ω} (h : PinnedBelowIn B p) : p < B := by
  obtain ⟨k, D, i, _, v, hv, rfl, htop⟩ := h
  exact (hv.1.monotone (Fin.le_last i)).trans_lt htop

theorem PinnedBelowIn.mono {B₁ B₂ p : Ω} (h : PinnedBelowIn B₁ p) (hle : B₁ ≤ B₂) :
    PinnedBelowIn B₂ p := by
  obtain ⟨k, D, i, hlc, v, hv, hvi, htop⟩ := h
  exact ⟨k, D, i, hlc, v, hv, hvi, htop.trans_le hle⟩

theorem pinnedBelowIn_of_leastTop {k : ℕ} {D : PosDemand (k + 1)} {t B : Ω}
    (ht : LeastTop D t) (htB : t < B) : PinnedBelowIn B t := by
  obtain ⟨v, hv, hvt⟩ := ht.1
  exact ⟨k, D, Fin.last k, ⟨ht.1, ht.2⟩, v, hv, hvt, hvt.symm ▸ htB⟩

theorem pinnedBelow_of_isMin {a : Ω} (ha : IsMin a) : PinnedBelow a := by
  refine ⟨0, (∅ : PosDemand 1), 0, ⟨⟨fun _ => a, ⟨fun i j h => by omega, by simp⟩, rfl⟩,
    fun w _ => not_lt.mp (ha.not_lt)⟩⟩

theorem pinnedBelowIn_of_isMin {B a : Ω} (ha : IsMin a) (haB : a < B) : PinnedBelowIn B a := by
  refine ⟨0, (∅ : PosDemand 1), 0, ⟨⟨fun _ => a, ⟨fun i j h => by omega, by simp⟩, rfl⟩,
    fun w _ => not_lt.mp (ha.not_lt)⟩, fun _ => a, ⟨fun i j h => by omega, by simp⟩, rfl, haB⟩

/-- Push a row constraint forward along an index map `ι : Fin (k + 1) → Fin (m + 1)` when
`k + 1 ≤ m + 1`. -/
private def pushRowReq {k m : ℕ} (hkm : k + 1 ≤ m + 1) (ι : Fin (k + 1) → Fin (m + 1))
    (r : RowReq (k + 1)) : RowReq (m + 1) :=
  ⟨⟨r.1.1, lt_of_lt_of_le r.1.isLt hkm⟩, (fun j => ι (r.2.1 j), fun j => ι (r.2.2 j))⟩

/-- Core construction for successor closure of `PinnedBelow` and `PinnedBelowIn`:
adjoining an immediate successor `p` (`q ⋖ p`) to a realizing tuple `v` with `v i = q` yields a
finite positive demand pinning `p` with witness top at most `max (v (Fin.last k)) p`. -/
private theorem leastCoord_succ_aux {k : ℕ} {D : PosDemand (k + 1)} {i : Fin (k + 1)}
    {q p : Ω} {v : Fin (k + 1) → Ω}
    (hlc : LeastCoord D i q) (hv : Realizes D v) (hvi : v i = q) (hcov : q ⋖ p) :
    ∃ (m : ℕ) (D' : PosDemand (m + 1)) (i_p : Fin (m + 1)) (e : Fin (m + 1) → Ω),
      LeastCoord D' i_p p ∧ Realizes D' e ∧ e i_p = p ∧
      e (Fin.last m) ≤ max (v (Fin.last k)) p := by
  classical
  let G : Finset Ω := insert p (Finset.univ.image v)
  have hneG : G.Nonempty := ⟨p, Finset.mem_insert_self _ _⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hneG)
  let e : Fin (m + 1) ↪o Ω := G.orderEmbOfFin hm
  have memG (r : Fin (m + 1)) : e r ∈ G := Finset.orderEmbOfFin_mem G hm r
  have surjG : ∀ x ∈ G, ∃ r : Fin (m + 1), e r = x := by
    intro x hx
    have hmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact hmem
  have hvG (j : Fin (k + 1)) : v j ∈ G :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem v (Finset.mem_univ j))
  let ι : Fin (k + 1) → Fin (m + 1) := fun j => (surjG (v j) (hvG j)).choose
  have eι (j : Fin (k + 1)) : e (ι j) = v j := (surjG (v j) (hvG j)).choose_spec
  have hι_mono : StrictMono ι := by
    intro a b hab
    exact e.strictMono.lt_iff_lt.mp (by rw [eι a, eι b]; exact hv.1 hab)
  have hkm : k + 1 ≤ m + 1 := by
    simpa using Fintype.card_le_of_injective ι hι_mono.injective
  let i_p : Fin (m + 1) := (surjG p (Finset.mem_insert_self _ _)).choose
  have eip : e i_p = p := (surjG p (Finset.mem_insert_self _ _)).choose_spec
  let D' : PosDemand (m + 1) := D.image (pushRowReq hkm ι)
  have heR : Realizes D' e := by
    refine ⟨e.strictMono, fun r' hr' => ?_⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
    refine (hv.2 r hr).congr (fun s hs => ?_) (fun s hs => ?_)
    · have hs' : s < r.1.1 + 1 := Nat.lt_succ_of_le hs
      simp only [pushRowReq, padIdx, dif_pos hs', eι]
    · have hs' : s < r.1.1 + 1 := Nat.lt_succ_of_le hs
      simp only [pushRowReq, padIdx, dif_pos hs', eι]
  have hmin : ∀ u : Fin (m + 1) → Ω, Realizes D' u → p ≤ u i_p := by
    intro u hu
    have huι : Realizes D (u ∘ ι) := by
      refine ⟨hu.1.comp hι_mono, fun r hr => ?_⟩
      have hr' : pushRowReq hkm ι r ∈ D' := Finset.mem_image_of_mem (pushRowReq hkm ι) hr
      refine (hu.2 _ hr').congr (fun s hs => ?_) (fun s hs => ?_)
      · have hs' : s < r.1.1 + 1 := Nat.lt_succ_of_le hs
        simp only [pushRowReq, padIdx, dif_pos hs', Function.comp_apply]
      · have hs' : s < r.1.1 + 1 := Nat.lt_succ_of_le hs
        simp only [pushRowReq, padIdx, dif_pos hs', Function.comp_apply]
    have hq_le : q ≤ u (ι i) := hlc.2 (u ∘ ι) huι
    have hι_lt : ι i < i_p := by
      exact e.strictMono.lt_iff_lt.mp (by rw [eι i, hvi, eip]; exact hcov.lt)
    have hq_lt : q < u i_p := hq_le.trans_lt (hu.1 hι_lt)
    exact not_lt.mp fun hlt => hcov.2 hq_lt hlt
  have htop : e (Fin.last m) ≤ max (v (Fin.last k)) p := by
    have hmem := memG (Fin.last m)
    simp only [G, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with heq | ⟨j, hj⟩
    · rw [heq]; exact le_max_right _ _
    · rw [← hj]; exact (hv.1.monotone (Fin.le_last j)).trans (le_max_left _ _)
  exact ⟨m, D', i_p, e, ⟨⟨e, heR, eip⟩, hmin⟩, heR, eip, htop⟩

/-- **Successor closure of `PinnedBelow`:** if `q ⋖ p` and `PinnedBelow q`, then `PinnedBelow p`. -/
theorem pinnedBelow_succ {q p : Ω} (hcov : q ⋖ p) (hq : PinnedBelow q) : PinnedBelow p := by
  obtain ⟨k, D, i, hlc⟩ := hq
  obtain ⟨v, hv, hvi⟩ := hlc.1
  obtain ⟨m, D', i_p, _, hlc', _, _, _⟩ := leastCoord_succ_aux hlc hv hvi hcov
  exact ⟨m, D', i_p, hlc'⟩

/-- **Successor closure of `PinnedBelowIn`:** if `q ⋖ p`, `PinnedBelowIn B q`, and `p < B`, then
`PinnedBelowIn B p`. -/
theorem pinnedBelowIn_succ {B q p : Ω} (hcov : q ⋖ p) (hq : PinnedBelowIn B q) (hpB : p < B) :
    PinnedBelowIn B p := by
  obtain ⟨k, D, i, hlc, v, hv, hvi, hvtop⟩ := hq
  obtain ⟨m, D', i_p, e, hlc', heR, heip, hetop⟩ := leastCoord_succ_aux hlc hv hvi hcov
  exact ⟨m, D', i_p, hlc', e, heR, heip, hetop.trans_lt (max_lt hvtop hpB)⟩

end WitnessBoundedPinning

section OrdinalSuccPinning

theorem pinnedBelow_add_one {α : Ordinal.{0}} (h : PinnedBelow α) : PinnedBelow (α + 1) :=
  pinnedBelow_succ (by simp [← Order.succ_eq_add_one, Order.covBy_succ]) h

theorem pinnedBelow_add_nat {α : Ordinal.{0}} (h : PinnedBelow α) (n : ℕ) :
    PinnedBelow (α + (n : Ordinal.{0})) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact pinnedBelow_add_one ih

theorem pinnedBelowIn_add_one {B α : Ordinal.{0}} (h : PinnedBelowIn B α) (hB : α + 1 < B) :
    PinnedBelowIn B (α + 1) :=
  pinnedBelowIn_succ (by simp [← Order.succ_eq_add_one, Order.covBy_succ]) h hB

end OrdinalSuccPinning

/-! ### 2. Global all-width `E`-no-move laws -/

section GlobalNoMove
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Strict lower barrier under `E n`:** if `E n x y`, `i < n`, and `b < y i` is pinned below
with a witness below `y n`, then `b < x i`. -/
theorem lt_of_pinnedBelowIn {n : ℕ} {x y : ℕ → Ω} (hE : E n x y)
    {i : ℕ} (hi : i < n) {b : Ω} (hby : b < y i) (hb : PinnedBelowIn (y n) b) :
    b < x i := by
  classical
  obtain ⟨k, D, j, hlc, v, hv, hvj, hvtop⟩ := hb
  let F : Finset Ω := insert (y i) (Finset.univ.image v)
  have hlow : ∀ p ∈ F, p < y n := by
    intro p hp
    simp only [F, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with rfl | ⟨r, rfl⟩
    · exact hE.shape.right i n hi le_rfl
    · exact (hv.1.monotone (Fin.le_last r)).trans_lt hvtop
  obtain ⟨f, R⟩ := hE.respond F hlow
  have sub (r : Fin (k + 1)) : v r ∈ F :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem v (Finset.mem_univ r))
  have hfv : Realizes D (f ∘ v) := hv.map sub R.mono R.keep
  have hge : b ≤ f b := by
    have := hlc.2 (f ∘ v) hfv
    simpa [Function.comp_apply, hvj] using this
  have hlt : f b < f (y i) := R.mono b (hvj ▸ sub j) (y i) (Finset.mem_insert_self _ _) hby
  have hpin : f (y i) = x i := R.pin i (le_of_lt hi) (Finset.mem_insert_self _ _)
  exact hge.trans_lt (hpin ▸ hlt)

/-- **Pointwise no-move under `E n`:** if `E n x y`, `i < n`, and `y i` is pinned below with a
witness below `y n`, then `x i = y i`. -/
theorem eq_of_pinnedBelowIn {n : ℕ} {x y : ℕ → Ω} (hE : E n x y)
    {i : ℕ} (hi : i < n) (hy : PinnedBelowIn (y n) (y i)) :
    x i = y i := by
  classical
  obtain ⟨k, D, j, hlc, v, hv, hvj, hvtop⟩ := hy
  let F : Finset Ω := Finset.univ.image v
  have sub (r : Fin (k + 1)) : v r ∈ F := Finset.mem_image_of_mem v (Finset.mem_univ r)
  have hlow : ∀ p ∈ F, p < y n := by
    intro p hp
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hp
    exact (hv.1.monotone (Fin.le_last r)).trans_lt hvtop
  obtain ⟨f, R⟩ := hE.respond F hlow
  have hfv : Realizes D (f ∘ v) := hv.map sub R.mono R.keep
  have hge : y i ≤ f (y i) := by
    have := hlc.2 (f ∘ v) hfv
    simpa [Function.comp_apply, hvj] using this
  have hpin : f (y i) = x i := R.pin i (le_of_lt hi) (hvj ▸ sub j)
  exact le_antisymm (hE.shape.le i (le_of_lt hi)) (hpin ▸ hge)

/-- **Limit no-move under `E n`:** if `PinnedBelowIn (y n)` points are cofinal below `y i`
(`i < n`), then `x i = y i`. -/
theorem eq_of_limit_pinnedBelowIn {n : ℕ} {x y : ℕ → Ω} (hE : E n x y)
    {i : ℕ} (hi : i < n)
    (hcof : ∀ z < y i, ∃ b, z < b ∧ b < y i ∧ PinnedBelowIn (y n) b) :
    x i = y i := by
  apply le_antisymm (hE.shape.le i (le_of_lt hi))
  by_contra! hlt
  obtain ⟨b, hxb, hby, hb⟩ := hcof (x i) hlt
  exact (not_lt_of_gt hxb) (lt_of_pinnedBelowIn hE hi hby hb)

/-- **No-move onto a `Min1E` `Reach`-source:** if `Min1E a`, `Reach a b`, `a < b`, and `E n x y`
has `y i = b` with `i < n`, then `x i ≠ a`. -/
theorem not_move_to_min1E_of_reach {n : ℕ} {x y : ℕ → Ω} (hE : E n x y)
    {i : ℕ} (hi : i < n) {a b : Ω}
    (hmin : Min1E a) (hreach : Reach a b) (hab : a < b) (hyi : y i = b) :
    x i ≠ a := by
  classical
  intro hxi
  let F : Finset Ω := {a, b}
  have hlow : ∀ p ∈ F, p < y n := by
    intro p hp
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hab.trans (hyi ▸ hE.shape.right i n hi le_rfl)
    · exact hyi ▸ hE.shape.right i n hi le_rfl
  obtain ⟨f, R⟩ := hE.respond F hlow
  have hfb : f b = a := by
    have hpin := R.pin i (le_of_lt hi) (by simp [F, hyi])
    rw [hyi, hxi] at hpin
    exact hpin
  have hfa : f a < a := hfb ▸ R.mono a (by simp [F]) b (by simp [F]) hab
  have hkeep : Reach (f a) (f b) := by
    have h := R.keep 0 (fun _ => a) (fun _ => b) hreach (fun _ _ => ⟨by simp [F], by simp [F]⟩)
    exact h.congr (fun _ _ => rfl) (fun _ _ => rfl)
  rw [hfb] at hkeep
  exact hmin (f a) hfa hkeep

/-- **Successor-of-`Min1E`-limit no-move:** if `Min1E a`, `Reach a b`, `a ⋖ b`, and
`PinnedBelowIn (y n)` points are cofinal below `a`, then any `E n x y` with `i < n` and `y i = b`
satisfies `x i = b`. -/
theorem eq_of_min1E_limit_pinned_succ {n : ℕ} {x y : ℕ → Ω} (hE : E n x y)
    {i : ℕ} (hi : i < n) {a b : Ω}
    (hmin : Min1E a) (hreach : Reach a b) (hcov : a ⋖ b) (hyi : y i = b)
    (hcof : ∀ z < a, ∃ c, z < c ∧ c < a ∧ PinnedBelowIn (y n) c) :
    x i = b := by
  apply le_antisymm (hyi ▸ hE.shape.le i (le_of_lt hi))
  by_contra! hlt
  have hle_a : x i ≤ a := not_lt.mp fun ha => hcov.2 ha hlt
  have hne_a : x i ≠ a := not_move_to_min1E_of_reach hE hi hmin hreach hcov.lt hyi
  have hlt_a : x i < a := lt_of_le_of_ne hle_a hne_a
  obtain ⟨c, hxc, hca, hc⟩ := hcof (x i) hlt_a
  have hcy : c < y i := hyi.symm ▸ hca.trans hcov.lt
  exact (not_lt_of_gt hxc) (lt_of_pinnedBelowIn hE hi hcy hc)

end GlobalNoMove

/-! ### 3. `OmegaRegular` global no-move at `S_min` (`coordMinBound`) and `C_E` (`coreLimit`) -/

section OmegaRegularNoMove
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Every `PinnedBelow p` admits a `CoordMinimal` witness whose top lies strictly below `S_min`
(`coordMinBound hreg`). -/
theorem pinnedBelow_imp_pinnedBelowIn_coordMinBound (hreg : OmegaRegular Ω) {p : Ω}
    (hp : PinnedBelow p) : PinnedBelowIn (coordMinBound hreg) p := by
  obtain ⟨k, D, i, hlc⟩ := hp
  obtain ⟨v, hv, hvi⟩ := hlc.1
  obtain ⟨w, hwMin, hwle⟩ := exists_coordMinimal_le hv
  have hwi : w i = p := le_antisymm (hvi ▸ hwle i) (hlc.2 w hwMin.1)
  have htop : w (Fin.last k) < coordMinBound hreg := by
    have hmem : w (Fin.last k) ∈ coordMinSet :=
      Set.mem_iUnion.mpr ⟨⟨k, D⟩, w, hwMin, le_rfl⟩
    rw [← Iio_coordMinBound_eq hreg] at hmem
    exact hmem
  exact ⟨k, D, i, hlc, w, hwMin.1, hwi, htop⟩

theorem eq_of_pinnedBelow_of_coordMinBound_le (hreg : OmegaRegular Ω)
    {n : ℕ} {x y : ℕ → Ω} (hE : E n x y) (hroof : coordMinBound hreg ≤ y n)
    {i : ℕ} (hi : i < n) (hy : PinnedBelow (y i)) :
    x i = y i :=
  eq_of_pinnedBelowIn hE hi ((pinnedBelow_imp_pinnedBelowIn_coordMinBound hreg hy).mono hroof)

theorem lt_of_pinnedBelow_of_coordMinBound_le (hreg : OmegaRegular Ω)
    {n : ℕ} {x y : ℕ → Ω} (hE : E n x y) (hroof : coordMinBound hreg ≤ y n)
    {i : ℕ} (hi : i < n) {b : Ω} (hby : b < y i) (hb : PinnedBelow b) :
    b < x i :=
  lt_of_pinnedBelowIn hE hi hby ((pinnedBelow_imp_pinnedBelowIn_coordMinBound hreg hb).mono hroof)

theorem eq_of_pinnedDown_no_covBy_of_coordMinBound_le (hreg : OmegaRegular Ω)
    {n : ℕ} {x y : ℕ → Ω} (hE : E n x y) (hroof : coordMinBound hreg ≤ y n)
    {i : ℕ} (hi : i < n) (hpd : PinnedDown (y i)) (hlim : ∀ q : Ω, ¬ (q ⋖ y i)) :
    x i = y i := by
  refine eq_of_limit_pinnedBelowIn hE hi fun z hz => ?_
  have hnotcov : ¬ (z ⋖ y i) := hlim z
  have hex : ∃ b, z < b ∧ b < y i := by
    by_contra! hall
    exact hnotcov ⟨hz, fun b hzb => not_lt.mpr (hall b hzb)⟩
  obtain ⟨b, hzb, hby⟩ := hex
  exact ⟨b, hzb, hby, (pinnedBelow_imp_pinnedBelowIn_coordMinBound hreg (hpd b hby)).mono hroof⟩

/-- Specialization to roof `y n = coreLimit hreg` (`C_E`). -/
theorem eq_of_pinnedBelow_of_coreLimit_le (hreg : OmegaRegular Ω)
    {n : ℕ} {x y : ℕ → Ω} (hE : E n x y) (hroof : coreLimit hreg ≤ y n)
    {i : ℕ} (hi : i < n) (hy : PinnedBelow (y i)) :
    x i = y i :=
  eq_of_pinnedBelow_of_coordMinBound_le hreg hE ((coordMinBound_le_coreLimit hreg).trans hroof) hi hy

end OmegaRegularNoMove

/-! ### 4. Anatomy of the least unpinned point `p₀` when `S_min < C_E` -/

section UnpinnedAnatomy
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Anatomy of the least unpinned point `p₀`:** whenever `S_min < C_E`, there exists a unique
least `p₀` with `¬ PinnedBelow p₀`, and it is a limit point strictly between `botElem` and `S_min`,
at or below `S_top`, neither a `LeastTop` nor a coordinate of any `PointwiseLeast` demand, and
every `E n x y` with roof `≥ S_min` fixes every coordinate `y i ≤ p₀` (`i < n`). -/
theorem exists_least_unpinned_of_coordMinBound_lt_coreLimit (hreg : OmegaRegular Ω)
    (hlt : coordMinBound hreg < coreLimit hreg) :
    ∃ p₀ : Ω,
      IsLeast {p : Ω | ¬ PinnedBelow p} p₀ ∧
      botElem hreg < p₀ ∧
      p₀ ≤ (iterCore hreg 1).1 ∧
      p₀ < coordMinBound hreg ∧
      PinnedDown p₀ ∧
      (∀ q : Ω, ¬ (q ⋖ p₀)) ∧
      (¬ ∃ (k : ℕ) (D : PosDemand (k + 1)), LeastTop D p₀) ∧
      (¬ ∃ (k : ℕ) (D : PosDemand (k + 1)) (v : Fin (k + 1) → Ω) (i : Fin (k + 1)),
        PointwiseLeast D v ∧ v i = p₀) ∧
      (∀ (n : ℕ) (x y : ℕ → Ω), E n x y → coordMinBound hreg ≤ y n →
        ∀ i < n, y i ≤ p₀ → x i = y i) := by
  have hnotpd : ¬ PinnedDown (coordMinBound hreg) := fun hpd =>
    (ne_of_lt hlt) (coordMinBound_eq_coreLimit_of_pinnedDown hreg hpd)
  unfold PinnedDown at hnotpd
  push Not at hnotpd
  obtain ⟨p₁, hp₁_lt, hp₁_unpin⟩ := hnotpd
  obtain ⟨p₀, hp₀_unpin, hp₀_min⟩ :=
    (wellFounded_lt : WellFounded ((· < ·) : Ω → Ω → Prop)).has_min
      {p : Ω | ¬ PinnedBelow p} ⟨p₁, hp₁_unpin⟩
  have hisLeast : IsLeast {p : Ω | ¬ PinnedBelow p} p₀ :=
    ⟨hp₀_unpin, fun p hp => not_lt.mp (hp₀_min p hp)⟩
  have hpd : PinnedDown p₀ := fun q hq => by
    by_contra hnq
    exact hp₀_min q hnq hq
  have hp₀_lt_Smin : p₀ < coordMinBound hreg := (hisLeast.2 hp₁_unpin).trans_lt hp₁_lt
  have hbot_pin : PinnedBelow (botElem hreg) :=
    pinnedBelow_of_isMin (isMin_iff_forall_not_lt.mpr fun q hq =>
      (not_lt_of_ge (botElem_le hreg q)) hq)
  have hbot_lt : botElem hreg < p₀ := by
    have hle := botElem_le hreg p₀
    refine lt_of_le_of_ne hle fun heq => hp₀_unpin (heq ▸ hbot_pin)
  have hp₀_le_Stop : p₀ ≤ (iterCore hreg 1).1 := by
    by_contra! hgt
    have hpin_Stop : PinnedBelow (iterCore hreg 1).1 := hpd _ hgt
    exact lt_irrefl _ (pinnedBelow_lt_stageOne hreg hpin_Stop)
  have hlim : ∀ q : Ω, ¬ (q ⋖ p₀) := fun q hcov =>
    hp₀_unpin (pinnedBelow_succ hcov (hpd q hcov.lt))
  have hnotLT : ¬ ∃ (k : ℕ) (D : PosDemand (k + 1)), LeastTop D p₀ := by
    rintro ⟨k, D, ht⟩
    exact hp₀_unpin (pinnedBelow_of_leastTop ht)
  have hnotPL : ¬ ∃ (k : ℕ) (D : PosDemand (k + 1)) (v : Fin (k + 1) → Ω) (i : Fin (k + 1)),
      PointwiseLeast D v ∧ v i = p₀ := by
    rintro ⟨k, D, v, i, hv, rfl⟩
    exact hp₀_unpin (pinnedBelow_of_pointwiseLeast hv i)
  have hnomove : ∀ (n : ℕ) (x y : ℕ → Ω), E n x y → coordMinBound hreg ≤ y n →
      ∀ i < n, y i ≤ p₀ → x i = y i := by
    intro n x y hE hroof i hi hyle
    rcases hyle.eq_or_lt with heq | hlt'
    · exact eq_of_pinnedDown_no_covBy_of_coordMinBound_le hreg hE hroof hi
        (heq.symm ▸ hpd) (heq.symm ▸ hlim)
    · exact eq_of_pinnedBelow_of_coordMinBound_le hreg hE hroof hi (hpd _ hlt')
  exact ⟨p₀, hisLeast, hbot_lt, hp₀_le_Stop, hp₀_lt_Smin, hpd, hlim, hnotLT, hnotPL, hnomove⟩

/-- Specialization of the unpinned anatomy to `Ordinal.{0}`: any least unpinned point below
`S_min < C_E` is an ordinal limit (`Order.IsSuccLimit`) at or above `ω * 2`. -/
theorem exists_least_unpinned_ordinal_of_coordMinBound_lt_coreLimit
    (hlt : coordMinBound ordinal_omegaRegular < coreLimit ordinal_omegaRegular) :
    ∃ p₀ : Ordinal.{0},
      IsLeast {p : Ordinal.{0} | ¬ PinnedBelow p} p₀ ∧
      Order.IsSuccLimit p₀ ∧
      (ω : Ordinal.{0}) * 2 ≤ p₀ ∧
      p₀ ≤ (iterCore ordinal_omegaRegular 1).1 ∧
      p₀ < coordMinBound ordinal_omegaRegular := by
  obtain ⟨p₀, hisLeast, hbot_lt, hp₀_le_Stop, hp₀_lt_Smin, _, hlim, _, _, _⟩ :=
    exists_least_unpinned_of_coordMinBound_lt_coreLimit ordinal_omegaRegular hlt
  have hisSuccLim : Order.IsSuccLimit p₀ := by
    rw [Order.isSuccLimit_iff]
    exact ⟨not_isMin_iff.mpr ⟨_, hbot_lt⟩, fun q hcov => hlim q hcov⟩
  have hge : (ω : Ordinal.{0}) * 2 ≤ p₀ := by
    by_contra! hlt2
    exact hisLeast.1 (pinnedDown_omega_mul_two p₀ hlt2)
  exact ⟨p₀, hisLeast, hisSuccLim, hge, hp₀_le_Stop, hp₀_lt_Smin⟩

end UnpinnedAnatomy

/-! ### 5. Unconditional all-roof no-move through `ω * 2` on `Ordinal.{0}` -/

section AllRoofOmegaMulTwo

/-- Every `α = ω + (k + 1)` in `Ordinal.{0}` is `PinnedBelowIn B α` whenever `α < B`. -/
private theorem pinnedBelowIn_omega_add_succ {B : Ordinal.{0}} (k : ℕ)
    (hB : (ω : Ordinal.{0}) + ((k + 1 : ℕ) : Ordinal.{0}) < B) :
    PinnedBelowIn B ((ω : Ordinal.{0}) + ((k + 1 : ℕ) : Ordinal.{0})) := by
  induction k with
  | zero =>
    simpa using pinnedBelowIn_of_leastTop leastTop_omega_add_one (by simpa using hB)
  | succ k ih =>
    have hlt : (ω : Ordinal.{0}) + ((k + 1 : ℕ) : Ordinal.{0}) < B := by
      refine lt_trans ?_ hB
      exact (add_lt_add_iff_left ω).mpr (by exact_mod_cast (by omega : k + 1 < k + 2))
    have heq : (ω : Ordinal.{0}) + ((k + 1 + 1 : ℕ) : Ordinal.{0}) =
        ((ω : Ordinal.{0}) + ((k + 1 : ℕ) : Ordinal.{0})) + 1 := by
      rw [Nat.cast_succ, add_assoc]
    rw [heq] at hB ⊢
    exact pinnedBelowIn_add_one (ih hlt) hB

/-- **Unconditional all-roof no-move through `ω * 2` on `Ordinal.{0}`:**
for ANY `n : ℕ`, ANY `E n x y` in `Ordinal.{0}` (with no roof bound), and ANY `i < n`,
if `y i ≤ ω * 2`, then `x i = y i`. -/
theorem ordinal_eq_of_le_omega_mul_two {n : ℕ} {x y : ℕ → Ordinal.{0}} (hE : E n x y)
    {i : ℕ} (hi : i < n) (hy : y i ≤ (ω : Ordinal.{0}) * 2) :
    x i = y i := by
  have hyi_lt_yn : y i < y n := hE.shape.right i n hi le_rfl
  by_cases hltω : y i < ω
  · obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hltω
    obtain ⟨D, hD⟩ := leastTop_nat m
    exact eq_of_pinnedBelowIn hE hi (hm ▸ pinnedBelowIn_of_leastTop hD (hm ▸ hyi_lt_yn))
  · rcases (not_lt.mp hltω).eq_or_lt with hω | hgtω
    · refine eq_of_limit_pinnedBelowIn hE hi fun z hz => ?_
      rw [← hω] at hz
      obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hz
      obtain ⟨D, hD⟩ := leastTop_nat (m + 1)
      have hm1_lt : ((m + 1 : ℕ) : Ordinal.{0}) < y i := hω ▸ Ordinal.natCast_lt_omega0 (m + 1)
      refine ⟨((m + 1 : ℕ) : Ordinal.{0}), by exact_mod_cast Nat.lt_succ_self m, hm1_lt,
        pinnedBelowIn_of_leastTop hD (hm1_lt.trans hyi_lt_yn)⟩
    · rcases hy.eq_or_lt with h2ω | hlt2ω
      · refine eq_of_limit_pinnedBelowIn hE hi fun z hz => ?_
        rw [h2ω] at hz
        by_cases hzω : z < ω
        · have h1_lt : (ω : Ordinal.{0}) + ((0 + 1 : ℕ) : Ordinal.{0}) < y i := by
            rw [h2ω, show (ω : Ordinal.{0}) * 2 = ω + ω by
              rw [show (2 : Ordinal.{0}) = 1 + 1 from one_add_one_eq_two.symm, mul_add, mul_one]]
            exact (add_lt_add_iff_left ω).mpr (Ordinal.natCast_lt_omega0 1)
          refine ⟨ω + ((0 + 1 : ℕ) : Ordinal.{0}),
            hzω.trans (by simp), h1_lt,
            pinnedBelowIn_omega_add_succ 0 (h1_lt.trans hyi_lt_yn)⟩
        · have hz_ge : ω ≤ z := not_lt.mp hzω
          have hsub : ω + (z - ω) = z := Ordinal.add_sub_cancel_of_le hz_ge
          have hmul : (ω : Ordinal.{0}) * 2 = ω + ω := by
            rw [show (2 : Ordinal.{0}) = 1 + 1 from one_add_one_eq_two.symm, mul_add, mul_one]
          have hdiff_lt : z - ω < ω := by
            rw [← hsub, hmul] at hz
            exact (add_lt_add_iff_left ω).mp hz
          obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hdiff_lt
          have hb_lt : (ω : Ordinal.{0}) + ((m + 1 : ℕ) : Ordinal.{0}) < y i := by
            rw [h2ω, hmul]
            exact (add_lt_add_iff_left ω).mpr (Ordinal.natCast_lt_omega0 (m + 1))
          have hz_lt_b : z < (ω : Ordinal.{0}) + ((m + 1 : ℕ) : Ordinal.{0}) := by
            rw [← hsub, hm]
            exact (add_lt_add_iff_left ω).mpr (by exact_mod_cast Nat.lt_succ_self m)
          exact ⟨ω + ((m + 1 : ℕ) : Ordinal.{0}), hz_lt_b, hb_lt,
            pinnedBelowIn_omega_add_succ m (hb_lt.trans hyi_lt_yn)⟩
      · have hsub : ω + (y i - ω) = y i := Ordinal.add_sub_cancel_of_le hgtω.le
        have hmul : (ω : Ordinal.{0}) * 2 = ω + ω := by
          rw [show (2 : Ordinal.{0}) = 1 + 1 from one_add_one_eq_two.symm, mul_add, mul_one]
        have hdiff_lt : y i - ω < ω := by
          rw [← hsub, hmul] at hlt2ω
          exact (add_lt_add_iff_left ω).mp hlt2ω
        obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hdiff_lt
        cases m with
        | zero =>
          exfalso
          have : y i = ω := by simpa [hm] using hsub.symm
          exact (ne_of_gt hgtω) this
        | succ k =>
          have hyi_eq : y i = ω + ((k + 1 : ℕ) : Ordinal.{0}) := by rw [← hsub, hm]
          exact eq_of_pinnedBelowIn hE hi
            (hyi_eq ▸ pinnedBelowIn_omega_add_succ k (hyi_eq ▸ hyi_lt_yn))

/-- **Unconditional all-roof strict-movement lower bound on `Ordinal.{0}`:**
whenever `E n x y` moves an interior coordinate `i < n` (`x i < y i`), both `ω * 2 ≤ x i` and
`ω * 2 < y i`. -/
theorem ordinal_omega_mul_two_le_of_lt {n : ℕ} {x y : ℕ → Ordinal.{0}} (hE : E n x y)
    {i : ℕ} (hi : i < n) (hmove : x i < y i) :
    (ω : Ordinal.{0}) * 2 ≤ x i ∧ (ω : Ordinal.{0}) * 2 < y i := by
  have hy_gt : (ω : Ordinal.{0}) * 2 < y i := by
    by_contra! hle
    exact (ne_of_lt hmove) (ordinal_eq_of_le_omega_mul_two hE hi hle)
  have hx_ge : (ω : Ordinal.{0}) * 2 ≤ x i := by
    by_contra! hx_lt
    have hyi_lt_yn : y i < y n := hE.shape.right i n hi le_rfl
    have hmul : (ω : Ordinal.{0}) * 2 = ω + ω := by
      rw [show (2 : Ordinal.{0}) = 1 + 1 from one_add_one_eq_two.symm, mul_add, mul_one]
    by_cases hxω : x i < ω
    · have hb_lt_2ω : (ω : Ordinal.{0}) + ((0 + 1 : ℕ) : Ordinal.{0}) < (ω : Ordinal.{0}) * 2 := by
        rw [hmul]
        exact (add_lt_add_iff_left ω).mpr (Ordinal.natCast_lt_omega0 1)
      have hb_lt_yi : (ω : Ordinal.{0}) + ((0 + 1 : ℕ) : Ordinal.{0}) < y i := hb_lt_2ω.trans hy_gt
      have hxb : x i < (ω : Ordinal.{0}) + ((0 + 1 : ℕ) : Ordinal.{0}) :=
        hxω.trans (by simp)
      exact (not_lt_of_gt hxb) (lt_of_pinnedBelowIn hE hi hb_lt_yi
        (pinnedBelowIn_omega_add_succ 0 (hb_lt_yi.trans hyi_lt_yn)))
    · have hx_ge_ω : ω ≤ x i := not_lt.mp hxω
      have hsub : ω + (x i - ω) = x i := Ordinal.add_sub_cancel_of_le hx_ge_ω
      have hdiff_lt : x i - ω < ω := by
        rw [← hsub, hmul] at hx_lt
        exact (add_lt_add_iff_left ω).mp hx_lt
      obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hdiff_lt
      have hb_lt_2ω : (ω : Ordinal.{0}) + ((m + 1 : ℕ) : Ordinal.{0}) < (ω : Ordinal.{0}) * 2 := by
        rw [hmul]
        exact (add_lt_add_iff_left ω).mpr (Ordinal.natCast_lt_omega0 (m + 1))
      have hb_lt_yi : (ω : Ordinal.{0}) + ((m + 1 : ℕ) : Ordinal.{0}) < y i := hb_lt_2ω.trans hy_gt
      have hxb : x i < (ω : Ordinal.{0}) + ((m + 1 : ℕ) : Ordinal.{0}) := by
        rw [← hsub, hm]
        exact (add_lt_add_iff_left ω).mpr (by exact_mod_cast Nat.lt_succ_self m)
      exact (not_lt_of_gt hxb) (lt_of_pinnedBelowIn hE hi hb_lt_yi
        (pinnedBelowIn_omega_add_succ m (hb_lt_yi.trans hyi_lt_yn)))
  exact ⟨hx_ge, hy_gt⟩

end AllRoofOmegaMulTwo

/-! ### 6. `R1Calculator` checks below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator in
/-- Kernel-verified `R1Calculator` checks at `ω`, `ω + 1`, `ω · 2`, and `ω · 2 + 1`. -/
theorem r1check_omega_mul_two_boundary :
    let oOne := ONote.oadd 0 1 0
    let oTwo := ONote.oadd 0 2 0
    let oOmega := ONote.oadd oOne 1 0
    let oOmegaAdd1 := ONote.oadd oOne 1 oOne
    let oOmegaAdd2 := ONote.oadd oOne 1 oTwo
    let oOmegaMul2 := ONote.oadd oOne 2 0
    let oOmegaMul2Add1 := ONote.oadd oOne 2 oOne
    let oOmegaMul2Add2 := ONote.oadd oOne 2 oTwo
    endpoint oOmega = oOmegaAdd1 ∧
    endpoint oOmegaAdd1 = oOmegaAdd1 ∧
    endpoint oOmegaMul2 = oOmegaMul2Add1 ∧
    endpoint oOmegaMul2Add1 = oOmegaMul2Add1 ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaAdd1, by decide⟩ = true ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaAdd2, by decide⟩ = false ∧
    intervalCheck ⟨oOmegaMul2, by decide⟩ ⟨oOmegaMul2Add1, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaMul2, by decide⟩ ⟨oOmegaMul2Add2, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.JointPinsGlobalNoMove

#print axioms LogicUnity.CrossRepo.JointPinsGlobalNoMove.pinnedBelow_succ
#print axioms LogicUnity.CrossRepo.JointPinsGlobalNoMove.pinnedBelowIn_succ
#print axioms LogicUnity.CrossRepo.JointPinsGlobalNoMove.pinnedBelow_add_nat
#print axioms LogicUnity.CrossRepo.JointPinsGlobalNoMove.lt_of_pinnedBelowIn
#print axioms LogicUnity.CrossRepo.JointPinsGlobalNoMove.eq_of_pinnedBelowIn
#print axioms LogicUnity.CrossRepo.JointPinsGlobalNoMove.eq_of_limit_pinnedBelowIn
#print axioms LogicUnity.CrossRepo.JointPinsGlobalNoMove.not_move_to_min1E_of_reach
#print axioms LogicUnity.CrossRepo.JointPinsGlobalNoMove.eq_of_min1E_limit_pinned_succ
#print axioms LogicUnity.CrossRepo.JointPinsGlobalNoMove.pinnedBelow_imp_pinnedBelowIn_coordMinBound
#print axioms LogicUnity.CrossRepo.JointPinsGlobalNoMove.eq_of_pinnedBelow_of_coordMinBound_le
#print axioms LogicUnity.CrossRepo.JointPinsGlobalNoMove.lt_of_pinnedBelow_of_coordMinBound_le
#print axioms LogicUnity.CrossRepo.JointPinsGlobalNoMove.eq_of_pinnedDown_no_covBy_of_coordMinBound_le
#print axioms LogicUnity.CrossRepo.JointPinsGlobalNoMove.eq_of_pinnedBelow_of_coreLimit_le
#print axioms LogicUnity.CrossRepo.JointPinsGlobalNoMove.exists_least_unpinned_of_coordMinBound_lt_coreLimit
#print axioms LogicUnity.CrossRepo.JointPinsGlobalNoMove.exists_least_unpinned_ordinal_of_coordMinBound_lt_coreLimit
#print axioms LogicUnity.CrossRepo.JointPinsGlobalNoMove.ordinal_eq_of_le_omega_mul_two
#print axioms LogicUnity.CrossRepo.JointPinsGlobalNoMove.ordinal_omega_mul_two_le_of_lt
#print axioms LogicUnity.CrossRepo.JointPinsGlobalNoMove.r1check_omega_mul_two_boundary
