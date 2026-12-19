import LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
import LogicUnity.CrossRepo.JointPinsStageTwoTest
import R1Calculator.Correctness

/-!
# JOINTPINS (`E`-side): Full Sliding Trichotomy, Exact Pin-Trap Equivalences,
# and Universal Finite-Image Collapse

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `E`-side `S_E = C_E`)
unconditionally in ZFC (no normal measure, no large-cardinal hypothesis).

Generalizes both `JointPinsLaneTwoSidedPin` (A-R1613) and the successor-interval analysis to
arbitrary failing parameters `p` (both limits and successors, without assuming `LowerPinBelow`):

1. **Finite positive copies (`PosCopy a p F f`) and diagram extraction (`diagDemand`):**
   - `exists_posCopy`, `not_fixedParam_iff_forcedNe`.
   - `lowerPinBelow_iff_forcedGt`: at any failing `p`, `LowerPinBelow a p` holds iff some finite
     test `B ∋ p` forces `p < f p` for every `PosCopy a p B f`.
   - `upperPinBelow_iff_trapped_self`: at any failing `p`, `UpperPinBelow a p` holds iff
     `Trapped a p p` (`∃ W ∋ p, ∀ f, PosCopy a p W f → f p < p`), iff the least trap `d` equals `p`.

2. **Canonical least trap `d` (`p ≤ d ≤ a`) and full three-branch sliding trichotomy:**
   - `exists_leastTrap`, `upperPinBelow_iff_leastTrap_eq`.
   - **Downward sliding (`¬ LowerPinBelow a p`):** `p` is a limit (`limit_of_not_lowerPin`), and
     for every finite `F` and `t < p` there is `f` with `PosCopy a p F f` and `t < f p < p`
     (`slide_down_of_not_lowerPin`), copying any row touching `p` cofinally below `p` (`down_copy_row`).
   - **Upper sliding (`¬ UpperPinBelow a p`, i.e., `p < d ≤ a`):** `d` is a limit
     (`limit_of_lt_leastTrap`) without needing `LowerPinBelow`, every finite `F` slides into
     `(t, d)` keeping `F ∩ Iio d` below `d` (`slide_upper_of_lt_leastTrap`), every incoming row
     extends to `d` (`extend_row_to_trap`), any `e < p` reaching `p` reaches `d` and bounds
     `d ≤ M` for its greatest reach `M` (`trap_le_maxReach`), and any row crossing `p` forces
     `d < S_E` (`trap_lt_stageOne_of_cross`).
   - **Complete trichotomy (`sliding_trichotomy`, `leastFailParam_sliding_trichotomy`):**
     every failing `p` falls into exactly one of:
     (1) pure downward-sliding limit (`UpperPinBelow ∧ ¬ LowerPinBelow`, `d = p`),
     (2) pure upper-sliding interval (`LowerPinBelow ∧ ¬ UpperPinBelow`, `p < d ≤ a`), or
     (3) bilateral sliding (`¬ LowerPinBelow ∧ ¬ UpperPinBelow`, `p < d ≤ a`, both `p` and `d`
     limits sliding in both directions).

3. **Universal infinite-image forcing and finite-image collapse:**
   - `infinite_images_of_not_fixedParam`: in all three cases, `{y | ∃ f, PosCopy a p F f ∧ f p = y}`
     is infinite for EVERY finite `F`.
   - `fixedParam_of_finite_images`: if SOME finite `F` has finitely many `PosCopy a p F` images of
     `p`, then `FixedParam a p` (unconditionally for any `p`, limit or successor).
   - `stageOne_eq_coreLimit_of_finite_images`: uniform finite-image tests below `S_E` imply `S_E = C_E`.

4. **`Ordinal.{0}` specialization and `R1Calculator` check below `ε₀`.**
-/

namespace LogicUnity.CrossRepo.JointPinsSlidingDichotomy

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin

set_option linter.unusedSectionVars false

universe u

section General

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- A finite positive `E`-copy of `F` below `a` fixing `F ∩ Iio p`. -/
structure PosCopy (a p : Ω) (F : Finset Ω) (f : Ω → Ω) : Prop where
  mono : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y
  fix : ∀ x ∈ F, x < p → f x = x
  bound : ∀ x ∈ F, f x < a
  keep : ∀ n x y, E n x y → (∀ i ≤ n, x i ∈ F ∧ y i ∈ F) → E n (f ∘ x) (f ∘ y)

theorem PosCopy.restrict {a p : Ω} {F G : Finset Ω} {f : Ω → Ω}
    (h : PosCopy a p G f) (sub : F ⊆ G) : PosCopy a p F f :=
  ⟨fun x hx y hy => h.mono x (sub hx) y (sub hy),
   fun x hx => h.fix x (sub hx),
   fun x hx => h.bound x (sub hx),
   fun n x y e mem => h.keep n x y e fun i hi => ⟨sub (mem i hi).1, sub (mem i hi).2⟩⟩

theorem PosCopy.comp {a p : Ω} {F : Finset Ω} {f g : Ω → Ω}
    (hf : PosCopy a p F f) (hg : PosCopy a p (F.image f) g) :
    PosCopy a p F (g ∘ f) := by
  have im (x) (hx : x ∈ F) := Finset.mem_image_of_mem f hx
  refine ⟨fun x hx y hy l => hg.mono _ (im x hx) _ (im y hy) (hf.mono x hx y hy l),
    ?_, fun x hx => hg.bound _ (im x hx), ?_⟩
  · intro x hx l
    have e := hf.fix x hx l
    simpa only [Function.comp_apply, e] using hg.fix _ (im x hx) (e.symm ▸ l : f x < p)
  · exact fun n x y e mem => hg.keep n _ _ (hf.keep n x y e mem) fun i hi =>
      ⟨im _ (mem i hi).1, im _ (mem i hi).2⟩

/-- Every finite set admits a `PosCopy a p` once all smaller parameters are fixed. -/
theorem exists_posCopy [NoMaxOrder Ω] {a p : Ω}
    (hprev : ∀ q < p, FixedParam a q) (hne : ∃ q, q < p) (F : Finset Ω) :
    ∃ f, PosCopy a p F f := by
  classical
  obtain ⟨q₀, hq₀⟩ := hne
  let G := insert q₀ (insert a F)
  have sub : F ⊆ G := fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have ha : a ∈ G := by simp [G]
  let L := G.filter (· < p)
  have hL : L.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨by simp [G], hq₀⟩⟩
  let q := L.max' hL
  have hq : q < p := (Finset.mem_filter.mp (L.max'_mem hL)).2
  have ne : G.Nonempty := ⟨a, ha⟩
  obtain ⟨b, hb⟩ := exists_gt (G.max' ne)
  have low (x) (hx : x ∈ G) := (G.le_max' x hx).trans_lt hb
  obtain ⟨f, r⟩ := (hprev q hq b (low a ha).le).respond G low
  refine ⟨f, PosCopy.restrict (G := G) ⟨r.mono, ?_, r.bound, r.keep⟩ sub⟩
  intro x hx l
  have hxq : x ≤ q := L.le_max' x (Finset.mem_filter.mpr ⟨hx, l⟩)
  rcases hxq.lt_or_eq with lt | eq
  · exact r.fix x hx lt
  · subst x
    exact r.pin 0 (by decide) hx

/-- Some finite test forces `f p ≠ p` on every `PosCopy a p`. -/
def ForcedNe (a p : Ω) : Prop :=
  ∃ B : Finset Ω, p ∈ B ∧ ∀ f, PosCopy a p B f → f p ≠ p

/-- Some finite test forces `p < f p` on every `PosCopy a p`. -/
def ForcedGt (a p : Ω) : Prop :=
  ∃ B : Finset Ω, p ∈ B ∧ ∀ f, PosCopy a p B f → p < f p

/-- Some finite test forces `f p < z` on every `PosCopy a p`. -/
def Trapped (a p z : Ω) : Prop :=
  ∃ W : Finset Ω, p ∈ W ∧ ∀ f, PosCopy a p W f → f p < z

/-- `FixedParam a p` fails iff some finite test forces `f p ≠ p`. -/
theorem not_fixedParam_iff_forcedNe [NoMaxOrder Ω] {a p : Ω} (hpa : p < a) :
    ¬ FixedParam a p ↔ ForcedNe a p := by
  classical
  constructor
  · intro hbad
    by_contra h
    unfold ForcedNe at h
    push Not at h
    apply hbad
    intro b hab
    refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
    · intro i j hij hj
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      exact hpa
    · intro i j hij hj
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      exact hpa.trans_le hab
    · rintro (_ | i) hi
      exacts [le_rfl, hab]
    · obtain ⟨f, hf, hfp⟩ := h (insert p F) (Finset.mem_insert_self _ _)
      have r := hf.restrict (Finset.subset_insert _ _)
      refine ⟨f, r.mono, r.fix, ?_, r.bound, r.keep⟩
      rintro (_ | i) hi hy
      · simpa [cons] using hfp
      · exact absurd (by simpa [cons] using low _ hy) (lt_irrefl b)
  · rintro ⟨B, hpB, hneB⟩ hfix
    have hBne : (insert a B).Nonempty := ⟨a, Finset.mem_insert_self _ _⟩
    obtain ⟨b, hb⟩ := exists_gt ((insert a B).max' hBne)
    have low : ∀ x ∈ insert a B, x < b := fun x hx =>
      ((insert a B).le_max' x hx).trans_lt hb
    have hab : a ≤ b := (low a (Finset.mem_insert_self _ _)).le
    have lowB : ∀ x ∈ B, x < b := fun x hx => low x (Finset.mem_insert_of_mem hx)
    obtain ⟨f, r⟩ := (hfix b hab).respond B (by simpa [cons] using lowB)
    have hf : PosCopy a p B f := ⟨r.mono, fun x hx l => r.fix x hx (by simpa [cons] using l),
      fun x hx => by simpa [cons] using r.bound x hx, r.keep⟩
    have hfp : f p = p := by simpa [cons] using r.pin 0 (Nat.zero_le _) (by simpa [cons] using hpB)
    exact hneB f hf hfp

/-! ### Exact diagram-demand extraction from any finite test `B ∋ p` -/

/-- Any finite test `B ∋ p` induces a parameterized positive demand `Q` over `< p` whose
realizations below `a` correspond directly to `PosCopy a p B f` maps. -/
theorem exists_diagDemand_of_finset {a p : Ω} (B : Finset Ω) (hpB : p ∈ B) :
    ∃ (k : ℕ) (Q : ParamDemand p (k + 1)) (i₀ : Fin (k + 1)),
      (∃ v, RealizesParam Q v ∧ v i₀ = p) ∧
      ∀ w, RealizesParam Q w → (∀ j, w j < a) →
        ∃ f, PosCopy a p B f ∧ f p = w i₀ := by
  classical
  have hcard : 0 < B.card := Finset.card_pos.mpr ⟨p, hpB⟩
  let k : ℕ := B.card - 1
  have hk : B.card = k + 1 := (Nat.sub_add_cancel hcard).symm
  let emb : Fin (k + 1) ↪o Ω := B.orderEmbOfFin hk
  let v : Fin (k + 1) → Ω := fun j => emb j
  have hv_mem : ∀ j, v j ∈ B := fun j => Finset.orderEmbOfFin_mem B hk j
  have hv_surj : ∀ x ∈ B, ∃ j, v j = x := by
    intro x hx
    have hmem : x ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    exact hmem
  obtain ⟨i₀, hi₀⟩ := hv_surj p hpB
  let params : Fin (k + 1) → Option (Set.Iio p) :=
    fun j => if h : v j < p then some ⟨v j, h⟩ else none
  let rows : PosDemand (k + 1) :=
    Finset.univ.filter fun r : RowReq (k + 1) =>
      E r.1.1 (padIdx v (v 0) r.2.1) (padIdx v (v 0) r.2.2)
  let Q : ParamDemand p (k + 1) := (params, rows)
  refine ⟨k, Q, i₀, ⟨v, ⟨⟨emb.strictMono, fun r hr => (Finset.mem_filter.mp hr).2⟩, ?_⟩, hi₀⟩, ?_⟩
  · intro j r hj
    simp only [Q, params] at hj
    split_ifs at hj with hlt
    simp only [Option.some.injEq] at hj
    subst hj
    rfl
  · intro w hw hwa
    let f : Ω → Ω := fun x =>
      if hx : ∃ j, v j = x then w (Classical.choose hx) else x
    have hf_v : ∀ j, f (v j) = w j := by
      intro j
      have hex : ∃ j', v j' = v j := ⟨j, rfl⟩
      simp only [f, dif_pos hex]
      have heq : Classical.choose hex = j := emb.injective (Classical.choose_spec hex)
      rw [heq]
    refine ⟨f, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨j₁, rfl⟩ := hv_surj x hx
      obtain ⟨j₂, rfl⟩ := hv_surj y hy
      rw [hf_v, hf_v]
      exact hw.1.1 (emb.strictMono.lt_iff_lt.mp hxy)
    · intro x hx hxp
      obtain ⟨j, rfl⟩ := hv_surj x hx
      rw [hf_v]
      exact hw.2 j ⟨v j, hxp⟩ (by simp [Q, params, hxp])
    · intro x hx
      obtain ⟨j, rfl⟩ := hv_surj x hx
      rw [hf_v]
      exact hwa j
    · intro n x y hE hmem
      have hidx : ∀ i (hi : i < n + 1), ∃ j, v j = x i := fun i hi =>
        hv_surj (x i) (hmem i (Nat.lt_succ_iff.mp hi)).1
      have hidxY : ∀ i (hi : i < n + 1), ∃ j, v j = y i := fun i hi =>
        hv_surj (y i) (hmem i (Nat.lt_succ_iff.mp hi)).2
      let φ : Fin (n + 1) → Fin (k + 1) := fun i => Classical.choose (hidx i.1 i.2)
      let ψ : Fin (n + 1) → Fin (k + 1) := fun i => Classical.choose (hidxY i.1 i.2)
      have hφ : ∀ i : Fin (n + 1), v (φ i) = x i.1 := fun i => Classical.choose_spec (hidx i.1 i.2)
      have hψ : ∀ i : Fin (n + 1), v (ψ i) = y i.1 := fun i => Classical.choose_spec (hidxY i.1 i.2)
      have hφ_inj : Function.Injective φ := by
        intro i₁ i₂ heq
        have hv_eq : x i₁.1 = x i₂.1 := by rw [← hφ i₁, ← hφ i₂, heq]
        rcases lt_trichotomy i₁.1 i₂.1 with hlt | he | hgt
        · exact absurd hv_eq (ne_of_lt (hE.shape.left i₁.1 i₂.1 hlt (Nat.lt_succ_iff.mp i₂.2)))
        · exact Fin.ext he
        · exact absurd hv_eq.symm (ne_of_lt (hE.shape.left i₂.1 i₁.1 hgt (Nat.lt_succ_iff.mp i₁.2)))
      have hn_le : n + 1 ≤ k + 1 := by
        simpa using Fintype.card_le_of_injective φ hφ_inj
      have hn : n < k + 1 := Nat.lt_of_succ_le hn_le
      let r : RowReq (k + 1) := ⟨⟨n, hn⟩, (φ, ψ)⟩
      have hr : r ∈ Q.2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
        · have hi' : i < n + 1 := Nat.lt_succ_of_le hi
          simp only [r, padIdx, dif_pos hi']
          exact (hφ ⟨i, hi'⟩).symm
        · have hi' : i < n + 1 := Nat.lt_succ_of_le hi
          simp only [r, padIdx, dif_pos hi']
          exact (hψ ⟨i, hi'⟩).symm
      have hwE := hw.1.2 r hr
      refine hwE.congr (fun i hi => ?_) (fun i hi => ?_)
      · have hi' : i < n + 1 := Nat.lt_succ_of_le hi
        simp only [r, padIdx, dif_pos hi', Function.comp_apply]
        rw [← hφ ⟨i, hi'⟩, hf_v]
      · have hi' : i < n + 1 := Nat.lt_succ_of_le hi
        simp only [r, padIdx, dif_pos hi', Function.comp_apply]
        rw [← hψ ⟨i, hi'⟩, hf_v]
    · rw [← hi₀, hf_v]

/-- **Exact lower-pin equivalence at a failing parameter:**
`LowerPinBelow a p ↔ ForcedGt a p`. -/
theorem lowerPinBelow_iff_forcedGt [NoMaxOrder Ω] {a p : Ω}
    (hpa : p < a) (hbad : ¬ FixedParam a p) :
    LowerPinBelow a p ↔ ForcedGt a p := by
  classical
  constructor
  · rintro ⟨k, Q, i, ⟨v, hv, hvi⟩, hmin⟩
    obtain ⟨B, hpB, hneB⟩ := (not_fixedParam_iff_forcedNe hpa).mp hbad
    let G := B ∪ Finset.univ.image v
    have hBG : B ⊆ G := Finset.subset_union_left
    have hvG : ∀ j, v j ∈ G := fun j =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ j))
    refine ⟨G, hBG hpB, fun f hf => ?_⟩
    have hge : p ≤ f p := by
      have hreal := realizesParam_map hv hvG hf.mono hf.keep hf.fix
      have := hmin (f ∘ v) hreal (fun j => hf.bound _ (hvG j))
      simpa [Function.comp_apply, hvi] using this
    exact lt_of_le_of_ne hge (hneB f (hf.restrict hBG)).symm
  · rintro ⟨B, hpB, hgt⟩
    obtain ⟨k, Q, i₀, hv, hback⟩ := exists_diagDemand_of_finset (a := a) B hpB
    refine ⟨k, Q, i₀, hv, fun w hw hwa => ?_⟩
    obtain ⟨f, hf, hfp⟩ := hback w hw hwa
    rw [← hfp]
    exact (hgt f hf).le

/-- **Exact upper-pin equivalence at a failing parameter:**
`UpperPinBelow a p ↔ Trapped a p p`. -/
theorem upperPinBelow_iff_trapped_self [NoMaxOrder Ω] {a p : Ω}
    (hpa : p < a) (hbad : ¬ FixedParam a p) :
    UpperPinBelow a p ↔ Trapped a p p := by
  classical
  constructor
  · rintro ⟨k, Q, i, ⟨v, hv, hvi⟩, hmax⟩
    obtain ⟨B, hpB, hneB⟩ := (not_fixedParam_iff_forcedNe hpa).mp hbad
    let G := B ∪ Finset.univ.image v
    have hBG : B ⊆ G := Finset.subset_union_left
    have hvG : ∀ j, v j ∈ G := fun j =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ j))
    refine ⟨G, hBG hpB, fun f hf => ?_⟩
    have hle : f p ≤ p := by
      have hreal := realizesParam_map hv hvG hf.mono hf.keep hf.fix
      have := hmax (f ∘ v) hreal (fun j => hf.bound _ (hvG j))
      simpa [Function.comp_apply, hvi] using this
    exact lt_of_le_of_ne hle (hneB f (hf.restrict hBG))
  · rintro ⟨W, hpW, hlt⟩
    obtain ⟨k, Q, i₀, hv, hback⟩ := exists_diagDemand_of_finset (a := a) W hpW
    refine ⟨k, Q, i₀, hv, fun w hw hwa => ?_⟩
    obtain ⟨f, hf, hfp⟩ := hback w hw hwa
    rw [← hfp]
    exact (hlt f hf).le

/-! ### Canonical least trap `d` (`p ≤ d ≤ a`) -/

/-- No trap can lie strictly below `p` once copies exist. -/
theorem le_of_trapped [NoMaxOrder Ω] {a p z : Ω}
    (hprev : ∀ q < p, FixedParam a q) (hne : ∃ q, q < p)
    (ht : Trapped a p z) : p ≤ z := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨W, hpW, hcap⟩ := ht
  obtain ⟨f, hf⟩ := exists_posCopy hprev hne (insert z W)
  have hfz : f z = z := hf.fix z (Finset.mem_insert_self _ _) hlt
  have hmono : f z < f p := hf.mono z (Finset.mem_insert_self _ _) p
    (Finset.mem_insert_of_mem hpW) hlt
  have hfp : f p < z := hcap f (hf.restrict (Finset.subset_insert _ _))
  rw [hfz] at hmono
  exact lt_asymm hmono hfp

/-- Every `(a, p)` with `∀ q < p, FixedParam a q` has a unique least trap `d ∈ [p, a]`. -/
theorem exists_leastTrap [NoMaxOrder Ω] {a p : Ω}
    (hprev : ∀ q < p, FixedParam a q) (hne : ∃ q, q < p) :
    ∃ d, IsLeast {z | Trapped a p z} d ∧ p ≤ d ∧ d ≤ a := by
  have ha : Trapped a p a := ⟨{p}, by simp, fun _ hf => hf.bound p (by simp)⟩
  let S := {z | Trapped a p z}
  have hneS : S.Nonempty := ⟨a, ha⟩
  let d := wellFounded_lt.min S hneS
  have hd : IsLeast S d :=
    ⟨wellFounded_lt.min_mem S hneS, fun _ hz => not_lt.mp (wellFounded_lt.not_lt_min S hz)⟩
  exact ⟨d, hd, le_of_trapped hprev hne hd.1, hd.2 ha⟩

/-- At a failing parameter, `UpperPinBelow a p` holds iff the least trap equals `p`. -/
theorem upperPinBelow_iff_leastTrap_eq [NoMaxOrder Ω] {a p d : Ω}
    (hprev : ∀ q < p, FixedParam a q) (hne : ∃ q, q < p) (hpa : p < a)
    (hbad : ¬ FixedParam a p) (hd : IsLeast {z | Trapped a p z} d) :
    UpperPinBelow a p ↔ d = p := by
  rw [upperPinBelow_iff_trapped_self hpa hbad]
  constructor
  · intro ht
    exact le_antisymm (hd.2 ht) (le_of_trapped hprev hne hd.1)
  · rintro rfl
    exact hd.1

/-! ### Branch 1 & 3a: Downward sliding whenever `¬ LowerPinBelow a p` -/

/-- Whenever `p` is failing and not a lower pin below `a`, `p` slides strictly below `p` above
any `t < p` on any finite test `F`. -/
theorem slide_down_of_not_lowerPin [NoMaxOrder Ω] {a p : Ω}
    (hpa : p < a) (hbad : ¬ FixedParam a p) (hnl : ¬ LowerPinBelow a p)
    (F : Finset Ω) {t : Ω} (ht : t < p) :
    ∃ f, PosCopy a p F f ∧ t < f p ∧ f p < p := by
  classical
  have hnfg : ¬ ForcedGt a p := mt (lowerPinBelow_iff_forcedGt hpa hbad).mpr hnl
  obtain ⟨B, hpB, hneB⟩ := (not_fixedParam_iff_forcedNe hpa).mp hbad
  unfold ForcedGt at hnfg
  push Not at hnfg
  let G := insert t (F ∪ B)
  have hFG : F ⊆ G := fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  have hBG : B ⊆ G := fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
  obtain ⟨f, hf, hle⟩ := hnfg G (hBG hpB)
  have hfp_ne : f p ≠ p := hneB f (hf.restrict hBG)
  have hfp_lt : f p < p := lt_of_le_of_ne hle hfp_ne
  have hft : f t = t := hf.fix t (Finset.mem_insert_self _ _) ht
  have htfp : t < f p := hft ▸ hf.mono t (Finset.mem_insert_self _ _) p (hBG hpB) ht
  exact ⟨f, hf.restrict hFG, htfp, hfp_lt⟩

/-- Any failing parameter that is not a lower pin below `a` is a limit (no immediate predecessor). -/
theorem limit_of_not_lowerPin [NoMaxOrder Ω] {a p : Ω}
    (hpa : p < a) (hbad : ¬ FixedParam a p) (hnl : ¬ LowerPinBelow a p) :
    ∀ t < p, ∃ u, t < u ∧ u < p := by
  intro t ht
  obtain ⟨f, -, htfp, hfp⟩ := slide_down_of_not_lowerPin hpa hbad hnl ∅ ht
  exact ⟨f p, htfp, hfp⟩

/-- On the downward-sliding branch, every `E`-row with a coordinate equal to `p` has cofinally many
copies below `a` fixing all coordinates `< p` and sending `p` into `(t, p)`. -/
theorem down_copy_row [NoMaxOrder Ω] {a p : Ω}
    (hpa : p < a) (hbad : ¬ FixedParam a p) (hnl : ¬ LowerPinBelow a p)
    {n : ℕ} {x y : ℕ → Ω} (hE : E n x y) {t : Ω} (ht : t < p) :
    ∃ f, PosCopy a p (((Finset.range (n + 1)).image x) ∪ ((Finset.range (n + 1)).image y)) f ∧
      E n (f ∘ x) (f ∘ y) ∧ t < f p ∧ f p < p ∧ f (y n) < a := by
  classical
  let I := Finset.range (n + 1)
  let G := I.image x ∪ I.image y
  have hmem : ∀ i ≤ n, x i ∈ G ∧ y i ∈ G := fun i hi =>
    have hi' : i ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem x hi'),
     Finset.mem_union_right _ (Finset.mem_image_of_mem y hi')⟩
  obtain ⟨f, hf, htfp, hfp⟩ := slide_down_of_not_lowerPin hpa hbad hnl G ht
  exact ⟨f, hf, hf.keep n x y hE hmem, htfp, hfp, hf.bound _ (hmem n le_rfl).2⟩

/-! ### Branch 2 & 3b: Upper sliding whenever `¬ UpperPinBelow a p` (i.e., `p < d`) -/

theorem above_of_leastTrap {a p d : Ω} (hd : IsLeast {z | Trapped a p z} d)
    (F : Finset Ω) {t : Ω} (ht : t < d) :
    ∃ f, PosCopy a p F f ∧ t ≤ f p := by
  classical
  by_contra h
  push Not at h
  have htrap : Trapped a p t := ⟨insert p F, by simp, fun f hf =>
    h f (hf.restrict (Finset.subset_insert _ _))⟩
  exact (not_le.mpr ht) (hd.2 htrap)

/-- Every finite test `F` copies below `a` with `t ≤ g p` while keeping `F ∩ Iio d` below `d`. -/
theorem bounded_posCopy {a p d : Ω} (hd : IsLeast {z | Trapped a p z} d) (hp : p < d)
    (F : Finset Ω) {t : Ω} (ht : t < d) :
    ∃ g, PosCopy a p F g ∧ t ≤ g p ∧ ∀ x ∈ F, x < d → g x < d := by
  classical
  obtain ⟨W, hpW, hcap⟩ := hd.1
  let L := (insert p F).filter (· < d)
  have hneL : L.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨by simp, hp⟩⟩
  obtain ⟨f, hf, hr⟩ := above_of_leastTrap hd W (Finset.mem_filter.mp (L.max'_mem hneL)).2
  obtain ⟨g, hg, htg⟩ := above_of_leastTrap hd (F ∪ W.image f) ht
  have hgf : g (f p) < d := hcap _ (hf.comp (hg.restrict Finset.subset_union_right))
  refine ⟨g, hg.restrict Finset.subset_union_left, htg, ?_⟩
  intro x hx hxd
  have hxr : x ≤ f p :=
    (L.le_max' x (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hx, hxd⟩)).trans hr
  rcases hxr.lt_or_eq with lt | eq
  · exact (hg.mono x (Finset.mem_union_left _ hx) _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem f hpW)) lt).trans hgf
  · rw [eq]
    exact hgf

/-- Whenever `p < d` (i.e., `¬ UpperPinBelow a p`) and `p` is failing, `d` is ALWAYS a limit
(no `LowerPinBelow` hypothesis needed!). -/
theorem limit_of_lt_leastTrap [NoMaxOrder Ω] {a p d : Ω}
    (hpa : p < a) (hbad : ¬ FixedParam a p)
    (hd : IsLeast {z | Trapped a p z} d) (hpd : p < d) :
    ∀ t < d, ∃ u, t < u ∧ u < d := by
  classical
  obtain ⟨B, hpB, hneB⟩ := (not_fixedParam_iff_forcedNe hpa).mp hbad
  obtain ⟨W, hpW, hcap⟩ := hd.1
  obtain ⟨f, hf, hpf_le⟩ := above_of_leastTrap hd (B ∪ W) hpd
  have hfW : PosCopy a p W f := hf.restrict Finset.subset_union_right
  have hpf : p < f p := lt_of_le_of_ne hpf_le (hneB f (hf.restrict Finset.subset_union_left)).symm
  intro t ht
  obtain ⟨g, hg, htg⟩ := above_of_leastTrap hd (insert p (W.image f)) ht
  have hm := hg.mono p (by simp) (f p)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hpW)) hpf
  exact ⟨g (f p), htg.trans_lt hm, hcap _ (hfW.comp (hg.restrict (Finset.subset_insert _ _)))⟩

/-- Whenever `p < d` and `p` is failing, every finite `F` slides above any `t < d` while keeping
`F ∩ Iio d` strictly below `d`. -/
theorem slide_upper_of_lt_leastTrap [NoMaxOrder Ω] {a p d : Ω}
    (hpa : p < a) (hbad : ¬ FixedParam a p)
    (hd : IsLeast {z | Trapped a p z} d) (hpd : p < d)
    (F : Finset Ω) {t : Ω} (ht : t < d) :
    ∃ f, PosCopy a p F f ∧ t < f p ∧ f p < d ∧
      ∀ x ∈ F, p ≤ x → x < d → t < f x ∧ f x < d := by
  classical
  obtain ⟨u, htu, hud⟩ := limit_of_lt_leastTrap hpa hbad hd hpd t ht
  obtain ⟨f, hf, huf, hcap⟩ := bounded_posCopy hd hpd (insert p F) hud
  have hfp_lt : f p < d := hcap p (Finset.mem_insert_self _ _) hpd
  refine ⟨f, hf.restrict (Finset.subset_insert _ _), htu.trans_le huf, hfp_lt, ?_⟩
  intro x hx hpx hxd
  have hmem : x ∈ insert p F := Finset.mem_insert_of_mem hx
  refine ⟨?_, hcap x hmem hxd⟩
  rcases hpx.eq_or_lt with rfl | lt
  · exact htu.trans_le huf
  · exact (htu.trans_le huf).trans (hf.mono p (Finset.mem_insert_self _ _) x hmem lt)

/-- Every incoming `E`-row crossing `p` at its roof extends directly to `d` (for any failing `p`
with `p < d`, whether or not `LowerPinBelow a p` holds). -/
theorem extend_row_to_trap [NoMaxOrder Ω] {a p d : Ω}
    (hpa : p < a) (hbad : ¬ FixedParam a p)
    (hd : IsLeast {z | Trapped a p z} d) (hpd : p < d)
    {n : ℕ} {x y : ℕ → Ω} (hE : E n x y)
    (hlow : x n < p) (hprevY : ∀ i < n, y i < p) (hhigh : p ≤ y n) :
    E n x (Function.update y n d) := by
  classical
  have hyu (i) (hi : i < n) : Function.update y n d i = y i :=
    Function.update_of_ne hi.ne _ _
  refine unfold_E.mpr ⟨⟨hE.shape.left, ?_, ?_⟩, fun F hF => ?_⟩
  · intro i j hij hj
    rw [hyu i (hij.trans_le hj)]
    rcases hj.eq_or_lt with rfl | lt
    · rw [Function.update_self]
      exact (hprevY i hij).trans hpd
    · rw [hyu j lt]
      exact hE.shape.right i j hij hj
  · intro i hi
    rcases hi.eq_or_lt with rfl | lt
    · rw [Function.update_self]
      exact (hlow.trans hpd).le
    · rw [hyu i lt]
      exact hE.shape.le i hi
  · rw [Function.update_self] at hF
    let I := Finset.range (n + 1)
    let G := insert p (I.image x ∪ I.image y)
    have hmem (i) (hi : i ≤ n) : x i ∈ G ∧ y i ∈ G := by
      have hi' : i ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem x hi')),
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem y hi'))⟩
    have hneF : (insert p F).Nonempty := ⟨p, by simp⟩
    have hltF : ∀ t ∈ insert p F, t < d := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | hmemF
      exacts [hpd, hF t hmemF]
    obtain ⟨f, hf, htfp, -, -⟩ :=
      slide_upper_of_lt_leastTrap hpa hbad hd hpd G (hltF _ ((insert p F).max'_mem hneF))
    have hpG : p ∈ G := Finset.mem_insert_self _ _
    have hpy : f p ≤ f (y n) := by
      rcases hhigh.eq_or_lt with eq | l
      · rw [eq]
      · exact (hf.mono p hpG _ (hmem n le_rfl).2 l).le
    have hfx (i) (hi : i ≤ n) : (f ∘ x) i = x i := by
      apply hf.fix _ (hmem i hi).1
      rcases hi.eq_or_lt with rfl | l
      · exact hlow
      · exact (hE.shape.left _ _ l le_rfl).trans hlow
    have hEf : E n x (f ∘ y) := (hf.keep n x y hE hmem).congr hfx (fun _ _ => rfl)
    obtain ⟨g, hg⟩ := hEf.respond F (fun t ht =>
      ((insert p F).le_max' t (Finset.mem_insert_of_mem ht)).trans_lt (htfp.trans_le hpy))
    refine ⟨g, hg.mono, hg.fix, ?_, hg.bound, hg.keep⟩
    intro i hi hm
    rcases hi.eq_or_lt with rfl | l
    · rw [Function.update_self] at hm
      exact absurd (hF d hm) (lt_irrefl _)
    · have heq : Function.update y n d i = (f ∘ y) i :=
        (hyu i l).trans (hf.fix _ (hmem i hi).2 (hprevY i l)).symm
      rw [heq] at hm ⊢
      exact hg.pin i hi hm

/-- If any `e < p` reaches `p` in width 0, then `e` reaches `d`, and `d` is bounded by the
greatest reach `M` of `e` (which always exists below `S_E`). -/
theorem trap_le_maxReach [NoMaxOrder Ω] {a p d e M : Ω}
    (hpa : p < a) (hbad : ¬ FixedParam a p)
    (hd : IsLeast {z | Trapped a p z} d) (hpd : p < d)
    (hep : e < p) (hR : Reach e p) (hM : IsGreatest {z | Reach e z} M) :
    Reach e d ∧ d ≤ M := by
  have hEd : E 0 (fun _ => e) (Function.update (fun _ => p) 0 d) :=
    extend_row_to_trap hpa hbad hd hpd hR hep (fun _ hi => absurd hi (Nat.not_lt_zero _)) le_rfl
  have hRd : Reach e d := hEd.congr (fun _ _ => rfl) (fun i hi => by
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    simp [Function.update])
  exact ⟨hRd, hM.2 hRd⟩

/-- At `a = S_E`, if ANY coordinate of ANY row crosses `p` and `p < d`, then `d < S_E`. -/
theorem trap_lt_stageOne_of_cross (reg : OmegaRegular Ω) {p d : Ω}
    (hpa : p < (iterCore reg 1).1) (hbad : ¬ FixedParam (iterCore reg 1).1 p)
    (hd : IsLeast {z | Trapped (iterCore reg 1).1 p z} d) (hpd : p < d)
    {n : ℕ} {x y : ℕ → Ω} (hE : E n x y) {i : ℕ} (hi : i ≤ n)
    (hx : x i < p) (hy : p ≤ y i) :
    d < (iterCore reg 1).1 := by
  classical
  haveI := reg.noMaxOrder
  have hex : ∃ j, p ≤ y j := ⟨i, hy⟩
  let j := Nat.find hex
  have hji : j ≤ i := Nat.find_min' hex hy
  have hxj : x j < p := by
    rcases hji.eq_or_lt with eq | lt
    · rwa [eq]
    · exact (hE.shape.left j i lt hi).trans hx
  have hEj : E j x y := hE.restrict (φ := id) (fun _ _ l _ => l) rfl (hji.trans hi)
  have hEd := extend_row_to_trap hpa hbad hd hpd hEj hxj
    (fun k hk => not_le.mp (Nat.find_min hex hk)) (Nat.find_spec hex)
  have hlt := (JointPinsStageTwoTest.E_lt_stageOne_iff reg hEd (i := j) le_rfl).mp
    (hxj.trans hpa)
  simpa using hlt

/-! ### Complete three-branch sliding trichotomy and universal finite-image collapse -/

/-- **Complete sliding trichotomy at any failing parameter `p` (limit or successor):**
with `d` the unique least trap (`p ≤ d ≤ a`), exactly one of three regimes holds:
1. Pure downward-sliding limit (`UpperPinBelow a p ∧ ¬ LowerPinBelow a p ∧ d = p`);
2. Pure upper-sliding interval (`LowerPinBelow a p ∧ ¬ UpperPinBelow a p ∧ p < d`);
3. Bilateral sliding (`¬ LowerPinBelow a p ∧ ¬ UpperPinBelow a p ∧ p < d`), where BOTH `p` and `d`
   are limits and `p` slides both downward into `(t, p)` and upward into `(t, d)`. -/
theorem sliding_trichotomy [NoMaxOrder Ω] {a p : Ω}
    (hprev : ∀ q < p, FixedParam a q) (hne : ∃ q, q < p) (hpa : p < a)
    (hbad : ¬ FixedParam a p) :
    ∃ d, IsLeast {z | Trapped a p z} d ∧ p ≤ d ∧ d ≤ a ∧
      (  (UpperPinBelow a p ∧ ¬ LowerPinBelow a p ∧ d = p ∧
            (∀ t < p, ∃ u, t < u ∧ u < p) ∧
            (∀ F : Finset Ω, ∀ t < p, ∃ f, PosCopy a p F f ∧ t < f p ∧ f p < p))
       ∨ (LowerPinBelow a p ∧ ¬ UpperPinBelow a p ∧ p < d ∧
            (∀ t < d, ∃ u, t < u ∧ u < d) ∧
            (∀ F : Finset Ω, ∀ t < d, ∃ f, PosCopy a p F f ∧ t < f p ∧ f p < d ∧
              ∀ x ∈ F, p ≤ x → x < d → t < f x ∧ f x < d))
       ∨ (¬ LowerPinBelow a p ∧ ¬ UpperPinBelow a p ∧ p < d ∧
            (∀ t < p, ∃ u, t < u ∧ u < p) ∧
            (∀ t < d, ∃ u, t < u ∧ u < d) ∧
            (∀ F : Finset Ω, ∀ t < p, ∃ f, PosCopy a p F f ∧ t < f p ∧ f p < p) ∧
            (∀ F : Finset Ω, ∀ t < d, ∃ f, PosCopy a p F f ∧ t < f p ∧ f p < d ∧
              ∀ x ∈ F, p ≤ x → x < d → t < f x ∧ f x < d)) ) := by
  obtain ⟨d, hd, hpd_le, hda⟩ := exists_leastTrap hprev hne
  refine ⟨d, hd, hpd_le, hda, ?_⟩
  by_cases hU : UpperPinBelow a p
  · have hnl : ¬ LowerPinBelow a p := fun hL =>
      hbad (fixedParam_of_twoSidedPin hprev hpa hne hL hU)
    have hdp : d = p := (upperPinBelow_iff_leastTrap_eq hprev hne hpa hbad hd).mp hU
    exact Or.inl ⟨hU, hnl, hdp,
      limit_of_not_lowerPin hpa hbad hnl,
      fun F t ht => slide_down_of_not_lowerPin hpa hbad hnl F ht⟩
  · have hpd : p < d := lt_of_le_of_ne hpd_le
      (Ne.symm (mt (upperPinBelow_iff_leastTrap_eq hprev hne hpa hbad hd).mpr hU))
    by_cases hL : LowerPinBelow a p
    · exact Or.inr (Or.inl ⟨hL, hU, hpd,
        limit_of_lt_leastTrap hpa hbad hd hpd,
        fun F t ht => slide_upper_of_lt_leastTrap hpa hbad hd hpd F ht⟩)
    · exact Or.inr (Or.inr ⟨hL, hU, hpd,
        limit_of_not_lowerPin hpa hbad hL,
        limit_of_lt_leastTrap hpa hbad hd hpd,
        fun F t ht => slide_down_of_not_lowerPin hpa hbad hL F ht,
        fun F t ht => slide_upper_of_lt_leastTrap hpa hbad hd hpd F ht⟩)

/-- Specialization of the full sliding trichotomy to `p* = leastFailParam reg gap` at `S_E < C_E`. -/
theorem leastFailParam_sliding_trichotomy (reg : OmegaRegular Ω)
    (gap : (iterCore reg 1).1 < coreLimit reg) :
    let a := (iterCore reg 1).1
    let p := leastFailParam reg gap
    ∃ d, IsLeast {z | Trapped a p z} d ∧ p ≤ d ∧ d ≤ a ∧
      (  (UpperPinBelow a p ∧ ¬ LowerPinBelow a p ∧ d = p ∧
            (∀ t < p, ∃ u, t < u ∧ u < p) ∧
            (∀ F : Finset Ω, ∀ t < p, ∃ f, PosCopy a p F f ∧ t < f p ∧ f p < p))
       ∨ (LowerPinBelow a p ∧ ¬ UpperPinBelow a p ∧ p < d ∧
            (∀ t < d, ∃ u, t < u ∧ u < d) ∧
            (∀ F : Finset Ω, ∀ t < d, ∃ f, PosCopy a p F f ∧ t < f p ∧ f p < d ∧
              ∀ x ∈ F, p ≤ x → x < d → t < f x ∧ f x < d))
       ∨ (¬ LowerPinBelow a p ∧ ¬ UpperPinBelow a p ∧ p < d ∧
            (∀ t < p, ∃ u, t < u ∧ u < p) ∧
            (∀ t < d, ∃ u, t < u ∧ u < d) ∧
            (∀ F : Finset Ω, ∀ t < p, ∃ f, PosCopy a p F f ∧ t < f p ∧ f p < p) ∧
            (∀ F : Finset Ω, ∀ t < d, ∃ f, PosCopy a p F f ∧ t < f p ∧ f p < d ∧
              ∀ x ∈ F, p ≤ x → x < d → t < f x ∧ f x < d)) ) := by
  haveI := reg.noMaxOrder
  exact sliding_trichotomy (fun _ hq => fixedParam_of_lt_leastFailParam reg gap hq)
    ⟨_, botElem_lt_leastFailParam reg gap⟩ (leastFailParam_lt_stageOne reg gap)
    (leastFailParam_not_fixedParam reg gap)

/-- **Universal infinite-image forcing:** if `p` is failing (limit or successor), then for EVERY
finite test `F`, the set of possible images `{y | ∃ f, PosCopy a p F f ∧ f p = y}` is infinite. -/
theorem infinite_images_of_not_fixedParam [NoMaxOrder Ω] {a p : Ω}
    (hprev : ∀ q < p, FixedParam a q) (hne : ∃ q, q < p) (hpa : p < a)
    (hbad : ¬ FixedParam a p) (F : Finset Ω) :
    Set.Infinite {y : Ω | ∃ f, PosCopy a p F f ∧ f p = y} := by
  classical
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨d, hd, hpd_le, -, htri⟩ := sliding_trichotomy hprev ⟨q₀, hq₀⟩ hpa hbad
  intro hfin
  let S : Finset Ω := hfin.toFinset
  have hmemS : ∀ f, PosCopy a p F f → f p ∈ S := fun f hf =>
    hfin.mem_toFinset.mpr ⟨f, hf, rfl⟩
  rcases htri with ⟨-, -, -, -, hdown⟩ | ⟨-, -, hpd, -, hup⟩ | ⟨-, -, hpd, -, -, -, hup⟩
  · let L := (insert q₀ S).filter (· < p)
    have hneL : L.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hq₀⟩⟩
    obtain ⟨f, hf, htfp, hfp⟩ := hdown F (L.max' hneL) (Finset.mem_filter.mp (L.max'_mem hneL)).2
    have hle : f p ≤ L.max' hneL :=
      L.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (hmemS f hf), hfp⟩)
    exact (not_le.mpr htfp) hle
  · let L := (insert p S).filter (· < d)
    have hneL : L.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hpd⟩⟩
    obtain ⟨f, hf, htfp, hfp, -⟩ := hup F (L.max' hneL) (Finset.mem_filter.mp (L.max'_mem hneL)).2
    have hle : f p ≤ L.max' hneL :=
      L.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (hmemS f hf), hfp⟩)
    exact (not_le.mpr htfp) hle
  · let L := (insert p S).filter (· < d)
    have hneL : L.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hpd⟩⟩
    obtain ⟨f, hf, htfp, hfp, -⟩ := hup F (L.max' hneL) (Finset.mem_filter.mp (L.max'_mem hneL)).2
    have hle : f p ≤ L.max' hneL :=
      L.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (hmemS f hf), hfp⟩)
    exact (not_le.mpr htfp) hle

/-- **Universal finite-image collapse for a single parameter (limit or successor):**
if all smaller parameters are fixed and SOME finite test `F` has finitely many `PosCopy a p F`
images of `p`, then `FixedParam a p`. -/
theorem fixedParam_of_finite_images [NoMaxOrder Ω] {a p : Ω}
    (hprev : ∀ q < p, FixedParam a q) (hne : ∃ q, q < p) (hpa : p < a)
    (F : Finset Ω) (hfin : Set.Finite {y : Ω | ∃ f, PosCopy a p F f ∧ f p = y}) :
    FixedParam a p := by
  by_contra hbad
  exact infinite_images_of_not_fixedParam hprev hne hpa hbad F hfin

/-- **Conditional global collapse `S_E = C_E` from finite-image tests:**
if every `p ∈ (⊥, S_E)` with all smaller parameters fixed admits a finite test `F` with finitely
many `PosCopy S_E p F` images of `p`, then `S_E = C_E`. -/
theorem stageOne_eq_coreLimit_of_finite_images (reg : OmegaRegular Ω)
    (hfin : ∀ p, botElem reg < p → p < (iterCore reg 1).1 →
      (∀ q < p, FixedParam (iterCore reg 1).1 q) →
      ∃ F : Finset Ω, Set.Finite {y : Ω | ∃ f, PosCopy (iterCore reg 1).1 p F f ∧ f p = y}) :
    (iterCore reg 1).1 = coreLimit reg := by
  haveI := reg.noMaxOrder
  by_contra hne
  have gap : (iterCore reg 1).1 < coreLimit reg :=
    lt_of_le_of_ne (iterCore_le_core reg (coreLimit_isCore reg) 1) hne
  obtain ⟨F, hF⟩ := hfin _ (botElem_lt_leastFailParam reg gap) (leastFailParam_lt_stageOne reg gap)
    (fun _ hq => fixedParam_of_lt_leastFailParam reg gap hq)
  exact leastFailParam_not_fixedParam reg gap
    (fixedParam_of_finite_images (fun _ hq => fixedParam_of_lt_leastFailParam reg gap hq)
      ⟨_, botElem_lt_leastFailParam reg gap⟩ (leastFailParam_lt_stageOne reg gap) F hF)

end General

section OrdinalSpecialization

open Ordinal

/-- On `Ordinal.{0}`, if `S_E < C_E`, then `ω ^ 2 ≤ p* < S_E` and the full sliding trichotomy
holds with `Order.IsSuccLimit` for `p*` in cases (1)/(3) and for `d` in cases (2)/(3). -/
theorem leastFailParam_sliding_trichotomy_ordinal
    (gap : (iterCore ordinal_omegaRegular 1).1 < coreLimit ordinal_omegaRegular) :
    let a := (iterCore ordinal_omegaRegular 1).1
    let p := leastFailParam ordinal_omegaRegular gap
    (ω ^ (2 : Ordinal.{0}) : Ordinal.{0}) ≤ p ∧ p < a ∧
    ∃ d, IsLeast {z | Trapped a p z} d ∧ p ≤ d ∧ d ≤ a ∧
      (  (UpperPinBelow a p ∧ ¬ LowerPinBelow a p ∧ d = p ∧ Order.IsSuccLimit p)
       ∨ (LowerPinBelow a p ∧ ¬ UpperPinBelow a p ∧ p < d ∧ Order.IsSuccLimit d)
       ∨ (¬ LowerPinBelow a p ∧ ¬ UpperPinBelow a p ∧ p < d ∧
            Order.IsSuccLimit p ∧ Order.IsSuccLimit d) ) := by
  have hge : (ω ^ (2 : Ordinal.{0}) : Ordinal.{0}) ≤ leastFailParam ordinal_omegaRegular gap :=
    omega_sq_le_leastFailParam gap
  have hpa : leastFailParam ordinal_omegaRegular gap < (iterCore ordinal_omegaRegular 1).1 :=
    leastFailParam_lt_stageOne ordinal_omegaRegular gap
  have hpos_p : (0 : Ordinal.{0}) < leastFailParam ordinal_omegaRegular gap :=
    lt_of_lt_of_le (opow_pos (2 : Ordinal.{0}) omega0_pos) hge
  obtain ⟨d, hd, hpd_le, hda, htri⟩ := leastFailParam_sliding_trichotomy ordinal_omegaRegular gap
  have mkLim : ∀ x : Ordinal.{0}, (0 : Ordinal.{0}) < x →
      (∀ t < x, ∃ u, t < u ∧ u < x) → Order.IsSuccLimit x := by
    intro x hx0 hlim
    refine ⟨?_, ?_⟩
    · intro hmin
      exact not_lt.mpr (hmin hx0.le) hx0
    · intro y hy
      obtain ⟨u, hyu, hux⟩ := hlim y hy.lt
      exact hy.2 hyu hux
  refine ⟨hge, hpa, d, hd, hpd_le, hda, ?_⟩
  rcases htri with ⟨hU, hnl, hdp, hlimP, -⟩ | ⟨hL, hU, hpd, hlimD, -⟩ |
      ⟨hL, hU, hpd, hlimP, hlimD, -, -⟩
  · exact Or.inl ⟨hU, hnl, hdp, mkLim _ hpos_p hlimP⟩
  · exact Or.inr (Or.inl ⟨hL, hU, hpd, mkLim _ (hpos_p.trans hpd) hlimD⟩)
  · exact Or.inr (Or.inr ⟨hL, hU, hpd, mkLim _ hpos_p hlimP, mkLim _ (hpos_p.trans hpd) hlimD⟩)

end OrdinalSpecialization

section R1CalcChecks

open R1Calculator

private def oZero : ONote := ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oThree : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def oOmegaSq : ONote := ONote.oadd oTwo 1 oZero
private def oOmegaSqEnd : ONote := ONote.oadd oTwo 1 oTwo
private def oOmegaSqEndPlus : ONote := ONote.oadd oTwo 1 oThree

/-- `R1Calculator` kernel check (`by decide`) corroborating the `ω^2` lower-bound landmark below
`ε₀`: `endpoint (ω^2) = ω^2 + 2`, with `intervalCheck` true at `ω^2 + 2` and false at
`ω^2 + 3`. -/
theorem r1calc_sliding_trichotomy_check :
    endpoint oOmegaSq = oOmegaSqEnd ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqEnd, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqEndPlus, by decide⟩ = false := by
  decide

end R1CalcChecks

end LogicUnity.CrossRepo.JointPinsSlidingDichotomy

#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.PosCopy.restrict
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.PosCopy.comp
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.exists_posCopy
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.not_fixedParam_iff_forcedNe
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.exists_diagDemand_of_finset
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.lowerPinBelow_iff_forcedGt
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.upperPinBelow_iff_trapped_self
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.le_of_trapped
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.exists_leastTrap
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.upperPinBelow_iff_leastTrap_eq
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.slide_down_of_not_lowerPin
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.limit_of_not_lowerPin
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.down_copy_row
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.above_of_leastTrap
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.bounded_posCopy
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.limit_of_lt_leastTrap
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.slide_upper_of_lt_leastTrap
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.extend_row_to_trap
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.trap_le_maxReach
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.trap_lt_stageOne_of_cross
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.sliding_trichotomy
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.leastFailParam_sliding_trichotomy
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.infinite_images_of_not_fixedParam
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.fixedParam_of_finite_images
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.stageOne_eq_coreLimit_of_finite_images
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.leastFailParam_sliding_trichotomy_ordinal
#print axioms LogicUnity.CrossRepo.JointPinsSlidingDichotomy.r1calc_sliding_trichotomy_check
