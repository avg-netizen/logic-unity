import LogicUnity.CrossRepo.ImageCoreSignedRestart
import LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation
import R1Calculator.Correctness

/-!
# JOINTPINS + Stage-1 INVARIANCE (`I`-Side): Canonical Sliding Interval at `q ⋖ p_I*`,
# Limit Dichotomy, Non-Suitable `Fact` Extension, and Finite-Image Collapse

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS` + stage-1 `INVARIANCE`, signed `I`-side
`S_I = C_I` and positive `S_I^+ = C_I^+`) unconditionally in ZFC (no normal measure, no
large-cardinal hypothesis).

## Main results

1. **Abstract `CopyClass b q` engine (shared by signed `Covers` and positive `PosCovers`):**
   - `CopyClass.Trapped`, `CopyClass.exists_least_trap`, `CopyClass.le_of_trapped`,
     `CopyClass.trap_le_bound`, `CopyClass.above_of_least`, `CopyClass.bounded_copy`.
   - **Unconditional limit theorem (`CopyClass.limit_of_lt_trap`, `CopyClass.limit_of_eq_trap`):**
     whenever `C.ForcedNe` holds and `d` is the least trap (`q ≤ d ≤ b`), `d` is ALWAYS a limit
     (no immediate predecessor) — with ZERO lower-pin / `ForcedGe` hypothesis!
   - **Sharp sliding dichotomy (`CopyClass.sliding_dichotomy`):**
     either `d = q` (downward-sliding limit: every finite `F` copies below `b` fixing `< q` with
     `t < h q < q` for any `t < q`) or `q < d ≤ b` (upper-sliding limit interval `[q, d)`:
     every finite `F` copies below `b` fixing `< q` with `t < g q < d` and
     `∀ x ∈ F, x < d → g x < d`). Whenever `q` is a successor or satisfies `ForcedGe`,
     `d = q` is excluded and `q < d ≤ b` holds automatically.
   - **Universal infinite-image theorem (`CopyClass.infinite_images_of_forcedNe`):**
     in BOTH regimes, `{h q | C.hold F h}` is infinite for EVERY finite `F : Finset Ω`.

2. **Signed `ImageCore` (`Covers` / `S_I` / `C_I`) specialization:**
   - `signed_sliding_dichotomy`, `stageOneI_sliding_dichotomy`.
   - `covers_succ_of_finite_images`, `covers_succ_of_twoSided_signedPin`,
     `stageOneI_eq_leastCoreI_of_finite_images`.

3. **Non-suitable `SubtleOmega.Fact` extension to `d` and `¬ NoCrossingW d`:**
   - `extend_fact_of_posSlide`: any non-suitable `Fact (xs ++ [y]) l` with `∀ x ∈ xs, x < q` and
     `q ≤ y < d` extends to `Fact (xs ++ [d]) l`.
   - `not_noCrossingW_of_posSlide_fact`: if `l + 2 ≤ (xs ++ [y]).length`, then `¬ NoCrossingW d`.
   - Corollaries for both signed and positive upper-sliding intervals.

4. **Positive core (`PosCovers` / `S_I^+` / `C_I^+`) specialization:**
   - `pos_sliding_dichotomy`, `posStageOneI_sliding_dichotomy`,
     `posCovers_succ_of_finite_images`, `posStageOneI_eq_leastPosCoreI_of_finite_images`.

5. **`Ordinal.{0}` specializations (`Order.IsSuccLimit`, `ω^(ω + 1) ≤ q`) and `R1Calculator`
   kernel checks below `ε₀` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.ImageCoreSlidingInterval

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.ReflectionCompletion
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.ImageCoreStageOne
open LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse
open LogicUnity.CrossRepo.ImageCoreSignedRestart
open LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation
open Ordinal
open scoped Ordinal

set_option linter.unusedSectionVars false

universe u

local notation "Fct" => SubtleOmega.Fact
local notation "Shape" => ReflectionCompletion.ShapedFacts.Shape

/-! ### 1. Abstract `CopyClass` Engine -/

section CopyClassEngine

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- An abstract family of finite partial embeddings into `Iio b` fixing `Iio q`,
closed under subset restriction and composition, with existence on every finite set. -/
structure CopyClass (b q : Ω) where
  hold : Finset Ω → (Ω → Ω) → Prop
  mono : ∀ {F f}, hold F f → ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y
  fix : ∀ {F f}, hold F f → ∀ x ∈ F, x < q → f x = x
  bound : ∀ {F f}, hold F f → ∀ x ∈ F, f x < b
  restrict : ∀ {F G f}, hold G f → F ⊆ G → hold F f
  comp : ∀ {F f g}, hold F f → hold (F.image f) g → hold F (g ∘ f)
  exists_hold : ∀ F : Finset Ω, ∃ f, hold F f

namespace CopyClass

variable {b q d : Ω}

/-- One finite test containing `q` traps every copy's image of `q` strictly below `d`. -/
def Trapped (C : CopyClass b q) (d : Ω) : Prop :=
  ∃ F : Finset Ω, q ∈ F ∧ ∀ f, C.hold F f → f q < d

/-- One finite test containing `q` prevents `q` from being fixed. -/
def ForcedNe (C : CopyClass b q) : Prop :=
  ∃ F : Finset Ω, q ∈ F ∧ ∀ f, C.hold F f → f q ≠ q

/-- One finite test containing `q` forces `q ≤ f q`. -/
def ForcedGe (C : CopyClass b q) : Prop :=
  ∃ F : Finset Ω, q ∈ F ∧ ∀ f, C.hold F f → q ≤ f q

theorem trapped_bound (C : CopyClass b q) : C.Trapped b :=
  ⟨{q}, Finset.mem_singleton_self q, fun _ hf => C.bound hf q (Finset.mem_singleton_self q)⟩

theorem exists_least_trap (C : CopyClass b q) :
    ∃ d, IsLeast {z | C.Trapped z} d := by
  classical
  let S : Set Ω := {z | C.Trapped z}
  have hne : S.Nonempty := ⟨b, C.trapped_bound⟩
  refine ⟨wellFounded_lt.min S hne, wellFounded_lt.min_mem S hne, ?_⟩
  intro z hz
  exact not_lt.mp (wellFounded_lt.not_lt_min S hz)

theorem le_of_trapped (C : CopyClass b q) (ht : C.Trapped d) : q ≤ d := by
  classical
  by_contra hlt
  have hdq : d < q := not_le.mp hlt
  obtain ⟨F, hqF, hcap⟩ := ht
  obtain ⟨f, hf⟩ := C.exists_hold (insert d F)
  have hfd : f d = d := C.fix hf d (Finset.mem_insert_self d F) hdq
  have hmono : f d < f q :=
    C.mono hf d (Finset.mem_insert_self d F) q (Finset.mem_insert_of_mem hqF) hdq
  have hfq : f q < d := hcap f (C.restrict hf (Finset.subset_insert d F))
  exact (lt_asymm (hfd ▸ hmono) hfq)

theorem trap_le_bound (C : CopyClass b q) (hd : IsLeast {z | C.Trapped z} d) : d ≤ b :=
  hd.2 C.trapped_bound

theorem above_of_least (C : CopyClass b q) (hd : IsLeast {z | C.Trapped z} d)
    (F : Finset Ω) {t : Ω} (ht : t < d) :
    ∃ f, C.hold F f ∧ t ≤ f q := by
  classical
  by_contra hno
  push Not at hno
  have htrap : C.Trapped t :=
    ⟨insert q F, Finset.mem_insert_self q F, fun f hf =>
      hno f (C.restrict hf (Finset.subset_insert q F))⟩
  exact (not_le.mpr ht) (hd.2 htrap)

theorem bounded_copy (C : CopyClass b q) (hd : IsLeast {z | C.Trapped z} d)
    (hqd : q < d) (F : Finset Ω) {t : Ω} (ht : t < d) :
    ∃ g, C.hold F g ∧ t ≤ g q ∧ ∀ x ∈ F, x < d → g x < d := by
  classical
  obtain ⟨W, hqW, hcap⟩ := hd.1
  let L := (insert q F).filter (· < d)
  have hL : L.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_insert_self q F, hqd⟩⟩
  have hm_lt : L.max' hL < d := (Finset.mem_filter.mp (L.max'_mem hL)).2
  obtain ⟨f, hf, hmf⟩ := C.above_of_least hd W hm_lt
  obtain ⟨g, hg, htg⟩ := C.above_of_least hd (F ∪ W.image f) ht
  have hgf : g (f q) < d :=
    hcap (g ∘ f) (C.comp hf (C.restrict hg Finset.subset_union_right))
  refine ⟨g, C.restrict hg Finset.subset_union_left, htg, ?_⟩
  intro x hx hxd
  have hxL : x ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hx, hxd⟩
  have hxf : x ≤ f q := (L.le_max' x hxL).trans hmf
  rcases hxf.lt_or_eq with hlt | heq
  · exact (C.mono hg x (Finset.mem_union_left _ hx) (f q)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem f hqW)) hlt).trans hgf
  · simpa [heq] using hgf

theorem forcedGe_of_covBy (C : CopyClass b q) {q₀ : Ω} (hcov : q₀ ⋖ q) : C.ForcedGe := by
  classical
  refine ⟨{q₀, q}, by simp, fun f hf => ?_⟩
  have hfq0 : f q₀ = q₀ := C.fix hf q₀ (by simp) hcov.1
  have hlt : q₀ < f q := hfq0 ▸ C.mono hf q₀ (by simp) q (by simp) hcov.1
  by_contra hnot
  exact hcov.2 hlt (not_le.mp hnot)

theorem lt_trap_of_forcedGe (C : CopyClass b q) (hd : IsLeast {z | C.Trapped z} d)
    (hge : C.ForcedGe) : q < d := by
  classical
  refine lt_of_le_of_ne (C.le_of_trapped hd.1) ?_
  intro heq
  subst heq
  obtain ⟨W₁, hq₁, hcap⟩ := hd.1
  obtain ⟨W₂, hq₂, hlb⟩ := hge
  obtain ⟨f, hf⟩ := C.exists_hold (W₁ ∪ W₂)
  have h1 : f q < q := hcap f (C.restrict hf Finset.subset_union_left)
  have h2 : q ≤ f q := hlb f (C.restrict hf Finset.subset_union_right)
  exact not_lt_of_ge h2 h1

theorem limit_of_lt_trap (C : CopyClass b q) (hd : IsLeast {z | C.Trapped z} d)
    (hqd : q < d) (hne : C.ForcedNe) :
    ∀ t < d, ∃ u, t < u ∧ u < d := by
  classical
  obtain ⟨W, hqW, hcap⟩ := hd.1
  obtain ⟨W₀, hq₀, hneW⟩ := hne
  have hnot_cov : ¬ (q ⋖ d) := by
    intro hcov
    have htrapq : C.Trapped q := by
      refine ⟨W ∪ W₀, Finset.mem_union_left _ hqW, fun f hf => ?_⟩
      have hlt : f q < d := hcap f (C.restrict hf Finset.subset_union_left)
      have hne' : f q ≠ q := hneW f (C.restrict hf Finset.subset_union_right)
      have hle : f q ≤ q := by
        by_contra hgt
        exact hcov.2 (not_le.mp hgt) hlt
      exact lt_of_le_of_ne hle hne'
    exact not_lt_of_ge (hd.2 htrapq) hqd
  have hmid : ∃ r, q < r ∧ r < d := by
    by_contra hno
    push Not at hno
    exact hnot_cov ⟨hqd, fun r hqr hrd => not_lt_of_ge (hno r hqr) hrd⟩
  obtain ⟨r, hqr, hrd⟩ := hmid
  obtain ⟨f, hf, hrf⟩ := C.above_of_least hd W hrd
  have hqf : q < f q := hqr.trans_le hrf
  intro t ht
  obtain ⟨g, hg, htg⟩ := C.above_of_least hd (insert q (W.image f)) ht
  have hgf : g (f q) < d :=
    hcap (g ∘ f) (C.comp hf (C.restrict hg (Finset.subset_insert q _)))
  have hmono : g q < g (f q) :=
    C.mono hg q (Finset.mem_insert_self q _) (f q)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hqW)) hqf
  exact ⟨g (f q), htg.trans_lt hmono, hgf⟩

theorem slide_upper (C : CopyClass b q) (hd : IsLeast {z | C.Trapped z} d)
    (hqd : q < d) (hne : C.ForcedNe) (F : Finset Ω) {t : Ω} (ht : t < d) :
    ∃ g, C.hold F g ∧ t < g q ∧ ∀ x ∈ F, x < d → g x < d := by
  obtain ⟨u, htu, hud⟩ := C.limit_of_lt_trap hd hqd hne t ht
  obtain ⟨g, hg, hug, hbd⟩ := C.bounded_copy hd hqd F hud
  exact ⟨g, hg, htu.trans_le hug, hbd⟩

theorem limit_of_eq_trap (C : CopyClass b q) (htq : C.Trapped q) :
    ∀ t < q, ∃ u, t < u ∧ u < q := by
  classical
  obtain ⟨W, hqW, hcap⟩ := htq
  intro t ht
  obtain ⟨f, hf⟩ := C.exists_hold (insert t W)
  have hft : f t = t := C.fix hf t (Finset.mem_insert_self t W) ht
  have hmono : t < f q := hft ▸ C.mono hf t (Finset.mem_insert_self t W) q
    (Finset.mem_insert_of_mem hqW) ht
  have hfq : f q < q := hcap f (C.restrict hf (Finset.subset_insert t W))
  exact ⟨f q, hmono, hfq⟩

theorem slide_down (C : CopyClass b q) (htq : C.Trapped q) (F : Finset Ω) {t : Ω} (ht : t < q) :
    ∃ f, C.hold F f ∧ t < f q ∧ f q < q := by
  classical
  obtain ⟨W, hqW, hcap⟩ := htq
  obtain ⟨f, hf⟩ := C.exists_hold (insert t (W ∪ F))
  have hft : f t = t := C.fix hf t (Finset.mem_insert_self t _) ht
  have hq_mem : q ∈ insert t (W ∪ F) :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ hqW)
  have hmono : t < f q := hft ▸ C.mono hf t (Finset.mem_insert_self t _) q hq_mem ht
  have hfq : f q < q := hcap f (C.restrict hf (Finset.subset_union_left.trans (Finset.subset_insert t _)))
  exact ⟨f, C.restrict hf (Finset.subset_union_right.trans (Finset.subset_insert t _)), hmono, hfq⟩

/-- **Sharp Sliding Dichotomy** for any `CopyClass b q` with `ForcedNe`:
letting `d` be the least trap (`q ≤ d ≤ b`), `d` is always a limit, and either:
- `d = q` (downward-sliding limit), or
- `q < d` (upper-sliding limit interval `[q, d)`). -/
theorem sliding_dichotomy (C : CopyClass b q) (hne : C.ForcedNe) :
    ∃ d, IsLeast {z | C.Trapped z} d ∧ q ≤ d ∧ d ≤ b ∧
      (∀ t < d, ∃ u, t < u ∧ u < d) ∧
      ((d = q ∧ ∀ (F : Finset Ω) (t : Ω), t < q → ∃ f, C.hold F f ∧ t < f q ∧ f q < q) ∨
       (q < d ∧ ∀ (F : Finset Ω) (t : Ω), t < d →
         ∃ g, C.hold F g ∧ t < g q ∧ ∀ x ∈ F, x < d → g x < d)) := by
  obtain ⟨d, hd⟩ := C.exists_least_trap
  have hqd_le : q ≤ d := C.le_of_trapped hd.1
  have hdb : d ≤ b := C.trap_le_bound hd
  rcases hqd_le.eq_or_lt with heq | hqd
  · subst heq
    refine ⟨q, hd, le_rfl, hdb, C.limit_of_eq_trap hd.1, Or.inl ⟨rfl, ?_⟩⟩
    intro F t ht
    exact C.slide_down hd.1 F ht
  · refine ⟨d, hd, hqd.le, hdb, C.limit_of_lt_trap hd hqd hne, Or.inr ⟨hqd, ?_⟩⟩
    intro F t ht
    exact C.slide_upper hd hqd hne F ht

/-- **Universal Infinite-Image Theorem:** whenever `C.ForcedNe`, the set of possible images of `q`
under `C.hold F` is infinite for EVERY finite set `F`. -/
theorem infinite_images_of_forcedNe (C : CopyClass b q) (hne : C.ForcedNe) (F : Finset Ω) :
    {y : Ω | ∃ f, C.hold F f ∧ f q = y}.Infinite := by
  classical
  intro hfin
  let S : Set Ω := {y : Ω | ∃ f, C.hold F f ∧ f q = y}
  obtain ⟨d, hd, -, -, -, hcases⟩ := C.sliding_dichotomy hne
  rcases hcases with ⟨heq, hdown⟩ | ⟨hqd, hup⟩
  · -- Case `d = q`: `S ∩ Iio q` is nonempty and has no maximum.
    rw [heq] at hd
    obtain ⟨W, hqW, hcap⟩ := hd.1
    obtain ⟨f₀, hf₀⟩ := C.exists_hold (W ∪ F)
    have hmem0 : f₀ q ∈ S ∧ f₀ q < q :=
      ⟨⟨f₀, C.restrict hf₀ Finset.subset_union_right, rfl⟩,
       hcap f₀ (C.restrict hf₀ Finset.subset_union_left)⟩
    let L := hfin.toFinset.filter (· < q)
    have hLne : L.Nonempty :=
      ⟨f₀ q, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hfin).mpr hmem0.1, hmem0.2⟩⟩
    have hm_lt : L.max' hLne < q := (Finset.mem_filter.mp (L.max'_mem hLne)).2
    obtain ⟨f, hf, hmf, hfq⟩ := hdown F (L.max' hLne) hm_lt
    have hmem : f q ∈ L :=
      Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hfin).mpr ⟨f, hf, rfl⟩, hfq⟩
    exact not_lt_of_ge (L.le_max' (f q) hmem) hmf
  · -- Case `q < d`: `S ∩ Iio d` is nonempty and has no maximum.
    obtain ⟨g₀, hg₀, hqg₀, hbd₀⟩ := hup (insert q F) q hqd
    have hg₀d : g₀ q < d := hbd₀ q (Finset.mem_insert_self q F) hqd
    have hmem0 : g₀ q ∈ S ∧ g₀ q < d :=
      ⟨⟨g₀, C.restrict hg₀ (Finset.subset_insert q F), rfl⟩, hg₀d⟩
    let L := hfin.toFinset.filter (· < d)
    have hLne : L.Nonempty :=
      ⟨g₀ q, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hfin).mpr hmem0.1, hmem0.2⟩⟩
    have hm_lt : L.max' hLne < d := (Finset.mem_filter.mp (L.max'_mem hLne)).2
    obtain ⟨g, hg, hmg, hbd⟩ := hup (insert q F) (L.max' hLne) hm_lt
    have hgd : g q < d := hbd q (Finset.mem_insert_self q F) hqd
    have hmem : g q ∈ L :=
      Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset hfin).mpr ⟨g, C.restrict hg (Finset.subset_insert q F), rfl⟩, hgd⟩
    exact not_lt_of_ge (L.le_max' (g q) hmem) hmg

end CopyClass

end CopyClassEngine

/-! ### 2. Signed `ImageCore` (`Covers` / `S_I` / `C_I`) Specialization -/

section SignedImageCore

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `CopyClass` for signed `ImageCore.Copy` into `Iio b` fixing `Iio q`. -/
def signedCopyClass {b q : Ω} (hcov : Covers q b) : CopyClass b q where
  hold F f := Copy q F f ∧ ∀ x ∈ F, f x < b
  mono hf := hf.1.1
  fix hf := hf.1.2.1
  bound hf := hf.2
  restrict hf hsub := ⟨copy_mono_subset hf.1 hsub, fun x hx => hf.2 x (hsub hx)⟩
  comp {F f g} hf hg := by
    have him : ∀ x ∈ F, f x ∈ F.image f := fun x hx => Finset.mem_image_of_mem f hx
    refine ⟨⟨?_, ?_, ?_⟩, fun x hx => hg.2 (f x) (him x hx)⟩
    · intro x hx y hy hxy
      exact hg.1.1 (f x) (him x hx) (f y) (him y hy) (hf.1.1 x hx y hy hxy)
    · intro x hx hxq
      have hfx : f x = x := hf.1.2.1 x hx hxq
      simpa [Function.comp_apply, hfx] using hg.1.2.1 (f x) (him x hx) (hfx.symm ▸ hxq)
    · intro ys m hys
      have h1 := hf.1.2.2 ys m hys
      have h2 := hg.1.2.2 (ys.map f) m (fun z hz => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        exact him x (hys x hx))
      simpa [List.map_map] using h1.trans h2
  exists_hold := hcov

theorem signed_forcedNe_of_not_covers_covBy {b q p : Ω}
    (hqp : q ⋖ p) (hcov : Covers q b) (hncov : ¬ Covers p b) :
    (signedCopyClass hcov).ForcedNe := by
  classical
  by_contra hno
  unfold CopyClass.ForcedNe at hno
  push Not at hno
  apply hncov
  intro G
  obtain ⟨f, hf, hfq⟩ := hno (insert q G) (Finset.mem_insert_self q G)
  refine ⟨f, ⟨?_, ?_, ?_⟩, fun x hx => hf.2 x (Finset.mem_insert_of_mem hx)⟩
  · intro x hx y hy hxy
    exact hf.1.1 x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
  · intro x hx hxp
    have hxq : x ≤ q := by
      by_contra hgt
      exact hqp.2 (not_le.mp hgt) hxp
    rcases hxq.lt_or_eq with hlt | rfl
    · exact hf.1.2.1 x (Finset.mem_insert_of_mem hx) hlt
    · exact hfq
  · intro ys m hys
    exact hf.1.2.2 ys m (fun y hy => Finset.mem_insert_of_mem (hys y hy))

/-- **Signed Sliding Dichotomy** at any step `q ⋖ p` with `Covers q b` and `¬ Covers p b`. -/
theorem signed_sliding_dichotomy {b q p : Ω}
    (hqp : q ⋖ p) (hcov : Covers q b) (hncov : ¬ Covers p b) :
    ∃ d, IsLeast {z | (signedCopyClass hcov).Trapped z} d ∧ q ≤ d ∧ d ≤ b ∧
      (∀ t < d, ∃ u, t < u ∧ u < d) ∧
      ((d = q ∧ ∀ (F : Finset Ω) (t : Ω), t < q →
         ∃ h, Copy q F h ∧ (∀ x ∈ F, h x < b) ∧ t < h q ∧ h q < q) ∨
       (q < d ∧ ∀ (F : Finset Ω) (t : Ω), t < d →
         ∃ g, Copy q F g ∧ (∀ x ∈ F, g x < b) ∧ t < g q ∧ ∀ x ∈ F, x < d → g x < d)) := by
  simpa [signedCopyClass, and_assoc] using
    (signedCopyClass hcov).sliding_dichotomy (signed_forcedNe_of_not_covers_covBy hqp hcov hncov)

/-- **Stage-1 Signed Sliding Dichotomy:** whenever `S_I < C_I` in any `Reg` well-order,
the unique predecessor `q ⋖ p* < S_I` has a canonical limit `d` (`q ≤ d ≤ S_I`) satisfying the
sharp downward-sliding vs. upper-sliding dichotomy. -/
theorem stageOneI_sliding_dichotomy (reg : Reg Ω)
    (hlt : stageOneI reg < leastCoreI reg) :
    ∃ q p d : Ω, q ⋖ p ∧ p < stageOneI reg ∧
      Covers q (stageOneI reg) ∧ ¬ Covers p (stageOneI reg) ∧
      q ≤ d ∧ d ≤ stageOneI reg ∧
      (∀ t < d, ∃ u, t < u ∧ u < d) ∧
      ((d = q ∧ ∀ (F : Finset Ω) (t : Ω), t < q →
         ∃ h, Copy q F h ∧ (∀ x ∈ F, h x < stageOneI reg) ∧ t < h q ∧ h q < q) ∨
       (q < d ∧ ∀ (F : Finset Ω) (t : Ω), t < d →
         ∃ g, Copy q F g ∧ (∀ x ∈ F, g x < stageOneI reg) ∧ t < g q ∧
           ∀ x ∈ F, x < d → g x < d)) := by
  obtain ⟨q, p, hqp, hpS, hcov, hncov, -, -, -⟩ :=
    exists_least_failing_param_covBy_of_stageOneI_lt_leastCoreI reg hlt
  obtain ⟨d, -, hqd, hdS, hlim, hcases⟩ := signed_sliding_dichotomy hqp hcov hncov
  exact ⟨q, p, d, hqp, hpS, hcov, hncov, hqd, hdS, hlim, hcases⟩

/-- **Finite-Image Step Theorem (Signed):** if `q ⋖ p`, `Covers q b`, and SOME finite signed test
`F` restricts `{h q | Copy q F h ∧ ∀ x ∈ F, h x < b}` to a finite set, then `Covers p b`. -/
theorem covers_succ_of_finite_images {b q p : Ω}
    (hqp : q ⋖ p) (hcov : Covers q b)
    (hfin : ∃ F : Finset Ω, {y : Ω | ∃ h, Copy q F h ∧ (∀ x ∈ F, h x < b) ∧ h q = y}.Finite) :
    Covers p b := by
  by_contra hncov
  obtain ⟨F, hF⟩ := hfin
  have hF' : {y : Ω | ∃ f, (signedCopyClass hcov).hold F f ∧ f q = y}.Finite := by
    simpa [signedCopyClass, and_assoc] using hF
  exact (signedCopyClass hcov).infinite_images_of_forcedNe
    (signed_forcedNe_of_not_covers_covBy hqp hcov hncov) F hF'

/-- **Two-Sided Signed-Pin Step Theorem:** if `q ⋖ p`, `Covers q b`, and `q` is two-sided signed
pinned below `b` (`F₁` forces `q ≤ h q`, `F₂` forces `h q ≤ q`), then `Covers p b`. -/
theorem covers_succ_of_twoSided_signedPin {b q p : Ω}
    (hqp : q ⋖ p) (hcov : Covers q b)
    (hlo : ∃ F₁ : Finset Ω, ∀ h, Copy q F₁ h → (∀ x ∈ F₁, h x < b) → q ≤ h q)
    (hhi : ∃ F₂ : Finset Ω, ∀ h, Copy q F₂ h → (∀ x ∈ F₂, h x < b) → h q ≤ q) :
    Covers p b := by
  classical
  obtain ⟨F₁, hF₁⟩ := hlo
  obtain ⟨F₂, hF₂⟩ := hhi
  refine covers_succ_of_finite_images hqp hcov ⟨F₁ ∪ F₂, (Set.finite_singleton q).subset ?_⟩
  rintro y ⟨h, ch, hbd, rfl⟩
  have h1 : q ≤ h q := hF₁ h (copy_mono_subset ch Finset.subset_union_left)
    (fun x hx => hbd x (Finset.mem_union_left _ hx))
  have h2 : h q ≤ q := hF₂ h (copy_mono_subset ch Finset.subset_union_right)
    (fun x hx => hbd x (Finset.mem_union_right _ hx))
  exact Set.mem_singleton_iff.mpr (le_antisymm h2 h1)

/-- **Stage-1 Collapse from Finite Image Bounds (Signed):**
if every `q < S_I` with `Covers q S_I` admits some finite signed test `F` with only finitely many
possible images of `q` below `S_I`, then `S_I = C_I`. -/
theorem stageOneI_eq_leastCoreI_of_finite_images (reg : Reg Ω)
    (hfin : ∀ q < stageOneI reg, Covers q (stageOneI reg) →
      ∃ F : Finset Ω,
        {y : Ω | ∃ h, Copy q F h ∧ (∀ x ∈ F, h x < stageOneI reg) ∧ h q = y}.Finite) :
    stageOneI reg = leastCoreI reg := by
  by_contra hne
  have hlt : stageOneI reg < leastCoreI reg :=
    lt_of_le_of_ne (stageOneI_le_leastCoreI reg) hne
  obtain ⟨q, p, hqp, hpS, hcov, hncov, -, -, -⟩ :=
    exists_least_failing_param_covBy_of_stageOneI_lt_leastCoreI reg hlt
  exact hncov (covers_succ_of_finite_images hqp hcov (hfin q (hqp.lt.trans hpS) hcov))

end SignedImageCore

/-! ### 3. Non-Suitable `SubtleOmega.Fact` Extension to `d` and `¬ NoCrossingW d` -/

section FactExtension

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

private theorem refl_extend_of_posSlide {q d y : Ω} {xs : List Ω} {l : ℕ}
    (hqd : q < d)
    (hslide : ∀ (F : Finset Ω) (t : Ω), t < d →
      ∃ g, PosCopy q F g ∧ t < g q ∧ ∀ x ∈ F, x < d → g x < d)
    (hxs : ∀ x ∈ xs, x < q)
    (hqy : q ≤ y) (hyd : y < d)
    (hrefl : ∀ (y' : Ω), Fct (xs ++ [y']) l → Refl (BelowR Fct y') xs y' l)
    (hf : Fct (xs ++ [y]) l) :
    Refl (BelowR Fct d) xs d l := by
  classical
  intro F hF
  -- Find `t < d` bounding all of `F`.
  obtain ⟨t, ht, hFt⟩ : ∃ t < d, ∀ z ∈ F, z ≤ t := by
    by_cases hne : F.Nonempty
    · exact ⟨F.max' hne, hF (F.max' hne) (F.max'_mem hne), fun z hz => F.le_max' z hz⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨q, hqd, by simp⟩
  let G : Finset Ω := insert q (insert y xs.toFinset)
  obtain ⟨g, cg, htgq, hgbd⟩ := hslide G t ht
  have hqG : q ∈ G := Finset.mem_insert_self q _
  have hyG : y ∈ G := Finset.mem_insert_of_mem (Finset.mem_insert_self y _)
  have hxsG : ∀ x ∈ xs, x ∈ G := fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx))
  have hmap_xs : xs.map g = xs := by
    simpa using List.map_congr_left (f := g) (g := id) (fun x hx => cg.2.1 x (hxsG x hx) (hxs x hx))
  have hfg : Fct (xs ++ [g y]) l := by
    have hmem : ∀ z ∈ xs ++ [y], z ∈ G := by
      intro z hz
      rcases List.mem_append.mp hz with h1 | h2
      · exact hxsG z h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hyG
    have h1 := cg.2.2 (xs ++ [y]) l hmem hf
    simpa [List.map_append, hmap_xs] using h1
  have hgq_le_gy : g q ≤ g y := by
    rcases hqy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (cg.1 q hqG y hyG hlt).le
  have hgy_lt_d : g y < d := hgbd y hyG hyd
  have hF_lt_gy : ∀ z ∈ F, z < g y := fun z hz =>
    lt_of_le_of_lt (hFt z hz) (lt_of_lt_of_le htgq hgq_le_gy)
  obtain ⟨h, hmono, hfix, hpin, hkeep⟩ := hrefl (g y) hfg F hF_lt_gy
  refine ⟨h, hmono, hfix, hpin, fun ys m hys hysF => ?_⟩
  have hys_gy : BelowR Fct (g y) ys m :=
    ⟨hys.1, fun u hu => hF_lt_gy u (hysF u (List.mem_of_getLast? hu))⟩
  have himg := hkeep ys m hys_gy hysF
  exact ⟨himg.1, fun u hu => (himg.2 u hu).trans hgy_lt_d⟩

/-- **Non-Suitable `Fact` Extension to the Upper-Sliding Endpoint `d`:**
if `q < d` admits positive sliding copies of finite sets into `(t, d)` fixing `Iio q`, then
every non-suitable `Fact (xs ++ [y]) l` with `xs ⊆ Iio q` and `y ∈ [q, d)` extends to
`Fact (xs ++ [d]) l`. -/
theorem extend_fact_of_posSlide {q d y : Ω} {xs : List Ω} {l : ℕ}
    (hqd : q < d)
    (hslide : ∀ (F : Finset Ω) (t : Ω), t < d →
      ∃ g, PosCopy q F g ∧ t < g q ∧ ∀ x ∈ F, x < d → g x < d)
    (hf : Fct (xs ++ [y]) l)
    (hns : ¬ Suitable (xs ++ [y]) l)
    (hxs : ∀ x ∈ xs, x < q)
    (hqy : q ≤ y) (hyd : y < d) :
    Fct (xs ++ [d]) l := by
  have hsh : Shape (xs ++ [y]) l := fact_shape hf
  have hsh_d : Shape (xs ++ [d]) l := by
    refine ⟨?_, hsh.2.1, by simpa using hsh.2.2⟩
    have hpw := hsh.1
    rw [List.pairwise_append] at hpw ⊢
    refine ⟨hpw.1, List.pairwise_singleton _ _, fun x hx z hz => ?_⟩
    simp only [List.mem_singleton] at hz
    subst hz
    exact (hxs x hx).trans hqd
  have hlast : (xs ++ [d]).getLast? = some d := by simp
  have hns_d : ¬ Suitable (xs ++ [d]) l := by
    intro hsuit
    apply hns
    exact ⟨by simpa using hsuit.1, hsuit.2⟩
  refine fact_of_basic hlast ⟨hsh_d, ?_, ?_⟩ hns_d
  · rw [List.dropLast_concat]
    exact refl_extend_of_posSlide hqd hslide hxs hqy hyd
      (fun y' hfy' => by
        have h := (fact_unfold (by simp : (xs ++ [y']).getLast? = some y') hfy').1.2.1
        simpa [List.dropLast_concat] using h) hf
  · intro hl3 hlen6
    have hlen_xs : xs.length = 5 := by simp at hlen6; omega
    have hdrop_d : (xs ++ [d]).drop 3 = xs.drop 3 ++ [d] := by
      rw [List.drop_append_of_le_length (by omega)]
    have hdrop_y : (xs ++ [y]).drop 3 = xs.drop 3 ++ [y] := by
      rw [List.drop_append_of_le_length (by omega)]
    have hsh_ptr : Shape (xs.drop 3 ++ [d]) 1 := by
      have hptr_y := (fact_unfold (by simp : (xs ++ [y]).getLast? = some y) hf).1.2.2
        hl3 (by simp [hlen_xs])
      rw [hdrop_y] at hptr_y
      refine ⟨?_, hptr_y.1.2.1, by simpa using hptr_y.1.2.2⟩
      have hpw := hptr_y.1.1
      rw [List.pairwise_append] at hpw ⊢
      refine ⟨hpw.1, List.pairwise_singleton _ _, fun x hx z hz => ?_⟩
      simp only [List.mem_singleton] at hz
      subst hz
      exact (hxs x (List.mem_of_mem_drop hx)).trans hqd
    rw [hdrop_d, List.dropLast_concat]
    refine ⟨hsh_ptr, ?_⟩
    classical
    intro F hF
    obtain ⟨t, ht, hFt⟩ : ∃ t < d, ∀ z ∈ F, z ≤ t := by
      by_cases hne : F.Nonempty
      · exact ⟨F.max' hne, hF (F.max' hne) (F.max'_mem hne), fun z hz => F.le_max' z hz⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        exact ⟨q, hqd, by simp⟩
    let G : Finset Ω := insert q (insert y xs.toFinset)
    obtain ⟨g, cg, htgq, hgbd⟩ := hslide G t ht
    have hqG : q ∈ G := Finset.mem_insert_self q _
    have hyG : y ∈ G := Finset.mem_insert_of_mem (Finset.mem_insert_self y _)
    have hxsG : ∀ x ∈ xs, x ∈ G := fun x hx =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx))
    have hmap_xs : xs.map g = xs := by
      simpa using List.map_congr_left (f := g) (g := id) (fun x hx => cg.2.1 x (hxsG x hx) (hxs x hx))
    have hfg : Fct (xs ++ [g y]) l := by
      have hmem : ∀ z ∈ xs ++ [y], z ∈ G := by
        intro z hz
        rcases List.mem_append.mp hz with h1 | h2
        · exact hxsG z h1
        · simp only [List.mem_singleton] at h2; subst h2; exact hyG
      simpa [List.map_append, hmap_xs] using cg.2.2 (xs ++ [y]) l hmem hf
    have hgq_le_gy : g q ≤ g y := by
      rcases hqy.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (cg.1 q hqG y hyG hlt).le
    have hgy_lt_d : g y < d := hgbd y hyG hyd
    have hF_lt_gy : ∀ z ∈ F, z < g y := fun z hz =>
      lt_of_le_of_lt (hFt z hz) (lt_of_lt_of_le htgq hgq_le_gy)
    have hptr_gy := (fact_unfold (by simp : (xs ++ [g y]).getLast? = some (g y)) hfg).1.2.2
      hl3 (by simp [hlen_xs])
    have hdrop_gy : (xs ++ [g y]).drop 3 = xs.drop 3 ++ [g y] := by
      rw [List.drop_append_of_le_length (by omega)]
    rw [hdrop_gy, List.dropLast_concat] at hptr_gy
    obtain ⟨h, hmono, hfix, hpin, hkeep⟩ := hptr_gy.2 F hF_lt_gy
    refine ⟨h, hmono, hfix, hpin, fun ys m hys hysF => ?_⟩
    have hys_gy : BelowR Fct (g y) ys m :=
      ⟨hys.1, fun u hu => hF_lt_gy u (hysF u (List.mem_of_getLast? hu))⟩
    have himg := hkeep ys m hys_gy hysF
    exact ⟨himg.1, fun u hu => (himg.2 u hu).trans hgy_lt_d⟩

/-- If a nontrivial non-suitable `Fact (xs ++ [y]) l` has `xs ⊆ Iio q` and `y ∈ [q, d)` under
positive sliding on `[q, d)`, then `¬ NoCrossingW d`. -/
theorem not_noCrossingW_of_posSlide_fact {q d y : Ω} {xs : List Ω} {l : ℕ}
    (hqd : q < d)
    (hslide : ∀ (F : Finset Ω) (t : Ω), t < d →
      ∃ g, PosCopy q F g ∧ t < g q ∧ ∀ x ∈ F, x < d → g x < d)
    (hf : Fct (xs ++ [y]) l)
    (hns : ¬ Suitable (xs ++ [y]) l)
    (hlen : l + 2 ≤ (xs ++ [y]).length)
    (hxs : ∀ x ∈ xs, x < q)
    (hqy : q ≤ y) (hyd : y < d) :
    ¬ NoCrossingW d := by
  intro hnc
  have hfd : Fct (xs ++ [d]) l := extend_fact_of_posSlide hqd hslide hf hns hxs hqy hyd
  have hlen_d : l + 2 ≤ (xs ++ [d]).length := by simpa using hlen
  have hxs_ne : xs ≠ [] := by
    intro h
    subst h
    simp at hlen
  rcases hnc (xs ++ [d]) l hfd hlen_d with hlt | hge
  · exact (lt_irrefl d) (hlt d (by simp))
  · obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil xs hxs_ne
    exact not_lt_of_ge (hge x₀ (List.mem_append_left _ hx₀)) ((hxs x₀ hx₀).trans hqd)

/-- Signed upper-sliding specialization of `extend_fact_of_posSlide`. -/
theorem extend_fact_of_signed_upper {b q d y : Ω} {xs : List Ω} {l : ℕ}
    (hqd : q < d)
    (hslide : ∀ (F : Finset Ω) (t : Ω), t < d →
      ∃ g, Copy q F g ∧ (∀ x ∈ F, g x < b) ∧ t < g q ∧ ∀ x ∈ F, x < d → g x < d)
    (hf : Fct (xs ++ [y]) l)
    (hns : ¬ Suitable (xs ++ [y]) l)
    (hxs : ∀ x ∈ xs, x < q)
    (hqy : q ≤ y) (hyd : y < d) :
    Fct (xs ++ [d]) l :=
  extend_fact_of_posSlide hqd
    (fun F t ht => let ⟨g, cg, _, htg, hbd⟩ := hslide F t ht; ⟨g, posCopy_of_copy cg, htg, hbd⟩)
    hf hns hxs hqy hyd

end FactExtension

/-! ### 4. Positive Core (`PosCovers` / `S_I^+` / `C_I^+`) Specialization -/

section PositiveImageCore

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `CopyClass` for positive `PosCopy` into `Iio b` fixing `Iio q`. -/
def posCopyClass {b q : Ω} (hcov : PosCovers q b) : CopyClass b q where
  hold F f := PosCopy q F f ∧ ∀ x ∈ F, f x < b
  mono hf := hf.1.1
  fix hf := hf.1.2.1
  bound hf := hf.2
  restrict hf hsub := ⟨posCopy_mono_subset hf.1 hsub, fun x hx => hf.2 x (hsub hx)⟩
  comp {F f g} hf hg := by
    have him : ∀ x ∈ F, f x ∈ F.image f := fun x hx => Finset.mem_image_of_mem f hx
    refine ⟨⟨?_, ?_, ?_⟩, fun x hx => hg.2 (f x) (him x hx)⟩
    · intro x hx y hy hxy
      exact hg.1.1 (f x) (him x hx) (f y) (him y hy) (hf.1.1 x hx y hy hxy)
    · intro x hx hxq
      have hfx : f x = x := hf.1.2.1 x hx hxq
      simpa [Function.comp_apply, hfx] using hg.1.2.1 (f x) (him x hx) (hfx.symm ▸ hxq)
    · intro ys m hys hfact
      have h1 := hf.1.2.2 ys m hys hfact
      have h2 := hg.1.2.2 (ys.map f) m (fun z hz => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        exact him x (hys x hx)) h1
      simpa [List.map_map] using h2
  exists_hold := hcov

theorem pos_forcedNe_of_not_posCovers_covBy {b q p : Ω}
    (hqp : q ⋖ p) (hcov : PosCovers q b) (hncov : ¬ PosCovers p b) :
    (posCopyClass hcov).ForcedNe := by
  classical
  by_contra hno
  unfold CopyClass.ForcedNe at hno
  push Not at hno
  apply hncov
  intro G
  obtain ⟨f, hf, hfq⟩ := hno (insert q G) (Finset.mem_insert_self q G)
  refine ⟨f, ⟨?_, ?_, ?_⟩, fun x hx => hf.2 x (Finset.mem_insert_of_mem hx)⟩
  · intro x hx y hy hxy
    exact hf.1.1 x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
  · intro x hx hxp
    have hxq : x ≤ q := by
      by_contra hgt
      exact hqp.2 (not_le.mp hgt) hxp
    rcases hxq.lt_or_eq with hlt | rfl
    · exact hf.1.2.1 x (Finset.mem_insert_of_mem hx) hlt
    · exact hfq
  · intro ys m hys hfact
    exact hf.1.2.2 ys m (fun y hy => Finset.mem_insert_of_mem (hys y hy)) hfact

/-- **Positive Sliding Dichotomy** at any step `q ⋖ p` with `PosCovers q b` and `¬ PosCovers p b`. -/
theorem pos_sliding_dichotomy {b q p : Ω}
    (hqp : q ⋖ p) (hcov : PosCovers q b) (hncov : ¬ PosCovers p b) :
    ∃ d, IsLeast {z | (posCopyClass hcov).Trapped z} d ∧ q ≤ d ∧ d ≤ b ∧
      (∀ t < d, ∃ u, t < u ∧ u < d) ∧
      ((d = q ∧ ∀ (F : Finset Ω) (t : Ω), t < q →
         ∃ h, PosCopy q F h ∧ (∀ x ∈ F, h x < b) ∧ t < h q ∧ h q < q) ∨
       (q < d ∧ ∀ (F : Finset Ω) (t : Ω), t < d →
         ∃ g, PosCopy q F g ∧ (∀ x ∈ F, g x < b) ∧ t < g q ∧ ∀ x ∈ F, x < d → g x < d)) := by
  simpa [posCopyClass, and_assoc] using
    (posCopyClass hcov).sliding_dichotomy (pos_forcedNe_of_not_posCovers_covBy hqp hcov hncov)

/-- **Stage-1 Positive Sliding Dichotomy:** whenever `S_I^+ < C_I^+` in any `Reg` well-order,
the unique predecessor `q ⋖ p_+* < S_I^+` has a canonical limit `d` (`q ≤ d ≤ S_I^+`) satisfying
the sharp downward-sliding vs. upper-sliding dichotomy. -/
theorem posStageOneI_sliding_dichotomy (reg : Reg Ω)
    (hlt : posStageOneI reg < leastPosCoreI reg) :
    ∃ q p d : Ω, q ⋖ p ∧ p < posStageOneI reg ∧
      PosCovers q (posStageOneI reg) ∧ ¬ PosCovers p (posStageOneI reg) ∧
      q ≤ d ∧ d ≤ posStageOneI reg ∧
      (∀ t < d, ∃ u, t < u ∧ u < d) ∧
      ((d = q ∧ ∀ (F : Finset Ω) (t : Ω), t < q →
         ∃ h, PosCopy q F h ∧ (∀ x ∈ F, h x < posStageOneI reg) ∧ t < h q ∧ h q < q) ∨
       (q < d ∧ ∀ (F : Finset Ω) (t : Ω), t < d →
         ∃ g, PosCopy q F g ∧ (∀ x ∈ F, g x < posStageOneI reg) ∧ t < g q ∧
           ∀ x ∈ F, x < d → g x < d)) := by
  obtain ⟨q, p, hqp, hpS, hall, hncov, -, -, -⟩ :=
    exists_least_failing_pos_param_covBy_of_posStageOneI_lt_leastPosCoreI reg hlt
  have hcov : PosCovers q (posStageOneI reg) := hall q hqp.lt
  obtain ⟨d, -, hqd, hdS, hlim, hcases⟩ := pos_sliding_dichotomy hqp hcov hncov
  exact ⟨q, p, d, hqp, hpS, hcov, hncov, hqd, hdS, hlim, hcases⟩

/-- **Finite-Image Step Theorem (Positive):** if `q ⋖ p`, `PosCovers q b`, and SOME finite test
`F` restricts `{h q | PosCopy q F h ∧ ∀ x ∈ F, h x < b}` to a finite set, then `PosCovers p b`. -/
theorem posCovers_succ_of_finite_images {b q p : Ω}
    (hqp : q ⋖ p) (hcov : PosCovers q b)
    (hfin : ∃ F : Finset Ω, {y : Ω | ∃ h, PosCopy q F h ∧ (∀ x ∈ F, h x < b) ∧ h q = y}.Finite) :
    PosCovers p b := by
  by_contra hncov
  obtain ⟨F, hF⟩ := hfin
  have hF' : {y : Ω | ∃ f, (posCopyClass hcov).hold F f ∧ f q = y}.Finite := by
    simpa [posCopyClass, and_assoc] using hF
  exact (posCopyClass hcov).infinite_images_of_forcedNe
    (pos_forcedNe_of_not_posCovers_covBy hqp hcov hncov) F hF'

/-- **Stage-1 Collapse from Finite Image Bounds (Positive):**
if every `q < S_I^+` with `PosCovers q S_I^+` admits some finite test `F` with only finitely many
possible positive images of `q` below `S_I^+`, then `S_I^+ = C_I^+`. -/
theorem posStageOneI_eq_leastPosCoreI_of_finite_images (reg : Reg Ω)
    (hfin : ∀ q < posStageOneI reg, PosCovers q (posStageOneI reg) →
      ∃ F : Finset Ω,
        {y : Ω | ∃ h, PosCopy q F h ∧ (∀ x ∈ F, h x < posStageOneI reg) ∧ h q = y}.Finite) :
    posStageOneI reg = leastPosCoreI reg := by
  by_contra hne
  have hlt : posStageOneI reg < leastPosCoreI reg :=
    lt_of_le_of_ne (posStageOneI_le_leastPosCoreI reg) hne
  obtain ⟨q, p, hqp, hpS, hall, hncov, -, -, -⟩ :=
    exists_least_failing_pos_param_covBy_of_posStageOneI_lt_leastPosCoreI reg hlt
  have hcov : PosCovers q (posStageOneI reg) := hall q hqp.lt
  exact hncov (posCovers_succ_of_finite_images hqp hcov (hfin q (hqp.lt.trans hpS) hcov))

end PositiveImageCore

/-! ### 5. `Ordinal.{0}` Specializations and `R1Calculator` Checks -/

section OrdinalSpecialization

/-- On `Ordinal.{0}`, if `S_I < C_I`, then the threshold predecessor `q` satisfies
`ω^(ω + 1) ≤ q`, `q + 1 < S_I`, and the canonical sliding limit `d` (`q ≤ d ≤ S_I`) satisfies
`Order.IsSuccLimit d` together with the sharp downward-sliding vs. upper-sliding dichotomy. -/
theorem stageOneI_sliding_dichotomy_ordinal
    (hlt : stageOneI reg_ordinal.{0} < leastCoreI reg_ordinal.{0}) :
    ∃ q d : Ordinal.{0},
      (ω : Ordinal.{0}) ^ ((ω : Ordinal.{0}) + 1) ≤ q ∧
      q + 1 < stageOneI reg_ordinal.{0} ∧
      Covers q (stageOneI reg_ordinal.{0}) ∧
      ¬ Covers (q + 1) (stageOneI reg_ordinal.{0}) ∧
      q ≤ d ∧ d ≤ stageOneI reg_ordinal.{0} ∧
      Order.IsSuccLimit d ∧
      ((d = q ∧ ∀ (F : Finset Ordinal.{0}) (t : Ordinal.{0}), t < q →
         ∃ h, Copy q F h ∧ (∀ x ∈ F, h x < stageOneI reg_ordinal.{0}) ∧ t < h q ∧ h q < q) ∨
       (q < d ∧ ∀ (F : Finset Ordinal.{0}) (t : Ordinal.{0}), t < d →
         ∃ g, Copy q F g ∧ (∀ x ∈ F, g x < stageOneI reg_ordinal.{0}) ∧ t < g q ∧
           ∀ x ∈ F, x < d → g x < d)) := by
  obtain ⟨q, p, d, hqp, hpS, hcov, hncov, hqd, hdS, hlim, hcases⟩ :=
    stageOneI_sliding_dichotomy reg_ordinal.{0} hlt
  have hp_eq : p = q + 1 := by
    have hlt1 : q < q + 1 := by rw [← Order.succ_eq_add_one]; exact Order.lt_succ q
    have hle1 : q + 1 ≤ p := by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hqp.1
    refine le_antisymm ?_ hle1
    by_contra hgt
    exact hqp.2 hlt1 (not_le.mp hgt)
  subst hp_eq
  have hbot : botI reg_ordinal.{0} = 0 := nonpos_iff_eq_zero.mp (botI_le reg_ordinal.{0} 0)
  have hstage_eq : stageOneI reg_ordinal.{0} = ImageCoreOmegaPowOmegaCovers.stageOneI := by
    simp [stageOneI, ImageCoreOmegaPowOmegaCovers.stageOneI, hbot]
  have hcov_om : Covers ((ω : Ordinal.{0}) ^ ((ω : Ordinal.{0}) + 1)) (stageOneI reg_ordinal.{0}) := by
    rw [hstage_eq]
    exact ImageCoreNoCrossingShift.covers_omega_pow_omega_add_one_stageOneI
  have hq_ge : (ω : Ordinal.{0}) ^ ((ω : Ordinal.{0}) + 1) ≤ q := by
    by_contra hlt_q
    have hq1_le : q + 1 ≤ (ω : Ordinal.{0}) ^ ((ω : Ordinal.{0}) + 1) := by
      rw [← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt (not_le.mp hlt_q)
    exact hncov (hcov_om.mono_left hq1_le)
  have hd_lim : Order.IsSuccLimit d := by
    refine ⟨?_, fun a ha => ?_⟩
    · intro hmin
      have hd0 : d = 0 := nonpos_iff_eq_zero.mp (hmin (zero_le : (0 : Ordinal.{0}) ≤ d))
      subst hd0
      have hq0 : q = 0 := nonpos_iff_eq_zero.mp hqd
      subst hq0
      exact not_lt_of_ge hq_ge (Ordinal.opow_pos _ Ordinal.omega0_pos)
    · exact absurd ha (by
        intro hcov_ad
        obtain ⟨u, hau, hud⟩ := hlim a hcov_ad.1
        exact hcov_ad.2 hau hud)
  exact ⟨q, d, hq_ge, hpS, hcov, hncov, hqd, hdS, hd_lim, hcases⟩

end OrdinalSpecialization

section R1Checks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oThree : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def oOmegaAdd1 : ONote := ONote.oadd oOne 1 oOne
private def oOmegaAdd2 : ONote := ONote.oadd oOne 1 oTwo
private def oOmegaAdd3 : ONote := ONote.oadd oOne 1 oThree
private def oOmPowOmSucc : ONote := ONote.oadd oOmegaAdd1 1 ONote.zero
private def oOmPowOmSuccPlus1 : ONote := ONote.oadd oOmegaAdd1 1 oOne
private def oOmPowOmSuccEnd : ONote := ONote.oadd oOmegaAdd1 1 oOmegaAdd2
private def oOmPowOmSuccEndPlus : ONote := ONote.oadd oOmegaAdd1 1 oOmegaAdd3

/-- `R1Calculator` kernel check below `ε₀`:
`endpoint (ω^(ω + 1)) = ω^(ω + 1) + ω + 2`, with `intervalCheck` true at `+1` and `+ω + 2`,
and false at `+ω + 3`. -/
theorem r1check_sliding_interval_landmarks :
    endpoint oOmPowOmSucc = oOmPowOmSuccEnd ∧
    intervalCheck ⟨oOmPowOmSucc, by decide⟩ ⟨oOmPowOmSuccPlus1, by decide⟩ = true ∧
    intervalCheck ⟨oOmPowOmSucc, by decide⟩ ⟨oOmPowOmSuccEnd, by decide⟩ = true ∧
    intervalCheck ⟨oOmPowOmSucc, by decide⟩ ⟨oOmPowOmSuccEndPlus, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.ImageCoreSlidingInterval

#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.CopyClass.exists_least_trap
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.CopyClass.le_of_trapped
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.CopyClass.bounded_copy
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.CopyClass.forcedGe_of_covBy
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.CopyClass.lt_trap_of_forcedGe
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.CopyClass.limit_of_lt_trap
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.CopyClass.slide_upper
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.CopyClass.limit_of_eq_trap
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.CopyClass.slide_down
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.CopyClass.sliding_dichotomy
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.CopyClass.infinite_images_of_forcedNe
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.signed_sliding_dichotomy
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.stageOneI_sliding_dichotomy
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.covers_succ_of_finite_images
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.covers_succ_of_twoSided_signedPin
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.stageOneI_eq_leastCoreI_of_finite_images
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.extend_fact_of_posSlide
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.not_noCrossingW_of_posSlide_fact
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.extend_fact_of_signed_upper
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.pos_sliding_dichotomy
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.posStageOneI_sliding_dichotomy
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.posCovers_succ_of_finite_images
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.posStageOneI_eq_leastPosCoreI_of_finite_images
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.stageOneI_sliding_dichotomy_ordinal
#print axioms LogicUnity.CrossRepo.ImageCoreSlidingInterval.r1check_sliding_interval_landmarks
