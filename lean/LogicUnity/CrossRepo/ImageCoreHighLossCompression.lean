import LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit

/-!
# One-step `Blocks`/`positive` escape barrier, exact `HighLoss` singleton equivalence, low-parameter compression, and top-band gap localization

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS` + stage-1 `INVARIANCE`, `I`-side) directly
after `A-R1689`, `A-R1692`–`A-R1694`, and `ImageCoreEscapeBandAndSignedLimit`.

All results are unconditional in ZFC (holding in every `Reg Ω` well-order, with no normal
measure or large-cardinal hypothesis).

## Main results

1. **Exact `Local` characterization of `posNext` below `D` (`local_lt_D_iff_posNext_lt`):**
   - For any `q < D` and `y < D` with `q ≤ y`, `Local q y D → PosCovers q y` (hence `posNext q ≤ y`).
   - Equivalently, `(∃ y < D, q ≤ y ∧ Local q y D) ↔ posNext q < D`, showing that
     `posNext (posNext p) < D` is sharp for `Local.change` at `posNext p`.

2. **One-step `Blocks`/`positive` escape barrier (tightens `m + 2` to `m + 1`):**
   - `closedHead_of_blocks_posNext_lt` and `not_escapeAt_of_blocks_posNext_lt`:
     for any `a` with `Blocks a`, `(Set.Iio a).Countable`, and `posNext a < D`, every `p < a`
     satisfies `ClosedHead D p` and `¬ EscapeAt D p`.
   - `closedHead_of_lt_positive_add_one`, `not_escapeAt_of_lt_positive_add_one`, and
     `positive_le_of_escapeAt_one`: whenever `positive reg (m + 1) < D`, every `p < positive reg m`
     is closed and non-escaping; contrapositively, `EscapeAt D p → positive reg m ≤ p` for every
     `m` with `positive reg (m + 1) < D` (tightening `ImageCoreEscapeBandAndSignedLimit`'s `m + 2`
     bound by a full step).
   - `stabilize_least_stage`: on the stabilizing branch (`∃ n, positive reg n = D`), the least
     stabilization index `n₀` satisfies `1 ≤ n₀`, `positive reg (n₀ - 1) < D`,
     `posNext (positive reg (n₀ - 1)) = D`, and for `n₀ ≥ 2` every escaping head `p < D` lies in
     `[positive reg (n₀ - 2), D)`.

3. **Exact unconditional `HighLoss` anatomy (`highLoss_singleton_iff_noSignedCopyIn`):**
   - `highLoss_mono`: upward monotonicity in `F` and `G`.
   - `highLoss_card_ge_three`: `HighLoss D F G → 3 ≤ G.card`.
   - `highLoss_empty_iff`: `HighLoss D ∅ G ↔ (∀ y ∈ G, D ≤ y) ∧ ∀ g, Copy (botI reg) G g → (∀ y ∈ G, g y < D) → False`.
   - `highLoss_singleton_iff_noSignedCopyIn`: unconditionally for EVERY `b < D` and `G ⊆ Ici D`
     (with NO proper-limit hypothesis), `HighLoss D {b} G ↔ NoSignedCopyIn reg b D G`.
   - `cofinalSignedCopy_iff_not_highLoss_singleton`: unconditionally,
     `CofinalSignedCopy reg D ↔ ∀ b < D, ∀ G, (∀ y ∈ G, D ≤ y) → ¬ HighLoss D {b} G`.

4. **Unconditional low-parameter compression and top-band gap localization (`highLoss_compress_low`, `signed_gap_top_band`):**
   - `highLoss_compress_low`: for any `a` with `Blocks a`, `(Set.Iio a).Countable`, and
     `posNext a < D`, `HighLoss D F G → HighLoss D (insert (posNext a) (F.filter (a ≤ ·))) G`.
   - `highLoss_compress_to_singleton`: if moreover `∀ x ∈ F, x < a`, then
     `HighLoss D F G → HighLoss D {posNext a} G` (and hence `NoSignedCopyIn reg (posNext a) D G`).
   - `highLoss_compress_positive`: for any `m` with `positive reg (m + 1) < D`,
     `HighLoss D F G → HighLoss D (insert (positive reg (m + 1)) (F.filter (positive reg m ≤ ·))) G`.
   - `signed_gap_top_band`: on the stabilizing branch (`∃ n, positive reg n = D`), if `D < C`
     and the least stabilization index satisfies `n₀ ≥ 2`, then BOTH branches of `signed_gap`
     localize simultaneously into the single top band `[positive reg (n₀ - 2), D)`.
   - `stageOneI_lt_leastPosCoreI_not_posCoreI`: if `S < D`, then `¬ PosCoreI S`, `S < posNext S`,
     `posNext S ≤ D`, and `S < C`.
-/

namespace LogicUnity.CrossRepo.ImageCoreHighLossCompression

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreSignedRestart
open ImageCoreEscapeBandAndSignedLimit

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {a b c d p q r t z : Ω} {xs ys zs us : List Ω} {m n i j l : ℕ}
variable {F G : Finset Ω} {f g : Ω → Ω}

local notation "P" => posStageOneI reg
local notation "S" => stageOneI reg
local notation "C" => leastCoreI reg
local notation "D" => leastPosCoreI reg

/-! ### 1. Exact `Local` characterization of `posNext` below `D` -/

section LocalPosNext

include reg

/-- If `q ≤ y < D` and `Local q y D` holds, then `PosCovers q y` holds (and hence `posNext q ≤ y`). -/
theorem posCovers_of_local_D (hqD : q ≤ D) (hloc : Local q y D) : PosCovers q y := by
  classical
  intro H
  obtain ⟨f, hf, hflt⟩ := leastPosCoreI_posCoreI reg H
  have hfq : PosCopy q H f := posCopy_mono_param hqD hf
  have himg : ∀ z ∈ H.image f, z < D := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact hflt x hx
  obtain ⟨g, hg, hglt⟩ := hloc (H.image f) himg
  have hmem : ∀ x ∈ H, f x ∈ H.image f := fun x hx => Finset.mem_image_of_mem f hx
  exact ⟨g ∘ f, posCopy_comp le_rfl hfq hmem hg, fun x hx => hglt (f x) (hmem x hx)⟩

theorem posNext_le_of_local_D (hqD : q < D) (hloc : Local q y D) : posNext q ≤ y := by
  have cq : (Set.Iio q).Countable :=
    (Iio_leastPosCoreI_countable reg).mono (fun _ hx => hx.trans hqD)
  exact (posNext_spec reg cq).2.2.1 y (posCovers_of_local_D reg hqD.le hloc)

/-- Exact characterization of `posNext q < D` via `Local`:
`(∃ y < D, q ≤ y ∧ Local q y D) ↔ posNext q < D`. -/
theorem local_lt_D_iff_posNext_lt (hqD : q < D) :
    (∃ y < D, q ≤ y ∧ Local q y D) ↔ posNext q < D := by
  have cq : (Set.Iio q).Countable :=
    (Iio_leastPosCoreI_countable reg).mono (fun _ hx => hx.trans hqD)
  constructor
  · rintro ⟨y, hyD, _, hloc⟩
    exact (posNext_le_of_local_D reg hqD hloc).trans_lt hyD
  · intro hlt
    exact ⟨posNext q, hlt, (posNext_spec reg cq).1, Local.of_covers (posNext_spec reg cq).2.1⟩

end LocalPosNext

/-! ### 2. One-step `Blocks`/`positive` escape barrier -/

section OneStepEscapeBarrier

include reg

/-- One-step `Blocks` closure: if `Blocks a`, `(Set.Iio a).Countable`, and `posNext a < D`,
then every `p < a` satisfies `ClosedHead D p`. -/
theorem closedHead_of_blocks_posNext_lt (hb : Blocks a) (ca : (Set.Iio a).Countable)
    (hnext : posNext a < D) (hp : p < a) : ClosedHead D p := by
  intro xs l hhead hr
  by_cases hs : Suitable (xs ++ [D]) l
  · have hsafe : Safe p a := hb.safe reg hp
    obtain ⟨y, _, hny, hfact⟩ := hr.above hnext
    have hsy : Suitable (xs ++ [y]) l := ⟨by simpa using hs.1, hs.2⟩
    have hxs_lt : ∀ x ∈ xs, x < a := hsafe hhead hfact hsy
    have hcov : PosCovers a (posNext a) := (posNext_spec reg ca).2.1
    exact (hb.tops reg hxs_lt (posCovers_mono_right hnext.le hcov)
      (posCovers_mono_right hny.le hcov)).mpr hfact
  · exact hr.nonsuitable hs

/-- One-step `Blocks` non-escape: if `Blocks a`, `(Set.Iio a).Countable`, and `posNext a < D`,
then no `p < a` has `EscapeAt D p`. -/
theorem not_escapeAt_of_blocks_posNext_lt (hb : Blocks a) (ca : (Set.Iio a).Countable)
    (hnext : posNext a < D) (hp : p < a) : ¬ EscapeAt D p := by
  have haD : a < D := (posNext_spec reg ca).1.trans_lt hnext
  have hpD : p < D := hp.trans haD
  rw [escape_iff (leastPosCoreI_posCoreI reg) hpD]
  exact not_not.mpr (closedHead_of_blocks_posNext_lt reg hb ca hnext hp)

/-- One-step `positive` closure (tightening `m + 2` to `m + 1`):
whenever `positive reg (m + 1) < D`, every `p < positive reg m` satisfies `ClosedHead D p`. -/
theorem closedHead_of_lt_positive_add_one (hm : positive reg (m + 1) < D)
    (hp : p < positive reg m) : ClosedHead D p := by
  rw [positive_succ] at hm
  exact closedHead_of_blocks_posNext_lt reg (positive_blocks reg m) (positive_countable reg m) hm hp

/-- One-step `positive` non-escape (tightening `m + 2` to `m + 1`):
whenever `positive reg (m + 1) < D`, every `p < positive reg m` satisfies `¬ EscapeAt D p`. -/
theorem not_escapeAt_of_lt_positive_add_one (hm : positive reg (m + 1) < D)
    (hp : p < positive reg m) : ¬ EscapeAt D p := by
  rw [positive_succ] at hm
  exact not_escapeAt_of_blocks_posNext_lt reg (positive_blocks reg m) (positive_countable reg m) hm hp

/-- Contrapositive: any escaping head `p < D` satisfies `positive reg m ≤ p` for every `m` with
`positive reg (m + 1) < D`. -/
theorem positive_le_of_escapeAt_one (hesc : EscapeAt D p)
    (hm : positive reg (m + 1) < D) : positive reg m ≤ p := by
  by_contra hlt
  exact not_escapeAt_of_lt_positive_add_one reg hm (not_le.mp hlt) hesc

/-- Exact anatomy of the least stabilization index `n₀` when `∃ n, positive reg n = D`. -/
theorem stabilize_least_stage (hstab : ∃ n, positive reg n = D) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ positive reg n₀ = D ∧
      (∀ k < n₀, positive reg k < D) ∧
      (∀ k ≥ n₀, positive reg k = D) ∧
      positive reg (n₀ - 1) < D ∧
      posNext (positive reg (n₀ - 1)) = D ∧
      (2 ≤ n₀ → ∀ p < D, EscapeAt D p → positive reg (n₀ - 2) ≤ p) := by
  classical
  let n₀ := Nat.find hstab
  have hn₀_eq : positive reg n₀ = D := Nat.find_spec hstab
  have hn₀_lt : ∀ k < n₀, positive reg k < D := fun k hk =>
    ((positive_isLUB reg).1 (Set.mem_range_self k)).lt_of_ne (Nat.find_min hstab hk)
  have hn₀_pos : 1 ≤ n₀ := by
    by_contra h0
    have hzero : n₀ = 0 := by omega
    have hbot : botI reg = D := by rw [hzero] at hn₀_eq; exact hn₀_eq
    exact ((botI_lt_posStageOneI reg).trans_le (posStageOneI_le_leastPosCoreI reg)).ne hbot
  have hn₀_ge : ∀ k ≥ n₀, positive reg k = D := fun k hk =>
    le_antisymm ((positive_isLUB reg).1 (Set.mem_range_self k))
      (hn₀_eq ▸ positive_mono reg hk)
  have hprev_lt : positive reg (n₀ - 1) < D := hn₀_lt (n₀ - 1) (by omega)
  have hprev_next : posNext (positive reg (n₀ - 1)) = D := by
    have h1 : n₀ - 1 + 1 = n₀ := by omega
    rw [← positive_succ, h1, hn₀_eq]
  refine ⟨n₀, hn₀_pos, hn₀_eq, hn₀_lt, hn₀_ge, hprev_lt, hprev_next, ?_⟩
  intro h2 p _ hesc
  have hadd : n₀ - 2 + 1 = n₀ - 1 := by omega
  exact positive_le_of_escapeAt_one reg hesc (hadd ▸ hprev_lt)

end OneStepEscapeBarrier

/-! ### 3. Exact unconditional `HighLoss` anatomy -/

section HighLossAnatomy

include reg

omit reg in
/-- Upward monotonicity of `HighLoss` in both `F` and `G`. -/
theorem highLoss_mono {F' G' : Finset Ω} (h : HighLoss d F G)
    (hF : F ⊆ F') (hF' : ∀ x ∈ F', x < d)
    (hG : G ⊆ G') (hG' : ∀ y ∈ G', d ≤ y) : HighLoss d F' G' := by
  refine ⟨hF', hG', ?_⟩
  intro f hpc hflt
  have hsub : F ∪ G ⊆ F' ∪ G' := Finset.union_subset_union hF hG
  obtain ⟨xs, l, hmem, hlen, hsh, hnf, hf⟩ :=
    h.2.2 f (ImageCorePosStageOne.posCopy_mono_subset hpc hsub) (fun x hx => hflt x (hsub hx))
  exact ⟨xs, l, fun x hx => hG (hmem x hx), hlen, hsh, hnf, hf⟩

/-- Every `HighLoss D F G` requires at least 3 high points (`3 ≤ G.card`). -/
theorem highLoss_card_ge_three (h : HighLoss D F G) : 3 ≤ G.card := by
  obtain ⟨xs, l, hmem, hlen, hsh, _⟩ := h.missing (leastPosCoreI_posCoreI reg)
  have hl : 0 < l := hsh.2.1
  have h3 : 3 ≤ xs.length := by omega
  have hnodup : xs.Nodup := hsh.1.imp ne_of_lt
  have hsub : xs.toFinset ⊆ G := fun x hx => hmem x (List.mem_toFinset.mp hx)
  calc
    3 ≤ xs.length := h3
    _ = xs.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ G.card := Finset.card_le_card hsub

/-- Exact characterization of empty-parameter `HighLoss D ∅ G`. -/
theorem highLoss_empty_iff :
    HighLoss D ∅ G ↔
      (∀ y ∈ G, D ≤ y) ∧ ∀ g, Copy (botI reg) G g → (∀ y ∈ G, g y < D) → False := by
  constructor
  · intro h
    refine ⟨h.2.1, fun g hcopy hglt => ?_⟩
    have hpc : PosCopy D (∅ ∪ G) g := by
      rw [Finset.empty_union]
      exact ⟨hcopy.1, fun x hx hxD => ((h.2.1 x hx).not_gt hxD).elim,
        fun xs l hm hf => (hcopy.2.2 xs l hm).mp hf⟩
    have hadds := h.2.2 g hpc (by simpa using hglt)
    exact ((no_add_iff (posCopy_of_copy hcopy)).mpr hcopy) hadds
  · rintro ⟨hG, hno⟩
    refine ⟨by simp, hG, ?_⟩
    intro f hpc hflt
    by_contra hnotAdds
    have hpcG : PosCopy D G f := by simpa [Finset.empty_union] using hpc
    have hcopyD : Copy D G f := (no_add_iff hpcG).mp hnotAdds
    have hcopyBot : Copy (botI reg) G f :=
      ⟨hcopyD.1, fun x hx hxb => hcopyD.2.1 x hx (hxb.trans_le (botI_le reg D)), hcopyD.2.2⟩
    exact hno f hcopyBot (by simpa using hflt)

/-- **Exact unconditional singleton `HighLoss` equivalence:**
for EVERY `b < D` and EVERY `G ⊆ Ici D` (with NO proper-limit hypothesis),
`HighLoss D {b} G ↔ NoSignedCopyIn reg b D G`. -/
theorem highLoss_singleton_iff_noSignedCopyIn (hbD : b < D) (hG : ∀ y ∈ G, D ≤ y) :
    HighLoss D {b} G ↔ NoSignedCopyIn reg b D G := by
  classical
  constructor
  · intro hloss g hcopy hg
    let φ : Ω → Ω := fun x => if x < D then x else g x
    have hφ_b : φ b = b := if_pos hbD
    have hφ_G : ∀ y ∈ G, φ y = g y := fun y hy => if_neg (hG y hy).not_gt
    have hmono : ∀ x ∈ ({b} : Finset Ω) ∪ G, ∀ y ∈ ({b} : Finset Ω) ∪ G, x < y → φ x < φ y := by
      intro x hx y hy hxy
      rcases Finset.mem_union.mp hx with hxb | hxG <;>
        rcases Finset.mem_union.mp hy with hyb | hyG
      · rw [Finset.mem_singleton.mp hxb, Finset.mem_singleton.mp hyb] at hxy
        exact (lt_irrefl _ hxy).elim
      · rw [Finset.mem_singleton.mp hxb, hφ_b, hφ_G y hyG]
        exact (hg y hyG).1
      · rw [Finset.mem_singleton.mp hyb] at hxy
        exact ((hbD.trans_le (hG x hxG)).not_gt hxy).elim
      · rw [hφ_G x hxG, hφ_G y hyG]
        exact hcopy.1 x hxG y hyG hxy
    have hfix : ∀ x ∈ ({b} : Finset Ω) ∪ G, x < D → φ x = x := fun _ _ hxD => if_pos hxD
    have hpos : ∀ zs l, (∀ z ∈ zs, z ∈ ({b} : Finset Ω) ∪ G) → Fact zs l → Fact (zs.map φ) l := by
      intro zs l hmem hf
      by_cases hallG : ∀ z ∈ zs, z ∈ G
      · have hmap : zs.map φ = zs.map g := List.map_congr_left (fun z hz => hφ_G z (hallG z hz))
        rw [hmap]
        exact (hcopy.2.2 zs l hallG).mp hf
      · push Not at hallG
        obtain ⟨x0, hx0_zs, hx0_notG⟩ := hallG
        have hx0_eq : x0 = b :=
          Finset.mem_singleton.mp ((Finset.mem_union.mp (hmem x0 hx0_zs)).resolve_right hx0_notG)
        rcases lt_or_ge zs.length (l + 2) with hlt | hge
        · have hsh : ShapedFacts.Shape zs l := fact_shape hf
          have hsh' : ShapedFacts.Shape (zs.map φ) l :=
            (shape_map_iff_of_strictMonoOn hmono hmem).mp hsh
          exact (fact_iff_shape_of_len_lt (by simpa using hlt)).mpr hsh'
        · -- Impossible: `Blocks D` forces every element of `zs.dropLast` to be `< D`,
          -- but `zs.dropLast` has at least 2 distinct elements while `({b} ∪ G) ∩ Iio D = {b}`.
          exfalso
          have hbelow : ∀ z ∈ zs.dropLast, z < D :=
            (least_blocks reg).below reg hf hge ⟨x0, hx0_zs, hx0_eq ▸ hbD⟩
          have hl : 0 < l := (fact_shape hf).2.1
          have hdl_len : 2 ≤ zs.dropLast.length := by
            rw [List.length_dropLast]
            omega
          have h0_lt : 0 < zs.dropLast.length := by omega
          have h1_lt : 1 < zs.dropLast.length := by omega
          have hz0_mem : zs.dropLast[0] ∈ zs := List.mem_of_mem_dropLast (List.getElem_mem h0_lt)
          have hz1_mem : zs.dropLast[1] ∈ zs := List.mem_of_mem_dropLast (List.getElem_mem h1_lt)
          have hz0_lt : zs.dropLast[0] < D := hbelow _ (List.getElem_mem h0_lt)
          have hz1_lt : zs.dropLast[1] < D := hbelow _ (List.getElem_mem h1_lt)
          have hz0_eq : zs.dropLast[0] = b :=
            Finset.mem_singleton.mp ((Finset.mem_union.mp (hmem _ hz0_mem)).resolve_right
              (fun hyG => (hG _ hyG).not_gt hz0_lt))
          have hz1_eq : zs.dropLast[1] = b :=
            Finset.mem_singleton.mp ((Finset.mem_union.mp (hmem _ hz1_mem)).resolve_right
              (fun hyG => (hG _ hyG).not_gt hz1_lt))
          have hpair : zs.dropLast.Pairwise (· < ·) :=
            (fact_shape hf).1.sublist (List.dropLast_sublist zs)
          have hlt01 : zs.dropLast[0] < zs.dropLast[1] :=
            List.pairwise_iff_getElem.mp hpair 0 1 h0_lt h1_lt (by omega)
          rw [hz0_eq, hz1_eq] at hlt01
          exact lt_irrefl b hlt01
    have hpc : PosCopy D (({b} : Finset Ω) ∪ G) φ := ⟨hmono, hfix, hpos⟩
    have hflt : ∀ x ∈ ({b} : Finset Ω) ∪ G, φ x < D := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxb | hxG
      · rw [Finset.mem_singleton.mp hxb, hφ_b]; exact hbD
      · rw [hφ_G x hxG]; exact (hg x hxG).2
    obtain ⟨xs, l, hxsG, hlen, hsh, hnf, hf⟩ := hloss.2.2 φ hpc hflt
    have hmap : xs.map φ = xs.map g := List.map_congr_left (fun x hx => hφ_G x (hxsG x hx))
    rw [hmap] at hf
    exact hnf ((hcopy.2.2 xs l hxsG).mpr hf)
  · exact highLoss_singleton_of_noSignedCopyIn reg hbD hG

/-- Unconditional equivalence of `CofinalSignedCopy reg D` and absence of singleton `HighLoss`. -/
theorem cofinalSignedCopy_iff_not_highLoss_singleton :
    CofinalSignedCopy reg D ↔
      ∀ b < D, ∀ G : Finset Ω, (∀ y ∈ G, D ≤ y) → ¬ HighLoss D {b} G := by
  constructor
  · intro hcof b hbD G hG hloss
    have hno := (highLoss_singleton_iff_noSignedCopyIn reg hbD hG).mp hloss
    obtain ⟨g, hcopy, hg⟩ := hcof G hG b hbD
    exact hno g hcopy hg
  · intro hnot G hG b hbD
    by_contra hno
    apply hnot b hbD G hG
    rw [highLoss_singleton_iff_noSignedCopyIn reg hbD hG]
    intro g hcopy hg
    exact hno ⟨g, hcopy, hg⟩

end HighLossAnatomy

/-! ### 4. Unconditional low-parameter compression and top-band gap localization -/

section LowParameterCompression

include reg

/-- **Unconditional low-parameter compression for `HighLoss`:**
for any `a` with `Blocks a`, `(Set.Iio a).Countable`, and `posNext a < D`,
all parameters of `F` strictly below `a` can be collapsed to the single point `posNext a`. -/
theorem highLoss_compress_low (hb : Blocks a) (ca : (Set.Iio a).Countable)
    (hnext : posNext a < D) (hloss : HighLoss D F G) :
    HighLoss D (insert (posNext a) (F.filter (a ≤ ·))) G := by
  classical
  let b := posNext a
  let F_lo := F.filter (· < a)
  let F_hi := F.filter (a ≤ ·)
  let F' := insert b F_hi
  have hab : a ≤ b := (posNext_spec reg ca).1
  have hcov : PosCovers a b := (posNext_spec reg ca).2.1
  have haD : a < D := hab.trans_lt hnext
  have hF'_lt : ∀ x ∈ F', x < D := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxhi
    · exact hnext
    · exact hloss.1 x (Finset.mem_filter.mp hxhi).1
  refine ⟨hF'_lt, hloss.2.1, ?_⟩
  intro g hpc hglt
  by_contra hnotAdds
  let φ : Ω → Ω := fun x => if x < a then x else g x
  have hφ_lo : ∀ x ∈ F_lo, φ x = x := fun x hx => if_pos (Finset.mem_filter.mp hx).2
  have hφ_hi : ∀ x ∈ F_hi, φ x = x := fun x hx => by
    have hxa : a ≤ x := (Finset.mem_filter.mp hx).2
    have hxD : x < D := hloss.1 x (Finset.mem_filter.mp hx).1
    have hxF' : x ∈ F' ∪ G := Finset.mem_union_left _ (Finset.mem_insert_of_mem hx)
    rw [show φ x = g x from if_neg hxa.not_gt]
    exact hpc.2.1 x hxF' hxD
  have hφ_G : ∀ y ∈ G, φ y = g y := fun y hy => if_neg (haD.le.trans (hloss.2.1 y hy)).not_gt
  have hgb : g b = b :=
    hpc.2.1 b (Finset.mem_union_left _ (Finset.mem_insert_self _ _)) hnext
  have hb_lt_gG : ∀ y ∈ G, b < g y := fun y hy =>
    hgb ▸ hpc.1 b (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      y (Finset.mem_union_right _ hy) (hnext.trans_le (hloss.2.1 y hy))
  have hmono : ∀ x ∈ F ∪ G, ∀ y ∈ F ∪ G, x < y → φ x < φ y := by
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hxF | hxG <;>
      rcases Finset.mem_union.mp hy with hyF | hyG
    · have hfx : φ x = x :=
        (lt_or_ge x a).elim (fun h => hφ_lo x (Finset.mem_filter.mpr ⟨hxF, h⟩))
          (fun h => hφ_hi x (Finset.mem_filter.mpr ⟨hxF, h⟩))
      have hfy : φ y = y :=
        (lt_or_ge y a).elim (fun h => hφ_lo y (Finset.mem_filter.mpr ⟨hyF, h⟩))
          (fun h => hφ_hi y (Finset.mem_filter.mpr ⟨hyF, h⟩))
      rw [hfx, hfy]; exact hxy
    · rcases lt_or_ge x a with hxa | hax
      · rw [hφ_lo x (Finset.mem_filter.mpr ⟨hxF, hxa⟩), hφ_G y hyG]
        exact hxa.trans_le (hab.trans (hb_lt_gG y hyG).le)
      · rw [show φ x = g x from if_neg hax.not_gt, hφ_G y hyG]
        exact hpc.1 x (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxF, hax⟩)))
          y (Finset.mem_union_right _ hyG) hxy
    · exact ((hloss.1 y hyF).trans_le (hloss.2.1 x hxG)).not_gt hxy |>.elim
    · rw [hφ_G x hxG, hφ_G y hyG]
      exact hpc.1 x (Finset.mem_union_right _ hxG) y (Finset.mem_union_right _ hyG) hxy
  have hfix : ∀ x ∈ F ∪ G, x < D → φ x = x := by
    intro x hx hxD
    have hxF : x ∈ F := (Finset.mem_union.mp hx).resolve_right (fun hxG => (hloss.2.1 x hxG).not_gt hxD)
    exact (lt_or_ge x a).elim (fun h => hφ_lo x (Finset.mem_filter.mpr ⟨hxF, h⟩))
      (fun h => hφ_hi x (Finset.mem_filter.mpr ⟨hxF, h⟩))
  have hpos : ∀ zs l, (∀ z ∈ zs, z ∈ F ∪ G) → Fact zs l → Fact (zs.map φ) l := by
    intro zs l hmem hf
    by_cases hno_lo : ∀ z ∈ zs, a ≤ z
    · have hmem' : ∀ z ∈ zs, z ∈ F' ∪ G := by
        intro z hz
        rcases Finset.mem_union.mp (hmem z hz) with hzF | hzG
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzF, hno_lo z hz⟩))
        · exact Finset.mem_union_right _ hzG
      have hmap : zs.map φ = zs.map g :=
        List.map_congr_left (fun z hz => if_neg (hno_lo z hz).not_gt)
      rw [hmap]
      exact hpc.2.2 zs l hmem' hf
    · push Not at hno_lo
      obtain ⟨x0, hx0_zs, hx0_lt⟩ := hno_lo
      by_cases hall_F : ∀ z ∈ zs, z < D
      · have hmap : zs.map φ = zs :=
          (List.map_congr_left (g := id) (fun z hz => hfix z (hmem z hz) (hall_F z hz))).trans
            (List.map_id _)
        rw [hmap]; exact hf
      · push Not at hall_F
        obtain ⟨y0, hy0_zs, hy0_ge⟩ := hall_F
        rcases lt_or_ge zs.length (l + 2) with hlt | hge
        · have hsh : ShapedFacts.Shape (zs.map φ) l :=
            (shape_map_iff_of_strictMonoOn hmono hmem).mp (fact_shape hf)
          exact (fact_iff_shape_of_len_lt (by simpa using hlt)).mpr hsh
        · have hdl_lt : ∀ z ∈ zs.dropLast, z < a := hb.below reg hf hge ⟨x0, hx0_zs, hx0_lt⟩
          have hne : zs ≠ [] := by intro heq; simp [heq] at hge
          have hlast_ge : D ≤ zs.getLast hne := by
            rw [← List.dropLast_append_getLast hne] at hy0_zs
            rcases List.mem_append.mp hy0_zs with hdl | hgl
            · exact (hy0_ge.not_gt ((hdl_lt y0 hdl).trans haD)).elim
            · exact (List.mem_singleton.mp hgl) ▸ hy0_ge
          have hlast_G : zs.getLast hne ∈ G :=
            (Finset.mem_union.mp (hmem _ (List.getLast_mem hne))).resolve_left
              (fun hF => hlast_ge.not_gt (hloss.1 _ hF))
          have hdl_map : zs.dropLast.map φ = zs.dropLast :=
            (List.map_congr_left (g := id) (fun z hz => if_pos (hdl_lt z hz))).trans (List.map_id _)
          have htops := hb.tops reg (l := l) hdl_lt
            (posCovers_mono_right (hnext.le.trans hlast_ge) hcov)
            (posCovers_mono_right (hb_lt_gG _ hlast_G).le hcov)
          rw [List.dropLast_append_getLast hne] at htops
          have hf' := htops.mp hf
          rw [← List.dropLast_append_getLast hne, List.map_append, hdl_map, List.map_singleton,
            hφ_G _ hlast_G]
          exact hf'
  have hpc_φ : PosCopy D (F ∪ G) φ := ⟨hmono, hfix, hpos⟩
  have hflt_φ : ∀ x ∈ F ∪ G, φ x < D := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxF | hxG
    · rw [hfix x hx (hloss.1 x hxF)]; exact hloss.1 x hxF
    · rw [hφ_G x hxG]; exact hglt x (Finset.mem_union_right _ hxG)
  obtain ⟨xs, l, hxsG, hlen, hsh, hnf, hf⟩ := hloss.2.2 φ hpc_φ hflt_φ
  have hmap : xs.map φ = xs.map g := List.map_congr_left (fun x hx => hφ_G x (hxsG x hx))
  rw [hmap] at hf
  exact hnotAdds ⟨xs, l, hxsG, hlen, hsh, hnf, hf⟩

/-- If `Blocks a`, `(Set.Iio a).Countable`, `posNext a < D`, and every parameter of `F` lies
below `a`, then `HighLoss D F G` compresses to singleton `HighLoss D {posNext a} G` (hence
`NoSignedCopyIn reg (posNext a) D G`). -/
theorem highLoss_compress_to_singleton (hb : Blocks a) (ca : (Set.Iio a).Countable)
    (hnext : posNext a < D) (hFa : ∀ x ∈ F, x < a) (hloss : HighLoss D F G) :
    HighLoss D {posNext a} G ∧ NoSignedCopyIn reg (posNext a) D G := by
  have hfilt : F.filter (a ≤ ·) = ∅ :=
    Finset.filter_eq_empty_iff.mpr (fun x hx => (hFa x hx).not_ge)
  have hcomp := highLoss_compress_low reg hb ca hnext hloss
  rw [hfilt] at hcomp
  change HighLoss D {posNext a} G at hcomp
  exact ⟨hcomp, (highLoss_singleton_iff_noSignedCopyIn reg hnext hloss.2.1).mp hcomp⟩

/-- Low-parameter compression at `positive reg m` whenever `positive reg (m + 1) < D`. -/
theorem highLoss_compress_positive (hm : positive reg (m + 1) < D) (hloss : HighLoss D F G) :
    HighLoss D (insert (positive reg (m + 1)) (F.filter (positive reg m ≤ ·))) G := by
  have hm' : posNext (positive reg m) < D := (positive_succ reg m) ▸ hm
  have hcomp := highLoss_compress_low reg (positive_blocks reg m) (positive_countable reg m) hm' hloss
  rwa [← positive_succ reg m] at hcomp

/-- **Simultaneous top-band localization of `signed_gap` on the stabilizing branch:**
if `D < C` and `∃ n, positive reg n = D`, let `n₀ ≥ 1` be the least stabilization index.
When `2 ≤ n₀`, BOTH possible obstructions (`HighLoss` and `EscapeAt`) localize into the single
top band `[positive reg (n₀ - 2), D)`. -/
theorem signed_gap_top_band (hlt : D < C) (hstab : ∃ n, positive reg n = D) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ positive reg n₀ = D ∧ positive reg (n₀ - 1) < D ∧
      ((∃ F G, (∀ x ∈ F, x < D) ∧ (2 ≤ n₀ → ∀ x ∈ F, positive reg (n₀ - 2) ≤ x) ∧
          HighLoss D F G) ∨
       (∃ p < D, (2 ≤ n₀ → positive reg (n₀ - 2) ≤ p) ∧
          EscapeAt D p ∧ posNext (posNext p) = D)) := by
  obtain ⟨n₀, hn₀_pos, hn₀_eq, _, _, hprev_lt, _, hesc_bound⟩ := stabilize_least_stage reg hstab
  refine ⟨n₀, hn₀_pos, hn₀_eq, hprev_lt, ?_⟩
  rcases signed_gap_sharp reg hlt with ⟨F, G, hloss⟩ | ⟨_, p, hpD, hesc, h2eq⟩
  · left
    by_cases h2 : 2 ≤ n₀
    · have hadd : n₀ - 2 + 1 = n₀ - 1 := by omega
      have hcomp := highLoss_compress_positive reg (m := n₀ - 2) (hadd ▸ hprev_lt) hloss
      refine ⟨insert (positive reg (n₀ - 2 + 1)) (F.filter (positive reg (n₀ - 2) ≤ ·)), G,
        hcomp.1, ?_, hcomp⟩
      intro _ x hx
      rcases Finset.mem_insert.mp hx with rfl | hxfilt
      · exact positive_mono reg (Nat.le_succ (n₀ - 2))
      · exact (Finset.mem_filter.mp hxfilt).2
    · exact ⟨F, G, hloss.1, fun h => (h2 h).elim, hloss⟩
  · right
    exact ⟨p, hpD, fun h2 => hesc_bound h2 p hpD hesc, hesc, h2eq⟩

/-- When `S < D`, `S` is not even a positive core (`¬ PosCoreI S`), so `S < posNext S ≤ D ≤ C`. -/
theorem stageOneI_lt_leastPosCoreI_not_posCoreI (hSD : S < D) :
    ¬ PosCoreI S ∧ S < posNext S ∧ posNext S ≤ D ∧ S < C := by
  have hnot : ¬ PosCoreI S := fun hpc => hSD.not_ge (leastPosCoreI_le reg hpc)
  have hlt : S < posNext S := lt_posNext_of_lt_D reg hSD
  have hle : posNext S ≤ D := posNext_le_leastPosCoreI reg hSD.le
  have hSC : S < C := hSD.trans_le (leastPosCoreI_le_leastCoreI reg)
  exact ⟨hnot, hlt, hle, hSC⟩

end LowParameterCompression

end LogicUnity.CrossRepo.ImageCoreHighLossCompression

#print axioms LogicUnity.CrossRepo.ImageCoreHighLossCompression.posCovers_of_local_D
#print axioms LogicUnity.CrossRepo.ImageCoreHighLossCompression.posNext_le_of_local_D
#print axioms LogicUnity.CrossRepo.ImageCoreHighLossCompression.local_lt_D_iff_posNext_lt
#print axioms LogicUnity.CrossRepo.ImageCoreHighLossCompression.closedHead_of_blocks_posNext_lt
#print axioms LogicUnity.CrossRepo.ImageCoreHighLossCompression.not_escapeAt_of_blocks_posNext_lt
#print axioms LogicUnity.CrossRepo.ImageCoreHighLossCompression.closedHead_of_lt_positive_add_one
#print axioms LogicUnity.CrossRepo.ImageCoreHighLossCompression.not_escapeAt_of_lt_positive_add_one
#print axioms LogicUnity.CrossRepo.ImageCoreHighLossCompression.positive_le_of_escapeAt_one
#print axioms LogicUnity.CrossRepo.ImageCoreHighLossCompression.stabilize_least_stage
#print axioms LogicUnity.CrossRepo.ImageCoreHighLossCompression.highLoss_mono
#print axioms LogicUnity.CrossRepo.ImageCoreHighLossCompression.highLoss_card_ge_three
#print axioms LogicUnity.CrossRepo.ImageCoreHighLossCompression.highLoss_empty_iff
#print axioms LogicUnity.CrossRepo.ImageCoreHighLossCompression.highLoss_singleton_iff_noSignedCopyIn
#print axioms LogicUnity.CrossRepo.ImageCoreHighLossCompression.cofinalSignedCopy_iff_not_highLoss_singleton
#print axioms LogicUnity.CrossRepo.ImageCoreHighLossCompression.highLoss_compress_low
#print axioms LogicUnity.CrossRepo.ImageCoreHighLossCompression.highLoss_compress_to_singleton
#print axioms LogicUnity.CrossRepo.ImageCoreHighLossCompression.highLoss_compress_positive
#print axioms LogicUnity.CrossRepo.ImageCoreHighLossCompression.signed_gap_top_band
#print axioms LogicUnity.CrossRepo.ImageCoreHighLossCompression.stageOneI_lt_leastPosCoreI_not_posCoreI
