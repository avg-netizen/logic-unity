-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadWalls3CoreGap; 91 of 343 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.LineagesImage
import LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence
import LogicUnity.CrossRepo.RoadWalls3UniqueCore

/-! (Text of the whole file in the library; not everything it names is kept here.)

# For orders n ≥ 3 the core of pure Rₙ is not an initial segment

The core (`IsoCoreN`) is the union of the finite sets that no covering makes smaller at any point.
`limit_not_core`: if `a` is a limit of points `x ≤ₖ a`, and has no relation of a row above `k` upwards and none of a row above `k + 1` downwards,
then `a` lies in no such set: in any finite set one can put one of these `x` in the place of `a`.
`core_not_initial`: so below the least `b` with a proper `b ≤₃ c` there is a point outside the core (a limit of its `≤₂`-predecessors), and `b` and the
least such `c` are in the core. This holds for every `n ≥ 3`. For `n = 3` it is in the literature: Carlson, Patterns of resemblance of order 2
(2009), section 16 (remark); Wilken, A glimpse of Σ₃-elementarity (2020): the interval from υ_ω to υ_(ω²) and the core of R₃ are disjoint.

The rest is on the first gap, for any order `n` in which every finite set has a least isomorphic copy (for `n = 3` this is `isoCopy_three`).
`Gap R n a b`: `a` is the least ordinal outside the core, `b` the next point of the core. Then
* `Gap.copies`: over any finite part of the core `a` has copies in the core, cofinal below `a`;
* `Gap.row`: `a ≤₁ b`;
* `Gap.reach`: `a ≤₁ z` exactly up to the last point `c` with `b ≤₁ c` of any isominimal set that contains `b`;
* `Gap.relation`: `b` has, in every isominimal set that contains it, a relation of a row `k ≥ 2` that `a` does not have: `b <ₖ s` with `k ≥ 2`,
  or `x <ₖ b` with `k ≥ 3`. So for `n = 1` there is no gap (`no_gap_one`).
`first_gap_three`: for order 3 there is a first gap, with these properties. `initial_of_collapse`: if the order isomorphism of the core with an
ordinal kept the rows, there would be none; so for `n ≥ 3` it does not (`collapse_fails`).
-/

namespace LogicUnity.CrossRepo.RoadWalls3CoreGap

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnGeneralCoreHierarchy RnGeneralCarlsonRecurrence Walls3IsominimalCore Walls3IsoCoreDownwardCofinal Walls3CoverRepair RoadWalls3Values Walls3OpusCoveringReflection

open Walls3LocalizedIsoReflection

abbrev O := Ordinal.{0}

variable {R : Rows} {n : ℕ}

/-- **A limit of `≤ₖ`-predecessors without higher relations is not in the core.** -/
theorem limit_not_core (hR : presents (· ≤ n) false R) {k : ℕ} (k1 : 1 ≤ k) (kn : k ≤ n) {a : O} (h0 : 0 < a)
    (lim : ∀ q < a, ∃ x, q < x ∧ x < a ∧ R k x a) (up : ∀ s, a < s → ∀ l, k < l → l ≤ n → ¬ R l a s)
    (dn : ∀ x < a, ∀ l, k + 2 ≤ l → l ≤ n → ¬ R l x a) : a ∉ IsoCoreN R n := by
  rintro ⟨V, hV, iV⟩
  have L := rowsN_laws1 hR (k1.trans kn)
  obtain ⟨q, qa, hq⟩ : ∃ q < a, ∀ x ∈ V, x < a → x ≤ q := by
    by_cases ne : (V.filter (· < a)).Nonempty
    · obtain ⟨q, hq, m⟩ := Finset.exists_max_image _ (fun x : O => x) ne
      exact ⟨q, (Finset.mem_filter.1 hq).2, fun x hx xa => m x (Finset.mem_filter.2 ⟨hx, xa⟩)⟩
    · exact ⟨0, h0, fun x hx xa => (ne ⟨x, Finset.mem_filter.2 ⟨hx, xa⟩⟩).elim⟩
  obtain ⟨z, qz, za, zr⟩ := lim q qa
  have xz : ∀ x ∈ V, x < a → x < z := fun x hx xa => (hq x hx xa).trans_lt qz
  let G : O → O := fun x => if x = a then z else x
  have Ga : G a = z := if_pos rfl
  have Gn : ∀ {x}, x ≠ a → G x = x := fun h => if_neg h
  have cov : IsCoveringN R n V G := by
    refine ⟨fun x hx y hy xy => ?_, fun x hx y hy l l1 ln r => ?_⟩
    · by_cases ex : x = a
      · subst ex; rw [Ga, Gn xy.ne']; exact za.trans xy
      by_cases ey : y = a
      · subst ey; rw [Ga, Gn ex]; exact xz x hx xy
      · rw [Gn ex, Gn ey]; exact xy
    · have xy := rowsN_le hR ln r
      by_cases ex : x = a
      · subst ex
        by_cases ey : y = x
        · subst ey; exact rowsN_refl hR ln _
        rw [Ga, Gn ey]
        have lk : l ≤ k := le_of_not_gt fun h => up y (lt_of_le_of_ne xy (Ne.symm ey)) l h ln r
        exact rowsN_trans hR l1 ln (rowsN_mono hR l1 lk kn zr) r
      by_cases ey : y = a
      · subst ey
        have xa := lt_of_le_of_ne xy ex
        have xz' := (xz x hx xa).le
        rw [Ga, Gn ex]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' l1
        rcases Nat.eq_zero_or_pos m with rfl | m1
        · exact L.between r xz' za.le
        have mk : m ≤ k := by
          by_contra h
          exact dn x xa (m + 1) (by omega) ln r
        exact R3FirstLaws.row_succ_respects hR m1 (show m ≤ n by omega) ln xz' r (rowsN_mono hR m1 mk kn zr)
      · rw [Gn ex, Gn ey]; exact r
  have := iV G cov a hV
  rw [Ga] at this
  exact this.not_gt za

/-- For every order `n ≥ 3` there is a proper `≤₃`-pair. -/
lemma exists_third_pair (hR : presents (· ≤ n) false R) (n3 : 3 ≤ n) : ∃ b c, b < c ∧ R 3 b c := by
  obtain ⟨f, mono, hf, lt, -⟩ := RoadWalls3Unique.pattern_least (presents_canon (· ≤ 3) false) Lineages.triple_pattern
  have hs := Lineages.triple_size
  let i : Fin (size Lineages.tripleCode) := ⟨0, by omega⟩
  let j : Fin (size Lineages.tripleCode) := ⟨1, by omega⟩
  refine ⟨f i, f j, mono (show i < j by simp [i, j]), ?_⟩
  refine ((all_row_coreAgreement_N hR (by decide) (fun r _ h => (h.trans n3 : r ≤ n)) (f j) (lt j).le 3 le_rfl (f i)).1).2 ?_
  exact (hf 3 le_rfl i j).2 ((Lineages.triple_rel le_rfl (show 0 < 3 by decide) (show 1 < 3 by decide)).2 (show 0 ≤ 1 by decide))

/-- **For every order `n ≥ 3` the core is not an initial segment of the ordinals.** The point `a` is a limit of its `≤₂`-predecessors and lies
below the least `b` that has a proper `≤₃`-successor; `b` is in the core, `a` is not. -/
theorem core_not_initial (hR : presents (· ≤ n) false R) (n3 : 3 ≤ n) : ∃ a b, a < b ∧ a ∉ IsoCoreN R n ∧ b ∈ IsoCoreN R n ∧
    (∀ q < a, ∃ x, q < x ∧ x < a ∧ R 2 x a) ∧ (∃ c, b < c ∧ R 3 b c) ∧ ∀ x < b, ∀ c, x < c → ¬ R 3 x c := by
  obtain ⟨b', c', h1, h2⟩ := exists_third_pair hR n3
  obtain ⟨b, ⟨c₀, h3, h4⟩, bmin⟩ := (wellFounded_lt (α := O)).has_min {b | ∃ c, b < c ∧ R 3 b c} ⟨b', c', h1, h2⟩
  obtain ⟨c, ⟨bc, r⟩, cmin⟩ := (wellFounded_lt (α := O)).has_min {c | b < c ∧ R 3 b c} ⟨c₀, h3, h4⟩
  have src : ∀ x < b, ∀ c, x < c → ¬ R 3 x c := fun x xb c xc h => bmin x ⟨c, xc, h⟩ xb
  have b0 : 0 < b := (strict_row_source_isLimit hR (show 0 < 3 by decide) n3 bc r).bot_lt
  obtain ⟨a, a0, ab, lim⟩ := R3FirstLaws.third_source_limit_of_rowTwo_limits hR (show 1 ≤ n by omega) (show 2 ≤ n by omega) n3 bc r 0 b0
  refine ⟨a, b, ab, ?_, ⟨{b, c}, by simp, fun f hf => ?_⟩, lim, ⟨c, bc, r⟩, src⟩
  · exact limit_not_core hR (k := 2) (by decide) (by omega) a0 lim (fun s as l l3 ln h => src a ab s as (rowsN_mono hR (by decide) l3 ln h))
      fun x xa l l4 ln h => src x (xa.trans ab) a xa (rowsN_mono hR (by decide) (by omega) ln h)
  have fl : f b < f c := hf.1 b (by simp) c (by simp) bc
  have fr : R 3 (f b) (f c) := hf.2 b (by simp) c (by simp) 3 (by decide) n3 r
  have fb : b ≤ f b := le_of_not_gt fun h => src _ h _ fl fr
  have fc : c ≤ f c := by
    by_contra h
    have h := not_le.1 h
    rcases fb.eq_or_lt with e | lt
    · exact cmin (f c) ⟨by rwa [← e] at fl, by rwa [← e] at fr⟩ h
    · obtain ⟨g, hg, -, gl⟩ := (rows1_iff_isoReflects hR (by omega) bc.le).1 (rowsN_mono hR le_rfl (by decide) n3 r) ∅ {f b, f c}
        (by simp) (by
          intro y hy
          rcases Finset.mem_insert.1 hy with rfl | hy
          · exact ⟨fb, fl.trans h⟩
          · rw [Finset.mem_singleton.1 hy]; exact ⟨fb.trans fl.le, h⟩)
      have m1 : f b ∈ (∅ ∪ {f b, f c} : Finset O) := by simp
      have m2 : f c ∈ (∅ ∪ {f b, f c} : Finset O) := by simp
      exact src _ (gl _ (by simp)) _ (hg.1 m1 m2 fl) ((hg.2 _ m1 _ m2 3 (by decide) n3).2 fr)
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact fb
  · rw [Finset.mem_singleton.1 hx]; exact fc

end LogicUnity.CrossRepo.RoadWalls3CoreGap
