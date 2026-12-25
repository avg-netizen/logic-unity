import LogicUnity.CrossRepo.RoadWalls3UniqueCore
import LogicUnity.CrossRepo.LineagesImage

/-!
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

/-- A finite part of the core lies in an isominimal set. -/
lemma exists_isominimal {X : Finset O} (hX : ∀ x ∈ X, x ∈ IsoCoreN R n) : ∃ V, X ⊆ V ∧ IsominimalN R n V := by
  induction X using Finset.induction_on with
  | empty => exact ⟨∅, by simp, isominimalN_empty⟩
  | insert a s _ ih =>
    obtain ⟨V, hV, iV⟩ := ih fun x hx => hX x (Finset.mem_insert_of_mem hx)
    obtain ⟨W, hW, iW⟩ := hX a (Finset.mem_insert_self a s)
    exact ⟨W ∪ V, Finset.insert_subset (Finset.mem_union_left _ hW) (hV.trans Finset.subset_union_right), isominimalN_union iW iV⟩

/-- A finite set has an isomorphic copy in the core that keeps its points in the core and raises no point. -/
theorem copy_in_core (hC : EveryFinsetHasIsoCopyN R n) (U : Finset O) : ∃ e : O → O, IsIsoOnN R n U e ∧
    (∀ x ∈ U, x ∈ IsoCoreN R n → e x = x) ∧ ∀ y ∈ U, e y ∈ IsoCoreN R n ∧ e y ≤ y := by
  obtain ⟨V, hV, iV⟩ := exists_isominimal (R := R) (n := n) (X := U.filter (· ∈ IsoCoreN R n)) fun x hx => (Finset.mem_filter.1 hx).2
  obtain ⟨e, he, ie⟩ := hC (V ∪ U)
  have le : ∀ y ∈ V ∪ U, e y ≤ y := fun y hy => (isoCopy_is_pointwiseLeastCov he ie).2 id (isCoveringN_id _) y hy
  refine ⟨e, ⟨he.1.mono (by simp), fun x hx y hy => he.2 x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)⟩, fun x hx hc => ?_,
    fun y hy => ⟨⟨_, Finset.mem_image_of_mem e (Finset.mem_union_right _ hy), ie⟩, le y (Finset.mem_union_right _ hy)⟩⟩
  have xV : x ∈ V := hV (Finset.mem_filter.2 ⟨hx, hc⟩)
  exact le_antisymm (le x (Finset.mem_union_right _ hx)) (iV e (he.toCoveringN.mono Finset.subset_union_left) x xV)

/-- `a` is the least ordinal outside the core, `b` the next point of the core. -/
structure Gap (R : Rows) (n : ℕ) (a b : O) : Prop where
  low : ∀ x < a, x ∈ IsoCoreN R n
  mem : b ∈ IsoCoreN R n
  lt : a < b
  out : ∀ x, a ≤ x → x < b → x ∉ IsoCoreN R n

namespace Gap
variable {a b : O} (g : Gap R n a b) (hC : EveryFinsetHasIsoCopyN R n)
include g

lemma below {x : O} (h : x ∈ IsoCoreN R n) (l : x < b) : x < a := lt_of_not_ge fun h' => g.out x h' l h

include hC

/-- Over any finite part `V` of the core, `a` has copies in the core, cofinal below `a`. -/
theorem copies {V : Finset O} (hV : ∀ x ∈ V, x ∈ IsoCoreN R n) {q : O} (hq : q < a) :
    ∃ e : O → O, IsIsoOnN R n (insert a V) e ∧ (∀ x ∈ V, e x = x) ∧ q < e a ∧ e a < a ∧ e a ∈ IsoCoreN R n := by
  obtain ⟨e, he, fix, core⟩ := copy_in_core hC (insert a (insert q V))
  have ha : a ∈ insert a (insert q V) := Finset.mem_insert_self _ _
  have hq' : q ∈ insert a (insert q V) := by simp
  have sub : insert a V ⊆ insert a (insert q V) := Finset.insert_subset_insert _ (Finset.subset_insert _ _)
  refine ⟨e, ⟨he.1.mono (Finset.coe_subset.2 sub), fun x hx y hy => he.2 x (sub hx) y (sub hy)⟩, fun x hx => fix x (sub (Finset.mem_insert_of_mem hx)) (hV x hx),
    ?_, lt_of_le_of_ne (core a ha).2 fun h => g.out a le_rfl g.lt (h ▸ (core a ha).1), (core a ha).1⟩
  rw [← fix q hq' (g.low q hq)]
  exact he.1 hq' ha hq

variable (hR : presents (· ≤ n) false R) (hn : 1 ≤ n)
include hR hn

/-- The least ordinal outside the core is `≤₁` the next point of the core. -/
theorem row : R 1 a b := by
  refine (rows1_iff_isoReflects hR hn g.lt.le).2 fun X Y hX hY => ?_
  obtain ⟨e, he, fix, core⟩ := copy_in_core hC (X ∪ Y)
  exact ⟨e, he, fun x hx => fix x (Finset.mem_union_left _ hx) (g.low x (hX x hx)), fun y hy =>
    g.below (core y (Finset.mem_union_right _ hy)).1 ((core y (Finset.mem_union_right _ hy)).2.trans_lt (hY y hy).2)⟩

/-- `a` and `b` reach equally far for `≤₁`. -/
theorem reach {V : Finset O} (iV : IsominimalN R n V) (hb : b ∈ V) {c : O} (bc : R 1 b c) (top : ∀ y ∈ V, R 1 b y → y ≤ c) (z : O) (az : a ≤ z) :
    R 1 a z ↔ z ≤ c := by
  have L := rowsN_laws1 hR hn
  refine ⟨fun h => le_of_not_gt fun cz => ?_, fun zc => L.between (L.trans (g.row hC hR hn) bc) az zc⟩
  have bc' := L.le bc
  let Y := V.filter (R 1 b)
  let X := V.filter (· < b)
  have mV : ∀ x ∈ V, x ∈ IsoCoreN R n := fun x hx => ⟨V, hx, iV⟩
  have hX : ∀ x ∈ X, x < a := fun x hx => g.below (mV x (Finset.mem_filter.1 hx).1) (Finset.mem_filter.1 hx).2
  have mY : ∀ {y}, y ∈ V → R 1 b y → y ∈ Y := fun h h' => Finset.mem_filter.2 ⟨h, h'⟩
  obtain ⟨f, hf, fX, fY⟩ := (rows1_iff_isoReflects hR hn az).1 h X Y hX fun y hy => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
    exact ⟨g.lt.le.trans (L.le h2), (top y h1 h2).trans_lt cz⟩
  let G : O → O := fun x => if R 1 b x then f x else x
  have Gf : ∀ x ∈ V, (x < b ∨ R 1 b x) → G x = f x := fun x hx h => by
    by_cases hb : R 1 b x
    · exact if_pos hb
    · rw [show G x = x from if_neg hb, fX x (Finset.mem_filter.2 ⟨hx, h.resolve_right hb⟩)]
  have mem : ∀ x ∈ V, (x < b ∨ R 1 b x) → x ∈ X ∪ Y := fun x hx h => Finset.mem_union.2 (h.imp (fun h => Finset.mem_filter.2 ⟨hx, h⟩) (mY hx))
  have Gle : ∀ x ∈ V, G x ≤ x := fun x hx => by
    by_cases h : R 1 b x
    · rw [show G x = f x from if_pos h]; exact (fY x (mY hx h)).le.trans (g.lt.le.trans (L.le h))
    · exact (if_neg h).le
  have split : ∀ x ∈ V, ∀ y ∈ V, x ≤ y → (y < b ∨ R 1 b y) → (x < b ∨ R 1 b x) := fun x _ y _ xy h =>
    (lt_or_ge x b).imp_right fun bx => L.between (h.resolve_left (bx.trans xy).not_gt) bx xy
  have cov : IsCoveringN R n V G := by
    refine ⟨fun x hx y hy xy => ?_, fun x hx y hy k k1 kn r => ?_⟩
    · by_cases h : y < b ∨ R 1 b y
      · have h' := split x hx y hy xy.le h
        rw [Gf x hx h', Gf y hy h]
        exact hf.1 (mem x hx h') (mem y hy h) xy
      · rw [show G y = y from if_neg (not_or.1 h).2]
        exact (Gle x hx).trans_lt xy
    · have xy := rowsN_le hR kn r
      by_cases h : y < b ∨ R 1 b y
      · have h' := split x hx y hy xy h
        rw [Gf x hx h', Gf y hy h]
        exact (hf.2 x (mem x hx h') y (mem y hy h) k k1 kn).2 r
      · have h' : ¬ R 1 b x := fun bx => h (.inr (L.trans bx (rowsN_mono hR le_rfl k1 kn r)))
        rw [show G y = y from if_neg (not_or.1 h).2, show G x = x from if_neg h']
        exact r
  have bb : R 1 b b := L.refl b
  have := iV G cov b hb
  rw [show G b = f b from if_pos bb] at this
  exact this.not_gt ((fY b (mY hb bb)).trans g.lt)

/-- `b` has a relation of a higher row that `a` does not have. -/
theorem relation {V : Finset O} (iV : IsominimalN R n V) (hb : b ∈ V) :
    (∃ k, 2 ≤ k ∧ k ≤ n ∧ ∃ s ∈ V, b < s ∧ R k b s ∧ ¬ R k a s) ∨ ∃ k, 3 ≤ k ∧ k ≤ n ∧ ∃ x ∈ V, x < a ∧ R k x b ∧ ¬ R k x a := by
  by_contra con
  rw [not_or] at con
  obtain ⟨up, dn⟩ := con
  push Not at up dn
  have L := rowsN_laws1 hR hn
  have ab := g.row hC hR hn
  have mV : ∀ x ∈ V, x ∈ IsoCoreN R n := fun x hx => ⟨V, hx, iV⟩
  let G : O → O := fun x => if x = b then a else x
  have Gb : G b = a := if_pos rfl
  have Gn : ∀ {x}, x ≠ b → G x = x := fun h => if_neg h
  have cov : IsCoveringN R n V G := by
    refine ⟨fun x hx y hy xy => ?_, fun x hx y hy k k1 kn r => ?_⟩
    · by_cases ex : x = b
      · subst ex; rw [Gb, Gn xy.ne']; exact g.lt.trans xy
      by_cases ey : y = b
      · subst ey; rw [Gb, Gn ex]; exact g.below (mV x hx) xy
      · rw [Gn ex, Gn ey]; exact xy
    · have xy := rowsN_le hR kn r
      by_cases ex : x = b
      · subst ex
        by_cases ey : y = x
        · subst ey; exact rowsN_refl hR kn _
        rw [Gb, Gn ey]
        rcases k1.eq_or_lt with rfl | k2
        · exact L.trans ab r
        · exact up k k2 kn y hy (lt_of_le_of_ne xy (Ne.symm ey)) r
      by_cases ey : y = b
      · subst ey
        have xa := g.below (mV x hx) (lt_of_le_of_ne xy ex)
        rw [Gb, Gn ex]
        rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | k3
        · exact L.between r xa.le g.lt.le
        · exact R3FirstLaws.row_succ_respects hR (show 1 ≤ 1 by decide) (show 1 ≤ n by omega) (show 2 ≤ n by omega) xa.le r ab
        · exact dn k k3 kn x hx xa r
      · rw [Gn ex, Gn ey]; exact r
  have := iV G cov b hb
  rw [Gb] at this
  exact this.not_gt g.lt

end Gap

/-- For order 1 the core has no gap. -/
theorem no_gap_one (hC : EveryFinsetHasIsoCopyN R 1) (hR : presents (· ≤ 1) false R) {a b : O} : ¬ Gap R 1 a b := by
  intro g
  obtain ⟨V, hb, iV⟩ := g.mem
  rcases g.relation hC hR le_rfl iV hb with ⟨k, h1, h2, -⟩ | ⟨k, h1, h2, -⟩ <;> omega

/-- Without a gap the core contains all ordinals below its points. -/
theorem exists_gap {x y : O} (hx : x ∉ IsoCoreN R n) (hy : y ∈ IsoCoreN R n) (xy : x < y) : ∃ a b, Gap R n a b := by
  obtain ⟨a, ha, amin⟩ := (wellFounded_lt (α := O)).has_min {x | x ∉ IsoCoreN R n} ⟨x, hx⟩
  have ay : a < y := (not_lt.1 (amin x hx)).trans_lt xy
  obtain ⟨b, ⟨hb, ab⟩, bmin⟩ := (wellFounded_lt (α := O)).has_min {z | z ∈ IsoCoreN R n ∧ a < z} ⟨y, hy, ay⟩
  refine ⟨a, b, fun z hz => by_contra fun h => amin z h hz, hb, ab, fun z az zb h => ?_⟩
  exact bmin z ⟨h, lt_of_le_of_ne az fun e => ha (e ▸ h)⟩ zb

/-- **If the order isomorphism `p` of the core with an ordinal keeps the rows, the core has no gap** (and `p` is the identity on it). -/
theorem initial_of_collapse {p : O → O} (inc : ∀ x ∈ IsoCoreN R n, ∀ y ∈ IsoCoreN R n, x < y → p x < p y)
    (onto : ∀ x ∈ IsoCoreN R n, ∀ z < p x, ∃ y ∈ IsoCoreN R n, p y = z)
    (rows : ∀ x ∈ IsoCoreN R n, ∀ y ∈ IsoCoreN R n, ∀ k, 1 ≤ k → k ≤ n → R k x y → R k (p x) (p y)) :
    (∀ x ∈ IsoCoreN R n, p x = x) ∧ ∀ x ∈ IsoCoreN R n, ∀ y < x, y ∈ IsoCoreN R n := by
  have id' : ∀ x ∈ IsoCoreN R n, p x = x := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
    intro hx
    refine le_antisymm (le_of_not_gt fun lt => ?_) ?_
    · obtain ⟨y, hy, e⟩ := onto x hx x lt
      have yx : y < x := by
        rcases lt_trichotomy y x with h | h | h
        · exact h
        · exact absurd e (h ▸ lt.ne')
        · exact absurd (inc x hx y hy h) (by rw [e]; exact lt.not_gt)
      exact yx.ne ((ih y yx hy).symm.trans e)
    · obtain ⟨V, hV, iV⟩ := hx
      exact iV p ⟨fun x hx y hy => inc x ⟨V, hx, iV⟩ y ⟨V, hy, iV⟩, fun x hx y hy => rows x ⟨V, hx, iV⟩ y ⟨V, hy, iV⟩⟩ x hV
  refine ⟨id', fun x hx y yx => ?_⟩
  obtain ⟨z, hz, e⟩ := onto x hx y (by rwa [id' x hx])
  rwa [← e, id' z hz]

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

/-- The order isomorphism of the core with an ordinal does not keep the rows, for `n ≥ 3`. -/
theorem collapse_fails (hR : presents (· ≤ n) false R) (n3 : 3 ≤ n) {p : O → O}
    (inc : ∀ x ∈ IsoCoreN R n, ∀ y ∈ IsoCoreN R n, x < y → p x < p y) (onto : ∀ x ∈ IsoCoreN R n, ∀ z < p x, ∃ y ∈ IsoCoreN R n, p y = z) :
    ∃ x ∈ IsoCoreN R n, ∃ y ∈ IsoCoreN R n, ∃ k, 1 ≤ k ∧ k ≤ n ∧ R k x y ∧ ¬ R k (p x) (p y) := by
  by_contra con
  push Not at con
  obtain ⟨a, b, ab, ha, hb, -⟩ := core_not_initial hR n3
  exact ha ((initial_of_collapse inc onto con).2 b hb a ab)

/-- **Order 3.** The core is not the set of all ordinals below its supremum. It has a first gap `[a, b)`; there `a ≤₁ b`, and in every isominimal
set that contains `b` there is a point `s` with `b <₂ s`, or a point `x` with `x <₃ b`, not `x ≤₃ a`. -/
theorem first_gap_three {R : Rows} (h : presents (· ≤ 3) false R) : sourceCore 3 false R ≠ Set.Iio (coreBoundN 3) ∧
    ∃ a b, Gap R 3 a b ∧ R 1 a b ∧ ∀ V, IsominimalN R 3 V → b ∈ V → (∃ s ∈ V, b < s ∧ R 2 b s) ∨ ∃ x ∈ V, x < a ∧ R 3 x b ∧ ¬ R 3 x a := by
  have hC := RoadWalls3Unique.isoCopy_three h
  obtain ⟨x, y, xy, hx, hy, -⟩ := core_not_initial h le_rfl
  rw [RoadWalls3Unique.core_eq_isoCore h]
  refine ⟨fun e => hx (e ▸ xy.trans (show y < coreBoundN 3 from (e ▸ hy : y ∈ Set.Iio (coreBoundN 3)))), ?_⟩
  obtain ⟨a, b, g⟩ := exists_gap hx hy xy
  refine ⟨a, b, g, g.row hC h (by decide), fun V iV hb => ?_⟩
  rcases g.relation hC h (by decide) iV hb with ⟨k, k2, k3, s, hs, bs, r, -⟩ | ⟨k, k3, k3', x, hx, xa, r, nr⟩
  · exact .inl ⟨s, hs, bs, rowsN_mono h (by decide) k2 k3 r⟩
  · obtain rfl : k = 3 := by omega
    exact .inr ⟨x, hx, xa, r, nr⟩

#print axioms core_not_initial
#print axioms first_gap_three
#print axioms Gap.reach
#print axioms collapse_fails

end LogicUnity.CrossRepo.RoadWalls3CoreGap
