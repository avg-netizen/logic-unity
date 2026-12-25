import LogicUnity.CrossRepo.RoadOrderThreePlainProof
import LogicUnity.CrossRepo.RoadChainsTwo

/-!
# Sound rules do not generate initial segments, for orders n ≥ 3

For order 2 with addition Carlson's rules generate from each least set an initial segment of the ordinals (2009, Lemma 14.9). For orders n ≥ 3, pure and
with addition, no sound rules do this, since the core has a gap (`gap`).

* `Str G`: a linear order G with relations and a graph of sums. Nothing is asked of them.
* `Sound`: each point of G lies in a finite closed part T ("a stage") such that each covering of T in Rₙ extends to an increasing map of G into the
  ordinals. The extension need not keep relations or sums. A structure that is the union of finite stages, each of which arises from the one before by a
  rule under which coverings extend, has this property.
* `Initial h`: h is an isomorphism of G onto an initial segment of Rₙ; of the relations only one direction is asked.

Results: `mem_core`: then all points of the segment are in the core. `lt_of_not_core`: so it lies below each ordinal outside the core. `rules_gap`: for n ≥ 3 there is
a least set U with a point above all such segments. `no_generation`: so no assignment of sound structures to the least sets gives initial segments that
contain them. `no_covering`, `no_chain`: for n = 3 no such segment contains a covering of U, or a chain of L + 1 points for ≤₁, ≤₂, ≤₃, for one fixed L.

Nothing is said here on rules that only reach cofinally many points of the core, or that decide the order of the values.
-/

namespace LogicUnity.OrderThree

open Ordinal OriginalProblems.Patterns LogicUnity.CrossRepo

set_option autoImplicit false

universe u

/-- Relations and a graph of sums on G. -/
structure Str (G : Type u) where
  rel : ℕ → G → G → Prop
  sum : G → G → G → Prop

section Defs
variable {G : Type u} [LinearOrder G]

/-- T is closed: if x in T is a sum of two smaller points of G, then of two smaller points of T. -/
def Str.ClosedIn (S : Str G) (plus : Bool) (T : Finset G) : Prop :=
  plus = true → ∀ x ∈ T, (∃ a b, a < x ∧ b < x ∧ S.sum a b x) → ∃ a ∈ T, ∃ b ∈ T, a < x ∧ b < x ∧ S.sum a b x

/-- f is a covering of the part T in Rₙ or Rₙ⁺. -/
structure Str.CoversOn (S : Str G) (n : ℕ) (plus : Bool) (T : Finset G) (f : G → Ord) : Prop where
  mono : ∀ x ∈ T, ∀ y ∈ T, x < y → f x < f y
  rel : ∀ x ∈ T, ∀ y ∈ T, ∀ k, 1 ≤ k → k ≤ n → S.rel k x y → Le n plus k (f x) (f y)
  sums : plus = true → ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, S.sum x y z ↔ f x + f y = f z
  closed : Closed plus (T.image f)

/-- **Sound**: each point lies in a finite closed part T such that each covering of T extends to an increasing map of G into the ordinals. -/
def Str.Sound (S : Str G) (n : ℕ) (plus : Bool) : Prop :=
  ∀ t : G, ∃ T : Finset G, t ∈ T ∧ S.ClosedIn plus T ∧ ∀ f, S.CoversOn n plus T f → ∃ g : G → Ord, StrictMono g ∧ ∀ x ∈ T, g x = f x

/-- h maps G onto an initial segment of the ordinals, keeps the relations, and keeps sums in both directions. -/
structure Str.Initial (S : Str G) (n : ℕ) (plus : Bool) (h : G → Ord) : Prop where
  mono : StrictMono h
  lower : ∀ x, ∀ β < h x, ∃ y, h y = β
  rel : ∀ x y k, 1 ≤ k → k ≤ n → S.rel k x y → Le n plus k (h x) (h y)
  sums : plus = true → ∀ x y z, S.sum x y z ↔ h x + h y = h z

end Defs

section Main
variable {G : Type u} [LinearOrder G] {S : Str G} {n : ℕ} {plus : Bool} {h : G → Ord}

/-- An isomorphism onto an initial segment lies below every increasing map. -/
lemma le_of_lower (hm : StrictMono h) (hl : ∀ x, ∀ β < h x, ∃ y, h y = β) {g : G → Ord} (hg : StrictMono g) (x : G) : h x ≤ g x := by
  suffices H : ∀ β : Ord, ∀ x, h x = β → h x ≤ g x from H _ x rfl
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    rintro x rfl
    by_contra hc
    obtain ⟨y, hy⟩ := hl x _ (not_le.1 hc)
    have yx : y < x := hm.lt_iff_lt.1 (hy.trans_lt (not_le.1 hc))
    exact ((ih _ (hm yx) y rfl).trans_lt (hg yx)).ne hy

/-- **All points of an initial segment that sound rules generate are in the core.** For every order n, pure and with addition. -/
theorem mem_core (hS : S.Sound n plus) (hh : S.Initial n plus h) (t : G) : h t ∈ CovCore n plus := by
  classical
  obtain ⟨T, tT, cT, ext⟩ := hS t
  have cl : Closed plus (T.image h) := by
    intro hp x hx hs
    obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨a, b, ha, hb, e⟩ := hs
    obtain ⟨a, rfl⟩ := hh.lower x a ha
    obtain ⟨b, rfl⟩ := hh.lower x b hb
    obtain ⟨a, aT, b, bT, ha, hb, e⟩ := cT hp x hxT ⟨a, b, hh.mono.lt_iff_lt.1 ha, hh.mono.lt_iff_lt.1 hb, (hh.sums hp _ _ _).2 e⟩
    exact ⟨_, Finset.mem_image_of_mem h aT, _, Finset.mem_image_of_mem h bT, hh.mono ha, hh.mono hb, (hh.sums hp _ _ _).1 e⟩
  refine ⟨T.image h, ⟨cl, fun F hF le x hx => le_antisymm (le x hx) ?_⟩, Finset.mem_image_of_mem h tT⟩
  have im : ∀ {x}, x ∈ T → h x ∈ T.image h := fun hx => Finset.mem_image_of_mem h hx
  obtain ⟨g, hg, eg⟩ := ext (F ∘ h) ⟨fun x hx y hy l => hF.mono _ (im hx) _ (im hy) (hh.mono l),
    fun x hx y hy k k1 kn r => hF.rel _ (im hx) _ (im hy) k k1 kn (hh.rel x y k k1 kn r),
    fun hp x hx y hy z hz => (hh.sums hp x y z).trans (hF.sums hp _ (im hx) _ (im hy) _ (im hz)), by rw [← Finset.image_image]; exact hF.closed⟩
  obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.1 hx
  exact (le_of_lower hh.mono hh.lower hg x).trans_eq (eg x hxT)

/-- So the segment lies below every ordinal outside the core. -/
theorem lt_of_not_core (hS : S.Sound n plus) (hh : S.Initial n plus h) {a : Ord} (ha : a ∉ CovCore n plus) (t : G) : h t < a := by
  by_contra hc
  rcases (not_lt.1 hc).eq_or_lt with e | l
  · exact ha (e ▸ mem_core hS hh t)
  · obtain ⟨y, rfl⟩ := hh.lower t a l
    exact ha (mem_core hS hh y)

end Main

section Pure
open Walls3IsominimalCore Walls3OpusCoveringReflection RnGeneralCarlsonRecurrence RnGeneralCoreHierarchy Walls3CoverRepair Walls3LocalizedIsoReflection
open Proofs.N27 Proofs.N61
private abbrev O := Ordinal.{0}

/-- As `RoadWalls3CoreGap.limit_not_core`, with the same covering, for sets that are only minimal among their coverings. -/
lemma limit_not_minimal {R : Rows} {n : ℕ} (hR : presents (· ≤ n) false R) {k : ℕ} (k1 : 1 ≤ k) (kn : k ≤ n) {a : O} (h0 : 0 < a)
    (lim : ∀ q < a, ∃ x, q < x ∧ x < a ∧ R k x a) (up : ∀ s, a < s → ∀ l, k < l → l ≤ n → ¬ R l a s)
    (dn : ∀ x < a, ∀ l, k + 2 ≤ l → l ≤ n → ¬ R l x a) {V : Finset O} (hV : a ∈ V) : ¬ Minimal R n V id := by
  intro iV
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
  have := iV.2 G cov (fun x _ => by by_cases ex : x = a; exacts [by rw [ex, Ga]; exact za.le, (Gn ex).le]) a hV
  rw [Ga] at this
  exact this.not_gt za

/-- The gap, for the core by coverings, in both languages. -/
theorem gap_cov (n : ℕ) (plus : Bool) (n3 : 3 ≤ n) : ∃ a b, a < b ∧ a ∉ CovCore n plus ∧ b ∈ CovCore n plus := by
  cases plus with
  | true => exact gap.2.1 n n3
  | false =>
    have hR := hQ n false
    obtain ⟨a, b, ab, na, ⟨V, bV, iV⟩, lim, -, src⟩ := RoadWalls3CoreGap.core_not_initial hR n3
    have a0 : 0 < a := pos_iff_ne_zero.2 fun h => na ⟨{a}, by simp, fun f _ x hx => by rw [Finset.mem_singleton.1 hx, h]; exact zero_le⟩
    refine ⟨a, b, ab, fun ⟨U, hU, aU⟩ => limit_not_minimal hR (k := 2) (by decide) (by omega) a0 lim
      (fun s as l l3 ln h => src a ab s as (rowsN_mono hR (by decide) l3 ln h))
      (fun x xa l l4 ln h => src x (xa.trans ab) a xa (rowsN_mono hR (by decide) (by omega) ln h)) aU (covMinimal_pure.1 hU),
      V, covMinimal_pure.2 ⟨isCoveringN_id V, fun g hg _ => iV g hg⟩, bV⟩

end Pure

/-- **For orders n ≥ 3 there is a least set U with a point b above every initial segment that sound rules generate.** -/
theorem rules_gap (n : ℕ) (plus : Bool) (n3 : 3 ≤ n) : ∃ U, CovMinimal n plus U ∧ ∃ b ∈ U, ∀ (G : Type u) [LinearOrder G] (S : Str G) (h : G → Ord),
    S.Sound n plus → S.Initial n plus h → ∀ t, h t < b := by
  obtain ⟨a, b, ab, ha, U, hU, bU⟩ := gap_cov n plus n3
  exact ⟨U, hU, b, bU, fun G _ S h hS hh t => (lt_of_not_core hS hh ha t).trans ab⟩

/-- **No sound rules generate, for every least set, an initial segment that contains it.** `G U` is what they generate from U. -/
theorem no_generation (n : ℕ) (plus : Bool) (n3 : 3 ≤ n) (G : Finset Ord → Type u) [∀ U, LinearOrder (G U)] (S : ∀ U, Str (G U)) (h : ∀ U, G U → Ord) :
    ¬ ∀ U, CovMinimal n plus U → (S U).Sound n plus ∧ (S U).Initial n plus (h U) ∧ ∀ x ∈ U, ∃ t, h U t = x := by
  intro H
  obtain ⟨U, hU, b, bU, hb⟩ := rules_gap.{u} n plus n3
  obtain ⟨hS, hh, sub⟩ := H U hU
  obtain ⟨t, rfl⟩ := sub b bU
  exact (hb _ _ _ hS hh t).false

/-- Order 3: a least set lies below all its coverings. -/
lemma le_cover {plus : Bool} {U : Finset Ord} (hU : CovMinimal 3 plus U) {f : Ord → Ord} (hf : SetCovers 3 plus U f) : ∀ x ∈ U, x ≤ f x := by
  obtain ⟨e, he, -, le⟩ := leastCopySet 3 plus (.inl rfl) U hU.1
  have idc : SetCovers 3 plus U id := ⟨⟨fun _ _ _ _ h => h, fun _ _ _ _ _ _ _ => Iff.rfl, by simpa using hU.1⟩, fun _ _ _ _ _ _ _ h => h⟩
  exact fun x hx => (hU.2 e he.covers (le id idc) x hx).symm.trans_le (le f hf x hx)

/-- **Order 3: there is a least set U such that no initial segment that sound rules generate contains a covering of U.** -/
theorem no_covering (plus : Bool) : ∃ U, CovMinimal 3 plus U ∧ ∀ (G : Type u) [LinearOrder G] (S : Str G) (h : G → Ord),
    S.Sound 3 plus → S.Initial 3 plus h → ¬ ∃ f, SetCovers 3 plus U f ∧ ∀ x ∈ U, ∃ t, h t = f x := by
  obtain ⟨U, hU, b, bU, hb⟩ := rules_gap.{u} 3 plus le_rfl
  refine ⟨U, hU, fun G _ S h hS hh ⟨f, hf, sub⟩ => ?_⟩
  obtain ⟨t, e⟩ := sub b bU
  exact ((hb G S h hS hh t).trans_le (le_cover hU hf b bU)).ne e

/-- **Order 3: for one fixed L, no initial segment that sound rules generate contains a chain of L + 1 points for ≤₁, ≤₂, ≤₃.** -/
theorem no_chain (plus : Bool) : ∃ L : ℕ, ∀ (G : Type u) [LinearOrder G] (S : Str G) (h : G → Ord), S.Sound 3 plus → S.Initial 3 plus h →
    ¬ ∃ g : ℕ → G, ∀ i j, i < j → j ≤ L → g i < g j ∧ ∀ k, 1 ≤ k → k ≤ 3 → Le 3 plus k (h (g i)) (h (g j)) := by
  obtain ⟨U, hU, b, bU, hb⟩ := rules_gap.{u} 3 plus le_rfl
  cases plus with
  | true =>
    obtain ⟨L, hL⟩ := RoadChainsTwo.core_lt_chain (hQ 3 true) (by decide) le_rfl ((covCore_add b).1 ⟨U, hU, bU⟩)
    refine ⟨L, fun G _ S h hS hh ⟨g, hg⟩ => ?_⟩
    exact ((hb G S h hS hh _).trans (hL (h ∘ g) fun i j ij jL => ⟨hh.mono (hg i j ij jL).1, fun k k1 k3 => (le_canon k1 k3 _ _).1 ((hg i j ij jL).2 k k1 k3)⟩)).false
  | false =>
    refine ⟨U.card, fun G _ S h hS hh ⟨g, hg⟩ => ?_⟩
    let e := U.orderIsoOfFin rfl
    let f : Ord → Ord := fun x => if hx : x ∈ U then h (g (e.symm ⟨x, hx⟩)) else 0
    have hf : ∀ x (hx : x ∈ U), f x = h (g (e.symm ⟨x, hx⟩)) := fun x hx => dif_pos hx
    have lt : ∀ x (hx : x ∈ U) y (hy : y ∈ U), x < y → (e.symm ⟨x, hx⟩ : ℕ) < e.symm ⟨y, hy⟩ := fun x hx y hy l => e.symm.strictMono (show (⟨x, hx⟩ : U) < ⟨y, hy⟩ from l)
    have c : SetCovers 3 false U f := by
      refine ⟨⟨fun x hx y hy l => ?_, fun h => (Bool.false_ne_true h).elim, fun h => (Bool.false_ne_true h).elim⟩, fun x hx y hy k k1 k3 r => ?_⟩
      · rw [hf x hx, hf y hy]; exact hh.mono (hg _ _ (lt x hx y hy l) (e.symm ⟨y, hy⟩).2.le).1
      · rw [hf x hx, hf y hy]
        obtain ⟨xy, -⟩ := (le_iff ..).1 r
        rcases xy.eq_or_lt with rfl | l
        · exact (le_canon k1 k3 _ _).2 (RnHardWall.rows_refl_of_allowed (hQ 3 false) k1 k3 _)
        · exact (hg _ _ (lt x hx y hy l) (e.symm ⟨y, hy⟩).2.le).2 k k1 k3
    have := le_cover hU c b bU
    rw [hf b bU] at this
    exact ((hb G S h hS hh _).trans_le this).false

end LogicUnity.OrderThree

#print axioms LogicUnity.OrderThree.mem_core
#print axioms LogicUnity.OrderThree.no_generation
#print axioms LogicUnity.OrderThree.no_covering
#print axioms LogicUnity.OrderThree.no_chain
