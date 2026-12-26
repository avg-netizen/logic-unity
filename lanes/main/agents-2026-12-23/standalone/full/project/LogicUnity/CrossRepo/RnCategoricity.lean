-- Origin: logic-unity, module LogicUnity.CrossRepo.RnCategoricity; 983 of 2449 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import Alexander313.Carlson.Core

/-! # RnCategoricity

34 of the 94 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnCategoricity:
`SoundHierarchy`, `BCovering`, `BCovered`, `bLeast`, `bLeast_isIso`, `bLeast_le`, `carlsonHierarchy`.
-/

noncomputable section

namespace LogicUnity.CrossRepo.RnCategoricity

open Classical Ordinal

open Alexander313.Carlson

open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### Section 1: Sound ambient hierarchies and `B`-cofinal validity -/

/-- A one-way sound pure order-2 ambient hierarchy on a well-ordered linear order `(β, <)`.
Matches Carlson (2011) hypotheses (a)–(c) in the pure language: partial orders `r₂ ⊆ r₁ ⊆ ≤`,
respecting (`r₁` respects `≤`, `r₂` respects `r₁`), and one-way finite-copy reflection
(`FirstCondition` / `SecondCondition`). No converse reflection is assumed. -/
structure SoundHierarchy (β : Type*) [LinearOrder β] where
  wf : WellFounded ((· < ·) : β → β → Prop)
  r₁ : β → β → Prop
  r₂ : β → β → Prop
  refl₁ : ∀ x, r₁ x x
  trans₁ : ∀ {x y z}, r₁ x y → r₁ y z → r₁ x z
  le₁ : ∀ {x y}, r₁ x y → x ≤ y
  convex₁ : ∀ {x y z}, x ≤ y → y ≤ z → r₁ x z → r₁ x y
  refl₂ : ∀ x, r₂ x x
  trans₂ : ∀ {x y z}, r₂ x y → r₂ y z → r₂ x z
  sub₂ : ∀ {x y}, r₂ x y → r₁ x y
  respect₂ : ∀ {x y z}, r₁ x y → r₁ y z → r₂ x z → r₂ x y
  first : ∀ {a b}, r₁ a b → FirstCondition r₁ r₂ a b
  second : ∀ {a b}, r₂ a b → SecondCondition r₁ r₂ a b

section HierarchyBasics

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The finite induced structure of a `SoundHierarchy` on a finite subset `U ⊆ β`. -/
def ofHierarchy (B : SoundHierarchy β) (U : Finset β) : Str β where
  U := U
  r₁ := B.r₁
  r₂ := B.r₂

theorem ofHierarchy_isPattern (B : SoundHierarchy β) (U : Finset β) :
    (ofHierarchy B U).IsPattern := by
  refine ⟨fun _ _ _ _ h => B.le₁ h, fun _ _ _ _ h => B.sub₂ h,
    fun x _ => B.refl₁ x, fun x _ => B.refl₂ x,
    fun _ _ _ _ _ _ h1 h2 => B.trans₁ h1 h2,
    fun _ _ _ _ _ _ h1 h2 => B.trans₂ h1 h2,
    fun _ _ _ _ _ _ h1 h2 h3 => B.convex₁ h1 h2 h3,
    fun x _ y _ z _ hxy hyz hxz hyz1 => ?_⟩
  exact B.respect₂ (B.convex₁ hxy hyz (B.sub₂ hxz)) hyz1 hxz

/-- A covering of a finite structure `P` into a sound hierarchy `B`. -/
abbrev BCovering (B : SoundHierarchy β) (P : Str α) (h : α → β) : Prop :=
  P.IsCovering B.r₁ B.r₂ h

/-- `h'` extends `h` on the carrier of `P`. -/
def BExtends (P : Str α) (h h' : α → β) : Prop :=
  ∀ x ∈ P.U, h' x = h x

/-- `P` is covered in `B`. -/
def BCovered (B : SoundHierarchy β) (P : Str α) : Prop :=
  ∃ h : α → β, BCovering B P h

/-- Carlson (2011) Definition 0.3 in the pure language: `P | Q` is cofinally valid in `B`.
Using `∃ z : β, z < h a` avoids requiring `OrderBot β`. -/
def BCofinallyValid (B : SoundHierarchy β) (P Q : Str α) : Prop :=
  Str.IsSub P Q ∧ ∀ h : α → β, BCovering B P h →
    ∀ cut : α → β, (∀ a ∈ P.U, (∃ z : β, z < h a) → cut a < h a) →
      ∃ h' : α → β, BCovering B Q h' ∧ BExtends P h h' ∧
        ∀ a b, b ∈ Q.U → Str.JustBelow P.U a b → cut a < h' b

/-- Every `B`-covering of `P` extends to a `B`-covering of `Q`. -/
def BValid (B : SoundHierarchy β) (P Q : Str α) : Prop :=
  Str.IsSub P Q ∧ ∀ h : α → β, BCovering B P h →
    ∃ h' : α → β, BCovering B Q h' ∧ BExtends P h h'

theorem BCofinallyValid.valid {B : SoundHierarchy β} {P Q : Str α}
    (hv : BCofinallyValid B P Q) : BValid B P Q := by
  refine ⟨hv.1, fun h hh => ?_⟩
  let cut : α → β := fun a => if ex : ∃ z : β, z < h a then Classical.choose ex else h a
  have hcut : ∀ a ∈ P.U, (∃ z : β, z < h a) → cut a < h a := by
    intro a _ ex
    simp only [cut, dif_pos ex]
    exact Classical.choose_spec ex
  obtain ⟨h', hcov, hext, _⟩ := hv.2 h hh cut hcut
  exact ⟨h', hcov, hext⟩

theorem BCofinallyValid.of_same_universe (B : SoundHierarchy β) {P Q : Str α}
    (h : Str.IsSub P Q) (hU : Q.U = P.U) : BCofinallyValid B P Q := by
  refine ⟨h, fun t ht _ _ => ⟨t, ht.mono (h.reverse_of_same_universe hU),
    fun _ _ => rfl, ?_⟩⟩
  intro a b hb hab
  exact (hab.not_mem (hU ▸ hb)).elim

theorem BCofinallyValid.restrict {B : SoundHierarchy β} {P Q R : Str α}
    (hPR : BCofinallyValid B P R) (hQR : Str.IsSub Q R) (hPQ : P.U ⊆ Q.U) :
    BCofinallyValid B P Q := by
  refine ⟨Str.IsSub.of_sub hPR.1 hQR hPQ, fun h hh cut hcut => ?_⟩
  obtain ⟨g, gcov, gext, gcut⟩ := hPR.2 h hh cut hcut
  exact ⟨g, gcov.mono hQR, gext, fun a b hb hab => gcut a b (hQR.1 hb) hab⟩

/-- Composition of `B`-cofinally valid rules when the middle structure is bounded above by `P`. -/
theorem BCofinallyValid.trans {B : SoundHierarchy β} {P Q R : Str α}
    (hPQ : BCofinallyValid B P Q) (hQR : BCofinallyValid B Q R)
    (hbdd : ∀ x ∈ Q.U, ∃ p ∈ P.U, x ≤ p) : BCofinallyValid B P R := by
  refine ⟨hPQ.1.trans hQR.1, fun h hh cut hcut => ?_⟩
  obtain ⟨g, gcov, gext, gcut⟩ := hPQ.2 h hh cut hcut
  let cutQ : α → β := fun x =>
    if hxP : x ∈ P.U then cut x
    else if hxQ : x ∈ Q.U then cut (Str.up P.U x)
    else g x
  have hjb_of_new {x : α} (hxQ : x ∈ Q.U) (hxP : x ∉ P.U) :
      Str.JustBelow P.U (Str.up P.U x) x := by
    have hup : Str.LeastGE P.U x (Str.up P.U x) := Str.up_spec (hbdd x hxQ)
    refine ⟨hup.1, lt_of_le_of_ne hup.2.1 (fun heq => hxP (heq ▸ hup.1)), ?_⟩
    intro y hy hyup
    by_contra hnot
    exact not_lt_of_ge (hup.2.2 y hy (not_lt.mp hnot)) hyup
  have hcutQ : ∀ x ∈ Q.U, (∃ z : β, z < g x) → cutQ x < g x := by
    intro x hxQ ex
    by_cases hxP : x ∈ P.U
    · simp only [cutQ, dif_pos hxP]
      rw [gext x hxP] at ex ⊢
      exact hcut x hxP ex
    · simp only [cutQ, dif_neg hxP, dif_pos hxQ]
      exact gcut (Str.up P.U x) x hxQ (hjb_of_new hxQ hxP)
  obtain ⟨g', g'cov, g'ext, g'cut⟩ := hQR.2 g gcov cutQ hcutQ
  refine ⟨g', g'cov, fun x hx => (g'ext x (hPQ.1.1 hx)).trans (gext x hx), ?_⟩
  intro a b hb hjb
  by_cases hbQ : b ∈ Q.U
  · rw [g'ext b hbQ]
    exact gcut a b hbQ hjb
  · have hex : ∃ q ∈ Q.U, b ≤ q := ⟨a, hPQ.1.1 hjb.1, hjb.2.1.le⟩
    let q := Str.up Q.U b
    have hq : Str.LeastGE Q.U b q := Str.up_spec hex
    have hjbQ : Str.JustBelow Q.U q b := by
      refine ⟨hq.1, lt_of_le_of_ne hq.2.1 (fun heq => hbQ (heq ▸ hq.1)), ?_⟩
      intro y hy hyq
      by_contra hnot
      exact not_lt_of_ge (hq.2.2 y hy (not_lt.mp hnot)) hyq
    have hqa : q ≤ a := hq.2.2 a (hPQ.1.1 hjb.1) hjb.2.1.le
    by_cases hqP : q ∈ P.U
    · have hqa_eq : q = a := by
        rcases hqa.lt_or_eq with hlt | heq
        · exact absurd (hjb.2.2 q hqP hlt) (not_lt.mpr hq.2.1)
        · exact heq
      have hcut_lt : cutQ q < g' b := g'cut q b hb hjbQ
      rw [hqa_eq] at hcut_lt
      simpa only [cutQ, dif_pos hjb.1] using hcut_lt
    · have hlt : q < a := lt_of_le_of_ne hqa (fun heq => hqP (heq ▸ hjb.1))
      have hjb_q : Str.JustBelow P.U a q := by
        refine ⟨hjb.1, hlt, ?_⟩
        intro y hy hya
        exact (hjb.2.2 y hy hya).trans_le hq.2.1
      have hup_eq : Str.up P.U q = a :=
        (hjb_of_new hq.1 hqP).unique hjb_q
      have hcut_lt : cutQ q < g' b := g'cut q b hb hjbQ
      simpa only [cutQ, dif_neg hqP, dif_pos hq.1, hup_eq] using hcut_lt

end HierarchyBasics

section GeneratingRulesInB

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]

/-- Downward reflection rules are `B`-cofinally valid in every sound hierarchy `B`. -/
theorem DownData_bCofinallyValid (B : SoundHierarchy β)
    {P : Str α} {k : Lvl} {a b : α} {X N : Finset α} {g : α → α}
    (D : Str.DownData P k a b X N g) :
    BCofinallyValid B P (P.downward k a b N g) := by
  refine ⟨D.isSub, fun h hh cut hcut => ?_⟩
  have hB1 : B.r₁ (h a) (h b) := hh.2.1 a D.ha b D.hb D.ab₁
  have hlt : h a < h b := hh.1 a D.ha b D.hb D.hab
  have hex : ∃ z : β, z < h a := by
    obtain ⟨f, copy⟩ := B.first hB1 {h a} (by simpa using hlt)
    exact ⟨f (h a), copy.1 (h a) (Finset.mem_singleton_self _)⟩
  have hcuta : cut a < h a := hcut a D.ha hex
  let L := P.U.filter (· < a)
  let F : Finset β := insert (cut a) (L.image h ∪ X.image h)
  have memL {z : α} (hz : z ∈ P.U) (hza : z < a) : h z ∈ F :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem h (Finset.mem_filter.mpr ⟨hz, hza⟩)))
  have memX {n : α} (hn : n ∈ N) : h (g n) ∈ F :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem h (D.g_mem hn)))
  have memCut : cut a ∈ F := Finset.mem_insert_self _ _
  have hF : ∀ z ∈ F, z < h b := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hcuta.trans hlt
    · rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hxP, hxa⟩ := Finset.mem_filter.mp hx
        exact hh.1 x hxP b D.hb (hxa.trans D.hab)
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        exact hh.1 x (D.hX x hx).1 b D.hb (D.hX x hx).2.2
  obtain ⟨f, copy, links⟩ : ∃ f, CoveringCopy B.r₁ B.r₂ F f (h a) ∧
      (k = .two → ∀ z ∈ F, h a ≤ z → B.r₁ z (h b) → B.r₁ (f z) (h a)) := by
    by_cases hk : k = .two
    · obtain ⟨f, copy, links⟩ := (B.second (hh.2.2 a D.ha b D.hb (D.ab₂ hk))).2.1 F hF
      exact ⟨f, copy, fun _ => links⟩
    · obtain ⟨f, copy⟩ := B.first hB1 F hF
      exact ⟨f, copy, fun h' => absurd h' hk⟩
  let h' : α → β := fun z => if z ∈ N then f (h (g z)) else h z
  have h'_old {z : α} (hz : z ∈ P.U) : h' z = h z := by
    simp only [h', if_neg (fun hN => D.hNP z hN hz)]
  have h'_new {z : α} (hz : z ∈ N) : h' z = f (h (g z)) := by
    simp only [h', if_pos hz]
  have h'_low {z : α} (hz : Str.InLow N P a z) :
      h' z = f (h (Str.back N g z)) ∧ h (Str.back N g z) ∈ F := by
    rcases hz with hz | ⟨hzP, hza⟩
    · rw [h'_new hz, D.back_N hz]
      exact ⟨rfl, memX hz⟩
    · rw [h'_old hzP, D.back_L hzP]
      refine ⟨(copy.2.1 (h z) (memL hzP hza) (hh.1 z hzP a D.ha hza)).symm, memL hzP hza⟩
  have hle_a {y : α} (hy : y ∈ P.U) (hay : a ≤ y) : h a ≤ h y :=
    Str.IsCovering.le_of_le hh D.ha hy hay
  refine ⟨h', ⟨?_, ?_, ?_⟩, fun z hz => h'_old hz, ?_⟩
  · intro u hu v hv huv
    rcases D.pair_cases hu hv with ⟨lu, lv⟩ | ⟨pu, pv⟩ | ⟨nu, pv, hav⟩ | ⟨pu, hau, nv⟩
    · obtain ⟨eu, mu⟩ := h'_low lu
      obtain ⟨ev, mv⟩ := h'_low lv
      rw [eu, ev]
      exact copy.2.2.1 _ mu _ mv (hh.1 _ (D.low_back_mem lu) _ (D.low_back_mem lv)
        (D.low_back_mono lu lv huv))
    · rw [h'_old pu, h'_old pv]
      exact hh.1 u pu v pv huv
    · rw [h'_new nu, h'_old pv]
      exact (copy.1 _ (memX nu)).trans_le (hle_a pv hav)
    · exact absurd (huv.trans (D.hNa v nv)) (not_lt.mpr hau)
  · intro u hu v hv huv
    rcases D.pair_cases hu hv with ⟨lu, lv⟩ | ⟨pu, pv⟩ | ⟨nu, pv, hav⟩ | ⟨pu, hau, nv⟩
    · obtain ⟨eu, mu⟩ := h'_low lu
      obtain ⟨ev, mv⟩ := h'_low lv
      rw [eu, ev]
      exact copy.2.2.2.1 _ mu _ mv (hh.2.1 _ (D.low_back_mem lu) _ (D.low_back_mem lv)
        ((D.r₁_low lu lv).mp huv))
    · rw [h'_old pu, h'_old pv]
      exact hh.2.1 u pu v pv ((D.r₁_PP pu pv).mp huv)
    · obtain ⟨hk, hub, hav'⟩ := (D.r₁_NH nu pv hav).mp huv
      rw [h'_new nu, h'_old pv]
      have hgu := D.g_props nu
      have hz : B.r₁ (f (h (g u))) (h a) :=
        links hk (h (g u)) (memX nu) (Str.IsCovering.le_of_le hh D.ha hgu.1 hgu.2.1)
          (hh.2.1 (g u) hgu.1 b D.hb hub)
      exact B.trans₁ hz (hh.2.1 a D.ha v pv hav')
    · exact absurd huv (D.not_r₁_HN pu hau nv)
  · intro u hu v hv huv
    rcases D.pair_cases hu hv with ⟨lu, lv⟩ | ⟨pu, pv⟩ | ⟨nu, pv, hav⟩ | ⟨pu, hau, nv⟩
    · obtain ⟨eu, mu⟩ := h'_low lu
      obtain ⟨ev, mv⟩ := h'_low lv
      rw [eu, ev]
      exact copy.2.2.2.2 _ mu _ mv (hh.2.2 _ (D.low_back_mem lu) _ (D.low_back_mem lv)
        ((D.r₂_low lu lv).mp huv))
    · rw [h'_old pu, h'_old pv]
      exact hh.2.2 u pu v pv ((D.r₂_PP pu pv).mp huv)
    · exact absurd huv (D.not_r₂_NH nu pv hav)
    · exact absurd huv (D.not_r₂_HN pu hau nv)
  · intro a' c hc hjb
    have hcN : c ∈ N := D.mem_N_of_not_old hc hjb.not_mem
    have ha' : a' = a := hjb.unique ⟨D.ha, D.hNa c hcN, D.hNL c hcN⟩
    rw [ha', h'_new hcN]
    have hfix : f (cut a) = cut a := copy.2.1 (cut a) memCut hcuta
    have hgc := D.g_props hcN
    have hlt' : cut a < h (g c) := hcuta.trans_le (Str.IsCovering.le_of_le hh D.ha hgc.1 hgc.2.1)
    have := copy.2.2.1 (cut a) memCut (h (g c)) (memX hcN) hlt'
    rwa [hfix] at this

/-- A `B`-cofinally valid extension at `a` supplies cofinal copies below `h a` in `B`. -/
theorem BCofinallyValid.cofinalCopies_at {B : SoundHierarchy β} {P Q : Str α} {a : α}
    (hcv : BCofinallyValid B P Q) (hext : Str.ExtensionAt P Q a)
    {h : α → β} (hh : BCovering B P h) :
    CofinalCopies B.r₁ B.r₂ ((P.U.filter (· < a)).image h)
      (Q.restrict ((P.U.filter (· < a)) ∪ (Q.U \ P.U))).indexedFirst
      (Q.restrict ((P.U.filter (· < a)) ∪ (Q.U \ P.U))).indexedSecond (h a) := by
  intro ξ hξ
  let L : Finset α := P.U.filter (· < a)
  let M : Finset α := Q.U \ P.U
  let cut : α → β := fun x =>
    if x = a then ξ
    else if ex : ∃ z : β, z < h x then Classical.choose ex else h x
  have hcut : ∀ x ∈ P.U, (∃ z : β, z < h x) → cut x < h x := by
    intro x _ ex
    by_cases hxa : x = a
    · subst x
      simpa only [cut, if_pos rfl] using hξ
    · simp only [cut, if_neg hxa, dif_pos ex]
      exact Classical.choose_spec ex
  obtain ⟨h', hcov, hfix, habove⟩ := hcv.2 h hh cut hcut
  refine ⟨M.image h', ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hxQ, hxP⟩ := Finset.mem_sdiff.mp hx
    have hxa : Str.JustBelow P.U a x := hext.2.2.2 x hxQ hxP
    have hξx : ξ < h' x := by
      have hbound := habove a x hxQ hxa
      simpa only [cut, if_pos rfl] using hbound
    have hxa' : h' x < h' a := hcov.1 x hxQ a (hext.1.1 hext.2.1) hxa.2.1
    rw [hfix a hext.2.1] at hxa'
    exact ⟨hξx, hxa'⟩
  · have hLQ : L ∪ M ⊆ Q.U := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hext.1.1 (Finset.mem_filter.mp hx).1
      · exact (Finset.mem_sdiff.mp hx).1
    have hL : L.image h' = L.image h := Finset.image_congr fun x hx =>
      hfix x (Finset.mem_filter.mp hx).1
    have hc := (hcov.mono (Q.restrict_isSub hLQ)).coversStructure_image
    change CoversStructure B.r₁ B.r₂ ((L ∪ M).image h')
      (Q.restrict (L ∪ M)).indexedFirst (Q.restrict (L ∪ M)).indexedSecond at hc
    rw [Finset.image_union, hL] at hc
    exact hc

/-- Upward reflection preserves `B`-cofinal validity in every sound hierarchy `B`. -/
theorem UpData_bCofinallyValid (B : SoundHierarchy β)
    {P Q : Str α} {a b : α} {N : Finset α} {g : α → α}
    (D : Str.UpData P Q a b N g) (hcv : BCofinallyValid B P Q) :
    BCofinallyValid B P (P.upward Q a b N g) := by
  refine ⟨D.isSub, fun h hh cut hcut => ?_⟩
  let L : Finset α := P.U.filter (· < a)
  let A : Str α := Q.restrict (L ∪ (Q.U \ P.U))
  have hB2 : B.r₂ (h a) (h b) := hh.2.2 a D.ha b D.hb D.hrel
  have hab : h a < h b := hh.1 a D.ha b D.hb D.hab
  have hL : ∀ x ∈ L.image h, x < h a := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hzP, hza⟩ := Finset.mem_filter.mp hz
    exact hh.1 z hzP a D.ha hza
  have sourceCopies : CofinalCopies B.r₁ B.r₂ (L.image h)
      A.indexedFirst A.indexedSecond (h a) := hcv.cofinalCopies_at D.ext hh
  have targetCopies : CofinalCopies B.r₁ B.r₂ (L.image h)
      A.indexedFirst A.indexedSecond (h b) :=
    (B.second hB2).2.2 (L.image h) hL _ A.indexedFirst A.indexedSecond sourceCopies
  let F : Finset β := insert (cut b) ((P.U.filter (· < b)).image h)
  have hFne : F.Nonempty := ⟨cut b, Finset.mem_insert_self _ _⟩
  have hF : ∀ x ∈ F, x < h b := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hcut b D.hb ⟨h a, hab⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hzP, hzb⟩ := Finset.mem_filter.mp hz
      exact hh.1 z hzP b D.hb hzb
  have old_bound {x : α} (hx : x ∈ P.U) (hxb : x < b) : h x ≤ F.max' hFne :=
    F.le_max' (h x) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem h (Finset.mem_filter.mpr ⟨hx, hxb⟩)))
  have cut_bound : cut b ≤ F.max' hFne :=
    F.le_max' (cut b) (Finset.mem_insert_self _ _)
  obtain ⟨Y, hY, cover⟩ := targetCopies (F.max' hFne) (hF _ (F.max'_mem hFne))
  have hLA : L ⊆ A.U := fun _ hx => Finset.mem_union_left _ hx
  have source_separated : ∀ x ∈ L, ∀ z ∈ A.U, z ∉ L → x < z := by
    intro x hx z hz hzL
    rcases Finset.mem_union.mp hz with hz | hz
    · exact (hzL hz).elim
    · obtain ⟨hzQ, hzP⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨hxP, hxa⟩ := Finset.mem_filter.mp hx
      exact (D.ext.2.2.2 z hzQ hzP).2.2 x hxP hxa
  have target_separated : ∀ x ∈ L, ∀ y ∈ Y, h x < y := by
    intro x hx y hy
    obtain ⟨hxP, hxa⟩ := Finset.mem_filter.mp hx
    exact (old_bound hxP (hxa.trans D.hab)).trans_lt (hY y hy).1
  haveI : Nonempty β := ⟨h a⟩
  obtain ⟨f, fcov, ffix, fnew⟩ :=
    Str.exists_covering_extension_of_coversStructure (A := A) (X := L) (Y := Y) (h := h)
      hLA source_separated
      (fun x hx y hy hxy => hh.1 x (Finset.mem_filter.mp hx).1
        y (Finset.mem_filter.mp hy).1 hxy) target_separated cover
  have g_mem_A {n : α} (hn : n ∈ N) : g n ∈ A.U :=
    Finset.mem_union_right L (Finset.mem_sdiff.mpr (D.g_mem hn))
  have g_mem_Y {n : α} (hn : n ∈ N) : f (g n) ∈ Y :=
    fnew (g n) (g_mem_A hn) (fun hL => (D.g_mem hn).2 (Finset.mem_filter.mp hL).1)
  have new_bounds {n : α} (hn : n ∈ N) : F.max' hFne < f (g n) ∧ f (g n) < h b :=
    hY _ (g_mem_Y hn)
  have old_lt_new {x n : α} (hx : x ∈ P.U) (hxb : x < b) (hn : n ∈ N) :
      h x < f (g n) := (old_bound hx hxb).trans_lt (new_bounds hn).1
  let h' : α → β := fun z => if z ∈ N then f (g z) else h z
  have h'_old {z : α} (hz : z ∈ P.U) : h' z = h z := by
    simp only [h', if_neg (fun hN => D.hNP z hN hz)]
  have h'_new {z : α} (hz : z ∈ N) : h' z = f (g z) := by
    simp only [h', if_pos hz]
  refine ⟨h', ⟨?_, ?_, ?_⟩, fun z hz => h'_old hz, ?_⟩
  · intro u hu v hv huv
    rcases Finset.mem_union.mp hu with hu | hu <;>
      rcases Finset.mem_union.mp hv with hv | hv
    · rw [h'_old hu, h'_old hv]
      exact hh.1 u hu v hv huv
    · rw [h'_old hu, h'_new hv]
      exact old_lt_new hu (huv.trans (D.hNb v hv)) hv
    · rw [h'_new hu, h'_old hv]
      have hbv : b ≤ v := by
        by_contra hnot
        exact absurd huv (not_lt.mpr (D.hNL u hu v hv (not_le.mp hnot)).le)
      exact (new_bounds hu).2.trans_le (Str.IsCovering.le_of_le hh D.hb hv hbv)
    · rw [h'_new hu, h'_new hv]
      exact fcov.1 (g u) (g_mem_A hu) (g v) (g_mem_A hv) (D.hmono u hu v hv huv)
  · intro u hu v hv huv
    rcases Finset.mem_union.mp hu with hu | hu <;>
      rcases Finset.mem_union.mp hv with hv | hv
    · rw [h'_old hu, h'_old hv]
      exact hh.2.1 u hu v hv ((D.r₁_PP hu hv).mp huv)
    · obtain ⟨hub, hur⟩ := (D.r₁_PN hu hv).mp huv
      rw [h'_old hu, h'_new hv]
      exact B.convex₁ (old_lt_new hu hub hv).le (new_bounds hv).2.le (hh.2.1 u hu b D.hb hur)
    · exact absurd huv (D.not_r₁_NP hu hv)
    · rw [h'_new hu, h'_new hv]
      exact fcov.2.1 (g u) (g_mem_A hu) (g v) (g_mem_A hv) ((D.r₁_NN hu hv).mp huv)
  · intro u hu v hv huv
    rcases Finset.mem_union.mp hu with hu | hu <;>
      rcases Finset.mem_union.mp hv with hv | hv
    · rw [h'_old hu, h'_old hv]
      exact hh.2.2 u hu v hv ((D.r₂_PP hu hv).mp huv)
    · obtain ⟨hua, hur⟩ := (D.r₂_PN hu hv).mp huv
      have huL : u ∈ L := Finset.mem_filter.mpr ⟨hu, hua⟩
      rw [h'_old hu, h'_new hv, ← ffix u huL]
      exact fcov.2.2 u (hLA huL) (g v) (g_mem_A hv) hur
    · exact absurd huv (D.not_r₂_NP hu hv)
    · rw [h'_new hu, h'_new hv]
      exact fcov.2.2 (g u) (g_mem_A hu) (g v) (g_mem_A hv) ((D.r₂_NN hu hv).mp huv)
  · intro b' c hc hjb
    have hcN : c ∈ N := by
      rcases Finset.mem_union.mp hc with hcP | hcN
      · exact (hjb.not_mem hcP).elim
      · exact hcN
    have hb' : b' = b := hjb.unique ⟨D.hb, D.hNb c hcN, D.hNL c hcN⟩
    rw [hb', h'_new hcN]
    exact cut_bound.trans_lt (new_bounds hcN).1

/-- Intersecting a finite pattern `P` with the pullback of `B.r₁, B.r₂` along a strictly
increasing map `t : α → β` produces a finite pattern. -/
def interPullbackB (B : SoundHierarchy β) (P : Str α) (t : α → β) : Str α where
  U := P.U
  r₁ x y := P.r₁ x y ∧ B.r₁ (t x) (t y)
  r₂ x y := P.r₂ x y ∧ B.r₂ (t x) (t y)

theorem interPullbackB_isPattern (B : SoundHierarchy β) {P : Str α} {t : α → β}
    (hP : P.IsPattern) (hmono : ∀ u ∈ P.U, ∀ v ∈ P.U, u < v → t u < t v) :
    (interPullbackB B P t).IsPattern := by
  have hle : ∀ u ∈ P.U, ∀ v ∈ P.U, u ≤ v → t u ≤ t v := by
    intro u hu v hv huv
    rcases huv.lt_or_eq with h | rfl
    · exact (hmono u hu v hv h).le
    · exact le_rfl
  refine ⟨fun x hx y hy h => hP.le₁ x hx y hy h.1,
    fun x hx y hy h => ⟨hP.sub₂ x hx y hy h.1, B.sub₂ h.2⟩,
    fun x hx => ⟨hP.refl₁ x hx, B.refl₁ (t x)⟩,
    fun x hx => ⟨hP.refl₂ x hx, B.refl₂ (t x)⟩,
    fun x hx y hy z hz h1 h2 => ⟨hP.trans₁ x hx y hy z hz h1.1 h2.1, B.trans₁ h1.2 h2.2⟩,
    fun x hx y hy z hz h1 h2 => ⟨hP.trans₂ x hx y hy z hz h1.1 h2.1, B.trans₂ h1.2 h2.2⟩,
    fun x hx y hy z hz hxy hyz hxz =>
      ⟨hP.convex₁ x hx y hy z hz hxy hyz hxz.1,
        B.convex₁ (hle x hx y hy hxy) (hle y hy z hz hyz) hxz.2⟩,
    fun x hx y hy z hz hxy hyz hxz hyz1 =>
      ⟨hP.respect₂ x hx y hy z hz hxy hyz hxz.1 hyz1.1,
        B.respect₂ (B.convex₁ (hle x hx y hy hxy) (hle y hy z hz hyz) (B.sub₂ hxz.2))
          hyz1.2 hxz.2⟩⟩

/-- Minimal pattern liftings transfer `B`-cofinal validity in every sound hierarchy `B`. -/
theorem PatternLifting_bCofinallyValid (B : SoundHierarchy γ)
    {P Pplus : Str α} {Q Qplus : Str β} {h f : α → β}
    (D : PatternLifting P Pplus Q Qplus h f)
    (hmin : PatternLifting.IsMinimal P Pplus Q Qplus h)
    (hcv : BCofinallyValid B P Pplus) :
    BCofinallyValid B Q Qplus := by
  refine ⟨D.target_sub, fun t tcov cut hcut => ?_⟩
  let F : β → Finset γ := fun b =>
    insert (cut b) ((Q.U.filter (· < b)).image t)
  have Fne : ∀ b, (F b).Nonempty := fun b => ⟨cut b, Finset.mem_insert_self _ _⟩
  let boost : β → γ := fun b => (F b).max' (Fne b)
  have cut_bound (b : β) : cut b ≤ boost b :=
    (F b).le_max' (cut b) (Finset.mem_insert_self _ _)
  have old_bound {y b : β} (hy : y ∈ Q.U) (hyb : y < b) : t y ≤ boost b :=
    (F b).le_max' (t y) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem t (Finset.mem_filter.mpr ⟨hy, hyb⟩)))
  have boost_lt {b : β} (hb : b ∈ Q.U) (ex : ∃ z : γ, z < t b) : boost b < t b := by
    have hF : ∀ z ∈ F b, z < t b := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hcut b hb ex
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hyQ, hyb⟩ := Finset.mem_filter.mp hy
        exact tcov.1 y hyQ b hb hyb
    exact hF _ ((F b).max'_mem (Fne b))
  have source_cov : BCovering B P (t ∘ h) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy hxy
      exact tcov.1 (h x) (D.arithmetic.base_mem x hx)
        (h y) (D.arithmetic.base_mem y hy) (D.arithmetic.base_mono x hx y hy hxy)
    · intro x hx y hy hxy
      exact tcov.2.1 (h x) (D.arithmetic.base_mem x hx)
        (h y) (D.arithmetic.base_mem y hy) ((D.base_relations hx hy).1.mp hxy)
    · intro x hx y hy hxy
      exact tcov.2.2 (h x) (D.arithmetic.base_mem x hx)
        (h y) (D.arithmetic.base_mem y hy) ((D.base_relations hx hy).2.mp hxy)
  have source_cut : ∀ a ∈ P.U, (∃ z : γ, z < (t ∘ h) a) → (boost ∘ h) a < (t ∘ h) a :=
    fun a ha ex => boost_lt (D.arithmetic.base_mem a ha) ex
  obtain ⟨g, gcov, gfix, gcut⟩ := hcv.2 (t ∘ h) source_cov (boost ∘ h) source_cut
  have new_bounds {x : α} (hx : x ∈ Pplus.U) (hxP : x ∉ P.U) :
      boost (h (Str.up P.U x)) < g x ∧ g x < t (h (Str.up P.U x)) := by
    have hj := D.arithmetic.source_justBelow hx hxP
    refine ⟨gcut _ x hx hj, ?_⟩
    have hlt := gcov.1 x hx (Str.up P.U x) (D.source_sub.1 hj.1) hj.2.1
    rw [gfix _ hj.1] at hlt
    exact hlt
  have pre : ∀ y, y ∈ Qplus.U \ Q.U → ∃ x ∈ Pplus.U, x ∉ P.U ∧ f x = y := fun y hy =>
    D.arithmetic.exists_new_preimage (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hy).2
  let t' : β → γ := fun y =>
    if hy : y ∈ Qplus.U \ Q.U then g (Classical.choose (pre y hy)) else t y
  have t'_old {y : β} (hy : y ∈ Q.U) : t' y = t y := by
    simp only [t', dif_neg (fun hy' => (Finset.mem_sdiff.mp hy').2 hy)]
  have t'_image {x : α} (hx : x ∈ Pplus.U) : t' (f x) = g x := by
    by_cases hxP : x ∈ P.U
    · rw [D.arithmetic.agrees x hxP, t'_old (D.arithmetic.base_mem x hxP)]
      exact (gfix x hxP).symm
    · have hfx : f x ∈ Qplus.U \ Q.U :=
        Finset.mem_sdiff.mpr ⟨D.arithmetic.mem x hx, D.arithmetic.new_not_mem hx hxP⟩
      have hs := Classical.choose_spec (pre (f x) hfx)
      have heq : Classical.choose (pre (f x) hfx) = x :=
        D.arithmetic.injective hs.1 hx hs.2.2
      simp only [t', dif_pos hfx, heq]
  have t'_mono : ∀ u ∈ Qplus.U, ∀ v ∈ Qplus.U, u < v → t' u < t' v := by
    intro u hu v hv huv
    by_cases huQ : u ∈ Q.U
    · by_cases hvQ : v ∈ Q.U
      · rw [t'_old huQ, t'_old hvQ]
        exact tcov.1 u huQ v hvQ huv
      · obtain ⟨y, hy, hyP, rfl⟩ := D.arithmetic.exists_new_preimage hv hvQ
        rw [t'_old huQ, t'_image hy]
        have hua : u < h (Str.up P.U y) :=
          (D.arithmetic.old_lt_image_iff hy hyP huQ).mp huv
        exact (old_bound huQ hua).trans_lt (new_bounds hy hyP).1
    · obtain ⟨x, hx, hxP, rfl⟩ := D.arithmetic.exists_new_preimage hu huQ
      by_cases hvQ : v ∈ Q.U
      · rw [t'_image hx, t'_old hvQ]
        have hav : h (Str.up P.U x) ≤ v :=
          (D.arithmetic.image_lt_old_iff hx hxP hvQ).mp huv
        have ha : Str.up P.U x ∈ P.U := (D.arithmetic.source_justBelow hx hxP).1
        exact (new_bounds hx hxP).2.trans_le
          (Str.IsCovering.le_of_le tcov (D.arithmetic.base_mem _ ha) hvQ hav)
      · obtain ⟨y, hy, hyP, rfl⟩ := D.arithmetic.exists_new_preimage hv hvQ
        rw [t'_image hx, t'_image hy]
        have hxy : x < y := by
          by_contra hnot
          exact absurd huv (not_lt.mpr (D.arithmetic.le_of_le hy hx (not_lt.mp hnot)))
        exact gcov.1 x hx y hy hxy
  let S : Str β := interPullbackB B Qplus t'
  have DS : PatternLifting P Pplus Q S h f :=
    { source_pattern := D.source_pattern
      target_pattern := interPullbackB_isPattern B D.target_pattern t'_mono
      source_sub := D.source_sub
      target_sub := by
        refine ⟨D.target_sub.1, ?_⟩
        intro x hx y hy
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · intro hxy
          refine ⟨(D.target_sub.2 x hx y hy).1.mp hxy, ?_⟩
          rw [t'_old hx, t'_old hy]
          exact tcov.2.1 x hx y hy hxy
        · intro hxy
          exact (D.target_sub.2 x hx y hy).1.mpr hxy.1
        · intro hxy
          refine ⟨(D.target_sub.2 x hx y hy).2.mp hxy, ?_⟩
          rw [t'_old hx, t'_old hy]
          exact tcov.2.2 x hx y hy hxy
        · intro hxy
          exact (D.target_sub.2 x hx y hy).2.mpr hxy.1
      arithmetic := D.arithmetic
      relations := by
        intro x hx y hy
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · intro hxy
          refine ⟨(D.relations x hx y hy).1.mp hxy, ?_⟩
          rw [t'_image hx, t'_image hy]
          exact gcov.2.1 x hx y hy hxy
        · intro hxy
          exact (D.relations x hx y hy).1.mpr hxy.1
        · intro hxy
          refine ⟨(D.relations x hx y hy).2.mp hxy, ?_⟩
          rw [t'_image hx, t'_image hy]
          exact gcov.2.2 x hx y hy hxy
        · intro hxy
          exact (D.relations x hx y hy).2.mpr hxy.1 }
  have hcover := hmin S f rfl DS
  have t'_cov : BCovering B Qplus t' :=
    ⟨t'_mono, fun x hx y hy hxy => (hcover.2.2.1 x hx y hy hxy).2,
      fun x hx y hy hxy => (hcover.2.2.2 x hx y hy hxy).2⟩
  refine ⟨t', t'_cov, fun x hx => t'_old hx, ?_⟩
  intro b y hy hj
  obtain ⟨x, hx, hxP, rfl⟩ := D.arithmetic.exists_new_preimage hy hj.not_mem
  have hanchor : b = h (Str.up P.U x) :=
    hj.unique (D.arithmetic.mapped_justBelow hx hxP)
  rw [hanchor, t'_image hx]
  exact (cut_bound _).trans_lt (new_bounds hx hxP).1

/-- Carlson (2011) Lemma 0.4–0.5: every generating rule is `B`-cofinally valid in every
sound hierarchy `B`. -/
theorem GeneratingRule_bCofinallyValid (B : SoundHierarchy β) {P Q : Str α}
    (d : Str.GeneratingRule P Q) : BCofinallyValid B P Q := by
  induction d using Str.GeneratingRule.rec
    (motive_2 := fun P Q _ => Str.Continuous P Q ∧ BCofinallyValid B P Q)
  · rename_i hP hsub hU
    exact BCofinallyValid.of_same_universe B hsub hU
  · rename_i D
    exact DownData_bCofinallyValid B D
  · rename_i d D ih
    exact UpData_bCofinallyValid B D ih
  · rename_i c hsub hAt ih
    exact ih.2.restrict hsub hAt.1.1
  · rename_i d he L hM ih
    exact PatternLifting_bCofinallyValid B L hM ih
  · rename_i S hS
    exact ⟨Str.Continuous.refl S, BCofinallyValid.of_same_universe B (Str.IsSub.refl S) rfl⟩
  · rename_i c d ihc ihd
    exact ⟨ihc.1.trans d.sound.2.2.1, ihc.2.trans ihd ihc.1.2.1⟩

/-- Stage `m` is a substructure of stage `n` whenever `m ≤ n`. -/
theorem GeneratingSequence_isSub_of_le (G : GeneratingSequence α) {m n : ℕ} (h : m ≤ n) :
    Str.IsSub (G.stage m) (G.stage n) := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm
    exact Str.IsSub.refl _
  | succ n ih =>
    rcases Nat.of_le_succ h with hle | rfl
    · exact (ih hle).trans (G.step n).sound.2.2.1.1
    · exact Str.IsSub.refl _

/-- Stage 0 is a substructure of stage `n` in any `GeneratingSequence`. -/
theorem GeneratingSequence_zero_isSub (G : GeneratingSequence α) (n : ℕ) :
    Str.IsSub (G.stage 0) (G.stage n) :=
  GeneratingSequence_isSub_of_le G (Nat.zero_le n)

/-- Extending a `B`-covering of stage 0 along any finite stage `n` of a `GeneratingSequence`. -/
theorem GeneratingSequence_bCovering_extend_stage (B : SoundHierarchy β)
    (G : GeneratingSequence α) (n : ℕ) {h : α → β}
    (hh : BCovering B (G.stage 0) h) :
    ∃ h' : α → β, BCovering B (G.stage n) h' ∧ BExtends (G.stage 0) h h' := by
  induction n with
  | zero => exact ⟨h, hh, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨hn, hncov, hnext⟩ := ih
    obtain ⟨h', h'cov, h'ext⟩ := (GeneratingRule_bCofinallyValid B (G.step n)).valid.2 hn hncov
    exact ⟨h', h'cov, fun x hx =>
      (h'ext x ((GeneratingSequence_zero_isSub G n).1 hx)).trans (hnext x hx)⟩

end GeneratingRulesInB

section Claim1AndCore

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Lexicographic order on `Fin n → β`. -/
private def FinLex {n : ℕ} (v w : Fin n → β) : Prop :=
  ∃ i : Fin n, (∀ j : Fin n, j < i → v j = w j) ∧ v i < w i

/-- Lexicographic order on `Fin n → β` is well-founded whenever `(· < ·)` on `β` is well-founded. -/
private theorem wellFounded_fin_lex {n : ℕ} (hwf : WellFounded ((· < ·) : β → β → Prop)) :
    WellFounded (FinLex (n := n) (β := β)) := by
  induction n with
  | zero =>
    refine ⟨fun v => Acc.intro v fun w hw => ?_⟩
    obtain ⟨i, _⟩ := hw
    exact Fin.elim0 i
  | succ n ih =>
    -- Map (Fin (n+1) → β) to β × (Fin n → β) via (v 0, fun i => v i.succ)
    let split : (Fin (n + 1) → β) → β × (Fin n → β) := fun v => (v 0, fun i => v i.succ)
    have hwf_prod : WellFounded (Prod.Lex (· < ·) (FinLex (n := n) (β := β))) :=
      WellFounded.prod_lex hwf ih
    refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (FinLex (n := n) (β := β))) split) ?_
      (InvImage.wf split hwf_prod)
    intro v w ⟨i, hpre, hlt⟩
    cases i using Fin.cases with
    | zero => exact Prod.Lex.left _ _ hlt
    | succ k =>
      have h0 : v 0 = w 0 := hpre 0 (Fin.succ_pos k)
      change Prod.Lex (· < ·) (FinLex (n := n) (β := β)) (v 0, fun j => v j.succ) (w 0, fun j => w j.succ)
      rw [h0]
      exact Prod.Lex.right _ ⟨k, fun j hj => hpre j.succ (Fin.succ_lt_succ_iff.mpr hj), hlt⟩

/-- Every `B`-covered finite structure `P` has a pointwise-minimal `B`-covering. -/
private theorem exists_minimal_bCovering (B : SoundHierarchy β) (P : Str α)
    (hcov : BCovered B P) :
    ∃ hmin : α → β, BCovering B P hmin ∧
      ∀ g : α → β, BCovering B P g → (∀ x ∈ P.U, g x ≤ hmin x) →
        ∀ x ∈ P.U, g x = hmin x := by
  let e : Fin P.U.card ≃o P.U := P.U.orderIsoOfFin rfl
  let S : Set (Fin P.U.card → β) :=
    {v | ∃ h : α → β, BCovering B P h ∧ ∀ i, h (e i).val = v i}
  have hSne : S.Nonempty := by
    obtain ⟨h, hh⟩ := hcov
    exact ⟨fun i => h (e i).val, h, hh, fun _ => rfl⟩
  let vmin := (wellFounded_fin_lex B.wf).min S hSne
  have hvmin_mem : vmin ∈ S := (wellFounded_fin_lex B.wf).min_mem S hSne
  obtain ⟨hmin, hmin_cov, hmin_eq⟩ := hvmin_mem
  refine ⟨hmin, hmin_cov, fun g gcov hle x hx => ?_⟩
  by_contra hne
  let vg : Fin P.U.card → β := fun i => g (e i).val
  have hvg_mem : vg ∈ S := ⟨g, gcov, fun _ => rfl⟩
  have hex_diff : ∃ k : ℕ, ∃ hk : k < P.U.card, vg ⟨k, hk⟩ ≠ vmin ⟨k, hk⟩ := by
    let i := e.symm ⟨x, hx⟩
    refine ⟨i.val, i.isLt, ?_⟩
    simp only [vg, ← hmin_eq, Fin.eta, i, OrderIso.apply_symm_apply]
    exact hne
  let i₀ := Nat.find hex_diff
  obtain ⟨hk, hdiff⟩ := Nat.find_spec hex_diff
  have hlex : FinLex vg vmin := by
    refine ⟨⟨i₀, hk⟩, ?_, ?_⟩
    · intro j hj
      by_contra hne_j
      exact Nat.find_min hex_diff hj ⟨j.isLt, hne_j⟩
    · have hle_i : vg ⟨i₀, hk⟩ ≤ vmin ⟨i₀, hk⟩ := by
        rw [← hmin_eq ⟨i₀, hk⟩]
        exact hle _ (e ⟨i₀, hk⟩).property
      exact lt_of_le_of_ne hle_i hdiff
  exact (wellFounded_fin_lex B.wf).not_lt_min S hvg_mem hlex

/-- Any finite subset of a nonempty linear order admits an exact rational relabeling. -/
private def finiteRationalRelabeling [Nonempty β] (U : Finset β) : FiniteRelabeling U ℚ := by
  let index (z : β) (hz : z ∈ U) := (U.orderIsoOfFin rfl).symm ⟨z, hz⟩
  let f (z : β) : ℚ := if hz : z ∈ U then (index z hz).val else 0
  have hf (z : β) (hz : z ∈ U) : f z = ((index z hz).val : ℚ) := by
    simp only [f, hz, ↓reduceDIte]
  have mono : ∀ x ∈ U, ∀ y ∈ U, x < y → f x < f y := by
    intro x hx y hy hxy
    rw [hf x hx, hf y hy]
    exact Nat.cast_lt.mpr ((U.orderIsoOfFin rfl).symm.strictMono hxy)
  have inj : ∀ x ∈ U, ∀ y ∈ U, f x = f y → x = y := by
    intro x hx y hy heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (mono x hx y hy hlt).ne heq
    · exact (mono y hy x hx hlt).ne heq.symm
  let g (y : ℚ) : β :=
    if hy : y ∈ U.image f then Classical.choose (Finset.mem_image.mp hy) else Classical.arbitrary β
  refine ⟨f, g, ?_, mono⟩
  intro z hz
  have hm : f z ∈ U.image f := Finset.mem_image_of_mem f hz
  have hs := Classical.choose_spec (Finset.mem_image.mp hm)
  change g (f z) = z
  simp only [g, hm, ↓reduceDIte]
  exact inj _ hs.1 z hz hs.2

private theorem bCovering_iff_of_iso_id (B : SoundHierarchy β) {P Q : Str α}
    (e : Str.IsIso P Q id) (g : α → β) : BCovering B P g ↔ BCovering B Q g := by
  have forward {P Q : Str α} (e : Str.IsIso P Q id) (h : BCovering B P g) : BCovering B Q g := by
    have hU := e.universe_eq_of_id
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy hxy
      rw [← hU] at hx hy
      exact h.1 x hx y hy hxy
    · intro x hx y hy hxy
      rw [← hU] at hx hy
      exact h.2.1 x hx y hy ((e.2.2 x hx y hy).1.mpr hxy)
    · intro x hx y hy hxy
      rw [← hU] at hx hy
      exact h.2.2 x hx y hy ((e.2.2 x hx y hy).2.mpr hxy)
  exact ⟨forward e, forward e.symm_id⟩

/-- `B`-isominimality of a finite subset `U ⊆ β`: no exact isomorphic copy in `B` lies
pointwise at or below `U` unless it equals `U`. -/
def IsominimalInB (B : SoundHierarchy β) (U : Finset β) : Prop :=
  ∀ (T : Finset β) (f : β → β),
    Str.IsIso (ofHierarchy B U) (ofHierarchy B T) f →
    (∀ z ∈ U, f z ≤ z) → T = U

/-- Carlson (2011) Claim 1: Every `B`-covered finite pattern `P` admits a unique pointwise-least
`B`-covering `hmin`, which is an exact isomorphism onto a `B`-isominimal finite substructure. -/
theorem claim1_b_least_and_iso (B : SoundHierarchy β) {P : Str α} (hP : P.IsPattern)
    (hcov : BCovered B P) :
    ∃ hmin : α → β,
      Str.IsIso P (ofHierarchy B (P.U.image hmin)) hmin ∧
      (∀ g : α → β, BCovering B P g → ∀ x ∈ P.U, hmin x ≤ g x) ∧
      IsominimalInB B (P.U.image hmin) := by
  obtain ⟨hmin, hmin_cov, hmin_min⟩ := exists_minimal_bCovering B P hcov
  -- Handle empty P.U trivially
  by_cases hne : P.U.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    haveI : Nonempty β := ⟨hmin x₀⟩
    haveI : Nonempty α := ⟨x₀⟩
    -- Helper: for any B-covering g of P, comparing hmin and g via the generating sequence of
    -- their union U = hmin(P) ∪ g(P) yields hmin ≤ g AND (taking g = hmin) exact iso.
    have hcompare : ∀ g : α → β, BCovering B P g →
        (∀ x ∈ P.U, hmin x ≤ g x) ∧
        (∀ x ∈ P.U, ∀ y ∈ P.U, (P.r₁ x y ↔ B.r₁ (hmin x) (hmin y)) ∧
          (P.r₂ x y ↔ B.r₂ (hmin x) (hmin y))) := by
      intro g gcov
      let U : Finset β := P.U.image hmin ∪ P.U.image g
      let F := finiteRationalRelabeling U
      let Rstr := (ofHierarchy B U).map F.toFun
      have eR : Str.IsIso (ofHierarchy B U) Rstr F.toFun := F.isIso (Finset.Subset.refl U)
      have eRback : Str.IsIso Rstr (ofHierarchy B U) F.invFun := F.inverse_isIso (Finset.Subset.refl U)
      let Renc := Finite.RationalPresentation.encode Rstr
      have eEnc : Str.IsIso Rstr Renc.toStr id := Finite.RationalPresentation.presentation_iso Rstr
      let Rseed : CoreSeed := ⟨Renc, eEnc.isPattern (eR.isPattern (ofHierarchy_isPattern B U))⟩
      let A := coreRealization Rseed
      -- F.invFun is a B-covering of A.sequence.stage 0
      have hFinv_Rstr : BCovering B Rstr F.invFun :=
        ⟨eRback.2.1, fun x hx y hy hxy => (eRback.2.2 x hx y hy).1.mp hxy,
          fun x hx y hy hxy => (eRback.2.2 x hx y hy).2.mp hxy⟩
      have hFinv_stage0 : BCovering B (A.sequence.stage 0) F.invFun := by
        rw [A.seed]
        exact (bCovering_iff_of_iso_id B eEnc F.invFun).mp hFinv_Rstr
      have hU_eq : Rstr.U = Renc.U :=
        eEnc.universe_eq_of_id.trans (Finite.RationalPresentation.toStr_U Renc)
      -- A.label ∘ F.toFun is an exact iso ofHierarchy B U ≃ ofOrdinals (...)
      have hAF_iso : ∀ u ∈ U, ∀ v ∈ U,
          (u < v → A.label (F.toFun u) < A.label (F.toFun v)) ∧
          (B.r₁ u v ↔ R1 (A.label (F.toFun u)) (A.label (F.toFun v))) ∧
          (B.r₂ u v ↔ R2 (A.label (F.toFun u)) (A.label (F.toFun v))) := by
        intro u hu v hv
        have huR : F.toFun u ∈ Renc.U := hU_eq ▸ eR.mem hu
        have hvR : F.toFun v ∈ Renc.U := hU_eq ▸ eR.mem hv
        have h1 := eR.2.2 u hu v hv
        have h2 := eEnc.2.2 (F.toFun u) (eR.mem hu) (F.toFun v) (eR.mem hv)
        have h3 := A.seed_isIso.2.2 (F.toFun u) huR (F.toFun v) hvR
        exact ⟨fun huv => A.seed_isIso.2.1 _ huR _ hvR (eR.2.1 u hu v hv huv),
          h1.1.trans (h2.1.trans h3.1), h1.2.trans (h2.2.trans h3.2)⟩
      -- p₁ = A.label ∘ F.toFun ∘ hmin and p₂ = A.label ∘ F.toFun ∘ g are R₂-coverings of P
      have hp₁ : P.CoveringR (fun x => A.label (F.toFun (hmin x))) := by
        refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
        · exact (hAF_iso _ (Finset.mem_union_left _ (Finset.mem_image_of_mem hmin hx))
            _ (Finset.mem_union_left _ (Finset.mem_image_of_mem hmin hy))).1
            (hmin_cov.1 x hx y hy hxy)
        · exact (hAF_iso _ (Finset.mem_union_left _ (Finset.mem_image_of_mem hmin hx))
            _ (Finset.mem_union_left _ (Finset.mem_image_of_mem hmin hy))).2.1.mp
            (hmin_cov.2.1 x hx y hy hxy)
        · exact (hAF_iso _ (Finset.mem_union_left _ (Finset.mem_image_of_mem hmin hx))
            _ (Finset.mem_union_left _ (Finset.mem_image_of_mem hmin hy))).2.2.mp
            (hmin_cov.2.2 x hx y hy hxy)
      have hp₂ : P.CoveringR (fun x => A.label (F.toFun (g x))) := by
        refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
        · exact (hAF_iso _ (Finset.mem_union_right _ (Finset.mem_image_of_mem g hx))
            _ (Finset.mem_union_right _ (Finset.mem_image_of_mem g hy))).1
            (gcov.1 x hx y hy hxy)
        · exact (hAF_iso _ (Finset.mem_union_right _ (Finset.mem_image_of_mem g hx))
            _ (Finset.mem_union_right _ (Finset.mem_image_of_mem g hy))).2.1.mp
            (gcov.2.1 x hx y hy hxy)
        · exact (hAF_iso _ (Finset.mem_union_right _ (Finset.mem_image_of_mem g hx))
            _ (Finset.mem_union_right _ (Finset.mem_image_of_mem g hy))).2.2.mp
            (gcov.2.2 x hx y hy hxy)
      -- Pointwise-least exact R₂-copy of P
      let FP := finiteRationalRelabeling P.U
      let PQ := P.map FP.toFun
      have eP : Str.IsIso P PQ FP.toFun := FP.isIso (Finset.Subset.refl P.U)
      have ePback : Str.IsIso PQ P FP.invFun := FP.inverse_isIso (Finset.Subset.refl P.U)
      obtain ⟨pQ, epQ, _, hpQ_least⟩ := exists_minimal_copy_in_core PQ (eP.isPattern hP)
      let p₀ : α → O := pQ ∘ FP.toFun
      have hp₀_iso : Str.IsIso P (Str.ofOrdinals (P.U.image p₀)) p₀ := by
        refine ⟨rfl, ?_, ?_⟩
        · intro x hx y hy hxy
          exact epQ.2.1 _ (eP.mem hx) _ (eP.mem hy) (eP.2.1 x hx y hy hxy)
        · intro x hx y hy
          have h1 := eP.2.2 x hx y hy
          have h2 := epQ.2.2 _ (eP.mem hx) _ (eP.mem hy)
          exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
      have hp₀_le : ∀ φ : α → O, P.CoveringR φ → ∀ x ∈ P.U, p₀ x ≤ φ x := by
        intro φ hφ x hx
        have hφQ : PQ.CoveringR (φ ∘ FP.invFun) := by
          refine ⟨fun u hu v hv huv => hφ.1 _ (ePback.mem hu) _ (ePback.mem hv) (ePback.2.1 u hu v hv huv),
            fun u hu v hv huv => hφ.2.1 _ (ePback.mem hu) _ (ePback.mem hv) ((ePback.2.2 u hu v hv).1.mp huv),
            fun u hu v hv huv => hφ.2.2 _ (ePback.mem hu) _ (ePback.mem hv) ((ePback.2.2 u hu v hv).2.mp huv)⟩
        have := hpQ_least (φ ∘ FP.invFun) hφQ (FP.toFun x) (eP.mem hx)
        simpa only [p₀, Function.comp_apply, FP.left_inv x hx] using this
      -- Each p₀ x ≤ A.label (F.toFun (hmin x)) < A.bound, so p₀ x = A.label (q x) in some stage
      have hp₀_lt_bound : ∀ x ∈ P.U, p₀ x < A.bound := by
        intro x hx
        have h1 : p₀ x ≤ A.label (F.toFun (hmin x)) := hp₀_le _ hp₁ x hx
        have hmem : F.toFun (hmin x) ∈ Renc.U :=
          hU_eq ▸ eR.mem (Finset.mem_union_left _ (Finset.mem_image_of_mem hmin hx))
        exact h1.trans_lt (A.seed_label_lt_bound hmem)
      have hpre : ∀ x, x ∈ P.U → ∃ n : ℕ, ∃ q ∈ (A.sequence.stage n).U, A.label q = p₀ x := by
        intro x hx
        let y : A.sequence.Limit := A.ordinal.orderIso.symm ⟨p₀ x, hp₀_lt_bound x hx⟩
        obtain ⟨n, hn⟩ := y.property
        refine ⟨n, y.val, hn, ?_⟩
        change A.ordinal.label y.val = p₀ x
        rw [A.ordinal.label_eq y]
        exact congrArg Subtype.val (A.ordinal.orderIso.apply_symm_apply ⟨p₀ x, hp₀_lt_bound x hx⟩)
      let N : ℕ := P.U.sup (fun x => if hx : x ∈ P.U then Classical.choose (hpre x hx) else 0)
      let q : α → ℚ := fun x =>
        if hx : x ∈ P.U then Classical.choose (Classical.choose_spec (hpre x hx)) else 0
      have hq_mem : ∀ x ∈ P.U, q x ∈ (A.sequence.stage N).U := by
        intro x hx
        have hn_le : Classical.choose (hpre x hx) ≤ N := by
          have := Finset.le_sup (f := fun x => if hx : x ∈ P.U then Classical.choose (hpre x hx) else 0) hx
          simpa only [dif_pos hx] using this
        have hspec := Classical.choose_spec (Classical.choose_spec (hpre x hx))
        have hsub : Str.IsSub (A.sequence.stage (Classical.choose (hpre x hx))) (A.sequence.stage N) :=
          GeneratingSequence_isSub_of_le A.sequence hn_le
        simpa only [q, dif_pos hx] using hsub.1 hspec.1
      have hq_label : ∀ x ∈ P.U, A.ordinal.label (q x) = p₀ x := by
        intro x hx
        have hspec := Classical.choose_spec (Classical.choose_spec (hpre x hx))
        simpa only [q, dif_pos hx] using hspec.2
      -- Extend F.invFun from stage 0 to stage N in B
      obtain ⟨k, kcov, kext⟩ := GeneratingSequence_bCovering_extend_stage B A.sequence N hFinv_stage0
      -- Verify k ∘ q is a B-covering of P
      have hstage_iso := A.ordinal.stage_isIso N
      have hk_q_cov : BCovering B P (k ∘ q) := by
        refine ⟨?_, ?_, ?_⟩
        · intro x hx y hy hxy
          have hqlt : q x < q y := by
            by_contra hnot
            rcases (not_lt.mp hnot).lt_or_eq with hgt | heq
            · have := hstage_iso.2.1 (q y) (hq_mem y hy) (q x) (hq_mem x hx) hgt
              rw [hq_label y hy, hq_label x hx] at this
              exact not_lt_of_gt (hp₀_iso.2.1 x hx y hy hxy) this
            · have := congrArg A.ordinal.label heq
              rw [hq_label y hy, hq_label x hx] at this
              exact (hp₀_iso.2.1 x hx y hy hxy).ne this.symm
          exact kcov.1 (q x) (hq_mem x hx) (q y) (hq_mem y hy) hqlt
        · intro x hx y hy hxy
          have hr : (A.sequence.stage N).r₁ (q x) (q y) := by
            have := (hstage_iso.2.2 (q x) (hq_mem x hx) (q y) (hq_mem y hy)).1.mpr
            rw [hq_label x hx, hq_label y hy] at this
            exact this ((hp₀_iso.2.2 x hx y hy).1.mp hxy)
          exact kcov.2.1 (q x) (hq_mem x hx) (q y) (hq_mem y hy) hr
        · intro x hx y hy hxy
          have hr : (A.sequence.stage N).r₂ (q x) (q y) := by
            have := (hstage_iso.2.2 (q x) (hq_mem x hx) (q y) (hq_mem y hy)).2.mpr
            rw [hq_label x hx, hq_label y hy] at this
            exact this ((hp₀_iso.2.2 x hx y hy).2.mp hxy)
          exact kcov.2.2 (q x) (hq_mem x hx) (q y) (hq_mem y hy) hr
      -- Helper: q x ≤ F.toFun (hmin x) and q x ≤ F.toFun (g x)
      have hq_le_hmin : ∀ x ∈ P.U, q x ≤ F.toFun (hmin x) := by
        intro x hx
        have hmem0 : F.toFun (hmin x) ∈ (A.sequence.stage 0).U := by
          rw [A.seed]
          exact eEnc.universe_eq_of_id ▸ eR.mem (Finset.mem_union_left _ (Finset.mem_image_of_mem hmin hx))
        have hmemN := (GeneratingSequence_zero_isSub A.sequence N).1 hmem0
        by_contra hnot
        have hgt := hstage_iso.2.1 _ hmemN _ (hq_mem x hx) (not_le.mp hnot)
        rw [hq_label x hx] at hgt
        exact not_lt_of_ge (hp₀_le _ hp₁ x hx) hgt
      have hq_le_g : ∀ x ∈ P.U, q x ≤ F.toFun (g x) := by
        intro x hx
        have hmem0 : F.toFun (g x) ∈ (A.sequence.stage 0).U := by
          rw [A.seed]
          exact eEnc.universe_eq_of_id ▸ eR.mem (Finset.mem_union_right _ (Finset.mem_image_of_mem g hx))
        have hmemN := (GeneratingSequence_zero_isSub A.sequence N).1 hmem0
        by_contra hnot
        have hgt := hstage_iso.2.1 _ hmemN _ (hq_mem x hx) (not_le.mp hnot)
        rw [hq_label x hx] at hgt
        exact not_lt_of_ge (hp₀_le _ hp₂ x hx) hgt
      have hk_q_le_hmin : ∀ x ∈ P.U, (k ∘ q) x ≤ hmin x := by
        intro x hx
        have hmem0 : F.toFun (hmin x) ∈ (A.sequence.stage 0).U := by
          rw [A.seed]
          have : F.toFun (hmin x) ∈ Rstr.U := eR.mem (Finset.mem_union_left _ (Finset.mem_image_of_mem hmin hx))
          exact (eEnc.universe_eq_of_id ▸ this)
        have hmemN := (GeneratingSequence_zero_isSub A.sequence N).1 hmem0
        have hle := Str.IsCovering.le_of_le kcov (hq_mem x hx) hmemN (hq_le_hmin x hx)
        rw [kext _ hmem0, F.left_inv _ (Finset.mem_union_left _ (Finset.mem_image_of_mem hmin hx))] at hle
        exact hle
      have hk_q_eq_hmin : ∀ x ∈ P.U, (k ∘ q) x = hmin x :=
        hmin_min (k ∘ q) hk_q_cov hk_q_le_hmin
      refine ⟨?_, ?_⟩
      · intro x hx
        have hmem0 : F.toFun (g x) ∈ (A.sequence.stage 0).U := by
          rw [A.seed]
          have : F.toFun (g x) ∈ Rstr.U := eR.mem (Finset.mem_union_right _ (Finset.mem_image_of_mem g hx))
          exact (eEnc.universe_eq_of_id ▸ this)
        have hmemN := (GeneratingSequence_zero_isSub A.sequence N).1 hmem0
        have hle := Str.IsCovering.le_of_le kcov (hq_mem x hx) hmemN (hq_le_g x hx)
        rw [kext _ hmem0, F.left_inv _ (Finset.mem_union_right _ (Finset.mem_image_of_mem g hx))] at hle
        exact (hk_q_eq_hmin x hx).symm.trans_le hle
      · -- q x = F.toFun (hmin x) for all x ∈ P.U, so p₀ x = A.label (F.toFun (hmin x))
        have hq_eq : ∀ x ∈ P.U, q x = F.toFun (hmin x) := by
          intro x hx
          have hmem0 : F.toFun (hmin x) ∈ (A.sequence.stage 0).U := by
            rw [A.seed]
            have : F.toFun (hmin x) ∈ Rstr.U := eR.mem (Finset.mem_union_left _ (Finset.mem_image_of_mem hmin hx))
            exact (eEnc.universe_eq_of_id ▸ this)
          have hmemN := (GeneratingSequence_zero_isSub A.sequence N).1 hmem0
          rcases (hq_le_hmin x hx).lt_or_eq with hlt | heq
          · have hlt' := kcov.1 _ (hq_mem x hx) _ hmemN hlt
            rw [kext _ hmem0, F.left_inv _ (Finset.mem_union_left _ (Finset.mem_image_of_mem hmin hx))] at hlt'
            exact absurd (hk_q_eq_hmin x hx) hlt'.ne
          · exact heq
        intro x hx y hy
        have hpx : p₀ x = A.label (F.toFun (hmin x)) := by
          rw [← hq_label x hx, hq_eq x hx]
        have hpy : p₀ y = A.label (F.toFun (hmin y)) := by
          rw [← hq_label y hy, hq_eq y hy]
        have h1 := hp₀_iso.2.2 x hx y hy
        have h2 := hAF_iso _ (Finset.mem_union_left _ (Finset.mem_image_of_mem hmin hx))
          _ (Finset.mem_union_left _ (Finset.mem_image_of_mem hmin hy))
        rw [hpx, hpy] at h1
        exact ⟨h1.1.trans h2.2.1.symm, h1.2.trans h2.2.2.symm⟩
    have hself := hcompare hmin hmin_cov
    refine ⟨hmin, ⟨rfl, hmin_cov.1, hself.2⟩, fun g gcov => (hcompare g gcov).1, ?_⟩
    intro T f ef hle
    have hfg : BCovering B P (f ∘ hmin) := by
      refine ⟨fun x hx y hy hxy => ef.2.1 _ (Finset.mem_image_of_mem hmin hx)
          _ (Finset.mem_image_of_mem hmin hy) (hmin_cov.1 x hx y hy hxy),
        fun x hx y hy hxy => (ef.2.2 _ (Finset.mem_image_of_mem hmin hx)
          _ (Finset.mem_image_of_mem hmin hy)).1.mp (hmin_cov.2.1 x hx y hy hxy),
        fun x hx y hy hxy => (ef.2.2 _ (Finset.mem_image_of_mem hmin hx)
          _ (Finset.mem_image_of_mem hmin hy)).2.mp (hmin_cov.2.2 x hx y hy hxy)⟩
    have heq : ∀ x ∈ P.U, (f ∘ hmin) x = hmin x :=
      hmin_min (f ∘ hmin) hfg (fun x hx => hle _ (Finset.mem_image_of_mem hmin hx))
    have hT : T = (P.U.image hmin).image f := ef.1.symm
    rw [hT]
    calc (P.U.image hmin).image f
        = (P.U.image hmin).image id := Finset.image_congr fun z hz => by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
            exact heq x hx
      _ = P.U.image hmin := Finset.image_id
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨hmin, ⟨rfl, ?_, ?_⟩, ?_, ?_⟩
    · intro x hx; simp [hne] at hx
    · intro x hx; simp [hne] at hx
    · intro _ _ x hx; simp [hne] at hx
    · intro T f ef _
      have : T = (P.U.image hmin).image f := ef.1.symm
      simpa [hne] using this

/-- The unique pointwise-least `B`-covering of a `B`-covered finite pattern `P`. -/
def bLeast (B : SoundHierarchy β) {P : Str α} (hP : P.IsPattern) (hcov : BCovered B P) : α → β :=
  Classical.choose (claim1_b_least_and_iso B hP hcov)

theorem bLeast_isIso (B : SoundHierarchy β) {P : Str α} (hP : P.IsPattern) (hcov : BCovered B P) :
    Str.IsIso P (ofHierarchy B (P.U.image (bLeast B hP hcov))) (bLeast B hP hcov) :=
  (Classical.choose_spec (claim1_b_least_and_iso B hP hcov)).1

theorem bLeast_le (B : SoundHierarchy β) {P : Str α} (hP : P.IsPattern) (hcov : BCovered B P)
    {g : α → β} (gcov : BCovering B P g) : ∀ x ∈ P.U, bLeast B hP hcov x ≤ g x :=
  (Classical.choose_spec (claim1_b_least_and_iso B hP hcov)).2.1 g gcov

end Claim1AndCore

section Instantiations

open Ordinal

open scoped Ordinal

/-- Carlson's canonical `(O; <, R₁, R₂)` is a `SoundHierarchy O`. -/
noncomputable def carlsonHierarchy : SoundHierarchy O where
  wf := Ordinal.lt_wf
  r₁ := R1
  r₂ := R2
  refl₁ := R1_refl
  trans₁ := R1_trans
  le₁ := R1_le
  convex₁ h1 h2 h3 := R1_between h3 h1 h2
  refl₂ := R2_refl
  trans₂ := R2_trans
  sub₂ := R2_R1
  respect₂ h1 h2 h3 := R2_respects_R1 h3 (R1_le h1) h2
  first {a b} h := ((R1_iff_firstCondition a b).mp h).2
  second {a b} h := (R2_iff_secondCondition a b).mp h

end Instantiations

end LogicUnity.CrossRepo.RnCategoricity

end
