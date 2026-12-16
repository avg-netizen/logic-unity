import LogicUnity.CrossRepo.RnSignedCore313
import LogicUnity.CrossRepo.RnAllRowCore313
import LogicUnity.CrossRepo.RnKappaRecursion
import Alexander313.Carlson.CoreIsominimal
import Alexander313.Carlson.OrdinalGenerationTransport
import R1Calculator.Correctness

/-!
# Carlson (2011) Categoricity Theorem for Pure Order-2 and Order-1 Patterns Across Arbitrary Sound Ambient Hierarchies (Component 9)

Formalizes unconditionally in Lean Carlson's Categoricity Theorem for pure patterns of
order 2 (Carlson 2011, *Categoricity for Patterns of Order 2*, arXiv:1104.1686v1,
adapted to the pure language without arithmetic `R₀`) and its order-1 specialization
(Carlson 2001, Theorem 9.1):

1. **`SoundHierarchy β`**: Any well-ordered linear order `(β, <)` with two binary relations
   `r₁, r₂` satisfying only partial-order inclusion (`r₂ ⊆ r₁ ⊆ ≤`), respecting (`r₁`
   respects `≤`, `r₂` respects `r₁`), and **one-way** reflection (`r₁ a b → FirstCondition`,
   `r₂ a b → SecondCondition` — no converse assumed).
2. **Carlson (2011) Lemmas 0.4–0.5**: Every `GeneratingRule` and `ExactlyGenerates` chain
   is cofinally valid in every `SoundHierarchy β` (`GeneratingRule.bCofinallyValid`,
   `ExactlyGenerates.bValid`, `GeneratingSequence.bCovering_extend_stage`).
3. **Carlson (2011) Claim 1**: Every `B`-covered finite pattern `P` has a unique
   pointwise-least `B`-covering `bLeast B P`, which is an **exact isomorphism** onto a
   `B`-isominimal finite substructure (`claim1_b_least_and_iso`).
4. **Carlson (2011) Categoricity Theorem (`categoricity_orderTwo`)**: The core `Core(B)`
   (union of all `B`-isominimal finite substructures) is `(≤, ≤₁, ≤₂)`-isomorphic to an
   initial segment `(Iio γ; ≤, R₁, R₂)` of Carlson's `Core(R₂)` with `γ ≤ coreBound`.
5. **Order-of-Values Invariance (`bValue_le_iff_carlson_value_le`, `bValue_le_iff_test`)**:
   Across all sound hierarchies `B`, the ordering of least maxima of `B`-covered order-2
   codes agrees identically with `RnCarlson313.value` and `RnCarlson313.test`.
6. **Full Core Categoricity & Pure `R_n` Instantiation**: Every `presents A false R` with
   `A 1 ∧ A 2` (for any `A`, including `R₂`, `R₃`, `R_n`, `R_∞`) and every initial segment
   `Iio λ` of any `SoundHierarchy` is a `SoundHierarchy`; when all `CoreSeed`s are covered,
   `Core(B) ≃ Core(R₂)`.
7. **Order-1 Categoricity (`categoricity_orderOne`, Carlson 2001 Thm 9.1)** + `R1Calculator`
   `by decide` checks below `ε₀`: Every one-way `Σ₁`-sound `(β; <, B₁)` has `Core(B₁)`
   isomorphic to an initial segment `Iio γ` of `(Iio ε₀; <, PureR1.R1)` with `γ ≤ ε₀`.
-/

noncomputable section

namespace LogicUnity.CrossRepo.RnCategoricity

open Classical Ordinal OriginalProblems.Patterns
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

/-! ### Section 2: Carlson (2011) Lemmas 0.4–0.5 (`B`-cofinal validity of all generating rules) -/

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

/-- Every finite chain of generating rules is `B`-cofinally valid. -/
theorem ExactlyGenerates_bCofinallyValid (B : SoundHierarchy β) {P Q : Str α}
    (c : Str.ExactlyGenerates P Q) : BCofinallyValid B P Q := by
  induction c using Str.ExactlyGenerates.rec (motive_1 := fun _ _ _ => True)
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · rename_i S hS
    exact BCofinallyValid.of_same_universe B (Str.IsSub.refl S) rfl
  · rename_i c d ihc _
    exact ihc.trans (GeneratingRule_bCofinallyValid B d) c.sound.2.2.1.2.1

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

/-! ### Section 3: Carlson (2011) Claim 1 — Pointwise-least `B`-coverings and `B`-isominimality -/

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

/-- Strictly increasing map `Fin n → Fin n` is the identity. -/
private theorem strictMono_fin_eq_id {n : ℕ} {φ : Fin n → Fin n} (hφ : StrictMono φ) :
    ∀ i : Fin n, φ i = i := by
  have hge : ∀ k (hk : k < n), k ≤ (φ ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hlt : (φ ⟨k, Nat.lt_of_succ_lt hk⟩).val < (φ ⟨k + 1, hk⟩).val :=
        hφ (Nat.lt_succ_self k)
      have := ih (Nat.lt_of_succ_lt hk)
      omega
  have hle : ∀ d (k : ℕ) (hk : k < n), n - 1 - k = d → (φ ⟨k, hk⟩).val ≤ k := by
    intro d
    induction d with
    | zero =>
      intro k hk hd
      have : (φ ⟨k, hk⟩).val < n := (φ ⟨k, hk⟩).isLt
      omega
    | succ d ih =>
      intro k hk hd
      have hk1 : k + 1 < n := by omega
      have hlt : (φ ⟨k, hk⟩).val < (φ ⟨k + 1, hk1⟩).val :=
        hφ (Nat.lt_succ_self k)
      have := ih (k + 1) hk1 (by omega)
      omega
  intro i
  exact Fin.ext (le_antisymm (hle (n - 1 - i.val) i.val i.isLt rfl) (hge i.val i.isLt))

/-- Strictly increasing bijection from a finite set to itself is the identity. -/
private theorem strictMono_finset_eq_id {U : Finset β} {f : β → β}
    (himg : U.image f = U) (hmono : ∀ x ∈ U, ∀ y ∈ U, x < y → f x < f y) :
    ∀ x ∈ U, f x = x := by
  intro x hx
  let e : Fin U.card ≃o U := U.orderIsoOfFin rfl
  have hmem : ∀ j : Fin U.card, f (e j).val ∈ U := fun j => by
    have h := Finset.mem_image_of_mem f (e j).property
    rwa [himg] at h
  let φ : Fin U.card → Fin U.card := fun j => e.symm ⟨f (e j).val, hmem j⟩
  have hφ_strict : StrictMono φ := by
    intro j₁ j₂ hj
    exact e.symm.strictMono (hmono _ (e j₁).property _ (e j₂).property (e.strictMono hj))
  have hbij : ∀ i : Fin U.card, f (e i).val = (e i).val := by
    intro i
    have := congrArg (fun k => (e k).val) (strictMono_fin_eq_id hφ_strict i)
    simpa only [φ, OrderIso.apply_symm_apply] using this
  have := hbij (e.symm ⟨x, hx⟩)
  simpa only [OrderIso.apply_symm_apply] using this

/-- The union of two `B`-isominimal finite subsets is `B`-isominimal. -/
theorem IsominimalInB.union {B : SoundHierarchy β} {U₁ U₂ : Finset β}
    (h₁ : IsominimalInB B U₁) (h₂ : IsominimalInB B U₂) :
    IsominimalInB B (U₁ ∪ U₂) := by
  intro T f ef hle
  have ef₁ : Str.IsIso (ofHierarchy B U₁) (ofHierarchy B (U₁.image f)) f :=
    ⟨rfl, fun x hx y hy hxy => ef.2.1 x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy) hxy,
      fun x hx y hy => ef.2.2 x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy)⟩
  have ef₂ : Str.IsIso (ofHierarchy B U₂) (ofHierarchy B (U₂.image f)) f :=
    ⟨rfl, fun x hx y hy hxy => ef.2.1 x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy) hxy,
      fun x hx y hy => ef.2.2 x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)⟩
  have hT₁ : U₁.image f = U₁ := h₁ (U₁.image f) f ef₁ (fun z hz => hle z (Finset.mem_union_left _ hz))
  have hT₂ : U₂.image f = U₂ := h₂ (U₂.image f) f ef₂ (fun z hz => hle z (Finset.mem_union_right _ hz))
  have hT : T = (U₁ ∪ U₂).image f := ef.1.symm
  rw [hT, Finset.image_union, hT₁, hT₂]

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

theorem bLeast_covering (B : SoundHierarchy β) {P : Str α} (hP : P.IsPattern) (hcov : BCovered B P) :
    BCovering B P (bLeast B hP hcov) :=
  have e := bLeast_isIso B hP hcov
  ⟨e.2.1, fun x hx y hy hxy => (e.2.2 x hx y hy).1.mp hxy,
    fun x hx y hy hxy => (e.2.2 x hx y hy).2.mp hxy⟩

theorem bLeast_le (B : SoundHierarchy β) {P : Str α} (hP : P.IsPattern) (hcov : BCovered B P)
    {g : α → β} (gcov : BCovering B P g) : ∀ x ∈ P.U, bLeast B hP hcov x ≤ g x :=
  (Classical.choose_spec (claim1_b_least_and_iso B hP hcov)).2.1 g gcov

theorem bLeast_isominimal (B : SoundHierarchy β) {P : Str α} (hP : P.IsPattern) (hcov : BCovered B P) :
    IsominimalInB B (P.U.image (bLeast B hP hcov)) :=
  (Classical.choose_spec (claim1_b_least_and_iso B hP hcov)).2.2

/-- The core `Core(B)` of a sound ambient hierarchy `B`: the union of all `B`-isominimal
finite substructures. -/
def CorePointB (B : SoundHierarchy β) (b : β) : Prop :=
  ∃ U : Finset β, b ∈ U ∧ IsominimalInB B U

/-- If `U` is `B`-isominimal, then `id` is the pointwise-least `B`-covering of `ofHierarchy B U`. -/
theorem IsominimalInB.le_of_bCovering {B : SoundHierarchy β} {U : Finset β}
    (hU : IsominimalInB B U) {g : β → β} (gcov : BCovering B (ofHierarchy B U) g) :
    ∀ z ∈ U, z ≤ g z := by
  have hcov : BCovered B (ofHierarchy B U) :=
    ⟨id, ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩⟩
  let hmin := bLeast B (ofHierarchy_isPattern B U) hcov
  have hle_id : ∀ z ∈ U, hmin z ≤ z :=
    bLeast_le B (ofHierarchy_isPattern B U) hcov
      ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩
  have hT : U.image hmin = U := hU (U.image hmin) hmin (bLeast_isIso B (ofHierarchy_isPattern B U) hcov) hle_id
  have hid : ∀ z ∈ U, hmin z = z :=
    strictMono_finset_eq_id hT (bLeast_isIso B (ofHierarchy_isPattern B U) hcov).2.1
  intro z hz
  calc z = hmin z := (hid z hz).symm
    _ ≤ g z := bLeast_le B (ofHierarchy_isPattern B U) hcov gcov z hz

/-- Every `B`-isominimal finite subset `U` has a unique canonical exact isomorphism into
Carlson's `Core(R₂)` (the pointwise-least `R₂`-copy of `ofHierarchy B U`). -/
theorem exists_unique_coreMap_of_isominimal (B : SoundHierarchy β) {U : Finset β}
    (_hU : IsominimalInB B U) :
    ∃ φ : β → O,
      Str.IsIso (ofHierarchy B U) (Str.ofOrdinals (U.image φ)) φ ∧
      (∀ z ∈ U, φ z < coreBound) ∧
      (∀ ψ : β → O, (ofHierarchy B U).CoveringR ψ → ∀ z ∈ U, φ z ≤ ψ z) := by
  by_cases hne : U.Nonempty
  · obtain ⟨u₀, _⟩ := hne
    haveI : Nonempty β := ⟨u₀⟩
    let F := finiteRationalRelabeling U
    let Q := (ofHierarchy B U).map F.toFun
    have e : Str.IsIso (ofHierarchy B U) Q F.toFun := F.isIso (Finset.Subset.refl U)
    have eback : Str.IsIso Q (ofHierarchy B U) F.invFun := F.inverse_isIso (Finset.Subset.refl U)
    obtain ⟨h, eh, hcore, hleast⟩ := exists_minimal_copy_in_core Q (e.isPattern (ofHierarchy_isPattern B U))
    refine ⟨h ∘ F.toFun, ?_, fun z hz => hcore _ (e.mem hz), ?_⟩
    · refine ⟨rfl, ?_, ?_⟩
      · intro x hx y hy hxy
        exact eh.2.1 _ (e.mem hx) _ (e.mem hy) (e.2.1 x hx y hy hxy)
      · intro x hx y hy
        have h1 := e.2.2 x hx y hy
        have h2 := eh.2.2 _ (e.mem hx) _ (e.mem hy)
        exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    · intro ψ hψ z hz
      have hψQ : Q.CoveringR (ψ ∘ F.invFun) :=
        ⟨fun u hu v hv huv => hψ.1 _ (eback.mem hu) _ (eback.mem hv) (eback.2.1 u hu v hv huv),
          fun u hu v hv huv => hψ.2.1 _ (eback.mem hu) _ (eback.mem hv) ((eback.2.2 u hu v hv).1.mp huv),
          fun u hu v hv huv => hψ.2.2 _ (eback.mem hu) _ (eback.mem hv) ((eback.2.2 u hu v hv).2.mp huv)⟩
      have := hleast (ψ ∘ F.invFun) hψQ (F.toFun z) (e.mem hz)
      simpa only [Function.comp_apply, F.left_inv z hz] using this
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨fun _ => 0, ⟨rfl, ?_, ?_⟩, ?_, ?_⟩
    · intro x hx; simp [ofHierarchy, hne] at hx
    · intro x hx; simp [ofHierarchy, hne] at hx
    · intro x hx; simp [hne] at hx
    · intro _ _ x hx; simp [hne] at hx

/-- Coherence of canonical `Core(R₂)` embeddings across nested `B`-isominimal subsets `U ⊆ V`. -/
theorem coreMap_eq_of_subset (B : SoundHierarchy β) {U V : Finset β}
    (hU : IsominimalInB B U) (_hV : IsominimalInB B V) (hUV : U ⊆ V)
    {φU φV : β → O}
    (hφU_iso : Str.IsIso (ofHierarchy B U) (Str.ofOrdinals (U.image φU)) φU)
    (hφU_least : ∀ ψ : β → O, (ofHierarchy B U).CoveringR ψ → ∀ z ∈ U, φU z ≤ ψ z)
    (hφV_iso : Str.IsIso (ofHierarchy B V) (Str.ofOrdinals (V.image φV)) φV)
    (hφV_least : ∀ ψ : β → O, (ofHierarchy B V).CoveringR ψ → ∀ z ∈ V, φV z ≤ ψ z) :
    ∀ u ∈ U, φU u = φV u := by
  intro u hu
  haveI : Nonempty β := ⟨u⟩
  have hφV_covU : (ofHierarchy B U).CoveringR φV :=
    ⟨fun x hx y hy hxy => hφV_iso.2.1 x (hUV hx) y (hUV hy) hxy,
      fun x hx y hy hxy => (hφV_iso.2.2 x (hUV hx) y (hUV hy)).1.mp hxy,
      fun x hx y hy hxy => (hφV_iso.2.2 x (hUV hx) y (hUV hy)).2.mp hxy⟩
  have hle : ∀ z ∈ U, φU z ≤ φV z := hφU_least φV hφV_covU
  -- Realize V via its CoreSeed A_V; since φU ≤ φV = A_V.label ∘ F_V < A_V.bound, φU(U) lies in stage N
  let F := finiteRationalRelabeling V
  let Rstr := (ofHierarchy B V).map F.toFun
  have eR : Str.IsIso (ofHierarchy B V) Rstr F.toFun := F.isIso (Finset.Subset.refl V)
  have eRback : Str.IsIso Rstr (ofHierarchy B V) F.invFun := F.inverse_isIso (Finset.Subset.refl V)
  let Renc := Finite.RationalPresentation.encode Rstr
  have eEnc : Str.IsIso Rstr Renc.toStr id := Finite.RationalPresentation.presentation_iso Rstr
  let Rseed : CoreSeed := ⟨Renc, eEnc.isPattern (eR.isPattern (ofHierarchy_isPattern B V))⟩
  let A := coreRealization Rseed
  have hU_eq : Rstr.U = Renc.U :=
    eEnc.universe_eq_of_id.trans (Finite.RationalPresentation.toStr_U Renc)
  -- A.label ∘ F.toFun equals φV on V (both are pointwise-least R₂-coverings of ofHierarchy B V)
  have hAF_cov : (ofHierarchy B V).CoveringR (A.label ∘ F.toFun) := by
    refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
    · have hxR : F.toFun x ∈ Renc.U := hU_eq ▸ eR.mem hx
      have hyR : F.toFun y ∈ Renc.U := hU_eq ▸ eR.mem hy
      exact A.seed_isIso.2.1 _ hxR _ hyR (eR.2.1 x hx y hy hxy)
    · have hxR : F.toFun x ∈ Renc.U := hU_eq ▸ eR.mem hx
      have hyR : F.toFun y ∈ Renc.U := hU_eq ▸ eR.mem hy
      exact (A.seed_isIso.2.2 _ hxR _ hyR).1.mp ((eEnc.2.2 _ (eR.mem hx) _ (eR.mem hy)).1.mp
        ((eR.2.2 x hx y hy).1.mp hxy))
    · have hxR : F.toFun x ∈ Renc.U := hU_eq ▸ eR.mem hx
      have hyR : F.toFun y ∈ Renc.U := hU_eq ▸ eR.mem hy
      exact (A.seed_isIso.2.2 _ hxR _ hyR).2.mp ((eEnc.2.2 _ (eR.mem hx) _ (eR.mem hy)).2.mp
        ((eR.2.2 x hx y hy).2.mp hxy))
  have hφV_seed : Renc.toStr.CoveringR (φV ∘ F.invFun) := by
    have hcovR : Rstr.CoveringR (φV ∘ F.invFun) :=
      ⟨fun x hx y hy hxy => hφV_iso.2.1 _ (eRback.mem hx) _ (eRback.mem hy) (eRback.2.1 x hx y hy hxy),
        fun x hx y hy hxy => (hφV_iso.2.2 _ (eRback.mem hx) _ (eRback.mem hy)).1.mp
          ((eRback.2.2 x hx y hy).1.mp hxy),
        fun x hx y hy hxy => (hφV_iso.2.2 _ (eRback.mem hx) _ (eRback.mem hy)).2.mp
          ((eRback.2.2 x hx y hy).2.mp hxy)⟩
    have hUeq := eEnc.universe_eq_of_id
    refine ⟨fun x hx y hy hxy => hcovR.1 x (hUeq ▸ hx) y (hUeq ▸ hy) hxy,
      fun x hx y hy hxy => hcovR.2.1 x (hUeq ▸ hx) y (hUeq ▸ hy) ((eEnc.2.2 x (hUeq ▸ hx) y (hUeq ▸ hy)).1.mpr hxy),
      fun x hx y hy hxy => hcovR.2.2 x (hUeq ▸ hx) y (hUeq ▸ hy) ((eEnc.2.2 x (hUeq ▸ hx) y (hUeq ▸ hy)).2.mpr hxy)⟩
  have hAF_eq_φV : ∀ v ∈ V, A.ordinal.label (F.toFun v) = φV v := by
    intro v hv
    have hvR : F.toFun v ∈ Renc.U := hU_eq ▸ eR.mem hv
    have h1 := hφV_least (A.label ∘ F.toFun) hAF_cov v hv
    have h2 := A.seed_minimal hφV_seed hvR
    simp only [Function.comp_apply, F.left_inv v hv] at h2
    exact le_antisymm h2 h1
  -- Every φU z < A.bound, so find stage N containing preimages q z
  have hφU_lt : ∀ z ∈ U, φU z < A.bound := by
    intro z hz
    have hzR : F.toFun z ∈ Renc.U := hU_eq ▸ eR.mem (hUV hz)
    exact (hle z hz).trans_lt ((hAF_eq_φV z (hUV hz)) ▸ A.seed_label_lt_bound hzR)
  have hpre : ∀ z, z ∈ U → ∃ n : ℕ, ∃ q ∈ (A.sequence.stage n).U, A.label q = φU z := by
    intro z hz
    let y : A.sequence.Limit := A.ordinal.orderIso.symm ⟨φU z, hφU_lt z hz⟩
    obtain ⟨n, hn⟩ := y.property
    refine ⟨n, y.val, hn, ?_⟩
    change A.ordinal.label y.val = φU z
    rw [A.ordinal.label_eq y]
    exact congrArg Subtype.val (A.ordinal.orderIso.apply_symm_apply ⟨φU z, hφU_lt z hz⟩)
  let N : ℕ := U.sup (fun z => if hz : z ∈ U then Classical.choose (hpre z hz) else 0)
  let q : β → ℚ := fun z =>
    if hz : z ∈ U then Classical.choose (Classical.choose_spec (hpre z hz)) else 0
  have hq_mem : ∀ z ∈ U, q z ∈ (A.sequence.stage N).U := by
    intro z hz
    have hn_le : Classical.choose (hpre z hz) ≤ N := by
      have := Finset.le_sup (f := fun z => if hz : z ∈ U then Classical.choose (hpre z hz) else 0) hz
      simpa only [dif_pos hz] using this
    have hspec := Classical.choose_spec (Classical.choose_spec (hpre z hz))
    simpa only [q, dif_pos hz] using (GeneratingSequence_isSub_of_le A.sequence hn_le).1 hspec.1
  have hq_label : ∀ z ∈ U, A.ordinal.label (q z) = φU z := by
    intro z hz
    simpa only [q, dif_pos hz] using (Classical.choose_spec (Classical.choose_spec (hpre z hz))).2
  -- Extend F.invFun to stage N in B
  have hFinv_Rstr : BCovering B Rstr F.invFun :=
    ⟨eRback.2.1, fun x hx y hy hxy => (eRback.2.2 x hx y hy).1.mp hxy,
      fun x hx y hy hxy => (eRback.2.2 x hx y hy).2.mp hxy⟩
  have hFinv_stage0 : BCovering B (A.sequence.stage 0) F.invFun := by
    rw [A.seed]
    exact (bCovering_iff_of_iso_id B eEnc F.invFun).mp hFinv_Rstr
  obtain ⟨k, kcov, kext⟩ := GeneratingSequence_bCovering_extend_stage B A.sequence N hFinv_stage0
  have hstage_iso := A.ordinal.stage_isIso N
  have hk_q_cov : BCovering B (ofHierarchy B U) (k ∘ q) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy hxy
      have hqlt : q x < q y := by
        by_contra hnot
        rcases (not_lt.mp hnot).lt_or_eq with hgt | heq
        · have := hstage_iso.2.1 (q y) (hq_mem y hy) (q x) (hq_mem x hx) hgt
          rw [hq_label y hy, hq_label x hx] at this
          exact not_lt_of_gt (hφU_iso.2.1 x hx y hy hxy) this
        · have := congrArg A.ordinal.label heq
          rw [hq_label y hy, hq_label x hx] at this
          exact (hφU_iso.2.1 x hx y hy hxy).ne this.symm
      exact kcov.1 (q x) (hq_mem x hx) (q y) (hq_mem y hy) hqlt
    · intro x hx y hy hxy
      have hr : (A.sequence.stage N).r₁ (q x) (q y) := by
        have := (hstage_iso.2.2 (q x) (hq_mem x hx) (q y) (hq_mem y hy)).1.mpr
        rw [hq_label x hx, hq_label y hy] at this
        exact this ((hφU_iso.2.2 x hx y hy).1.mp hxy)
      exact kcov.2.1 (q x) (hq_mem x hx) (q y) (hq_mem y hy) hr
    · intro x hx y hy hxy
      have hr : (A.sequence.stage N).r₂ (q x) (q y) := by
        have := (hstage_iso.2.2 (q x) (hq_mem x hx) (q y) (hq_mem y hy)).2.mpr
        rw [hq_label x hx, hq_label y hy] at this
        exact this ((hφU_iso.2.2 x hx y hy).2.mp hxy)
      exact kcov.2.2 (q x) (hq_mem x hx) (q y) (hq_mem y hy) hr
  -- q u ≤ F.toFun u because A.label (q u) = φU u ≤ φV u = A.label (F.toFun u)
  have hu0 : F.toFun u ∈ (A.sequence.stage 0).U := by
    rw [A.seed]
    exact eEnc.universe_eq_of_id ▸ eR.mem (hUV hu)
  have huN := (GeneratingSequence_zero_isSub A.sequence N).1 hu0
  have hq_le_F : q u ≤ F.toFun u := by
    by_contra hnot
    have hgt := hstage_iso.2.1 _ huN _ (hq_mem u hu) (not_le.mp hnot)
    rw [hq_label u hu, hAF_eq_φV u (hUV hu)] at hgt
    exact not_lt_of_ge (hle u hu) hgt
  -- By B-isominimality of U, u ≤ k (q u), forcing q u = F.toFun u
  have hu_le : u ≤ k (q u) := hU.le_of_bCovering hk_q_cov u hu
  have hq_eq : q u = F.toFun u := by
    rcases hq_le_F.lt_or_eq with hlt | heq
    · have hlt' := kcov.1 _ (hq_mem u hu) _ huN hlt
      rw [kext _ hu0, F.left_inv u (hUV hu)] at hlt'
      exact absurd (hu_le.trans_lt hlt') (lt_irrefl _)
    · exact heq
  rw [← hq_label u hu, hq_eq, hAF_eq_φV u (hUV hu)]

end Claim1AndCore

/-! ### Section 4: Carlson (2011) Categoricity Theorem and Order-of-Values Invariance -/

section Categoricity

variable {β : Type*} [LinearOrder β]

/-- Canonical map sending every element `b ∈ Core(B)` to its ordinal in Carlson's `Core(R₂)`. -/
def coreEmbed (B : SoundHierarchy β) (b : {x : β // CorePointB B x}) : O :=
  let hU := (Classical.choose_spec b.property).2
  Classical.choose (exists_unique_coreMap_of_isominimal B hU) b.val

theorem coreEmbed_eq_of_isominimal (B : SoundHierarchy β) {U : Finset β}
    (hU : IsominimalInB B U) {φ : β → O}
    (hφ_iso : Str.IsIso (ofHierarchy B U) (Str.ofOrdinals (U.image φ)) φ)
    (hφ_least : ∀ ψ : β → O, (ofHierarchy B U).CoveringR ψ → ∀ z ∈ U, φ z ≤ ψ z)
    {b : β} (hb : b ∈ U) :
    coreEmbed B ⟨b, U, hb, hU⟩ = φ b := by
  let U₀ := Classical.choose (show CorePointB B b from ⟨U, hb, hU⟩)
  have hU₀_mem : b ∈ U₀ := (Classical.choose_spec (show CorePointB B b from ⟨U, hb, hU⟩)).1
  have hU₀ : IsominimalInB B U₀ := (Classical.choose_spec (show CorePointB B b from ⟨U, hb, hU⟩)).2
  let φ₀ := Classical.choose (exists_unique_coreMap_of_isominimal B hU₀)
  have hφ₀ := Classical.choose_spec (exists_unique_coreMap_of_isominimal B hU₀)
  let V := U₀ ∪ U
  have hV : IsominimalInB B V := hU₀.union hU
  obtain ⟨φV, hφV_iso, _, hφV_least⟩ := exists_unique_coreMap_of_isominimal B hV
  have h1 := coreMap_eq_of_subset B hU₀ hV Finset.subset_union_left hφ₀.1 hφ₀.2.2 hφV_iso hφV_least b hU₀_mem
  have h2 := coreMap_eq_of_subset B hU hV Finset.subset_union_right hφ_iso hφ_least hφV_iso hφV_least b hb
  exact h1.trans h2.symm

theorem coreEmbed_lt_coreBound (B : SoundHierarchy β) (b : {x : β // CorePointB B x}) :
    coreEmbed B b < coreBound := by
  let U := Classical.choose b.property
  have hspec := Classical.choose_spec b.property
  exact (Classical.choose_spec (exists_unique_coreMap_of_isominimal B hspec.2)).2.1 b.val hspec.1

theorem coreEmbed_strictMono (B : SoundHierarchy β) : StrictMono (coreEmbed B) := by
  intro b₁ b₂ hlt
  obtain ⟨U₁, hb₁, hU₁⟩ := b₁.property
  obtain ⟨U₂, hb₂, hU₂⟩ := b₂.property
  let V := U₁ ∪ U₂
  have hV : IsominimalInB B V := hU₁.union hU₂
  obtain ⟨φV, hφV_iso, _, hφV_least⟩ := exists_unique_coreMap_of_isominimal B hV
  have e₁ := coreEmbed_eq_of_isominimal B hV hφV_iso hφV_least (Finset.mem_union_left U₂ hb₁)
  have e₂ := coreEmbed_eq_of_isominimal B hV hφV_iso hφV_least (Finset.mem_union_right U₁ hb₂)
  change coreEmbed B ⟨b₁.val, V, Finset.mem_union_left U₂ hb₁, hV⟩ <
    coreEmbed B ⟨b₂.val, V, Finset.mem_union_right U₁ hb₂, hV⟩
  rw [e₁, e₂]
  exact hφV_iso.2.1 b₁.val (Finset.mem_union_left U₂ hb₁) b₂.val (Finset.mem_union_right U₁ hb₂) hlt

theorem coreEmbed_r₁_iff (B : SoundHierarchy β) (b₁ b₂ : {x : β // CorePointB B x}) :
    B.r₁ b₁.val b₂.val ↔ R1 (coreEmbed B b₁) (coreEmbed B b₂) := by
  obtain ⟨U₁, hb₁, hU₁⟩ := b₁.property
  obtain ⟨U₂, hb₂, hU₂⟩ := b₂.property
  let V := U₁ ∪ U₂
  have hV : IsominimalInB B V := hU₁.union hU₂
  obtain ⟨φV, hφV_iso, _, hφV_least⟩ := exists_unique_coreMap_of_isominimal B hV
  have e₁ := coreEmbed_eq_of_isominimal B hV hφV_iso hφV_least (Finset.mem_union_left U₂ hb₁)
  have e₂ := coreEmbed_eq_of_isominimal B hV hφV_iso hφV_least (Finset.mem_union_right U₁ hb₂)
  change B.r₁ b₁.val b₂.val ↔ R1 (coreEmbed B ⟨b₁.val, V, Finset.mem_union_left U₂ hb₁, hV⟩)
    (coreEmbed B ⟨b₂.val, V, Finset.mem_union_right U₁ hb₂, hV⟩)
  rw [e₁, e₂]
  exact (hφV_iso.2.2 b₁.val (Finset.mem_union_left U₂ hb₁) b₂.val (Finset.mem_union_right U₁ hb₂)).1

theorem coreEmbed_r₂_iff (B : SoundHierarchy β) (b₁ b₂ : {x : β // CorePointB B x}) :
    B.r₂ b₁.val b₂.val ↔ R2 (coreEmbed B b₁) (coreEmbed B b₂) := by
  obtain ⟨U₁, hb₁, hU₁⟩ := b₁.property
  obtain ⟨U₂, hb₂, hU₂⟩ := b₂.property
  let V := U₁ ∪ U₂
  have hV : IsominimalInB B V := hU₁.union hU₂
  obtain ⟨φV, hφV_iso, _, hφV_least⟩ := exists_unique_coreMap_of_isominimal B hV
  have e₁ := coreEmbed_eq_of_isominimal B hV hφV_iso hφV_least (Finset.mem_union_left U₂ hb₁)
  have e₂ := coreEmbed_eq_of_isominimal B hV hφV_iso hφV_least (Finset.mem_union_right U₁ hb₂)
  change B.r₂ b₁.val b₂.val ↔ R2 (coreEmbed B ⟨b₁.val, V, Finset.mem_union_left U₂ hb₁, hV⟩)
    (coreEmbed B ⟨b₂.val, V, Finset.mem_union_right U₁ hb₂, hV⟩)
  rw [e₁, e₂]
  exact (hφV_iso.2.2 b₁.val (Finset.mem_union_left U₂ hb₁) b₂.val (Finset.mem_union_right U₁ hb₂)).2

/-- For any `B`-covered finite pattern `P` with pointwise-least `B`-covering `hmin` and
pointwise-least `R₂`-copy `p₀`, `coreEmbed B (hmin x) = p₀ x`. -/
theorem coreEmbed_bLeast (B : SoundHierarchy β) {α : Type*} [LinearOrder α]
    {P : Str α} (hP : P.IsPattern) (hcov : BCovered B P)
    {p₀ : α → O} (hp₀_iso : Str.IsIso P (Str.ofOrdinals (P.U.image p₀)) p₀)
    (hp₀_least : ∀ ψ : α → O, P.CoveringR ψ → ∀ x ∈ P.U, p₀ x ≤ ψ x)
    {x : α} (hx : x ∈ P.U) :
    coreEmbed B ⟨bLeast B hP hcov x, P.U.image (bLeast B hP hcov),
      Finset.mem_image_of_mem _ hx, bLeast_isominimal B hP hcov⟩ = p₀ x := by
  let hmin := bLeast B hP hcov
  let U := P.U.image hmin
  have hU : IsominimalInB B U := bLeast_isominimal B hP hcov
  have eh := bLeast_isIso B hP hcov
  let φ : β → O := fun z =>
    if hz : z ∈ U then p₀ (Classical.choose (Finset.mem_image.mp hz)) else 0
  have hφ_hmin : ∀ y ∈ P.U, φ (hmin y) = p₀ y := by
    intro y hy
    have hz : hmin y ∈ U := Finset.mem_image_of_mem hmin hy
    have hspec := Classical.choose_spec (Finset.mem_image.mp hz)
    have heq : Classical.choose (Finset.mem_image.mp hz) = y := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (eh.2.1 _ hspec.1 y hy hlt).ne hspec.2
      · exact (eh.2.1 y hy _ hspec.1 hlt).ne hspec.2.symm
    simp only [φ, dif_pos hz, heq]
  have hφ_iso : Str.IsIso (ofHierarchy B U) (Str.ofOrdinals (U.image φ)) φ := by
    refine ⟨rfl, ?_, ?_⟩
    · intro u hu v hv huv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
      rw [hφ_hmin a ha, hφ_hmin c hc]
      have hac : a < c := by
        by_contra hnot
        rcases (not_lt.mp hnot).lt_or_eq with hgt | rfl
        · exact not_lt_of_gt (eh.2.1 c hc a ha hgt) huv
        · exact lt_irrefl _ huv
      exact hp₀_iso.2.1 a ha c hc hac
    · intro u hu v hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
      rw [hφ_hmin a ha, hφ_hmin c hc]
      have h1 := eh.2.2 a ha c hc
      have h2 := hp₀_iso.2.2 a ha c hc
      exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  have hφ_least : ∀ ψ : β → O, (ofHierarchy B U).CoveringR ψ → ∀ z ∈ U, φ z ≤ ψ z := by
    intro ψ hψ z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    rw [hφ_hmin y hy]
    have hψP : P.CoveringR (ψ ∘ hmin) :=
      ⟨fun a ha c hc hac => hψ.1 _ (Finset.mem_image_of_mem hmin ha)
          _ (Finset.mem_image_of_mem hmin hc) (eh.2.1 a ha c hc hac),
        fun a ha c hc hac => hψ.2.1 _ (Finset.mem_image_of_mem hmin ha)
          _ (Finset.mem_image_of_mem hmin hc) ((eh.2.2 a ha c hc).1.mp hac),
        fun a ha c hc hac => hψ.2.2 _ (Finset.mem_image_of_mem hmin ha)
          _ (Finset.mem_image_of_mem hmin hc) ((eh.2.2 a ha c hc).2.mp hac)⟩
    exact hp₀_least (ψ ∘ hmin) hψP y hy
  rw [coreEmbed_eq_of_isominimal B hU hφ_iso hφ_least (Finset.mem_image_of_mem hmin hx), hφ_hmin x hx]

/-- The image of `coreEmbed B` is downward closed in `Ordinal.{0}`. -/
theorem coreEmbed_downward_closed (B : SoundHierarchy β)
    {b : {x : β // CorePointB B x}} {α : O} (hα : α ≤ coreEmbed B b) :
    ∃ c : {x : β // CorePointB B x}, coreEmbed B c = α := by
  rcases hα.lt_or_eq with hlt | rfl
  · obtain ⟨U, hbU, hU⟩ := b.property
    haveI : Nonempty β := ⟨b.val⟩
    let F := finiteRationalRelabeling U
    let Rstr := (ofHierarchy B U).map F.toFun
    have eR : Str.IsIso (ofHierarchy B U) Rstr F.toFun := F.isIso (Finset.Subset.refl U)
    have eRback : Str.IsIso Rstr (ofHierarchy B U) F.invFun := F.inverse_isIso (Finset.Subset.refl U)
    let Renc := Finite.RationalPresentation.encode Rstr
    have eEnc : Str.IsIso Rstr Renc.toStr id := Finite.RationalPresentation.presentation_iso Rstr
    let Rseed : CoreSeed := ⟨Renc, eEnc.isPattern (eR.isPattern (ofHierarchy_isPattern B U))⟩
    let A := coreRealization Rseed
    have hU_eq : Rstr.U = Renc.U :=
      eEnc.universe_eq_of_id.trans (Finite.RationalPresentation.toStr_U Renc)
    -- coreEmbed B b = A.label (F.toFun b) < A.bound
    have hAF_iso : Str.IsIso (ofHierarchy B U) (Str.ofOrdinals (U.image (A.label ∘ F.toFun))) (A.label ∘ F.toFun) := by
      refine ⟨rfl, ?_, ?_⟩
      · intro x hx y hy hxy
        have hxR : F.toFun x ∈ Renc.U := hU_eq ▸ eR.mem hx
        have hyR : F.toFun y ∈ Renc.U := hU_eq ▸ eR.mem hy
        exact A.seed_isIso.2.1 _ hxR _ hyR (eR.2.1 x hx y hy hxy)
      · intro x hx y hy
        have hxR : F.toFun x ∈ Renc.U := hU_eq ▸ eR.mem hx
        have hyR : F.toFun y ∈ Renc.U := hU_eq ▸ eR.mem hy
        have h1 := eR.2.2 x hx y hy
        have h2 := eEnc.2.2 _ (eR.mem hx) _ (eR.mem hy)
        have h3 := A.seed_isIso.2.2 _ hxR _ hyR
        exact ⟨h1.1.trans (h2.1.trans h3.1), h1.2.trans (h2.2.trans h3.2)⟩
    have hAF_least : ∀ ψ : β → O, (ofHierarchy B U).CoveringR ψ → ∀ z ∈ U, (A.label ∘ F.toFun) z ≤ ψ z := by
      intro ψ hψ z hz
      have hzR : F.toFun z ∈ Renc.U := hU_eq ▸ eR.mem hz
      have hψR : Renc.toStr.CoveringR (ψ ∘ F.invFun) := by
        have hUeq := eEnc.universe_eq_of_id
        refine ⟨fun x hx y hy hxy => hψ.1 _ (eRback.mem (hUeq ▸ hx)) _ (eRback.mem (hUeq ▸ hy))
            (eRback.2.1 _ (hUeq ▸ hx) _ (hUeq ▸ hy) hxy),
          fun x hx y hy hxy => hψ.2.1 _ (eRback.mem (hUeq ▸ hx)) _ (eRback.mem (hUeq ▸ hy))
            ((eRback.2.2 _ (hUeq ▸ hx) _ (hUeq ▸ hy)).1.mp ((eEnc.2.2 _ (hUeq ▸ hx) _ (hUeq ▸ hy)).1.mpr hxy)),
          fun x hx y hy hxy => hψ.2.2 _ (eRback.mem (hUeq ▸ hx)) _ (eRback.mem (hUeq ▸ hy))
            ((eRback.2.2 _ (hUeq ▸ hx) _ (hUeq ▸ hy)).2.mp ((eEnc.2.2 _ (hUeq ▸ hx) _ (hUeq ▸ hy)).2.mpr hxy))⟩
      have := A.seed_minimal hψR hzR
      simpa only [Function.comp_apply, F.left_inv z hz] using this
    have hb_eq : coreEmbed B b = A.label (F.toFun b.val) :=
      coreEmbed_eq_of_isominimal B hU hAF_iso hAF_least hbU
    have hα_lt : α < A.bound := by
      rw [hb_eq] at hlt
      exact hlt.trans (A.seed_label_lt_bound (hU_eq ▸ eR.mem hbU))
    -- α = A.label q for some q in stage n
    let y : A.sequence.Limit := A.ordinal.orderIso.symm ⟨α, hα_lt⟩
    obtain ⟨n, hqn⟩ := y.property
    have hq_label : A.label y.val = α := by
      change A.ordinal.label y.val = α
      rw [A.ordinal.label_eq y]
      exact congrArg Subtype.val (A.ordinal.orderIso.apply_symm_apply ⟨α, hα_lt⟩)
    -- Stage n is B-covered by extending F.invFun from stage 0
    have hFinv_Rstr : BCovering B Rstr F.invFun :=
      ⟨eRback.2.1, fun x hx y hy hxy => (eRback.2.2 x hx y hy).1.mp hxy,
        fun x hx y hy hxy => (eRback.2.2 x hx y hy).2.mp hxy⟩
    have hFinv_stage0 : BCovering B (A.sequence.stage 0) F.invFun := by
      rw [A.seed]
      exact (bCovering_iff_of_iso_id B eEnc F.invFun).mp hFinv_Rstr
    obtain ⟨k, kcov, _⟩ := GeneratingSequence_bCovering_extend_stage B A.sequence n hFinv_stage0
    have hcov_n : BCovered B (A.sequence.stage n) := ⟨k, kcov⟩
    have hpat_n : (A.sequence.stage n).IsPattern := A.sequence.pattern n
    let c : {x : β // CorePointB B x} :=
      ⟨bLeast B hpat_n hcov_n y.val, (A.sequence.stage n).U.image (bLeast B hpat_n hcov_n),
        Finset.mem_image_of_mem _ hqn, bLeast_isominimal B hpat_n hcov_n⟩
    refine ⟨c, ?_⟩
    have := coreEmbed_bLeast B hpat_n hcov_n (A.ordinal.stage_isIso n)
      (fun ψ hψ x hx => A.ordinal.label_le_covering n hψ hx) hqn
    exact this.trans hq_label
  · exact ⟨b, rfl⟩

/-- The core ordinal height `coreHeight B ≤ coreBound` of a sound ambient hierarchy `B`. -/
def coreHeight (B : SoundHierarchy β) : O :=
  sSup {α : O | ∃ b : {x : β // CorePointB B x}, α = Order.succ (coreEmbed B b)}

private theorem coreHeight_bddAbove (B : SoundHierarchy β) :
    BddAbove {α : O | ∃ b : {x : β // CorePointB B x}, α = Order.succ (coreEmbed B b)} := by
  refine ⟨coreBound, ?_⟩
  rintro α ⟨b, rfl⟩
  exact Order.succ_le_of_lt (coreEmbed_lt_coreBound B b)

theorem coreHeight_le_coreBound (B : SoundHierarchy β) : coreHeight B ≤ coreBound := by
  by_cases hne : {α : O | ∃ b : {x : β // CorePointB B x}, α = Order.succ (coreEmbed B b)}.Nonempty
  · exact csSup_le hne fun α ⟨b, hb⟩ => hb ▸ Order.succ_le_of_lt (coreEmbed_lt_coreBound B b)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    unfold coreHeight
    rw [hne, csSup_empty]
    exact bot_le

theorem coreEmbed_lt_coreHeight (B : SoundHierarchy β) (b : {x : β // CorePointB B x}) :
    coreEmbed B b < coreHeight B :=
  (Order.lt_succ (coreEmbed B b)).trans_le
    (le_csSup (coreHeight_bddAbove B) ⟨b, rfl⟩)

theorem exists_coreEmbed_of_lt_coreHeight (B : SoundHierarchy β) {α : O}
    (hα : α < coreHeight B) : ∃ b : {x : β // CorePointB B x}, coreEmbed B b = α := by
  have hne : {γ : O | ∃ b : {x : β // CorePointB B x}, γ = Order.succ (coreEmbed B b)}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    unfold coreHeight at hα
    rw [h, csSup_empty] at hα
    exact not_lt_of_ge (bot_le : (0 : O) ≤ α) hα
  obtain ⟨γ, ⟨b, rfl⟩, hαγ⟩ := exists_lt_of_lt_csSup hne hα
  exact coreEmbed_downward_closed B (Order.lt_succ_iff.mp hαγ)

/-- **Carlson (2011) Categoricity Theorem for Pure Order-2 Patterns**:
For ANY well-ordered one-way sound pure order-2 ambient hierarchy `(β; <, B₁, B₂)`,
its isominimal core `(Core(B); <, B₁, B₂)` is `(≤, ≤₁, ≤₂)`-isomorphic to an initial
segment `(Iio γ; <, R₁, R₂)` of Carlson's `Core(R₂)` with `γ = coreHeight B ≤ coreBound`. -/
theorem categoricity_orderTwo (B : SoundHierarchy β) :
    ∃ (e : {x : β // CorePointB B x} ≃o Set.Iio (coreHeight B)),
      coreHeight B ≤ coreBound ∧
      (∀ x y, B.r₁ x.val y.val ↔ R1 (e x).val (e y).val) ∧
      (∀ x y, B.r₂ x.val y.val ↔ R2 (e x).val (e y).val) := by
  let f : {x : β // CorePointB B x} → Set.Iio (coreHeight B) :=
    fun x => ⟨coreEmbed B x, coreEmbed_lt_coreHeight B x⟩
  have hf_strict : StrictMono f := fun x y h => coreEmbed_strictMono B h
  have hf_surj : Function.Surjective f := by
    intro ⟨α, hα⟩
    obtain ⟨b, rfl⟩ := exists_coreEmbed_of_lt_coreHeight B hα
    exact ⟨b, rfl⟩
  let e : {x : β // CorePointB B x} ≃o Set.Iio (coreHeight B) :=
    { toEquiv := Equiv.ofBijective f ⟨hf_strict.injective, hf_surj⟩
      map_rel_iff' := hf_strict.le_iff_le }
  refine ⟨e, coreHeight_le_coreBound B, ?_, ?_⟩
  · intro x y
    exact coreEmbed_r₁_iff B x y
  · intro x y
    exact coreEmbed_r₂_iff B x y

/-- **Full Core Categoricity**: if every `CoreSeed` is `B`-covered, then `coreHeight B = coreBound`
and `(Core(B); <, B₁, B₂)` is isomorphic to the FULL `Core(R₂) = (Iio coreBound; <, R₁, R₂)`. -/
theorem categoricity_full_of_all_covered (B : SoundHierarchy β)
    (hall : ∀ P : CoreSeed, BCovered B P.1.toStr) :
    coreHeight B = coreBound ∧
    ∃ (e : {x : β // CorePointB B x} ≃o Set.Iio coreBound),
      (∀ x y, B.r₁ x.val y.val ↔ R1 (e x).val (e y).val) ∧
      (∀ x y, B.r₂ x.val y.val ↔ R2 (e x).val (e y).val) := by
  have hge : coreBound ≤ coreHeight B := by
    refine Ordinal.iSup_le fun P => ?_
    by_contra hnot
    have hlt : coreHeight B < (coreRealization P).bound := not_le.mp hnot
    let A := coreRealization P
    let y : A.sequence.Limit := A.ordinal.orderIso.symm ⟨coreHeight B, hlt⟩
    obtain ⟨n, hqn⟩ := y.property
    have hq_label : A.label y.val = coreHeight B := by
      change A.ordinal.label y.val = coreHeight B
      rw [A.ordinal.label_eq y]
      exact congrArg Subtype.val (A.ordinal.orderIso.apply_symm_apply ⟨coreHeight B, hlt⟩)
    obtain ⟨h0, hh0⟩ := hall P
    have hh0' : BCovering B (A.sequence.stage 0) h0 := by rw [A.seed]; exact hh0
    obtain ⟨kn, kncov, _⟩ := GeneratingSequence_bCovering_extend_stage B A.sequence n hh0'
    have hcov_n : BCovered B (A.sequence.stage n) := ⟨kn, kncov⟩
    have hpat_n : (A.sequence.stage n).IsPattern := A.sequence.pattern n
    let c : {x : β // CorePointB B x} :=
      ⟨bLeast B hpat_n hcov_n y.val, (A.sequence.stage n).U.image (bLeast B hpat_n hcov_n),
        Finset.mem_image_of_mem _ hqn, bLeast_isominimal B hpat_n hcov_n⟩
    have hc_eq : coreEmbed B c = coreHeight B :=
      (coreEmbed_bLeast B hpat_n hcov_n (A.ordinal.stage_isIso n)
        (fun ψ hψ x hx => A.ordinal.label_le_covering n hψ hx) hqn).trans hq_label
    exact (coreEmbed_lt_coreHeight B c).ne hc_eq
  have heq : coreHeight B = coreBound := le_antisymm (coreHeight_le_coreBound B) hge
  obtain ⟨e, _, hr₁, hr₂⟩ := categoricity_orderTwo B
  refine ⟨heq, e.trans (OrderIso.setCongr _ _ (by rw [heq])), ?_, ?_⟩
  · intro x y; exact hr₁ x y
  · intro x y; exact hr₂ x y

/-- The pointwise-least maximum in `B` of a `B`-covered order-2 pattern code `c : ℕ`. -/
def bValue (B : SoundHierarchy β) (c : ℕ)
    (hc : pattern 2 c) (hcov : BCovered B (RnCarlson313.seed c).toStr) : β :=
  bLeast B (RnCarlson313.pattern_iff.mp hc).2 hcov
    (RnCarlson313.slot (c := c) ⟨size c - 1, by have := hc.1; omega⟩)

/-- **Order-of-Values Invariance** across arbitrary sound ambient hierarchies `B`:
For any two pure order-2 pattern codes `c, d : ℕ` that are `B`-covered, the ordering
of their pointwise-least maxima in `B` agrees identically with Carlson's ordinal value
`RnCarlson313.value`. -/
theorem bValue_le_iff_carlson_value_le (B : SoundHierarchy β)
    (c d : ℕ) (hc : pattern 2 c) (hd : pattern 2 d)
    (hcovc : BCovered B (RnCarlson313.seed c).toStr)
    (hcovd : BCovered B (RnCarlson313.seed d).toStr) :
    bValue B c hc hcovc ≤ bValue B d hd hcovd ↔
      RnCarlson313.value c ≤ RnCarlson313.value d := by
  have hPc := (RnCarlson313.pattern_iff.mp hc).2
  have hPd := (RnCarlson313.pattern_iff.mp hd).2
  let tc : Fin (size c) := ⟨size c - 1, by have := hc.1; omega⟩
  let td : Fin (size d) := ⟨size d - 1, by have := hd.1; omega⟩
  have hmem_c : RnCarlson313.slot tc ∈ (RnCarlson313.seed c).toStr.U := RnCarlson313.inside tc
  have hmem_d : RnCarlson313.slot td ∈ (RnCarlson313.seed d).toStr.U := RnCarlson313.inside td
  let bc : {x : β // CorePointB B x} :=
    ⟨bValue B c hc hcovc, (RnCarlson313.seed c).toStr.U.image (bLeast B hPc hcovc),
      Finset.mem_image_of_mem _ hmem_c, bLeast_isominimal B hPc hcovc⟩
  let bd : {x : β // CorePointB B x} :=
    ⟨bValue B d hd hcovd, (RnCarlson313.seed d).toStr.U.image (bLeast B hPd hcovd),
      Finset.mem_image_of_mem _ hmem_d, bLeast_isominimal B hPd hcovd⟩
  have hec : coreEmbed B bc = RnCarlson313.value c := by
    let seedC : CoreSeed := ⟨RnCarlson313.seed c, hPc⟩
    have h1 := coreEmbed_bLeast B hPc hcovc
      (coreRealization seedC).seed_isIso
      (fun ψ hψ x hx => (coreRealization seedC).seed_minimal hψ hx)
      hmem_c
    -- (coreRealization seedC).label (slot tc) = RnCarlson313.value c
    have h2 : (coreRealization seedC).label (RnCarlson313.slot tc) = RnCarlson313.value c := by
      let p : PointedPattern := ⟨seedC, RnCarlson313.slot tc, hmem_c⟩
      change p.iota = ComputablePointedPresentation.label (RnCarlson313.topCode c)
      rw [ComputablePointedPresentation.label, ← ComputablePointedPresentation.point_encodePoint p]
      rfl
    exact h1.trans h2
  have hed : coreEmbed B bd = RnCarlson313.value d := by
    let seedD : CoreSeed := ⟨RnCarlson313.seed d, hPd⟩
    have h1 := coreEmbed_bLeast B hPd hcovd
      (coreRealization seedD).seed_isIso
      (fun ψ hψ x hx => (coreRealization seedD).seed_minimal hψ hx)
      hmem_d
    have h2 : (coreRealization seedD).label (RnCarlson313.slot td) = RnCarlson313.value d := by
      let p : PointedPattern := ⟨seedD, RnCarlson313.slot td, hmem_d⟩
      change p.iota = ComputablePointedPresentation.label (RnCarlson313.topCode d)
      rw [ComputablePointedPresentation.label, ← ComputablePointedPresentation.point_encodePoint p]
      rfl
    exact h1.trans h2
  rw [← hec, ← hed]
  exact ((coreEmbed_strictMono B).le_iff_le (a := bc) (b := bd)).symm

/-- **Computable Order-of-Values Invariance**: across every sound ambient hierarchy `B`,
the order of `B`-values agrees with the total computable test `RnCarlson313.test`. -/
theorem bValue_le_iff_test (B : SoundHierarchy β)
    (c d : ℕ) (hc : pattern 2 c) (hd : pattern 2 d)
    (hcovc : BCovered B (RnCarlson313.seed c).toStr)
    (hcovd : BCovered B (RnCarlson313.seed d).toStr) :
    bValue B c hc hcovc ≤ bValue B d hd hcovd ↔ RnCarlson313.test (c, d) = true :=
  (bValue_le_iff_carlson_value_le B c d hc hd hcovc hcovd).trans
    (RnCarlson313.test_correct c d).symm

end Categoricity

/-! ## Section 5: Instantiations, Pure `R_n` Presentations, Order-1 Categoricity (Carlson 2001 Thm 9.1), and `R1Calculator` Checks -/

section Instantiations

open Ordinal
open scoped Ordinal

/-- Restricting any `SoundHierarchy β` to an initial segment `Set.Iio lam` yields a
`SoundHierarchy (Set.Iio lam)`. -/
def SoundHierarchy.restrictIio {β : Type u} [LinearOrder β]
    (B : SoundHierarchy β) (lam : β) : SoundHierarchy (Set.Iio lam) where
  wf := InvImage.wf Subtype.val B.wf
  r₁ x y := B.r₁ x.1 y.1
  r₂ x y := B.r₂ x.1 y.1
  refl₁ x := B.refl₁ x.1
  trans₁ h1 h2 := B.trans₁ h1 h2
  le₁ h := B.le₁ h
  convex₁ h1 h2 h3 := B.convex₁ h1 h2 h3
  refl₂ x := B.refl₂ x.1
  trans₂ h1 h2 := B.trans₂ h1 h2
  sub₂ h := B.sub₂ h
  respect₂ h1 h2 h3 := B.respect₂ h1 h2 h3
  first {a b} hab := by
    intro F hF
    let F' : Finset β := F.image Subtype.val
    have hF' : ∀ x ∈ F', x < b.1 := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact hF y hy
    obtain ⟨f, hlt, hfix, hord, hr1, hr2⟩ := B.first hab F' hF'
    refine ⟨fun x => if h : f x.1 < lam then ⟨f x.1, h⟩ else a, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hfx : f x.1 < a.1 := hlt x.1 (Finset.mem_image_of_mem _ hx)
      have hfl : f x.1 < lam := hfx.trans a.2
      simp only [dif_pos hfl]
      exact hfx
    · intro x hx hxa
      have hfx : f x.1 = x.1 := hfix x.1 (Finset.mem_image_of_mem _ hx) hxa
      apply Subtype.ext
      change (if h : f x.1 < lam then ⟨f x.1, h⟩ else a).1 = x.1
      rw [dif_pos (hfx.symm ▸ x.2)]
      exact hfx
    · intro x hx y hy hxy
      have hfx : f x.1 < lam := (hlt x.1 (Finset.mem_image_of_mem _ hx)).trans a.2
      have hfy : f y.1 < lam := (hlt y.1 (Finset.mem_image_of_mem _ hy)).trans a.2
      simp only [dif_pos hfx, dif_pos hfy]
      exact hord x.1 (Finset.mem_image_of_mem _ hx) y.1 (Finset.mem_image_of_mem _ hy) hxy
    · intro x hx y hy hxy
      have hfx : f x.1 < lam := (hlt x.1 (Finset.mem_image_of_mem _ hx)).trans a.2
      have hfy : f y.1 < lam := (hlt y.1 (Finset.mem_image_of_mem _ hy)).trans a.2
      simp only [dif_pos hfx, dif_pos hfy]
      exact hr1 x.1 (Finset.mem_image_of_mem _ hx) y.1 (Finset.mem_image_of_mem _ hy) hxy
    · intro x hx y hy hxy
      have hfx : f x.1 < lam := (hlt x.1 (Finset.mem_image_of_mem _ hx)).trans a.2
      have hfy : f y.1 < lam := (hlt y.1 (Finset.mem_image_of_mem _ hy)).trans a.2
      simp only [dif_pos hfx, dif_pos hfy]
      exact hr2 x.1 (Finset.mem_image_of_mem _ hx) y.1 (Finset.mem_image_of_mem _ hy) hxy
  second {a b} hab := by
    have hsec := B.second hab
    refine ⟨hsec.1, ?_, ?_⟩
    · -- LinkedCondition
      intro F hF
      let F' : Finset β := F.image Subtype.val
      have hF' : ∀ x ∈ F', x < b.1 := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact hF y hy
      obtain ⟨f, ⟨hlt, hfix, hord, hr1, hr2⟩, hlink⟩ := hsec.2.1 F' hF'
      refine ⟨fun x => if h : f x.1 < lam then ⟨f x.1, h⟩ else a, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro x hx
        have hfx : f x.1 < a.1 := hlt x.1 (Finset.mem_image_of_mem _ hx)
        simp only [dif_pos (hfx.trans a.2)]
        exact hfx
      · intro x hx hxa
        have hfx : f x.1 = x.1 := hfix x.1 (Finset.mem_image_of_mem _ hx) hxa
        apply Subtype.ext
        change (if h : f x.1 < lam then ⟨f x.1, h⟩ else a).1 = x.1
        rw [dif_pos (hfx.symm ▸ x.2)]
        exact hfx
      · intro x hx y hy hxy
        have hfx : f x.1 < lam := (hlt x.1 (Finset.mem_image_of_mem _ hx)).trans a.2
        have hfy : f y.1 < lam := (hlt y.1 (Finset.mem_image_of_mem _ hy)).trans a.2
        simp only [dif_pos hfx, dif_pos hfy]
        exact hord x.1 (Finset.mem_image_of_mem _ hx) y.1 (Finset.mem_image_of_mem _ hy) hxy
      · intro x hx y hy hxy
        have hfx : f x.1 < lam := (hlt x.1 (Finset.mem_image_of_mem _ hx)).trans a.2
        have hfy : f y.1 < lam := (hlt y.1 (Finset.mem_image_of_mem _ hy)).trans a.2
        simp only [dif_pos hfx, dif_pos hfy]
        exact hr1 x.1 (Finset.mem_image_of_mem _ hx) y.1 (Finset.mem_image_of_mem _ hy) hxy
      · intro x hx y hy hxy
        have hfx : f x.1 < lam := (hlt x.1 (Finset.mem_image_of_mem _ hx)).trans a.2
        have hfy : f y.1 < lam := (hlt y.1 (Finset.mem_image_of_mem _ hy)).trans a.2
        simp only [dif_pos hfx, dif_pos hfy]
        exact hr2 x.1 (Finset.mem_image_of_mem _ hx) y.1 (Finset.mem_image_of_mem _ hy) hxy
      · intro x hx hrx
        have hfx : f x.1 < lam := (hlt x.1 (Finset.mem_image_of_mem _ hx)).trans a.2
        simp only [dif_pos hfx]
        exact hlink x.1 (Finset.mem_image_of_mem _ hx) hrx
    · -- CofinalCondition
      intro X hX n P Q hcof ξ hξ
      let X' : Finset β := X.image Subtype.val
      have hX' : ∀ x ∈ X', x < a.1 := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact hX y hy
      have hemb_eq : ∀ {S : Finset (Set.Iio lam)} {S' : Finset β}
          (hS : S.image Subtype.val = S') (hcard : S.card = n) (hcard' : S'.card = n),
          ∀ k : Fin n, (S'.orderEmbOfFin hcard' k) = (S.orderEmbOfFin hcard k).1 := by
        intro S S' hS hcard hcard'
        let e1 : Fin n ↪o β := S'.orderEmbOfFin hcard'
        let e2 : Fin n ↪o β :=
          (S.orderEmbOfFin hcard).trans ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
        have hmem1 (k : Fin n) : e1 k ∈ S' := S'.orderEmbOfFin_mem hcard' k
        have hmem2 (k : Fin n) : e2 k ∈ S' := by
          rw [← hS]; exact Finset.mem_image_of_mem _ (S.orderEmbOfFin_mem hcard k)
        have hsurj1 : ∀ z ∈ S', ∃ k : Fin n, e1 k = z := by
          intro z hz
          have : z ∈ Set.range e1 := by rw [Finset.range_orderEmbOfFin]; exact hz
          exact this
        have hsurj2 : ∀ z ∈ S', ∃ k : Fin n, e2 k = z := by
          intro z hz
          rw [← hS] at hz
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
          have : w ∈ Set.range (S.orderEmbOfFin hcard) := by
            rw [Finset.range_orderEmbOfFin]; exact hw
          obtain ⟨k, rfl⟩ := this
          exact ⟨k, rfl⟩
        intro k
        change e1 k = e2 k
        induction hk : k.val using Nat.strong_induction_on generalizing k with
        | h m ih =>
          apply le_antisymm
          · obtain ⟨j, hj⟩ := hsurj1 (e2 k) (hmem2 k)
            rw [← hj]
            apply e1.monotone
            by_contra hlt
            have hjk : j < k := not_le.mp hlt
            have heq := ih j.val (hk ▸ hjk) j rfl
            rw [heq] at hj
            exact hjk.ne (e2.injective hj)
          · obtain ⟨j, hj⟩ := hsurj2 (e1 k) (hmem1 k)
            rw [← hj]
            apply e2.monotone
            by_contra hlt
            have hjk : j < k := not_le.mp hlt
            have heq := ih j.val (hk ▸ hjk) j rfl
            rw [← heq] at hj
            exact hjk.ne (e1.injective hj)
      have hcof' : CofinalCopies B.r₁ B.r₂ X' P Q a.1 := by
        intro ξ' hξ'
        have hξ'_lam : ξ' < lam := hξ'.trans a.2
        obtain ⟨Y, hY, hcard, hrel⟩ := hcof ⟨ξ', hξ'_lam⟩ hξ'
        let Y' : Finset β := Y.image Subtype.val
        have hXY : (X ∪ Y).image Subtype.val = X' ∪ Y' := Finset.image_union _ _
        have hcard' : (X' ∪ Y').card = n := by
          rw [← hXY, Finset.card_image_of_injective _ Subtype.val_injective]
          exact hcard
        refine ⟨Y', ?_, hcard', ?_⟩
        · intro y hy
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
          exact hY z hz
        · intro i j
          rw [hemb_eq hXY hcard hcard' i, hemb_eq hXY hcard hcard' j]
          exact hrel i j
      obtain ⟨Y', hY', hcard', hrel'⟩ := hsec.2.2 X' hX' n P Q hcof' ξ.1 hξ
      let Y : Finset (Set.Iio lam) :=
        Y'.attach.image fun y => ⟨y.1, (hY' y.1 y.2).2.trans b.2⟩
      have hY_img : Y.image Subtype.val = Y' := by
        ext z
        simp only [Y, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨a', ha', ⟨w, hw, h1⟩, rfl⟩
          have hw' : w = a' := congrArg Subtype.val h1
          exact hw' ▸ hw
        · intro hz
          exact ⟨z, (hY' z hz).2.trans b.2, ⟨z, hz, rfl⟩, rfl⟩
      have hXY : (X ∪ Y).image Subtype.val = X' ∪ Y' := by
        rw [Finset.image_union, hY_img]
      have hcard : (X ∪ Y).card = n := by
        rw [← Finset.card_image_of_injective (X ∪ Y) Subtype.val_injective, hXY]
        exact hcard'
      refine ⟨Y, ?_, hcard, ?_⟩
      · intro y hy
        have hy' : y.1 ∈ Y' := by
          rw [← hY_img]; exact Finset.mem_image_of_mem _ hy
        exact hY' y.1 hy'
      · intro i j
        change (P i j → B.r₁ ((X ∪ Y).orderEmbOfFin hcard i).1 ((X ∪ Y).orderEmbOfFin hcard j).1) ∧
          (Q i j → B.r₂ ((X ∪ Y).orderEmbOfFin hcard i).1 ((X ∪ Y).orderEmbOfFin hcard j).1)
        rw [← hemb_eq hXY hcard hcard' i, ← hemb_eq hXY hcard hcard' j]
        exact hrel' i j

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

/-- Every `CoreSeed` is covered in `carlsonHierarchy`, so `coreHeight carlsonHierarchy = coreBound`. -/
theorem carlsonHierarchy_coreHeight : coreHeight carlsonHierarchy = coreBound := by
  have hall : ∀ P : CoreSeed, BCovered carlsonHierarchy P.1.toStr := by
    intro P
    refine ⟨(coreRealization P).label, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      exact (coreRealization P).seed_isIso.2.1 x hx y hy hxy
    · intro x hx y hy hxy
      exact ((coreRealization P).seed_isIso.2.2 x hx y hy).1.mp hxy
    · intro x hx y hy hxy
      exact ((coreRealization P).seed_isIso.2.2 x hx y hy).2.mp hxy
  exact (categoricity_full_of_all_covered carlsonHierarchy hall).1

private lemma presents_row_trans {R : Rows} {A : ℕ → Prop} {b : Bool} (hR : presents A b R)
    {k : ℕ} (hk : 0 < k) (hAk : A k) {x y z : O} (hxy : R k x y) (hyz : R k y z) :
    R k x z := by
  rw [hR.2 k hk hAk] at hxy hyz ⊢
  refine ⟨hxy.1.trans hyz.1, fun blocks hlen n p hs v hv => ?_⟩
  have hv' : ∀ i < n, v i < y := fun i hi => (hv i hi).trans_le hxy.1
  exact (hxy.2 blocks hlen n p hs v hv).trans (hyz.2 blocks hlen n p hs v hv')

/-- Every pure order-2 presentation `presents (· ≤ 2) false R` induces a `SoundHierarchy O`. -/
noncomputable def signedHierarchy_of_presentsTwo {R : Rows} (hp : presents (· ≤ 2) false R) :
    SoundHierarchy O where
  wf := Ordinal.lt_wf
  r₁ := R 1
  r₂ := R 2
  refl₁ := Proofs.N61.row_reflexive hp (by decide) (by decide)
  trans₁ h1 h2 := presents_row_trans hp (by decide) (by decide) h1 h2
  le₁ h := ((hp.2 1 (by decide) (by decide) _ _).mp h).1
  convex₁ h1 h2 h3 := Proofs.N61.rowOne_between hp (by decide) h1 h2 h3
  refl₂ := Proofs.N61.row_reflexive hp (by decide) (by decide)
  trans₂ h1 h2 := presents_row_trans hp (by decide) (by decide) h1 h2
  sub₂ h := Proofs.N61.presented_row_down hp (by decide) (by decide) (by decide) h
  respect₂ h1 h2 h3 :=
    RnAllRowCore313.rowTwo_between_of_rowOne hp (by decide) (by decide) h3 h2
      (((hp.2 1 (by decide) (by decide) _ _).mp h1).1)
      (((hp.2 1 (by decide) (by decide) _ _).mp h2).1)
  first {a b} h := ((RnSignedCovering313.forward hp a b).1 h).2
  second {a b} h := (RnSignedCovering313.forward hp a b).2 h

/-- Every pure order-2 presentation covers every `CoreSeed` and has full `Core(R₂)` categoricity. -/
theorem signedHierarchy_of_presentsTwo_full {R : Rows} (hp : presents (· ≤ 2) false R) :
    ∃ e : Subtype (CorePointB (signedHierarchy_of_presentsTwo hp)) ≃o Set.Iio coreBound,
      ∀ x y, (R 1 x.1 y.1 ↔ R1 (e x).1 (e y).1) ∧ (R 2 x.1 y.1 ↔ R2 (e x).1 (e y).1) := by
  have hagr := RnAllRowCore313.all_row_coreAgreement hp (by decide) (by decide)
  have hall : ∀ P : CoreSeed, BCovered (signedHierarchy_of_presentsTwo hp) P.1.toStr := by
    intro P
    obtain ⟨h, eh, hcore, _⟩ := exists_minimal_copy_in_core P.1.toStr P.2
    refine ⟨h, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      exact eh.2.1 x hx y hy hxy
    · intro x hx y hy hxy
      exact (hagr 1 (by decide) _ _ (hcore x hx) (hcore y hy)).mpr
        ((eh.2.2 x hx y hy).1.mp hxy)
    · intro x hx y hy hxy
      exact (hagr 2 (by decide) _ _ (hcore x hx) (hcore y hy)).mpr
        ((eh.2.2 x hx y hy).2.mp hxy)
  obtain ⟨_, e, he1, he2⟩ :=
    categoricity_full_of_all_covered (signedHierarchy_of_presentsTwo hp) hall
  exact ⟨e, fun x y => ⟨he1 x y, he2 x y⟩⟩

/-- For ANY pure presentation `presents A false R` with `A 1` and `A 2` (including `R₂`, `R₃`,
`R_n` for `n ≥ 2`, and `R_∞`), its restriction `(Iio coreBound; <, R 1, R 2)` is a
`SoundHierarchy (Set.Iio coreBound)` with full `Core(R₂)` categoricity. -/
noncomputable def allRowHierarchy_on_core {R : Rows} {A : ℕ → Prop}
    (hR : presents A false R) (h1 : A 1) (h2 : A 2) : SoundHierarchy (Set.Iio coreBound) :=
  let hagr := RnAllRowCore313.all_row_coreAgreement hR h1 h2
  let B0 := carlsonHierarchy.restrictIio coreBound
  have heq1 : (fun x y : Set.Iio coreBound => R 1 x.1 y.1) = B0.r₁ := by
    funext x y; exact propext (hagr 1 (by decide) x.1 y.1 x.2 y.2)
  have heq2 : (fun x y : Set.Iio coreBound => R 2 x.1 y.1) = B0.r₂ := by
    funext x y; exact propext (hagr 2 (by decide) x.1 y.1 x.2 y.2)
  { wf := B0.wf
    r₁ := fun x y => R 1 x.1 y.1
    r₂ := fun x y => R 2 x.1 y.1
    refl₁ := fun x => (hagr 1 (by decide) x.1 x.1 x.2 x.2).mpr (B0.refl₁ x)
    trans₁ := fun {a b c} h1' h2' =>
      (hagr 1 (by decide) a.1 c.1 a.2 c.2).mpr
        (B0.trans₁ ((hagr 1 (by decide) a.1 b.1 a.2 b.2).mp h1')
                   ((hagr 1 (by decide) b.1 c.1 b.2 c.2).mp h2'))
    le₁ := fun {a b} h => B0.le₁ ((hagr 1 (by decide) a.1 b.1 a.2 b.2).mp h)
    convex₁ := fun {a b c} h1' h2' h3' =>
      (hagr 1 (by decide) a.1 b.1 a.2 b.2).mpr
        (B0.convex₁ h1' h2' ((hagr 1 (by decide) a.1 c.1 a.2 c.2).mp h3'))
    refl₂ := fun x => (hagr 2 (by decide) x.1 x.1 x.2 x.2).mpr (B0.refl₂ x)
    trans₂ := fun {a b c} h1' h2' =>
      (hagr 2 (by decide) a.1 c.1 a.2 c.2).mpr
        (B0.trans₂ ((hagr 2 (by decide) a.1 b.1 a.2 b.2).mp h1')
                   ((hagr 2 (by decide) b.1 c.1 b.2 c.2).mp h2'))
    sub₂ := fun {a b} h =>
      (hagr 1 (by decide) a.1 b.1 a.2 b.2).mpr
        (B0.sub₂ ((hagr 2 (by decide) a.1 b.1 a.2 b.2).mp h))
    respect₂ := fun {a b c} h1' h2' h3' =>
      (hagr 2 (by decide) a.1 b.1 a.2 b.2).mpr
        (B0.respect₂ ((hagr 1 (by decide) a.1 b.1 a.2 b.2).mp h1')
                     ((hagr 1 (by decide) b.1 c.1 b.2 c.2).mp h2')
                     ((hagr 2 (by decide) a.1 c.1 a.2 c.2).mp h3'))
    first := fun {a b} h => by
      rw [heq1, heq2]; exact B0.first ((hagr 1 (by decide) a.1 b.1 a.2 b.2).mp h)
    second := fun {a b} h => by
      rw [heq1, heq2]; exact B0.second ((hagr 2 (by decide) a.1 b.1 a.2 b.2).mp h) }

theorem allRowHierarchy_on_core_full {R : Rows} {A : ℕ → Prop}
    (hR : presents A false R) (h1 : A 1) (h2 : A 2) :
    ∃ e : Subtype (CorePointB (allRowHierarchy_on_core hR h1 h2)) ≃o Set.Iio coreBound,
      ∀ x y, (R 1 x.1.1 y.1.1 ↔ R1 (e x).1 (e y).1) ∧
             (R 2 x.1.1 y.1.1 ↔ R2 (e x).1 (e y).1) := by
  have hagr := RnAllRowCore313.all_row_coreAgreement hR h1 h2
  have hall : ∀ P : CoreSeed, BCovered (allRowHierarchy_on_core hR h1 h2) P.1.toStr := by
    intro P
    obtain ⟨h, eh, hcore, _⟩ := exists_minimal_copy_in_core P.1.toStr P.2
    refine ⟨fun x => if hx : h x < coreBound
        then ⟨h x, hx⟩
        else ⟨0, RnBeyondCore.coreBound_pos⟩, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [dif_pos (hcore x hx), dif_pos (hcore y hy)]
      exact eh.2.1 x hx y hy hxy
    · intro x hx y hy hxy
      simp only [allRowHierarchy_on_core, dif_pos (hcore x hx), dif_pos (hcore y hy)]
      exact (hagr 1 (by decide) _ _ (hcore x hx) (hcore y hy)).mpr
        ((eh.2.2 x hx y hy).1.mp hxy)
    · intro x hx y hy hxy
      simp only [allRowHierarchy_on_core, dif_pos (hcore x hx), dif_pos (hcore y hy)]
      exact (hagr 2 (by decide) _ _ (hcore x hx) (hcore y hy)).mpr
        ((eh.2.2 x hx y hy).2.mp hxy)
  obtain ⟨_, e, he1, he2⟩ :=
    categoricity_full_of_all_covered (allRowHierarchy_on_core hR h1 h2) hall
  exact ⟨e, fun x y => ⟨he1 x y, he2 x y⟩⟩

/-! ### Order-1 Categoricity (Carlson 2001, Theorem 9.1) -/

/-- An abstract well-ordered one-way `Σ₁`-sound hierarchy `(β; <, B₁)`. -/
structure SoundHierarchy1 (β : Type u) [LinearOrder β] where
  wf : WellFounded ((· < ·) : β → β → Prop)
  r₁ : β → β → Prop
  refl₁ : ∀ x, r₁ x x
  trans₁ : ∀ {x y z}, r₁ x y → r₁ y z → r₁ x z
  le₁ : ∀ {x y}, r₁ x y → x ≤ y
  convex₁ : ∀ {x y z}, x ≤ y → y ≤ z → r₁ x z → r₁ x y
  first : ∀ {a b}, r₁ a b → FirstCondition r₁ (· = ·) a b

/-- Lifting a `SoundHierarchy1 β` to a `SoundHierarchy β` by setting `r₂ := (=)`. -/
def SoundHierarchy1.toOrderTwo {β : Type u} [LinearOrder β]
    (B₁ : SoundHierarchy1 β) : SoundHierarchy β where
  wf := B₁.wf
  r₁ := B₁.r₁
  r₂ := (· = ·)
  refl₁ := B₁.refl₁
  trans₁ := B₁.trans₁
  le₁ := B₁.le₁
  convex₁ := B₁.convex₁
  refl₂ _ := rfl
  trans₂ h1 h2 := h1.trans h2
  sub₂ h := h ▸ B₁.refl₁ _
  respect₂ h1 h2 h3 := le_antisymm (B₁.le₁ h1) (h3 ▸ B₁.le₁ h2)
  first := B₁.first
  second {a b} hab := by
    subst hab
    refine ⟨le_rfl, ?_, ?_⟩
    · intro F hF
      exact ⟨id, ⟨hF, fun _ _ _ => rfl, fun _ _ _ _ h => h,
        fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩, fun _ _ _ h => h⟩
    · intro X _ n P Q hcof ξ hξ
      exact hcof ξ hξ

/-- Helper: `P = ε₀ * ω + ε₀ < coreBound`. -/
private lemma P_lt_coreBound : RnSerialCalibration.P < coreBound :=
  RnUnmarkedCore313.unmarkedMaxima_ssubset_core.1
    (RnCanonicalOrderTypeLaws.unmarkedMaxima_eq_canonicalRange.symm ▸ RnIndexCalibration.P_mem)

/-- Helper: `R2 (ε₀ * ω) P` holds in Carlson's `R₂`. -/
private lemma R2_eps_omega_P : R2 ((ε₀ : O) * ω) RnSerialCalibration.P := by
  have hW : RnWilken313.rows 2 ((ε₀ : O) * ω) RnSerialCalibration.P :=
    RnFirstPairWitness.firstPair_witness_of_presents RnWilken313.presents_rows
  exact (RnCoreConverse313.agreement _ _ P_lt_coreBound).2.mp hW

/-- For every `SoundHierarchy1 β`, the core height of `B₁.toOrderTwo` is at most `ε₀`. -/
theorem SoundHierarchy1.coreHeight_le_eps0 {β : Type u} [LinearOrder β]
    (B₁ : SoundHierarchy1 β) : coreHeight B₁.toOrderTwo ≤ (ε₀ : O) := by
  -- Step 1: coreHeight ≤ P, because R2 (ε₀ * ω) P is a proper R2-pair
  have hleP : coreHeight B₁.toOrderTwo ≤ RnSerialCalibration.P := by
    by_contra hgt
    have hPlt : RnSerialCalibration.P < coreHeight B₁.toOrderTwo := not_le.mp hgt
    have hwlt : (ε₀ : O) * ω < coreHeight B₁.toOrderTwo :=
      RnSerialCalibration.w_lt_P.trans hPlt
    obtain ⟨xw, hxw⟩ := exists_coreEmbed_of_lt_coreHeight B₁.toOrderTwo hwlt
    obtain ⟨xP, hxP⟩ := exists_coreEmbed_of_lt_coreHeight B₁.toOrderTwo hPlt
    have hr2 : B₁.toOrderTwo.r₂ xw.1 xP.1 :=
      (coreEmbed_r₂_iff B₁.toOrderTwo xw xP).mpr (by rw [hxw, hxP]; exact R2_eps_omega_P)
    change xw.1 = xP.1 at hr2
    have hxeq : xw = xP := Subtype.ext hr2
    rw [hxeq, hxP] at hxw
    exact RnSerialCalibration.w_lt_P.ne hxw.symm
  -- Step 2: coreHeight ≤ ε₀, because otherwise ε₀ = coreEmbed x₀ gives a strictly smaller
  -- covering via FirstCondition R1 R2 ε₀ b for b = sup(φU(U)) + 1 < P.
  by_contra hgt
  have heps_lt : (ε₀ : O) < coreHeight B₁.toOrderTwo := not_le.mp hgt
  obtain ⟨x₀, hx₀⟩ := exists_coreEmbed_of_lt_coreHeight B₁.toOrderTwo heps_lt
  obtain ⟨U, hx₀U, hU_iso⟩ := x₀.2
  obtain ⟨φU, hφU_iso, _, hφU_least⟩ :=
    exists_unique_coreMap_of_isominimal B₁.toOrderTwo hU_iso
  have hφU_eq : ∀ u (hu : u ∈ U), φU u = coreEmbed B₁.toOrderTwo ⟨u, U, hu, hU_iso⟩ :=
    fun u hu => (coreEmbed_eq_of_isominimal B₁.toOrderTwo hU_iso hφU_iso hφU_least hu).symm
  have hφU_lt_P : ∀ u ∈ U, φU u < RnSerialCalibration.P := by
    intro u hu
    rw [hφU_eq u hu]
    exact (coreEmbed_lt_coreHeight B₁.toOrderTwo ⟨u, U, hu, hU_iso⟩).trans_le hleP
  have hφU_x0 : φU x₀.1 = ε₀ := by
    rw [hφU_eq x₀.1 hx₀U]; exact hx₀
  let F : Finset O := U.image φU
  let b : O := F.sup id + 1
  have hP_pos : (0 : O) < RnSerialCalibration.P :=
    lt_of_le_of_lt bot_le RnIndexCalibration.eps_lt_P
  have hF_lt_P : F.sup id < RnSerialCalibration.P := by
    rw [Finset.sup_lt_iff hP_pos]
    intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    exact hφU_lt_P u hu
  have hP_lim : Order.IsSuccLimit RnSerialCalibration.P := by
    change Order.IsSuccLimit ((ε₀ : O) * ω + ε₀)
    have heps_lim : Order.IsSuccLimit (ε₀ : O) := by
      rw [← Ordinal.omega0_opow_epsilon 0]
      exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0
        (ne_of_gt RnFirstPairWitness.eps_pos)
    exact Ordinal.isSuccLimit_add _ heps_lim
  have hb_lt_P : b < RnSerialCalibration.P := hP_lim.add_one_lt hF_lt_P
  have heps_lt_b : (ε₀ : O) < b := by
    have hmem : (ε₀ : O) ∈ F := by
      rw [← hφU_x0]; exact Finset.mem_image_of_mem _ hx₀U
    exact (Finset.le_sup (f := id) hmem).trans_lt (lt_add_one _)
  have hPureR1 : R1Calculator.PureR1.R1 (ε₀ : O) b :=
    RnFirstPairWitness.epsilon_reaches heps_lt_b.le
  have hW1 : RnWilken313.rows 1 (ε₀ : O) b :=
    (RnSerialCalibration.agree_P RnWilken313.presents_rows hb_lt_P.le).mpr hPureR1
  have hR1 : R1 (ε₀ : O) b :=
    (RnCoreConverse313.agreement _ _ (hb_lt_P.trans P_lt_coreBound)).1.mp hW1
  have hfirst : FirstCondition R1 R2 (ε₀ : O) b := ((R1_iff_firstCondition _ _).mp hR1).2
  have hF_lt_b : ∀ y ∈ F, y < b :=
    fun y hy => (Finset.le_sup (f := id) hy).trans_lt (lt_add_one _)
  obtain ⟨f, hflt, _, hford, hfr1, _⟩ := hfirst F hF_lt_b
  have hcov : (ofHierarchy B₁.toOrderTwo U).CoveringR (f ∘ φU) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy hxy
      exact hford (φU x) (Finset.mem_image_of_mem _ hx) (φU y) (Finset.mem_image_of_mem _ hy)
        (hφU_iso.2.1 x hx y hy hxy)
    · intro x hx y hy hxy
      exact hfr1 (φU x) (Finset.mem_image_of_mem _ hx) (φU y) (Finset.mem_image_of_mem _ hy)
        ((hφU_iso.2.2 x hx y hy).1.mp hxy)
    · intro x _ y _ hxy
      change x = y at hxy
      subst hxy
      exact R2_refl _
  have hle_x0 : φU x₀.1 ≤ f (φU x₀.1) := hφU_least (f ∘ φU) hcov x₀.1 hx₀U
  have hlt_x0 : f (φU x₀.1) < ε₀ := hflt (φU x₀.1) (Finset.mem_image_of_mem _ hx₀U)
  rw [hφU_x0] at hle_x0 hlt_x0
  exact not_lt_of_ge hle_x0 hlt_x0

/-- **Carlson (2001) Theorem 9.1 (Order-1 Categoricity Theorem)**:
For every well-ordered one-way `Σ₁`-sound hierarchy `(β; <, B₁)`, its core
`Core(B₁)` is `(<, B₁)`-isomorphic to an initial segment `(Iio γ; <, PureR1.R1)`
of `(ε₀; <, PureR1.R1)` with `γ ≤ ε₀`. -/
theorem categoricity_orderOne {β : Type u} [LinearOrder β]
    (B₁ : SoundHierarchy1 β) :
    ∃ γ : O, γ ≤ (ε₀ : O) ∧
      ∃ e : Subtype (CorePointB B₁.toOrderTwo) ≃o Set.Iio γ,
        ∀ x y, B₁.r₁ x.1 y.1 ↔ R1Calculator.PureR1.R1 (e x).1 (e y).1 := by
  have hle : coreHeight B₁.toOrderTwo ≤ (ε₀ : O) := B₁.coreHeight_le_eps0
  obtain ⟨e, _, he1, _⟩ := categoricity_orderTwo B₁.toOrderTwo
  refine ⟨coreHeight B₁.toOrderTwo, hle, e, fun x y => ?_⟩
  have hy_lt_P : (e y).1 < RnSerialCalibration.P :=
    ((e y).2.trans_le hle).trans RnIndexCalibration.eps_lt_P
  have hy_lt_cb : (e y).1 < coreBound := hy_lt_P.trans P_lt_coreBound
  exact (he1 x y).trans
    ((RnCoreConverse313.agreement (e x).1 (e y).1 hy_lt_cb).1.symm.trans
      (RnSerialCalibration.agree_P RnWilken313.presents_rows hy_lt_P.le))

/-- Every pure order-1 presentation `presents (· ≤ 1) false R` induces a `SoundHierarchy1 O`. -/
noncomputable def pureR1Hierarchy_of_presentsOne {R : Rows} (hR : presents (· ≤ 1) false R) :
    SoundHierarchy1 O where
  wf := Ordinal.lt_wf
  r₁ := R 1
  refl₁ := Proofs.N61.row_reflexive hR (by decide) (by decide)
  trans₁ h1 h2 := presents_row_trans hR (by decide) (by decide) h1 h2
  le₁ h := ((hR.2 1 (by decide) (by decide) _ _).mp h).1
  convex₁ h1 h2 h3 := Proofs.N61.rowOne_between hR (by decide) h1 h2 h3
  first {a b} hab := by
    intro F hF
    rcases ((hR.2 1 (by decide) (by decide) a b).mp hab).1.lt_or_eq with _hlt | rfl
    · let n := F.card
      let eF := F.orderEmbOfFin rfl
      have heF_mem (i : Fin n) : eF i ∈ F := F.orderEmbOfFin_mem rfl i
      have heF_lt (i : Fin n) : eF i < b := hF _ (heF_mem i)
      let X := F.filter (· < a)
      let p := X.card
      let eX := X.orderEmbOfFin rfl
      have heX_lt (i : Fin p) : eX i < a := (Finset.mem_filter.mp (X.orderEmbOfFin_mem rfl i)).2
      let varY (j : Fin n) : ℕ := j.val
      let varX (i : Fin p) : ℕ := n + i.val
      let conjList : List OriginalProblems.Patterns.Matrix → OriginalProblems.Patterns.Matrix :=
        List.foldr OriginalProblems.Patterns.Matrix.conj (OriginalProblems.Patterns.Matrix.eqn 0 0)
      let fOrd : OriginalProblems.Patterns.Matrix :=
        conjList ((List.finRange n).flatMap fun i => (List.finRange n).filterMap fun j =>
          if i < j then some (.neg (.le (varY j) (varY i))) else none)
      let fR1 : OriginalProblems.Patterns.Matrix :=
        conjList ((List.finRange n).flatMap fun i => (List.finRange n).filterMap fun j =>
          if R 1 (eF i) (eF j) then some (.row 1 (varY i) (varY j)) else none)
      let fFix : OriginalProblems.Patterns.Matrix :=
        conjList ((List.finRange p).flatMap fun i => (List.finRange n).filterMap fun j =>
          if eF j = eX i then some (.eqn (varY j) (varX i)) else none)
      let phi : OriginalProblems.Patterns.Matrix := .conj fOrd (.conj fR1 fFix)
      have hconjList_eval : ∀ (L : List OriginalProblems.Patterns.Matrix) (v : ℕ → O),
          (conjList L).eval R (· ≤ 1) false v ↔ ∀ m ∈ L, m.eval R (· ≤ 1) false v := by
        intro L v
        induction L with
        | nil => simp [conjList, OriginalProblems.Patterns.Matrix.eval]
        | cons m ms ih =>
          simp [conjList, OriginalProblems.Patterns.Matrix.eval, ih]
      have hconjList_scope : ∀ (L : List OriginalProblems.Patterns.Matrix) (k : ℕ),
          (0 < k) → (∀ m ∈ L, m.inScope k) → (conjList L).inScope k := by
        intro L k hk hL
        induction L with
        | nil => exact ⟨hk, hk⟩
        | cons m ms ih =>
          exact ⟨hL m (List.mem_cons_self ..), ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))⟩
      by_cases hn : n = 0
      · have hFe : F = ∅ := Finset.card_eq_zero.mp hn
        subst hFe
        exact ⟨id, by simp, by simp, by simp, by simp, by simp⟩
      · have hn_pos : 0 < n + p := by omega
        have hphi_scope : phi.inScope (n + p) := by
          refine ⟨hconjList_scope _ _ hn_pos ?_, hconjList_scope _ _ hn_pos ?_,
                  hconjList_scope _ _ hn_pos ?_⟩
          · intro m hm
            simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at hm
            obtain ⟨i, j, hij⟩ := hm
            split_ifs at hij with hlt'
            · cases hij; exact ⟨by simp [varY]; omega, by simp [varY]; omega⟩
          · intro m hm
            simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at hm
            obtain ⟨i, j, hij⟩ := hm
            split_ifs at hij with hlt'
            · cases hij; exact ⟨by simp [varY]; omega, by simp [varY]; omega⟩
          · intro m hm
            simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at hm
            obtain ⟨i, j, hij⟩ := hm
            split_ifs at hij with hlt'
            · cases hij; exact ⟨by simp [varY]; omega, by simp [varX]⟩
        let vX : ℕ → O := fun k => if hk : k < p then eX ⟨k, hk⟩ else 0
        have hvX : ∀ i < p, vX i < a := fun i hi => by simp [vX, hi, heX_lt]
        have hsig_b : OriginalProblems.Patterns.sigma R (· ≤ 1) false b (.neg phi) [n] vX := by
          simp only [OriginalProblems.Patterns.sigma, OriginalProblems.Patterns.Matrix.eval, not_not]
          refine ⟨eF, heF_lt, ?_⟩
          refine ⟨(hconjList_eval _ _).mpr ?_, (hconjList_eval _ _).mpr ?_,
                  (hconjList_eval _ _).mpr ?_⟩
          · intro m hm
            simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at hm
            obtain ⟨i, j, hij⟩ := hm
            split_ifs at hij with hlt'
            · cases hij
              simp only [OriginalProblems.Patterns.Matrix.eval, varY, Fin.is_lt, dite_true, not_le]
              exact eF.strictMono hlt'
          · intro m hm
            simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at hm
            obtain ⟨i, j, hij⟩ := hm
            split_ifs at hij with hr1'
            · cases hij
              simp only [OriginalProblems.Patterns.Matrix.eval, varY, Fin.is_lt, dite_true]
              exact ⟨by decide, hr1'⟩
          · intro m hm
            simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at hm
            obtain ⟨i, j, hij⟩ := hm
            split_ifs at hij with heq'
            · cases hij
              simp only [OriginalProblems.Patterns.Matrix.eval, varY, varX, Fin.is_lt, dite_true]
              have hnot : ¬ (n + i.val < n) := by omega
              simp only [hnot, dite_false, Nat.add_sub_cancel_left]
              simpa [vX, i.isLt] using heq'
        have hsig_a : OriginalProblems.Patterns.sigma R (· ≤ 1) false a (.neg phi) [n] vX :=
          (((hR.2 1 (by decide) (by decide) a b).mp hab).2 [n] (by simp) p (.neg phi)
            (by simpa [OriginalProblems.Patterns.Matrix.inScope, List.sum_singleton] using hphi_scope)
            vX hvX).mpr hsig_b
        simp only [OriginalProblems.Patterns.sigma, OriginalProblems.Patterns.Matrix.eval,
          not_not] at hsig_a
        obtain ⟨y, hy_lt, hy_ord, hy_r1, hy_fix⟩ := hsig_a
        rw [hconjList_eval] at hy_ord hy_r1 hy_fix
        let f : O → O := fun z =>
          if hz : z ∈ F then y ((F.orderIsoOfFin rfl).symm ⟨z, hz⟩) else 0
        have hf_eF : ∀ j : Fin n, f (eF j) = y j := by
          intro j
          have hmem : eF j ∈ F := heF_mem j
          simp only [f, dif_pos hmem]
          congr 1
          apply (F.orderIsoOfFin rfl).injective
          simp only [OrderIso.apply_symm_apply]
          rfl
        refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
        · intro z hz
          simp only [f, dif_pos hz]
          exact hy_lt _
        · intro z hz hza
          have hzX : z ∈ X := Finset.mem_filter.mpr ⟨hz, hza⟩
          obtain ⟨i, hi⟩ : ∃ i : Fin p, eX i = z := by
            have : z ∈ Set.range eX := by rwa [Finset.range_orderEmbOfFin]
            exact this
          obtain ⟨j, hj⟩ : ∃ j : Fin n, eF j = z := by
            have : z ∈ Set.range eF := by rwa [Finset.range_orderEmbOfFin]
            exact this
          rw [← hj, hf_eF j]
          have hmem_m : OriginalProblems.Patterns.Matrix.eqn (varY j) (varX i) ∈
              ((List.finRange p).flatMap fun i' => (List.finRange n).filterMap fun j' =>
                if eF j' = eX i' then some (.eqn (varY j') (varX i')) else none) := by
            simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
            refine ⟨i, j, ?_⟩
            rw [if_pos (hj.trans hi.symm)]
          have hev := hy_fix _ hmem_m
          simp only [OriginalProblems.Patterns.Matrix.eval, varY, varX, Fin.is_lt, dite_true] at hev
          have hnot : ¬ (n + i.val < n) := by omega
          simp only [hnot, dite_false, Nat.add_sub_cancel_left, vX, i.isLt, dite_true] at hev
          exact (hev.trans hi).trans hj.symm
        · intro z1 hz1 z2 hz2 hz12
          obtain ⟨i, rfl⟩ : ∃ i : Fin n, eF i = z1 := by
            have : z1 ∈ Set.range eF := by rwa [Finset.range_orderEmbOfFin]
            exact this
          obtain ⟨j, rfl⟩ : ∃ j : Fin n, eF j = z2 := by
            have : z2 ∈ Set.range eF := by rwa [Finset.range_orderEmbOfFin]
            exact this
          have hij : i < j := (eF.lt_iff_lt).mp hz12
          rw [hf_eF i, hf_eF j]
          have hmem_m : OriginalProblems.Patterns.Matrix.neg (.le (varY j) (varY i)) ∈
              ((List.finRange n).flatMap fun i' => (List.finRange n).filterMap fun j' =>
                if i' < j' then some (.neg (.le (varY j') (varY i'))) else none) := by
            simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
            exact ⟨i, j, by rw [if_pos hij]⟩
          have hev := hy_ord _ hmem_m
          simp only [OriginalProblems.Patterns.Matrix.eval, varY, Fin.is_lt, dite_true, not_le] at hev
          exact hev
        · intro z1 hz1 z2 hz2 hz12
          obtain ⟨i, rfl⟩ : ∃ i : Fin n, eF i = z1 := by
            have : z1 ∈ Set.range eF := by rwa [Finset.range_orderEmbOfFin]
            exact this
          obtain ⟨j, rfl⟩ : ∃ j : Fin n, eF j = z2 := by
            have : z2 ∈ Set.range eF := by rwa [Finset.range_orderEmbOfFin]
            exact this
          rw [hf_eF i, hf_eF j]
          have hmem_m : OriginalProblems.Patterns.Matrix.row 1 (varY i) (varY j) ∈
              ((List.finRange n).flatMap fun i' => (List.finRange n).filterMap fun j' =>
                if R 1 (eF i') (eF j') then some (.row 1 (varY i') (varY j')) else none) := by
            simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
            exact ⟨i, j, by rw [if_pos hz12]⟩
          have hev := hy_r1 _ hmem_m
          simp only [OriginalProblems.Patterns.Matrix.eval, varY, Fin.is_lt, dite_true] at hev
          exact hev.2
        · intro z1 _ z2 _ heq
          subst heq; rfl
    · exact ⟨id, hF, fun _ _ _ => rfl, fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩

/-! ### `R1Calculator` decidable checks below `ε₀` (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def noteZero : NONote := ⟨ONote.zero, by decide⟩
private def noteOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def noteTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def noteOmega : NONote := ⟨ONote.oadd noteOne.val 1 ONote.zero, by decide⟩
private def noteOmegaPlus1 : NONote := ⟨ONote.oadd noteOne.val 1 noteOne.val, by decide⟩
private def noteOmegaPlus2 : NONote := ⟨ONote.oadd noteOne.val 1 noteTwo.val, by decide⟩
private def noteOmegaSq : NONote := ⟨ONote.oadd noteTwo.val 1 ONote.zero, by decide⟩
private def noteOmegaSqPlus2 : NONote := ⟨ONote.oadd noteTwo.val 1 noteTwo.val, by decide⟩
private def noteOmegaPowOmega : NONote := ⟨ONote.oadd noteOmega.val 1 ONote.zero, by decide⟩
private def noteOmegaPowOmegaEnd : NONote := ⟨ONote.oadd noteOmega.val 1 noteOmegaPlus1.val, by decide⟩

theorem r1calc_endpoint_zero : endpoint noteZero.val = noteZero.val := by decide
theorem r1calc_endpoint_one : endpoint noteOne.val = noteOne.val := by decide
theorem r1calc_endpoint_two : endpoint noteTwo.val = noteTwo.val := by decide
theorem r1calc_endpoint_omega : endpoint noteOmega.val = noteOmegaPlus1.val := by decide
theorem r1calc_interval_omega_omegaPlus1 : intervalCheck noteOmega noteOmegaPlus1 = true := by decide
theorem r1calc_interval_omega_omegaPlus2 : intervalCheck noteOmega noteOmegaPlus2 = false := by decide
theorem r1calc_endpoint_omegaSq : endpoint noteOmegaSq.val = noteOmegaSqPlus2.val := by decide
theorem r1calc_endpoint_omegaPowOmega : endpoint noteOmegaPowOmega.val = noteOmegaPowOmegaEnd.val := by decide

end R1CalculatorChecks

end Instantiations

end LogicUnity.CrossRepo.RnCategoricity

#print axioms LogicUnity.CrossRepo.RnCategoricity.GeneratingRule_bCofinallyValid
#print axioms LogicUnity.CrossRepo.RnCategoricity.ExactlyGenerates_bCofinallyValid
#print axioms LogicUnity.CrossRepo.RnCategoricity.GeneratingSequence_bCovering_extend_stage
#print axioms LogicUnity.CrossRepo.RnCategoricity.claim1_b_least_and_iso
#print axioms LogicUnity.CrossRepo.RnCategoricity.categoricity_orderTwo
#print axioms LogicUnity.CrossRepo.RnCategoricity.categoricity_full_of_all_covered
#print axioms LogicUnity.CrossRepo.RnCategoricity.bValue_le_iff_carlson_value_le
#print axioms LogicUnity.CrossRepo.RnCategoricity.bValue_le_iff_test
#print axioms LogicUnity.CrossRepo.RnCategoricity.carlsonHierarchy_coreHeight
#print axioms LogicUnity.CrossRepo.RnCategoricity.signedHierarchy_of_presentsTwo_full
#print axioms LogicUnity.CrossRepo.RnCategoricity.allRowHierarchy_on_core_full
#print axioms LogicUnity.CrossRepo.RnCategoricity.SoundHierarchy1.coreHeight_le_eps0
#print axioms LogicUnity.CrossRepo.RnCategoricity.categoricity_orderOne
#print axioms LogicUnity.CrossRepo.RnCategoricity.pureR1Hierarchy_of_presentsOne
#print axioms LogicUnity.CrossRepo.RnCategoricity.r1calc_endpoint_omega
#print axioms LogicUnity.CrossRepo.RnCategoricity.r1calc_endpoint_omegaPowOmega
