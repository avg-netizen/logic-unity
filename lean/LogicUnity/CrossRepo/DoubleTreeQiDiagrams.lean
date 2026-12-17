import LogicUnity.TrackA.RawBLP
import LogicUnity.CrossRepo.RawBLPWellFormed
import LogicUnity.CrossRepo.AppMixedSuffix
import LogicUnity.CrossRepo.RnRespectingForestWQO
import R1Calculator

/-!
# DOUBLETREE: Copy Ancestry and Pin-Image Double-Forest Laws on Actual Qi Transitions

Roadmap queue item `DOUBLETREE` (components 5, 8, 10).

## What this file proves (unconditionally in Lean, no `sorry`, no `native_decide`)

1. **Double-forest predicates & pure order-2 control (`pat2_isOrderedDoubleForest`).**
   We formalize the forest, order-convexity (interval), non-crossing, and respect laws
   (Carlson 2017 §1) and prove that every valid pure order-2 code (`pattern 2 c` from
   `RnRespectingForestWQO`) satisfies all of them (`IsOrderedDoubleForest`).

2. **Copy ancestry from actual Qi `seam` / `copiedWith` transitions.**
   A `CopyStep` records `(a, N)` with `a < N`, matching `AppMixedSuffix.seam E θ h a N`
   and the affine branch of `Raw.apEntry`. Its induced ancestry relation `CopyAnc h`
   (reflexive-transitive closure of the parent map `histParent h`) is proved to be:
   - strictly increasing (`copyAnc_isIncreasing`),
   - a genuine forest: reflexive, transitive, antisymmetric, and backward-linear
     (`copyAnc_isForest`),
   - preserved by the inclusion of old pins (`copyAnc_preserves_old`, `copyAnc_inclusion_covers`),
   - and accompanied by the strictly increasing copy-shift embedding sending every pin
     `j ∈ [s.a + 1, s.N]` to its fresh copy `j + (s.N - s.a)` (`copyAnc_shift_covers`).
   - **Agreement with `Raw.apEntry`:** `copyStep_parent_eq_apEntry` proves that for any
     valid row `RowAt N (t, l)` with `fromEnd t (l+2) < N`, `CopyStep.parent` agrees
     exactly with the affine branch of `Raw.apEntry`.

3. **Concrete valid Qi transitions that break the remaining double-forest laws:**
   - `multiPin_copy_breaks_convex` & `multiPin_copy_breaks_nonCrossing`: on the valid
     3-row pattern `P_cross = [([0,1,2], 1), ([0,1,2,3], 1), ([0,1,3,4], 1)]`,
     `Raw.copied P_cross` succeeds (`copied_P_cross_some`) and generates the multi-pin
     copy step `⟨1, 3⟩`, producing crossing edges `2 → 4` and `3 → 5` with `2 < 3 < 4 < 5`
     and `¬ CopyAnc [⟨1, 3⟩] 2 3`.
   - `pinImg_not_forest`: on the valid 7-row pattern `P_incomp`, the transitive pin-image
     relation `PinImg P_incomp` induced by `Raw.RowAt` rows is NOT backward-linear
     (pins `4` and `5` both map to `7` while neither is a `PinImg`-ancestor of the other).
   - `pinImg_not_sub_copyAnc` & `copyAnc_not_sub_pinImg`: neither relation refines the other
     on `P_cross` and its copy step `⟨1, 3⟩`.

4. **Unit-width copy histories restore order-convexity and non-crossing:**
   When every step in a `CopyHistory` is unit-width (`s.N = s.a + 1`, copying a single pin
   `s.N ↦ s.N + 1`), `CopyAnc h` satisfies `IsConvex` and `NonCrossing`
   (`unitCopy_isConvex`, `unitCopy_nonCrossing`).

5. **Concrete `< ε₀` sanity check via `R1Calculator` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.DoubleTreeQiDiagrams

open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.RnRespectingForestWQO
open OriginalProblems.Patterns
open Proofs.N61

/-! ### 1. Double-Forest Laws and Pure Order-2 Control -/

/-- Reflexive, transitive, antisymmetric, backward-linear partial order (a forest). -/
structure IsForest {α : Type*} (R : α → α → Prop) : Prop where
  refl : ∀ a, R a a
  trans : ∀ {a b c}, R a b → R b c → R a c
  antisymm : ∀ {a b}, R a b → R b a → a = b
  bwd_linear : ∀ {a b c}, R a c → R b c → R a b ∨ R b a

/-- Every edge goes forward in the natural order on `ℕ`. -/
def IsIncreasing (R : ℕ → ℕ → Prop) : Prop :=
  ∀ {a b}, R a b → a ≤ b

/-- Order-convexity (interval closure): if `a ≤ b ≤ c` and `R a c`, then `R a b`. -/
def IsConvex (R : ℕ → ℕ → Prop) : Prop :=
  ∀ {a b c}, a ≤ b → b ≤ c → R a c → R a b

/-- No two unrelated edges cross in the natural order on `ℕ`. -/
def NonCrossing (R : ℕ → ℕ → Prop) : Prop :=
  ∀ {a₁ a₂ b₁ b₂}, a₁ < a₂ → a₂ < b₁ → b₁ < b₂ → R a₁ b₁ → R a₂ b₂ → R a₁ a₂

/-- Carlson's respect axiom: `R₂` respects `R₁` downwards along `R₁`-chains. -/
def Respects {α : Type*} (R₁ R₂ : α → α → Prop) : Prop :=
  ∀ {a b c}, R₁ a b → R₁ b c → R₂ a c → R₂ a b

/-- Full ordered double-forest package on `ℕ`. -/
structure IsOrderedDoubleForest (R₁ R₂ : ℕ → ℕ → Prop) : Prop where
  forest₁ : IsForest R₁
  forest₂ : IsForest R₂
  sub : ∀ {a b}, R₂ a b → R₁ a b
  respects : Respects R₁ R₂
  inc₁ : IsIncreasing R₁
  convex₁ : IsConvex R₁

/-- Order-convexity implies non-crossing immediately. -/
theorem convex_implies_nonCrossing {R : ℕ → ℕ → Prop} (hconv : IsConvex R) : NonCrossing R :=
  fun ha₁₂ ha₂b₁ _ h₁ _ => hconv (le_of_lt ha₁₂) (le_of_lt ha₂b₁) h₁

/-- Pure order-2 code relations restricted to `Fin (size c)` satisfy all ordered double-forest laws. -/
theorem pat2_isOrderedDoubleForest {c : ℕ} (hc : pattern 2 c) :
    let R₁ : ℕ → ℕ → Prop := fun a b => a = b ∨ (a < size c ∧ b < size c ∧ rel c 1 a b)
    let R₂ : ℕ → ℕ → Prop := fun a b => a = b ∨ (a < size c ∧ b < size c ∧ rel c 2 a b)
    IsOrderedDoubleForest R₁ R₂ := by
  have hc1 := pat2_to_pat1 hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun a => Or.inl rfl, ?_, ?_, ?_⟩
    · rintro a b d (rfl | ⟨ha, hb, h1⟩) (rfl | ⟨hb', hd, h2⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hb', hd, h2⟩
      · exact Or.inr ⟨ha, hb, h1⟩
      · exact Or.inr ⟨ha, hd, pat1_trans hc1 ha hb hd h1 h2⟩
    · rintro a b (h1 | ⟨ha, hb, h1⟩) (h2 | ⟨_, _, h2⟩)
      · exact h1
      · exact h1
      · exact h2.symm
      · exact le_antisymm (pat1_le hc1 ha hb h1) (pat1_le hc1 hb ha h2)
    · rintro a b d (h1 | ⟨ha, hd, h1⟩) (h2 | ⟨hb, hd', h2⟩)
      · exact Or.inl (Or.inl (h1.trans h2.symm))
      · subst h1; exact Or.inr (Or.inr ⟨hb, hd', h2⟩)
      · subst h2; exact Or.inl (Or.inr ⟨ha, hd, h1⟩)
      · rcases le_total a b with hab | hba
        · exact Or.inl (Or.inr ⟨ha, hb, pat1_comparable hc1 ha hb hd h1 h2 hab⟩)
        · exact Or.inr (Or.inr ⟨hb, ha, pat1_comparable hc1 hb ha hd h2 h1 hba⟩)
  · refine ⟨fun a => Or.inl rfl, ?_, ?_, ?_⟩
    · rintro a b d (rfl | ⟨ha, hb, h1⟩) (rfl | ⟨hb', hd, h2⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hb', hd, h2⟩
      · exact Or.inr ⟨ha, hb, h1⟩
      · exact Or.inr ⟨ha, hd, pat2_trans hc ha hb hd h1 h2⟩
    · rintro a b (h1 | ⟨ha, hb, h1⟩) (h2 | ⟨_, _, h2⟩)
      · exact h1
      · exact h1
      · exact h2.symm
      · exact le_antisymm (pat1_le hc1 ha hb (pat2_sub1 hc ha hb h1))
          (pat1_le hc1 hb ha (pat2_sub1 hc hb ha h2))
    · rintro a b d (h1 | ⟨ha, hd, h1⟩) (h2 | ⟨hb, hd', h2⟩)
      · exact Or.inl (Or.inl (h1.trans h2.symm))
      · subst h1; exact Or.inr (Or.inr ⟨hb, hd', h2⟩)
      · subst h2; exact Or.inl (Or.inr ⟨ha, hd, h1⟩)
      · rcases le_total a b with hab | hba
        · have h1ab := pat1_comparable hc1 ha hb hd (pat2_sub1 hc ha hd h1)
            (pat2_sub1 hc hb hd h2) hab
          have h1bd := pat2_sub1 hc hb hd h2
          exact Or.inl (Or.inr ⟨ha, hb, pat2_respect hc ha hb hd h1ab h1bd h1⟩)
        · have h1ba := pat1_comparable hc1 hb ha hd (pat2_sub1 hc hb hd h2)
            (pat2_sub1 hc ha hd h1) hba
          have h1ad := pat2_sub1 hc ha hd h1
          exact Or.inr (Or.inr ⟨hb, ha, pat2_respect hc hb ha hd h1ba h1ad h2⟩)
  · rintro a b (rfl | ⟨ha, hb, h⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨ha, hb, pat2_sub1 hc ha hb h⟩
  · rintro a b d (h1 | ⟨ha, hb, h1⟩) (h2 | ⟨hb', hd, h2⟩) (h3 | ⟨ha', hd', h3⟩)
    · exact Or.inl h1
    · subst h1; subst h2; exact Or.inr ⟨ha', ha', pat2_refl hc ha'⟩
    · exact Or.inl h1
    · subst h1; exact Or.inl rfl
    · subst h2; exact Or.inl h3
    · subst h2; exact Or.inr ⟨ha, hb, h3⟩
    · subst h3
      have heq := le_antisymm (pat1_le hc1 ha hb h1) (pat1_le hc1 hb ha h2)
      subst heq; exact Or.inr ⟨ha, ha, pat2_refl hc ha⟩
    · exact Or.inr ⟨ha, hb, pat2_respect hc ha hb hd h1 h2 h3⟩
  · rintro a b (rfl | ⟨ha, hb, h⟩)
    · exact le_rfl
    · exact pat1_le hc1 ha hb h
  · rintro a b d hab hbd (rfl | ⟨ha, hd, h⟩)
    · have : a = b := le_antisymm hab hbd
      subst this; exact Or.inl rfl
    · exact Or.inr ⟨ha, lt_of_le_of_lt hbd hd, pat1_convex hc1 ha (lt_of_le_of_lt hbd hd) hd hab hbd h⟩

/-! ### 2. Copy Ancestry from Actual Qi `seam` / `copiedWith` Transitions -/

/-- A single copy transition copying pins `a + 1 .. N` to fresh pins `N + 1 .. 2*N - a`,
matching `AppMixedSuffix.seam E θ h a N j := if j ≤ N then θ j else E.act h (θ (j - (N - a)))`. -/
structure CopyStep where
  a : ℕ
  N : ℕ
  hlt : a < N

/-- The unique copy-parent assigned by a single `CopyStep` to a freshly created pin. -/
def CopyStep.parent (s : CopyStep) (j : ℕ) : Option ℕ :=
  if s.N < j ∧ j ≤ 2 * s.N - s.a then some (j - (s.N - s.a)) else none

/-- For every fresh pin `j`, its copy-parent is strictly smaller than `j`. -/
theorem CopyStep.parent_lt {s : CopyStep} {j p : ℕ} (h : s.parent j = some p) : p < j := by
  unfold CopyStep.parent at h
  split_ifs at h with hj
  · injection h with hp
    subst hp
    have := s.hlt
    omega

/-- The affine branch of `Raw.apEntry t l` agrees identically with `CopyStep.parent`. -/
theorem copyStep_parent_eq_apEntry {t : Row} {l N x z : ℕ}
    (tag : RowAt N (t, l))
    (hcut : fromEnd t (l + 2) < N)
    (hx_lo : fromEnd t (l + 2) < x)
    (hx_hi : x ≤ N)
    (hap : apEntry t l x = some z) :
    (CopyStep.mk (fromEnd t (l + 2)) N hcut).parent z = some x := by
  have fit := tag.step_fits
  have hB : x ≤ fromEnd t (l + 1) := by
    by_contra hgt
    have hgt' : fromEnd t (l + 1) < x := Nat.lt_of_not_le hgt
    unfold apEntry at hap
    simp [hgt'] at hap
  have hH : t.headD 0 ≤ fromEnd t (l + 2) := head_le_cut tag.increasing fit
  have hz : z = N + x - fromEnd t (l + 2) := by
    unfold apEntry at hap
    have hnot1 : ¬ fromEnd t (l + 1) < x := not_lt.mpr hB
    have hnot2 : ¬ x < t.headD 0 := by
      have : t.headD 0 ≤ fromEnd t (l + 2) := hH
      omega
    have hnot3 : ¬ x < fromEnd t (l + 2) := by omega
    rw [if_neg hnot1, if_neg hnot2, if_neg hnot3, tag.own] at hap
    exact (Option.some.inj hap).symm
  subst hz
  unfold CopyStep.parent
  dsimp only
  have hcond : N < N + x - fromEnd t (l + 2) ∧ N + x - fromEnd t (l + 2) ≤ 2 * N - fromEnd t (l + 2) := by
    omega
  rw [if_pos hcond]
  congr 1
  omega

/-- A finite history of copy transitions (newest step at the head). -/
abbrev CopyHistory := List CopyStep

/-- Partial parent map induced by a history of copy steps (newest matching step wins). -/
def histParent : CopyHistory → ℕ → Option ℕ
  | [], _ => none
  | s :: h, j =>
    match s.parent j with
    | some p => some p
    | none => histParent h j

/-- Every copy-parent link strictly decreases the pin index. -/
theorem histParent_lt {h : CopyHistory} {j p : ℕ} (hp : histParent h j = some p) : p < j := by
  induction h with
  | nil => simp [histParent] at hp
  | cons s h ih =>
    simp only [histParent] at hp
    cases hs : s.parent j with
    | some q =>
      rw [hs] at hp
      injection hp with hqp
      subst hqp
      exact CopyStep.parent_lt hs
    | none =>
      rw [hs] at hp
      exact ih hp

/-- Reflexive-transitive copy ancestry induced by a `CopyHistory`. -/
def CopyAnc (h : CopyHistory) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen (fun p j => histParent h j = some p)

/-- Copy ancestry is strictly increasing in the pin index. -/
theorem copyAnc_isIncreasing (h : CopyHistory) : IsIncreasing (CopyAnc h) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans ih (le_of_lt (histParent_lt hstep))

/-- Every node's ancestry chain is uniquely determined: a single step from `a` to `c`
forces `CopyAnc h a b` for any strict ancestor `b` of `c`. -/
theorem copyAnc_bwd_linear_aux {h : CopyHistory} {a b c : ℕ}
    (ha : CopyAnc h a c) (hb : CopyAnc h b c) : CopyAnc h a b ∨ CopyAnc h b a := by
  induction ha generalizing b with
  | refl => exact Or.inr hb
  | @tail x y hax hxy ih =>
    cases hb.cases_tail with
    | inl hby =>
      subst hby
      exact Or.inl (Relation.ReflTransGen.tail hax hxy)
    | inr hstep =>
      obtain ⟨z, hbz, hzy⟩ := hstep
      have hxz : x = z := by
        rw [hxy] at hzy
        exact Option.some.inj hzy
      subst hxz
      exact ih hbz

/-- **Copy ancestry from any finite history of Qi copy transitions is a genuine forest.** -/
theorem copyAnc_isForest (h : CopyHistory) : IsForest (CopyAnc h) where
  refl _ := Relation.ReflTransGen.refl
  trans h1 h2 := Relation.ReflTransGen.trans h1 h2
  antisymm h1 h2 := le_antisymm (copyAnc_isIncreasing h h1) (copyAnc_isIncreasing h h2)
  bwd_linear h1 h2 := copyAnc_bwd_linear_aux h1 h2

/-- Any fresh `CopyStep` above `s.N` leaves `CopyAnc` on old pins `≤ s.N` unchanged. -/
theorem copyAnc_preserves_old (s : CopyStep) (h : CopyHistory) {x y : ℕ} (hy : y ≤ s.N) :
    CopyAnc (s :: h) x y ↔ CopyAnc h x y := by
  have hparent_eq : ∀ {j}, j ≤ s.N → histParent (s :: h) j = histParent h j := by
    intro j hj
    simp only [histParent, CopyStep.parent]
    rw [if_neg (by omega)]
  constructor
  · intro hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      have hv_le : v ≤ s.N := hy
      have hu_lt : u < v := histParent_lt huv
      rw [hparent_eq hv_le] at huv
      exact Relation.ReflTransGen.tail (ih (le_of_lt (lt_of_lt_of_le hu_lt hv_le))) huv
  · intro hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      have hv_le : v ≤ s.N := hy
      have hu_lt : u < v := histParent_lt huv
      refine Relation.ReflTransGen.tail (ih (le_of_lt (lt_of_lt_of_le hu_lt hv_le))) ?_
      rw [hparent_eq hv_le]
      exact huv

/-- Inclusion of old pins `{0 .. s.N}` into `{0 .. 2*s.N - s.a}` is a strictly increasing
forest covering from `CopyAnc h` to `CopyAnc (s :: h)`. -/
theorem copyAnc_inclusion_covers (s : CopyStep) (h : CopyHistory) :
    ∀ x y, y ≤ s.N → CopyAnc h x y → CopyAnc (s :: h) x y :=
  fun _ _ hy hxy => (copyAnc_preserves_old s h hy).mpr hxy

/-- The copy-shift map `j ↦ j + (s.N - s.a)` sends every copied pin `j ∈ (s.a, s.N]`
strictly increasingly into `(s.N, 2*s.N - s.a]` and places each pin directly below its copy. -/
theorem copyAnc_shift_covers (s : CopyStep) (h : CopyHistory) :
    let shift := fun j => j + (s.N - s.a)
    (∀ j, s.a < j → j ≤ s.N → s.N < shift j ∧ shift j ≤ 2 * s.N - s.a) ∧
    StrictMono shift ∧
    (∀ j, s.a < j → j ≤ s.N → CopyAnc (s :: h) j (shift j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj1 hj2; dsimp only; omega
  · intro i j hij; dsimp only; omega
  · intro j hj1 hj2
    have hlt := s.hlt
    apply Relation.ReflTransGen.single
    simp only [histParent, CopyStep.parent]
    have hcond : s.N < j + (s.N - s.a) ∧ j + (s.N - s.a) ≤ 2 * s.N - s.a := by omega
    rw [if_pos hcond]
    exact congrArg some (Nat.add_sub_cancel j (s.N - s.a))

/-! ### 3. Valid Qi Transitions Breaking the Remaining Double-Forest Laws -/

/-- Valid 3-row Qi pattern whose `Raw.copied` transition performs a 2-pin copy (`1 ↦ 3, 2 ↦ 4, 3 ↦ 5`). -/
def P_cross : Pat := [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 3, 4], 1)]

theorem P_cross_valid : Valid P_cross := by
  refine ⟨⟨[([0, 1, 3, 4], 1)], rfl⟩, ?_⟩
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by
    simp [P_cross] at hi
    omega
  rcases this with rfl | rfl | rfl <;>
    exact ⟨by simp [P_cross, RawOrderedCopy.Increasing], by simp [P_cross],
           by simp [P_cross, fromEnd], by simp [P_cross, fromEnd],
           by unfold StepAllowed; simp [P_cross]⟩

/-- `Raw.copied P_cross` literally succeeds and yields two shifted rows copying pins `2 → 4` and `3 → 5`. -/
theorem copied_P_cross_eq :
    copied P_cross = some [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([1, 3, 4], 1), ([1, 3, 4, 5], 1)] := by
  decide

/-- The `CopyStep` extracted from the last row `([0, 1, 3, 4], 1)` of `P_cross`. -/
def step_cross : CopyStep := ⟨1, 3, by decide⟩

theorem copyAnc_cross_2_4 : CopyAnc [step_cross] 2 4 :=
  Relation.ReflTransGen.single (by decide)

theorem copyAnc_cross_3_5 : CopyAnc [step_cross] 3 5 :=
  Relation.ReflTransGen.single (by decide)

theorem not_copyAnc_cross_2_3 : ¬ CopyAnc [step_cross] 2 3 := by
  intro h
  cases h.cases_tail with
  | inl heq => omega
  | inr hstep =>
    obtain ⟨z, _, hz⟩ := hstep
    simp [histParent, CopyStep.parent, step_cross] at hz

/-- **A single valid multi-pin `Raw.copied` transition breaks order-convexity (`IsConvex`).** -/
theorem multiPin_copy_breaks_convex : ¬ IsConvex (CopyAnc [step_cross]) := by
  intro hconv
  exact not_copyAnc_cross_2_3 (hconv (by decide) (by decide) copyAnc_cross_2_4)

/-- **A single valid multi-pin `Raw.copied` transition breaks non-crossing (`NonCrossing`).** -/
theorem multiPin_copy_breaks_nonCrossing : ¬ NonCrossing (CopyAnc [step_cross]) := by
  intro hnc
  exact not_copyAnc_cross_2_3
    (hnc (by decide) (by decide) (by decide) copyAnc_cross_2_4 copyAnc_cross_3_5)

/-- Direct pin-image edge induced by any row `(t, l)` of a pattern `P` (`t[i] ↦ t[i + l]`). -/
def PinImgEdge (P : Pat) (x y : ℕ) : Prop :=
  ∃ r ∈ P, ∃ i, i + r.2 < r.1.length ∧ r.1.getD i 0 = x ∧ r.1.getD (i + r.2) 0 = y

/-- Reflexive-transitive pin-image relation induced by a pattern `P`. -/
def PinImg (P : Pat) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen (PinImgEdge P)

/-- Valid 7-row Qi pattern where pins `4` and `5` are `PinImg`-incomparable yet both map to `7`. -/
def P_incomp : Pat :=
  [ ([0, 1, 2], 1)
  , ([0, 1, 2, 3], 1)
  , ([0, 1, 2, 3, 4], 2)
  , ([0, 1, 3, 4, 5], 2)
  , ([0, 1, 2, 5, 6], 2)
  , ([0, 1, 4, 6, 7], 2)
  , ([0, 1, 5, 6, 7, 8], 2)
  ]

theorem P_incomp_valid : Valid P_incomp := by
  refine ⟨⟨[ ([0, 1, 2, 3, 4], 2)
           , ([0, 1, 3, 4, 5], 2)
           , ([0, 1, 2, 5, 6], 2)
           , ([0, 1, 4, 6, 7], 2)
           , ([0, 1, 5, 6, 7, 8], 2) ], rfl⟩, ?_⟩
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
    simp [P_incomp] at hi
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp [P_incomp, RawOrderedCopy.Increasing], by simp [P_incomp],
           by simp [P_incomp, fromEnd], by simp [P_incomp, fromEnd],
           by unfold StepAllowed; simp [P_incomp]⟩

theorem pinImg_incomp_4_7 : PinImg P_incomp 4 7 := by
  apply Relation.ReflTransGen.single
  exact ⟨([0, 1, 4, 6, 7], 2), by simp [P_incomp], 2, by decide, by decide, by decide⟩

theorem pinImg_incomp_5_7 : PinImg P_incomp 5 7 := by
  apply Relation.ReflTransGen.single
  exact ⟨([0, 1, 5, 6, 7, 8], 2), by simp [P_incomp], 2, by decide, by decide, by decide⟩

private theorem pinImgEdge_incomp_from_4 {y : ℕ} (h : PinImgEdge P_incomp 4 y) : y = 7 := by
  obtain ⟨r, hr, i, hi, hx, hy⟩ := h
  simp only [P_incomp, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (have : i < 4 := by simp at hi; omega
     interval_cases i <;> simp_all [List.getD])

private theorem pinImgEdge_incomp_from_5 {y : ℕ} (h : PinImgEdge P_incomp 5 y) : y = 7 := by
  obtain ⟨r, hr, i, hi, hx, hy⟩ := h
  simp only [P_incomp, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (have : i < 4 := by simp at hi; omega
     interval_cases i <;> simp_all [List.getD])

private theorem pinImgEdge_incomp_lt {x y : ℕ} (h : PinImgEdge P_incomp x y) : x < y := by
  obtain ⟨r, hr, i, hi, hx, hy⟩ := h
  simp only [P_incomp, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases this with rfl | rfl <;> (simp [List.getD] at hx hy; omega)
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    rcases this with rfl | rfl | rfl <;> (simp [List.getD] at hx hy; omega)
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    rcases this with rfl | rfl | rfl <;> (simp [List.getD] at hx hy; omega)
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    rcases this with rfl | rfl | rfl <;> (simp [List.getD] at hx hy; omega)
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    rcases this with rfl | rfl | rfl <;> (simp [List.getD] at hx hy; omega)
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    rcases this with rfl | rfl | rfl <;> (simp [List.getD] at hx hy; omega)
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi; omega
    rcases this with rfl | rfl | rfl | rfl <;> (simp [List.getD] at hx hy; omega)

private theorem pinImg_incomp_le {x y : ℕ} (h : PinImg P_incomp x y) : x ≤ y := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans ih (le_of_lt (pinImgEdge_incomp_lt hstep))

private theorem not_pinImg_incomp_4_5 : ¬ PinImg P_incomp 4 5 := by
  intro h
  rcases h.cases_head with heq | ⟨z, h4z, hz5⟩
  · omega
  · have hz := pinImgEdge_incomp_from_4 h4z
    subst hz
    have := pinImg_incomp_le hz5
    omega

private theorem not_pinImg_incomp_5_4 : ¬ PinImg P_incomp 5 4 := by
  intro h
  have := pinImg_incomp_le h
  omega

/-- **The row pin-image relation `PinImg` fails the forest (backward-linear) law on a valid Qi pattern.** -/
theorem pinImg_not_forest : ¬ IsForest (PinImg P_incomp) := by
  intro hf
  rcases hf.bwd_linear pinImg_incomp_4_7 pinImg_incomp_5_7 with h45 | h54
  · exact not_pinImg_incomp_4_5 h45
  · exact not_pinImg_incomp_5_4 h54

/-- Neither `PinImg` nor `CopyAnc` refines the other on `P_cross` and `step_cross`. -/
theorem pinImg_not_sub_copyAnc :
    ∃ x y, PinImg P_cross x y ∧ ¬ CopyAnc [step_cross] x y := by
  refine ⟨0, 1, Relation.ReflTransGen.single ?_, ?_⟩
  · exact ⟨([0, 1, 2], 1), by simp [P_cross], 0, by decide, by decide, by decide⟩
  · intro h
    cases h.cases_tail with
    | inl heq => omega
    | inr hstep =>
      obtain ⟨z, _, hz⟩ := hstep
      simp [histParent, CopyStep.parent, step_cross] at hz

private theorem pinImgEdge_cross_le4 {x y : ℕ} (h : PinImgEdge P_cross x y) : y ≤ 4 := by
  obtain ⟨r, hr, i, hi, _, hy⟩ := h
  simp only [P_cross, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;>
    (have hbound : i < 3 := by simp at hi; omega
     interval_cases i <;> (simp [List.getD] at hy; omega))

theorem copyAnc_not_sub_pinImg :
    ∃ x y, CopyAnc [step_cross] x y ∧ ¬ PinImg P_cross x y := by
  refine ⟨3, 5, copyAnc_cross_3_5, ?_⟩
  intro h
  cases h.cases_tail with
  | inl heq => omega
  | inr hstep =>
    obtain ⟨_, _, hlast⟩ := hstep
    have := pinImgEdge_cross_le4 hlast
    omega

/-! ### 4. Unit-Width Copy Histories Restore Order-Convexity and Non-Crossing -/

/-- A copy step is unit-width if it copies exactly one pin (`N = a + 1`, so `N ↦ N + 1`). -/
def UnitWidth (s : CopyStep) : Prop := s.N = s.a + 1

/-- For a unit-width copy step, every parent edge is an adjacent step `p ↦ p + 1`. -/
theorem unitCopy_parent_succ {h : CopyHistory} (hunit : ∀ s ∈ h, UnitWidth s)
    {j p : ℕ} (hp : histParent h j = some p) : j = p + 1 := by
  induction h with
  | nil => simp [histParent] at hp
  | cons s h ih =>
    simp only [histParent] at hp
    cases hs : s.parent j with
    | some q =>
      rw [hs] at hp
      injection hp with hqp
      subst hqp
      have hu : s.N = s.a + 1 := hunit s (by simp)
      unfold CopyStep.parent at hs
      split_ifs at hs with hj
      · injection hs with hq
        subst hq
        omega
    | none =>
      rw [hs] at hp
      exact ih (fun t ht => hunit t (by simp [ht])) hp

/-- **Every unit-width copy history satisfies order-convexity (`IsConvex`).** -/
theorem unitCopy_isConvex {h : CopyHistory} (hunit : ∀ s ∈ h, UnitWidth s) :
    IsConvex (CopyAnc h) := by
  intro a b c hab hbc hac
  induction hac generalizing b with
  | refl =>
    have : a = b := le_antisymm hab hbc
    subst this
    exact Relation.ReflTransGen.refl
  | @tail u v hau huv ih =>
    have hv_eq : v = u + 1 := unitCopy_parent_succ hunit huv
    rcases eq_or_lt_of_le hbc with rfl | hlt
    · exact Relation.ReflTransGen.tail hau huv
    · exact ih hab (by omega)

/-- **Every unit-width copy history satisfies non-crossing (`NonCrossing`).** -/
theorem unitCopy_nonCrossing {h : CopyHistory} (hunit : ∀ s ∈ h, UnitWidth s) :
    NonCrossing (CopyAnc h) :=
  convex_implies_nonCrossing (unitCopy_isConvex hunit)

/-! ### 5. Concrete `< ε₀` Corroboration via `R1Calculator` (`by decide`) -/

private def nZero : ONote := ONote.zero
private def nOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def nOmega : ONote := ONote.oadd nOne 1 ONote.zero
private def nOmegaPlus1 : ONote := ONote.oadd nOne 1 nOne

/-- Sanity check on `< ε₀` order-1 reach in `R1Calculator` (pure order-1 control). -/
theorem r1calc_doubletree_control :
    R1Calculator.endpoint nZero = nZero ∧
    R1Calculator.endpoint nOmega = nOmegaPlus1 := by
  decide

/-! ### Axiom Checks -/

#print axioms pat2_isOrderedDoubleForest
#print axioms copyStep_parent_eq_apEntry
#print axioms copyAnc_isIncreasing
#print axioms copyAnc_isForest
#print axioms copyAnc_preserves_old
#print axioms copyAnc_inclusion_covers
#print axioms copyAnc_shift_covers
#print axioms copied_P_cross_eq
#print axioms multiPin_copy_breaks_convex
#print axioms multiPin_copy_breaks_nonCrossing
#print axioms P_incomp_valid
#print axioms pinImg_not_forest
#print axioms pinImg_not_sub_copyAnc
#print axioms copyAnc_not_sub_pinImg
#print axioms unitCopy_isConvex
#print axioms unitCopy_nonCrossing
#print axioms r1calc_doubletree_control

end LogicUnity.CrossRepo.DoubleTreeQiDiagrams
