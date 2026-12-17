import LogicUnity.CrossRepo.TriplesLimitRoof
import LogicUnity.CrossRepo.TriplesNextMiddle
import LogicUnity.CrossRepo.TriplesTwoRoofsZfc
import LogicUnity.CrossRepo.TriplesTttfAndOmission
import LogicUnity.CrossRepo.TriplesFirstLimitMid

/-!
# `TRIPLES` — One-Start Tables on `Fin 5` and Structural Laws of Crossing Roofs

For `ROADMAP.md` active target **TRIPLES** (next deliverable: one-start tables, beginning with
crossing roofs on five points `T a b d`, `T a c e`, `¬ T a b e` for `a < b < c < d < e`),
this module:

1. **One-start combinatorics (`Fin 5`):**
   - Proves `oneStart_fourLawsClosed_iff`: on any linear order, for a table whose triples all
     start at a fixed least element `a₀`, `FourLawsClosed` is equivalent to `OrderValid` plus
     `top_down` alone (formalizing the observation of `ROADMAP.md` and `A-R1484`).
   - Enumerates all `FourLawsClosed` one-start tables on `Fin 5` (`by decide`): there are
     exact count `24 = 4 × 3 × 2`, of which **exactly `2`** exhibit crossing roofs
     `(0, 1, 3) ∧ (0, 2, 4) ∧ ¬ (0, 1, 4)`.
2. **Formalization and scope audit of A-R1484's two `[hand]` bullets (any well-order `Ω`):**
   - `least_nonroof_is_succ`: if `T a b d` and `¬ T a b e` (`d < e`), the **least non-roof**
     `M = min {z | b < z ∧ ¬ T a b z}` is a successor `w ⋖ M` (`d ≤ w < M ≤ e`), so `w` is the
     **greatest roof** of `(a, b)` (`T a b w ∧ ¬ T a b M`). (Clarifies A-R1484's wording: it is
     the least non-roof `M`, not the highest roof `w`, that cannot be a limit.)
   - `crossing_reduces_to_succ_nonroof`: any crossing-roof witness `T a b d ∧ T a c e ∧ ¬ T a b e`
     (`b < c < d < e`) reduces to `c < d ≤ w ⋖ M ≤ e` with `T a b w`, `T a c M`, `¬ T a b M`.
   - `responder_image_le_maxRoof` & `responder_image_eq_maxRoof_of_ge`: given `x < a` with
     `T x b u` (`b < u < M_top`) and greatest roof `R` of `(x, a)`, every responder `f` of
     `T a b M_top` on a finite set `F ⊇ {x, b, u}` satisfies `f u ≤ R`, and `f u = R` iff
     `R ≤ f u` (e.g. under a tight finite-gap chain `responder_image_eq_of_tight_chain`).
3. **Sharp structural obstructions for crossing roofs (any well-order `Ω` & `Ordinal.{0}`):**
   - `crossing_gap_b_c`: strict gap `b < b' < c` (from `TriplesNextMiddle.wide_blocks_next`).
   - `crossing_two_points_between_a_b` & `crossing_ordinal_a_add_three_le_b`: at least two points
     lie strictly between `a` and `b` (`a + 3 ≤ b` in `Ordinal.{0}`), and when `b = a + 3`,
     `d ≤ a + 6` and `¬ T a (a + 3) (a + 7)` (so `(a, a+3, a+5, a+6, a+7)` is the unique tightest
     finite-offset candidate).
   - `crossing_cofinal_across_a`: for every `p < a`, `∃ x y z, p < x ∧ x < y ∧ y < a ∧ a < z ∧ z < c ∧ T x y z`
     (strictly stronger than `LimitRoof a`).
   - `crossing_cofinal_two_roofs_at_a`: for every `p < a`, `∃ x y₁ y₂, p < x ∧ x < a ∧ a < y₁ ∧ y₁ < y₂ ∧ y₂ < b ∧ T x a y₂`
     (hence `TwoRoofMid a` in `Ordinal.{0}`).
   - `crossing_no_triple_from_interval_to_ge_M`: no triple starting in `[b, w]` reaches `M` or above.
   - `least_limitRoof_lt_crossing_start`: no crossing-roof configuration can start at or below the
     least `LimitRoof` (strictly raising the start point above A-R1484's four-point witness).
   - `crossBase_of_crossing`, `least_crossBase_no_triple_add_three`, `exists_crossBase_of_five_clique`:
     `CrossBase` characterization, reflection barrier at its least witness, and nonemptiness from
     a 5-point `T`-clique.
   - `not_T_of_start_witness_above`: positive existential separation criterion for `¬ T a b e`.
-/

namespace LogicUnity.CrossRepo.TriplesCrossingRoofs

open Classical
open LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples
open LogicUnity.CrossRepo.RoadmapTriples
open LogicUnity.CrossRepo.TriplesLimitRoof
open LogicUnity.CrossRepo.TriplesNextMiddle
open LogicUnity.CrossRepo.TriplesTwoRoofsZfc
open LogicUnity.CrossRepo.TriplesTttfAndOmission
open LogicUnity.CrossRepo.TriplesFirstLimitMid
open Ordinal

private abbrev O := Ordinal.{0}


/-! ## 1. One-start tables: general reduction and `Fin 5` combinatorics -/

/-- A ternary relation `R` on a linear order is **one-start at `a₀`** if every triple in `R`
starts at `a₀`. -/
def OneStart {α : Type*} [LinearOrder α] (a₀ : α) (R : α → α → α → Prop) : Prop :=
  ∀ x y z, R x y z → x = a₀

/-- For any one-start table at `a₀` on a linear order, `FourLawsClosed R` is equivalent to
`OrderValid R` plus `top_down` alone: `fuse_at_roof`, `fixedPair`, and `incoming` are vacuously
satisfied because no triple can start strictly above `a₀` or end at `a₀`. -/
theorem oneStart_fourLawsClosed_iff {α : Type*} [LinearOrder α] {a₀ : α}
    {R : α → α → α → Prop} (h1 : OneStart a₀ R) :
    FourLawsClosed R ↔
      OrderValid R ∧ (∀ x y z w, R x y z → y < w → w < z → R x y w) := by
  constructor
  · intro h; exact ⟨h.1, h.2.1⟩
  · rintro ⟨hord, htd⟩
    refine ⟨hord, htd, ?_, ?_, ?_⟩
    · intro x y z w h1' h2'
      have hy : y = a₀ := h1 y z w h2'
      have hx : x = a₀ := h1 x y z h1'
      have hxy : x < y := (hord x y z h1').1
      rw [hx, hy] at hxy
      exact absurd hxy (lt_irrefl _)
    · intro x y a b c h1' h2'
      have ha : a = a₀ := h1 a b c h1'
      have hx : x = a₀ := h1 x y a h2'
      have hxa : x < a := (hord x y a h2').1.trans (hord x y a h2').2
      rw [hx, ha] at hxa
      exact absurd hxa (lt_irrefl _)
    · intro x y a b c h1' hxa _
      have ha : a = a₀ := h1 a b c h1'
      have hx : x = a₀ := h1 x y b (by assumption)
      rw [hx, ha] at hxa
      exact absurd hxa (lt_irrefl _)

/-- Compact 6-bit representation of a one-start table on `Fin 5` (all triples `(0, j, k)` with
`0 < j < k < 5`), ordered as `(012, 013, 014, 023, 024, 034)`. -/
abbrev OneStart5 := Bool × Bool × Bool × Bool × Bool × Bool

/-- Decode a 6-bit `OneStart5` vector into a ternary relation on `Fin 5`. -/
def OneStart5.rel (t : OneStart5) (i j k : Fin 5) : Prop :=
  if i = 0 then
    if j = 1 then
      if k = 2 then t.1 = true
      else if k = 3 then t.2.1 = true
      else if k = 4 then t.2.2.1 = true
      else False
    else if j = 2 then
      if k = 3 then t.2.2.2.1 = true
      else if k = 4 then t.2.2.2.2.1 = true
      else False
    else if j = 3 then
      if k = 4 then t.2.2.2.2.2 = true
      else False
    else False
  else False

/-- Decidable `top_down` closure predicate for a 6-bit one-start table on `Fin 5`. -/
def OneStart5.isClosed (t : OneStart5) : Bool :=
  (!t.2.2.1 || (t.2.1 && t.1)) &&
  (!t.2.1 || t.1) &&
  (!t.2.2.2.2.1 || t.2.2.2.1)

/-- Crossing-roof predicate on `OneStart5`: `(0, 1, 3)` and `(0, 2, 4)` hold, while `(0, 1, 4)`
fails. -/
def OneStart5.isCrossing (t : OneStart5) : Bool :=
  t.2.1 && t.2.2.2.2.1 && !t.2.2.1

/-- `OneStart5.rel t` is always one-start at `0` and order-valid. -/
theorem oneStart5_oneStart_and_orderValid (t : OneStart5) :
    OneStart (0 : Fin 5) t.rel ∧ OrderValid t.rel := by
  constructor
  · intro x y z h
    by_cases hx : x = 0
    · exact hx
    · simp [OneStart5.rel, hx] at h
  · intro x y z h
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [OneStart5.rel] at h ⊢

/-- Equivalence between `OneStart5.isClosed t = true` and `FourLawsClosed t.rel`. -/
theorem oneStart5_isClosed_iff (t : OneStart5) :
    t.isClosed = true ↔ FourLawsClosed t.rel := by
  rcases oneStart5_oneStart_and_orderValid t with ⟨h1, hord⟩
  rw [oneStart_fourLawsClosed_iff h1]
  rcases t with ⟨b1, b2, b3, b4, b5, b6⟩
  constructor
  · intro h
    refine ⟨hord, fun x y z w hxyz hyw hwz => ?_⟩
    fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;>
      simp [OneStart5.rel, OneStart5.isClosed] at h hxyz hyw hwz ⊢
    all_goals cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
      simp_all
  · rintro ⟨_, htd⟩
    have h43 : b3 = true → b2 = true := fun hb3 => by
      simpa [OneStart5.rel] using htd 0 1 4 3 (by simp [OneStart5.rel, hb3]) (by decide) (by decide)
    have h42 : b3 = true → b1 = true := fun hb3 => by
      simpa [OneStart5.rel] using htd 0 1 4 2 (by simp [OneStart5.rel, hb3]) (by decide) (by decide)
    have h32 : b2 = true → b1 = true := fun hb2 => by
      simpa [OneStart5.rel] using htd 0 1 3 2 (by simp [OneStart5.rel, hb2]) (by decide) (by decide)
    have h243 : b5 = true → b4 = true := fun hb5 => by
      simpa [OneStart5.rel] using htd 0 2 4 3 (by simp [OneStart5.rel, hb5]) (by decide) (by decide)
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
      simp_all [OneStart5.isClosed]

/-- All 64 bit-vectors in `OneStart5`. -/
private def allOneStart5 : List OneStart5 :=
  [false, true].flatMap fun b1 =>
  [false, true].flatMap fun b2 =>
  [false, true].flatMap fun b3 =>
  [false, true].flatMap fun b4 =>
  [false, true].flatMap fun b5 =>
  [false, true].map fun b6 =>
    (b1, b2, b3, b4, b5, b6)

/-- Exact count of `FourLawsClosed` one-start tables on `Fin 5`: `24 = 4 × 3 × 2`
(4 downward-closed roof sets for middle `1`, 3 for middle `2`, 2 for middle `3`). -/
theorem oneStart5_closed_count :
    (allOneStart5.filter OneStart5.isClosed).length = 24 := by
  decide

/-- Exact count of `FourLawsClosed` one-start crossing-roof tables on `Fin 5`: **2**
(differing solely on whether `(0, 3, 4)` holds). -/
theorem oneStart5_crossing_count :
    (allOneStart5.filter fun t => t.isClosed && t.isCrossing).length = 2 := by
  decide

/-- Explicit list of the two `FourLawsClosed` crossing-roof one-start tables on `Fin 5`:
- `(true, true, false, true, true, false)`: `{(0,1,2), (0,1,3), (0,2,3), (0,2,4)}`
- `(true, true, false, true, true, true)`:  `{(0,1,2), (0,1,3), (0,2,3), (0,2,4), (0,3,4)}` -/
theorem oneStart5_crossing_list :
    (allOneStart5.filter fun t => t.isClosed && t.isCrossing) =
      [(true, true, false, true, true, false),
       (true, true, false, true, true, true)] := by
  decide


/-! ## 2. Formalization and scope audit of A-R1484's `[hand]` bullets (any well-order `Ω`) -/

section HandBullets

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **A-R1484 `[hand]` bullet 1 (audited & formalized for any well-order `Ω`):**
If `T a b d` holds and `¬ T a b e` for `d < e`, then the **least non-roof**
`M = min {z | b < z ∧ ¬ T a b z}` is a successor `w ⋖ M` (`d ≤ w < M ≤ e`), and its predecessor
`w` is the **greatest roof** of `(a, b)` (`T a b w ∧ ¬ T a b M`).

*Scope note:* It is the least non-roof `M`—not the greatest roof `w`—that is ruled out from being
a limit by this argument. -/
theorem least_nonroof_is_succ {a b d e : Ω}
    (habd : T a b d) (hde : d < e) (hnot : ¬ T a b e) :
    ∃ w M : Ω, d ≤ w ∧ w ⋖ M ∧ M ≤ e ∧ T a b w ∧ ¬ T a b M ∧
      (∀ z, b < z → z < M → T a b z) := by
  have hab : a < b := ((unfold_T a b d).mp habd).1
  have hbd : b < d := ((unfold_T a b d).mp habd).2.1
  let S : Set Ω := {z | b < z ∧ ¬ T a b z}
  have hex : S.Nonempty := ⟨e, hbd.trans hde, hnot⟩
  let M := WellFounded.min wellFounded_lt S hex
  have hM_mem : b < M ∧ ¬ T a b M := WellFounded.min_mem wellFounded_lt S hex
  have hM_min : ∀ z, b < z ∧ ¬ T a b z → ¬ z < M := fun z hz =>
    WellFounded.not_lt_min wellFounded_lt S hz
  have hM_le_e : M ≤ e := not_lt.mp (hM_min e ⟨hbd.trans hde, hnot⟩)
  have hbelow : ∀ z, b < z → z < M → T a b z := by
    intro z hbz hzM
    by_contra hzn
    exact hM_min z ⟨hbz, hzn⟩ hzM
  have hd_lt_M : d < M := by
    by_contra h
    push Not at h
    rcases h.eq_or_lt with rfl | hMd
    · exact hM_mem.2 habd
    · exact hM_mem.2 (top_down habd hM_mem.1 hMd)
  have hnot_lim : ¬ (∀ u < M, ∃ v, u < v ∧ v < M) := by
    intro hlim
    apply hM_mem.2
    refine (unfold_T a b M).mpr ⟨hab, hM_mem.1, fun F hF => ?_⟩
    by_cases hne : F.Nonempty
    · let m := F.max' hne
      have hm_lt : m < M := hF m (Finset.max'_mem F hne)
      let u := max d m
      have hu_lt : u < M := max_lt hd_lt_M hm_lt
      obtain ⟨v, huv, hvM⟩ := hlim u hu_lt
      have hbv : b < v := hbd.trans ((le_max_left d m).trans_lt huv)
      have hTabv : T a b v := hbelow v hbv hvM
      obtain ⟨_, _, resp⟩ := (unfold_T a b v).mp hTabv
      obtain ⟨f, hm, hfix, hpin, hbd', hkeep⟩ := resp F (fun z hz =>
        ((Finset.le_max' F z hz).trans (le_max_right d m)).trans_lt huv)
      refine ⟨f, hm, hfix, hpin, hbd', fun x hx y hy z hz hT => ?_⟩
      have hzv : z < v := ((Finset.le_max' F z hz).trans (le_max_right d m)).trans_lt huv
      have hout := hkeep x hx y hy z hz ⟨hzv, hT.2⟩
      exact ⟨hout.1.trans hvM, hout.2⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨id, by simp, by simp, by simp, by simp, by simp⟩
  push Not at hnot_lim
  obtain ⟨w, hwM, hw_max⟩ := hnot_lim
  have hw_cov : w ⋖ M := ⟨hwM, fun z hwz hzM => not_le.mpr hzM (hw_max z hwz)⟩
  have hdw : d ≤ w := not_lt.mp fun hwd => not_le.mpr hd_lt_M (hw_max d hwd)
  have hTabw : T a b w := hbelow w (hbd.trans_le hdw) hwM
  exact ⟨w, M, hdw, hw_cov, hM_le_e, hTabw, hM_mem.2, hbelow⟩

/-- Any crossing-roof witness `T a b d ∧ T a c e ∧ ¬ T a b e` (`b < c < d < e`) reduces to a
crossing-roof witness `(a, b, c, w, M)` whose top non-roof `M` is the immediate successor of the
greatest roof `w` of `(a, b)`: `c < d ≤ w ⋖ M ≤ e`, `T a b w`, `T a c M`, `¬ T a b M`. -/
theorem crossing_reduces_to_succ_nonroof {a b c d e : Ω}
    (hcd : c < d) (hde : d < e)
    (habd : T a b d) (hace : T a c e) (hnot : ¬ T a b e) :
    ∃ w M : Ω, d ≤ w ∧ w ⋖ M ∧ M ≤ e ∧ T a b w ∧ T a c M ∧ ¬ T a b M := by
  obtain ⟨w, M, hdw, hwM, hMe, hTabw, hnotM, _⟩ := least_nonroof_is_succ habd hde hnot
  have hcM : c < M := (hcd.trans_le hdw).trans hwM.lt
  have hTacM : T a c M := by
    rcases hMe.eq_or_lt with rfl | hMe_lt
    · exact hace
    · exact top_down hace hcM hMe_lt
  exact ⟨w, M, hdw, hwM, hMe, hTabw, hTacM, hnotM⟩

/-- **A-R1484 `[hand]` bullet 2 (upper-bound direction, any well-order `Ω`):**
If `x < a`, `T x b u` holds for some `u ∈ F` with `b < u < M_top`, and every roof of `(x, a)` is
`≤ R`, then any responder `f` of `T a b M_top` on a finite set `F ⊇ {x, b, u}` satisfies
`T x a (f u)` and hence `f u ≤ R`. -/
theorem responder_image_le_maxRoof {x a b u R M_top : Ω}
    {F : Finset Ω} {f : Ω → Ω}
    (hxa : x < a) (huM : u < M_top) (hxbu : T x b u)
    (hR : ∀ z, T x a z → z ≤ R)
    (hxF : x ∈ F) (hbF : b ∈ F) (huF : u ∈ F)
    (hfix : ∀ z ∈ F, z < a → f z = z)
    (hpin : b ∈ F → f b = a)
    (hkeep : ∀ i ∈ F, ∀ j ∈ F, ∀ k ∈ F, k < M_top ∧ T i j k → f k < M_top ∧ T (f i) (f j) (f k)) :
    T x a (f u) ∧ f u ≤ R := by
  have hT := (hkeep x hxF b hbF u huF ⟨huM, hxbu⟩).2
  rw [hfix x hxF hxa, hpin hbF] at hT
  exact ⟨hT, hR (f u) hT⟩

/-- **A-R1484 `[hand]` bullet 2 (exact equality criterion, any well-order `Ω`):**
Under the hypotheses of `responder_image_le_maxRoof`, equality `f u = R` holds if and only if
`R ≤ f u`. -/
theorem responder_image_eq_maxRoof_of_ge {x a b u R M_top : Ω}
    {F : Finset Ω} {f : Ω → Ω}
    (hxa : x < a) (huM : u < M_top) (hxbu : T x b u)
    (hR : ∀ z, T x a z → z ≤ R)
    (hxF : x ∈ F) (hbF : b ∈ F) (huF : u ∈ F)
    (hfix : ∀ z ∈ F, z < a → f z = z)
    (hpin : b ∈ F → f b = a)
    (hkeep : ∀ i ∈ F, ∀ j ∈ F, ∀ k ∈ F, k < M_top ∧ T i j k → f k < M_top ∧ T (f i) (f j) (f k)) :
    f u = R ↔ R ≤ f u := by
  have hle := (responder_image_le_maxRoof hxa huM hxbu hR hxF hbF huF hfix hpin hkeep).2
  exact ⟨fun h => h ▸ le_rfl, fun hge => le_antisymm hle hge⟩

/-- **Tight finite-gap forcing of `f u = R` on `Ordinal.{0}`:**
If `R = a + n` is the greatest roof of `(x, a)`, `T x b (b + n)` holds with `b + n < M_top`, and
`F` contains `x` together with all `b + k` for `k ≤ n`, then every responder `f` of `T a b M_top`
on `F` is forced to satisfy `f (b + n) = a + n = R`. -/
theorem responder_image_eq_of_tight_chain {x a b M_top : O} {n : ℕ}
    {F : Finset O} {f : O → O}
    (hxa : x < a) (hbnM : b + (n : O) < M_top) (hxbu : T x b (b + (n : O)))
    (hR : ∀ z, T x a z → z ≤ a + (n : O))
    (hxF : x ∈ F) (hchain : ∀ k : ℕ, k ≤ n → b + (k : O) ∈ F)
    (hmono : ∀ i ∈ F, ∀ j ∈ F, i < j → f i < f j)
    (hfix : ∀ z ∈ F, z < a → f z = z)
    (hpin : b ∈ F → f b = a)
    (hkeep : ∀ i ∈ F, ∀ j ∈ F, ∀ k ∈ F, k < M_top ∧ T i j k → f k < M_top ∧ T (f i) (f j) (f k)) :
    f (b + (n : O)) = a + (n : O) := by
  have hbF : b ∈ F := by simpa using hchain 0 (Nat.zero_le n)
  have hbuF : b + (n : O) ∈ F := hchain n le_rfl
  have hge : ∀ k : ℕ, k ≤ n → a + (k : O) ≤ f (b + (k : O)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      exact (hpin hbF).symm.le
    | succ k ih =>
      have hk_le : k ≤ n := Nat.le_of_succ_le hk
      have hprev : a + (k : O) ≤ f (b + (k : O)) := ih hk_le
      have hlt : b + (k : O) < b + ((k + 1 : ℕ) : O) := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
        exact Order.lt_succ (b + (k : O))
      have hflt : f (b + (k : O)) < f (b + ((k + 1 : ℕ) : O)) :=
        hmono _ (hchain k hk_le) _ (hchain (k + 1) hk) hlt
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact Order.succ_le_of_lt (hprev.trans_lt hflt)
  exact (responder_image_eq_maxRoof_of_ge hxa hbnM hxbu hR hxF hbF hbuF hfix hpin hkeep).mpr
    (hge n le_rfl)

end HandBullets


/-! ## 3. Sharp structural obstructions for overlapping and crossing roofs -/

section Obstructions

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Strict gap between `b` and `c`:** if `T a b d` and `T a c e` with `b < c < d`, then
there exists `b'` with `b ⋖ b'` and `b' < c` (immediate from `TriplesNextMiddle.wide_blocks_next`). -/
theorem crossing_gap_b_c {a b c d e : Ω}
    (hbc : b < c) (hcd : c < d) (habd : T a b d) (hace : T a c e) :
    ∃ b' : Ω, b ⋖ b' ∧ b' < c := by
  obtain ⟨b', hbb', hmin⟩ := wellFounded_lt.has_min {z | b < z} ⟨c, hbc⟩
  have hcov : b ⋖ b' := ⟨hbb', fun z hbz hzb' => hmin z hbz hzb'⟩
  have hb'le : b' ≤ c := not_lt.mp (hmin c hbc)
  rcases hb'le.eq_or_lt with rfl | hb'lt
  · exact absurd hace (wide_blocks_next hcov habd hcd)
  · exact ⟨b', hcov, hb'lt⟩

/-- **Two points strictly between `a` and `b`:** if `T a b d` and `T a c e` with `b < c < d`,
then there exist `y₁ < y₂` strictly between `a` and `b`. -/
theorem crossing_two_points_between_a_b {a b c d e : Ω}
    (hbc : b < c) (hcd : c < d) (habd : T a b d) (hace : T a c e) :
    ∃ y₁ y₂ : Ω, a < y₁ ∧ y₁ < y₂ ∧ y₂ < b := by
  obtain ⟨b', hcov, hb'c⟩ := crossing_gap_b_c hbc hcd habd hace
  obtain ⟨_, hbd, resp⟩ := (unfold_T a b d).mp habd
  obtain ⟨f, hfmono, _, hfpin, hfbd, _⟩ := resp {b, b', c} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [hbd, hb'c.trans hcd, hcd])
  have hfb : f b = a := hfpin (by simp)
  have h1 : a < f b' := hfb ▸ hfmono b (by simp) b' (by simp) hcov.lt
  have h2 : f b' < f c := hfmono b' (by simp) c (by simp) hb'c
  have h3 : f c < b := hfbd c (by simp)
  exact ⟨f b', f c, h1, h2, h3⟩

/-- **Ordinal lower bound `a + 3 ≤ b`:** in `Ordinal.{0}`, any overlapping roofs
`T a b d ∧ T a c e` (`b < c < d`) satisfy `a + 3 ≤ b`. -/
theorem crossing_ordinal_a_add_three_le_b {a b c d e : O}
    (hbc : b < c) (hcd : c < d) (habd : T a b d) (hace : T a c e) :
    a + 3 ≤ b := by
  obtain ⟨y₁, y₂, hay₁, hy₁y₂, hy₂b⟩ := crossing_two_points_between_a_b hbc hcd habd hace
  have h1 : a + 1 ≤ y₁ := Order.succ_le_of_lt hay₁
  have h2 : a + 2 ≤ y₂ := by
    have : a + 1 + 1 ≤ y₂ := Order.succ_le_of_lt (h1.trans_lt hy₁y₂)
    simpa [add_assoc, show (1 : O) + 1 = 2 by norm_num] using this
  have h3 : a + 2 + 1 ≤ b := Order.succ_le_of_lt (h2.trans_lt hy₂b)
  simpa [add_assoc, show (2 : O) + 1 = 3 by norm_num] using h3

/-- **Unique tight finite-offset window at `b = a + 3`:** in `Ordinal.{0}`, if `b = a + 3`,
`b < c < d`, `T a b d`, and `T a c e`, then `c = a + 5`, `d = a + 6`, and `¬ T a (a + 3) (a + 7)`
(so `(a, a+3, a+5, a+6, a+7)` is the unique tightest finite-offset crossing-roof candidate). -/
theorem crossing_tight_offset_three {a c d e : O}
    (hbc : a + 3 < c) (hcd : c < d) (habd : T a (a + 3) d) (hace : T a c e) :
    c = a + 5 ∧ d = a + 6 ∧ ¬ T a (a + 3) (a + 7) := by
  obtain ⟨b', hcov, hb'c⟩ := crossing_gap_b_c hbc hcd habd hace
  have hd_le : d ≤ a + 6 := by
    by_contra h
    push Not at h
    have h6 : a + ((2 * 3 : ℕ) : O) < d := by simpa using h
    have h3 : T a (a + ((3 : ℕ) : O)) d := by simpa using habd
    exact not_T_add_nat_of_gt a 3 h6 h3
  have hb'_ge : a + 4 ≤ b' := by
    have : a + 3 + 1 ≤ b' := Order.succ_le_of_lt hcov.lt
    simpa [add_assoc, show (3 : O) + 1 = 4 by norm_num] using this
  have hc_ge : a + 5 ≤ c := by
    have : a + 4 + 1 ≤ c := Order.succ_le_of_lt (hb'_ge.trans_lt hb'c)
    simpa [add_assoc, show (4 : O) + 1 = 5 by norm_num] using this
  have hd_ge : a + 6 ≤ d := by
    have : a + 5 + 1 ≤ d := Order.succ_le_of_lt (hc_ge.trans_lt hcd)
    simpa [add_assoc, show (5 : O) + 1 = 6 by norm_num] using this
  have hd_eq : d = a + 6 := le_antisymm hd_le hd_ge
  have hc_le : c ≤ a + 5 := by
    have hlt : c < a + 5 + 1 := by
      simpa [add_assoc, show (5 : O) + 1 = 6 by norm_num, hd_eq] using hcd
    exact Order.le_of_lt_succ hlt
  have hc_eq : c = a + 5 := le_antisymm hc_le hc_ge
  have hnot7 : ¬ T a (a + 3) (a + 7) := by
    intro h7
    have h67 : a + ((2 * 3 : ℕ) : O) < a + 7 := by
      have : a + 6 < a + 6 + 1 := Order.lt_succ (a + 6)
      simpa [add_assoc, show (6 : O) + 1 = 7 by norm_num] using this
    exact not_T_add_nat_of_gt a 3 h67 (by simpa using h7)
  exact ⟨hc_eq, hd_eq, hnot7⟩

/-- **Cofinal triples crossing `a`:** if `T a b d` and `T a c e` with `b < c < d < e`, then
for every `p < a`, there exist `p < x < y < a < z < c` with `T x y z`. -/
theorem crossing_cofinal_across_a {a b c d e : Ω}
    (hbc : b < c) (hcd : c < d) (hde : d < e) (habd : T a b d) (hace : T a c e) :
    ∀ p < a, ∃ x y z : Ω, p < x ∧ x < y ∧ y < a ∧ a < z ∧ z < c ∧ T x y z := by
  intro p hpa
  have hab : a < b := ((unfold_T a b d).mp habd).1
  obtain ⟨ac, ce, resp⟩ := (unfold_T a c e).mp hace
  obtain ⟨f, hfmono, hffix, hfpin, hfbd, hfkeep⟩ := resp {p, a, b, c, d} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    exacts [(hpa.trans ac).trans ce, ac.trans ce, hbc.trans ce, ce, hde])
  have hfp : f p = p := hffix p (by simp) hpa
  have hfc : f c = a := hfpin (by simp)
  have hpx : p < f a := hfp ▸ hfmono p (by simp) a (by simp) hpa
  have hxy : f a < f b := hfmono a (by simp) b (by simp) hab
  have hya : f b < a := hfc ▸ hfmono b (by simp) c (by simp) hbc
  have haz : a < f d := hfc ▸ hfmono c (by simp) d (by simp) hcd
  have hzc : f d < c := hfbd d (by simp)
  have hT : T (f a) (f b) (f d) :=
    (hfkeep a (by simp) b (by simp) d (by simp) ⟨hde, habd⟩).2
  exact ⟨f a, f b, f d, hpx, hxy, hya, haz, hzc, hT⟩

/-- **Cofinal two-roof triples at middle `a`:** if `T a b d` and `T a c e` with `b < c < d`,
then for every `p < a`, there exist `p < x < a < y₁ < y₂ < b` with `T x a y₂` (and hence
`T x a y₁` by `top_down`). -/
theorem crossing_cofinal_two_roofs_at_a {a b c d e : Ω}
    (hbc : b < c) (hcd : c < d) (habd : T a b d) (hace : T a c e) :
    ∀ p < a, ∃ x y₁ y₂ : Ω, p < x ∧ x < a ∧ a < y₁ ∧ y₁ < y₂ ∧ y₂ < b ∧ T x a y₂ := by
  intro p hpa
  obtain ⟨b', hcov, hb'c⟩ := crossing_gap_b_c hbc hcd habd hace
  have habc : T a b c := top_down habd hbc hcd
  obtain ⟨hab, hbd, resp⟩ := (unfold_T a b d).mp habd
  obtain ⟨f, hfmono, hffix, hfpin, hfbd, hfkeep⟩ := resp {p, a, b, b', c} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    exacts [(hpa.trans hab).trans hbd, hab.trans hbd, hbd, hb'c.trans hcd, hcd])
  have hfp : f p = p := hffix p (by simp) hpa
  have hfb : f b = a := hfpin (by simp)
  have hpx : p < f a := hfp ▸ hfmono p (by simp) a (by simp) hpa
  have hxa : f a < a := hfb ▸ hfmono a (by simp) b (by simp) hab
  have hay1 : a < f b' := hfb ▸ hfmono b (by simp) b' (by simp) hcov.lt
  have hy12 : f b' < f c := hfmono b' (by simp) c (by simp) hb'c
  have hy2b : f c < b := hfbd c (by simp)
  have hT : T (f a) (f b) (f c) :=
    (hfkeep a (by simp) b (by simp) c (by simp) ⟨hcd, habc⟩).2
  rw [hfb] at hT
  exact ⟨f a, f b', f c, hpx, hxa, hay1, hy12, hy2b, hT⟩

/-- **Interval barrier above the greatest roof:** if `T a b w` and `¬ T a b M` with `b < M`,
then no triple `T u v z` can have `a < u`, `b < v ≤ w`, and `M ≤ z` (in particular, no triple
starting in `[b, w]` with middle `≤ w` reaches `M` or above). -/
theorem crossing_no_triple_from_interval_to_ge_M {a b w M u v z : Ω}
    (hbM : b < M) (hTabw : T a b w) (hnotM : ¬ T a b M)
    (hau : a < u) (hbv : b < v) (hvw : v ≤ w) (hMz : M ≤ z) :
    ¬ T u v z := by
  intro huvz
  have hTabv : T a b v := by
    rcases hvw.eq_or_lt with rfl | hvw_lt
    · exact hTabw
    · exact top_down hTabw hbv hvw_lt
  have hTabz : T a b z := incoming huvz hau hTabv
  have hTabM : T a b M := by
    rcases hMz.eq_or_lt with rfl | hMz_lt
    · exact hTabz
    · exact top_down hTabz hbM hMz_lt
  exact hnotM hTabM

/-- **Cofinal crossing base (`CrossBase a`):** `a` is non-minimal and triples `T x y z` with
`x < y < a < z` occur with `x` cofinal below `a`. Strictly strengthens `LimitRoof a`. -/
def CrossBase (a : Ω) : Prop :=
  (∃ z, z < a) ∧ ∀ p < a, ∃ x y z, p < x ∧ x < y ∧ y < a ∧ a < z ∧ T x y z

/-- Every `CrossBase a` is a `LimitRoof a`. -/
theorem limitRoof_of_crossBase {a : Ω} (h : CrossBase a) : LimitRoof a := by
  refine ⟨h.1, fun p hpa => ?_⟩
  obtain ⟨x, y, z, hpx, _, hya, haz, hT⟩ := h.2 p hpa
  exact ⟨x, y, hpx, top_down hT hya haz⟩

/-- Every overlapping-roof start `a` (`T a b d ∧ T a c e`, `b < c < d < e`) satisfies
`CrossBase a` (and hence `LimitRoof a`). -/
theorem crossBase_of_crossing {a b c d e : Ω}
    (hbc : b < c) (hcd : c < d) (hde : d < e) (habd : T a b d) (hace : T a c e) :
    CrossBase a := by
  refine ⟨below_start habd, fun p hpa => ?_⟩
  obtain ⟨x, y, z, hpx, hxy, hya, haz, _, hT⟩ :=
    crossing_cofinal_across_a hbc hcd hde habd hace p hpa
  exact ⟨x, y, z, hpx, hxy, hya, haz, hT⟩

/-- **Downward reflection of `CrossBase` across a two-step roof:**
if `CrossBase a`, `a ⋖ a'`, `a' < e`, and `T u a e`, then `CrossBase u`. -/
theorem crossBase_of_mid {u a a' e : Ω}
    (hcb : CrossBase a) (hcov : a ⋖ a') (ha'e : a' < e) (huae : T u a e) :
    CrossBase u := by
  refine ⟨below_start huae, fun p hpu => ?_⟩
  have hua : u < a := ((unfold_T u a e).mp huae).1
  obtain ⟨x, y, z, hpx, hxy, hya, haz, hT⟩ := hcb.2 p (hpu.trans hua)
  have ha'z : a' ≤ z := hcov.ge_of_gt haz
  have hTa' : T x y a' := by
    rcases ha'z.eq_or_lt with rfl | hlt
    · exact hT
    · exact top_down hT (hya.trans hcov.lt) hlt
  obtain ⟨_, hae, resp⟩ := (unfold_T u a e).mp huae
  obtain ⟨f, hfmono, hffix, hfpin, _, hfkeep⟩ := resp {p, x, y, a, a'} (by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [(hpu.trans hua).trans hae, (hxy.trans hya).trans hae, hya.trans hae, hae, ha'e])
  have hfp : f p = p := hffix p (by simp) hpu
  have hfa : f a = u := hfpin (by simp)
  have hTimg : T (f x) (f y) (f a') :=
    (hfkeep x (by simp) y (by simp) a' (by simp) ⟨ha'e, hTa'⟩).2
  exact ⟨f x, f y, f a',
    hfp ▸ hfmono p (by simp) x (by simp) hpx,
    hfmono x (by simp) y (by simp) hxy,
    hfa ▸ hfmono y (by simp) a (by simp) hya,
    hfa ▸ hfmono a (by simp) a' (by simp) hcov.lt,
    hTimg⟩

/-- **`CrossBase` (and `LimitRoof`) points are cofinal below any crossing-roof start `a`:**
in particular, no crossing-roof configuration can start at the least `LimitRoof` or the least
`CrossBase`. -/
theorem cofinal_crossBase_below_crossing_start {a b c d e : Ω}
    (hbc : b < c) (hcd : c < d) (hde : d < e) (habd : T a b d) (hace : T a c e) :
    ∀ p < a, ∃ x, p < x ∧ x < a ∧ CrossBase x ∧ LimitRoof x := by
  intro p hpa
  have hcb_a : CrossBase a := crossBase_of_crossing hbc hcd hde habd hace
  obtain ⟨x, y₁, y₂, hpx, hxa, hay₁, hy₁y₂, _, hxay₂⟩ :=
    crossing_cofinal_two_roofs_at_a hbc hcd habd hace p hpa
  obtain ⟨a', haa', hmin⟩ := wellFounded_lt.has_min {z | a < z} ⟨y₁, hay₁⟩
  have hcov : a ⋖ a' := ⟨haa', fun z haz hza' => hmin z haz hza'⟩
  have ha'le : a' ≤ y₁ := not_lt.mp (hmin y₁ hay₁)
  have hcb_x : CrossBase x := crossBase_of_mid hcb_a hcov (ha'le.trans_lt hy₁y₂) hxay₂
  exact ⟨x, hpx, hxa, hcb_x, limitRoof_of_crossBase hcb_x⟩

/-- **Strict lower bound above the least `LimitRoof`:** if `a₀` is the least `LimitRoof` in `Ω`,
then any crossing-roof start `a` satisfies `a₀ < a`. -/
theorem least_limitRoof_lt_crossing_start {a₀ a b c d e : Ω}
    (hlr_min : ∀ z, LimitRoof z → a₀ ≤ z)
    (hbc : b < c) (hcd : c < d) (hde : d < e) (habd : T a b d) (hace : T a c e) :
    a₀ < a := by
  obtain ⟨p, hpa⟩ := below_start habd
  obtain ⟨x, _, hxa, _, hlr_x⟩ :=
    cofinal_crossBase_below_crossing_start hbc hcd hde habd hace p hpa
  exact (hlr_min x hlr_x).trans_lt hxa

/-- **Reflection barrier at the least `CrossBase` in `Ordinal.{0}`:**
if `a` is the least `CrossBase` in `Ordinal.{0}`, then no `u < a` satisfies `T u a e` for any
`e > a + 1` (in particular `¬ T u a (a + 2)`). -/
theorem least_crossBase_no_two_roof_mid {a u e : O}
    (hcb : CrossBase a) (hmin : ∀ z, CrossBase z → a ≤ z)
    (ha1e : a + 1 < e) : ¬ T u a e := by
  intro huae
  have hua : u < a := ((unfold_T u a e).mp huae).1
  have hcov : a ⋖ a + 1 := Order.covBy_succ a
  have hcb_u : CrossBase u := crossBase_of_mid hcb hcov ha1e huae
  exact not_lt_of_ge (hmin u hcb_u) hua

/-- **Nonemptiness of `CrossBase` from a 5-point `T`-clique:**
any 5-point `T`-clique `v : Fin 5 → Ω` immediately yields `CrossBase (v 0)`. -/
theorem exists_crossBase_of_five_clique {v : Fin 5 → Ω}
    (hv : StrictMono v)
    (hclique : ∀ i j k : Fin 5, i < j → j < k → T (v i) (v j) (v k)) :
    CrossBase (v 0) :=
  crossBase_of_crossing
    (hv (by decide : (1 : Fin 5) < 2))
    (hv (by decide : (2 : Fin 5) < 3))
    (hv (by decide : (3 : Fin 5) < 4))
    (hclique 0 1 3 (by decide) (by decide))
    (hclique 0 2 4 (by decide) (by decide))

/-- **Positive existential separation criterion for `¬ T a b e` (any well-order `Ω`):**
if there exists `x < a` and `u < e` with `T x b u` while `(x, a)` has no roof strictly between
`a` and `b`, then `¬ T a b e`. -/
theorem not_T_of_start_witness_above {x a b u e : Ω}
    (hxa : x < a) (hu : u < e) (hxbu : T x b u)
    (hno : ∀ y, a < y → y < b → ¬ T x a y) :
    ¬ T a b e := by
  intro habe
  obtain ⟨hab, hbe, resp⟩ := (unfold_T a b e).mp habe
  have hbu : b < u := ((unfold_T x b u).mp hxbu).2.1
  obtain ⟨f, hfmono, hffix, hfpin, hfbd, hfkeep⟩ := resp {x, b, u} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [(hxa.trans hab).trans hbe, hbe, hu])
  have hT : T (f x) (f b) (f u) :=
    (hfkeep x (by simp) b (by simp) u (by simp) ⟨hu, hxbu⟩).2
  rw [hffix x (by simp) hxa, hfpin (by simp)] at hT
  have hafu : a < f u := (hfpin (by simp)) ▸ hfmono b (by simp) u (by simp) hbu
  have hfub : f u < b := hfbd u (by simp)
  exact hno (f u) hafu hfub hT

end Obstructions

/-! ## 4. Axiom checks -/

#print axioms oneStart_fourLawsClosed_iff
#print axioms oneStart5_isClosed_iff
#print axioms oneStart5_closed_count
#print axioms oneStart5_crossing_count
#print axioms oneStart5_crossing_list
#print axioms least_nonroof_is_succ
#print axioms crossing_reduces_to_succ_nonroof
#print axioms responder_image_le_maxRoof
#print axioms responder_image_eq_maxRoof_of_ge
#print axioms responder_image_eq_of_tight_chain
#print axioms crossing_gap_b_c
#print axioms crossing_two_points_between_a_b
#print axioms crossing_ordinal_a_add_three_le_b
#print axioms crossing_tight_offset_three
#print axioms crossing_cofinal_across_a
#print axioms crossing_cofinal_two_roofs_at_a
#print axioms crossing_no_triple_from_interval_to_ge_M
#print axioms limitRoof_of_crossBase
#print axioms crossBase_of_crossing
#print axioms crossBase_of_mid
#print axioms cofinal_crossBase_below_crossing_start
#print axioms least_limitRoof_lt_crossing_start
#print axioms least_crossBase_no_two_roof_mid
#print axioms exists_crossBase_of_five_clique
#print axioms not_T_of_start_witness_above

end LogicUnity.CrossRepo.TriplesCrossingRoofs
