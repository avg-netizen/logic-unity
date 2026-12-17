import LogicUnity.CrossRepo.RoadmapTriples
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# `TRIPLES` — Intersection/Omission Equivalence, Global `ω^ω` Barrier, First Limit-Middle Triple, and Parity Shift

Continuing `ROADMAP.md` active target `TRIPLES` (explicitly excluding the shelved 4-point clique
`(T,T,T,T)` and G35), this module proves:

1. **Exact recognition equivalence (`ROADMAP.md` "Settles [hand]"):** for any well-order `Ω` and
   any `n : ℕ`, assuming the full `n`-clique `FullTable n` occurs (which follows from an infinite
   consecutive-triple list via `RoadmapTriples.windows`), the occurring `T`-tables on `Fin n` are
   exactly the `FourLawsClosed` tables iff (a) occurring tables are closed under binary intersection
   and (b) every triple outside `fourLawsClosure D` (for order-valid demands `D`) can be omitted
   individually while realizing `D`.
2. **Global `ω^ω` barrier in `Ordinal.{0}`:** no `T`-triple in `Ordinal.{0}` crosses `ω^ω`:
   `∀ x y z, x < ω^ω → ω^ω ≤ z → ¬ T x y z`.
3. **Exact classification of `T` on `[ω^ω, ω^ω + ω + 2]`:**
   - For `ω^ω < z < ω^ω + ω`: `T x y z ↔ x = ω^ω ∧ ∃ k : ℕ, y = ω^ω + (2*k + 1) ∧ z = ω^ω + (2*k + 2)`.
   - No `T`-triple has roof `ω^ω + ω`.
   - `T (ω^ω) (ω^ω + ω) (ω^ω + ω + 1)` holds unconditionally, and is the unique `T`-triple with
     roof `ω^ω + ω + 1`.
   - `(ω^ω, ω^ω + ω, ω^ω + ω + 1)` is the exact pointwise-least limit-middle `T`-triple in
     `Ordinal.{0}` (`∀ a b c, T a b c → IsLimitLike b → ω^ω + ω ≤ b ∧ ω^ω + ω + 1 ≤ c`).
   - No `T`-triple has roof `ω^ω + ω + 2`.
4. **Induced parity shift at `ω^ω + ω`:**
   - `¬ T (ω^ω + ω) (ω^ω + ω + 1) (ω^ω + ω + 2)`
   - `T (ω^ω + ω) (ω^ω + ω + 2) (ω^ω + ω + 3)`
5. **Sharpened `Fin 4` lower bounds** for all four remaining non-clique `fourLaws`-closed tables:
   - `(T,T,F,F)` and `(T,T,T,F)`: `ω^ω + ω ≤ v 0`
   - `(T,F,T,F)` and `(T,T,T,F)`: `ω^ω + ω * 2 ≤ v 0`
   - `(F,F,T,T)`: `ω^ω ≤ v 0 ∧ ω^ω + ω + 2 < v 3`
-/

namespace LogicUnity.CrossRepo.TriplesFirstLimitMid
open LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples
open LogicUnity.CrossRepo.RoadmapTriples
open Ordinal

/-! ## 1. `TRIPLES` Recognition Equivalence (`ROADMAP.md` "Settles [hand]") -/

/-- A demand or table is order-valid if every marked triple is strictly increasing. -/
def OrderValid {α : Type*} [LinearOrder α] (D : α → α → α → Prop) : Prop :=
  ∀ x y z, D x y z → x < y ∧ y < z

/-- A ternary relation on a linear order is closed under the four known laws of `T`:
    strict order, `top_down`, `fuse_at_roof`, `fixedPair`, and `incoming`. -/
def FourLawsClosed {α : Type*} [LinearOrder α] (R : α → α → α → Prop) : Prop :=
  OrderValid R ∧
  (∀ x y z w, R x y z → y < w → w < z → R x y w) ∧
  (∀ x y z w, R x y z → R y z w → R x z w) ∧
  (∀ x y a b c, R a b c → R x y a → R x y c) ∧
  (∀ x y a b c, R a b c → x < a → R x y b → R x y c)

/-- The full strictly-increasing table on `Fin n`. -/
def FullTable (n : ℕ) (i j k : Fin n) : Prop := i < j ∧ j < k

theorem fullTable_fourLawsClosed (n : ℕ) : FourLawsClosed (FullTable n) :=
  ⟨fun _ _ _ h => h,
   fun _ _ _ _ h yw _ => ⟨h.1, yw⟩,
   fun _ _ _ _ h1 h2 => ⟨h1.1.trans h1.2, h2.2⟩,
   fun _ _ _ _ _ h1 h2 => ⟨h2.1, h2.2.trans (h1.1.trans h1.2)⟩,
   fun _ _ _ _ _ h1 _ h2 => ⟨h2.1, h2.2.trans h1.2⟩⟩

/-- Closure of a demand `D` under `FourLawsClosed` (intersection of all closed supersets). -/
def fourLawsClosure {α : Type*} [LinearOrder α] (D : α → α → α → Prop) :
    α → α → α → Prop :=
  fun x y z => ∀ R, FourLawsClosed R → (∀ a b c, D a b c → R a b c) → R x y z

theorem subset_fourLawsClosure {α : Type*} [LinearOrder α] {D : α → α → α → Prop}
    {x y z : α} (h : D x y z) : fourLawsClosure D x y z :=
  fun _ _ hsub => hsub x y z h

theorem fourLawsClosure_closed {α : Type*} [LinearOrder α] {D : α → α → α → Prop}
    (hD : OrderValid D) : FourLawsClosed (fourLawsClosure D) := by
  have hfull : FourLawsClosed (fun a b c : α => a < b ∧ b < c) :=
    ⟨fun _ _ _ h => h,
     fun _ _ _ _ h yw _ => ⟨h.1, yw⟩,
     fun _ _ _ _ h1 h2 => ⟨h1.1.trans h1.2, h2.2⟩,
     fun _ _ _ _ _ h1 h2 => ⟨h2.1, h2.2.trans (h1.1.trans h1.2)⟩,
     fun _ _ _ _ _ h1 _ h2 => ⟨h2.1, h2.2.trans h1.2⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z h
    exact h (fun a b c => a < b ∧ b < c) hfull hD
  · intro x y z w h yw wz R hR hsub
    exact hR.2.1 x y z w (h R hR hsub) yw wz
  · intro x y z w h1 h2 R hR hsub
    exact hR.2.2.1 x y z w (h1 R hR hsub) (h2 R hR hsub)
  · intro x y a b c h1 h2 R hR hsub
    exact hR.2.2.2.1 x y a b c (h1 R hR hsub) (h2 R hR hsub)
  · intro x y a b c h1 xa h2 R hR hsub
    exact hR.2.2.2.2 x y a b c (h1 R hR hsub) xa (h2 R hR hsub)

theorem fourLawsClosure_minimal {α : Type*} [LinearOrder α] {D R : α → α → α → Prop}
    (hR : FourLawsClosed R) (hsub : ∀ a b c, D a b c → R a b c) :
    ∀ x y z, fourLawsClosure D x y z → R x y z :=
  fun _ _ _ h => h R hR hsub

theorem fourLawsClosure_eq_self_iff {α : Type*} [LinearOrder α] {R : α → α → α → Prop}
    (hord : OrderValid R) :
    fourLawsClosure R = R ↔ FourLawsClosed R := by
  constructor
  · intro heq; rw [← heq]; exact fourLawsClosure_closed hord
  · intro hR
    funext x y z
    exact propext ⟨fun h => h R hR (fun _ _ _ h' => h'), subset_fourLawsClosure⟩

theorem fourLaws_of_T {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {α : Type*} [LinearOrder α] (v : α → Ω) (hv : StrictMono v) :
    FourLawsClosed (fun i j k => T (v i) (v j) (v k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z h
    obtain ⟨h1, h2, _⟩ := (unfold_T (v x) (v y) (v z)).mp h
    exact ⟨hv.lt_iff_lt.mp h1, hv.lt_iff_lt.mp h2⟩
  · intro x y z w h yw wz
    exact top_down h (hv yw) (hv wz)
  · intro x y z w h1 h2
    exact fuse_at_roof h1 h2
  · intro x y a b c h1 h2
    exact fixedPair h1 h2
  · intro x y a b c h1 xa h2
    exact incoming h1 (hv xa) h2

/-- A table `R` on `Fin n` occurs in `Ω` if some strictly increasing `v : Fin n → Ω`
    realizes `R` as the exact `T`-table on its image. -/
def Occurs (Ω : Type*) [LinearOrder Ω] [WellFoundedLT Ω] (n : ℕ)
    (R : Fin n → Fin n → Fin n → Prop) : Prop :=
  ∃ v : Fin n → Ω, StrictMono v ∧ ∀ i j k, R i j k ↔ T (v i) (v j) (v k)

theorem fourLawsClosed_of_occurs {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] {n : ℕ}
    {R : Fin n → Fin n → Fin n → Prop} (h : Occurs Ω n R) : FourLawsClosed R := by
  obtain ⟨v, hv, heq⟩ := h
  have hT := fourLaws_of_T v hv
  have hfun : R = fun i j k => T (v i) (v j) (v k) := by
    funext i j k; exact propext (heq i j k)
  rwa [hfun]

/-- An infinite consecutive-triple list supplies `FullTable n` for every `n : ℕ`. -/
theorem fullTable_occurs_of_windows {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    (X : ℕ → Ω) (inc : StrictMono X) (h : ∀ i, T (X i) (X (i + 1)) (X (i + 2)))
    (n : ℕ) : Occurs Ω n (FullTable n) := by
  have hw := windows X inc h
  refine ⟨fun i => X i.val, fun i j hij => inc hij, fun i j k => ?_⟩
  constructor
  · rintro ⟨hij, hjk⟩; exact hw i.val j.val k.val hij hjk
  · intro ht
    obtain ⟨h1, h2, _⟩ := (unfold_T _ _ _).mp ht
    exact ⟨inc.lt_iff_lt.mp h1, inc.lt_iff_lt.mp h2⟩

/-- Binary intersection closure of occurring tables on `Fin n`. -/
def IntersectionClosed (Ω : Type*) [LinearOrder Ω] [WellFoundedLT Ω] (n : ℕ) : Prop :=
  ∀ R₁ R₂, Occurs Ω n R₁ → Occurs Ω n R₂ →
    Occurs Ω n (fun i j k => R₁ i j k ∧ R₂ i j k)

/-- Individual omission property on `Fin n`: every triple outside the `fourLaws` closure
    of an order-valid demand `D` can be omitted on its own by some occurring superset of `D`. -/
def SingleOmission (Ω : Type*) [LinearOrder Ω] [WellFoundedLT Ω] (n : ℕ) : Prop :=
  ∀ D : Fin n → Fin n → Fin n → Prop, OrderValid D →
    ∀ i j k, ¬ fourLawsClosure D i j k →
      ∃ R, Occurs Ω n R ∧ (∀ a b c, D a b c → R a b c) ∧ ¬ R i j k

/-- Binary intersection closure plus `FullTable n` yields arbitrary finite-set intersections. -/
theorem occurs_iInter_of_finset {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] {n : ℕ}
    (hfull : Occurs Ω n (FullTable n))
    (hinter : IntersectionClosed Ω n)
    {ι : Type*} (s : Finset ι) (F : ι → Fin n → Fin n → Fin n → Prop)
    (hF : ∀ t ∈ s, Occurs Ω n (F t)) :
    Occurs Ω n (fun i j k => FullTable n i j k ∧ ∀ t ∈ s, F t i j k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hfull
  | @insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := ih (fun t ht => hF t (Finset.mem_insert_of_mem ht))
    have h12 := hinter (F a) (fun i j k => FullTable n i j k ∧ ∀ t ∈ s, F t i j k) h1 h2
    have heq : (fun i j k => F a i j k ∧ (FullTable n i j k ∧ ∀ t ∈ s, F t i j k)) =
        (fun i j k => FullTable n i j k ∧ ∀ t ∈ insert a s, F t i j k) := by
      funext i j k
      exact propext ⟨fun ⟨hfa, hft, hfs⟩ => ⟨hft, fun t ht => by
          rcases Finset.mem_insert.mp ht with rfl | ht'
          exacts [hfa, hfs t ht']⟩,
        fun ⟨hft, hall⟩ => ⟨hall a (Finset.mem_insert_self a s), hft,
          fun t ht => hall t (Finset.mem_insert_of_mem ht)⟩⟩
    rwa [← heq]

/-- **Exact `TRIPLES` recognition equivalence (`ROADMAP.md` "Settles [hand]"):**
    Assuming `FullTable n` occurs in `Ω`, the occurring tables on `Fin n` are exactly the
    `FourLawsClosed` tables iff occurring tables are closed under binary intersection and
    every triple outside the `fourLaws` closure of an order-valid demand can be omitted alone. -/
theorem occurs_eq_fourLawsClosed_iff {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] {n : ℕ}
    (hfull : Occurs Ω n (FullTable n)) :
    (∀ R, Occurs Ω n R ↔ FourLawsClosed R) ↔
      (IntersectionClosed Ω n ∧ SingleOmission Ω n) := by
  classical
  constructor
  · intro hall
    refine ⟨?_, ?_⟩
    · intro R₁ R₂ h1 h2
      rw [hall] at h1 h2 ⊢
      refine ⟨fun x y z h => h1.1 x y z h.1,
              fun x y z w h yw wz => ⟨h1.2.1 x y z w h.1 yw wz, h2.2.1 x y z w h.2 yw wz⟩,
              fun x y z w ha hb => ⟨h1.2.2.1 x y z w ha.1 hb.1, h2.2.2.1 x y z w ha.2 hb.2⟩,
              fun x y a b c ha hb => ⟨h1.2.2.2.1 x y a b c ha.1 hb.1, h2.2.2.2.1 x y a b c ha.2 hb.2⟩,
              fun x y a b c ha xa hb => ⟨h1.2.2.2.2 x y a b c ha.1 xa hb.1, h2.2.2.2.2 x y a b c ha.2 xa hb.2⟩⟩
    · intro D hD i j k hnot
      refine ⟨fourLawsClosure D, (hall _).mpr (fourLawsClosure_closed hD),
        fun a b c hd => subset_fourLawsClosure hd, hnot⟩
  · rintro ⟨hinter, homit⟩ R
    constructor
    · exact fourLawsClosed_of_occurs
    · intro hR
      let miss : Finset (Fin n × Fin n × Fin n) :=
        Finset.univ.filter (fun t => ¬ R t.1 t.2.1 t.2.2)
      have hchoice : ∀ t ∈ miss, ∃ S, Occurs Ω n S ∧ (∀ a b c, R a b c → S a b c) ∧ ¬ S t.1 t.2.1 t.2.2 := by
        intro t ht
        have hnotR : ¬ R t.1 t.2.1 t.2.2 := (Finset.mem_filter.mp ht).2
        have hnotCl : ¬ fourLawsClosure R t.1 t.2.1 t.2.2 := by
          rwa [(fourLawsClosure_eq_self_iff hR.1).mpr hR]
        exact homit R hR.1 t.1 t.2.1 t.2.2 hnotCl
      let F : (Fin n × Fin n × Fin n) → Fin n → Fin n → Fin n → Prop := fun t =>
        if ht : t ∈ miss then (hchoice t ht).choose else FullTable n
      have hF_occ : ∀ t ∈ miss, Occurs Ω n (F t) := by
        intro t ht; simp only [F, dif_pos ht]; exact (hchoice t ht).choose_spec.1
      have hInt := occurs_iInter_of_finset hfull hinter miss F hF_occ
      have heq : (fun i j k => FullTable n i j k ∧ ∀ t ∈ miss, F t i j k) = R := by
        funext i j k
        refine propext ⟨?_, ?_⟩
        · rintro ⟨_, hall⟩
          by_contra hnotR
          have hmem : (i, j, k) ∈ miss := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotR⟩
          have hfi := hall (i, j, k) hmem
          simp only [F, dif_pos hmem] at hfi
          exact (hchoice (i, j, k) hmem).choose_spec.2.2 hfi
        · intro hrijk
          refine ⟨hR.1 i j k hrijk, fun t ht => ?_⟩
          simp only [F, dif_pos ht]
          exact (hchoice t ht).choose_spec.2.1 i j k hrijk
      rwa [heq] at hInt

/-! ## 2. Private `< ω^ω` helpers and general `T` reflection lemmas -/

private abbrev O := Ordinal.{0}

/-- A point `x` in a linear order is limit-like if it is non-minimal and has no immediate predecessor. -/
def IsLimitLike {Ω : Type*} [LinearOrder Ω] (x : Ω) : Prop :=
  (∃ z, z < x) ∧ (∀ u < x, ∃ v, u < v ∧ v < x)

private lemma limit_like_of_T {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {a b c : Ω} (h : T a b c) : IsLimitLike a := by
  classical
  obtain ⟨ab, bc, r⟩ := (unfold_T a b c).mp h
  constructor
  · obtain ⟨f, hm, _, hpin, _, _⟩ := r {a, b} (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [ab.trans bc, bc])
    exact ⟨f a, (hm a (by simp) b (by simp) ab).trans_eq (hpin (by simp))⟩
  · intro x xa
    obtain ⟨f, hm, hfix, hpin, _, _⟩ := r {x, a, b} (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [xa.trans (ab.trans bc), ab.trans bc, bc])
    exact ⟨f a, (hfix x (by simp) xa).symm.trans_lt (hm x (by simp) a (by simp) xa),
      (hm a (by simp) b (by simp) ab).trans_eq (hpin (by simp))⟩

private lemma roof_of_chain {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {a b c d : Ω} (h1 : T a b c) (h2 : T a c d) :
    ∃ x y, x < y ∧ y < a ∧ T x y a := by
  classical
  obtain ⟨ab, bc, _⟩ := (unfold_T a b c).mp h1
  obtain ⟨_, cd, r⟩ := (unfold_T a c d).mp h2
  obtain ⟨f, hm, _, hpin, _, hkeep⟩ := r {a, b, c} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [(ab.trans bc).trans cd, bc.trans cd, cd])
  have hfc : f c = a := hpin (by simp)
  have ht : T (f a) (f b) (f c) :=
    (hkeep a (by simp) b (by simp) c (by simp) ⟨cd, h1⟩).2
  rw [hfc] at ht
  exact ⟨f a, f b, hm a (by simp) b (by simp) ab, (hm b (by simp) c (by simp) bc).trans_eq hfc, ht⟩

private lemma mid_of_two_roofs {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {a b c d : Ω} (h1 : T a b c) (h2 : T a b d) (cd : c < d) :
    ∃ x y, x < a ∧ a < y ∧ y < b ∧ T x a y := by
  classical
  obtain ⟨ab, bc, _⟩ := (unfold_T a b c).mp h1
  obtain ⟨_, bd, r⟩ := (unfold_T a b d).mp h2
  obtain ⟨f, hm, _, hpin, hbd, hkeep⟩ := r {a, b, c} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [(ab.trans bc).trans cd, bd, cd])
  have hfb : f b = a := hpin (by simp)
  have ht : T (f a) (f b) (f c) :=
    (hkeep a (by simp) b (by simp) c (by simp) ⟨cd, h1⟩).2
  rw [hfb] at ht
  exact ⟨f a, f c, (hm a (by simp) b (by simp) ab).trans_eq hfb,
    hfb ▸ hm b (by simp) c (by simp) bc, hbd c (by simp), ht⟩

private lemma omegaPow_pos (n : ℕ) : (0 : O) < (ω : O) ^ (n : O) :=
  Ordinal.opow_pos (n : O) Ordinal.omega0_pos

private lemma omegaPow_ne_zero (n : ℕ) : (ω : O) ^ (n : O) ≠ 0 :=
  ne_of_gt (omegaPow_pos n)

private lemma omegaPow_succ (n : ℕ) :
    (ω : O) ^ ((n + 1 : ℕ) : O) = (ω : O) ^ (n : O) * ω := by
  rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]

private lemma omegaPow_lt_omegaPow_of_lt {n m : ℕ} (h : n < m) :
    (ω : O) ^ (n : O) < (ω : O) ^ (m : O) :=
  (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Nat.cast_lt.mpr h)

private lemma omegaPow_le_omegaPow_of_le {n m : ℕ} (h : n ≤ m) :
    (ω : O) ^ (n : O) ≤ (ω : O) ^ (m : O) :=
  Ordinal.opow_le_opow_right Ordinal.omega0_pos (Nat.cast_le.mpr h)

private lemma omegaPow_lt_omega_pow_omega (n : ℕ) :
    (ω : O) ^ (n : O) < (ω : O) ^ (ω : O) :=
  (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Ordinal.natCast_lt_omega0 n)

private lemma omegaPow_mul_nat_lt_succ (n M : ℕ) :
    (ω : O) ^ (n : O) * (M : O) < (ω : O) ^ ((n + 1 : ℕ) : O) := by
  rw [omegaPow_succ]
  exact (mul_lt_mul_iff_right₀ (omegaPow_pos n)).mpr (Ordinal.natCast_lt_omega0 M)

private lemma omegaPow_dvd_of_le {n m : ℕ} (h : n ≤ m) :
    (ω : O) ^ (n : O) ∣ (ω : O) ^ (m : O) := by
  refine ⟨(ω : O) ^ ((m - n : ℕ) : O), ?_⟩
  rw [← Ordinal.opow_add]
  congr 1; norm_cast; omega

private lemma dvd_add_iff_right {d a b : O} (ha : d ∣ a) : d ∣ a + b ↔ d ∣ b := by
  by_cases hd0 : d = 0
  · subst hd0; rcases ha with ⟨q, rfl⟩; simp
  rcases ha with ⟨q, rfl⟩
  have hd : 0 < d := pos_iff_ne_zero.mpr hd0
  constructor
  · rintro ⟨r, hr⟩
    have hle : q ≤ r := by
      by_contra! hlt
      exact not_lt_of_ge le_self_add (hr ▸ (mul_lt_mul_iff_right₀ hd).mpr hlt)
    refine ⟨r - q, ?_⟩
    have h := congrArg (fun x => x - d * q) hr
    rw [Ordinal.add_sub_cancel, ← Ordinal.mul_sub] at h
    exact h
  · rintro ⟨r, rfl⟩; exact ⟨q + r, by rw [mul_add]⟩

private lemma not_omega_dvd_of_add_nat_pos {a : O} {k : ℕ} (ha : (ω : O) ∣ a) (hk : 0 < k) :
    ¬ (ω : O) ∣ a + (k : O) := by
  rw [dvd_add_iff_right ha]
  rintro ⟨q, hq⟩
  rcases eq_or_ne q 0 with rfl | hq0
  · simp at hq; omega
  · have hge : (ω : O) ≤ (ω : O) * q := by
      simpa using mul_le_mul_right (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hq0)) (ω : O)
    rw [← hq] at hge
    exact not_lt_of_ge hge (Ordinal.natCast_lt_omega0 k)

private lemma eq_of_add_nat_eq_of_omega_dvd {a₁ a₂ : O} {k₁ k₂ : ℕ}
    (h₁ : (ω : O) ∣ a₁) (h₂ : (ω : O) ∣ a₂)
    (heq : a₁ + (k₁ : O) = a₂ + (k₂ : O)) : a₁ = a₂ ∧ k₁ = k₂ := by
  rcases h₁ with ⟨q₁, rfl⟩
  rcases h₂ with ⟨q₂, rfl⟩
  have h1 : (ω * q₁ + k₁) / ω = q₁ := by
    rw [Ordinal.mul_add_div _ Ordinal.omega0_ne_zero,
      Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 k₁), add_zero]
  have h2 : (ω * q₂ + k₂) / ω = q₂ := by
    rw [Ordinal.mul_add_div _ Ordinal.omega0_ne_zero,
      Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 k₂), add_zero]
  have hq : q₁ = q₂ := by rw [← h1, ← h2, heq]
  subst hq
  exact ⟨rfl, Nat.cast_injective (add_left_cancel heq)⟩

private lemma not_omegaPow_dvd_between {n : ℕ} {q b : O}
    (h1 : (ω : O) ^ (n : O) * q < b) (h2 : b < (ω : O) ^ (n : O) * (q + 1)) :
    ¬ (ω : O) ^ (n : O) ∣ b := by
  rintro ⟨r, rfl⟩
  have hd : 0 < (ω : O) ^ (n : O) := omegaPow_pos n
  have hqr : q < r := (mul_lt_mul_iff_right₀ hd).mp h1
  have hrq : r < q + 1 := (mul_lt_mul_iff_right₀ hd).mp h2
  rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at hrq
  exact not_lt_of_ge hrq hqr

private lemma omega_dvd_of_limit_like {a : O} (hlim : ∀ x < a, ∃ y, x < y ∧ y < a) : (ω : O) ∣ a := by
  refine ⟨a / ω, ?_⟩
  have hmod : a % ω = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp (Ordinal.mod_lt a Ordinal.omega0_ne_zero)
    have hk0 : 0 < k := by
      by_contra! h0; have hk0' : k = 0 := by omega
      subst hk0'; simp only [Nat.cast_zero] at hk; exact hne hk
    have ha_eq : a = ω * (a / ω) + (k : O) := by
      have h := (Ordinal.div_add_mod a ω).symm; rwa [hk] at h
    have hpred : ω * (a / ω) + ((k - 1 : ℕ) : O) < a := by
      conv_rhs => rw [ha_eq]
      exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (by omega))
    obtain ⟨y, hy1, hy2⟩ := hlim _ hpred
    have hs : Order.succ (ω * (a / ω) + ((k - 1 : ℕ) : O)) ≤ y := Order.succ_le_of_lt hy1
    rw [Order.succ_eq_add_one, add_assoc] at hs
    have heq : ((k - 1 : ℕ) : O) + 1 = (k : O) := by norm_cast; omega
    rw [heq, ← ha_eq] at hs
    exact not_lt_of_ge hs hy2
  have h := (Ordinal.div_add_mod a ω).symm
  rwa [hmod, add_zero] at h

private def exactPowDeg (a : O) (n : ℕ) : Prop :=
  1 ≤ n ∧ 0 < a ∧ (ω : O) ^ (n : O) ∣ a ∧ ¬ (ω : O) ^ ((n + 1 : ℕ) : O) ∣ a

private lemma omega_dvd_of_exactPowDeg {a : O} {n : ℕ} (h : exactPowDeg a n) : (ω : O) ∣ a :=
  dvd_trans (by simpa using omegaPow_dvd_of_le h.1) h.2.2.1

private lemma lt_omega_pow_omega_iff {a : O} :
    a < (ω : O) ^ (ω : O) ↔ ∃ m : ℕ, a < (ω : O) ^ (m : O) := by
  constructor
  · intro ha
    have hnorm := Ordinal.isNormal_opow Ordinal.one_lt_omega0
    obtain ⟨i, hi, hai⟩ := (hnorm.lt_iff_exists_lt Ordinal.isSuccLimit_omega0).mp ha
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hi
    exact ⟨m, hai⟩
  · rintro ⟨m, hm⟩; exact hm.trans (omegaPow_lt_omega_pow_omega m)

private lemma exactPowDeg_unique {a : O} {n m : ℕ}
    (hn : exactPowDeg a n) (hm : exactPowDeg a m) : n = m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hn.2.2.2 (dvd_trans (omegaPow_dvd_of_le (Nat.succ_le_of_lt hlt)) hm.2.2.1)
  · exact hm.2.2.2 (dvd_trans (omegaPow_dvd_of_le (Nat.succ_le_of_lt hgt)) hn.2.2.1)

private lemma exists_exactPowDeg {a : O} (ha0 : 0 < a) (ha : a < (ω : O) ^ (ω : O)) (hdvd : (ω : O) ∣ a) :
    ∃ n : ℕ, exactPowDeg a n := by
  classical
  have hex_not : ∃ m : ℕ, ¬ (ω : O) ^ (m : O) ∣ a := by
    obtain ⟨m, hm⟩ := lt_omega_pow_omega_iff.mp ha
    refine ⟨m, ?_⟩
    rintro ⟨q, rfl⟩
    rcases eq_or_ne q 0 with rfl | hq0
    · simp at ha0
    · have hge : (ω : O) ^ (m : O) ≤ (ω : O) ^ (m : O) * q :=
        (mul_one _).symm.trans_le (mul_le_mul_right (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hq0)) _)
      exact not_lt_of_ge hge hm
  let m := Nat.find hex_not
  have hm_spec : ¬ (ω : O) ^ (m : O) ∣ a := Nat.find_spec hex_not
  have hm_ge2 : 2 ≤ m := by
    by_contra! hlt
    rcases (by omega : m = 0 ∨ m = 1) with hm0 | hm1
    · rw [hm0] at hm_spec; exact hm_spec (by simp)
    · rw [hm1] at hm_spec; exact hm_spec (by simpa using hdvd)
  refine ⟨m - 1, by omega, ha0, not_not.mp (Nat.find_min hex_not (by omega)), ?_⟩
  have heq : m - 1 + 1 = m := by omega
  rwa [heq]

private lemma exactPowDeg_omegaPow {n : ℕ} (hn : 1 ≤ n) :
    exactPowDeg ((ω : O) ^ (n : O)) n := by
  refine ⟨hn, omegaPow_pos n, dvd_refl _, ?_⟩
  rintro ⟨q, hq⟩
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [mul_zero] at hq; exact omegaPow_ne_zero n hq
  · have hge : (ω : O) ^ ((n + 1 : ℕ) : O) ≤ (ω : O) ^ ((n + 1 : ℕ) : O) * q := by
      simpa using mul_le_mul_right (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hq0)) _
    rw [← hq] at hge
    exact not_lt_of_ge hge (omegaPow_lt_omegaPow_of_lt (Nat.lt_succ_self n))

private lemma add_nat_lt_iff {a : O} {j k : ℕ} :
    a + (j : O) < a + (k : O) ↔ j < k := by
  rw [add_lt_add_iff_left, Nat.cast_lt]

private lemma add_nat_ne_of_ne {a : O} {j k : ℕ} (h : j ≠ k) :
    a + (j : O) ≠ a + (k : O) := by
  rcases lt_or_gt_of_ne h with hl | hg
  · exact ne_of_lt (add_nat_lt_iff.mpr hl)
  · exact ne_of_gt (add_nat_lt_iff.mpr hg)

private lemma lt_add_nat_iff {a : O} {k : ℕ} {x : O} :
    x < a + (k : O) ↔ x < a ∨ ∃ j : ℕ, j < k ∧ x = a + (j : O) := by
  constructor
  · intro h
    by_cases hx : x < a
    · exact Or.inl hx
    · push Not at hx; right
      have hsub : x - a < (k : O) := by
        by_contra! hge
        have : a + (k : O) ≤ a + (x - a) := (add_le_add_iff_left a).mpr hge
        rw [Ordinal.add_sub_cancel_of_le hx] at this
        exact not_lt_of_ge this h
      obtain ⟨j, hj⟩ := Ordinal.lt_omega0.mp (hsub.trans (Ordinal.natCast_lt_omega0 k))
      refine ⟨j, ?_, by rw [← hj, Ordinal.add_sub_cancel_of_le hx]⟩
      rw [hj] at hsub; exact Nat.cast_lt.mp hsub
  · rintro (hx | ⟨j, hj, rfl⟩)
    · exact hx.trans_le le_self_add
    · exact add_nat_lt_iff.mpr hj

private lemma exactPowDeg_cofinal {a : O} {n : ℕ} (h : exactPowDeg a n) (F : Finset O) :
    ∃ prev b : O,
      prev < b ∧ b < a ∧
      (prev = 0 ∨ ((ω : O) ^ (n : O) ∣ prev ∧ a = prev + (ω : O) ^ (n : O))) ∧
      (a = prev + (ω : O) ^ (n : O)) ∧
      (∀ x ∈ F, x < a → x < b) ∧
      (∀ j : ℕ, b + (j : O) < a) ∧
      (1 < n → exactPowDeg b (n - 1)) := by
  classical
  obtain ⟨hn1, ha0, ⟨p, hp⟩, hndvd⟩ := h
  have hp_not_dvd : ¬ (ω : O) ∣ p := by
    rintro ⟨q, rfl⟩; apply hndvd; exact ⟨q, by rw [omegaPow_succ, mul_assoc, hp]⟩
  have hp_mod_pos : 0 < p % ω := by
    by_contra! h0
    have hz : p % ω = 0 := le_antisymm h0 zero_le
    exact hp_not_dvd ⟨p / ω, by have := (Ordinal.div_add_mod p ω).symm; rwa [hz, add_zero] at this⟩
  obtain ⟨kp, hkp⟩ := Ordinal.lt_omega0.mp (Ordinal.mod_lt p Ordinal.omega0_ne_zero)
  have hkp_pos : 0 < kp := by
    by_contra! h0; have hkp0 : kp = 0 := by omega
    rw [hkp0, Nat.cast_zero] at hkp; exact ne_of_gt hp_mod_pos hkp
  let q : O := ω * (p / ω) + ((kp - 1 : ℕ) : O)
  have hp_eq : p = q + 1 := by
    have h := (Ordinal.div_add_mod p ω).symm; rw [hkp] at h; rw [h]
    simp only [q, add_assoc]; congr 1; norm_cast; omega
  let prev : O := (ω : O) ^ (n : O) * q
  have ha_eq : a = prev + (ω : O) ^ (n : O) := by rw [hp, hp_eq, mul_add, mul_one]
  let G := F.filter (fun x => prev ≤ x ∧ x < a)
  have hex_M : ∀ x ∈ G, ∃ m : ℕ, x < prev + (ω : O) ^ ((n - 1 : ℕ) : O) * (m : O) := by
    intro x hx
    have ⟨hge, hlt⟩ := (Finset.mem_filter.mp hx).2
    have hsub : x - prev < (ω : O) ^ (n : O) := by
      by_contra! hge'
      have := (add_le_add_iff_left prev).mpr hge'
      rw [Ordinal.add_sub_cancel_of_le hge, ← ha_eq] at this
      exact not_lt_of_ge this hlt
    have heq_n : (ω : O) ^ (n : O) = (ω : O) ^ ((n - 1 : ℕ) : O) * ω := by
      have h0 := omegaPow_succ (n - 1)
      have hn' : n - 1 + 1 = n := by omega
      rwa [hn'] at h0
    rw [heq_n] at hsub
    obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt (omegaPow_ne_zero (n - 1))).mp hsub)
    refine ⟨m + 1, ?_⟩
    have hle : x - prev < (ω : O) ^ ((n - 1 : ℕ) : O) * ((m + 1 : ℕ) : O) := by
      rw [Ordinal.lt_mul_iff_div_lt (omegaPow_ne_zero (n - 1)), hm]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self m)
    have hadd := (add_lt_add_iff_left prev).mpr hle
    rwa [Ordinal.add_sub_cancel_of_le hge] at hadd
  let M : ℕ := max 1 (G.sup (fun x =>
    if hx : ∃ m : ℕ, x < prev + (ω : O) ^ ((n - 1 : ℕ) : O) * (m : O) then hx.choose else 1))
  have hM1 : 1 ≤ M := le_max_left _ _
  let b : O := prev + (ω : O) ^ ((n - 1 : ℕ) : O) * (M : O)
  have hprev_lt_b : prev < b :=
    lt_add_of_pos_right prev (mul_pos (omegaPow_pos (n - 1)) (by exact_mod_cast (by omega : 0 < M)))
  have hb_lt_a : b < a := by
    rw [ha_eq]
    have h1 := omegaPow_mul_nat_lt_succ (n - 1) M
    have hn' : n - 1 + 1 = n := by omega
    rw [hn'] at h1
    exact (add_lt_add_iff_left prev).mpr h1
  refine ⟨prev, b, hprev_lt_b, hb_lt_a, Or.inr ⟨⟨q, rfl⟩, ha_eq⟩, ha_eq, ?_, ?_, ?_⟩
  · intro x hx hlt
    by_cases hge : prev ≤ x
    · have hxG : x ∈ G := Finset.mem_filter.mpr ⟨hx, hge, hlt⟩
      have hxm := hex_M x hxG
      have hle_sup := Finset.le_sup (f := fun x =>
        if hx : ∃ m : ℕ, x < prev + (ω : O) ^ ((n - 1 : ℕ) : O) * (m : O) then hx.choose else 1) hxG
      have hleM : hxm.choose ≤ M := by
        have h1 : (if hx : ∃ m : ℕ, x < prev + (ω : O) ^ ((n - 1 : ℕ) : O) * (m : O) then hx.choose else 1) ≤
            G.sup (fun x => if hx : ∃ m : ℕ, x < prev + (ω : O) ^ ((n - 1 : ℕ) : O) * (m : O) then hx.choose else 1) :=
          hle_sup
        rw [dif_pos hxm] at h1; exact h1.trans (le_max_right _ _)
      exact hxm.choose_spec.trans_le
        ((add_le_add_iff_left prev).mpr (mul_le_mul_right (Nat.cast_le.mpr hleM) _))
    · push Not at hge; exact hge.trans hprev_lt_b
  · intro j
    rw [ha_eq]
    by_cases h1n : n = 1
    · subst h1n
      simp only [Nat.sub_self, Nat.cast_zero, Ordinal.opow_zero, one_mul, Nat.cast_one,
        Ordinal.opow_one, b, add_assoc]
      exact (add_lt_add_iff_left prev).mpr (by
        have heq : (M : O) + (j : O) = ((M + j : ℕ) : O) := by norm_cast
        rw [heq]; exact Ordinal.natCast_lt_omega0 (M + j))
    · have h1 : (ω : O) ^ ((n - 1 : ℕ) : O) * (M : O) + (j : O) <
          (ω : O) ^ ((n - 1 : ℕ) : O) * ((M + 1 : ℕ) : O) := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        exact (add_lt_add_iff_left _).mpr ((Ordinal.natCast_lt_omega0 j).trans_le
          (by simpa using omegaPow_le_omegaPow_of_le (by omega : 1 ≤ n - 1)))
      have h2 : (ω : O) ^ ((n - 1 : ℕ) : O) * ((M + 1 : ℕ) : O) < (ω : O) ^ (n : O) := by
        have h0 := omegaPow_mul_nat_lt_succ (n - 1) (M + 1)
        have hn' : n - 1 + 1 = n := by omega
        rwa [hn'] at h0
      simpa [b, add_assoc] using (add_lt_add_iff_left prev).mpr (h1.trans h2)
  · intro hn2
    refine ⟨by omega, zero_le.trans_lt hprev_lt_b, ?_, ?_⟩
    · refine (dvd_add_iff_right (dvd_trans (omegaPow_dvd_of_le (by omega : n - 1 ≤ n)) ⟨q, rfl⟩)).mpr ?_
      exact ⟨(M : O), rfl⟩
    · have hn' : n - 1 + 1 = n := by omega
      rw [hn']
      exact not_omegaPow_dvd_between hprev_lt_b (by rwa [mul_add, mul_one, ← ha_eq])

private lemma T_lt_omega_pow_omega_iff {a b c : O} (hc : c < (ω : O) ^ (ω : O)) :
    T a b c ↔ ∃ n k : ℕ, exactPowDeg a n ∧ k < n ∧
      b = a + ((2 * k + 1 : ℕ) : O) ∧ c = a + ((2 * k + 2 : ℕ) : O) := by
  classical
  induction c using WellFoundedLT.induction generalizing a b with
  | ind c ih =>
    constructor
    · intro h
      obtain ⟨⟨z, hz⟩, hlim⟩ := limit_like_of_T h
      obtain ⟨ab, bc, r⟩ := (unfold_T a b c).mp h
      have ha0 : 0 < a := zero_le.trans_lt hz
      have hdvd : (ω : O) ∣ a := omega_dvd_of_limit_like hlim
      obtain ⟨n, hn⟩ := exists_exactPowDeg ha0 ((ab.trans bc).trans hc) hdvd
      have hn1 : 1 ≤ n := hn.1
      have h_no_roof_a : ¬ ∃ x y, x < y ∧ y < a ∧ T x y a := by
        rintro ⟨x, y, _, _, ht⟩
        obtain ⟨nx, _, hnx, _, _, hceq⟩ := (ih a (ab.trans bc) ((ab.trans bc).trans hc)).mp ht
        exact not_omega_dvd_of_add_nat_pos (omega_dvd_of_exactPowDeg hnx) (by omega) (hceq ▸ hdvd)
      have h_no_mid_a : ¬ ∃ x y, x < a ∧ a < y ∧ y < b ∧ T x a y := by
        rintro ⟨x, y, _, _, hyb, ht⟩
        obtain ⟨nx, _, hnx, _, hbeq, _⟩ := (ih y (hyb.trans bc) ((hyb.trans bc).trans hc)).mp ht
        exact not_omega_dvd_of_add_nat_pos (omega_dvd_of_exactPowDeg hnx) (by omega) (hbeq ▸ hdvd)
      have hb_lt : b < a + ((2 * n : ℕ) : O) := by
        by_contra! hge
        have hlt_c : a + ((2 * n : ℕ) : O) < c := hge.trans_lt bc
        rcases eq_or_lt_of_le hge with heq | hgt
        · have hprev : T a (a + ((2 * (n - 1) + 1 : ℕ) : O)) b := by
            have hbm : b = a + ((2 * (n - 1) + 2 : ℕ) : O) := by rw [← heq]; congr 2; omega
            exact (ih b bc (bc.trans hc)).mpr ⟨n, n - 1, hn, by omega, rfl, hbm⟩
          exact h_no_roof_a (roof_of_chain hprev h)
        · obtain ⟨prev, _, hprev_lt, _, hprev_info, ha_eq, _, _, _⟩ := exactPowDeg_cofinal hn ∅
          let F : Finset O :=
            (if prev = 0 then {a, b} else {prev, a, b}) ∪
            (Finset.range n).image (fun j => a + ((2 * j + 1 : ℕ) : O)) ∪
            (Finset.range n).image (fun j => a + ((2 * j + 2 : ℕ) : O))
          have hFlt : ∀ x ∈ F, x < c := by
            intro x hx
            simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx
            rcases hx with (hx | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
            · by_cases hp0 : prev = 0
              · simp only [hp0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl; exacts [ab.trans bc, bc]
              · simp only [hp0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl
                exacts [(hprev_lt.trans ‹_›).trans (ab.trans bc), ab.trans bc, bc]
            · exact (add_nat_lt_iff.mpr (by omega)).trans hlt_c
            · exact ((add_le_add_iff_left a).mpr (Nat.cast_le.mpr (by omega))).trans_lt hlt_c
          obtain ⟨f, hm, hfix, hpin, _, hkeep⟩ := r F hFlt
          have ma : a ∈ F := by simp only [F, Finset.mem_union]; left; left; by_cases hp0 : prev = 0 <;> simp [hp0]
          have mb : b ∈ F := by simp only [F, Finset.mem_union]; left; left; by_cases hp0 : prev = 0 <;> simp [hp0]
          have m1 : ∀ j < n, a + ((2 * j + 1 : ℕ) : O) ∈ F := fun j hj => by
            simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_range]; left; right; exact ⟨j, hj, rfl⟩
          have m2 : ∀ j < n, a + ((2 * j + 2 : ℕ) : O) ∈ F := fun j hj => by
            simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_range]; right; exact ⟨j, hj, rfl⟩
          have hfa_lt : f a < a := (hm a ma b mb ab).trans_eq (hpin mb)
          have hprev_lt_fa : prev < f a := by
            by_cases hp0 : prev = 0
            · rw [hp0]
              have h0lt : a + ((2 : ℕ) : O) < c :=
                ((add_le_add_iff_left a).mpr (Nat.cast_le.mpr (by omega : 2 ≤ 2 * n))).trans_lt hlt_c
              have h0 := (ih _ h0lt (h0lt.trans hc)).mpr ⟨n, 0, hn, by omega, rfl, rfl⟩
              obtain ⟨⟨w, hw⟩, _⟩ := limit_like_of_T (hkeep a ma _ (m1 0 hn1) _ (m2 0 hn1) ⟨h0lt, h0⟩).2
              exact zero_le.trans_lt hw
            · have mp : prev ∈ F := by simp only [F, Finset.mem_union]; left; left; simp [hp0]
              have hpa : prev < a := by rw [ha_eq]; exact lt_add_of_pos_right prev (omegaPow_pos n)
              have := hm prev mp a ma hpa; rwa [hfix prev mp hpa] at this
          have hfa_ndvd : ¬ (ω : O) ^ (n : O) ∣ f a := by
            rcases hprev_info with hp0 | ⟨⟨q, hq⟩, heq⟩
            · rw [hp0] at hprev_lt_fa
              refine not_omegaPow_dvd_between (q := 0) (by simpa using hprev_lt_fa) ?_
              have : a = (ω : O) ^ (n : O) := by simpa [hp0] using ha_eq
              simpa [this] using hfa_lt
            · refine not_omegaPow_dvd_between (q := q) (by rwa [← hq]) ?_
              rwa [mul_add, mul_one, ← hq, ← heq]
          have ht_img : ∀ j < n, T (f a) (f (a + ((2 * j + 1 : ℕ) : O))) (f (a + ((2 * j + 2 : ℕ) : O))) := by
            intro j hj
            have hzc : a + ((2 * j + 2 : ℕ) : O) < c :=
              lt_of_le_of_lt (((add_le_add_iff_left a).mpr (Nat.cast_le.mpr (by omega))).trans hge) bc
            exact (hkeep a ma _ (m1 j hj) _ (m2 j hj)
              ⟨hzc, (ih _ hzc (hzc.trans hc)).mpr ⟨n, j, hn, hj, rfl, rfl⟩⟩).2
          have hf_lt_c : ∀ j < n, f (a + ((2 * j + 2 : ℕ) : O)) < c := fun j hj =>
            ((hm _ (m2 j hj) b mb (((add_le_add_iff_left a).mpr (Nat.cast_le.mpr (by omega))).trans_lt hgt)).trans_eq
              (hpin mb)).trans (ab.trans bc)
          obtain ⟨m, _, hm_deg, _, _, _⟩ := (ih _ (hf_lt_c 0 hn1) ((hf_lt_c 0 hn1).trans hc)).mp (ht_img 0 hn1)
          have hm_lt_n : m < n := by
            by_contra! hge_m; exact hfa_ndvd (dvd_trans (omegaPow_dvd_of_le hge_m) hm_deg.2.2.1)
          let kOf : ℕ → ℕ := fun j =>
            if hj : j < n then ((ih _ (hf_lt_c j hj) ((hf_lt_c j hj).trans hc)).mp (ht_img j hj)).choose_spec.choose
            else 0
          have hkOf_spec : ∀ j < n, kOf j < m ∧
              f (a + ((2 * j + 2 : ℕ) : O)) = f a + ((2 * kOf j + 2 : ℕ) : O) := by
            intro j hj; simp only [kOf, dif_pos hj]
            have hex := (ih _ (hf_lt_c j hj) ((hf_lt_c j hj).trans hc)).mp (ht_img j hj)
            have hm_eq : hex.choose = m := exactPowDeg_unique hex.choose_spec.choose_spec.1 hm_deg
            exact ⟨hm_eq ▸ hex.choose_spec.choose_spec.2.1, hex.choose_spec.choose_spec.2.2.2⟩
          have hkOf_mono : ∀ i j, i < j → j < n → kOf i < kOf j := by
            intro i j hij hj
            have hlt : f (a + ((2 * i + 2 : ℕ) : O)) < f (a + ((2 * j + 2 : ℕ) : O)) :=
              hm _ (m2 i (hij.trans hj)) _ (m2 j hj) (add_nat_lt_iff.mpr (by omega))
            rw [(hkOf_spec i (hij.trans hj)).2, (hkOf_spec j hj).2, add_nat_lt_iff] at hlt; omega
          have hge_idx : ∀ j < n, j ≤ kOf j := by
            intro j; induction j with
            | zero => intro _; omega
            | succ j ihj => intro hj; have := ihj (by omega); have := hkOf_mono j (j + 1) (Nat.lt_succ_self j) hj; omega
          have := hge_idx (n - 1) (by omega); have := (hkOf_spec (n - 1) (by omega)).1; omega
      rcases lt_add_nat_iff.mp hb_lt with hba | ⟨r_off, hr_lt, rfl⟩
      · exact absurd hba (not_lt_of_ge ab.le)
      have hr_pos : 1 ≤ r_off := by
        by_contra! h0; have hr0 : r_off = 0 := by omega
        rw [hr0, Nat.cast_zero, add_zero] at ab; exact lt_irrefl _ ab
      have hr_odd : r_off % 2 = 1 := by
        by_contra hne
        let j : ℕ := r_off / 2 - 1
        have hprev : T a (a + ((2 * j + 1 : ℕ) : O)) (a + (r_off : O)) := by
          have : a + (r_off : O) = a + ((2 * j + 2 : ℕ) : O) := by congr 2; omega
          exact (ih _ bc (bc.trans hc)).mpr ⟨n, j, hn, by omega, rfl, this⟩
        exact h_no_roof_a (roof_of_chain hprev h)
      let k : ℕ := r_off / 2
      have hk_lt : k < n := by omega
      have hr_eq : r_off = 2 * k + 1 := by omega
      rw [hr_eq] at h ab bc h_no_mid_a ⊢
      have hle_c : a + ((2 * k + 2 : ℕ) : O) ≤ c := by
        have hs : Order.succ (a + ((2 * k + 1 : ℕ) : O)) ≤ c := Order.succ_le_of_lt bc
        rw [Order.succ_eq_add_one, add_assoc] at hs
        have heq : ((2 * k + 1 : ℕ) : O) + 1 = ((2 * k + 2 : ℕ) : O) := by norm_cast
        rwa [heq] at hs
      have heq_c : c = a + ((2 * k + 2 : ℕ) : O) := by
        refine le_antisymm ?_ hle_c
        by_contra! hgt
        exact h_no_mid_a (mid_of_two_roofs (top_down h (add_nat_lt_iff.mpr (by omega)) hgt) h hgt)
      exact ⟨n, k, hn, hk_lt, rfl, heq_c⟩
    · rintro ⟨n, k, hn, hk, rfl, rfl⟩
      have hab : a < a + ((2 * k + 1 : ℕ) : O) :=
        lt_add_of_pos_right a (by exact_mod_cast (by omega : 0 < 2 * k + 1))
      have hbc : a + ((2 * k + 1 : ℕ) : O) < a + ((2 * k + 2 : ℕ) : O) := add_nat_lt_iff.mpr (by omega)
      refine (unfold_T _ _ _).mpr ⟨hab, hbc, ?_⟩
      intro F hF
      obtain ⟨_, b, _, _, _, _, hF_lt, hb_add_lt, hb_deg⟩ := exactPowDeg_cofinal hn F
      let h : O → O := fun x =>
        if x < a then x else if x = a + ((2 * k + 1 : ℕ) : O) then a else b + (x - a)
      have hval : ∀ j : ℕ, j < 2 * k + 1 → h (a + (j : O)) = b + (j : O) := fun j hj => by
        simp only [h, not_lt_of_ge (le_self_add : a ≤ a + (j : O)),
          add_nat_ne_of_ne (by omega : j ≠ 2 * k + 1), ↓reduceIte, Ordinal.add_sub_cancel]
      have hpin_eq : h (a + ((2 * k + 1 : ℕ) : O)) = a := by simp [h]
      refine ⟨h, ?_, fun x _ hxlt => by simp [h, hxlt], fun _ => hpin_eq, ?_, ?_⟩
      · intro x hx y hy hxy
        rcases lt_add_nat_iff.mp (hF x hx) with hxlt | ⟨jx, hjx, rfl⟩
        · rcases lt_add_nat_iff.mp (hF y hy) with hylt | ⟨jy, hjy, rfl⟩
          · simpa [h, hxlt, hylt] using hxy
          · by_cases htop : jy = 2 * k + 1
            · subst htop; rw [show h x = x by simp [h, hxlt], hpin_eq]; exact hxlt
            · rw [show h x = x by simp [h, hxlt], hval jy (by omega)]
              exact (hF_lt x hx hxlt).trans_le le_self_add
        · rcases lt_add_nat_iff.mp (hF y hy) with hylt | ⟨jy, hjy, rfl⟩
          · exact absurd hxy (not_lt_of_ge (hylt.le.trans le_self_add))
          · have hlt : jx < jy := add_nat_lt_iff.mp hxy
            rw [hval jx (by omega)]
            by_cases htop : jy = 2 * k + 1
            · subst htop; rw [hpin_eq]; exact hb_add_lt jx
            · rw [hval jy (by omega)]; exact add_nat_lt_iff.mpr hlt
      · intro x hx
        rcases lt_add_nat_iff.mp (hF x hx) with hxlt | ⟨jx, hjx, rfl⟩
        · simp only [h, hxlt, ↓reduceIte]; exact hxlt.trans hab
        · by_cases htop : jx = 2 * k + 1
          · subst htop; rw [hpin_eq]; exact hab
          · rw [hval jx (by omega)]; exact (hb_add_lt jx).trans hab
      · intro x _ y _ z _ ⟨hzc, ht⟩
        by_cases hzlt : z < a
        · have hxlt : x < a := (((unfold_T _ _ _).mp ht).1.trans ((unfold_T _ _ _).mp ht).2.1).trans hzlt
          have hylt : y < a := ((unfold_T _ _ _).mp ht).2.1.trans hzlt
          simp only [h, hxlt, hylt, hzlt, ↓reduceIte]; exact ⟨hzc, ht⟩
        · obtain ⟨nx, kx, hnx, hkx, hyeq, hzeq⟩ := (ih z hzc (hzc.trans hc)).mp ht
          have hx_ge : a ≤ x := by
            by_contra! hxlt
            rcases lt_add_nat_iff.mp hzc with hzl | ⟨jz, _, hz_eq⟩
            · exact hzlt hzl
            · exact ne_of_lt hxlt (eq_of_add_nat_eq_of_omega_dvd (omega_dvd_of_exactPowDeg hnx)
                (omega_dvd_of_exactPowDeg hn) (hzeq.symm.trans hz_eq)).1
          have hx_eq : x = a := by
            have hxl : x < a + ((2 * k + 2 : ℕ) : O) :=
              (((unfold_T _ _ _).mp ht).1.trans ((unfold_T _ _ _).mp ht).2.1).trans hzc
            rcases lt_add_nat_iff.mp hxl with hlt | ⟨jx, _, rfl⟩
            · exact absurd hlt (not_lt_of_ge hx_ge)
            · by_cases h0 : jx = 0
              · subst h0; simp
              · exfalso; exact not_omega_dvd_of_add_nat_pos (omega_dvd_of_exactPowDeg hn)
                  (by omega) (omega_dvd_of_exactPowDeg hnx)
          have hnx_eq : nx = n := exactPowDeg_unique (hx_eq ▸ hnx) hn
          rw [hx_eq] at ht hyeq hzeq hnx; rw [hnx_eq] at hkx
          have hkx_lt : kx < k := by rw [hzeq, add_nat_lt_iff] at hzc; omega
          have h1 := hval 0 (by omega); simp only [Nat.cast_zero, add_zero] at h1
          rw [hx_eq, h1, hyeq, hval (2 * kx + 1) (by omega), hzeq, hval (2 * kx + 2) (by omega)]
          have hlt_c : b + ((2 * kx + 2 : ℕ) : O) < a + ((2 * k + 2 : ℕ) : O) :=
            (hb_add_lt (2 * kx + 2)).trans (hab.trans hbc)
          exact ⟨hlt_c, (ih _ hlt_c (hlt_c.trans hc)).mpr ⟨n - 1, kx, hb_deg (by omega), by omega, rfl, rfl⟩⟩

private lemma T_omega_pow_nat_of_lt {n k : ℕ} (hk : k < n) :
    T ((ω : O) ^ (n : O)) ((ω : O) ^ (n : O) + ((2 * k + 1 : ℕ) : O))
      ((ω : O) ^ (n : O) + ((2 * k + 2 : ℕ) : O)) := by
  have hn : 1 ≤ n := by omega
  have hc : (ω : O) ^ (n : O) + ((2 * k + 2 : ℕ) : O) < (ω : O) ^ (ω : O) := by
    have h1 : (ω : O) ^ (n : O) + ((2 * k + 2 : ℕ) : O) < (ω : O) ^ ((n + 1 : ℕ) : O) := by
      have hadd : (ω : O) ^ (n : O) + ((2 * k + 2 : ℕ) : O) <
          (ω : O) ^ (n : O) + (ω : O) ^ (n : O) :=
        (add_lt_add_iff_left _).mpr ((Ordinal.natCast_lt_omega0 _).trans_le
          (by simpa using omegaPow_le_omegaPow_of_le hn))
      have hmul : (ω : O) ^ (n : O) + (ω : O) ^ (n : O) = (ω : O) ^ (n : O) * ((2 : ℕ) : O) := by
        rw [Nat.cast_two, (by norm_num : (2 : O) = 1 + 1), mul_add, mul_one]
      exact (hmul ▸ hadd).trans (omegaPow_mul_nat_lt_succ n 2)
    exact h1.trans (omegaPow_lt_omega_pow_omega (n + 1))
  exact (T_lt_omega_pow_omega_iff hc).mpr ⟨n, k, exactPowDeg_omegaPow hn, hk, rfl, rfl⟩

private lemma omega_pow_omega_limit_like :
    ∀ x < (ω : O) ^ (ω : O), ∃ y, x < y ∧ y < (ω : O) ^ (ω : O) := by
  have hlim : Order.IsSuccLimit ((ω : O) ^ (ω : O)) :=
    (Ordinal.isNormal_opow Ordinal.one_lt_omega0).map_isSuccLimit Ordinal.isSuccLimit_omega0
  intro x hx
  obtain ⟨y, hy1, hy2⟩ := hlim.isSuccPrelimit.lt_iff_exists_lt.mp hx
  exact ⟨y, hy2, hy1⟩

private lemma omega_dvd_omega_pow_omega : (ω : O) ∣ (ω : O) ^ (ω : O) :=
  omega_dvd_of_limit_like omega_pow_omega_limit_like

private lemma no_T_roof_omega_pow_omega (a b : O) : ¬ T a b ((ω : O) ^ (ω : O)) := by
  intro h
  obtain ⟨ab, bc, _⟩ := (unfold_T a b _).mp h
  have h1 : b + 1 < (ω : O) ^ (ω : O) := by
    obtain ⟨y, hy1, hy2⟩ := omega_pow_omega_limit_like b bc
    exact (Order.succ_eq_add_one b ▸ Order.succ_le_of_lt hy1).trans_lt hy2
  have h2 : b + 2 < (ω : O) ^ (ω : O) := by
    obtain ⟨y, hy1, hy2⟩ := omega_pow_omega_limit_like (b + 1) h1
    have hs : Order.succ (b + 1) ≤ y := Order.succ_le_of_lt hy1
    rw [Order.succ_eq_add_one, add_assoc, (by norm_num : (1 : O) + 1 = 2)] at hs
    exact hs.trans_lt hy2
  obtain ⟨n1, k1, hn1, _, hbeq1, hceq1⟩ :=
    (T_lt_omega_pow_omega_iff h1).mp (top_down h (lt_add_of_pos_right b zero_lt_one) h1)
  obtain ⟨n2, k2, hn2, _, hbeq2, hceq2⟩ :=
    (T_lt_omega_pow_omega_iff h2).mp (top_down h (lt_add_of_pos_right b (by norm_num : (0 : O) < 2)) h2)
  have hk : 2 * k1 + 1 = 2 * k2 + 1 := Nat.cast_injective (add_left_cancel (hbeq1.symm.trans hbeq2))
  have hc12 : b + 1 = b + 2 := by
    rw [hceq1, hceq2]; congr 2; omega
  exact ne_of_lt (by rw [add_lt_add_iff_left]; norm_num : b + 1 < b + 2) hc12

/-! ## 3. Global `ω^ω` barrier and exact classification on `[ω^ω, ω^ω + ω]` -/

private lemma lt_add_omega_iff {a x : O} :
    x < a + ω ↔ x < a ∨ ∃ m : ℕ, x = a + (m : O) := by
  constructor
  · intro h
    by_cases hx : x < a
    · exact Or.inl hx
    · push Not at hx; right
      have hsub : x - a < ω := by
        by_contra! hge
        have : a + ω ≤ a + (x - a) := (add_le_add_iff_left a).mpr hge
        rw [Ordinal.add_sub_cancel_of_le hx] at this
        exact not_lt_of_ge this h
      obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hsub
      exact ⟨m, by rw [← hm, Ordinal.add_sub_cancel_of_le hx]⟩
  · rintro (hx | ⟨m, rfl⟩)
    · exact hx.trans_le le_self_add
    · exact (add_lt_add_iff_left a).mpr (Ordinal.natCast_lt_omega0 m)

private lemma omegaPow_add_nat_lt_omega_pow_omega (n k : ℕ) :
    (ω : O) ^ (n : O) + (k : O) < (ω : O) ^ (ω : O) := by
  have h1 : (ω : O) ^ (n : O) + (k : O) < (ω : O) ^ ((n + 1 : ℕ) : O) := by
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.cast_zero, Ordinal.opow_zero, zero_add, Nat.cast_one, Ordinal.opow_one]
      have : (1 : O) + (k : O) = ((1 + k : ℕ) : O) := by norm_cast
      rw [this]; exact Ordinal.natCast_lt_omega0 (1 + k)
    · have hadd : (ω : O) ^ (n : O) + (k : O) < (ω : O) ^ (n : O) + (ω : O) ^ (n : O) :=
        (add_lt_add_iff_left _).mpr ((Ordinal.natCast_lt_omega0 k).trans_le
          (by simpa using omegaPow_le_omegaPow_of_le (by omega : 1 ≤ n)))
      have hmul : (ω : O) ^ (n : O) + (ω : O) ^ (n : O) = (ω : O) ^ (n : O) * ((2 : ℕ) : O) := by
        rw [Nat.cast_two, (by norm_num : (2 : O) = 1 + 1), mul_add, mul_one]
      exact (hmul ▸ hadd).trans (omegaPow_mul_nat_lt_succ n 2)
  exact h1.trans (omegaPow_lt_omega_pow_omega (n + 1))

/-- **Global middle-point barrier at `ω^ω`:** no `T`-triple starting strictly below `ω^ω`
    can have its middle point at or above `ω^ω`. -/
theorem not_T_of_lt_omega_pow_omega_le_mid {x y z : O}
    (hx : x < (ω : O) ^ (ω : O)) (hy : (ω : O) ^ (ω : O) ≤ y) : ¬ T x y z := by
  classical
  intro h
  obtain ⟨_, yz, r⟩ := (unfold_T x y z).mp h
  obtain ⟨m0, hm0⟩ := lt_omega_pow_omega_iff.mp hx
  let m : ℕ := max 1 m0
  have hm1 : 1 ≤ m := le_max_left _ _
  have hxm : x < (ω : O) ^ (m : O) :=
    hm0.trans_le (omegaPow_le_omegaPow_of_le (le_max_right _ _))
  let F : Finset O :=
    {(ω : O) ^ (m : O), y} ∪
    (Finset.range m).image (fun j => (ω : O) ^ (m : O) + ((2 * j + 1 : ℕ) : O)) ∪
    (Finset.range m).image (fun j => (ω : O) ^ (m : O) + ((2 * j + 2 : ℕ) : O))
  have hFlt : ∀ u ∈ F, u < z := by
    intro u hu
    simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_range] at hu
    rcases hu with ((rfl | rfl) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩
    · exact ((omegaPow_lt_omega_pow_omega m).trans_le hy).trans yz
    · exact yz
    · exact ((omegaPow_add_nat_lt_omega_pow_omega m _).trans_le hy).trans yz
    · exact ((omegaPow_add_nat_lt_omega_pow_omega m _).trans_le hy).trans yz
  obtain ⟨f, hm, _, hpin, _, hkeep⟩ := r F hFlt
  have ma : (ω : O) ^ (m : O) ∈ F := by simp [F]
  have my : y ∈ F := by simp [F]
  have m1 : ∀ j < m, (ω : O) ^ (m : O) + ((2 * j + 1 : ℕ) : O) ∈ F := fun j hj => by
    simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_range]; left; right; exact ⟨j, hj, rfl⟩
  have m2 : ∀ j < m, (ω : O) ^ (m : O) + ((2 * j + 2 : ℕ) : O) ∈ F := fun j hj => by
    simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_range]; right; exact ⟨j, hj, rfl⟩
  have ht_img : ∀ j < m, T (f ((ω : O) ^ (m : O)))
      (f ((ω : O) ^ (m : O) + ((2 * j + 1 : ℕ) : O)))
      (f ((ω : O) ^ (m : O) + ((2 * j + 2 : ℕ) : O))) := fun j hj =>
    (hkeep _ ma _ (m1 j hj) _ (m2 j hj)
      ⟨((omegaPow_add_nat_lt_omega_pow_omega m _).trans_le hy).trans yz,
       T_omega_pow_nat_of_lt hj⟩).2
  have hf_lt_m : ∀ j < m, f ((ω : O) ^ (m : O) + ((2 * j + 2 : ℕ) : O)) < (ω : O) ^ (m : O) := fun j hj =>
    ((hm _ (m2 j hj) y my ((omegaPow_add_nat_lt_omega_pow_omega m _).trans_le hy)).trans_eq (hpin my)).trans hxm
  have hf_lt_w : ∀ j < m, f ((ω : O) ^ (m : O) + ((2 * j + 2 : ℕ) : O)) < (ω : O) ^ (ω : O) := fun j hj =>
    (hf_lt_m j hj).trans (omegaPow_lt_omega_pow_omega m)
  obtain ⟨d, _, hd_deg, _, _, _⟩ := (T_lt_omega_pow_omega_iff (hf_lt_w 0 hm1)).mp (ht_img 0 hm1)
  have hfa_lt_m : f ((ω : O) ^ (m : O)) < (ω : O) ^ (m : O) :=
    ((hm _ ma y my ((omegaPow_lt_omega_pow_omega m).trans_le hy)).trans_eq (hpin my)).trans hxm
  have hd_lt_m : d < m := by
    by_contra! hge
    obtain ⟨q, hq⟩ := dvd_trans (omegaPow_dvd_of_le hge) hd_deg.2.2.1
    rcases eq_or_ne q 0 with rfl | hq0
    · rw [mul_zero] at hq; exact ne_of_gt hd_deg.2.1 hq
    · have hge' : (ω : O) ^ (m : O) ≤ (ω : O) ^ (m : O) * q :=
        (mul_one _).symm.trans_le (mul_le_mul_right (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hq0)) _)
      exact not_lt_of_ge (hq ▸ hge') hfa_lt_m
  let kOf : ℕ → ℕ := fun j =>
    if hj : j < m then ((T_lt_omega_pow_omega_iff (hf_lt_w j hj)).mp (ht_img j hj)).choose_spec.choose
    else 0
  have hkOf_spec : ∀ j < m, kOf j < d ∧
      f ((ω : O) ^ (m : O) + ((2 * j + 2 : ℕ) : O)) = f ((ω : O) ^ (m : O)) + ((2 * kOf j + 2 : ℕ) : O) := by
    intro j hj; simp only [kOf, dif_pos hj]
    have hex := (T_lt_omega_pow_omega_iff (hf_lt_w j hj)).mp (ht_img j hj)
    have hd_eq : hex.choose = d := exactPowDeg_unique hex.choose_spec.choose_spec.1 hd_deg
    exact ⟨hd_eq ▸ hex.choose_spec.choose_spec.2.1, hex.choose_spec.choose_spec.2.2.2⟩
  have hkOf_mono : ∀ i j, i < j → j < m → kOf i < kOf j := by
    intro i j hij hj
    have hlt := hm _ (m2 i (hij.trans hj)) _ (m2 j hj) (add_nat_lt_iff.mpr (by omega))
    rw [(hkOf_spec i (hij.trans hj)).2, (hkOf_spec j hj).2, add_nat_lt_iff] at hlt; omega
  have hge_idx : ∀ j < m, j ≤ kOf j := by
    intro j; induction j with
    | zero => intro _; omega
    | succ j ihj => intro hj; have := ihj (by omega); have := hkOf_mono j (j + 1) (Nat.lt_succ_self j) hj; omega
  have := hge_idx (m - 1) (by omega); have := (hkOf_spec (m - 1) (by omega)).1; omega

/-- **Global `ω^ω` barrier:** no `T`-triple in all of `Ordinal.{0}` crosses `ω^ω`
    (from `x < ω^ω` to `z ≥ ω^ω`). -/
theorem not_T_across_omega_pow_omega {x y z : O}
    (hx : x < (ω : O) ^ (ω : O)) (hz : (ω : O) ^ (ω : O) ≤ z) : ¬ T x y z := by
  intro h
  by_cases hy : y < (ω : O) ^ (ω : O)
  · rcases eq_or_lt_of_le hz with rfl | hgt
    · exact no_T_roof_omega_pow_omega x y h
    · exact no_T_roof_omega_pow_omega x y (top_down h hy hgt)
  · exact not_T_of_lt_omega_pow_omega_le_mid hx (le_of_not_gt hy) h

private lemma exists_omegaPow_bound_finset (F : Finset O) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ u ∈ F, u < (ω : O) ^ (ω : O) → u < (ω : O) ^ (N : O) := by
  classical
  let G := F.filter (· < (ω : O) ^ (ω : O))
  let N : ℕ := max 1 (G.sup (fun u =>
    if hu : ∃ n : ℕ, u < (ω : O) ^ (n : O) then hu.choose else 1))
  refine ⟨N, le_max_left _ _, fun u hu hlt => ?_⟩
  have huG : u ∈ G := Finset.mem_filter.mpr ⟨hu, hlt⟩
  have hex : ∃ n : ℕ, u < (ω : O) ^ (n : O) := lt_omega_pow_omega_iff.mp hlt
  have hle : hex.choose ≤ N := by
    have h1 := Finset.le_sup (f := fun u =>
      if hu : ∃ n : ℕ, u < (ω : O) ^ (n : O) then hu.choose else 1) huG
    rw [dif_pos hex] at h1
    exact h1.trans (le_max_right _ _)
  exact hex.choose_spec.trans_le (omegaPow_le_omegaPow_of_le hle)

/-- **Exact classification of `T` on `(ω^ω, ω^ω + ω)`:** for `ω^ω < z < ω^ω + ω`,
    `T x y z` holds iff `x = ω^ω` and `(y, z) = (ω^ω + (2k + 1), ω^ω + (2k + 2))` for some `k : ℕ`. -/
theorem T_between_omega_pow_omega_and_add_omega_iff {x y z : O}
    (hz1 : (ω : O) ^ (ω : O) < z) (hz2 : z < (ω : O) ^ (ω : O) + ω) :
    T x y z ↔ x = (ω : O) ^ (ω : O) ∧ ∃ k : ℕ,
      y = (ω : O) ^ (ω : O) + ((2 * k + 1 : ℕ) : O) ∧
      z = (ω : O) ^ (ω : O) + ((2 * k + 2 : ℕ) : O) := by
  classical
  have hmain : ∀ m : ℕ, ∀ x y : O, 1 ≤ m →
      (T x y ((ω : O) ^ (ω : O) + (m : O)) ↔
        x = (ω : O) ^ (ω : O) ∧ ∃ k : ℕ,
          y = (ω : O) ^ (ω : O) + ((2 * k + 1 : ℕ) : O) ∧ m = 2 * k + 2) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro x y hm1
      constructor
      · intro h
        obtain ⟨xy, yz, _⟩ := (unfold_T x y _).mp h
        have hx_eq : x = (ω : O) ^ (ω : O) := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hxlt | hxgt
          · exact not_T_across_omega_pow_omega hxlt le_self_add h
          · have hx_lt : x < (ω : O) ^ (ω : O) + (m : O) := xy.trans yz
            rcases lt_add_nat_iff.mp hx_lt with hlt | ⟨jx, _, rfl⟩
            · exact absurd hlt (not_lt_of_ge hxgt.le)
            · have hjx : 0 < jx := by
                by_contra! h0; have : jx = 0 := by omega
                rw [this, Nat.cast_zero, add_zero] at hxgt; exact lt_irrefl _ hxgt
              exact not_omega_dvd_of_add_nat_pos omega_dvd_omega_pow_omega hjx
                (omega_dvd_of_limit_like (limit_like_of_T h).2)
        subst hx_eq
        rcases lt_add_nat_iff.mp yz with hylt | ⟨r_off, hr_lt, rfl⟩
        · exact absurd hylt (not_lt_of_ge xy.le)
        have hr_pos : 1 ≤ r_off := by
          by_contra! h0; have : r_off = 0 := by omega
          rw [this, Nat.cast_zero, add_zero] at xy; exact lt_irrefl _ xy
        have hr_odd : r_off % 2 = 1 := by
          by_contra hne
          let j : ℕ := r_off / 2 - 1
          have hprev : T ((ω : O) ^ (ω : O)) ((ω : O) ^ (ω : O) + ((2 * j + 1 : ℕ) : O))
              ((ω : O) ^ (ω : O) + (r_off : O)) :=
            (ih r_off hr_lt _ _ hr_pos).mpr ⟨rfl, j, rfl, by omega⟩
          obtain ⟨u, v, _, _, ht⟩ := roof_of_chain hprev h
          exact no_T_roof_omega_pow_omega u v ht
        let k : ℕ := r_off / 2
        have hr_eq : r_off = 2 * k + 1 := by omega
        have hm_eq : m = 2 * k + 2 := by
          by_contra hne
          have hm_gt : 2 * k + 2 < m := by omega
          have htd : T ((ω : O) ^ (ω : O)) ((ω : O) ^ (ω : O) + ((2 * k + 1 : ℕ) : O))
              ((ω : O) ^ (ω : O) + ((2 * k + 2 : ℕ) : O)) := by
            rw [hr_eq] at h
            exact top_down h (add_nat_lt_iff.mpr (by omega)) (add_nat_lt_iff.mpr hm_gt)
          rw [hr_eq] at h
          obtain ⟨u, v, hu, hv, _, ht⟩ := mid_of_two_roofs htd h (add_nat_lt_iff.mpr hm_gt)
          exact not_T_of_lt_omega_pow_omega_le_mid hu le_rfl ht
        exact ⟨rfl, k, by rw [hr_eq], hm_eq⟩
      · rintro ⟨rfl, k, rfl, rfl⟩
        have hab : (ω : O) ^ (ω : O) < (ω : O) ^ (ω : O) + ((2 * k + 1 : ℕ) : O) :=
          lt_add_of_pos_right _ (by exact_mod_cast (by omega : 0 < 2 * k + 1))
        have hbc : (ω : O) ^ (ω : O) + ((2 * k + 1 : ℕ) : O) <
            (ω : O) ^ (ω : O) + ((2 * k + 2 : ℕ) : O) := add_nat_lt_iff.mpr (by omega)
        refine (unfold_T _ _ _).mpr ⟨hab, hbc, ?_⟩
        intro F hF
        obtain ⟨N, _, hN⟩ := exists_omegaPow_bound_finset F
        let P : ℕ := max N (k + 1)
        have hNP : N ≤ P := le_max_left _ _
        have hkP : k < P := Nat.lt_of_succ_le (le_max_right _ _)
        let h : O → O := fun u =>
          if u < (ω : O) ^ (ω : O) then u
          else if u = (ω : O) ^ (ω : O) + ((2 * k + 1 : ℕ) : O) then (ω : O) ^ (ω : O)
          else (ω : O) ^ (P : O) + (u - (ω : O) ^ (ω : O))
        have hval : ∀ j : ℕ, j < 2 * k + 1 →
            h ((ω : O) ^ (ω : O) + (j : O)) = (ω : O) ^ (P : O) + (j : O) := fun j hj => by
          simp only [h, not_lt_of_ge (le_self_add : (ω : O) ^ (ω : O) ≤ (ω : O) ^ (ω : O) + (j : O)),
            add_nat_ne_of_ne (by omega : j ≠ 2 * k + 1), ↓reduceIte, Ordinal.add_sub_cancel]
        have hpin_eq : h ((ω : O) ^ (ω : O) + ((2 * k + 1 : ℕ) : O)) = (ω : O) ^ (ω : O) := by
          simp [h]
        refine ⟨h, ?_, fun u _ hu => by simp [h, hu], fun _ => hpin_eq, ?_, ?_⟩
        · intro u hu v hv huv
          rcases lt_add_nat_iff.mp (hF u hu) with hult | ⟨ju, hju, rfl⟩
          · rcases lt_add_nat_iff.mp (hF v hv) with hvlt | ⟨jv, hjv, rfl⟩
            · simpa [h, hult, hvlt] using huv
            · by_cases htop : jv = 2 * k + 1
              · subst htop; rw [show h u = u by simp [h, hult], hpin_eq]; exact hult
              · rw [show h u = u by simp [h, hult], hval jv (by omega)]
                exact ((hN u hu hult).trans_le (omegaPow_le_omegaPow_of_le hNP)).trans_le le_self_add
          · rcases lt_add_nat_iff.mp (hF v hv) with hvlt | ⟨jv, hjv, rfl⟩
            · exact absurd huv (not_lt_of_ge (hvlt.le.trans le_self_add))
            · have hlt : ju < jv := add_nat_lt_iff.mp huv
              rw [hval ju (by omega)]
              by_cases htop : jv = 2 * k + 1
              · subst htop; rw [hpin_eq]; exact omegaPow_add_nat_lt_omega_pow_omega P ju
              · rw [hval jv (by omega)]; exact add_nat_lt_iff.mpr hlt
        · intro u hu
          rcases lt_add_nat_iff.mp (hF u hu) with hult | ⟨ju, hju, rfl⟩
          · simp only [h, hult, ↓reduceIte]; exact hult.trans hab
          · by_cases htop : ju = 2 * k + 1
            · subst htop; rw [hpin_eq]; exact hab
            · rw [hval ju (by omega)]
              exact (omegaPow_add_nat_lt_omega_pow_omega P ju).trans hab
        · intro a _ b _ c _ ⟨hc, ht⟩
          by_cases hclt : c < (ω : O) ^ (ω : O)
          · have halt : a < (ω : O) ^ (ω : O) :=
              (((unfold_T _ _ _).mp ht).1.trans ((unfold_T _ _ _).mp ht).2.1).trans hclt
            have hblt : b < (ω : O) ^ (ω : O) := ((unfold_T _ _ _).mp ht).2.1.trans hclt
            simp only [h, halt, hblt, hclt, ↓reduceIte]; exact ⟨hc, ht⟩
          · rcases lt_add_nat_iff.mp hc with hlt | ⟨jc, hjc, rfl⟩
            · exact absurd hlt hclt
            have hjc1 : 1 ≤ jc := by
              by_contra! h0; have : jc = 0 := by omega
              rw [this, Nat.cast_zero, add_zero] at ht
              exact no_T_roof_omega_pow_omega a b ht
            obtain ⟨rfl, j, rfl, hjc_eq⟩ := (ih jc hjc a b hjc1).mp ht
            have hjk : j < k := by omega
            have h0 := hval 0 (by omega); simp only [Nat.cast_zero, add_zero] at h0
            rw [h0, hval (2 * j + 1) (by omega), hjc_eq, hval (2 * j + 2) (by omega)]
            exact ⟨(omegaPow_add_nat_lt_omega_pow_omega P _).trans (hab.trans hbc),
              T_omega_pow_nat_of_lt (hjk.trans hkP)⟩
  rcases lt_add_omega_iff.mp hz2 with hlt | ⟨m, rfl⟩
  · exact absurd hlt (not_lt_of_ge hz1.le)
  have hm1 : 1 ≤ m := by
    by_contra! h0; have : m = 0 := by omega
    rw [this, Nat.cast_zero, add_zero] at hz1; exact lt_irrefl _ hz1
  rw [hmain m x y hm1]
  constructor
  · rintro ⟨rfl, k, rfl, rfl⟩; exact ⟨rfl, k, rfl, rfl⟩
  · rintro ⟨rfl, k, rfl, hzeq⟩
    exact ⟨rfl, k, rfl, Nat.cast_injective (add_left_cancel hzeq)⟩

/-- Every odd-offset triple at `ω^ω` holds unconditionally. -/
theorem T_omega_pow_omega_odd (k : ℕ) :
    T ((ω : O) ^ (ω : O))
      ((ω : O) ^ (ω : O) + ((2 * k + 1 : ℕ) : O))
      ((ω : O) ^ (ω : O) + ((2 * k + 2 : ℕ) : O)) :=
  (T_between_omega_pow_omega_and_add_omega_iff
    (lt_add_of_pos_right _ (by exact_mod_cast (by omega : 0 < 2 * k + 2)))
    ((add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 _))).mpr ⟨rfl, k, rfl, rfl⟩

/-- No `T`-triple has roof `ω^ω + ω`. -/
theorem not_T_roof_omega_pow_omega_add_omega (x y : O) :
    ¬ T x y ((ω : O) ^ (ω : O) + ω) := by
  intro h
  obtain ⟨xy, yz, _⟩ := (unfold_T x y _).mp h
  by_cases hx : x < (ω : O) ^ (ω : O)
  · exact not_T_across_omega_pow_omega hx le_self_add h
  push Not at hx
  rcases lt_add_omega_iff.mp yz with hylt | ⟨m, rfl⟩
  · exact absurd hylt (not_lt_of_ge (hx.trans xy.le))
  have htd := top_down h (add_nat_lt_iff.mpr (by omega : m < m + 2))
    ((add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 (m + 2)))
  obtain ⟨_, k, hyeq, hzeq⟩ := (T_between_omega_pow_omega_and_add_omega_iff
    (lt_add_of_pos_right _ (by exact_mod_cast (by omega : 0 < m + 2)))
    ((add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 (m + 2)))).mp htd
  have h1 : m = 2 * k + 1 := Nat.cast_injective (add_left_cancel hyeq)
  have h2 : m + 2 = 2 * k + 2 := Nat.cast_injective (add_left_cancel hzeq)
  omega

/-! ## 4. First limit-middle `T`-triple `(ω^ω, ω^ω + ω, ω^ω + ω + 1)` and induced parity shift -/

private lemma exists_nat_bound_above_omega_pow_omega (F : Finset O) :
    ∃ M : ℕ, ∀ u ∈ F, (ω : O) ^ (ω : O) ≤ u → u < (ω : O) ^ (ω : O) + ω →
      u < (ω : O) ^ (ω : O) + (M : O) := by
  classical
  let G := F.filter (fun u => (ω : O) ^ (ω : O) ≤ u ∧ u < (ω : O) ^ (ω : O) + ω)
  let M : ℕ := G.sup (fun u =>
    if hu : ∃ m : ℕ, u = (ω : O) ^ (ω : O) + (m : O) then hu.choose + 1 else 0)
  refine ⟨M, fun u hu hge hlt => ?_⟩
  have huG : u ∈ G := Finset.mem_filter.mpr ⟨hu, hge, hlt⟩
  have hex : ∃ m : ℕ, u = (ω : O) ^ (ω : O) + (m : O) := by
    rcases lt_add_omega_iff.mp hlt with h1 | h2
    · exact absurd h1 (not_lt_of_ge hge)
    · exact h2
  have hle : hex.choose + 1 ≤ M := by
    have h1 := Finset.le_sup (f := fun u =>
      if hu : ∃ m : ℕ, u = (ω : O) ^ (ω : O) + (m : O) then hu.choose + 1 else 0) huG
    rwa [dif_pos hex] at h1
  rw [hex.choose_spec]
  exact add_nat_lt_iff.mpr (by omega)

/-- **Existence of the first limit-middle `T`-triple:**
    `T (ω^ω) (ω^ω + ω) (ω^ω + ω + 1)` holds unconditionally in `Ordinal.{0}`. -/
theorem T_first_limit_mid :
    T ((ω : O) ^ (ω : O)) ((ω : O) ^ (ω : O) + ω) ((ω : O) ^ (ω : O) + ω + 1) := by
  classical
  have hab : (ω : O) ^ (ω : O) < (ω : O) ^ (ω : O) + ω :=
    lt_add_of_pos_right _ Ordinal.omega0_pos
  have hbc : (ω : O) ^ (ω : O) + ω < (ω : O) ^ (ω : O) + ω + 1 :=
    lt_add_of_pos_right _ zero_lt_one
  refine (unfold_T _ _ _).mpr ⟨hab, hbc, ?_⟩
  intro F hF
  obtain ⟨N, _, hN⟩ := exists_omegaPow_bound_finset F
  obtain ⟨M, hM⟩ := exists_nat_bound_above_omega_pow_omega F
  let P : ℕ := max N (M + 1)
  have hNP : N ≤ P := le_max_left _ _
  have hMP : M < P := Nat.lt_of_succ_le (le_max_right _ _)
  let h : O → O := fun u =>
    if u < (ω : O) ^ (ω : O) then u
    else if u < (ω : O) ^ (ω : O) + ω then (ω : O) ^ (P : O) + (u - (ω : O) ^ (ω : O))
    else (ω : O) ^ (ω : O)
  have hval : ∀ m : ℕ, h ((ω : O) ^ (ω : O) + (m : O)) = (ω : O) ^ (P : O) + (m : O) := fun m => by
    simp only [h, not_lt_of_ge (le_self_add : (ω : O) ^ (ω : O) ≤ (ω : O) ^ (ω : O) + (m : O)),
      (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 m), ↓reduceIte, Ordinal.add_sub_cancel]
  have hpin_eq : h ((ω : O) ^ (ω : O) + ω) = (ω : O) ^ (ω : O) := by
    simp [h, not_lt_of_ge hab.le]
  have hF_le : ∀ u ∈ F, u ≤ (ω : O) ^ (ω : O) + ω := fun u hu => by
    have := hF u hu; rwa [← Order.succ_eq_add_one, Order.lt_succ_iff] at this
  refine ⟨h, ?_, fun u _ hu => by simp [h, hu], fun _ => hpin_eq, ?_, ?_⟩
  · intro u hu v hv huv
    rcases lt_or_eq_of_le (hF_le v hv) with hvlt | rfl
    · rcases lt_add_omega_iff.mp hvlt with hv1 | ⟨mv, rfl⟩
      · have hu1 : u < (ω : O) ^ (ω : O) := huv.trans hv1
        simpa [h, hu1, hv1] using huv
      · rcases lt_add_omega_iff.mp (huv.trans hvlt) with hu1 | ⟨mu, rfl⟩
        · rw [show h u = u by simp [h, hu1], hval mv]
          exact ((hN u hu hu1).trans_le (omegaPow_le_omegaPow_of_le hNP)).trans_le le_self_add
        · rw [hval mu, hval mv]
          exact add_nat_lt_iff.mpr (add_nat_lt_iff.mp huv)
    · rw [hpin_eq]
      rcases lt_add_omega_iff.mp huv with hu1 | ⟨mu, rfl⟩
      · simp [h, hu1]
      · rw [hval mu]; exact omegaPow_add_nat_lt_omega_pow_omega P mu
  · intro u hu
    rcases lt_or_eq_of_le (hF_le u hu) with hult | rfl
    · rcases lt_add_omega_iff.mp hult with hu1 | ⟨mu, rfl⟩
      · simp only [h, hu1, ↓reduceIte]; exact hu1.trans hab
      · rw [hval mu]; exact (omegaPow_add_nat_lt_omega_pow_omega P mu).trans hab
    · rw [hpin_eq]; exact hab
  · intro a _ b _ c hcF ⟨hc, ht⟩
    have hc_le : c ≤ (ω : O) ^ (ω : O) + ω := hF_le c hcF
    rcases lt_or_eq_of_le hc_le with hclt | rfl
    · by_cases hcw : c < (ω : O) ^ (ω : O)
      · have haw : a < (ω : O) ^ (ω : O) :=
          (((unfold_T _ _ _).mp ht).1.trans ((unfold_T _ _ _).mp ht).2.1).trans hcw
        have hbw : b < (ω : O) ^ (ω : O) := ((unfold_T _ _ _).mp ht).2.1.trans hcw
        simp only [h, haw, hbw, hcw, ↓reduceIte]; exact ⟨hc, ht⟩
      · rcases eq_or_lt_of_le (le_of_not_gt hcw) with rfl | hcgt
        · exact absurd ht (no_T_roof_omega_pow_omega a b)
        · obtain ⟨rfl, k, rfl, rfl⟩ :=
            (T_between_omega_pow_omega_and_add_omega_iff hcgt hclt).mp ht
          have hkM : 2 * k + 2 < M := by
            have := hM _ hcF le_self_add hclt
            exact add_nat_lt_iff.mp this
          have h0 := hval 0; simp only [Nat.cast_zero, add_zero] at h0
          rw [h0, hval (2 * k + 1), hval (2 * k + 2)]
          exact ⟨(omegaPow_add_nat_lt_omega_pow_omega P _).trans (hab.trans hbc),
            T_omega_pow_nat_of_lt (by omega)⟩
    · exact absurd ht (not_T_roof_omega_pow_omega_add_omega a b)

/-- **Uniqueness at roof `ω^ω + ω + 1`:** `(ω^ω, ω^ω + ω, ω^ω + ω + 1)` is the ONLY
    `T`-triple with roof `ω^ω + ω + 1`. -/
theorem T_roof_omega_pow_omega_add_omega_succ_iff (x y : O) :
    T x y ((ω : O) ^ (ω : O) + ω + 1) ↔
      x = (ω : O) ^ (ω : O) ∧ y = (ω : O) ^ (ω : O) + ω := by
  constructor
  · intro h
    obtain ⟨xy, yz, _⟩ := (unfold_T x y _).mp h
    have hy_le : y ≤ (ω : O) ^ (ω : O) + ω := by
      rwa [← Order.succ_eq_add_one, Order.lt_succ_iff] at yz
    have hy_eq : y = (ω : O) ^ (ω : O) + ω := by
      rcases lt_or_eq_of_le hy_le with hylt | rfl
      · exact absurd (top_down h hylt (lt_add_of_pos_right _ zero_lt_one))
          (not_T_roof_omega_pow_omega_add_omega x y)
      · rfl
    subst hy_eq
    have hx_eq : x = (ω : O) ^ (ω : O) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hxlt | hxgt
      · exact not_T_across_omega_pow_omega hxlt (le_self_add.trans le_self_add) h
      · rcases lt_add_omega_iff.mp xy with hlt | ⟨m, rfl⟩
        · exact absurd hlt (not_lt_of_ge hxgt.le)
        · have hm : 0 < m := by
            by_contra! h0; have : m = 0 := by omega
            rw [this, Nat.cast_zero, add_zero] at hxgt; exact lt_irrefl _ hxgt
          exact not_omega_dvd_of_add_nat_pos omega_dvd_omega_pow_omega hm
            (omega_dvd_of_limit_like (limit_like_of_T h).2)
    exact ⟨hx_eq, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact T_first_limit_mid

/-- **Pointwise minimality of the first limit-middle `T`-triple:**
    every `T`-triple `T a b c` whose middle point `b` is limit-like satisfies
    `ω^ω + ω ≤ b` and `ω^ω + ω + 1 ≤ c`. -/
theorem first_limit_mid_minimal {a b c : O} (h : T a b c) (hb : IsLimitLike b) :
    (ω : O) ^ (ω : O) + ω ≤ b ∧ (ω : O) ^ (ω : O) + ω + 1 ≤ c := by
  have hb_dvd : (ω : O) ∣ b := omega_dvd_of_limit_like hb.2
  have hb_ge : (ω : O) ^ (ω : O) + ω ≤ b := by
    by_contra! hlt
    rcases lt_add_omega_iff.mp hlt with hbw | ⟨m, rfl⟩
    · have h1 : b + 1 < (ω : O) ^ (ω : O) := by
        obtain ⟨y, hy1, hy2⟩ := omega_pow_omega_limit_like b hbw
        exact (Order.succ_eq_add_one b ▸ Order.succ_le_of_lt hy1).trans_lt hy2
      have hbc := ((unfold_T a b c).mp h).2.1
      have hle : b + 1 ≤ c := by
        have := Order.succ_le_of_lt hbc; rwa [Order.succ_eq_add_one] at this
      have htd : T a b (b + 1) := by
        rcases eq_or_lt_of_le hle with rfl | hgt
        · exact h
        · exact top_down h (lt_add_of_pos_right b zero_lt_one) hgt
      obtain ⟨n, k, hn, _, hbeq, _⟩ := (T_lt_omega_pow_omega_iff h1).mp htd
      exact not_omega_dvd_of_add_nat_pos (omega_dvd_of_exactPowDeg hn) (by omega) (hbeq ▸ hb_dvd)
    · by_cases hm0 : m = 0
      · subst hm0; simp only [Nat.cast_zero, add_zero] at h
        exact not_T_of_lt_omega_pow_omega_le_mid ((unfold_T _ _ _).mp h).1 le_rfl h
      · exact not_omega_dvd_of_add_nat_pos omega_dvd_omega_pow_omega (by omega) hb_dvd
  have hc_ge : (ω : O) ^ (ω : O) + ω + 1 ≤ c := by
    have hbc := ((unfold_T a b c).mp h).2.1
    have h1 : Order.succ ((ω : O) ^ (ω : O) + ω) ≤ c := Order.succ_le_of_lt (hb_ge.trans_lt hbc)
    rwa [Order.succ_eq_add_one] at h1
  exact ⟨hb_ge, hc_ge⟩

/-- **No `T`-triple has roof `ω^ω + ω + 2`.** -/
theorem not_T_roof_omega_pow_omega_add_omega_add_two (x y : O) :
    ¬ T x y ((ω : O) ^ (ω : O) + ω + 2) := by
  intro h
  obtain ⟨xy, yz, _⟩ := (unfold_T x y _).mp h
  have h12 : (ω : O) ^ (ω : O) + ω + 1 < (ω : O) ^ (ω : O) + ω + 2 := by
    rw [add_lt_add_iff_left]; norm_num
  have h02 : (ω : O) ^ (ω : O) + ω < (ω : O) ^ (ω : O) + ω + 2 := by
    exact (lt_add_of_pos_right _ zero_lt_one).trans h12
  have hle_y : y ≤ (ω : O) ^ (ω : O) + ω + 1 := by
    have h2 : (ω : O) ^ (ω : O) + ω + 2 = Order.succ ((ω : O) ^ (ω : O) + ω + 1) := by
      rw [Order.succ_eq_add_one, add_assoc ((ω : O) ^ (ω : O) + ω)]; norm_num
    rw [h2, Order.lt_succ_iff] at yz; exact yz
  by_cases hx : x < (ω : O) ^ (ω : O)
  · exact not_T_across_omega_pow_omega hx (le_self_add.trans le_self_add) h
  push Not at hx
  rcases lt_or_eq_of_le hle_y with hylt | rfl
  · -- y ≤ ω^ω + ω
    have hy_le0 : y ≤ (ω : O) ^ (ω : O) + ω := by
      rwa [← Order.succ_eq_add_one, Order.lt_succ_iff] at hylt
    rcases lt_or_eq_of_le hy_le0 with hy0 | rfl
    · exact not_T_roof_omega_pow_omega_add_omega x y (top_down h hy0 h02)
    · -- y = ω^ω + ω, so top_down gives T x (ω^ω + ω) (ω^ω + ω + 1), forcing x = ω^ω
      have htd := top_down h (lt_add_of_pos_right _ zero_lt_one) h12
      obtain ⟨rfl, _⟩ := (T_roof_omega_pow_omega_add_omega_succ_iff x _).mp htd
      obtain ⟨u, v, hu, _, _, ht⟩ := mid_of_two_roofs T_first_limit_mid h h12
      exact not_T_of_lt_omega_pow_omega_le_mid hu le_rfl ht
  · -- y = ω^ω + ω + 1
    rcases eq_or_lt_of_le hx with rfl | hxgt
    · -- x = ω^ω, y = ω^ω + ω + 1: chain with T_first_limit_mid gives roof at ω^ω
      obtain ⟨u, v, _, _, ht⟩ := roof_of_chain T_first_limit_mid h
      exact no_T_roof_omega_pow_omega u v ht
    · -- ω^ω < x < ω^ω + ω + 1: since x is limit-like, x = ω^ω + ω
      have hx_le0 : x ≤ (ω : O) ^ (ω : O) + ω := by
        rwa [← Order.succ_eq_add_one, Order.lt_succ_iff] at xy
      rcases lt_or_eq_of_le hx_le0 with hx0 | rfl
      · rcases lt_add_omega_iff.mp hx0 with hlt | ⟨m, rfl⟩
        · exact absurd hlt (not_lt_of_ge hxgt.le)
        · have hm : 0 < m := by
            by_contra! h0; have : m = 0 := by omega
            rw [this, Nat.cast_zero, add_zero] at hxgt; exact lt_irrefl _ hxgt
          exact not_omega_dvd_of_add_nat_pos omega_dvd_omega_pow_omega hm
            (omega_dvd_of_limit_like (limit_like_of_T h).2)
      · -- x = ω^ω + ω, y = ω^ω + ω + 1, z = ω^ω + ω + 2:
        -- reflect T_first_limit_mid: fixes ω^ω, sends ω^ω + ω + 1 ↦ ω^ω + ω,
        -- giving T (ω^ω) (f (ω^ω + ω)) (ω^ω + ω), contradicting not_T_roof_omega_pow_omega_add_omega!
        obtain ⟨_, _, r⟩ := (unfold_T _ _ _).mp h
        obtain ⟨f, _, hfix, hpin, _, hkeep⟩ := r {(ω : O) ^ (ω : O), (ω : O) ^ (ω : O) + ω,
            (ω : O) ^ (ω : O) + ω + 1} (by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact (lt_add_of_pos_right _ Ordinal.omega0_pos).trans h02
          · exact h02
          · exact h12)
        have hf0 : f ((ω : O) ^ (ω : O)) = (ω : O) ^ (ω : O) :=
          hfix _ (by simp) (lt_add_of_pos_right _ Ordinal.omega0_pos)
        have hf2 : f ((ω : O) ^ (ω : O) + ω + 1) = (ω : O) ^ (ω : O) + ω := hpin (by simp)
        have ht := (hkeep _ (by simp) _ (by simp) _ (by simp) ⟨h12, T_first_limit_mid⟩).2
        rw [hf0, hf2] at ht
        exact not_T_roof_omega_pow_omega_add_omega _ _ ht

/-- The odd-offset triple at `ω^ω + ω` FAILS (blocked by `T_first_limit_mid`). -/
theorem not_T_omega_pow_omega_add_omega_one_two :
    ¬ T ((ω : O) ^ (ω : O) + ω) ((ω : O) ^ (ω : O) + ω + 1) ((ω : O) ^ (ω : O) + ω + 2) :=
  not_T_roof_omega_pow_omega_add_omega_add_two _ _

/-- **Induced parity shift at `ω^ω + ω`:** `T (ω^ω + ω) (ω^ω + ω + 2) (ω^ω + ω + 3)` holds
    unconditionally in `Ordinal.{0}`! -/
theorem T_omega_pow_omega_add_omega_two_three :
    T ((ω : O) ^ (ω : O) + ω) ((ω : O) ^ (ω : O) + ω + 2) ((ω : O) ^ (ω : O) + ω + 3) := by
  classical
  have hab : (ω : O) ^ (ω : O) + ω < (ω : O) ^ (ω : O) + ω + 2 :=
    lt_add_of_pos_right _ (by norm_num)
  have hbc : (ω : O) ^ (ω : O) + ω + 2 < (ω : O) ^ (ω : O) + ω + 3 := by
    rw [add_lt_add_iff_left]; norm_num
  have h01 : (ω : O) ^ (ω : O) + ω < (ω : O) ^ (ω : O) + ω + 1 :=
    lt_add_of_pos_right _ zero_lt_one
  have h12 : (ω : O) ^ (ω : O) + ω + 1 < (ω : O) ^ (ω : O) + ω + 2 := by
    rw [add_lt_add_iff_left]; norm_num
  refine (unfold_T _ _ _).mpr ⟨hab, hbc, ?_⟩
  intro F hF
  obtain ⟨M, hM⟩ := exists_nat_bound_above_omega_pow_omega F
  let k : ℕ := M
  have hM_lt : ∀ u ∈ F, u < (ω : O) ^ (ω : O) + ω → u < (ω : O) ^ (ω : O) + ((2 * k + 1 : ℕ) : O) := by
    intro u hu hult
    by_cases hw : u < (ω : O) ^ (ω : O)
    · exact hw.trans (lt_add_of_pos_right _ (by exact_mod_cast (by omega : 0 < 2 * k + 1)))
    · exact (hM u hu (le_of_not_gt hw) hult).trans (add_nat_lt_iff.mpr (by omega))
  let h : O → O := fun u =>
    if u < (ω : O) ^ (ω : O) + ω then u
    else if u = (ω : O) ^ (ω : O) + ω then (ω : O) ^ (ω : O) + ((2 * k + 1 : ℕ) : O)
    else if u = (ω : O) ^ (ω : O) + ω + 1 then (ω : O) ^ (ω : O) + ((2 * k + 2 : ℕ) : O)
    else (ω : O) ^ (ω : O) + ω
  have hF_cases : ∀ u ∈ F, u < (ω : O) ^ (ω : O) + ω ∨
      u = (ω : O) ^ (ω : O) + ω ∨ u = (ω : O) ^ (ω : O) + ω + 1 ∨ u = (ω : O) ^ (ω : O) + ω + 2 := by
    intro u hu
    have hu3 : u < (ω : O) ^ (ω : O) + ω + 3 := hF u hu
    have hle2 : u ≤ (ω : O) ^ (ω : O) + ω + 2 := by
      have h3 : (ω : O) ^ (ω : O) + ω + 3 = Order.succ ((ω : O) ^ (ω : O) + ω + 2) := by
        rw [Order.succ_eq_add_one, add_assoc ((ω : O) ^ (ω : O) + ω)]; norm_num
      rw [h3, Order.lt_succ_iff] at hu3; exact hu3
    rcases lt_or_eq_of_le hle2 with hlt2 | rfl
    · have hle1 : u ≤ (ω : O) ^ (ω : O) + ω + 1 := by
        have h2 : (ω : O) ^ (ω : O) + ω + 2 = Order.succ ((ω : O) ^ (ω : O) + ω + 1) := by
          rw [Order.succ_eq_add_one, add_assoc ((ω : O) ^ (ω : O) + ω)]; norm_num
        rw [h2, Order.lt_succ_iff] at hlt2; exact hlt2
      rcases lt_or_eq_of_le hle1 with hlt1 | rfl
      · have hle0 : u ≤ (ω : O) ^ (ω : O) + ω := by
          rwa [← Order.succ_eq_add_one, Order.lt_succ_iff] at hlt1
        rcases lt_or_eq_of_le hle0 with hlt0 | rfl
        · exact Or.inl hlt0
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hh0 : h ((ω : O) ^ (ω : O) + ω) = (ω : O) ^ (ω : O) + ((2 * k + 1 : ℕ) : O) := by simp [h]
  have hh1 : h ((ω : O) ^ (ω : O) + ω + 1) = (ω : O) ^ (ω : O) + ((2 * k + 2 : ℕ) : O) := by
    simp [h, not_lt_of_ge h01.le, ne_of_gt h01]
  have hh2 : h ((ω : O) ^ (ω : O) + ω + 2) = (ω : O) ^ (ω : O) + ω := by
    simp [h, not_lt_of_ge hab.le, ne_of_gt hab, ne_of_gt h12]
  have hk1_lt : (ω : O) ^ (ω : O) + ((2 * k + 1 : ℕ) : O) < (ω : O) ^ (ω : O) + ω :=
    (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 _)
  have hk2_lt : (ω : O) ^ (ω : O) + ((2 * k + 2 : ℕ) : O) < (ω : O) ^ (ω : O) + ω :=
    (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 _)
  have hk12 : (ω : O) ^ (ω : O) + ((2 * k + 1 : ℕ) : O) < (ω : O) ^ (ω : O) + ((2 * k + 2 : ℕ) : O) :=
    add_nat_lt_iff.mpr (by omega)
  refine ⟨h, ?_, fun u _ hu => by simp [h, hu], fun _ => hh2, ?_, ?_⟩
  · intro u hu v hv huv
    rcases hF_cases u hu with hu0 | rfl | rfl | rfl <;>
    rcases hF_cases v hv with hv0 | rfl | rfl | rfl
    · simpa [h, hu0, hv0] using huv
    · rw [show h u = u by simp [h, hu0], hh0]; exact hM_lt u hu hu0
    · rw [show h u = u by simp [h, hu0], hh1]; exact (hM_lt u hu hu0).trans hk12
    · rw [show h u = u by simp [h, hu0], hh2]; exact hu0
    · exact absurd huv (not_lt_of_ge hv0.le)
    · exact absurd huv (lt_irrefl _)
    · rw [hh0, hh1]; exact hk12
    · rw [hh0, hh2]; exact hk1_lt
    · exact absurd huv (not_lt_of_ge (hv0.le.trans h01.le))
    · exact absurd huv (not_lt_of_ge h01.le)
    · exact absurd huv (lt_irrefl _)
    · rw [hh1, hh2]; exact hk2_lt
    · exact absurd huv (not_lt_of_ge (hv0.le.trans hab.le))
    · exact absurd huv (not_lt_of_ge hab.le)
    · exact absurd huv (not_lt_of_ge h12.le)
    · exact absurd huv (lt_irrefl _)
  · intro u hu
    rcases hF_cases u hu with hu0 | rfl | rfl | rfl
    · simp only [h, hu0, ↓reduceIte]; exact hu0.trans hab
    · rw [hh0]; exact hk1_lt.trans hab
    · rw [hh1]; exact hk2_lt.trans hab
    · rw [hh2]; exact hab
  · intro a _ b _ c hcF ⟨hc, ht⟩
    rcases hF_cases c hcF with hc0 | rfl | rfl | rfl
    · have ha0 : a < (ω : O) ^ (ω : O) + ω :=
        (((unfold_T _ _ _).mp ht).1.trans ((unfold_T _ _ _).mp ht).2.1).trans hc0
      have hb0 : b < (ω : O) ^ (ω : O) + ω := ((unfold_T _ _ _).mp ht).2.1.trans hc0
      simp only [h, ha0, hb0, hc0, ↓reduceIte]; exact ⟨hc, ht⟩
    · exact absurd ht (not_T_roof_omega_pow_omega_add_omega a b)
    · obtain ⟨rfl, rfl⟩ := (T_roof_omega_pow_omega_add_omega_succ_iff a b).mp ht
      have hhw : h ((ω : O) ^ (ω : O)) = (ω : O) ^ (ω : O) := by
        simp [h, lt_add_of_pos_right _ Ordinal.omega0_pos]
      rw [hhw, hh0, hh1]
      exact ⟨hk2_lt.trans (hab.trans hbc), T_omega_pow_omega_odd k⟩
    · exact absurd ht (not_T_roof_omega_pow_omega_add_omega_add_two a b)

/-! ## 5. Sharpened `Fin 4` lower bounds for all four remaining non-clique tables -/

/-- Sharpened lower bound for `(T, T, F, F)` and `(T, T, T, F)`: `ω^ω + ω ≤ v 0`. -/
theorem omega_pow_omega_add_omega_le_of_two_roofs {v : Fin 4 → O} (hv : StrictMono v)
    (h012 : T (v 0) (v 1) (v 2)) (h013 : T (v 0) (v 1) (v 3)) :
    (ω : O) ^ (ω : O) + ω ≤ v 0 := by
  obtain ⟨x, y, _, _, _, ht⟩ := mid_of_two_roofs h012 h013 (hv (by decide : (2 : Fin 4) < 3))
  exact (first_limit_mid_minimal ht (limit_like_of_T h012)).1

/-- Sharpened lower bound for `(T, F, T, F)` and `(T, T, T, F)`: `ω^ω + ω * 2 ≤ v 0`. -/
theorem omega_pow_omega_add_omega_mul_two_le_of_chain {v : Fin 4 → O}
    (h012 : T (v 0) (v 1) (v 2)) (h023 : T (v 0) (v 2) (v 3)) :
    (ω : O) ^ (ω : O) + ω * 2 ≤ v 0 := by
  obtain ⟨x, y, _, _, ht⟩ := roof_of_chain h012 h023
  have hlim : (ω : O) ∣ v 0 := omega_dvd_of_limit_like (limit_like_of_T h012).2
  have hgt : (ω : O) ^ (ω : O) + ω < v 0 := by
    by_contra! hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · rcases lt_add_omega_iff.mp hlt with hltw | ⟨m, hm⟩
      · obtain ⟨n, k, hn, _, _, hceq⟩ := (T_lt_omega_pow_omega_iff hltw).mp ht
        exact not_omega_dvd_of_add_nat_pos (omega_dvd_of_exactPowDeg hn) (by omega) (hceq ▸ hlim)
      · by_cases hm0 : m = 0
        · rw [hm0, Nat.cast_zero, add_zero] at hm; rw [hm] at ht
          exact no_T_roof_omega_pow_omega x y ht
        · exact not_omega_dvd_of_add_nat_pos omega_dvd_omega_pow_omega (by omega) (hm ▸ hlim)
    · rw [heq] at ht; exact not_T_roof_omega_pow_omega_add_omega x y ht
  -- Since ω ∣ v 0 and ω^ω + ω < v 0, we have ω^ω + ω * 2 ≤ v 0
  have hsub_dvd : (ω : O) ∣ v 0 - ((ω : O) ^ (ω : O) + ω) := by
    have h1 : (ω : O) ∣ (ω : O) ^ (ω : O) + ω :=
      (dvd_add_iff_right omega_dvd_omega_pow_omega).mpr (dvd_refl _)
    have h2 : (ω : O) ∣ ((ω : O) ^ (ω : O) + ω) + (v 0 - ((ω : O) ^ (ω : O) + ω)) := by
      rwa [Ordinal.add_sub_cancel_of_le hgt.le]
    exact (dvd_add_iff_right h1).mp h2
  obtain ⟨q, hq⟩ := hsub_dvd
  have hq0 : q ≠ 0 := by
    rintro rfl; rw [mul_zero] at hq
    have : v 0 = (ω : O) ^ (ω : O) + ω := by
      have h0 := Ordinal.add_sub_cancel_of_le hgt.le; rw [hq, add_zero] at h0; exact h0.symm
    exact ne_of_gt hgt this
  have h1q : (1 : O) ≤ q := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hq0)
  have hω_le : (ω : O) ≤ v 0 - ((ω : O) ^ (ω : O) + ω) := by
    rw [hq]; simpa using mul_le_mul_right h1q (ω : O)
  have hadd := (add_le_add_iff_left ((ω : O) ^ (ω : O) + ω)).mpr hω_le
  rw [Ordinal.add_sub_cancel_of_le hgt.le, add_assoc] at hadd
  have hmul : (ω : O) + ω = ω * 2 := by rw [(by norm_num : (2 : O) = 1 + 1), mul_add, mul_one]
  rwa [hmul] at hadd

/-- Sharpened lower bounds for `(F, F, T, T)` (`{(0,2,3), (1,2,3)}`):
    `ω^ω ≤ v 0` and `ω^ω + ω + 2 < v 3`. -/
theorem shared_top_bounds {v : Fin 4 → O} (hv : StrictMono v)
    (h023 : T (v 0) (v 2) (v 3)) (h123 : T (v 1) (v 2) (v 3)) :
    (ω : O) ^ (ω : O) ≤ v 0 ∧ (ω : O) ^ (ω : O) + ω + 2 < v 3 := by
  have hv3 : (ω : O) ^ (ω : O) + ω + 2 < v 3 := by
    by_contra! hle
    have hle1 : v 3 ≤ (ω : O) ^ (ω : O) + ω + 1 := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · have h2 : (ω : O) ^ (ω : O) + ω + 2 = Order.succ ((ω : O) ^ (ω : O) + ω + 1) := by
          rw [Order.succ_eq_add_one, add_assoc ((ω : O) ^ (ω : O) + ω)]; norm_num
        rw [h2, Order.lt_succ_iff] at hlt; exact hlt
      · rw [heq] at h023; exact absurd h023 (not_T_roof_omega_pow_omega_add_omega_add_two _ _)
    rcases lt_or_eq_of_le hle1 with hlt1 | heq1
    · have hle0 : v 3 ≤ (ω : O) ^ (ω : O) + ω := by
        rwa [← Order.succ_eq_add_one, Order.lt_succ_iff] at hlt1
      rcases lt_or_eq_of_le hle0 with hlt0 | heq0
      · rcases lt_add_omega_iff.mp hlt0 with hltw | ⟨m, hm⟩
        · obtain ⟨_, _, hn0, _, hbeq0, _⟩ := (T_lt_omega_pow_omega_iff hltw).mp h023
          obtain ⟨_, _, hn1, _, hbeq1, _⟩ := (T_lt_omega_pow_omega_iff hltw).mp h123
          exact ne_of_lt (hv (by decide : (0 : Fin 4) < 1))
            (eq_of_add_nat_eq_of_omega_dvd (omega_dvd_of_exactPowDeg hn0)
              (omega_dvd_of_exactPowDeg hn1) (hbeq0.symm.trans hbeq1)).1
        · by_cases hm0 : m = 0
          · rw [hm0, Nat.cast_zero, add_zero] at hm; rw [hm] at h023
            exact no_T_roof_omega_pow_omega _ _ h023
          · have hgtw : (ω : O) ^ (ω : O) < v 3 := by
              rw [hm]; exact lt_add_of_pos_right _ (by exact_mod_cast (by omega : 0 < m))
            obtain ⟨heq0', _⟩ := (T_between_omega_pow_omega_and_add_omega_iff hgtw hlt0).mp h023
            obtain ⟨heq1', _⟩ := (T_between_omega_pow_omega_and_add_omega_iff hgtw hlt0).mp h123
            exact ne_of_lt (hv (by decide : (0 : Fin 4) < 1)) (heq0'.trans heq1'.symm)
      · rw [heq0] at h023; exact not_T_roof_omega_pow_omega_add_omega _ _ h023
    · rw [heq1] at h023 h123
      obtain ⟨heq0', _⟩ := (T_roof_omega_pow_omega_add_omega_succ_iff _ _).mp h023
      obtain ⟨heq1', _⟩ := (T_roof_omega_pow_omega_add_omega_succ_iff _ _).mp h123
      exact ne_of_lt (hv (by decide : (0 : Fin 4) < 1)) (heq0'.trans heq1'.symm)
  have hv0 : (ω : O) ^ (ω : O) ≤ v 0 := by
    by_contra! hlt
    have hv3_ge : (ω : O) ^ (ω : O) ≤ v 3 :=
      ((le_self_add.trans le_self_add).trans hv3.le)
    exact not_T_across_omega_pow_omega hlt hv3_ge h023
  exact ⟨hv0, hv3⟩

end LogicUnity.CrossRepo.TriplesFirstLimitMid
