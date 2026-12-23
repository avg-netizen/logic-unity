import LogicUnity.CrossRepo.JointPinsRankLaws
import LogicUnity.CrossRepo.JointPinsRankSeed
import LogicUnity.CrossRepo.RealizeAbstractTables

/-!
# RECOVER: Universal Adjoint Comparison Law and Cross-Rank Atlas Invariance through n = 4

Resolves item #12 of `BLOCKED-OPUS56.md` (Queue target `RECOVER` in `ROADMAP.md`, components 2 and 12)
by proving:
1. **Exact Adjoint Homomorphism Law** (`adj_app_act`) and **Exact Comparison Trichotomy**
   (`act_app_lt_act_iff`, `act_app_eq_act_iff`, `act_lt_act_app_iff`) for arbitrary strong movers
   `a, b : Self ho` at any limit rank `o`: with `adj b x = min {u < o | x ≤ b(u)}`,
   - `(a · b)(v) < a(x) ↔ v < a(adj b x)`
   - `(a · b)(v) = a(x) ↔ v = a(adj b x) ∧ b(adj b x) = x`
   - `a(x) < (a · b)(v) ↔ a(adj b x) < v ∨ (v = a(adj b x) ∧ x < b(adj b x))`
   Specializing to `v = x` formalizes and settles the unchecked hand argument of
   `agents-2026-12-23/recover-pair/NOTE.md` (`act_app_lt_self_iff`) and yields immediate
   2-line proofs of `app_le_of_le`, `self_app_le`, `self_app_eq_iff_mem_range`, and
   `selfIter_antitone`.
2. **Universal Discontinuity at `κ₁` and Exact Shared Threshold `μ` below `γ 3`**:
   `discontinuous_at_kappa_one`, `mu z`, `adj_z_mu`, `gamma_three_lt_app_mu` (1-line strict
   bound from the adjoint law), `act_z_lt_gamma_three_iff`, `act_num_two_lt_gamma_three_iff`,
   `exists_gap_below_mu`, and `gamma_four_eq_k3 : gamma (universeAlgebra ho) z 4 = κ₃`.
3. **Complete Cross-Rank, Unrelated-Mover Atlas Invariance through `n = 4`**:
   `atlas_eq_of_le_four : ∀ n ≤ 4, Atlas z n = Atlas z' n` for every two strong movers
   `z : Self ho` (at limit rank `o : Ordinal.{u}`) and `z' : Self ho'` (at limit rank
   `o' : Ordinal.{v}`), with exact cardinalities `2, 3, 4, 7, 8`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeAbstractTables AppDyadicCritical
open scoped Classical

universe u v

section UniversalAdjointLaws

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "H" => horizon ho

/-- Helper: `∀ u, belongs L u → objMem u θ → objMem (read c u) x` is a `Form`. -/
private theorem form_all_lt :
    Form (o := o) (I := Fin 3) (J := Unit)
      (fun p y => ∀ u : Space o, belongs (y ()) u → objMem u (p 1) →
        objMem (Hierarchy.read (p 0) u) (p 2)) := by
  apply Form.allObj
  apply Form.imp (Form.hold () (Sum.inr ()))
  apply Form.imp (Form.member (Sum.inr ()) (Sum.inl 1))
  have h : Form (o := o) (I := Fin 3 ⊕ Unit) (J := Unit)
      (fun x _ => ∀ w : Space o, Hierarchy.read (x (Sum.inl 0)) (x (Sum.inr ())) = w →
        objMem w (x (Sum.inl 2))) := by
    apply Form.allObj
    apply Form.imp (Form.value (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inr ())) (Sum.inr ()))
    exact Form.member (Sum.inr ()) (Sum.inl (Sum.inl 2))
  exact h.congr fun x _ => by
    constructor
    · intro h'
      exact h' _ rfl
    · intro h' w hw
      rw [← hw]
      exact h'

/-- Every `x < o` lies below `b(x)`, so `{u < o | x ≤ b(u)}` is nonempty. -/
private theorem adj_nonempty (b : Self ho) (x : Set.Iio o) :
    {u : Set.Iio o | x ≤ (Alg).act b u}.Nonempty :=
  ⟨x, ((Alg).act_strictMono b).le_apply⟩

/-- The left adjoint `b^*(x) = min {u < o | x ≤ b(u)}` of a strong mover `b`. -/
noncomputable def adj (b : Self ho) (x : Set.Iio o) : Set.Iio o :=
  WellFounded.min wellFounded_lt {u : Set.Iio o | x ≤ (Alg).act b u} (adj_nonempty b x)

/-- `x ≤ b(b^*(x))`. -/
theorem le_act_adj (b : Self ho) (x : Set.Iio o) :
    x ≤ (Alg).act b (adj b x) :=
  WellFounded.min_mem wellFounded_lt {u : Set.Iio o | x ≤ (Alg).act b u} (adj_nonempty b x)

/-- **Galois connection**: `b^*(x) ≤ u ↔ x ≤ b(u)`. -/
theorem adj_le_iff (b : Self ho) (x u : Set.Iio o) :
    adj b x ≤ u ↔ x ≤ (Alg).act b u := by
  constructor
  · intro h
    exact (le_act_adj b x).trans (((Alg).act_strictMono b).monotone h)
  · intro h
    exact WellFounded.min_le wellFounded_lt (s := {u : Set.Iio o | x ≤ (Alg).act b u}) h

/-- **Strict Galois connection**: `u < b^*(x) ↔ b(u) < x`. -/
theorem lt_adj_iff (b : Self ho) (u x : Set.Iio o) :
    u < adj b x ↔ (Alg).act b u < x := by
  rw [← not_le, ← not_le, adj_le_iff]

/-- `b^*(b(u)) = u`. -/
theorem adj_act (b : Self ho) (u : Set.Iio o) :
    adj b ((Alg).act b u) = u := by
  apply le_antisymm
  · exact (adj_le_iff b _ _).mpr le_rfl
  · exact ((Alg).act_strictMono b).le_iff_le.mp (le_act_adj b ((Alg).act b u))

/-- `b(b^*(x)) = x ↔ x ∈ range(b)`. -/
theorem act_adj_eq_iff_mem_range (b : Self ho) (x : Set.Iio o) :
    (Alg).act b (adj b x) = x ↔ ∃ u : Set.Iio o, (Alg).act b u = x := by
  constructor
  · intro h; exact ⟨adj b x, h⟩
  · rintro ⟨u, rfl⟩; rw [adj_act]

/-- **Core transfer**: if `v < a(b^*(x))`, then `(a · b)(v) < a(x)`. -/
theorem act_app_lt_act_of_lt_act_adj (a b : Self ho) (v x : Set.Iio o)
    (hv : v < (Alg).act a (adj b x)) :
    (Alg).act ((Alg).app a b) v < (Alg).act a x := by
  let y := adj b x
  obtain ⟨c, hc⟩ := Horizon.code b.val y
  have hbase : ∀ u : Space o, belongs (hierarchy o) u → objMem u ((H).point y) →
      objMem (Hierarchy.read c u) ((H).point x) := by
    intro u hu huy
    obtain ⟨α, rfl⟩ := in_hierarchy.mp hu
    have hαy : α < y := level_lt.mp huy
    have hread : Hierarchy.read c ((H).point α) = (H).point ((Alg).act b α) := by
      change (H).eval c ((H).point α) = (H).point (Horizon.index b.val α)
      rw [hc ((H).point α) (level_lt.mpr hαy)]
      exact (Horizon.point_index b.val α).symm
    change objMem (Hierarchy.read c ((H).point α)) ((H).point x)
    rw [hread]
    exact level_lt.mpr ((lt_adj_iff b α x).mp hαy)
  have htrans := (Strong.form a.prop (form_all_lt (o := o))
    ![c, (H).point y, (H).point x]).mp hbase
  have hv' : (H).inside ((H).point v) ((H).point (Horizon.index a.val y)) := level_lt.mpr hv
  have hspec := htrans ((H).point v) (in_hierarchy.mpr ⟨v, rfl⟩) (by
    change (H).inside ((H).point v) (a.val.val ((H).point y))
    rw [← Horizon.point_index]
    exact hv')
  have hrep : Hierarchy.read (a.val.val c) ((H).point v) =
      (Horizon.dot a.val b.val).val ((H).point v) :=
    Horizon.represented a.val b.val y c hc _ hv'
  change objMem (Hierarchy.read (a.val.val c) ((H).point v)) (a.val.val ((H).point x)) at hspec
  rw [hrep, ← Horizon.point_index, ← Horizon.point_index] at hspec
  exact level_lt.mp hspec

/-- **Exact Comparison Law (strict `<`)**:
`(a · b)(v) < a(x) ↔ v < a(b^*(x))`. -/
theorem act_app_lt_act_iff (a b : Self ho) (v x : Set.Iio o) :
    (Alg).act ((Alg).app a b) v < (Alg).act a x ↔ v < (Alg).act a (adj b x) := by
  constructor
  · intro hlt
    by_contra! hge
    have h1 : (Alg).act a x ≤ (Alg).act a ((Alg).act b (adj b x)) :=
      ((Alg).act_strictMono a).monotone (le_act_adj b x)
    have h2 : (Alg).act a ((Alg).act b (adj b x)) = (Alg).act ((Alg).app a b) ((Alg).act a (adj b x)) :=
      ((Alg).act_app a b (adj b x)).symm
    have h3 : (Alg).act ((Alg).app a b) ((Alg).act a (adj b x)) ≤ (Alg).act ((Alg).app a b) v :=
      ((Alg).act_strictMono ((Alg).app a b)).monotone hge
    exact hlt.not_ge (h1.trans (h2.trans_le h3))
  · exact act_app_lt_act_of_lt_act_adj a b v x

/-- **Adjoint Homomorphism Law**: `(a · b)^*(a(x)) = a(b^*(x))`. -/
theorem adj_app_act (a b : Self ho) (x : Set.Iio o) :
    adj ((Alg).app a b) ((Alg).act a x) = (Alg).act a (adj b x) := by
  apply le_antisymm
  · rw [← not_lt, lt_adj_iff, act_app_lt_act_iff]
    exact lt_irrefl _
  · rw [← not_lt]
    intro hlt
    have h1 := (act_app_lt_act_iff a b (adj ((Alg).app a b) ((Alg).act a x)) x).mpr hlt
    exact h1.not_ge (le_act_adj ((Alg).app a b) ((Alg).act a x))

/-- **Exact Comparison Law (equality)**:
`(a · b)(v) = a(x) ↔ v = a(b^*(x)) ∧ b(b^*(x)) = x`. -/
theorem act_app_eq_act_iff (a b : Self ho) (v x : Set.Iio o) :
    (Alg).act ((Alg).app a b) v = (Alg).act a x ↔
      v = (Alg).act a (adj b x) ∧ (Alg).act b (adj b x) = x := by
  constructor
  · intro heq
    have hv_ge : (Alg).act a (adj b x) ≤ v := by
      rw [← not_lt, ← act_app_lt_act_iff]
      exact heq.not_lt
    rcases hv_ge.eq_or_lt with hveq | hvlt
    · refine ⟨hveq.symm, ?_⟩
      have h1 : (Alg).act a ((Alg).act b (adj b x)) = (Alg).act a x := by
        rw [← (Alg).act_app a b (adj b x), hveq, heq]
      exact ((Alg).act_strictMono a).injective h1
    · exfalso
      have h1 : (Alg).act a x ≤ (Alg).act ((Alg).app a b) ((Alg).act a (adj b x)) := by
        rw [(Alg).act_app]; exact ((Alg).act_strictMono a).monotone (le_act_adj b x)
      have h2 : (Alg).act ((Alg).app a b) ((Alg).act a (adj b x)) < (Alg).act ((Alg).app a b) v :=
        (Alg).act_strictMono ((Alg).app a b) hvlt
      exact (h1.trans_lt h2).ne heq.symm
  · rintro ⟨rfl, hb⟩
    rw [(Alg).act_app, hb]

/-- **Exact Comparison Law (strict `>`)**:
`a(x) < (a · b)(v) ↔ a(b^*(x)) < v ∨ (v = a(b^*(x)) ∧ x < b(b^*(x)))`. -/
theorem act_lt_act_app_iff (a b : Self ho) (v x : Set.Iio o) :
    (Alg).act a x < (Alg).act ((Alg).app a b) v ↔
      (Alg).act a (adj b x) < v ∨ (v = (Alg).act a (adj b x) ∧ x < (Alg).act b (adj b x)) := by
  constructor
  · intro hlt
    have hv_ge : (Alg).act a (adj b x) ≤ v := by
      rw [← not_lt, ← act_app_lt_act_iff]
      exact not_lt_of_gt hlt
    rcases hv_ge.eq_or_lt with hveq | hvlt
    · right
      refine ⟨hveq.symm, lt_of_le_of_ne (le_act_adj b x) ?_⟩
      intro heq
      have := (act_app_eq_act_iff a b v x).mpr ⟨hveq.symm, heq.symm⟩
      exact hlt.ne' this
    · left; exact hvlt
  · rintro (hvlt | ⟨rfl, hblt⟩)
    · have h1 : (Alg).act a x ≤ (Alg).act ((Alg).app a b) ((Alg).act a (adj b x)) := by
        rw [(Alg).act_app]; exact ((Alg).act_strictMono a).monotone (le_act_adj b x)
      exact h1.trans_lt ((Alg).act_strictMono ((Alg).app a b) hvlt)
    · rw [(Alg).act_app]
      exact (Alg).act_strictMono a hblt

/-- **Unchecked hand idea of `agents-2026-12-23/recover-pair/NOTE.md` (now Lean-checked)**:
`(a · b)(x) < a(x) ↔ x < a(b^*(x))`. -/
theorem act_app_lt_self_iff (a b : Self ho) (x : Set.Iio o) :
    (Alg).act ((Alg).app a b) x < (Alg).act a x ↔ x < (Alg).act a (adj b x) :=
  act_app_lt_act_iff a b x x

/-- Equality case for `v = x`: `(a · b)(x) = a(x) ↔ a(b^*(x)) = x ∧ b(b^*(x)) = x`. -/
theorem act_app_eq_self_iff (a b : Self ho) (x : Set.Iio o) :
    (Alg).act ((Alg).app a b) x = (Alg).act a x ↔
      (Alg).act a (adj b x) = x ∧ (Alg).act b (adj b x) = x := by
  rw [act_app_eq_act_iff, eq_comm]

/-- **Universal pointwise domination bound**:
if `b(u) ≤ a(u)` for all `u < o`, then `(a · b)(x) ≤ a(x)` for all `x < o`. -/
theorem app_le_of_le (a b : Self ho)
    (hle : ∀ u : Set.Iio o, (Alg).act b u ≤ (Alg).act a u) (x : Set.Iio o) :
    (Alg).act ((Alg).app a b) x ≤ (Alg).act a x := by
  by_contra! hlt
  rcases (act_lt_act_app_iff a b x x).mp hlt with h1 | ⟨h1, h2⟩
  · exact h1.not_ge ((le_act_adj b x).trans (hle (adj b x)))
  · exact h2.not_ge ((hle (adj b x)).trans_eq h1.symm)

/-- **Universal self-application bound**: `(z · z)(x) ≤ z(x)` for all `z, x`. -/
theorem self_app_le (z : Self ho) (x : Set.Iio o) :
    (Alg).act ((Alg).app z z) x ≤ (Alg).act z x :=
  app_le_of_le z z (fun _ => le_rfl) x

/-- **Exact range characterization**: `(z · z)(x) = z(x) ↔ x ∈ range(z)`. -/
theorem self_app_eq_iff_mem_range (z : Self ho) (x : Set.Iio o) :
    (Alg).act ((Alg).app z z) x = (Alg).act z x ↔ ∃ u : Set.Iio o, (Alg).act z u = x := by
  rw [act_app_eq_self_iff, and_self, act_adj_eq_iff_mem_range]

/-- **Strict self-application inequality off the range**:
`(z · z)(x) < z(x) ↔ x ∉ range(z)`. -/
theorem self_app_lt_iff_not_mem_range (z : Self ho) (x : Set.Iio o) :
    (Alg).act ((Alg).app z z) x < (Alg).act z x ↔ ¬ ∃ u : Set.Iio o, (Alg).act z u = x := by
  rw [← self_app_eq_iff_mem_range]
  exact ⟨ne_of_lt, fun hne => lt_of_le_of_ne (self_app_le z x) hne⟩

/-- Iterated self-application `z, z·z, (z·z)·(z·z), ...`. -/
noncomputable def selfIter (z : Self ho) : ℕ → Self ho
  | 0 => z
  | k + 1 => (Alg).app (selfIter z k) (selfIter z k)

/-- Iterated self-application is pointwise antitone. -/
theorem selfIter_antitone (z : Self ho) {m n : ℕ} (h : m ≤ n) (x : Set.Iio o) :
    (Alg).act (selfIter z n) x ≤ (Alg).act (selfIter z m) x := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (self_app_le (selfIter z _) x).trans ih

end UniversalAdjointLaws

section CriticalAndDiscontinuity

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "H" => horizon ho

private noncomputable abbrev k0 (z : Self ho) : Set.Iio o := (Alg).crit z
private noncomputable abbrev k1 (z : Self ho) : Set.Iio o := (Alg).act z (k0 z)
private noncomputable abbrev k2 (z : Self ho) : Set.Iio o := (Alg).act z (k1 z)
private noncomputable abbrev k3 (z : Self ho) : Set.Iio o := (Alg).act z (k2 z)

private theorem k0_lt_k1 (z : Self ho) : k0 z < k1 z := (Alg).crit_lt z
private theorem k1_lt_k2 (z : Self ho) : k1 z < k2 z := (Alg).act_strictMono z (k0_lt_k1 z)
private theorem k2_lt_k3 (z : Self ho) : k2 z < k3 z := (Alg).act_strictMono z (k1_lt_k2 z)

private theorem num_one (z : Self ho) : num (Alg) z 1 = z := rfl
private theorem num_two (z : Self ho) : num (Alg) z 2 = (Alg).app z z := rfl
private theorem num_three (z : Self ho) : num (Alg) z 3 = (Alg).app (num (Alg) z 2) z := rfl
private theorem num_four (z : Self ho) : num (Alg) z 4 = (Alg).app (num (Alg) z 3) z := rfl
private theorem num_five (z : Self ho) : num (Alg) z 5 = (Alg).app (num (Alg) z 4) z := rfl
private theorem num_six (z : Self ho) : num (Alg) z 6 = (Alg).app (num (Alg) z 5) z := rfl
private theorem num_seven (z : Self ho) : num (Alg) z 7 = (Alg).app (num (Alg) z 6) z := rfl
private theorem num_eight (z : Self ho) : num (Alg) z 8 = (Alg).app (num (Alg) z 7) z := rfl

private theorem gamma_zero (z : Self ho) : gamma (Alg) z 0 = k0 z := rfl
private theorem crit_num_two (z : Self ho) : (Alg).crit (num (Alg) z 2) = k1 z := (Alg).crit_app z z
private theorem gamma_one (z : Self ho) : gamma (Alg) z 1 = k1 z := crit_num_two z

private theorem crit_num_three (z : Self ho) : (Alg).crit (num (Alg) z 3) = k0 z := by
  rw [num_three, (Alg).crit_app, (Alg).crit_fix (num (Alg) z 2) (k0 z)
    (by rw [crit_num_two]; exact k0_lt_k1 z)]

private theorem act_num_two_k1 (z : Self ho) : (Alg).act (num (Alg) z 2) (k1 z) = k2 z := by
  rw [num_two]; exact (Alg).act_app z z (k0 z)

private theorem act_num_two_k2 (z : Self ho) : (Alg).act (num (Alg) z 2) (k2 z) = k3 z := by
  rw [num_two]; exact (Alg).act_app z z (k1 z)

private theorem act_num_three_k0 (z : Self ho) : (Alg).act (num (Alg) z 3) (k0 z) = k2 z := by
  have hfix : (Alg).act (num (Alg) z 2) (k0 z) = k0 z :=
    (Alg).crit_fix (num (Alg) z 2) (k0 z) (by rw [crit_num_two]; exact k0_lt_k1 z)
  rw [num_three, ← hfix, (Alg).act_app, act_num_two_k1]

private theorem crit_num_four (z : Self ho) : (Alg).crit (num (Alg) z 4) = k2 z := by
  rw [num_four, (Alg).crit_app, act_num_three_k0]

private theorem gamma_two (z : Self ho) : gamma (Alg) z 2 = k2 z := crit_num_four z

private theorem crit_num_five (z : Self ho) : (Alg).crit (num (Alg) z 5) = k0 z := by
  rw [num_five, (Alg).crit_app, (Alg).crit_fix (num (Alg) z 4) (k0 z)
    (by rw [crit_num_four]; exact (k0_lt_k1 z).trans (k1_lt_k2 z))]

private theorem act_num_five_k0 (z : Self ho) : (Alg).act (num (Alg) z 5) (k0 z) = k1 z := by
  have hfix0 : (Alg).act (num (Alg) z 4) (k0 z) = k0 z :=
    (Alg).crit_fix (num (Alg) z 4) (k0 z)
      (by rw [crit_num_four]; exact (k0_lt_k1 z).trans (k1_lt_k2 z))
  have hfix1 : (Alg).act (num (Alg) z 4) (k1 z) = k1 z :=
    (Alg).crit_fix (num (Alg) z 4) (k1 z) (by rw [crit_num_four]; exact k1_lt_k2 z)
  rw [num_five, ← hfix0, (Alg).act_app, hfix1]

private theorem crit_num_six (z : Self ho) : (Alg).crit (num (Alg) z 6) = k1 z := by
  rw [num_six, (Alg).crit_app, act_num_five_k0]

private theorem crit_num_seven (z : Self ho) : (Alg).crit (num (Alg) z 7) = k0 z := by
  rw [num_seven, (Alg).crit_app, (Alg).crit_fix (num (Alg) z 6) (k0 z)
    (by rw [crit_num_six]; exact k0_lt_k1 z)]

private theorem act_num_five_k1 (z : Self ho) :
    (Alg).act (num (Alg) z 5) (k1 z) = (Alg).act (num (Alg) z 4) (k2 z) := by
  have hfix1 : (Alg).act (num (Alg) z 4) (k1 z) = k1 z :=
    (Alg).crit_fix (num (Alg) z 4) (k1 z) (by rw [crit_num_four]; exact k1_lt_k2 z)
  rw [num_five, ← hfix1, (Alg).act_app]

private theorem act_num_six_k1 (z : Self ho) :
    (Alg).act (num (Alg) z 6) (k1 z) = (Alg).act (num (Alg) z 4) (k2 z) := by
  rw [num_six, ← act_num_five_k0 z, (Alg).act_app, act_num_five_k1]

private theorem gamma_three_eq_num_four_k2 (z : Self ho) :
    gamma (Alg) z 3 = (Alg).act (num (Alg) z 4) (k2 z) := by
  have hfix : (Alg).act (num (Alg) z 6) (k0 z) = k0 z :=
    (Alg).crit_fix (num (Alg) z 6) (k0 z) (by rw [crit_num_six]; exact k0_lt_k1 z)
  change (Alg).crit (num (Alg) z 8) = _
  rw [num_eight, (Alg).crit_app, num_seven]
  change (Alg).act ((Alg).app (num (Alg) z 6) z) (k0 z) = _
  rw [← hfix, (Alg).act_app, act_num_six_k1]

private theorem gamma_three_eq_num_three_k1 (z : Self ho) :
    gamma (Alg) z 3 = (Alg).act (num (Alg) z 3) (k1 z) := by
  rw [gamma_three_eq_num_four_k2, num_four, ← act_num_three_k0 z, (Alg).act_app]

private theorem k2_lt_gamma_three (z : Self ho) : k2 z < gamma (Alg) z 3 := by
  rw [gamma_three_eq_num_four_k2, ← crit_num_four z]
  exact (Alg).crit_lt (num (Alg) z 4)

private theorem act_num_three_k2 (z : Self ho) :
    (Alg).act (num (Alg) z 3) (k2 z) = k3 z := by
  rw [num_three, ← act_num_two_k1 z, (Alg).act_app, act_num_two_k2]

private theorem gamma_three_lt_k3 (z : Self ho) : gamma (Alg) z 3 < k3 z := by
  rw [gamma_three_eq_num_three_k1, ← act_num_three_k2 z]
  exact (Alg).act_strictMono (num (Alg) z 3) (k1_lt_k2 z)

/-- Local congruence for all products in `A_5` at the inclusive ceiling `γ 4`. -/
private theorem agree_mul_four (z : Self ho) {a b c : ℕ}
    (ha : 0 < a) (ha' : a ≤ 32) (hb : 0 < b) (hb' : b ≤ 32)
    (hval : value 32 a b = c) :
    RealizeAbstractRestriction.Agree (Alg) (gamma (Alg) z 4)
      ((Alg).app (num (Alg) z a) (num (Alg) z b)) (num (Alg) z c) := by
  rw [← hval]
  have hhigh : gamma (Alg) z 4 < (Alg).crit (num (Alg) z 32) := by
    change gamma (Alg) z 4 < gamma (Alg) z 5
    exact RealizeAbstractTables.strict (Alg) z (show 4 < 5 by decide)
  exact RealizeAbstractTables.table_mul (Alg) z 32 hhigh a b ha ha' hb hb'

/-- Explicit multiplication table of the 5th Laver table `A_5` (`N = 32`), 1-indexed. -/
private def a5Row : ℕ → List ℕ
  | 1  => [2, 12, 14, 16, 18, 28, 30, 32]
  | 2  => [3, 12, 15, 16, 19, 28, 31, 32]
  | 3  => [4, 8, 12, 16, 20, 24, 28, 32]
  | 4  => [5, 6, 7, 8, 13, 14, 15, 16, 21, 22, 23, 24, 29, 30, 31, 32]
  | 5  => [6, 24, 30, 32]
  | 6  => [7, 24, 31, 32]
  | 7  => [8, 16, 24, 32]
  | 8  => [9, 10, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28, 29, 30, 31, 32]
  | 9  => [10, 28, 30, 32]
  | 10 => [11, 28, 31, 32]
  | 11 => [12, 16, 28, 32]
  | 12 => [13, 14, 15, 16, 29, 30, 31, 32]
  | 13 => [14, 16, 30, 32]
  | 14 => [15, 16, 31, 32]
  | 15 => [16, 32]
  | 16 => [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]
  | 17 => [18, 28, 30, 32]
  | 18 => [19, 28, 31, 32]
  | 19 => [20, 24, 28, 32]
  | 20 => [21, 22, 23, 24, 29, 30, 31, 32]
  | 21 => [22, 24, 30, 32]
  | 22 => [23, 24, 31, 32]
  | 23 => [24, 32]
  | 24 => [25, 26, 27, 28, 29, 30, 31, 32]
  | 25 => [26, 28, 30, 32]
  | 26 => [27, 28, 31, 32]
  | 27 => [28, 32]
  | 28 => [29, 30, 31, 32]
  | 29 => [30, 32]
  | 30 => [31, 32]
  | 31 => [32]
  | _  => []

private def a5 (a b : ℕ) : ℕ :=
  if a = 32 then b
  else
    let r := a5Row a
    if r.length = 0 then 0 else r.getD ((b - 1) % r.length) 0

private def checkA5Row (a : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 =>
    let x := a5 a (b + 1)
    (a5 a (b + 2) == a5 x (a + 1)) && decide (a < x) && decide (x ≤ 32) && checkA5Row a b

private def checkA5All : ℕ → Bool
  | 0 => true
  | a + 1 => (a5 (a + 1) 1 == a + 2) && checkA5Row (a + 1) 31 && checkA5All a

private theorem checkA5All_ok : checkA5All 31 = true := by decide

private theorem checkA5Row_spec {a n b : ℕ} (h : checkA5Row a n = true) (hb : b < n) :
    a5 a (b + 2) = a5 (a5 a (b + 1)) (a + 1) ∧ a < a5 a (b + 1) ∧ a5 a (b + 1) ≤ 32 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkA5Row, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
    · exact ih h.2 hlt
    · exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

private theorem checkA5All_spec {n a : ℕ} (h : checkA5All n = true) (ha0 : 0 < a) (han : a ≤ n) :
    a5 a 1 = a + 1 ∧ checkA5Row a 31 = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkA5All, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.le_succ_iff.mp han with hle | rfl
    · exact ih h.2 hle
    · exact h.1

/-- Every entry of `a5` agrees with the abstract Laver table `value 32`. -/
private theorem a5_eq_value :
    ∀ a b, 0 < a → a ≤ 32 → 0 < b → b ≤ 32 → a5 a b = value 32 a b := by
  have hmain : ∀ k, k < 32 → ∀ b, 0 < b → b ≤ 32 → a5 (32 - k) b = value 32 (32 - k) b := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk b hb hb32
      cases k with
      | zero =>
        simp only [Nat.sub_zero, a5, ↓reduceIte]
        exact ((value_source 32).top hb hb32).symm
      | succ k =>
        set a := 32 - (k + 1)
        have ha_pos : 0 < a := by omega
        have ha_lt : a < 32 := by omega
        obtain ⟨hfirst, hrow⟩ := checkA5All_spec checkA5All_ok ha_pos (by omega)
        induction b with
        | zero => omega
        | succ b ihb =>
          cases b with
          | zero =>
            rw [hfirst]
            exact ((value_source 32).first ha_pos ha_lt).symm
          | succ b =>
            obtain ⟨hrec, hgt, hle⟩ := checkA5Row_spec hrow (by omega : b < 31)
            have hprev : a5 a (b + 1) = value 32 a (b + 1) := ihb (by omega) (by omega)
            rw [hrec]
            set x := a5 a (b + 1)
            have hk' : 32 - x < k + 1 := by omega
            have hk'32 : 32 - x < 32 := by omega
            have hsub : 32 - (32 - x) = x := by omega
            have hhi := ih (32 - x) hk' hk'32 (a + 1) (by omega) (by omega)
            rw [hsub] at hhi
            rw [hhi, hprev]
            exact ((value_source 32).next ha_pos ha_lt (by omega) (by omega)).symm
  intro a b ha ha32 hb hb32
  have h := hmain (32 - a) (by omega) b hb hb32
  have hsub : 32 - (32 - a) = a := by omega
  rwa [hsub] at h

private theorem value32_of_a5 {a b c : ℕ} (ha : 0 < a) (ha' : a ≤ 32)
    (hb : 0 < b) (hb' : b ≤ 32) (heq : a5 a b = c) : value 32 a b = c :=
  (a5_eq_value a b ha ha' hb hb').symm.trans heq

/-- **Exact fourth critical cap**: `γ 4 = κ₃ = z(κ₂)`. -/
theorem gamma_four_eq_k3 (z : Self ho) : gamma (Alg) z 4 = k3 z := by
  have hval : value 32 1 4 = 16 :=
    value32_of_a5 (by omega) (by omega) (by omega) (by omega) rfl
  have h14 := agree_mul_four z (a := 1) (b := 4) (c := 16)
    (by omega) (by omega) (by omega) (by omega) hval
  have hcrit : (Alg).crit ((Alg).app (num (Alg) z 1) (num (Alg) z 4)) = k3 z := by
    rw [(Alg).crit_app, crit_num_four, num_one]
  exact (h14.crit (.inr le_rfl)).symm.trans hcrit

private theorem act_num_three_lt_k1 (z : Self ho) {y : Set.Iio o} (hy : y < k1 z) :
    (Alg).act (num (Alg) z 3) y = (Alg).act z ((Alg).act z y) := by
  have hfix : (Alg).act (num (Alg) z 2) y = y :=
    (Alg).crit_fix (num (Alg) z 2) y (by rw [crit_num_two]; exact hy)
  calc (Alg).act (num (Alg) z 3) y
      = (Alg).act ((Alg).app (num (Alg) z 2) z) ((Alg).act (num (Alg) z 2) y) := by
          rw [num_three, hfix]
    _ = (Alg).act (num (Alg) z 2) ((Alg).act z y) := (Alg).act_app (num (Alg) z 2) z y
    _ = (Alg).act z ((Alg).act z y) := (Alg).act_app z z y

private theorem act_z_z_lt_gamma_three (z : Self ho) {y : Set.Iio o} (hy : y < k1 z) :
    (Alg).act z ((Alg).act z y) < gamma (Alg) z 3 := by
  rw [← act_num_three_lt_k1 z hy, gamma_three_eq_num_three_k1]
  exact (Alg).act_strictMono (num (Alg) z 3) hy

/-- Helper: `∀ x, belongs L x → objMem x k2 → ∃ u, belongs L u ∧ objMem u k1 ∧ objMem x (read c u)` is a `Form`. -/
private theorem form_cofinal :
    Form (o := o) (I := Fin 3) (J := Unit)
      (fun p y => ∀ x : Space o, belongs (y ()) x → objMem x (p 2) →
        ∃ u : Space o, belongs (y ()) u ∧ objMem u (p 1) ∧
          objMem x (Hierarchy.read (p 0) u)) := by
  apply Form.allObj
  apply Form.imp (Form.hold () (Sum.inr ()))
  apply Form.imp (Form.member (Sum.inr ()) (Sum.inl 2))
  apply Form.exObj
  apply Form.conj (Form.hold () (Sum.inr ()))
  apply Form.conj (Form.member (Sum.inr ()) (Sum.inl (Sum.inl 1)))
  have h : Form (o := o) (I := (Fin 3 ⊕ Unit) ⊕ Unit) (J := Unit)
      (fun x _ => ∃ w : Space o, Hierarchy.read (x (Sum.inl (Sum.inl 0))) (x (Sum.inr ())) = w ∧
        objMem (x (Sum.inl (Sum.inr ()))) w) := by
    apply Form.exObj
    apply Form.conj (Form.value (Sum.inl (Sum.inl (Sum.inl 0))) (Sum.inl (Sum.inr ())) (Sum.inr ()))
    exact Form.member (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ())
  exact h.congr fun x _ => by
    constructor
    · rintro ⟨w, hw, hm⟩; rw [← hw] at hm; exact hm
    · intro hm; exact ⟨_, rfl, hm⟩

/-- **Universal discontinuity at `κ₁`**: every strong mover `z` is bounded below `κ₂` on `κ₁`. -/
theorem discontinuous_at_kappa_one (z : Self ho) :
    ∃ μ : Set.Iio o, μ < k2 z ∧ ∀ y : Set.Iio o, y < k1 z → (Alg).act z y ≤ μ := by
  by_contra! hnot
  obtain ⟨c, hc⟩ := Horizon.code z.val (k1 z)
  have hbase : ∀ x : Space o, belongs (hierarchy o) x → objMem x ((H).point (k2 z)) →
      ∃ u : Space o, belongs (hierarchy o) u ∧ objMem u ((H).point (k1 z)) ∧
        objMem x (Hierarchy.read c u) := by
    intro x hx hxk2
    obtain ⟨μ, rfl⟩ := in_hierarchy.mp hx
    obtain ⟨y, hy, hlt⟩ := hnot μ (level_lt.mp hxk2)
    refine ⟨(H).point y, in_hierarchy.mpr ⟨y, rfl⟩, level_lt.mpr hy, ?_⟩
    have hread : Hierarchy.read c ((H).point y) = (H).point ((Alg).act z y) := by
      change (H).eval c ((H).point y) = (H).point (Horizon.index z.val y)
      rw [hc ((H).point y) (level_lt.mpr hy)]
      exact (Horizon.point_index z.val y).symm
    change objMem ((H).point μ) (Hierarchy.read c ((H).point y))
    rw [hread]
    exact level_lt.mpr hlt
  have htrans := (Strong.form z.prop (form_cofinal (o := o))
    ![c, (H).point (k1 z), (H).point (k2 z)]).mp hbase
  have hspec := htrans ((H).point (gamma (Alg) z 3)) (in_hierarchy.mpr ⟨gamma (Alg) z 3, rfl⟩)
    (by change objMem ((H).point (gamma (Alg) z 3)) (z.val.val ((H).point (k2 z)))
        rw [← Horizon.point_index]
        exact level_lt.mpr (gamma_three_lt_k3 z))
  obtain ⟨u, hu, huk2, hmem⟩ := hspec
  obtain ⟨α, rfl⟩ := in_hierarchy.mp hu
  have hαk2 : α < k2 z := by
    change objMem ((H).point α) (z.val.val ((H).point (k1 z))) at huk2
    rw [← Horizon.point_index] at huk2
    exact level_lt.mp huk2
  have hrep : Hierarchy.read (z.val.val c) ((H).point α) =
      (Horizon.dot z.val z.val).val ((H).point α) :=
    Horizon.represented z.val z.val (k1 z) c hc _ (by
      change (H).inside ((H).point α) ((H).point (k2 z))
      exact level_lt.mpr hαk2)
  change objMem ((H).point (gamma (Alg) z 3)) (Hierarchy.read (z.val.val c) ((H).point α)) at hmem
  rw [hrep, ← Horizon.point_index] at hmem
  have hgt : gamma (Alg) z 3 < (Alg).act z α :=
    (level_lt.mp hmem).trans_le (self_app_le z α)
  obtain ⟨y, hy, hαy⟩ := hnot α hαk2
  have hlt : (Alg).act z α < gamma (Alg) z 3 :=
    ((Alg).act_strictMono z hαy).trans (act_z_z_lt_gamma_three z hy)
  exact hgt.not_gt hlt

/-- The exact supremum `μ = sup_{y < κ₁} z(y)` below `κ₂`. -/
noncomputable def mu (z : Self ho) : Set.Iio o :=
  WellFounded.min wellFounded_lt
    {μ : Set.Iio o | μ < k2 z ∧ ∀ y : Set.Iio o, y < k1 z → (Alg).act z y ≤ μ}
    (discontinuous_at_kappa_one z)

theorem mu_lt_k2 (z : Self ho) : mu z < k2 z :=
  (WellFounded.min_mem wellFounded_lt _ (discontinuous_at_kappa_one z)).1

theorem act_z_le_mu (z : Self ho) {y : Set.Iio o} (hy : y < k1 z) : (Alg).act z y ≤ mu z :=
  (WellFounded.min_mem wellFounded_lt _ (discontinuous_at_kappa_one z)).2 y hy

theorem act_z_lt_mu (z : Self ho) {y : Set.Iio o} (hy : y < k1 z) : (Alg).act z y < mu z := by
  have hpre : IsSuccPrelimit (k1 z).val := by
    rw [← crit_num_two z]
    exact Strong.prelimit (num (Alg) z 2).prop
  let sy : Set.Iio o := ⟨succ y.val, (hpre.succ_lt hy).trans (k1 z).prop⟩
  have hysy : y < sy := lt_succ y.val
  exact ((Alg).act_strictMono z hysy).trans_le (act_z_le_mu z (hpre.succ_lt hy))

theorem lt_mu_exists (z : Self ho) {x : Set.Iio o} (hx : x < mu z) :
    ∃ y : Set.Iio o, y < k1 z ∧ x < (Alg).act z y := by
  by_contra! hall
  have hmem : x ∈ {μ : Set.Iio o | μ < k2 z ∧ ∀ y : Set.Iio o, y < k1 z → (Alg).act z y ≤ μ} :=
    ⟨hx.trans (mu_lt_k2 z), hall⟩
  exact (WellFounded.min_le wellFounded_lt hmem).not_gt hx

theorem k1_lt_mu (z : Self ho) : k1 z < mu z :=
  act_z_lt_mu z (k0_lt_k1 z)

/-- For every `x ∈ [μ, κ₂)`, `z^*(x) = κ₁`. -/
theorem adj_z_eq_k1_of_mem_Ico (z : Self ho) {x : Set.Iio o}
    (hlo : mu z ≤ x) (hhi : x < k2 z) : adj z x = k1 z := by
  apply le_antisymm
  · exact (adj_le_iff z x (k1 z)).mpr hhi.le
  · rw [← not_lt]
    intro hlt
    exact (le_act_adj z x).not_gt ((act_z_lt_mu z hlt).trans_le hlo)

/-- **Strict threshold bound via the Exact Adjoint Law (2 lines)**:
`γ 3 < (z · z)(μ)`. -/
theorem gamma_three_lt_app_mu (z : Self ho) :
    gamma (Alg) z 3 < (Alg).act (num (Alg) z 2) (mu z) := by
  rw [gamma_three_eq_num_three_k1, num_three, act_app_lt_act_iff,
    adj_z_eq_k1_of_mem_Ico z le_rfl (mu_lt_k2 z), act_num_two_k1]
  exact k1_lt_k2 z

/-- **Exact threshold below `γ 3` for `z`**: `z(x) < γ 3 ↔ x < μ`. -/
theorem act_z_lt_gamma_three_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act z x < gamma (Alg) z 3 ↔ x < mu z := by
  constructor
  · intro hlt
    by_contra! hge
    have h1 : gamma (Alg) z 3 < (Alg).act (num (Alg) z 2) x :=
      (gamma_three_lt_app_mu z).trans_le (((Alg).act_strictMono (num (Alg) z 2)).monotone hge)
    exact hlt.not_ge (h1.le.trans (self_app_le z x))
  · intro hx
    obtain ⟨y, hy, hxy⟩ := lt_mu_exists z hx
    exact ((Alg).act_strictMono z hxy).trans (act_z_z_lt_gamma_three z hy)

/-- **Exact threshold below `γ 3` for `z · z`**: `(z · z)(x) < γ 3 ↔ x < μ`. -/
theorem act_num_two_lt_gamma_three_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 2) x < gamma (Alg) z 3 ↔ x < mu z := by
  constructor
  · intro hlt
    by_contra! hge
    exact hlt.not_ge ((gamma_three_lt_app_mu z).le.trans
      (((Alg).act_strictMono (num (Alg) z 2)).monotone hge))
  · intro hx
    exact (self_app_le z x).trans_lt ((act_z_lt_gamma_three_iff z x).mpr hx)

/-- `κ₀ + κ₀ < κ₁` for every strong mover `z`. -/
private theorem k0_add_k0_lt_k1 (z : Self ho) : (k0 z).val + (k0 z).val < (k1 z).val := by
  by_contra! hle
  have hpre1 : IsSuccPrelimit (k1 z).val := by
    rw [← crit_num_two z]
    exact Strong.prelimit (num (Alg) z 2).prop
  have h0lt : (0 : Ordinal.{u}) < (k0 z).val := Strong.positive z.prop
  have h1lt : (1 : Ordinal.{u}) < (k0 z).val := by
    change (1 : Ordinal.{u}) < (firstMove z.val).val
    simpa using (natCast_lt_omega0 1).trans (Strong.above_omega z.prop)
  have h0o : (0 : Ordinal.{u}) < o := h0lt.trans (k0 z).prop
  have h1o : (1 : Ordinal.{u}) < o := h1lt.trans (k0 z).prop
  let z0 : Space o := levels o ⟨0, h0o⟩
  let z1 : Space o := levels o ⟨1, h1o⟩
  have hz01 : z0 ≠ z1 := fun e => by
    have := congrArg Subtype.val ((levels o).injective e)
    exact (zero_ne_one : (0 : Ordinal.{u}) ≠ 1) this
  have hi_lt : succ (succ (succ (k0 z).val)) < (k1 z).val :=
    hpre1.succ_lt (hpre1.succ_lt (hpre1.succ_lt (k0_lt_k1 z)))
  let i : Set.Iio o := ⟨succ (succ (succ (k0 z).val)), hi_lt.trans (k1 z).prop⟩
  let d0 : Set.Iio (k1 z) := ⟨⟨0, h0o⟩, h0lt.trans (k0_lt_k1 z)⟩
  let f : Cut i → Set.Iio (k1 z) := fun x =>
    if h1 : ∃ α : Set.Iio o, α < k0 z ∧ x.val.val = pair z0.val (levels o α).val then
      ⟨h1.choose, h1.choose_spec.1.trans (k0_lt_k1 z)⟩
    else if h2 : ∃ α : Set.Iio o, α < k0 z ∧ x.val.val = pair z1.val (levels o α).val ∧
        (k0 z).val + α.val < (k1 z).val then
      ⟨⟨(k0 z).val + h2.choose.val, h2.choose_spec.2.2.trans (k1 z).prop⟩, h2.choose_spec.2.2⟩
    else d0
  have hsurj : Function.Surjective f := by
    intro β
    by_cases hβ : β.val < k0 z
    · have hr : (pair z0.val (levels o β.val).val).rank < i.val := by
        have h0r : z0.val.rank ≤ (k0 z).val := by
          change (V_ (0 : Ordinal.{u})).rank ≤ (k0 z).val
          rw [rank_vonNeumann]; exact h0lt.le
        have hβr : (levels o β.val).val.rank ≤ (k0 z).val := by
          change (V_ β.val.val).rank ≤ (k0 z).val
          rw [rank_vonNeumann]; exact hβ.le
        exact (pair_bound h0r hβr).trans_lt (lt_succ _)
      let p : Space o := ⟨pair z0.val (levels o β.val).val,
        mem_vonNeumann.mpr (hr.trans i.prop)⟩
      let x : Cut i := ⟨p, rank_lt.mpr hr⟩
      refine ⟨x, ?_⟩
      have hex : ∃ α : Set.Iio o, α < k0 z ∧ x.val.val = pair z0.val (levels o α).val :=
        ⟨β.val, hβ, rfl⟩
      simp only [f, dif_pos hex]
      apply Subtype.ext
      have heq : pair z0.val (levels o hex.choose).val = pair z0.val (levels o β.val).val :=
        hex.choose_spec.2.symm
      exact (levels o).injective (Subtype.ext (pair_inj.mp heq).2)
    · push Not at hβ
      let αv : Ordinal.{u} := β.val.val - (k0 z).val
      have hadd : (k0 z).val + αv = β.val.val := Ordinal.add_sub_cancel_of_le hβ
      have hαlt : αv < (k0 z).val := by
        by_contra! hge
        have hbad : (k1 z).val ≤ β.val.val :=
          hle.trans (by rw [← hadd]; exact add_le_add le_rfl hge)
        exact β.prop.not_ge hbad
      let α : Set.Iio o := ⟨αv, hαlt.trans (k0 z).prop⟩
      have hr : (pair z1.val (levels o α).val).rank < i.val := by
        have h1r : z1.val.rank ≤ (k0 z).val := by
          change (V_ (1 : Ordinal.{u})).rank ≤ (k0 z).val
          rw [rank_vonNeumann]; exact h1lt.le
        have hαr : (levels o α).val.rank ≤ (k0 z).val := by
          change (V_ αv).rank ≤ (k0 z).val
          rw [rank_vonNeumann]; exact hαlt.le
        exact (pair_bound h1r hαr).trans_lt (lt_succ _)
      let p : Space o := ⟨pair z1.val (levels o α).val,
        mem_vonNeumann.mpr (hr.trans i.prop)⟩
      let x : Cut i := ⟨p, rank_lt.mpr hr⟩
      refine ⟨x, ?_⟩
      have hnot1 : ¬ ∃ α' : Set.Iio o, α' < k0 z ∧ x.val.val = pair z0.val (levels o α').val := by
        rintro ⟨α', _, heq⟩
        exact hz01 (Subtype.ext (pair_inj.mp heq).1).symm
      have hex2 : ∃ α' : Set.Iio o, α' < k0 z ∧ x.val.val = pair z1.val (levels o α').val ∧
          (k0 z).val + α'.val < (k1 z).val :=
        ⟨α, hαlt, rfl, by rw [hadd]; exact β.prop⟩
      simp only [f, dif_neg hnot1, dif_pos hex2]
      apply Subtype.ext; apply Subtype.ext
      have heq : pair z1.val (levels o hex2.choose).val = pair z1.val (levels o α).val :=
        hex2.choose_spec.2.1.symm
      have hch : hex2.choose = α := (levels o).injective (Subtype.ext (pair_inj.mp heq).2)
      change (k0 z).val + hex2.choose.val = β.val.val
      rw [hch]; exact hadd
  have hcrit2 : firstMove (num (Alg) z 2).val = k1 z := crit_num_two z
  exact Strong.no_surjection (num (Alg) z 2).prop
    (show i < firstMove (num (Alg) z 2).val from by rw [hcrit2]; exact hi_lt)
    (fun x => ⟨(f x).val, by rw [hcrit2]; exact (f x).prop⟩)
    (fun ⟨β, hβ⟩ => by
      obtain ⟨x, hx⟩ := hsurj ⟨β, by rwa [← hcrit2]⟩
      exact ⟨x, Subtype.ext (congrArg (fun u : Set.Iio (k1 z) => u.val) hx)⟩)

/-- Helper `Form`: `read (p 0)` maps levels below `p 1` strictly monotonically to levels below `p 2`. -/
private theorem form_strict_bounded :
    Form (o := o) (I := Fin 3) (J := Unit)
      (fun p y =>
        (∀ u : Space o, belongs (y ()) u → objMem u (p 1) →
          belongs (y ()) (Hierarchy.read (p 0) u) ∧ objMem (Hierarchy.read (p 0) u) (p 2)) ∧
        (∀ u : Space o, belongs (y ()) u → ∀ v : Space o, belongs (y ()) v →
          objMem u v → objMem v (p 1) →
          objMem (Hierarchy.read (p 0) u) (Hierarchy.read (p 0) v))) := by
  apply Form.conj
  · apply Form.allObj
    apply Form.imp (Form.hold () (Sum.inr ()))
    apply Form.imp (Form.member (Sum.inr ()) (Sum.inl 1))
    have h : Form (o := o) (I := Fin 3 ⊕ Unit) (J := Unit)
        (fun x y => ∃ w : Space o,
          Hierarchy.read (x (Sum.inl 0)) (x (Sum.inr ())) = w ∧
          belongs (y ()) w ∧ objMem w (x (Sum.inl 2))) := by
      apply Form.exObj
      exact Form.conj
        (Form.value (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inr ())) (Sum.inr ()))
        (Form.conj (Form.hold () (Sum.inr ())) (Form.member (Sum.inr ()) (Sum.inl (Sum.inl 2))))
    exact h.congr fun x y => by
      simp only [Function.comp_apply]
      constructor
      · rintro ⟨w, hw, h1, h2⟩; rw [hw]; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨_, rfl, h1, h2⟩
  · apply Form.allObj
    apply Form.imp (Form.hold () (Sum.inr ()))
    apply Form.allObj
    apply Form.imp (Form.hold () (Sum.inr ()))
    apply Form.imp (Form.member (Sum.inl (Sum.inr ())) (Sum.inr ()))
    apply Form.imp (Form.member (Sum.inr ()) (Sum.inl (Sum.inl 1)))
    have h : Form (o := o) (I := (Fin 3 ⊕ Unit) ⊕ Unit) (J := Unit)
        (fun x _ => ∃ w1 : Space o, ∃ w2 : Space o,
          Hierarchy.read (x (Sum.inl (Sum.inl 0))) (x (Sum.inl (Sum.inr ()))) = w1 ∧
          Hierarchy.read (x (Sum.inl (Sum.inl 0))) (x (Sum.inr ())) = w2 ∧
          objMem w1 w2) := by
      apply Form.exObj
      apply Form.exObj
      exact Form.conj
        (Form.value (Sum.inl (Sum.inl (Sum.inl (Sum.inl 0))))
          (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inr ())))
        (Form.conj
          (Form.value (Sum.inl (Sum.inl (Sum.inl (Sum.inl 0))))
            (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ()))
          (Form.member (Sum.inl (Sum.inr ())) (Sum.inr ())))
    exact h.congr fun x _ => by
      simp only [Function.comp_apply]
      constructor
      · rintro ⟨w1, w2, h1, h2, hm⟩; rw [h1, h2]; exact hm
      · intro hm; exact ⟨_, _, rfl, rfl, hm⟩

/-- **Universal off-range witness below `μ`**: there exists `x ∈ (κ₁, μ)` with `x ∉ range(z)`. -/
theorem exists_gap_below_mu (z : Self ho) :
    ∃ x : Set.Iio o, k1 z < x ∧ x < mu z ∧ ∀ y : Set.Iio o, (Alg).act z y ≠ x := by
  have hs_lt : (k0 z).val + (k0 z).val < (k1 z).val := k0_add_k0_lt_k1 z
  let s : Set.Iio o := ⟨(k0 z).val + (k0 z).val, hs_lt.trans (k1 z).prop⟩
  have hpre0 : IsSuccPrelimit (k0 z).val := Strong.prelimit z.prop
  have hpre1 : IsSuccPrelimit (k1 z).val := by
    rw [← crit_num_two z]
    exact Strong.prelimit (num (Alg) z 2).prop
  let g : Set.Iio o → Set.Iio o := fun α =>
    if h : α < k0 z then
      ⟨(k0 z).val + α.val, ((add_lt_add_right (show α.val < (k0 z).val from h) _).trans hs_lt).trans (k1 z).prop⟩
    else k0 z
  have hg_lt_s {α : Set.Iio o} (hα : α < k0 z) : g α < s := by
    simp only [g, dif_pos hα]
    exact add_lt_add_right (show α.val < (k0 z).val from hα) (k0 z).val
  have hg_mono {α β : Set.Iio o} (hαβ : α < β) (hβ : β < k0 z) : g α < g β := by
    have hα : α < k0 z := hαβ.trans hβ
    simp only [g, dif_pos hα, dif_pos hβ]
    exact add_lt_add_right (show α.val < β.val from hαβ) (k0 z).val
  let S : Set (Set.Iio o) := {x | ∀ α : Set.Iio o, α < k0 z → (Alg).act z (g α) ≤ x}
  have hSne : S.Nonempty := ⟨(Alg).act z s, fun α hα => ((Alg).act_strictMono z (hg_lt_s hα)).le⟩
  let x : Set.Iio o := WellFounded.min wellFounded_lt S hSne
  have hx_mem : x ∈ S := WellFounded.min_mem wellFounded_lt S hSne
  have hk1_lt_x : k1 z < x := by
    have h1lt : (1 : Ordinal.{u}) < (k0 z).val := by
      change (1 : Ordinal.{u}) < (firstMove z.val).val
      simpa using (natCast_lt_omega0 1).trans (Strong.above_omega z.prop)
    let a1 : Set.Iio o := ⟨1, h1lt.trans (k0 z).prop⟩
    have hk0_lt_g1 : k0 z < g a1 := by
      simp only [g, dif_pos (show a1 < k0 z from h1lt)]
      exact lt_add_of_pos_right (k0 z).val zero_lt_one
    exact ((Alg).act_strictMono z hk0_lt_g1).trans_le (hx_mem a1 h1lt)
  let F : Space o → Space o := fun u =>
    if h : ∃ α : Set.Iio o, α < k0 z ∧ u = levels o α then
      levels o (g h.choose)
    else u
  have hF_bd : ∀ u : Space o, u.val ∈ (levels o (k0 z)).val →
      (F u).val ∈ (levels o s).val := by
    intro u hu
    by_cases h : ∃ α : Set.Iio o, α < k0 z ∧ u = levels o α
    · simp only [F, dif_pos h]
      exact level_lt.mpr (hg_lt_s h.choose_spec.1)
    · simp only [F, dif_neg h]
      exact mem_vonNeumann.mpr ((mem_vonNeumann.mp hu).trans_le le_self_add)
  obtain ⟨c, hc⟩ := graph_code ho (k0 z) s F hF_bd
  have hc_level {α : Set.Iio o} (hα : α < k0 z) :
      Hierarchy.read c ((H).point α) = (H).point (g α) := by
    have h1 := hc ((H).point α) (level_lt.mpr hα)
    have hex : ∃ α' : Set.Iio o, α' < k0 z ∧ (H).point α = levels o α' := ⟨α, hα, rfl⟩
    rw [h1]
    simp only [F, dif_pos hex]
    have heq : hex.choose = α := (levels o).injective hex.choose_spec.2.symm
    rw [heq]; rfl
  have hbase :
      (∀ u : Space o, belongs (hierarchy o) u → objMem u ((H).point (k0 z)) →
        belongs (hierarchy o) (Hierarchy.read c u) ∧ objMem (Hierarchy.read c u) ((H).point s)) ∧
      (∀ u : Space o, belongs (hierarchy o) u → ∀ v : Space o, belongs (hierarchy o) v →
        objMem u v → objMem v ((H).point (k0 z)) →
        objMem (Hierarchy.read c u) (Hierarchy.read c v)) := by
    refine ⟨?_, ?_⟩
    · intro u hu huk0
      obtain ⟨α, rfl⟩ := in_hierarchy.mp hu
      have hα : α < k0 z := level_lt.mp huk0
      change belongs (hierarchy o) (Hierarchy.read c ((H).point α)) ∧
        objMem (Hierarchy.read c ((H).point α)) ((H).point s)
      rw [hc_level hα]
      exact ⟨in_hierarchy.mpr ⟨g α, rfl⟩, level_lt.mpr (hg_lt_s hα)⟩
    · intro u hu v hv huv hvk0
      obtain ⟨α, rfl⟩ := in_hierarchy.mp hu
      obtain ⟨β, rfl⟩ := in_hierarchy.mp hv
      have hαβ : α < β := level_lt.mp huv
      have hβ : β < k0 z := level_lt.mp hvk0
      change objMem (Hierarchy.read c ((H).point α)) (Hierarchy.read c ((H).point β))
      rw [hc_level (hαβ.trans hβ), hc_level hβ]
      exact level_lt.mpr (hg_mono hαβ hβ)
  have htrans := (Strong.form z.prop (form_strict_bounded (o := o))
    ![c, (H).point (k0 z), (H).point s]).mp hbase
  have hk0_in : objMem ((H).point (k0 z)) (z.val.val ((H).point (k0 z))) := by
    rw [← Horizon.point_index]; exact level_lt.mpr (k0_lt_k1 z)
  obtain ⟨hw_lev, hw_lt⟩ := htrans.1 ((H).point (k0 z)) (in_hierarchy.mpr ⟨k0 z, rfl⟩) hk0_in
  obtain ⟨w, hw_eq⟩ := in_hierarchy.mp hw_lev
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val] at hw_eq hw_lt
  have hw_lt_zs : w < (Alg).act z s := by
    rw [← hw_eq, ← Horizon.point_index] at hw_lt
    exact level_lt.mp hw_lt
  have hw_mem : w ∈ S := by
    intro α hα
    have hlt := htrans.2 ((H).point α) (in_hierarchy.mpr ⟨α, rfl⟩)
      ((H).point (k0 z)) (in_hierarchy.mpr ⟨k0 z, rfl⟩) (level_lt.mpr hα) hk0_in
    simp only [Function.comp_apply, Matrix.cons_val_zero] at hlt
    have hfix : z.val.val ((H).point α) = (H).point α := Strong.below z.prop hα
    have hval : Hierarchy.read (z.val.val c) ((H).point α) = (H).point ((Alg).act z (g α)) := by
      rw [← hfix]
      change (H).eval (z.val.val c) (z.val.val ((H).point α)) = _
      rw [Horizon.Logical.value z.val.prop.1 c ((H).point α)]
      change z.val.val (Hierarchy.read c ((H).point α)) = _
      rw [hc_level hα, ← Horizon.point_index]
      rfl
    rw [hval, ← hw_eq] at hlt
    exact (level_lt.mp hlt).le
  have hx_lt_zs : x < (Alg).act z s :=
    (WellFounded.min_le wellFounded_lt hw_mem).trans_lt hw_lt_zs
  have hzs_lt_mu : (Alg).act z s < mu z := act_z_lt_mu z hs_lt
  refine ⟨x, hk1_lt_x, hx_lt_zs.trans hzs_lt_mu, ?_⟩
  intro y hy
  have hgy : ∀ α : Set.Iio o, α < k0 z → g α < y := by
    intro α hα
    let α' : Set.Iio o := ⟨succ α.val, (hpre0.succ_lt hα).trans (k0 z).prop⟩
    have hα' : α' < k0 z := hpre0.succ_lt hα
    have hlt : (Alg).act z (g α) < (Alg).act z y := by
      rw [hy]
      exact ((Alg).act_strictMono z (hg_mono (lt_succ α.val) hα')).trans_le (hx_mem α' hα')
    exact ((Alg).act_strictMono z).lt_iff_lt.mp hlt
  have hsy : s ≤ y := by
    by_contra! hys
    have hy0 : (k0 z).val ≤ y.val := by
      have h0lt : (0 : Ordinal.{u}) < (k0 z).val := Strong.positive z.prop
      let a0 : Set.Iio o := ⟨0, h0lt.trans (k0 z).prop⟩
      have hg0 : g a0 = k0 z := by
        apply Subtype.ext; simp only [g, dif_pos (show a0 < k0 z from h0lt)]; exact add_zero _
      have := hgy a0 h0lt
      rw [hg0] at this
      exact this.le
    let αv : Ordinal.{u} := y.val - (k0 z).val
    have hadd : (k0 z).val + αv = y.val := Ordinal.add_sub_cancel_of_le hy0
    have hαlt : αv < (k0 z).val := by
      by_contra! hge
      exact hys.not_ge (by change (k0 z).val + (k0 z).val ≤ y.val; rw [← hadd]; exact add_le_add le_rfl hge)
    let α : Set.Iio o := ⟨αv, hαlt.trans (k0 z).prop⟩
    have hga : g α = y := by
      apply Subtype.ext; simp only [g, dif_pos (show α < k0 z from hαlt)]; exact hadd
    exact (hgy α hαlt).ne hga
  have hzs_le_x : (Alg).act z s ≤ x := by
    rw [← hy]; exact ((Alg).act_strictMono z).monotone hsy
  exact hx_lt_zs.not_ge hzs_le_x

end CriticalAndDiscontinuity


/-!
## Part 3. Complete Atlas Invariance for `n = 0, 1, 2, 3, 4`

We adopt the exact `Letters`, `Signature`, `output`, `sig`, and `Atlas` definitions
from `DotRecoverFullOrbitAtlas` and classify `Atlas z n` completely for `n ≤ 4`,
proving that it equals a mover- and rank-independent canonical finite set of
signatures of exact cardinality `2, 3, 4, 7, 8` respectively.
-/

section AtlasInvarianceThroughFour

private theorem gamma_one_eq_k1 {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) :
    gamma (universeAlgebra ho) z 1 = k1 z := crit_num_two z

private theorem gamma_two_eq_k2 {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) :
    gamma (universeAlgebra ho) z 2 = k2 z := crit_num_four z

/-- The `2^n` numeral indices `0, ..., 2^n - 1` (representing numerals `1, ..., 2^n`). -/
abbrev Letters (n : ℕ) := Fin (2 ^ n)

/-- Boolean visibility + strict-comparison signature below `γ n`. -/
abbrev Signature (n : ℕ) := (Letters n → Bool) × (Letters n → Letters n → Bool)

/-- Action of the `(a + 1)`-th numeral of `z` on `x`. -/
noncomputable def output {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) (n : ℕ) (a : Letters n) (x : Set.Iio o) : Set.Iio o :=
  (universeAlgebra ho).act (num (universeAlgebra ho) z (a.val + 1)) x

/-- The finite Boolean signature of `x` at stage `n`. -/
noncomputable def sig {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) (n : ℕ) (x : Set.Iio o) : Signature n :=
  (fun a => decide (output z n a x < gamma (universeAlgebra ho) z n),
   fun a b => decide (output z n a x < output z n b x ∧
     output z n a x < gamma (universeAlgebra ho) z n ∧
     output z n b x < gamma (universeAlgebra ho) z n))

/-- The stage-`n` signature atlas of a strong mover `z`. -/
noncomputable def Atlas {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) (n : ℕ) : Set (Signature n) :=
  Set.range (sig z n)

/-- Canonical signature built from an abstract rank profile `rk : Letters n → Option ℕ`,
    where `none` denotes `≥ γ n` and `some r` denotes the `r`-th strictly increasing
    output below `γ n`. -/
def sigOfRank (n : ℕ) (rk : Letters n → Option ℕ) : Signature n :=
  (fun a => (rk a).isSome,
   fun a b => match rk a, rk b with
     | some r1, some r2 => decide (r1 < r2)
     | _, _ => false)

/-- General signature-matching lemma: if every numeral output matches a strictly
    increasing sequence `v 0 < v 1 < ... < v (K - 1) < γ n` according to `rk`,
    then `sig z n x = sigOfRank n rk`. -/
private theorem sig_eq_sigOfRank {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) (n K : ℕ) (x : Set.Iio o) (v : ℕ → Set.Iio o)
    (rk : Letters n → Option ℕ)
    (hv_mono : ∀ i j, i < j → j < K → v i < v j)
    (hv_lt : ∀ i, i < K → v i < gamma (universeAlgebra ho) z n)
    (hmatch : ∀ a : Letters n, match rk a with
      | none => gamma (universeAlgebra ho) z n ≤ output z n a x
      | some r => r < K ∧ output z n a x = v r) :
    sig z n x = sigOfRank n rk := by
  have hv_lt_iff : ∀ i j, i < K → j < K → (v i < v j ↔ i < j) := by
    intro i j hi hj
    constructor
    · intro h
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hij
      · exact (lt_irrefl _ h).elim
      · exact ((hv_mono j i hji hi).trans h |> lt_irrefl _).elim
    · intro hij
      exact hv_mono i j hij hj
  ext a b
  · simp only [sig, sigOfRank]
    have ha := hmatch a
    cases hr : rk a with
    | none =>
      rw [hr] at ha
      simp [ha.not_gt]
    | some r =>
      rw [hr] at ha
      simp [ha.2, hv_lt r ha.1]
  · simp only [sig, sigOfRank]
    have ha := hmatch a
    have hb := hmatch b
    cases hra : rk a with
    | none =>
      rw [hra] at ha
      simp [ha.not_gt]
    | some r1 =>
      rw [hra] at ha
      cases hrb : rk b with
      | none =>
        rw [hrb] at hb
        simp [hb.not_gt]
      | some r2 =>
        rw [hrb] at hb
        simp only [ha.2, hb.2, hv_lt r1 ha.1, hv_lt r2 hb.1, and_true]
        by_cases hlt : r1 < r2
        · simp [hlt, (hv_lt_iff r1 r2 ha.1 hb.1).mpr hlt]
        · simp [hlt, (hv_lt_iff r1 r2 ha.1 hb.1).not.mpr hlt]

/-! ### Exact `A_5` congruence helpers below `γ 4` -/

private theorem match_mul_four {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) {a b c : ℕ}
    (ha : 0 < a) (ha' : a ≤ 32) (hb : 0 < b) (hb' : b ≤ 32)
    (heq : a5 a b = c) {x : Set.Iio o}
    (hx : x < (universeAlgebra ho).crit (num (universeAlgebra ho) z a)) :
    RealizeAbstractRestriction.MatchAt (gamma (universeAlgebra ho) z 4)
      ((universeAlgebra ho).act (num (universeAlgebra ho) z a)
        ((universeAlgebra ho).act (num (universeAlgebra ho) z b) x))
      ((universeAlgebra ho).act (num (universeAlgebra ho) z c) x) := by
  have hag := agree_mul_four z ha ha' hb hb' (value32_of_a5 ha ha' hb hb' heq)
  have hact := hag.act x
  have hfix : (universeAlgebra ho).act (num (universeAlgebra ho) z a) x = x :=
    (universeAlgebra ho).crit_fix (num (universeAlgebra ho) z a) x hx
  have hlhs : (universeAlgebra ho).act
      ((universeAlgebra ho).app (num (universeAlgebra ho) z a) (num (universeAlgebra ho) z b)) x =
      (universeAlgebra ho).act (num (universeAlgebra ho) z a)
        ((universeAlgebra ho).act (num (universeAlgebra ho) z b) x) := by
    conv_lhs => rw [← hfix]
    exact (universeAlgebra ho).act_app _ _ x
  rwa [hlhs] at hact

private theorem eq_of_match_lt {α : Type*} [LinearOrder α] {γ u v : α}
    (h : RealizeAbstractRestriction.MatchAt γ u v) (hu : u < γ) : v = u :=
  (h (.inl hu.le)).symm

private theorem ge_of_match_ge {α : Type*} [LinearOrder α] {γ u v : α}
    (h : RealizeAbstractRestriction.MatchAt γ u v) (hu : γ ≤ u) : γ ≤ v := by
  by_contra! hv
  have heq : u = v := h (.inr hv.le)
  exact hv.not_ge (heq ▸ hu)

private theorem act_num_four_gamma_three {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) :
    (universeAlgebra ho).act (num (universeAlgebra ho) z 4) (gamma (universeAlgebra ho) z 3) =
      gamma (universeAlgebra ho) z 4 := by
  have hag := agree_mul_four z (a := 4) (b := 8) (c := 16)
    (by omega) (by omega) (by omega) (by omega)
    (value32_of_a5 (by omega) (by omega) (by omega) (by omega) rfl)
  have hcrit : (universeAlgebra ho).crit
      ((universeAlgebra ho).app (num (universeAlgebra ho) z 4) (num (universeAlgebra ho) z 8)) =
      (universeAlgebra ho).act (num (universeAlgebra ho) z 4) (gamma (universeAlgebra ho) z 3) := by
    rw [(universeAlgebra ho).crit_app]; rfl
  exact hcrit.symm.trans (hag.crit (.inr le_rfl))

private theorem act_num_eight_gamma_three {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) :
    (universeAlgebra ho).act (num (universeAlgebra ho) z 8) (gamma (universeAlgebra ho) z 3) =
      gamma (universeAlgebra ho) z 4 := by
  have hag := agree_mul_four z (a := 8) (b := 8) (c := 16)
    (by omega) (by omega) (by omega) (by omega)
    (value32_of_a5 (by omega) (by omega) (by omega) (by omega) rfl)
  have hcrit : (universeAlgebra ho).crit
      ((universeAlgebra ho).app (num (universeAlgebra ho) z 8) (num (universeAlgebra ho) z 8)) =
      (universeAlgebra ho).act (num (universeAlgebra ho) z 8) (gamma (universeAlgebra ho) z 3) := by
    rw [(universeAlgebra ho).crit_app]; rfl
  exact hcrit.symm.trans (hag.crit (.inr le_rfl))

private theorem act_num_ge_self {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) (m : ℕ) (x : Set.Iio o) :
    x ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z m) x :=
  ((universeAlgebra ho).act_strictMono (num (universeAlgebra ho) z m)).le_apply

private theorem act_num_eq_of_lt_k0 {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) {m : ℕ} (hm : 0 < m) {x : Set.Iio o} (hx : x < k0 z) :
    (universeAlgebra ho).act (num (universeAlgebra ho) z m) x = x := by
  apply (universeAlgebra ho).crit_fix
  have hle : k0 z ≤ (universeAlgebra ho).crit (num (universeAlgebra ho) z m) := by
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => exact le_rfl
      | succ m =>
        rw [RealizeAbstractTables.succ (universeAlgebra ho) z (by omega : 0 < m + 1), (universeAlgebra ho).crit_app]
        exact ((universeAlgebra ho).act_strictMono _).le_apply
  exact hx.trans_le hle

private theorem act_num_four_act_num_three {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) (y : Set.Iio o) :
    (universeAlgebra ho).act (num (universeAlgebra ho) z 4)
      ((universeAlgebra ho).act (num (universeAlgebra ho) z 3) y) =
      (universeAlgebra ho).act (num (universeAlgebra ho) z 3) ((universeAlgebra ho).act z y) := by
  rw [num_four, (universeAlgebra ho).act_app]

/-- Zero point in `Set.Iio o` for any strong mover `z`. -/
private noncomputable def zeroPt {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) :
    Set.Iio o :=
  ⟨0, (Strong.positive z.prop).trans (k0 z).prop⟩

private theorem zeroPt_lt_k0 {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) :
    zeroPt z < k0 z :=
  Strong.positive z.prop

/-- Exact evaluation of `num 5..7` and `num 9..15` at `μ`: all are `≥ γ 4`. -/
private theorem ge_gamma_four_at_mu {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho)
    {x : Set.Iio o} (hx : mu z ≤ x) :
    ∀ m ∈ ([5, 6, 7, 9, 10, 11, 13, 14, 15] : List ℕ),
      gamma (universeAlgebra ho) z 4 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z m) x := by
  have hmu_lt_k2 : mu z < k2 z := mu_lt_k2 z
  have hmu_lt_g3 : mu z < gamma (universeAlgebra ho) z 3 := hmu_lt_k2.trans (k2_lt_gamma_three z)
  have h1 : gamma (universeAlgebra ho) z 3 ≤ (universeAlgebra ho).act z (mu z) := by
    by_contra! hlt
    exact (lt_irrefl (mu z)) ((act_z_lt_gamma_three_iff z (mu z)).mp hlt)
  have h2 : gamma (universeAlgebra ho) z 3 ≤
      (universeAlgebra ho).act (num (universeAlgebra ho) z 2) (mu z) := by
    by_contra! hlt
    exact (lt_irrefl (mu z)) ((act_num_two_lt_gamma_three_iff z (mu z)).mp hlt)
  have h3 : gamma (universeAlgebra ho) z 3 ≤
      (universeAlgebra ho).act (num (universeAlgebra ho) z 3) (mu z) := by
    rw [gamma_three_eq_num_three_k1]
    exact ((universeAlgebra ho).act_strictMono _).monotone (k1_lt_mu z).le
  have h5 : gamma (universeAlgebra ho) z 4 ≤
      (universeAlgebra ho).act (num (universeAlgebra ho) z 5) (mu z) :=
    ge_of_match_ge (match_mul_four z (a := 4) (b := 1) (c := 5)
      (by omega) (by omega) (by omega) (by omega) rfl (by rw [crit_num_four]; exact hmu_lt_k2))
      (by rw [← act_num_four_gamma_three z]; exact ((universeAlgebra ho).act_strictMono _).monotone h1)
  have h6 : gamma (universeAlgebra ho) z 4 ≤
      (universeAlgebra ho).act (num (universeAlgebra ho) z 6) (mu z) :=
    ge_of_match_ge (match_mul_four z (a := 4) (b := 2) (c := 6)
      (by omega) (by omega) (by omega) (by omega) rfl (by rw [crit_num_four]; exact hmu_lt_k2))
      (by rw [← act_num_four_gamma_three z]; exact ((universeAlgebra ho).act_strictMono _).monotone h2)
  have h7 : gamma (universeAlgebra ho) z 4 ≤
      (universeAlgebra ho).act (num (universeAlgebra ho) z 7) (mu z) :=
    ge_of_match_ge (match_mul_four z (a := 4) (b := 3) (c := 7)
      (by omega) (by omega) (by omega) (by omega) rfl (by rw [crit_num_four]; exact hmu_lt_k2))
      (by rw [← act_num_four_gamma_three z]; exact ((universeAlgebra ho).act_strictMono _).monotone h3)
  have h9 : gamma (universeAlgebra ho) z 4 ≤
      (universeAlgebra ho).act (num (universeAlgebra ho) z 9) (mu z) :=
    ge_of_match_ge (match_mul_four z (a := 8) (b := 1) (c := 9)
      (by omega) (by omega) (by omega) (by omega) rfl hmu_lt_g3)
      (by rw [← act_num_eight_gamma_three z]; exact ((universeAlgebra ho).act_strictMono _).monotone h1)
  have h10 : gamma (universeAlgebra ho) z 4 ≤
      (universeAlgebra ho).act (num (universeAlgebra ho) z 10) (mu z) :=
    ge_of_match_ge (match_mul_four z (a := 8) (b := 2) (c := 10)
      (by omega) (by omega) (by omega) (by omega) rfl hmu_lt_g3)
      (by rw [← act_num_eight_gamma_three z]; exact ((universeAlgebra ho).act_strictMono _).monotone h2)
  have h11 : gamma (universeAlgebra ho) z 4 ≤
      (universeAlgebra ho).act (num (universeAlgebra ho) z 11) (mu z) :=
    ge_of_match_ge (match_mul_four z (a := 8) (b := 3) (c := 11)
      (by omega) (by omega) (by omega) (by omega) rfl hmu_lt_g3)
      (by rw [← act_num_eight_gamma_three z]; exact ((universeAlgebra ho).act_strictMono _).monotone h3)
  have h13 : gamma (universeAlgebra ho) z 4 ≤
      (universeAlgebra ho).act (num (universeAlgebra ho) z 13) (mu z) :=
    ge_of_match_ge (match_mul_four z (a := 8) (b := 5) (c := 13)
      (by omega) (by omega) (by omega) (by omega) rfl hmu_lt_g3)
      (h5.trans (act_num_ge_self z 8 _))
  have h14 : gamma (universeAlgebra ho) z 4 ≤
      (universeAlgebra ho).act (num (universeAlgebra ho) z 14) (mu z) :=
    ge_of_match_ge (match_mul_four z (a := 8) (b := 6) (c := 14)
      (by omega) (by omega) (by omega) (by omega) rfl hmu_lt_g3)
      (h6.trans (act_num_ge_self z 8 _))
  have h15 : gamma (universeAlgebra ho) z 4 ≤
      (universeAlgebra ho).act (num (universeAlgebra ho) z 15) (mu z) :=
    ge_of_match_ge (match_mul_four z (a := 8) (b := 7) (c := 15)
      (by omega) (by omega) (by omega) (by omega) rfl hmu_lt_g3)
      (h7.trans (act_num_ge_self z 8 _))
  intro m hm
  have hmono : ∀ h : gamma (universeAlgebra ho) z 4 ≤
      (universeAlgebra ho).act (num (universeAlgebra ho) z m) (mu z),
      gamma (universeAlgebra ho) z 4 ≤
        (universeAlgebra ho).act (num (universeAlgebra ho) z m) x :=
    fun h => h.trans (((universeAlgebra ho).act_strictMono _).monotone hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hmono h5
  · exact hmono h6
  · exact hmono h7
  · exact hmono h9
  · exact hmono h10
  · exact hmono h11
  · exact hmono h13
  · exact hmono h14
  · exact hmono h15

/-! ### Canonical finite atlases for `n = 0, 1, 2, 3, 4` -/

private def rk0_0 : Letters 0 → Option ℕ := fun _ => some 0
private def rk0_1 : Letters 0 → Option ℕ := fun _ => none

def canonicalAtlas0 : Set (Signature 0) :=
  {sigOfRank 0 rk0_0, sigOfRank 0 rk0_1}

private def rk1_0 : Letters 1 → Option ℕ := fun _ => some 0
private def rk1_1 : Letters 1 → Option ℕ := fun a => if a.val + 1 = 2 then some 0 else none
private def rk1_2 : Letters 1 → Option ℕ := fun _ => none

def canonicalAtlas1 : Set (Signature 1) :=
  {sigOfRank 1 rk1_0, sigOfRank 1 rk1_1, sigOfRank 1 rk1_2}

private def rk2_0 : Letters 2 → Option ℕ := fun _ => some 0
private def rk2_1 : Letters 2 → Option ℕ := fun a =>
  match a.val + 1 with
  | 2 | 4 => some 0
  | 1 => some 1
  | _ => none
private def rk2_2 : Letters 2 → Option ℕ := fun a => if a.val + 1 = 4 then some 0 else none
private def rk2_3 : Letters 2 → Option ℕ := fun _ => none

def canonicalAtlas2 : Set (Signature 2) :=
  {sigOfRank 2 rk2_0, sigOfRank 2 rk2_1, sigOfRank 2 rk2_2, sigOfRank 2 rk2_3}

private def rk3_0 : Letters 3 → Option ℕ := fun _ => some 0
private def rk3_1 : Letters 3 → Option ℕ := fun a =>
  match a.val + 1 with
  | 2 | 4 | 6 | 8 => some 0
  | 1 | 5 => some 1
  | 3 => some 2
  | _ => none
private def rk3_2 : Letters 3 → Option ℕ := fun a =>
  match a.val + 1 with
  | 4 | 8 => some 0
  | 1 | 2 => some 1
  | _ => none
private def rk3_3 : Letters 3 → Option ℕ := fun a =>
  match a.val + 1 with
  | 4 | 8 => some 0
  | 2 => some 1
  | 1 => some 2
  | _ => none
private def rk3_4 : Letters 3 → Option ℕ := fun a =>
  match a.val + 1 with
  | 4 | 8 => some 0
  | _ => none
private def rk3_5 : Letters 3 → Option ℕ := fun a => if a.val + 1 = 8 then some 0 else none
private def rk3_6 : Letters 3 → Option ℕ := fun _ => none

def canonicalAtlas3 : Set (Signature 3) :=
  {sigOfRank 3 rk3_0, sigOfRank 3 rk3_1, sigOfRank 3 rk3_2, sigOfRank 3 rk3_3,
   sigOfRank 3 rk3_4, sigOfRank 3 rk3_5, sigOfRank 3 rk3_6}

private def rk4_0 : Letters 4 → Option ℕ := fun _ => some 0
private def rk4_1 : Letters 4 → Option ℕ := fun a =>
  match a.val + 1 with
  | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 => some 0
  | 1 | 5 | 9 | 13 => some 1
  | 3 | 11 => some 2
  | 7 => some 3
  | _ => none
private def rk4_2 : Letters 4 → Option ℕ := fun a =>
  match a.val + 1 with
  | 4 | 8 | 12 | 16 => some 0
  | 1 | 2 | 9 | 10 => some 1
  | 3 | 5 | 6 => some 2
  | _ => none
private def rk4_3 : Letters 4 → Option ℕ := fun a =>
  match a.val + 1 with
  | 4 | 8 | 12 | 16 => some 0
  | 2 | 10 => some 1
  | 1 | 9 => some 2
  | 6 => some 3
  | 5 => some 4
  | 3 => some 5
  | _ => none
private def rk4_4 : Letters 4 → Option ℕ := fun a =>
  match a.val + 1 with
  | 4 | 8 | 12 | 16 => some 0
  | 3 => some 1
  | 2 => some 2
  | 1 => some 3
  | _ => none
private def rk4_5 : Letters 4 → Option ℕ := fun a =>
  match a.val + 1 with
  | 8 | 16 => some 0
  | 4 => some 1
  | _ => none
private def rk4_6 : Letters 4 → Option ℕ := fun a => if a.val + 1 = 16 then some 0 else none
private def rk4_7 : Letters 4 → Option ℕ := fun _ => none

def canonicalAtlas4 : Set (Signature 4) :=
  {sigOfRank 4 rk4_0, sigOfRank 4 rk4_1, sigOfRank 4 rk4_2, sigOfRank 4 rk4_3,
   sigOfRank 4 rk4_4, sigOfRank 4 rk4_5, sigOfRank 4 rk4_6, sigOfRank 4 rk4_7}

/-! ### Universal classification for `n = 0, 1, 2` -/

theorem atlas_eq_canonical0 {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) :
    Atlas z 0 = canonicalAtlas0 := by
  have hlt : ∀ x, x < k0 z → sig z 0 x = sigOfRank 0 rk0_0 := by
    intro x hx
    exact sig_eq_sigOfRank z 0 1 x (fun _ => x) rk0_0 (fun _ _ _ _ => by omega)
      (fun _ _ => hx) (fun a => ⟨by omega, act_num_eq_of_lt_k0 z (by omega) hx⟩)
  have hge : ∀ x, k0 z ≤ x → sig z 0 x = sigOfRank 0 rk0_1 := by
    intro x hx
    exact sig_eq_sigOfRank z 0 0 x (fun _ => x) rk0_1 (fun _ _ _ _ => by omega)
      (fun _ _ => by omega) (fun a => hx.trans (act_num_ge_self z (a.val + 1) x))
  ext s
  simp only [Atlas, Set.mem_range, canonicalAtlas0, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    rcases lt_or_ge x (k0 z) with h | h
    · exact .inl (hlt x h)
    · exact .inr (hge x h)
  · rintro (rfl | rfl)
    · exact ⟨zeroPt z, hlt _ (zeroPt_lt_k0 z)⟩
    · exact ⟨k0 z, hge _ le_rfl⟩

theorem atlas_eq_canonical1 {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) :
    Atlas z 1 = canonicalAtlas1 := by
  have hr0 : ∀ x, x < k0 z → sig z 1 x = sigOfRank 1 rk1_0 := by
    intro x hx
    exact sig_eq_sigOfRank z 1 1 x (fun _ => x) rk1_0 (fun _ _ _ _ => by omega)
      (fun _ _ => by rw [gamma_one_eq_k1]; exact hx.trans (k0_lt_k1 z))
      (fun a => ⟨by omega, act_num_eq_of_lt_k0 z (by omega) hx⟩)
  have hr1 : ∀ x, k0 z ≤ x → x < k1 z → sig z 1 x = sigOfRank 1 rk1_1 := by
    intro x hlo hhi
    apply sig_eq_sigOfRank z 1 1 x (fun _ => x) rk1_1 (fun _ _ _ _ => by omega)
      (fun _ _ => by rw [gamma_one_eq_k1]; exact hhi)
    intro a
    fin_cases a
    · change gamma (universeAlgebra ho) z 1 ≤ (universeAlgebra ho).act z x
      rw [gamma_one_eq_k1]
      exact ((universeAlgebra ho).act_strictMono z).monotone hlo
    · refine ⟨by omega, ?_⟩
      exact (universeAlgebra ho).crit_fix (num (universeAlgebra ho) z 2) x
        (by rw [crit_num_two]; exact hhi)
  have hr2 : ∀ x, k1 z ≤ x → sig z 1 x = sigOfRank 1 rk1_2 := by
    intro x hlo
    exact sig_eq_sigOfRank z 1 0 x (fun _ => x) rk1_2 (fun _ _ _ _ => by omega)
      (fun _ _ => by omega) (fun a => by rw [gamma_one_eq_k1]; exact hlo.trans (act_num_ge_self z _ x))
  ext s
  simp only [Atlas, Set.mem_range, canonicalAtlas1, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    rcases lt_or_ge x (k0 z) with h0 | h0
    · exact .inl (hr0 x h0)
    · rcases lt_or_ge x (k1 z) with h1 | h1
      · exact .inr (.inl (hr1 x h0 h1))
      · exact .inr (.inr (hr2 x h1))
  · rintro (rfl | rfl | rfl)
    · exact ⟨zeroPt z, hr0 _ (zeroPt_lt_k0 z)⟩
    · exact ⟨k0 z, hr1 _ le_rfl (k0_lt_k1 z)⟩
    · exact ⟨k1 z, hr2 _ le_rfl⟩

theorem atlas_eq_canonical2 {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) :
    Atlas z 2 = canonicalAtlas2 := by
  have hr0 : ∀ x, x < k0 z → sig z 2 x = sigOfRank 2 rk2_0 := by
    intro x hx
    exact sig_eq_sigOfRank z 2 1 x (fun _ => x) rk2_0 (fun _ _ _ _ => by omega)
      (fun _ _ => by rw [gamma_two_eq_k2]; exact hx.trans ((k0_lt_k1 z).trans (k1_lt_k2 z)))
      (fun a => ⟨by omega, act_num_eq_of_lt_k0 z (by omega) hx⟩)
  have hr1 : ∀ x, k0 z ≤ x → x < k1 z → sig z 2 x = sigOfRank 2 rk2_1 := by
    intro x hlo hhi
    let v : ℕ → Set.Iio o := fun i => if i = 0 then x else (universeAlgebra ho).act z x
    have hzx_ge : k1 z ≤ (universeAlgebra ho).act z x :=
      ((universeAlgebra ho).act_strictMono z).monotone hlo
    have hzx_lt : (universeAlgebra ho).act z x < k2 z :=
      (act_z_lt_mu z hhi).trans (mu_lt_k2 z)
    apply sig_eq_sigOfRank z 2 2 x v rk2_1
    · intro i j hij hj
      have hi : i = 0 := by omega
      have hj' : j = 1 := by omega
      subst hi; subst hj'
      exact hhi.trans_le hzx_ge
    · intro i hi
      rw [gamma_two_eq_k2]
      by_cases h0 : i = 0
      · subst h0; exact hhi.trans (k1_lt_k2 z)
      · simp [v, h0, hzx_lt]
    · intro a
      fin_cases a
      · exact ⟨by omega, rfl⟩
      · refine ⟨by omega, ?_⟩
        exact (universeAlgebra ho).crit_fix (num (universeAlgebra ho) z 2) x
          (by rw [crit_num_two]; exact hhi)
      · change gamma (universeAlgebra ho) z 2 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 3) x
        rw [gamma_two_eq_k2, act_num_three_lt_k1 z hhi]
        exact ((universeAlgebra ho).act_strictMono z).monotone hzx_ge
      · refine ⟨by omega, ?_⟩
        exact (universeAlgebra ho).crit_fix (num (universeAlgebra ho) z 4) x
          (by rw [crit_num_four]; exact hhi.trans (k1_lt_k2 z))
  have hr2 : ∀ x, k1 z ≤ x → x < k2 z → sig z 2 x = sigOfRank 2 rk2_2 := by
    intro x hlo hhi
    apply sig_eq_sigOfRank z 2 1 x (fun _ => x) rk2_2 (fun _ _ _ _ => by omega)
      (fun _ _ => by rw [gamma_two_eq_k2]; exact hhi)
    intro a
    fin_cases a
    · change gamma (universeAlgebra ho) z 2 ≤ (universeAlgebra ho).act z x
      rw [gamma_two_eq_k2]; exact ((universeAlgebra ho).act_strictMono z).monotone hlo
    · change gamma (universeAlgebra ho) z 2 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 2) x
      rw [gamma_two_eq_k2, ← act_num_two_k1 z]
      exact ((universeAlgebra ho).act_strictMono _).monotone hlo
    · change gamma (universeAlgebra ho) z 2 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 3) x
      rw [gamma_two_eq_k2]
      exact (k2_lt_gamma_three z).le.trans
        (by rw [gamma_three_eq_num_three_k1]; exact ((universeAlgebra ho).act_strictMono _).monotone hlo)
    · refine ⟨by omega, ?_⟩
      exact (universeAlgebra ho).crit_fix (num (universeAlgebra ho) z 4) x
        (by rw [crit_num_four]; exact hhi)
  have hr3 : ∀ x, k2 z ≤ x → sig z 2 x = sigOfRank 2 rk2_3 := by
    intro x hlo
    exact sig_eq_sigOfRank z 2 0 x (fun _ => x) rk2_3 (fun _ _ _ _ => by omega)
      (fun _ _ => by omega) (fun a => by rw [gamma_two_eq_k2]; exact hlo.trans (act_num_ge_self z _ x))
  ext s
  simp only [Atlas, Set.mem_range, canonicalAtlas2, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    rcases lt_or_ge x (k0 z) with h0 | h0
    · exact .inl (hr0 x h0)
    · rcases lt_or_ge x (k1 z) with h1 | h1
      · exact .inr (.inl (hr1 x h0 h1))
      · rcases lt_or_ge x (k2 z) with h2 | h2
        · exact .inr (.inr (.inl (hr2 x h1 h2)))
        · exact .inr (.inr (.inr (hr3 x h2)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨zeroPt z, hr0 _ (zeroPt_lt_k0 z)⟩
    · exact ⟨k0 z, hr1 _ le_rfl (k0_lt_k1 z)⟩
    · exact ⟨k1 z, hr2 _ le_rfl (k1_lt_k2 z)⟩
    · exact ⟨k2 z, hr3 _ le_rfl⟩

/-! ### Exact numeral-action lemmas in the 4 interior regions below `γ 3` -/

private theorem region1_vals {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho)
    {x : Set.Iio o} (hlo : k0 z ≤ x) (hhi : x < k1 z) :
    let zx := (universeAlgebra ho).act z x
    let zzx := (universeAlgebra ho).act z zx
    let n7x := (universeAlgebra ho).act (num (universeAlgebra ho) z 3) zx
    x < zx ∧ zx < zzx ∧ zzx < n7x ∧ n7x < gamma (universeAlgebra ho) z 4 ∧
    zzx < gamma (universeAlgebra ho) z 3 ∧ gamma (universeAlgebra ho) z 3 ≤ n7x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 1) x = zx ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 2) x = x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 3) x = zzx ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 4) x = x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 5) x = zx ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 6) x = x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 7) x = n7x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 8) x = x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 9) x = zx ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 10) x = x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 11) x = zzx ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 12) x = x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 13) x = zx ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 14) x = x ∧
    gamma (universeAlgebra ho) z 4 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 15) x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 16) x = x := by
  intro zx zzx n7x
  have hx_k2 : x < k2 z := hhi.trans (k1_lt_k2 z)
  have hx_g3 : x < gamma (universeAlgebra ho) z 3 := hx_k2.trans (k2_lt_gamma_three z)
  have hx_g4 : x < gamma (universeAlgebra ho) z 4 := hx_g3.trans (by rw [gamma_four_eq_k3]; exact gamma_three_lt_k3 z)
  have hzx_ge : k1 z ≤ zx := ((universeAlgebra ho).act_strictMono z).monotone hlo
  have hzx_lt_mu : zx < mu z := act_z_lt_mu z hhi
  have hzx_lt_k2 : zx < k2 z := hzx_lt_mu.trans (mu_lt_k2 z)
  have hzx_lt_g3 : zx < gamma (universeAlgebra ho) z 3 := hzx_lt_k2.trans (k2_lt_gamma_three z)
  have hzx_lt_g4 : zx < gamma (universeAlgebra ho) z 4 := hzx_lt_g3.trans (by rw [gamma_four_eq_k3]; exact gamma_three_lt_k3 z)
  have hzzx_ge : k2 z ≤ zzx := ((universeAlgebra ho).act_strictMono z).monotone hzx_ge
  have hzzx_lt_g3 : zzx < gamma (universeAlgebra ho) z 3 := (act_z_lt_gamma_three_iff z zx).mpr hzx_lt_mu
  have hzzx_lt_g4 : zzx < gamma (universeAlgebra ho) z 4 := hzzx_lt_g3.trans (by rw [gamma_four_eq_k3]; exact gamma_three_lt_k3 z)
  have hn7_ge : gamma (universeAlgebra ho) z 3 ≤ n7x := by
    rw [gamma_three_eq_num_three_k1]; exact ((universeAlgebra ho).act_strictMono _).monotone hzx_ge
  have hn7_lt : n7x < gamma (universeAlgebra ho) z 4 := by
    rw [gamma_four_eq_k3, ← act_num_three_k2 z]
    exact (universeAlgebra ho).act_strictMono _ hzx_lt_k2
  have hn2 : (universeAlgebra ho).act (num (universeAlgebra ho) z 2) x = x :=
    (universeAlgebra ho).crit_fix _ x (by rw [crit_num_two]; exact hhi)
  have hn3 : (universeAlgebra ho).act (num (universeAlgebra ho) z 3) x = zzx :=
    act_num_three_lt_k1 z hhi
  have hn4 : (universeAlgebra ho).act (num (universeAlgebra ho) z 4) x = x :=
    (universeAlgebra ho).crit_fix _ x (by rw [crit_num_four]; exact hx_k2)
  have hn5 : (universeAlgebra ho).act (num (universeAlgebra ho) z 5) x = zx := by
    have hm := match_mul_four z (a := 4) (b := 1) (c := 5)
      (by omega) (by omega) (by omega) (by omega) rfl (by rw [crit_num_four]; exact hx_k2)
    have hfix : (universeAlgebra ho).act (num (universeAlgebra ho) z 4) zx = zx :=
      (universeAlgebra ho).crit_fix _ zx (by rw [crit_num_four]; exact hzx_lt_k2)
    rw [num_one, hfix] at hm
    exact eq_of_match_lt hm hzx_lt_g4
  have hn6 : (universeAlgebra ho).act (num (universeAlgebra ho) z 6) x = x := by
    have hm := match_mul_four z (a := 4) (b := 2) (c := 6)
      (by omega) (by omega) (by omega) (by omega) rfl (by rw [crit_num_four]; exact hx_k2)
    rw [hn2, hn4] at hm
    exact eq_of_match_lt hm hx_g4
  have hn7 : (universeAlgebra ho).act (num (universeAlgebra ho) z 7) x = n7x := by
    have hm := match_mul_four z (a := 4) (b := 3) (c := 7)
      (by omega) (by omega) (by omega) (by omega) rfl (by rw [crit_num_four]; exact hx_k2)
    rw [act_num_four_act_num_three] at hm
    exact eq_of_match_lt hm hn7_lt
  have hn8 : (universeAlgebra ho).act (num (universeAlgebra ho) z 8) x = x :=
    (universeAlgebra ho).crit_fix _ x hx_g3
  have hn9 : (universeAlgebra ho).act (num (universeAlgebra ho) z 9) x = zx := by
    have hm := match_mul_four z (a := 8) (b := 1) (c := 9)
      (by omega) (by omega) (by omega) (by omega) rfl hx_g3
    have hfix : (universeAlgebra ho).act (num (universeAlgebra ho) z 8) zx = zx :=
      (universeAlgebra ho).crit_fix _ zx hzx_lt_g3
    rw [num_one, hfix] at hm
    exact eq_of_match_lt hm hzx_lt_g4
  have hn10 : (universeAlgebra ho).act (num (universeAlgebra ho) z 10) x = x := by
    have hm := match_mul_four z (a := 8) (b := 2) (c := 10)
      (by omega) (by omega) (by omega) (by omega) rfl hx_g3
    rw [hn2, hn8] at hm
    exact eq_of_match_lt hm hx_g4
  have hn11 : (universeAlgebra ho).act (num (universeAlgebra ho) z 11) x = zzx := by
    have hm := match_mul_four z (a := 8) (b := 3) (c := 11)
      (by omega) (by omega) (by omega) (by omega) rfl hx_g3
    have hfix : (universeAlgebra ho).act (num (universeAlgebra ho) z 8) zzx = zzx :=
      (universeAlgebra ho).crit_fix _ zzx hzzx_lt_g3
    rw [hn3, hfix] at hm
    exact eq_of_match_lt hm hzzx_lt_g4
  have hn12 : (universeAlgebra ho).act (num (universeAlgebra ho) z 12) x = x := by
    have hm := match_mul_four z (a := 8) (b := 4) (c := 12)
      (by omega) (by omega) (by omega) (by omega) rfl hx_g3
    rw [hn4, hn8] at hm
    exact eq_of_match_lt hm hx_g4
  have hn13 : (universeAlgebra ho).act (num (universeAlgebra ho) z 13) x = zx := by
    have hm := match_mul_four z (a := 8) (b := 5) (c := 13)
      (by omega) (by omega) (by omega) (by omega) rfl hx_g3
    have hfix : (universeAlgebra ho).act (num (universeAlgebra ho) z 8) zx = zx :=
      (universeAlgebra ho).crit_fix _ zx hzx_lt_g3
    rw [hn5, hfix] at hm
    exact eq_of_match_lt hm hzx_lt_g4
  have hn14 : (universeAlgebra ho).act (num (universeAlgebra ho) z 14) x = x := by
    have hm := match_mul_four z (a := 8) (b := 6) (c := 14)
      (by omega) (by omega) (by omega) (by omega) rfl hx_g3
    rw [hn6, hn8] at hm
    exact eq_of_match_lt hm hx_g4
  have hn15 : gamma (universeAlgebra ho) z 4 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 15) x := by
    have hm := match_mul_four z (a := 8) (b := 7) (c := 15)
      (by omega) (by omega) (by omega) (by omega) rfl hx_g3
    rw [hn7] at hm
    exact ge_of_match_ge hm
      (by rw [← act_num_eight_gamma_three z]; exact ((universeAlgebra ho).act_strictMono _).monotone hn7_ge)
  have hn16 : (universeAlgebra ho).act (num (universeAlgebra ho) z 16) x = x :=
    (universeAlgebra ho).crit_fix _ x hx_g4
  exact ⟨hhi.trans_le hzx_ge, hzx_lt_k2.trans_le hzzx_ge, hzzx_lt_g3.trans_le hn7_ge, hn7_lt,
    hzzx_lt_g3, hn7_ge, rfl, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12, hn13, hn14, hn15, hn16⟩

private theorem region2_vals {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho)
    {x : Set.Iio o} (hlo : k1 z ≤ x) (hhi : x < mu z)
    (hrng : ∃ y, (universeAlgebra ho).act z y = x) :
    let zx := (universeAlgebra ho).act z x
    let n3x := (universeAlgebra ho).act (num (universeAlgebra ho) z 3) x
    x < zx ∧ zx < n3x ∧ n3x < gamma (universeAlgebra ho) z 4 ∧
    zx < gamma (universeAlgebra ho) z 3 ∧ gamma (universeAlgebra ho) z 3 ≤ n3x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 1) x = zx ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 2) x = zx ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 3) x = n3x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 4) x = x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 5) x = n3x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 6) x = n3x ∧
    gamma (universeAlgebra ho) z 4 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 7) x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 8) x = x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 9) x = zx ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 10) x = zx ∧
    gamma (universeAlgebra ho) z 4 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 11) x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 12) x = x ∧
    gamma (universeAlgebra ho) z 4 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 13) x ∧
    gamma (universeAlgebra ho) z 4 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 14) x ∧
    gamma (universeAlgebra ho) z 4 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 15) x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 16) x = x := by
  intro zx n3x
  obtain ⟨y, rfl⟩ := hrng
  have hy_lt_k1 : y < k1 z :=
    ((universeAlgebra ho).act_strictMono z).lt_iff_lt.mp (hhi.trans (mu_lt_k2 z))
  have hx_k2 : (universeAlgebra ho).act z y < k2 z := hhi.trans (mu_lt_k2 z)
  have hx_g3 : (universeAlgebra ho).act z y < gamma (universeAlgebra ho) z 3 := hx_k2.trans (k2_lt_gamma_three z)
  have hx_g4 : (universeAlgebra ho).act z y < gamma (universeAlgebra ho) z 4 :=
    hx_g3.trans (by rw [gamma_four_eq_k3]; exact gamma_three_lt_k3 z)
  have hzx_ge : k2 z ≤ zx := ((universeAlgebra ho).act_strictMono z).monotone hlo
  have hzx_lt_g3 : zx < gamma (universeAlgebra ho) z 3 := (act_z_lt_gamma_three_iff z _).mpr hhi
  have hzx_lt_g4 : zx < gamma (universeAlgebra ho) z 4 :=
    hzx_lt_g3.trans (by rw [gamma_four_eq_k3]; exact gamma_three_lt_k3 z)
  have hn3_ge : gamma (universeAlgebra ho) z 3 ≤ n3x := by
    rw [gamma_three_eq_num_three_k1]; exact ((universeAlgebra ho).act_strictMono _).monotone hlo
  have hn3_lt : n3x < gamma (universeAlgebra ho) z 4 := by
    rw [gamma_four_eq_k3, ← act_num_three_k2 z]
    exact (universeAlgebra ho).act_strictMono _ hx_k2
  have hn2 : (universeAlgebra ho).act (num (universeAlgebra ho) z 2) ((universeAlgebra ho).act z y) = zx :=
    (universeAlgebra ho).act_app z z y
  have hn4 : (universeAlgebra ho).act (num (universeAlgebra ho) z 4) ((universeAlgebra ho).act z y) =
      (universeAlgebra ho).act z y :=
    (universeAlgebra ho).crit_fix _ _ (by rw [crit_num_four]; exact hx_k2)
  have h4zx : (universeAlgebra ho).act (num (universeAlgebra ho) z 4) zx = n3x := by
    change (universeAlgebra ho).act (num (universeAlgebra ho) z 4)
      ((universeAlgebra ho).act z ((universeAlgebra ho).act z y)) = _
    rw [← act_num_three_lt_k1 z hy_lt_k1, act_num_four_act_num_three]
  have hn5 : (universeAlgebra ho).act (num (universeAlgebra ho) z 5) ((universeAlgebra ho).act z y) = n3x := by
    have hm := match_mul_four z (a := 4) (b := 1) (c := 5)
      (by omega) (by omega) (by omega) (by omega) rfl (by rw [crit_num_four]; exact hx_k2)
    rw [num_one, h4zx] at hm
    exact eq_of_match_lt hm hn3_lt
  have hn6 : (universeAlgebra ho).act (num (universeAlgebra ho) z 6) ((universeAlgebra ho).act z y) = n3x := by
    have hm := match_mul_four z (a := 4) (b := 2) (c := 6)
      (by omega) (by omega) (by omega) (by omega) rfl (by rw [crit_num_four]; exact hx_k2)
    rw [hn2, h4zx] at hm
    exact eq_of_match_lt hm hn3_lt
  have hn7 : gamma (universeAlgebra ho) z 4 ≤
      (universeAlgebra ho).act (num (universeAlgebra ho) z 7) ((universeAlgebra ho).act z y) := by
    have hm := match_mul_four z (a := 4) (b := 3) (c := 7)
      (by omega) (by omega) (by omega) (by omega) rfl (by rw [crit_num_four]; exact hx_k2)
    exact ge_of_match_ge hm
      (by rw [← act_num_four_gamma_three z]; exact ((universeAlgebra ho).act_strictMono _).monotone hn3_ge)
  have hn8 : (universeAlgebra ho).act (num (universeAlgebra ho) z 8) ((universeAlgebra ho).act z y) =
      (universeAlgebra ho).act z y :=
    (universeAlgebra ho).crit_fix _ _ hx_g3
  have hn9 : (universeAlgebra ho).act (num (universeAlgebra ho) z 9) ((universeAlgebra ho).act z y) = zx := by
    have hm := match_mul_four z (a := 8) (b := 1) (c := 9)
      (by omega) (by omega) (by omega) (by omega) rfl hx_g3
    have hfix : (universeAlgebra ho).act (num (universeAlgebra ho) z 8) zx = zx :=
      (universeAlgebra ho).crit_fix _ zx hzx_lt_g3
    rw [num_one, hfix] at hm
    exact eq_of_match_lt hm hzx_lt_g4
  have hn10 : (universeAlgebra ho).act (num (universeAlgebra ho) z 10) ((universeAlgebra ho).act z y) = zx := by
    have hm := match_mul_four z (a := 8) (b := 2) (c := 10)
      (by omega) (by omega) (by omega) (by omega) rfl hx_g3
    have hfix : (universeAlgebra ho).act (num (universeAlgebra ho) z 8) zx = zx :=
      (universeAlgebra ho).crit_fix _ zx hzx_lt_g3
    rw [hn2, hfix] at hm
    exact eq_of_match_lt hm hzx_lt_g4
  have hn11 : gamma (universeAlgebra ho) z 4 ≤
      (universeAlgebra ho).act (num (universeAlgebra ho) z 11) ((universeAlgebra ho).act z y) := by
    have hm := match_mul_four z (a := 8) (b := 3) (c := 11)
      (by omega) (by omega) (by omega) (by omega) rfl hx_g3
    exact ge_of_match_ge hm
      (by rw [← act_num_eight_gamma_three z]; exact ((universeAlgebra ho).act_strictMono _).monotone hn3_ge)
  have hn12 : (universeAlgebra ho).act (num (universeAlgebra ho) z 12) ((universeAlgebra ho).act z y) =
      (universeAlgebra ho).act z y := by
    have hm := match_mul_four z (a := 8) (b := 4) (c := 12)
      (by omega) (by omega) (by omega) (by omega) rfl hx_g3
    rw [hn4, hn8] at hm
    exact eq_of_match_lt hm hx_g4
  have hn13 : gamma (universeAlgebra ho) z 4 ≤
      (universeAlgebra ho).act (num (universeAlgebra ho) z 13) ((universeAlgebra ho).act z y) := by
    have hm := match_mul_four z (a := 8) (b := 5) (c := 13)
      (by omega) (by omega) (by omega) (by omega) rfl hx_g3
    rw [hn5] at hm
    exact ge_of_match_ge hm
      (by rw [← act_num_eight_gamma_three z]; exact ((universeAlgebra ho).act_strictMono _).monotone hn3_ge)
  have hn14 : gamma (universeAlgebra ho) z 4 ≤
      (universeAlgebra ho).act (num (universeAlgebra ho) z 14) ((universeAlgebra ho).act z y) := by
    have hm := match_mul_four z (a := 8) (b := 6) (c := 14)
      (by omega) (by omega) (by omega) (by omega) rfl hx_g3
    rw [hn6] at hm
    exact ge_of_match_ge hm
      (by rw [← act_num_eight_gamma_three z]; exact ((universeAlgebra ho).act_strictMono _).monotone hn3_ge)
  have hn15 : gamma (universeAlgebra ho) z 4 ≤
      (universeAlgebra ho).act (num (universeAlgebra ho) z 15) ((universeAlgebra ho).act z y) := by
    have hm := match_mul_four z (a := 8) (b := 7) (c := 15)
      (by omega) (by omega) (by omega) (by omega) rfl hx_g3
    exact ge_of_match_ge hm (hn7.trans (act_num_ge_self z 8 _))
  have hn16 : (universeAlgebra ho).act (num (universeAlgebra ho) z 16) ((universeAlgebra ho).act z y) =
      (universeAlgebra ho).act z y :=
    (universeAlgebra ho).crit_fix _ _ hx_g4
  exact ⟨hx_k2.trans_le hzx_ge, hzx_lt_g3.trans_le hn3_ge, hn3_lt, hzx_lt_g3, hn3_ge,
    rfl, hn2, rfl, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12, hn13, hn14, hn15, hn16⟩

private theorem region3_vals {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho)
    {x : Set.Iio o} (hlo : k1 z ≤ x) (hhi : x < mu z)
    (hnot : ∀ y, (universeAlgebra ho).act z y ≠ x) :
    let n2x := (universeAlgebra ho).act (num (universeAlgebra ho) z 2) x
    let zx := (universeAlgebra ho).act z x
    let n6x := (universeAlgebra ho).act (num (universeAlgebra ho) z 4) n2x
    let n5x := (universeAlgebra ho).act (num (universeAlgebra ho) z 4) zx
    let n3x := (universeAlgebra ho).act (num (universeAlgebra ho) z 3) x
    x < n2x ∧ n2x < zx ∧ zx < n6x ∧ n6x < n5x ∧ n5x < n3x ∧ n3x < gamma (universeAlgebra ho) z 4 ∧
    zx < gamma (universeAlgebra ho) z 3 ∧ gamma (universeAlgebra ho) z 3 ≤ n6x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 1) x = zx ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 2) x = n2x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 3) x = n3x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 4) x = x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 5) x = n5x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 6) x = n6x ∧
    gamma (universeAlgebra ho) z 4 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 7) x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 8) x = x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 9) x = zx ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 10) x = n2x ∧
    gamma (universeAlgebra ho) z 4 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 11) x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 12) x = x ∧
    gamma (universeAlgebra ho) z 4 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 13) x ∧
    gamma (universeAlgebra ho) z 4 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 14) x ∧
    gamma (universeAlgebra ho) z 4 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 15) x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 16) x = x := by
  intro n2x zx n6x n5x n3x
  have hx_k2 : x < k2 z := hhi.trans (mu_lt_k2 z)
  have hx_g3 : x < gamma (universeAlgebra ho) z 3 := hx_k2.trans (k2_lt_gamma_three z)
  have hx_g4 : x < gamma (universeAlgebra ho) z 4 :=
    hx_g3.trans (by rw [gamma_four_eq_k3]; exact gamma_three_lt_k3 z)
  have hn2_ge : k2 z ≤ n2x := by
    rw [← act_num_two_k1 z]; exact ((universeAlgebra ho).act_strictMono _).monotone hlo
  have hn2_lt_zx : n2x < zx :=
    (self_app_lt_iff_not_mem_range z x).mpr (fun ⟨y, hy⟩ => hnot y hy)
  have hzx_lt_g3 : zx < gamma (universeAlgebra ho) z 3 := (act_z_lt_gamma_three_iff z x).mpr hhi
  have hzx_lt_g4 : zx < gamma (universeAlgebra ho) z 4 :=
    hzx_lt_g3.trans (by rw [gamma_four_eq_k3]; exact gamma_three_lt_k3 z)
  have hn2_lt_g3 : n2x < gamma (universeAlgebra ho) z 3 := hn2_lt_zx.trans hzx_lt_g3
  have hn2_lt_g4 : n2x < gamma (universeAlgebra ho) z 4 := hn2_lt_zx.trans hzx_lt_g4
  have hn6_ge : gamma (universeAlgebra ho) z 3 ≤ n6x := by
    rw [gamma_three_eq_num_four_k2]; exact ((universeAlgebra ho).act_strictMono _).monotone hn2_ge
  have hn6_lt_n5 : n6x < n5x := (universeAlgebra ho).act_strictMono _ hn2_lt_zx
  have hadj_lt : adj z x < k1 z := by
    by_contra! hge
    have hmu_le : mu z ≤ x :=
      WellFounded.min_le wellFounded_lt
        (s := {μ : Set.Iio o | μ < k2 z ∧ ∀ y < k1 z, (universeAlgebra ho).act z y ≤ μ})
        ⟨hx_k2, fun y hy => ((lt_adj_iff z y x).mp (hy.trans_le hge)).le⟩
    exact hhi.not_ge hmu_le
  have hx_lt_zadj : x < (universeAlgebra ho).act z (adj z x) :=
    lt_of_le_of_ne (le_act_adj z x) (fun e => hnot (adj z x) e.symm)
  -- Key application of Part 1's Exact Comparison Law `act_app_lt_act_iff`!
  have hn5_lt_n3 : n5x < n3x := by
    change (universeAlgebra ho).act ((universeAlgebra ho).app (num (universeAlgebra ho) z 3) z) zx <
      (universeAlgebra ho).act (num (universeAlgebra ho) z 3) x
    rw [act_app_lt_act_iff (num (universeAlgebra ho) z 3) z zx x, act_num_three_lt_k1 z hadj_lt]
    exact (universeAlgebra ho).act_strictMono z hx_lt_zadj
  have hn3_lt : n3x < gamma (universeAlgebra ho) z 4 := by
    rw [gamma_four_eq_k3, ← act_num_three_k2 z]
    exact (universeAlgebra ho).act_strictMono _ hx_k2
  have hn5_lt : n5x < gamma (universeAlgebra ho) z 4 := hn5_lt_n3.trans hn3_lt
  have hn6_lt : n6x < gamma (universeAlgebra ho) z 4 := hn6_lt_n5.trans hn5_lt
  have hn4 : (universeAlgebra ho).act (num (universeAlgebra ho) z 4) x = x :=
    (universeAlgebra ho).crit_fix _ x (by rw [crit_num_four]; exact hx_k2)
  have hn5 : (universeAlgebra ho).act (num (universeAlgebra ho) z 5) x = n5x := by
    have hm := match_mul_four z (a := 4) (b := 1) (c := 5)
      (by omega) (by omega) (by omega) (by omega) rfl (by rw [crit_num_four]; exact hx_k2)
    rw [num_one] at hm
    exact eq_of_match_lt hm hn5_lt
  have hn6 : (universeAlgebra ho).act (num (universeAlgebra ho) z 6) x = n6x := by
    have hm := match_mul_four z (a := 4) (b := 2) (c := 6)
      (by omega) (by omega) (by omega) (by omega) rfl (by rw [crit_num_four]; exact hx_k2)
    exact eq_of_match_lt hm hn6_lt
  have hn3_ge : gamma (universeAlgebra ho) z 3 ≤ n3x := hn6_ge.trans (hn6_lt_n5.trans hn5_lt_n3).le
  have hn7 : gamma (universeAlgebra ho) z 4 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 7) x := by
    have hm := match_mul_four z (a := 4) (b := 3) (c := 7)
      (by omega) (by omega) (by omega) (by omega) rfl (by rw [crit_num_four]; exact hx_k2)
    exact ge_of_match_ge hm
      (by rw [← act_num_four_gamma_three z]; exact ((universeAlgebra ho).act_strictMono _).monotone hn3_ge)
  have hn8 : (universeAlgebra ho).act (num (universeAlgebra ho) z 8) x = x :=
    (universeAlgebra ho).crit_fix _ x hx_g3
  have hn9 : (universeAlgebra ho).act (num (universeAlgebra ho) z 9) x = zx := by
    have hm := match_mul_four z (a := 8) (b := 1) (c := 9)
      (by omega) (by omega) (by omega) (by omega) rfl hx_g3
    have hfix : (universeAlgebra ho).act (num (universeAlgebra ho) z 8) zx = zx :=
      (universeAlgebra ho).crit_fix _ zx hzx_lt_g3
    rw [num_one, hfix] at hm
    exact eq_of_match_lt hm hzx_lt_g4
  have hn10 : (universeAlgebra ho).act (num (universeAlgebra ho) z 10) x = n2x := by
    have hm := match_mul_four z (a := 8) (b := 2) (c := 10)
      (by omega) (by omega) (by omega) (by omega) rfl hx_g3
    have hfix : (universeAlgebra ho).act (num (universeAlgebra ho) z 8) n2x = n2x :=
      (universeAlgebra ho).crit_fix _ n2x hn2_lt_g3
    rw [hfix] at hm
    exact eq_of_match_lt hm hn2_lt_g4
  have hn11 : gamma (universeAlgebra ho) z 4 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 11) x := by
    have hm := match_mul_four z (a := 8) (b := 3) (c := 11)
      (by omega) (by omega) (by omega) (by omega) rfl hx_g3
    exact ge_of_match_ge hm
      (by rw [← act_num_eight_gamma_three z]; exact ((universeAlgebra ho).act_strictMono _).monotone hn3_ge)
  have hn12 : (universeAlgebra ho).act (num (universeAlgebra ho) z 12) x = x := by
    have hm := match_mul_four z (a := 8) (b := 4) (c := 12)
      (by omega) (by omega) (by omega) (by omega) rfl hx_g3
    rw [hn4, hn8] at hm
    exact eq_of_match_lt hm hx_g4
  have hn13 : gamma (universeAlgebra ho) z 4 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 13) x := by
    have hm := match_mul_four z (a := 8) (b := 5) (c := 13)
      (by omega) (by omega) (by omega) (by omega) rfl hx_g3
    rw [hn5] at hm
    exact ge_of_match_ge hm
      (by rw [← act_num_eight_gamma_three z]; exact ((universeAlgebra ho).act_strictMono _).monotone (hn6_ge.trans hn6_lt_n5.le))
  have hn14 : gamma (universeAlgebra ho) z 4 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 14) x := by
    have hm := match_mul_four z (a := 8) (b := 6) (c := 14)
      (by omega) (by omega) (by omega) (by omega) rfl hx_g3
    rw [hn6] at hm
    exact ge_of_match_ge hm
      (by rw [← act_num_eight_gamma_three z]; exact ((universeAlgebra ho).act_strictMono _).monotone hn6_ge)
  have hn15 : gamma (universeAlgebra ho) z 4 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 15) x := by
    have hm := match_mul_four z (a := 8) (b := 7) (c := 15)
      (by omega) (by omega) (by omega) (by omega) rfl hx_g3
    exact ge_of_match_ge hm (hn7.trans (act_num_ge_self z 8 _))
  have hn16 : (universeAlgebra ho).act (num (universeAlgebra ho) z 16) x = x :=
    (universeAlgebra ho).crit_fix _ x hx_g4
  exact ⟨hx_k2.trans_le hn2_ge, hn2_lt_zx, hzx_lt_g3.trans_le hn6_ge, hn6_lt_n5, hn5_lt_n3, hn3_lt,
    hzx_lt_g3, hn6_ge, rfl, rfl, rfl, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12, hn13, hn14, hn15, hn16⟩

private theorem region4_vals {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho)
    {x : Set.Iio o} (hlo : mu z ≤ x) (hhi : x < k2 z) :
    let n3x := (universeAlgebra ho).act (num (universeAlgebra ho) z 3) x
    let n2x := (universeAlgebra ho).act (num (universeAlgebra ho) z 2) x
    let zx := (universeAlgebra ho).act z x
    x < n3x ∧ n3x < n2x ∧ n2x < zx ∧ zx < gamma (universeAlgebra ho) z 4 ∧
    gamma (universeAlgebra ho) z 3 ≤ n3x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 4) x = x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 8) x = x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 12) x = x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z 16) x = x := by
  intro n3x n2x zx
  have hx_g3 : x < gamma (universeAlgebra ho) z 3 := hhi.trans (k2_lt_gamma_three z)
  have hx_g4 : x < gamma (universeAlgebra ho) z 4 :=
    hx_g3.trans (by rw [gamma_four_eq_k3]; exact gamma_three_lt_k3 z)
  have hadj : adj z x = k1 z := adj_z_eq_k1_of_mem_Ico z hlo hhi
  have hn3_ge : gamma (universeAlgebra ho) z 3 ≤ n3x := by
    rw [gamma_three_eq_num_three_k1]
    exact ((universeAlgebra ho).act_strictMono _).monotone ((k1_lt_mu z).le.trans hlo)
  -- Reverse ordering via Part 1's Exact Comparison Law `act_app_lt_act_iff`!
  have hn3_lt_n2 : n3x < n2x := by
    change (universeAlgebra ho).act ((universeAlgebra ho).app (num (universeAlgebra ho) z 2) z) x <
      (universeAlgebra ho).act (num (universeAlgebra ho) z 2) x
    rw [act_app_lt_act_iff (num (universeAlgebra ho) z 2) z x x, hadj, act_num_two_k1]
    exact hhi
  have hn2_lt_zx : n2x < zx := by
    change (universeAlgebra ho).act ((universeAlgebra ho).app z z) x < (universeAlgebra ho).act z x
    rw [act_app_lt_act_iff z z x x, hadj]
    exact hhi
  have hzx_lt : zx < gamma (universeAlgebra ho) z 4 := by
    rw [gamma_four_eq_k3]
    exact (universeAlgebra ho).act_strictMono z hhi
  have hn4 : (universeAlgebra ho).act (num (universeAlgebra ho) z 4) x = x :=
    (universeAlgebra ho).crit_fix _ x (by rw [crit_num_four]; exact hhi)
  have hn8 : (universeAlgebra ho).act (num (universeAlgebra ho) z 8) x = x :=
    (universeAlgebra ho).crit_fix _ x hx_g3
  have hn12 : (universeAlgebra ho).act (num (universeAlgebra ho) z 12) x = x := by
    have hm := match_mul_four z (a := 8) (b := 4) (c := 12)
      (by omega) (by omega) (by omega) (by omega) rfl hx_g3
    rw [hn4, hn8] at hm
    exact eq_of_match_lt hm hx_g4
  have hn16 : (universeAlgebra ho).act (num (universeAlgebra ho) z 16) x = x :=
    (universeAlgebra ho).crit_fix _ x hx_g4
  exact ⟨hx_g3.trans_le hn3_ge, hn3_lt_n2, hn2_lt_zx, hzx_lt, hn3_ge, hn4, hn8, hn12, hn16⟩

/-! ### Universal classification for `n = 3` and `n = 4` -/

theorem atlas_eq_canonical3 {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) :
    Atlas z 3 = canonicalAtlas3 := by
  have hg3_gt_k2 : k2 z < gamma (universeAlgebra ho) z 3 := k2_lt_gamma_three z
  have hr0 : ∀ x, x < k0 z → sig z 3 x = sigOfRank 3 rk3_0 := by
    intro x hx
    exact sig_eq_sigOfRank z 3 1 x (fun _ => x) rk3_0 (fun _ _ _ _ => by omega)
      (fun _ _ => hx.trans ((k0_lt_k1 z).trans ((k1_lt_k2 z).trans hg3_gt_k2)))
      (fun a => ⟨by omega, act_num_eq_of_lt_k0 z (by omega) hx⟩)
  have hr1 : ∀ x, k0 z ≤ x → x < k1 z → sig z 3 x = sigOfRank 3 rk3_1 := by
    intro x hlo hhi
    obtain ⟨h01, h12, _, _, h2g3, hn7g3, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := region1_vals z hlo hhi
    let v : ℕ → Set.Iio o := fun
      | 0 => x
      | 1 => (universeAlgebra ho).act z x
      | _ => (universeAlgebra ho).act z ((universeAlgebra ho).act z x)
    apply sig_eq_sigOfRank z 3 3 x v rk3_1
    · intro i j hij hj
      have hi : i < _ := hij.trans hj
      interval_cases i <;> interval_cases j <;> simp only [v]
      · exact h01
      · exact h01.trans h12
      · exact h12
    · intro i hi
      interval_cases i <;> simp only [v]
      · exact (h01.trans h12).trans h2g3
      · exact h12.trans h2g3
      · exact h2g3
    · intro a
      fin_cases a
      · exact ⟨by omega, h1⟩
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h3⟩
      · exact ⟨by omega, h4⟩
      · exact ⟨by omega, h5⟩
      · exact ⟨by omega, h6⟩
      · change gamma (universeAlgebra ho) z 3 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 7) x
        rw [h7]; exact hn7g3
      · exact ⟨by omega, h8⟩
  have hr2 : ∀ x, k1 z ≤ x → x < mu z → (∃ y, (universeAlgebra ho).act z y = x) →
      sig z 3 x = sigOfRank 3 rk3_2 := by
    intro x hlo hhi hrng
    obtain ⟨h01, _, _, h1g3, hn3g3, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := region2_vals z hlo hhi hrng
    have hg3_le_g4 : gamma (universeAlgebra ho) z 3 ≤ gamma (universeAlgebra ho) z 4 :=
      (by rw [gamma_four_eq_k3]; exact (gamma_three_lt_k3 z).le)
    let v : ℕ → Set.Iio o := fun
      | 0 => x
      | _ => (universeAlgebra ho).act z x
    apply sig_eq_sigOfRank z 3 2 x v rk3_2
    · intro i j hij hj
      have hi : i = 0 := by omega
      have hj' : j = 1 := by omega
      subst hi; subst hj'; exact h01
    · intro i hi
      interval_cases i
      · exact h01.trans h1g3
      · exact h1g3
    · intro a
      fin_cases a
      · exact ⟨by omega, h1⟩
      · exact ⟨by omega, h2⟩
      · change gamma (universeAlgebra ho) z 3 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 3) x
        rw [h3]; exact hn3g3
      · exact ⟨by omega, h4⟩
      · change gamma (universeAlgebra ho) z 3 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 5) x
        rw [h5]; exact hn3g3
      · change gamma (universeAlgebra ho) z 3 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 6) x
        rw [h6]; exact hn3g3
      · exact hg3_le_g4.trans h7
      · exact ⟨by omega, h8⟩
  have hr3 : ∀ x, k1 z ≤ x → x < mu z → (∀ y, (universeAlgebra ho).act z y ≠ x) →
      sig z 3 x = sigOfRank 3 rk3_3 := by
    intro x hlo hhi hnot
    obtain ⟨h01, h12, _, h34, h45, _, h2g3, hn6g3, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ :=
      region3_vals z hlo hhi hnot
    have hg3_le_g4 : gamma (universeAlgebra ho) z 3 ≤ gamma (universeAlgebra ho) z 4 :=
      (by rw [gamma_four_eq_k3]; exact (gamma_three_lt_k3 z).le)
    let v : ℕ → Set.Iio o := fun
      | 0 => x
      | 1 => (universeAlgebra ho).act (num (universeAlgebra ho) z 2) x
      | _ => (universeAlgebra ho).act z x
    apply sig_eq_sigOfRank z 3 3 x v rk3_3
    · intro i j hij hj
      have hi : i < _ := hij.trans hj
      interval_cases i <;> interval_cases j <;> simp only [v]
      · exact h01
      · exact h01.trans h12
      · exact h12
    · intro i hi
      interval_cases i <;> simp only [v]
      · exact (h01.trans h12).trans h2g3
      · exact h12.trans h2g3
      · exact h2g3
    · intro a
      fin_cases a
      · exact ⟨by omega, h1⟩
      · exact ⟨by omega, h2⟩
      · change gamma (universeAlgebra ho) z 3 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 3) x
        rw [h3]; exact hn6g3.trans (h34.trans h45).le
      · exact ⟨by omega, h4⟩
      · change gamma (universeAlgebra ho) z 3 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 5) x
        rw [h5]; exact hn6g3.trans h34.le
      · change gamma (universeAlgebra ho) z 3 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 6) x
        rw [h6]; exact hn6g3
      · exact hg3_le_g4.trans h7
      · exact ⟨by omega, h8⟩
  have hr4 : ∀ x, mu z ≤ x → x < k2 z → sig z 3 x = sigOfRank 3 rk3_4 := by
    intro x hlo hhi
    obtain ⟨_, h32, h21, _, hn3g3, h4, h8, _⟩ := region4_vals z hlo hhi
    have hg3_le_g4 : gamma (universeAlgebra ho) z 3 ≤ gamma (universeAlgebra ho) z 4 :=
      (by rw [gamma_four_eq_k3]; exact (gamma_three_lt_k3 z).le)
    have hmu := ge_gamma_four_at_mu z hlo
    apply sig_eq_sigOfRank z 3 1 x (fun _ => x) rk3_4 (fun _ _ _ _ => by omega)
      (fun _ _ => hhi.trans hg3_gt_k2)
    intro a
    fin_cases a
    · exact hn3g3.trans (h32.trans h21).le
    · exact hn3g3.trans h32.le
    · exact hn3g3
    · exact ⟨by omega, h4⟩
    · exact hg3_le_g4.trans (hmu 5 (by decide))
    · exact hg3_le_g4.trans (hmu 6 (by decide))
    · exact hg3_le_g4.trans (hmu 7 (by decide))
    · exact ⟨by omega, h8⟩
  have hr5 : ∀ x, k2 z ≤ x → x < gamma (universeAlgebra ho) z 3 → sig z 3 x = sigOfRank 3 rk3_5 := by
    intro x hlo hhi
    have hg3_le_g4 : gamma (universeAlgebra ho) z 3 ≤ gamma (universeAlgebra ho) z 4 :=
      (by rw [gamma_four_eq_k3]; exact (gamma_three_lt_k3 z).le)
    have hmu := ge_gamma_four_at_mu z ((mu_lt_k2 z).le.trans hlo)
    apply sig_eq_sigOfRank z 3 1 x (fun _ => x) rk3_5 (fun _ _ _ _ => by omega)
      (fun _ _ => hhi)
    intro a
    fin_cases a
    · exact hg3_le_g4.trans (by rw [gamma_four_eq_k3]; exact ((universeAlgebra ho).act_strictMono z).monotone hlo)
    · exact hg3_le_g4.trans (by rw [gamma_four_eq_k3, ← act_num_two_k2 z]; exact ((universeAlgebra ho).act_strictMono _).monotone hlo)
    · exact hg3_le_g4.trans (by rw [gamma_four_eq_k3, ← act_num_three_k2 z]; exact ((universeAlgebra ho).act_strictMono _).monotone hlo)
    · change gamma (universeAlgebra ho) z 3 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 4) x
      rw [gamma_three_eq_num_four_k2]; exact ((universeAlgebra ho).act_strictMono _).monotone hlo
    · exact hg3_le_g4.trans (hmu 5 (by decide))
    · exact hg3_le_g4.trans (hmu 6 (by decide))
    · exact hg3_le_g4.trans (hmu 7 (by decide))
    · exact ⟨by omega, (universeAlgebra ho).crit_fix _ x hhi⟩
  have hr6 : ∀ x, gamma (universeAlgebra ho) z 3 ≤ x → sig z 3 x = sigOfRank 3 rk3_6 := by
    intro x hlo
    exact sig_eq_sigOfRank z 3 0 x (fun _ => x) rk3_6 (fun _ _ _ _ => by omega)
      (fun _ _ => by omega) (fun a => hlo.trans (act_num_ge_self z _ x))
  ext s
  simp only [Atlas, Set.mem_range, canonicalAtlas3, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    rcases lt_or_ge x (k0 z) with h0 | h0
    · exact .inl (hr0 x h0)
    · rcases lt_or_ge x (k1 z) with h1 | h1
      · exact .inr (.inl (hr1 x h0 h1))
      · rcases lt_or_ge x (mu z) with hm | hm
        · by_cases hrng : ∃ y, (universeAlgebra ho).act z y = x
          · exact .inr (.inr (.inl (hr2 x h1 hm hrng)))
          · push Not at hrng
            exact .inr (.inr (.inr (.inl (hr3 x h1 hm hrng))))
        · rcases lt_or_ge x (k2 z) with h2 | h2
          · exact .inr (.inr (.inr (.inr (.inl (hr4 x hm h2)))))
          · rcases lt_or_ge x (gamma (universeAlgebra ho) z 3) with h3 | h3
            · exact .inr (.inr (.inr (.inr (.inr (.inl (hr5 x h2 h3))))))
            · exact .inr (.inr (.inr (.inr (.inr (.inr (hr6 x h3))))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨zeroPt z, hr0 _ (zeroPt_lt_k0 z)⟩
    · exact ⟨k0 z, hr1 _ le_rfl (k0_lt_k1 z)⟩
    · exact ⟨k1 z, hr2 _ le_rfl (k1_lt_mu z) ⟨k0 z, rfl⟩⟩
    · obtain ⟨x, hx1, hxm, hnot⟩ := exists_gap_below_mu z
      exact ⟨x, hr3 x hx1.le hxm hnot⟩
    · exact ⟨mu z, hr4 _ le_rfl (mu_lt_k2 z)⟩
    · exact ⟨k2 z, hr5 _ le_rfl hg3_gt_k2⟩
    · exact ⟨gamma (universeAlgebra ho) z 3, hr6 _ le_rfl⟩

theorem atlas_eq_canonical4 {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) :
    Atlas z 4 = canonicalAtlas4 := by
  have hg3_gt_k2 : k2 z < gamma (universeAlgebra ho) z 3 := k2_lt_gamma_three z
  have hg4_gt_g3 : gamma (universeAlgebra ho) z 3 < gamma (universeAlgebra ho) z 4 := by
    rw [gamma_four_eq_k3]; exact gamma_three_lt_k3 z
  have hr0 : ∀ x, x < k0 z → sig z 4 x = sigOfRank 4 rk4_0 := by
    intro x hx
    exact sig_eq_sigOfRank z 4 1 x (fun _ => x) rk4_0 (fun _ _ _ _ => by omega)
      (fun _ _ => hx.trans ((k0_lt_k1 z).trans ((k1_lt_k2 z).trans (hg3_gt_k2.trans hg4_gt_g3))))
      (fun a => ⟨by omega, act_num_eq_of_lt_k0 z (by omega) hx⟩)
  have hr1 : ∀ x, k0 z ≤ x → x < k1 z → sig z 4 x = sigOfRank 4 rk4_1 := by
    intro x hlo hhi
    obtain ⟨h01, h12, h23, h3g4, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12', h13, h14, h15, h16⟩ :=
      region1_vals z hlo hhi
    let v : ℕ → Set.Iio o := fun
      | 0 => x
      | 1 => (universeAlgebra ho).act z x
      | 2 => (universeAlgebra ho).act z ((universeAlgebra ho).act z x)
      | _ => (universeAlgebra ho).act (num (universeAlgebra ho) z 3) ((universeAlgebra ho).act z x)
    apply sig_eq_sigOfRank z 4 4 x v rk4_1
    · intro i j hij hj
      have hi : i < _ := hij.trans hj
      interval_cases i <;> interval_cases j <;> simp only [v]
      · exact h01
      · exact h01.trans h12
      · exact (h01.trans h12).trans h23
      · exact h12
      · exact h12.trans h23
      · exact h23
    · intro i hi
      interval_cases i <;> simp only [v]
      · exact ((h01.trans h12).trans h23).trans h3g4
      · exact (h12.trans h23).trans h3g4
      · exact h23.trans h3g4
      · exact h3g4
    · intro a
      fin_cases a
      · exact ⟨by omega, h1⟩
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h3⟩
      · exact ⟨by omega, h4⟩
      · exact ⟨by omega, h5⟩
      · exact ⟨by omega, h6⟩
      · exact ⟨by omega, h7⟩
      · exact ⟨by omega, h8⟩
      · exact ⟨by omega, h9⟩
      · exact ⟨by omega, h10⟩
      · exact ⟨by omega, h11⟩
      · exact ⟨by omega, h12'⟩
      · exact ⟨by omega, h13⟩
      · exact ⟨by omega, h14⟩
      · exact h15
      · exact ⟨by omega, h16⟩
  have hr2 : ∀ x, k1 z ≤ x → x < mu z → (∃ y, (universeAlgebra ho).act z y = x) →
      sig z 4 x = sigOfRank 4 rk4_2 := by
    intro x hlo hhi hrng
    obtain ⟨h01, h12, h2g4, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12', h13, h14, h15, h16⟩ :=
      region2_vals z hlo hhi hrng
    let v : ℕ → Set.Iio o := fun
      | 0 => x
      | 1 => (universeAlgebra ho).act z x
      | _ => (universeAlgebra ho).act (num (universeAlgebra ho) z 3) x
    apply sig_eq_sigOfRank z 4 3 x v rk4_2
    · intro i j hij hj
      have hi : i < _ := hij.trans hj
      interval_cases i <;> interval_cases j <;> simp only [v]
      · exact h01
      · exact h01.trans h12
      · exact h12
    · intro i hi
      interval_cases i <;> simp only [v]
      · exact (h01.trans h12).trans h2g4
      · exact h12.trans h2g4
      · exact h2g4
    · intro a
      fin_cases a
      · exact ⟨by omega, h1⟩
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h3⟩
      · exact ⟨by omega, h4⟩
      · exact ⟨by omega, h5⟩
      · exact ⟨by omega, h6⟩
      · exact h7
      · exact ⟨by omega, h8⟩
      · exact ⟨by omega, h9⟩
      · exact ⟨by omega, h10⟩
      · exact h11
      · exact ⟨by omega, h12'⟩
      · exact h13
      · exact h14
      · exact h15
      · exact ⟨by omega, h16⟩
  have hr3 : ∀ x, k1 z ≤ x → x < mu z → (∀ y, (universeAlgebra ho).act z y ≠ x) →
      sig z 4 x = sigOfRank 4 rk4_3 := by
    intro x hlo hhi hnot
    obtain ⟨h01, h12, h23, h34, h45, h5g4, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12', h13, h14, h15, h16⟩ :=
      region3_vals z hlo hhi hnot
    let v : ℕ → Set.Iio o := fun
      | 0 => x
      | 1 => (universeAlgebra ho).act (num (universeAlgebra ho) z 2) x
      | 2 => (universeAlgebra ho).act z x
      | 3 => (universeAlgebra ho).act (num (universeAlgebra ho) z 4) ((universeAlgebra ho).act (num (universeAlgebra ho) z 2) x)
      | 4 => (universeAlgebra ho).act (num (universeAlgebra ho) z 4) ((universeAlgebra ho).act z x)
      | _ => (universeAlgebra ho).act (num (universeAlgebra ho) z 3) x
    apply sig_eq_sigOfRank z 4 6 x v rk4_3
    · intro i j hij hj
      have hi : i < _ := hij.trans hj
      interval_cases i <;> interval_cases j <;> simp only [v]
      · exact h01
      · exact h01.trans h12
      · exact (h01.trans h12).trans h23
      · exact ((h01.trans h12).trans h23).trans h34
      · exact (((h01.trans h12).trans h23).trans h34).trans h45
      · exact h12
      · exact h12.trans h23
      · exact (h12.trans h23).trans h34
      · exact ((h12.trans h23).trans h34).trans h45
      · exact h23
      · exact h23.trans h34
      · exact (h23.trans h34).trans h45
      · exact h34
      · exact h34.trans h45
      · exact h45
    · intro i hi
      interval_cases i <;> simp only [v]
      · exact ((((h01.trans h12).trans h23).trans h34).trans h45).trans h5g4
      · exact (((h12.trans h23).trans h34).trans h45).trans h5g4
      · exact ((h23.trans h34).trans h45).trans h5g4
      · exact (h34.trans h45).trans h5g4
      · exact h45.trans h5g4
      · exact h5g4
    · intro a
      fin_cases a
      · exact ⟨by omega, h1⟩
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h3⟩
      · exact ⟨by omega, h4⟩
      · exact ⟨by omega, h5⟩
      · exact ⟨by omega, h6⟩
      · exact h7
      · exact ⟨by omega, h8⟩
      · exact ⟨by omega, h9⟩
      · exact ⟨by omega, h10⟩
      · exact h11
      · exact ⟨by omega, h12'⟩
      · exact h13
      · exact h14
      · exact h15
      · exact ⟨by omega, h16⟩
  have hr4 : ∀ x, mu z ≤ x → x < k2 z → sig z 4 x = sigOfRank 4 rk4_4 := by
    intro x hlo hhi
    obtain ⟨h01, h12, h23, h3g4, _, h4, h8, h12', h16⟩ := region4_vals z hlo hhi
    have hmu := ge_gamma_four_at_mu z hlo
    let v : ℕ → Set.Iio o := fun
      | 0 => x
      | 1 => (universeAlgebra ho).act (num (universeAlgebra ho) z 3) x
      | 2 => (universeAlgebra ho).act (num (universeAlgebra ho) z 2) x
      | _ => (universeAlgebra ho).act z x
    apply sig_eq_sigOfRank z 4 4 x v rk4_4
    · intro i j hij hj
      have hi : i < _ := hij.trans hj
      interval_cases i <;> interval_cases j <;> simp only [v]
      · exact h01
      · exact h01.trans h12
      · exact (h01.trans h12).trans h23
      · exact h12
      · exact h12.trans h23
      · exact h23
    · intro i hi
      interval_cases i <;> simp only [v]
      · exact ((h01.trans h12).trans h23).trans h3g4
      · exact (h12.trans h23).trans h3g4
      · exact h23.trans h3g4
      · exact h3g4
    · intro a
      fin_cases a
      · exact ⟨by omega, rfl⟩
      · exact ⟨by omega, rfl⟩
      · exact ⟨by omega, rfl⟩
      · exact ⟨by omega, h4⟩
      · exact hmu 5 (by decide)
      · exact hmu 6 (by decide)
      · exact hmu 7 (by decide)
      · exact ⟨by omega, h8⟩
      · exact hmu 9 (by decide)
      · exact hmu 10 (by decide)
      · exact hmu 11 (by decide)
      · exact ⟨by omega, h12'⟩
      · exact hmu 13 (by decide)
      · exact hmu 14 (by decide)
      · exact hmu 15 (by decide)
      · exact ⟨by omega, h16⟩
  have hr5 : ∀ x, k2 z ≤ x → x < gamma (universeAlgebra ho) z 3 → sig z 4 x = sigOfRank 4 rk4_5 := by
    intro x hlo hhi
    have hmu := ge_gamma_four_at_mu z ((mu_lt_k2 z).le.trans hlo)
    have hn4_ge : gamma (universeAlgebra ho) z 3 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 4) x := by
      rw [gamma_three_eq_num_four_k2]; exact ((universeAlgebra ho).act_strictMono _).monotone hlo
    have hn4_lt : (universeAlgebra ho).act (num (universeAlgebra ho) z 4) x < gamma (universeAlgebra ho) z 4 := by
      rw [← act_num_four_gamma_three z]; exact (universeAlgebra ho).act_strictMono _ hhi
    have hn12 : gamma (universeAlgebra ho) z 4 ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z 12) x := by
      have hm := match_mul_four z (a := 8) (b := 4) (c := 12)
        (by omega) (by omega) (by omega) (by omega) rfl hhi
      exact ge_of_match_ge hm
        (by rw [← act_num_eight_gamma_three z]; exact ((universeAlgebra ho).act_strictMono _).monotone hn4_ge)
    let v : ℕ → Set.Iio o := fun
      | 0 => x
      | _ => (universeAlgebra ho).act (num (universeAlgebra ho) z 4) x
    apply sig_eq_sigOfRank z 4 2 x v rk4_5
    · intro i j hij hj
      have hi : i = 0 := by omega
      have hj' : j = 1 := by omega
      subst hi; subst hj'; exact hhi.trans_le hn4_ge
    · intro i hi
      interval_cases i
      · exact hhi.trans hg4_gt_g3
      · exact hn4_lt
    · intro a
      fin_cases a
      · rw [gamma_four_eq_k3]; exact ((universeAlgebra ho).act_strictMono z).monotone hlo
      · rw [gamma_four_eq_k3, ← act_num_two_k2 z]; exact ((universeAlgebra ho).act_strictMono _).monotone hlo
      · rw [gamma_four_eq_k3, ← act_num_three_k2 z]; exact ((universeAlgebra ho).act_strictMono _).monotone hlo
      · exact ⟨by omega, rfl⟩
      · exact hmu 5 (by decide)
      · exact hmu 6 (by decide)
      · exact hmu 7 (by decide)
      · exact ⟨by omega, (universeAlgebra ho).crit_fix _ x hhi⟩
      · exact hmu 9 (by decide)
      · exact hmu 10 (by decide)
      · exact hmu 11 (by decide)
      · exact hn12
      · exact hmu 13 (by decide)
      · exact hmu 14 (by decide)
      · exact hmu 15 (by decide)
      · exact ⟨by omega, (universeAlgebra ho).crit_fix _ x (hhi.trans hg4_gt_g3)⟩
  have hr6 : ∀ x, gamma (universeAlgebra ho) z 3 ≤ x → x < gamma (universeAlgebra ho) z 4 →
      sig z 4 x = sigOfRank 4 rk4_6 := by
    intro x hlo hhi
    have hk2_le : k2 z ≤ x := hg3_gt_k2.le.trans hlo
    have hmu := ge_gamma_four_at_mu z ((mu_lt_k2 z).le.trans hk2_le)
    have hn12_k2 : gamma (universeAlgebra ho) z 4 ≤
        (universeAlgebra ho).act (num (universeAlgebra ho) z 12) (k2 z) := by
      have hm := match_mul_four z (a := 8) (b := 4) (c := 12)
        (by omega) (by omega) (by omega) (by omega) rfl hg3_gt_k2
      rw [← gamma_three_eq_num_four_k2 z, act_num_eight_gamma_three z] at hm
      exact ge_of_match_ge hm le_rfl
    apply sig_eq_sigOfRank z 4 1 x (fun _ => x) rk4_6 (fun _ _ _ _ => by omega)
      (fun _ _ => hhi)
    intro a
    fin_cases a
    · rw [gamma_four_eq_k3]; exact ((universeAlgebra ho).act_strictMono z).monotone hk2_le
    · rw [gamma_four_eq_k3, ← act_num_two_k2 z]; exact ((universeAlgebra ho).act_strictMono _).monotone hk2_le
    · rw [gamma_four_eq_k3, ← act_num_three_k2 z]; exact ((universeAlgebra ho).act_strictMono _).monotone hk2_le
    · rw [← act_num_four_gamma_three z]; exact ((universeAlgebra ho).act_strictMono _).monotone hlo
    · exact hmu 5 (by decide)
    · exact hmu 6 (by decide)
    · exact hmu 7 (by decide)
    · rw [← act_num_eight_gamma_three z]; exact ((universeAlgebra ho).act_strictMono _).monotone hlo
    · exact hmu 9 (by decide)
    · exact hmu 10 (by decide)
    · exact hmu 11 (by decide)
    · exact hn12_k2.trans (((universeAlgebra ho).act_strictMono _).monotone hk2_le)
    · exact hmu 13 (by decide)
    · exact hmu 14 (by decide)
    · exact hmu 15 (by decide)
    · exact ⟨by omega, (universeAlgebra ho).crit_fix _ x hhi⟩
  have hr7 : ∀ x, gamma (universeAlgebra ho) z 4 ≤ x → sig z 4 x = sigOfRank 4 rk4_7 := by
    intro x hlo
    exact sig_eq_sigOfRank z 4 0 x (fun _ => x) rk4_7 (fun _ _ _ _ => by omega)
      (fun _ _ => by omega) (fun a => hlo.trans (act_num_ge_self z _ x))
  ext s
  simp only [Atlas, Set.mem_range, canonicalAtlas4, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    rcases lt_or_ge x (k0 z) with h0 | h0
    · exact .inl (hr0 x h0)
    · rcases lt_or_ge x (k1 z) with h1 | h1
      · exact .inr (.inl (hr1 x h0 h1))
      · rcases lt_or_ge x (mu z) with hm | hm
        · by_cases hrng : ∃ y, (universeAlgebra ho).act z y = x
          · exact .inr (.inr (.inl (hr2 x h1 hm hrng)))
          · push Not at hrng
            exact .inr (.inr (.inr (.inl (hr3 x h1 hm hrng))))
        · rcases lt_or_ge x (k2 z) with h2 | h2
          · exact .inr (.inr (.inr (.inr (.inl (hr4 x hm h2)))))
          · rcases lt_or_ge x (gamma (universeAlgebra ho) z 3) with h3 | h3
            · exact .inr (.inr (.inr (.inr (.inr (.inl (hr5 x h2 h3))))))
            · rcases lt_or_ge x (gamma (universeAlgebra ho) z 4) with h4 | h4
              · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (hr6 x h3 h4)))))))
              · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (hr7 x h4)))))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨zeroPt z, hr0 _ (zeroPt_lt_k0 z)⟩
    · exact ⟨k0 z, hr1 _ le_rfl (k0_lt_k1 z)⟩
    · exact ⟨k1 z, hr2 _ le_rfl (k1_lt_mu z) ⟨k0 z, rfl⟩⟩
    · obtain ⟨x, hx1, hxm, hnot⟩ := exists_gap_below_mu z
      exact ⟨x, hr3 x hx1.le hxm hnot⟩
    · exact ⟨mu z, hr4 _ le_rfl (mu_lt_k2 z)⟩
    · exact ⟨k2 z, hr5 _ le_rfl hg3_gt_k2⟩
    · exact ⟨gamma (universeAlgebra ho) z 3, hr6 _ le_rfl hg4_gt_g3⟩
    · exact ⟨gamma (universeAlgebra ho) z 4, hr7 _ le_rfl⟩

/-! ### Main Cross-Rank Unrelated-Mover Atlas Invariance & Exact Cardinalities -/

/-- **Main Theorem**: Complete cross-rank, unrelated-mover invariance of `Atlas z n`
    for all `n ≤ 4`, with no relatedness hypothesis between `z` and `z'` and across
    arbitrary limit ranks `o : Ordinal.{u}`, `o' : Ordinal.{v}`. -/
theorem atlas_eq_of_le_four {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {n : ℕ} (hn : n ≤ 4) :
    Atlas z n = Atlas z' n := by
  interval_cases n
  · rw [atlas_eq_canonical0 z, atlas_eq_canonical0 z']
  · rw [atlas_eq_canonical1 z, atlas_eq_canonical1 z']
  · rw [atlas_eq_canonical2 z, atlas_eq_canonical2 z']
  · rw [atlas_eq_canonical3 z, atlas_eq_canonical3 z']
  · rw [atlas_eq_canonical4 z, atlas_eq_canonical4 z']

/-- Exact cardinalities of the canonical atlases for `n = 0, 1, 2, 3, 4`:
    `2, 3, 4, 7, 8`. -/
theorem canonicalAtlas0_card :
    ({sigOfRank 0 rk0_0, sigOfRank 0 rk0_1} : Finset (Signature 0)).card = 2 := by decide

theorem canonicalAtlas1_card :
    ({sigOfRank 1 rk1_0, sigOfRank 1 rk1_1, sigOfRank 1 rk1_2} : Finset (Signature 1)).card = 3 := by
  decide

theorem canonicalAtlas2_card :
    ({sigOfRank 2 rk2_0, sigOfRank 2 rk2_1, sigOfRank 2 rk2_2, sigOfRank 2 rk2_3} :
      Finset (Signature 2)).card = 4 := by decide

theorem canonicalAtlas3_card :
    ({sigOfRank 3 rk3_0, sigOfRank 3 rk3_1, sigOfRank 3 rk3_2, sigOfRank 3 rk3_3,
      sigOfRank 3 rk3_4, sigOfRank 3 rk3_5, sigOfRank 3 rk3_6} :
      Finset (Signature 3)).card = 7 := by decide

theorem canonicalAtlas4_card :
    ({sigOfRank 4 rk4_0, sigOfRank 4 rk4_1, sigOfRank 4 rk4_2, sigOfRank 4 rk4_3,
      sigOfRank 4 rk4_4, sigOfRank 4 rk4_5, sigOfRank 4 rk4_6, sigOfRank 4 rk4_7} :
      Finset (Signature 4)).card = 8 := by decide

end AtlasInvarianceThroughFour

#print axioms act_app_lt_act_iff
#print axioms act_app_eq_act_iff
#print axioms act_lt_act_app_iff
#print axioms adj_app_act
#print axioms self_app_eq_iff_mem_range
#print axioms self_app_lt_iff_not_mem_range
#print axioms selfIter_antitone
#print axioms gamma_four_eq_k3
#print axioms discontinuous_at_kappa_one
#print axioms gamma_three_lt_app_mu
#print axioms exists_gap_below_mu
#print axioms atlas_eq_of_le_four
#print axioms canonicalAtlas0_card
#print axioms canonicalAtlas1_card
#print axioms canonicalAtlas2_card
#print axioms canonicalAtlas3_card
#print axioms canonicalAtlas4_card

end LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers
