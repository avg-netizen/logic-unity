import LogicUnity.CrossRepo.RoadCrossRootMainBenchMfrCut
import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothBench

/-!
# The minimal copies along every ordinal, by one program

A code of an ordinal α is a list of exponents for α < ω^ω, and `none` for every α ≥ ω^ω (`Code`). From the code and a pattern with movers the
program `front` lists the minimal copies along α.

* `cop_iff`: a small copy M is a copy along α iff it satisfies a finite condition without α and α is at least each of the finitely many ordinals in
  the list `ths D M`.
* `front_sound`, `front_below`, `front_primrec`: the program lists exactly the minimal copies, each copy lies above one of them, and the program
  is primitive recursive in the code of α and the pattern.
* `occursAt_iff`, `occursAt_primrec`: whether a pattern occurs along α.
* `same_front`: the minimal copies along α depend only on which of the finitely many ordinals in `jumps D` are at most α; `high_front`: they are
  the same for all α ≥ ω^(lev m + 1).
-/

namespace LogicUnity.CrossRepo.MainMfr

set_option autoImplicit false

open Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb sm_lt)
open LogicUnity.CrossRepo.MainMeasMov LogicUnity.CrossRepo.MainMeasBoth
universe u

/-! ### Words for the values -/

/-- The value of a list of exponents. -/
noncomputable abbrev vl (w : List ℕ) : Ordinal.{u} := sm Nat.cast w

/-- A row of coefficients as a function. -/
def rd (r : List ℕ) (t : ℕ) : ℕ := r.getD t 0

/-- The word for gap t. -/
def gw : List (List ℕ) → ℕ → List ℕ
  | [], _ => []
  | r :: M, t => ((List.range (rd r t)).map fun _ => M.length) ++ gw M t

/-- The word for the gaps t with p ≤ t < q. -/
def sw (M : List (List ℕ)) (p q : ℕ) : List ℕ := ((List.range q).drop p).flatMap (gw M)

/-- The word for the place of seed i. -/
def pw (M : List (List ℕ)) (i : ℕ) : List ℕ := sw M 0 (i+1)

/-- The gaps of M. -/
noncomputable abbrev gp (M : List (List ℕ)) : ℕ → Ordinal.{u} := num (M.map rd)

theorem vl_const (e : ℕ) : ∀ n : ℕ, vl.{u} ((List.range n).map fun _ => e) = ω ^ (e : Ordinal.{u}) * (n : Ordinal.{u})
  | 0 => by simp [sm]
  | n+1 => by
    rw [List.range_succ, List.map_append, vl, sm_app, ← vl, vl_const e n]
    simp [sm, mul_add]

theorem vl_gw : ∀ (M : List (List ℕ)) (t : ℕ), vl.{u} (gw M t) = gp M t
  | [], _ => rfl
  | r :: M, t => by
    rw [gw, vl, sm_app, ← vl, ← vl, vl_const, vl_gw M t]
    simp [gp, num, nlev, V]

theorem vl_sw (M : List (List ℕ)) (p : ℕ) : ∀ q, vl.{u} (sw M p q) = gs (gp M) p q
  | 0 => by simp [sw, sm, gs]
  | q+1 => by
    by_cases h : p ≤ q
    · have e : sw M p (q+1) = sw M p q ++ gw M q := by
        rw [sw, List.range_succ, List.drop_append_of_le_length (by simpa using h), List.flatMap_append]
        simp [sw]
      rw [e, vl, sm_app, ← vl, ← vl, vl_sw M p q, vl_gw, gs_succ h]
    · have e : sw M p (q+1) = [] := by
        rw [sw, List.drop_eq_nil_of_le (by simp; omega)]; rfl
      rw [e, gs_ge (by omega)]; rfl

theorem vl_pw (M : List (List ℕ)) (i : ℕ) : vl.{u} (pw M i) = plg (gp M) i := vl_sw M 0 (i+1)

theorem leB_vl (w w' : List ℕ) : leB w w' = true ↔ vl.{u} w ≤ vl w' := leB_iff cast_strict w w'

/-! ### The candidates -/

/-- All lists of length n with entries in A. -/
def tups {β : Type*} (A : List β) : ℕ → List (List β)
  | 0 => [[]]
  | n+1 => (tups A n).flatMap fun v => A.map fun x => x :: v

theorem mem_tups {β : Type*} {A : List β} : ∀ {n : ℕ} {v : List β}, v ∈ tups A n ↔ v.length = n ∧ ∀ x ∈ v, x ∈ A
  | 0, v => by
    simp only [tups, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h, by simp [h]⟩, fun h => h.1⟩
  | n+1, v => by
    simp only [tups, List.mem_flatMap, List.mem_map, mem_tups]
    constructor
    · rintro ⟨w, ⟨rfl, h⟩, x, hx, rfl⟩
      exact ⟨rfl, List.forall_mem_cons.mpr ⟨hx, h⟩⟩
    · cases v with
      | nil => rintro ⟨h, -⟩; exact absurd h (by simp)
      | cons x w =>
        rintro ⟨h, H⟩
        obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp H
        exact ⟨w, ⟨by simpa using h, h2⟩, x, h1, rfl⟩

/-- The candidates for a pattern on m seeds. -/
def cands (m : ℕ) : List (List (List ℕ)) := (List.range (lev m + 1)).flatMap fun n => tups (box (2 ^ m) m) n

theorem mem_cands {m : ℕ} {M : List (List ℕ)} : M ∈ cands m ↔ M.length ≤ lev m ∧ ∀ r ∈ M, r ∈ box (2 ^ m) m := by
  simp only [cands, List.mem_flatMap, List.mem_range, mem_tups]
  constructor
  · rintro ⟨n, h, rfl, H⟩; exact ⟨by omega, H⟩
  · rintro ⟨h, H⟩; exact ⟨_, by omega, rfl, H⟩

/-! ### The conditions -/

/-- The conditions of a copy that do not mention α. -/
def Fix (D : Data) (M : List (List ℕ)) : Prop :=
  (∀ i < D.1, i = 0 ∨ ¬ leB (pw M i) (pw M (i-1)) = true) ∧
  All D fun p q => p.1 < D.1 → p.2 < D.1 → q.1 < D.1 → q.2 < D.1 →
    p.1 ≤ p.2 ∧ (p.1 ≤ q.1 → leB (pw M p.2 ++ sw M (p.1+1) (q.1+1)) (pw M q.2) = true)

/-- The ordinals that α has to reach: i + 1 for each seed i, and i + ω^(x+1) for each term ω^x of the distance from i to j, if i goes to j. -/
def ths (D : Data) (M : List (List ℕ)) : List (List ℕ) :=
  ((List.range D.1).map fun i => pw M i ++ [0]) ++
  (D.2.flatten.filter fun p => decide (p.1 < D.1 ∧ p.2 < D.1)).flatMap fun p => (sw M (p.1+1) (p.2+1)).map fun x => pw M p.1 ++ [x+1]

theorem mem_ths {D : Data} {M : List (List ℕ)} {θ : List ℕ} : θ ∈ ths D M ↔ (∃ i < D.1, θ = pw M i ++ [0]) ∨
    ∃ l ∈ D.2, ∃ p ∈ l, p.1 < D.1 ∧ p.2 < D.1 ∧ ∃ x ∈ sw M (p.1+1) (p.2+1), θ = pw M p.1 ++ [x+1] := by
  simp only [ths, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap, List.mem_filter, List.mem_flatten, decide_eq_true_eq]
  constructor
  · rintro (⟨i, h, rfl⟩ | ⟨p, ⟨⟨l, hl, hp⟩, h1, h2⟩, x, hx, rfl⟩)
    exacts [.inl ⟨i, h, rfl⟩, .inr ⟨l, hl, p, hp, h1, h2, x, hx, rfl⟩]
  · rintro (⟨i, h, rfl⟩ | ⟨l, hl, p, hp, h1, h2, x, hx, rfl⟩)
    exacts [.inl ⟨i, h, rfl⟩, .inr ⟨p, ⟨⟨l, hl, hp⟩, h1, h2⟩, x, hx, rfl⟩]

theorem absorb_iff (l : List ℕ) (β : Ordinal.{u}) : vl l + β ≤ β ↔ ∀ x ∈ l, ω ^ ((x + 1 : ℕ) : Ordinal.{u}) ≤ β := by
  constructor
  · intro H x hx
    have m : ∀ l : List ℕ, ∀ x ∈ l, ω ^ (x : Ordinal.{u}) ≤ vl l := by
      intro l
      induction l with
      | nil => simp
      | cons y l ih =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        exacts [le_self_add, (ih x hx).trans le_add_self]
    have := Ordinal.add_le_right_iff_mul_omega0_le.mp ((add_le_add_left (m l x hx) _).trans H)
    rwa [Nat.cast_add, Nat.cast_one, opow_add, opow_one]
  · intro H
    refine le_of_eq ?_
    induction l with
    | nil => exact zero_add _
    | cons y l ih =>
      rw [vl, sm, add_assoc, ih fun x hx => H x (List.mem_cons_of_mem _ hx)]
      exact pw_absorb ((opow_lt_opow_iff_right one_lt_omega0).mpr (Nat.cast_lt.mpr (Nat.lt_succ_self y))) (H y List.mem_cons_self)

/-- **When M is a copy along α.** -/
theorem cop_iff (D : Data) (M : List (List ℕ)) (α : Ordinal.{u}) : Cop α (rel D) (fun i => plg (gp M) i) ↔ Fix D M ∧ ∀ θ ∈ ths D M, vl θ ≤ α := by
  have suc (i : ℕ) : vl.{u} (pw M i ++ [0]) ≤ α ↔ plg (gp M) i < α := by
    rw [vl, sm_app, ← vl, vl_pw]
    simp only [sm, Nat.cast_zero, opow_zero, add_zero]
    rw [← Order.succ_eq_add_one, Order.succ_le_iff]
  have thr (i x : ℕ) (h : plg (gp M) i ≤ α) : vl.{u} (pw M i ++ [x+1]) ≤ α ↔ ω ^ ((x + 1 : ℕ) : Ordinal.{u}) ≤ α - plg (gp M) i := by
    rw [vl, sm_app, ← vl, vl_pw]
    simp only [sm, add_zero]
    conv_rhs => rw [← add_le_add_iff_left (plg (gp M) i), Ordinal.add_sub_cancel_of_le h]
  have fin {i j : ℕ} (l : i ≤ j) (h : plg (gp M) i ≤ α) : plg.{u} (gp M) j + (α - plg (gp M) i) ≤ α ↔
      ∀ x ∈ sw M (i+1) (j+1), vl.{u} (pw M i ++ [x+1]) ≤ α := by
    have e : plg.{u} (gp M) j + (α - plg (gp M) i) ≤ α ↔ vl (sw M (i+1) (j+1)) + (α - plg (gp M) i) ≤ α - plg (gp M) i := by
      conv_rhs => rw [← add_le_add_iff_left (plg (gp M) i), Ordinal.add_sub_cancel_of_le h, ← add_assoc, vl_sw, plg_add l]
    rw [e, absorb_iff]
    exact forall₂_congr fun x _ => (thr i x h).symm
  have pair (i j i' j' : ℕ) (l : i ≤ i') : leB (pw M j ++ sw M (i+1) (i'+1)) (pw M j') = true ↔
      plg.{u} (gp M) j + (plg (gp M) i' - plg (gp M) i) ≤ plg (gp M) j' := by
    rw [leB_vl.{u}, vl, sm_app, ← vl, ← vl, vl_pw, vl_pw, vl_sw, plg_sub l]
  constructor
  · rintro ⟨s, b, E⟩
    refine ⟨⟨fun i hi => ?_, fun l hl p hp q hq p1 p2 q1 q2 => ?_⟩, fun θ hθ => ?_⟩
    · rcases i with _ | i
      · exact .inl rfl
      · refine .inr ?_
        rw [leB_vl.{u}, vl_pw, vl_pw, not_le]
        exact s (show (⟨i, by omega⟩ : Fin D.1) < ⟨i+1, hi⟩ from Nat.lt_succ_self i)
    · obtain ⟨h1, -, h3⟩ := E ⟨l, hl⟩ ⟨p.1, p1⟩ ⟨p.2, p2⟩ hp
      exact ⟨h1, fun c => (pair _ _ _ _ c).mpr (h3 ⟨q.1, q1⟩ ⟨q.2, q2⟩ hq c)⟩
    · rcases mem_ths.mp hθ with ⟨i, hi, rfl⟩ | ⟨l, hl, p, hp, p1, p2, x, hx, rfl⟩
      · exact (suc i).mpr (b ⟨i, hi⟩)
      · obtain ⟨h1, h2, -⟩ := E ⟨l, hl⟩ ⟨p.1, p1⟩ ⟨p.2, p2⟩ hp
        exact (fin h1 (b ⟨p.1, p1⟩).le).mp h2 x hx
  · rintro ⟨⟨s, E⟩, H⟩
    have b (i : Fin D.1) : plg (gp M) i < α := (suc i).mp (H _ (mem_ths.mpr (.inl ⟨i, i.2, rfl⟩)))
    refine ⟨fun i j l => ?_, b, fun a i j g => ?_⟩
    · have pos (t : ℕ) (ht : t + 1 < D.1) : gp.{u} M (t+1) ≠ 0 := by
        intro z
        have := (s (t+1) ht).resolve_left (Nat.succ_ne_zero t)
        rw [leB_vl.{u}, vl_pw, vl_pw, Nat.add_sub_cancel, plg_succ, z, add_zero] at this
        exact this le_rfl
      exact plg_strict pos l j.2
    · obtain ⟨h1, -⟩ := E a.1 a.2 _ g _ g i.2 j.2 i.2 j.2
      refine ⟨h1, (fin h1 (b i).le).mpr fun x hx => H _ (mem_ths.mpr (.inr ⟨a.1, a.2, _, g, i.2, j.2, x, hx, rfl⟩)), fun i' j' g' c => ?_⟩
      exact (pair _ _ _ _ c).mp ((E a.1 a.2 _ g _ g' i.2 j.2 i'.2 j'.2).2 c)

/-- **Below each copy lies a candidate.** -/
theorem cand_below {D : Data} {α : Ordinal.{u}} {ρ : Fin D.1 → Ordinal.{u}} (h : Cop α (rel D) ρ) :
    ∃ M ∈ cands D.1, Cop α (rel D) (fun i => plg (gp M) i) ∧ ∀ i : Fin D.1, plg (gp M) i ≤ ρ i := by
  obtain ⟨K, h1, h2, h3, h4⟩ := reduce h
  let M := K.map fun k => (List.range D.1).map k
  have ev (k : ℕ → ℕ) (t : ℕ) (ht : t < D.1) : rd ((List.range D.1).map k) t = k t := by simp [rd, ht]
  have g : ∀ t < D.1, gp.{u} M t = num K t := by
    intro t ht
    clear h1 h2 h3 h4
    induction K with
    | nil => rfl
    | cons k K ih =>
      have ih : num.{u} ((K.map fun k => (List.range D.1).map k).map rd) t = num K t := ih
      simp only [gp, M, num, List.map_cons, nlev, V, List.length_map, ev k t ht]
      exact congrArg _ ih
  have p (i : Fin D.1) : plg (gp.{u} M) i = plg (num K) i :=
    le_antisymm (gs_mono fun t ht => (g t (by omega)).le) (gs_mono fun t ht => (g t (by omega)).ge)
  have e : (fun i : Fin D.1 => plg (gp.{u} M) i) = fun i : Fin D.1 => plg (num K) i := funext p
  refine ⟨M, mem_cands.mpr ⟨by simpa [M] using h1, fun r hr => ?_⟩, e ▸ h3, fun i => (p i).trans_le (h4 i)⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
  refine mem_box.mpr ⟨by simp, fun x hx => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  exact h2 k hk t (List.mem_range.mp ht)

/-! ### Codes of ordinals -/

/-- a is a code of α: a list of exponents, or `none` if α ≥ ω^ω. -/
def Code (a : Option (List ℕ)) (α : Ordinal.{u}) : Prop := (∃ w, a = some w ∧ vl w = α) ∨ a = none ∧ ω ^ (ω : Ordinal.{u}) ≤ α

theorem vl_high (w : List ℕ) : vl.{u} w < ω ^ (ω : Ordinal.{u}) := sm_lt (right_nl cast_strict) fun a _ => natCast_lt_omega0 a

theorem exists_word {α : Ordinal.{u}} (h : α < ω ^ (ω : Ordinal.{u})) : ∃ w, vl w = α := by
  obtain ⟨L, rfl⟩ := exists_sum α
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons x L ih =>
    obtain ⟨w, hw⟩ := ih (le_add_self.trans_lt h)
    obtain ⟨n, hn⟩ := lt_omega0.mp ((opow_lt_opow_iff_right one_lt_omega0).mp ((le_self_add : ω ^ id x ≤ _).trans_lt h))
    exact ⟨n :: w, by rw [vl, sm, ← vl, hw, sm, ← hn]⟩

/-- Every ordinal has a code. -/
theorem exists_code (α : Ordinal.{u}) : ∃ a, Code a α := by
  rcases lt_or_ge α (ω ^ (ω : Ordinal.{u})) with h | h
  · obtain ⟨w, hw⟩ := exists_word h
    exact ⟨some w, .inl ⟨w, rfl, hw⟩⟩
  · exact ⟨none, .inr ⟨rfl, h⟩⟩

/-- θ is at most the ordinal with the code a. -/
def Tle (θ : List ℕ) (a : Option (List ℕ)) : Prop := a = none ∨ leB θ (a.getD []) = true

theorem tle_iff {a : Option (List ℕ)} {α : Ordinal.{u}} (h : Code a α) (θ : List ℕ) : Tle θ a ↔ vl θ ≤ α := by
  rcases h with ⟨w, rfl, rfl⟩ | ⟨rfl, h⟩
  · simp only [Tle, reduceCtorEq, false_or, Option.getD_some]
    exact leB_vl θ w
  · exact iff_of_true (.inl rfl) ((vl_high θ).le.trans h)

/-! ### The program -/

/-- An ordinal and a pattern. -/
abbrev Inp := Option (List ℕ) × Data

instance (D : Data) (M : List (List ℕ)) : Decidable (Fix D M) := by unfold Fix All; infer_instance
instance (θ : List ℕ) (a : Option (List ℕ)) : Decidable (Tle θ a) := by unfold Tle; infer_instance

/-- M is a copy. -/
def IsC (x : Inp) (M : List (List ℕ)) : Prop := Fix x.2 M ∧ ∀ θ ∈ ths x.2 M, Tle θ x.1

instance (x : Inp) (M : List (List ℕ)) : Decidable (IsC x M) := by unfold IsC; infer_instance

/-- M' is below M. -/
def Dn (m : ℕ) (M' M : List (List ℕ)) : Prop := ∀ i < m, leB (pw M' i) (pw M i) = true

instance (m : ℕ) (M' M : List (List ℕ)) : Decidable (Dn m M' M) := by unfold Dn; infer_instance

/-- M is a copy, and minimal among the candidates. -/
def IsLo (M : List (List ℕ)) (x : Inp) : Prop := IsC x M ∧ ∀ M' ∈ cands x.2.1, IsC x M' → Dn x.2.1 M' M → Dn x.2.1 M M'

instance (M : List (List ℕ)) (x : Inp) : Decidable (IsLo M x) := by unfold IsLo; infer_instance

/-- **The list of the minimal copies**, each as the list of the words for its places. -/
def front (x : Inp) : List (List (List ℕ)) := ((cands x.2.1).filter fun M => decide (IsLo M x)).map fun M => (List.range x.2.1).map (pw M)

/-- The pattern occurs. -/
def OccursAt (x : Inp) : Prop := ∃ M ∈ cands x.2.1, IsC x M

theorem isC_iff {a : Option (List ℕ)} {α : Ordinal.{u}} (h : Code a α) (D : Data) (M : List (List ℕ)) :
    IsC (a, D) M ↔ Cop α (rel D) (fun i => plg (gp M) i) :=
  ((and_congr_right fun _ => forall₂_congr fun θ _ => tle_iff h θ).trans (cop_iff D M α).symm)

theorem dn_iff (m : ℕ) (M' M : List (List ℕ)) : Dn m M' M ↔ (fun i : Fin m => plg (gp.{u} M') i) ≤ fun i : Fin m => plg (gp M) i := by
  constructor
  · intro H i
    have := (leB_vl.{u} _ _).mp (H i i.2)
    rwa [vl_pw, vl_pw] at this
  · intro H i hi
    rw [leB_vl.{u}, vl_pw, vl_pw]
    exact H ⟨i, hi⟩

/-- **The program is right**: it lists exactly the minimal copies along α. -/
theorem mem_front {a : Option (List ℕ)} {α : Ordinal.{u}} (h : Code a α) (D : Data) (v : List (List ℕ)) :
    v ∈ front (a, D) ↔ ∃ M, v = (List.range D.1).map (pw M) ∧ M ∈ cands D.1 ∧ Minimal (Cop α (rel D)) fun i => plg (gp M) i := by
  simp only [front, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨M, ⟨hM, c, H⟩, rfl⟩
    refine ⟨M, rfl, hM, (isC_iff h D M).mp c, fun ρ hρ le => ?_⟩
    obtain ⟨M', hM', c', le'⟩ := cand_below hρ
    have := (dn_iff.{u} _ _ _).mp (H M' hM' ((isC_iff h D M').mpr c') ((dn_iff.{u} _ _ _).mpr fun i => (le' i).trans (le i)))
    exact fun i => (this i).trans (le' i)
  · rintro ⟨M, rfl, hM, m⟩
    exact ⟨M, ⟨hM, (isC_iff h D M).mpr m.prop, fun M' _ c' d => (dn_iff.{u} _ _ _).mpr
      (m.le_of_le ((isC_iff h D M').mp c') ((dn_iff.{u} _ _ _).mp d))⟩, rfl⟩

/-- The values of the places in an entry of the list. -/
theorem front_vals (M : List (List ℕ)) (m : ℕ) : ((List.range m).map (pw M)).map vl.{u} = List.ofFn fun i : Fin m => plg (gp M) i := by
  refine List.ext_getElem (by simp) fun i h _ => ?_
  simp [vl_pw]

/-- Each minimal copy is a candidate. -/
theorem minimal_cand {D : Data} {α : Ordinal.{u}} {ρ : Fin D.1 → Ordinal.{u}} (m : Minimal (Cop α (rel D)) ρ) :
    ∃ M ∈ cands D.1, ρ = fun i : Fin D.1 => plg (gp M) i := by
  obtain ⟨M, hM, c, le⟩ := cand_below m.prop
  exact ⟨M, hM, le_antisymm (m.le_of_le c le) le⟩

/-- **The entries of the list are the minimal copies along α.** -/
theorem front_sound {a : Option (List ℕ)} {α : Ordinal.{u}} (h : Code a α) (D : Data) (ρ : Fin D.1 → Ordinal.{u}) :
    Minimal (Cop α (rel D)) ρ ↔ ∃ v ∈ front (a, D), v.map vl = List.ofFn ρ := by
  constructor
  · intro m
    obtain ⟨M, hM, rfl⟩ := minimal_cand m
    exact ⟨_, (mem_front h D _).mpr ⟨M, rfl, hM, m⟩, front_vals M D.1⟩
  · rintro ⟨v, hv, e⟩
    obtain ⟨M, rfl, -, m⟩ := (mem_front h D v).mp hv
    rw [front_vals] at e
    rwa [← List.ofFn_injective e]

/-- **Each copy along α lies above an entry of the list.** -/
theorem front_below {D : Data} {α : Ordinal.{u}} {ρ : Fin D.1 → Ordinal.{u}} (h : Cop α (rel D) ρ) : ∃ ρ' ≤ ρ, Minimal (Cop α (rel D)) ρ' :=
  exists_minimal_le_of_wellFoundedLT _ ρ h

/-- **The program for occurrence is right.** -/
theorem occursAt_iff {a : Option (List ℕ)} {α : Ordinal.{u}} (h : Code a α) (D : Data) : OccursAt (a, D) ↔ Along α (rel D) := by
  constructor
  · rintro ⟨M, -, c⟩
    exact along_iff.mpr ⟨_, (isC_iff h D M).mp c⟩
  · intro H
    obtain ⟨ρ, hρ⟩ := along_iff.mp H
    obtain ⟨M, hM, c, -⟩ := cand_below hρ
    exact ⟨M, hM, (isC_iff h D M).mpr c⟩

/-! ### How the list depends on α -/

/-- The ordinals at which the list of the minimal copies of D can change. -/
def jumps (D : Data) : List (List ℕ) := (cands D.1).flatMap (ths D)

theorem same_cop {D : Data} {α β : Ordinal.{u}} (H : ∀ θ ∈ jumps D, vl θ ≤ α ↔ vl θ ≤ β) {M : List (List ℕ)} (hM : M ∈ cands D.1) :
    Cop α (rel D) (fun i => plg (gp M) i) ↔ Cop β (rel D) (fun i => plg (gp M) i) := by
  rw [cop_iff, cop_iff]
  exact and_congr_right fun _ => forall₂_congr fun θ hθ => H θ (List.mem_flatMap.mpr ⟨M, hM, hθ⟩)

/-- **The minimal copies along α depend only on which of the ordinals in `jumps D` are at most α.** -/
theorem same_front {D : Data} {α β : Ordinal.{u}} (H : ∀ θ ∈ jumps D, vl θ ≤ α ↔ vl θ ≤ β) (ρ : Fin D.1 → Ordinal.{u}) :
    Minimal (Cop α (rel D)) ρ ↔ Minimal (Cop β (rel D)) ρ := by
  have go {α β : Ordinal.{u}} (H : ∀ θ ∈ jumps D, vl θ ≤ α ↔ vl θ ≤ β) (m : Minimal (Cop α (rel D)) ρ) : Minimal (Cop β (rel D)) ρ := by
    obtain ⟨M, hM, rfl⟩ := minimal_cand m
    refine ⟨(same_cop H hM).mp m.prop, fun ρ' h' le => ?_⟩
    obtain ⟨M', hM', c', le'⟩ := cand_below h'
    have := m.le_of_le ((same_cop H hM').mpr c') fun i => (le' i).trans (le i)
    exact fun i => (this i).trans (le' i)
  exact ⟨go H, go fun θ hθ => (H θ hθ).symm⟩

theorem gw_lt : ∀ {M : List (List ℕ)} {t x : ℕ}, x ∈ gw M t → x < M.length
  | [], _, _, h => absurd h List.not_mem_nil
  | r :: M, t, x, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
      exact Nat.lt_succ_self _
    · exact (gw_lt h).trans (Nat.lt_succ_self _)

theorem sw_lt {M : List (List ℕ)} {p q x : ℕ} (h : x ∈ sw M p q) : x < M.length := by
  obtain ⟨t, -, h⟩ := List.mem_flatMap.mp h
  exact gw_lt h

theorem jumps_lt {D : Data} {θ : List ℕ} (h : θ ∈ jumps D) : vl.{u} θ < ω ^ ((lev D.1 + 1 : ℕ) : Ordinal.{u}) := by
  obtain ⟨M, hM, h⟩ := List.mem_flatMap.mp h
  have l := (mem_cands.mp hM).1
  refine sm_lt (right_nl cast_strict) fun x hx => Nat.cast_lt.mpr ?_
  rcases mem_ths.mp h with ⟨i, -, rfl⟩ | ⟨_, -, p, -, -, -, y, hy, rfl⟩
  · rcases List.mem_append.mp hx with hx | hx
    · have := sw_lt hx; omega
    · obtain rfl := List.mem_singleton.mp hx; omega
  · rcases List.mem_append.mp hx with hx | hx
    · have := sw_lt hx; omega
    · obtain rfl := List.mem_singleton.mp hx
      have := sw_lt hy; omega

/-- **From ω^(lev m + 1) on the minimal copies are the same.** -/
theorem high_front {D : Data} {α β : Ordinal.{u}} (hα : ω ^ ((lev D.1 + 1 : ℕ) : Ordinal.{u}) ≤ α) (hβ : ω ^ ((lev D.1 + 1 : ℕ) : Ordinal.{u}) ≤ β)
    (ρ : Fin D.1 → Ordinal.{u}) : Minimal (Cop α (rel D)) ρ ↔ Minimal (Cop β (rel D)) ρ :=
  same_front (fun _ hθ => iff_of_true ((jumps_lt hθ).le.trans hα) ((jumps_lt hθ).le.trans hβ)) ρ

/-! ### The programs are primitive recursive -/

section
variable {A : Type*} [Primcodable A]

theorem gw_primrec : Primrec₂ gw := by
  have h : Primrec₂ fun (x : List (List ℕ) × ℕ) (y : List ℕ × List (List ℕ) × List ℕ) =>
      ((List.range (rd y.1 x.2)).map fun _ => y.2.1.length) ++ y.2.2 := by
    refine Primrec.list_append.comp (Primrec.list_map (Primrec.list_range.comp ?_) ?_) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    · exact pr_get (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
    · exact (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂
  refine (Primrec.list_rec (f := fun x : List (List ℕ) × ℕ => x.1) (g := fun _ => ([] : List ℕ)) Primrec.fst (Primrec.const []) h).of_eq ?_
  rintro ⟨M, t⟩
  induction M with
  | nil => rfl
  | cons r M ih => dsimp only at ih ⊢; rw [ih]; rfl

theorem pr_sw {M : A → List (List ℕ)} {p q : A → ℕ} (hM : Primrec M) (hp : Primrec p) (hq : Primrec q) : Primrec fun a => sw (M a) (p a) (q a) :=
  Primrec.list_flatMap (Primrec.list_drop.comp hp (Primrec.list_range.comp hq)) (gw_primrec.comp (hM.comp Primrec.fst) Primrec.snd).to₂

theorem pr_pw {M : A → List (List ℕ)} {i : A → ℕ} (hM : Primrec M) (hi : Primrec i) : Primrec fun a => pw (M a) (i a) :=
  pr_sw hM (Primrec.const 0) (Primrec.succ.comp hi)

theorem pr_leB {w w' : A → List ℕ} (h : Primrec w) (h' : Primrec w') : PrimrecPred fun a => leB (w a) (w' a) = true :=
  Primrec.eq.comp (leB_primrec.comp h h') (Primrec.const true)

theorem fix_primrec : PrimrecRel Fix := by
  have D : Primrec fun x : Data × List (List ℕ) => x.1.1 := Primrec.fst.comp Primrec.fst
  have one : PrimrecPred fun x : Data × List (List ℕ) => ∀ i < x.1.1, i = 0 ∨ ¬ leB (pw x.2 i) (pw x.2 (i-1)) = true := by
    refine pr_all_lt (P := fun (x : Data × List (List ℕ)) i => i = 0 ∨ ¬ leB (pw x.2 i) (pw x.2 (i-1)) = true) D ?_
    have M : Primrec fun y : (Data × List (List ℕ)) × ℕ => y.1.2 := Primrec.snd.comp Primrec.fst
    exact (pr_eq Primrec.snd (Primrec.const 0)).or
      (pr_leB (pr_pw M Primrec.snd) (pr_pw M (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))).not
  have m : Primrec fun x : (Data × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => x.1.1.1 := D.comp Primrec.fst
  have M : Primrec fun x : (Data × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => x.1.2 := Primrec.snd.comp Primrec.fst
  have p : Primrec fun x : (Data × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => x.2.1 := Primrec.fst.comp Primrec.snd
  have q : Primrec fun x : (Data × List (List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => x.2.2 := Primrec.snd.comp Primrec.snd
  have p1 := Primrec.fst.comp p; have p2 := Primrec.snd.comp p
  have q1 := Primrec.fst.comp q; have q2 := Primrec.snd.comp q
  exact one.and (pr_tests (T := fun (x : Data × List (List ℕ)) p q => p.1 < x.1.1 → p.2 < x.1.1 → q.1 < x.1.1 → q.2 < x.1.1 →
      p.1 ≤ p.2 ∧ (p.1 ≤ q.1 → leB (pw x.2 p.2 ++ sw x.2 (p.1+1) (q.1+1)) (pw x.2 q.2) = true)) Primrec.fst
    (pr_bounds m p q ((pr_le p1 p2).and (pr_imp (pr_le p1 q1)
      (pr_leB (Primrec.list_append.comp (pr_pw M p2) (pr_sw M (Primrec.succ.comp p1) (Primrec.succ.comp q1))) (pr_pw M q2))))))

theorem ths_primrec : Primrec₂ ths := by
  have one : Primrec fun x : Data × List (List ℕ) => (List.range x.1.1).map fun i => pw x.2 i ++ [0] :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_append.comp (pr_pw (Primrec.snd.comp Primrec.fst) Primrec.snd) (Primrec.const [0])).to₂
  have R : PrimrecRel fun (p : ℕ × ℕ) (m : ℕ) => p.1 < m ∧ p.2 < m :=
    (pr_lt (Primrec.fst.comp Primrec.fst) Primrec.snd).and (pr_lt (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have fl : Primrec fun x : Data × List (List ℕ) => x.1.2.flatten.filter fun p => decide (p.1 < x.1.1 ∧ p.2 < x.1.1) :=
    (R.listFilter.comp (Primrec.list_flatten.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.fst)).of_eq fun x => by congr
  refine Primrec.list_append.comp one (Primrec.list_flatMap fl ?_)
  have M : Primrec fun y : (Data × List (List ℕ)) × (ℕ × ℕ) => y.1.2 := Primrec.snd.comp Primrec.fst
  have p1 : Primrec fun y : (Data × List (List ℕ)) × (ℕ × ℕ) => y.2.1 := Primrec.fst.comp Primrec.snd
  have p2 : Primrec fun y : (Data × List (List ℕ)) × (ℕ × ℕ) => y.2.2 := Primrec.snd.comp Primrec.snd
  refine Primrec.list_map (f := fun y : (Data × List (List ℕ)) × (ℕ × ℕ) => sw y.1.2 (y.2.1+1) (y.2.2+1))
    (g := fun y x => pw y.1.2 y.2.1 ++ [x+1]) (pr_sw M (Primrec.succ.comp p1) (Primrec.succ.comp p2)) ?_
  exact Primrec.list_append.comp ((pr_pw M p1).comp Primrec.fst) (Primrec.list_cons.comp (Primrec.succ.comp Primrec.snd) (Primrec.const []))

theorem tups_primrec {β : Type*} [Primcodable β] : Primrec₂ fun (A : List β) (n : ℕ) => tups A n := by
  have g : Primrec₂ fun (A : List β) (x : ℕ × List (List β)) => x.2.flatMap fun v => A.map fun y => y :: v := by
    refine Primrec.list_flatMap (f := fun z : List β × (ℕ × List (List β)) => z.2.2) (g := fun z v => z.1.map fun y => y :: v)
      (Primrec.snd.comp Primrec.snd) ?_
    refine Primrec.list_map (f := fun z : (List β × (ℕ × List (List β))) × List β => z.1.1) (g := fun z y => y :: z.2)
      (Primrec.fst.comp Primrec.fst) ?_
    exact Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  refine (Primrec.nat_rec (f := fun _ : List β => ([[]] : List (List β))) (Primrec.const _) g).of_eq fun A n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [tups, ← ih]

theorem lev_primrec : Primrec lev := by
  have s : Primrec fun m : ℕ => m + 1 := Primrec.succ
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp s (Primrec.nat_mul.comp s (Primrec.nat_mul.comp s s)))
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1) Primrec.id) Primrec.id)

theorem cands_primrec : Primrec cands :=
  Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp lev_primrec))
    (tups_primrec.comp (pr_box.comp (pr_two_pow.comp Primrec.fst) Primrec.fst) Primrec.snd).to₂

theorem jumps_primrec : Primrec jumps := Primrec.list_flatMap (cands_primrec.comp Primrec.fst) ths_primrec

theorem tle_primrec : PrimrecRel Tle :=
  (Primrec.eq.comp Primrec.snd (Primrec.const none)).or (pr_leB Primrec.fst (Primrec.option_getD.comp Primrec.snd (Primrec.const [])))

theorem isC_primrec : PrimrecRel IsC := by
  have D : Primrec fun y : Inp × List (List ℕ) => y.1.2 := Primrec.snd.comp Primrec.fst
  exact (fix_primrec.comp D Primrec.snd).and (pr_all (P := fun (y : Inp × List (List ℕ)) θ => Tle θ y.1.1) (ths_primrec.comp D Primrec.snd)
    (tle_primrec.comp Primrec.snd (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))

theorem pr_dn {m : A → ℕ} {M' M : A → List (List ℕ)} (hm : Primrec m) (h' : Primrec M') (h : Primrec M) : PrimrecPred fun a => Dn (m a) (M' a) (M a) :=
  pr_all_lt (P := fun a i => leB (pw (M' a) i) (pw (M a) i) = true) hm
    (pr_leB (pr_pw (h'.comp Primrec.fst) Primrec.snd) (pr_pw (h.comp Primrec.fst) Primrec.snd))

theorem isLo_primrec : PrimrecRel IsLo := by
  have m : Primrec fun y : List (List ℕ) × Inp => y.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have m' : Primrec fun z : (List (List ℕ) × Inp) × List (List ℕ) => z.1.2.2.1 := m.comp Primrec.fst
  have M : Primrec fun z : (List (List ℕ) × Inp) × List (List ℕ) => z.1.1 := Primrec.fst.comp Primrec.fst
  exact (isC_primrec.comp Primrec.snd Primrec.fst).and
    (pr_all (P := fun (y : List (List ℕ) × Inp) M' => IsC y.2 M' → Dn y.2.2.1 M' y.1 → Dn y.2.2.1 y.1 M') (cands_primrec.comp m)
      (pr_imp (isC_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) (pr_imp (pr_dn m' Primrec.snd M) (pr_dn m' M Primrec.snd))))

/-- **One primitive recursive program lists the minimal copies along all ordinals.** -/
theorem front_primrec : Primrec front := by
  have m : Primrec fun x : Inp => x.2.1 := Primrec.fst.comp Primrec.snd
  have f : Primrec fun x : Inp => (cands x.2.1).filter fun M => decide (IsLo M x) :=
    (isLo_primrec.listFilter.comp (cands_primrec.comp m) Primrec.id).of_eq fun x => by congr
  refine Primrec.list_map f ?_
  exact Primrec.list_map (f := fun y : Inp × List (List ℕ) => List.range y.1.2.1) (g := fun y i => pw y.2 i)
    (Primrec.list_range.comp (m.comp Primrec.fst)) (pr_pw (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

/-- **Occurrence along α is primitive recursive**, in the code of α and the pattern. -/
theorem occursAt_primrec : PrimrecPred OccursAt :=
  pr_ex (P := fun (x : Inp) M => IsC x M) (cands_primrec.comp (Primrec.fst.comp Primrec.snd)) isC_primrec
end

#print axioms cop_iff
#print axioms mem_front
#print axioms front_sound
#print axioms occursAt_iff
#print axioms same_front
#print axioms high_front
#print axioms front_primrec
#print axioms occursAt_primrec
#print axioms jumps_primrec
end LogicUnity.CrossRepo.MainMfr
