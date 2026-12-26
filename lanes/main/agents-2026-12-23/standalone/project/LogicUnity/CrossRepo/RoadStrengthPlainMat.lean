-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadStrengthPlainMat; 194 of 246 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadPatMatHunRow
import LogicUnity.CrossRepo.RoadPatMatVal
import LogicUnity.CrossRepo.RoadStrengthPlain

/-! (Text of the whole file in the library; not everything it names is kept here.)

# The matrices of `RoadStrengthPlain` are those of the project

`up` writes a matrix with N rows as one with zeros below. `expands_up`: expansion is the same. `matIso`: the standard matrices with at most N rows, as defined in `RoadStrengthPlain`,
are isomorphic to `PatMat.StdLt N`.
-/

namespace LogicUnity.Strength

open Ordinal Relation LogicUnity.OrderThree LogicUnity.CrossRepo

open PatMat (Mx ent)

set_option autoImplicit false

variable {N M : ℕ}

/-- A matrix with N rows, with zeros in all later rows. -/
def up (A : Mx N) : Matrix := A.map fun c m => if h : m < N then c ⟨m, h⟩ else 0

lemma up_length (A : Mx N) : (up A).length = A.length := List.length_map _

lemma entry_up (A : Mx N) : entry (up A) = ent A := by
  funext p m
  unfold entry up ent
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases A[p]? with _ | c <;> by_cases h : m < N <;> simp [h]

lemma up_eq_iff {A : Mx N} {B : Mx M} : up A = up B ↔ PatMat.Sm A B := by
  constructor
  · intro h
    exact ⟨by rw [← up_length A, h, up_length], fun p m => by rw [← entry_up, h, entry_up]⟩
  · intro h
    refine List.ext_getElem (by rw [up_length, up_length, h.1]) fun p h1 h2 => funext fun m => ?_
    have e := h.2 p m
    rw [← entry_up, ← entry_up] at e
    unfold entry at e
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at e

lemma up_inj {A B : Mx N} (h : up A = up B) : A = B := PatMat.eq_of_sm (up_eq_iff.1 h)

lemma rows_up (A : Mx N) : RowsLe N (up A) := by
  intro c hc m hm
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hc
  exact dif_neg (by omega)

/-! ### Ancestors and the root -/

lemma anc_iff (A : Matrix) (k : ℕ) : ∀ i j, Anc A k i j ↔ PatMat.Anc (entry A) k i j := by
  induction k with
  | zero => exact fun i j => Iff.rfl
  | succ k ih =>
    intro i j
    rw [PatMat.anc_iff_transGen]
    have e : (fun i j => Last A (fun x => Anc A k x j) k i j) = PatMat.Par (entry A) k := by
      funext i j
      refine propext ⟨fun h => ⟨(ih _ _).1 h.1.1, h.1.2, fun x _ ix hx => ?_⟩, fun h => ⟨⟨(ih _ _).2 h.1, h.2.1⟩, fun x hx => ?_⟩⟩
      · by_contra c
        exact absurd (h.2 ⟨(ih _ _).2 hx, not_le.1 c⟩) (by omega)
      · by_contra c
        have hx1 := (ih _ _).1 hx.1
        exact absurd (h.2.2 x hx1.lt (not_le.1 c) hx1) (not_le.2 hx.2)
    change TransGen (fun i j => Last A (fun x => Anc A k x j) k i j) i j ↔ _
    rw [e]

lemma parent_iff (A : Matrix) (m i j : ℕ) : Parent A m i j ↔ PatMat.Par (entry A) m i j := by
  refine ⟨fun h => ⟨(anc_iff ..).1 h.1.1, h.1.2, fun x _ ix hx => ?_⟩, fun h => ⟨⟨(anc_iff ..).2 h.1, h.2.1⟩, fun x hx => ?_⟩⟩
  · by_contra c
    exact absurd (h.2 ⟨(anc_iff ..).2 hx, not_le.1 c⟩) (by omega)
  · by_contra c
    have hx1 := (anc_iff ..).1 hx.1
    exact absurd (h.2.2 x hx1.lt (not_le.1 c) hx1) (not_le.2 hx.2)

lemma parent_row {A : Mx N} {m i j : ℕ} (h : Parent (up A) m i j) : m < N := by
  by_contra c
  have := h.1.2
  simp only [entry_up, PatMat.ent_out A (not_lt.1 c)] at this
  omega

lemma root_none {A : Mx N} (h : PatMat.root (ent A) (A.length - 1) N = none) (m r : ℕ) : ¬ Parent (up A) m r ((up A).length - 1) := fun p =>
  PatMat.root_none h m (parent_row p) r (by rw [← entry_up, ← up_length A]; exact (parent_iff ..).1 p)

lemma root_some {A : Mx N} {q : ℕ × ℕ} (h : PatMat.root (ent A) (A.length - 1) N = some q) : Root (up A) q.1 q.2 := by
  obtain ⟨-, -, h1, h2⟩ := PatMat.root_some h
  have p : Parent (up A) q.1 q.2 ((up A).length - 1) := (parent_iff ..).2 (by rw [entry_up, up_length]; exact h1)
  refine ⟨⟨⟨_, p⟩, ?_⟩, p⟩
  rintro m ⟨r, hr⟩
  by_contra c
  exact h2 m (not_le.1 c) (parent_row hr) r (by rw [← entry_up, ← up_length A]; exact (parent_iff ..).1 hr)

lemma Root.unique {A : Matrix} {m r m' r' : ℕ} (h : Root A m r) (h' : Root A m' r') : m = m' ∧ r = r' := by
  obtain rfl := h.1.unique h'.1
  exact ⟨rfl, IsGreatest.unique h.2 h'.2⟩

/-! ### Expansion -/

lemma flat_range {α : Type*} (f : ℕ → ℕ → α) (w K : ℕ) :
    (List.range K).flatMap (fun i => (List.range w).map (f i)) = (List.range (K * w)).map fun p => f (p / w) (p % w) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append, List.flatMap_singleton, List.map_map]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    have hp := List.mem_range.1 hp
    have w0 : 0 < w := by omega
    simp only [Function.comp]
    rw [Nat.mul_comm K w, Nat.mul_add_div w0, Nat.div_eq_of_lt hp, Nat.mul_add_mod, Nat.mod_eq_of_lt hp, Nat.add_zero]

lemma expand_up_some {A : Mx N} {q : ℕ × ℕ} (h : PatMat.root (ent A) (A.length - 1) N = some q) (n : ℕ) :
    up (PatMat.expand A n) = (up A).take q.2 ++ (List.range (n + 1)).flatMap (copy (up A) q.1 q.2) := by
  obtain ⟨-, hr, -, -⟩ := PatMat.root_some h
  have t : (up A).take q.2 = (List.range q.2).map (entry (up A)) := by
    refine List.ext_getElem (by rw [List.length_take, up_length, List.length_map, List.length_range]; omega) fun p h1 h2 => ?_
    rw [List.getElem_take, List.getElem_map, List.getElem_range]
    funext m
    unfold entry
    rw [List.getD_eq_getElem]
  rw [PatMat.expand_some h, List.range_add, List.map_append, up, List.map_append, List.map_map, List.map_map, List.map_map, t]
  congr 1
  · refine List.map_congr_left fun p hp => funext fun m => ?_
    have hp := List.mem_range.1 hp
    simp only [Function.comp, entry_up]
    by_cases c : m < N
    · rw [dif_pos c, PatMat.Ex, if_pos hp]
    · rw [dif_neg c, PatMat.ent_out A (not_lt.1 c)]
  · unfold copy
    rw [flat_range, up_length]
    refine List.map_congr_left fun p hp => funext fun m => ?_
    have np : ¬ q.2 + p < q.2 := by omega
    simp only [Function.comp, anc_iff, entry_up]
    by_cases c : m < N
    · rw [dif_pos c]
      simp only [PatMat.Ex, if_neg np, Nat.add_sub_cancel_left]
    · rw [dif_neg c, PatMat.ent_out A (not_lt.1 c), PatMat.ent_out A (not_lt.1 c), PatMat.ent_out A (not_lt.1 c)]
      simp

/-- **Expansion is the expansion of the project.** -/
lemma expands_up (A : Mx N) (n : ℕ) (X : Matrix) : Expands n (up A) X ↔ X = up (PatMat.expand A n) := by
  rcases h : PatMat.root (ent A) (A.length - 1) N with _ | q
  · have e : up (PatMat.expand A n) = (up A).dropLast := by rw [PatMat.expand_none h, up, up, List.map_dropLast]
    rw [e]
    refine ⟨fun x => ?_, fun x => x ▸ .noRoot (root_none h)⟩
    cases x with
    | noRoot _ => rfl
    | root r => exact absurd r.2 (root_none h _ _)
  · rw [expand_up_some h]
    refine ⟨fun x => ?_, fun x => x ▸ .root (root_some h)⟩
    cases x with
    | noRoot c => exact absurd (root_some h).2 (c _ _)
    | root r => obtain ⟨rfl, rfl⟩ := r.unique (root_some h); rfl

lemma up_nil {A : Mx N} : up A = [] ↔ A = [] := List.map_eq_nil_iff

lemma below_up {A B : Mx N} : Below (up A) (up B) ↔ PatMat.Lt A B := by
  constructor
  · intro h
    have key : ∀ {X Y : Matrix}, Below X Y → ∀ B : Mx N, up B = Y → ∃ A : Mx N, up A = X ∧ PatMat.Lt A B := by
      intro X Y h
      induction h with
      | single h =>
        rintro B rfl
        obtain ⟨h1, n, h2⟩ := h
        exact ⟨_, ((expands_up B n _).1 h2).symm, .single ⟨fun c => h1 (up_nil.2 c), n, rfl⟩⟩
      | tail _ h ih =>
        rintro B rfl
        obtain ⟨h1, n, h2⟩ := h
        obtain ⟨A, e, l⟩ := ih _ ((expands_up B n _).1 h2).symm
        exact ⟨A, e, .tail l ⟨fun c => h1 (up_nil.2 c), n, rfl⟩⟩
    obtain ⟨A', e, l⟩ := key h B rfl
    exact up_inj e ▸ l
  · exact TransGen.lift up fun A B h => ⟨fun c => h.1 (up_nil.1 c), let ⟨n, e⟩ := h.2; ⟨n, (expands_up ..).2 (congrArg up e)⟩⟩

lemma below_back {X : Matrix} {B : Mx N} (h : Below X (up B)) : ∃ A : Mx N, up A = X := by
  have key : ∀ {X Y : Matrix}, Below X Y → ∀ B : Mx N, up B = Y → ∃ A : Mx N, up A = X := by
    intro X Y h
    induction h with
    | single h => rintro B rfl; obtain ⟨-, n, h2⟩ := h; exact ⟨_, ((expands_up B n _).1 h2).symm⟩
    | tail _ h ih => rintro B rfl; obtain ⟨-, n, h2⟩ := h; exact ih _ ((expands_up B n _).1 h2).symm
  exact key h B rfl

/-! ### Standard matrices -/

lemma up_chain (N k : ℕ) : up (PatMat.chain N k) = stairs N k := by
  rw [up, PatMat.chain, stairs, List.map_map]
  refine List.map_congr_left fun i _ => funext fun m => ?_
  by_cases h : m < N <;> simp [h]

lemma standard_down {A : Matrix} (h : Standard A) : ∃ (N : ℕ) (B : Mx N), PatMat.Std N B ∧ up B = A := by
  induction h with
  | start N => exact ⟨N, _, .chain 1, up_chain N 1⟩
  | expand n _ e ih =>
    obtain ⟨N, B, hB, rfl⟩ := ih
    exact ⟨N, _, .expand n hB, ((expands_up B n _).1 e).symm⟩

lemma standard_up {A : Mx N} (h : PatMat.Std N A) : Standard (up A) := by
  induction h with
  | chain k => rw [← up_eq_iff.2 (PatMat.seed_expand N k)]; exact .expand k (.start (N + 1)) (up_chain (N + 1) 1 ▸ (expands_up (PatMat.chain (N + 1) 1) k _).2 rfl)
  | expand n _ ih => exact .expand n ih ((expands_up _ n _).2 rfl)

lemma standard_rows {A : Matrix} (h : Standard A) (hN : RowsLe N A) : ∃ B : Mx N, PatMat.Std N B ∧ up B = A := by
  obtain ⟨M, B, hB, rfl⟩ := standard_down h
  have s : PatMat.Sm (PatMat.rs N B) B := PatMat.rs_sm B fun p m hm => by
    rw [← entry_up]; unfold entry
    rcases Nat.lt_or_ge p (up B).length with c | c
    · rw [List.getD_eq_getElem _ _ c]; exact hN _ (List.getElem_mem c) m hm
    · rw [List.getD_eq_default _ _ c]
  exact ⟨_, (PatMat.std_sm s).2 hB, up_eq_iff.2 s⟩

/-- **The standard matrices with at most N rows are those of the project, with the same order.** -/
noncomputable def matIso (N : ℕ) : PatMat.StdLt N ≃r MatLt N where
  toEquiv := Equiv.ofBijective (fun A => ⟨up A.1, standard_up A.2, rows_up A.1⟩)
    ⟨fun _ _ h => Subtype.ext (up_inj (congrArg Subtype.val h)), fun A => let ⟨B, h1, h2⟩ := standard_rows A.2.1 A.2.2; ⟨⟨B, h1⟩, Subtype.ext h2⟩⟩
  map_rel_iff' := below_up

theorem expansionUnique : ExpansionUnique := by
  intro N A hA n
  have e : A = up (N := N) (A.map fun c m => c m) := by
    rw [up, List.map_map]
    refine (List.map_id A).symm.trans (List.map_congr_left fun c hc => funext fun m => ?_)
    by_cases h : m < N
    · simp [h]
    · simpa [h] using hA c hc m (not_lt.1 h)
  rw [e]
  exact ⟨_, (expands_up ..).2 rfl, fun X hX => (expands_up ..).1 hX⟩

theorem fromStairs : FromStairs := by
  intro N A
  constructor
  · rintro ⟨h, hN⟩
    obtain ⟨B, hB, rfl⟩ := standard_rows h hN
    obtain ⟨k, hk⟩ := hB.le_chain
    refine ⟨k + 1, ?_⟩
    rw [← up_chain]
    exact (PatMat.le_iff.1 hk).imp (congrArg up) below_up.2
  · rintro ⟨k, h⟩
    rw [← up_chain] at h
    rcases h with rfl | h
    · exact ⟨standard_up (.chain k), rows_up _⟩
    · obtain ⟨B, rfl⟩ := below_back h
      exact ⟨standard_up (.of_le (below_up.1 h).le (.chain k)), rows_up _⟩

end LogicUnity.Strength
