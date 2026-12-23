import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothGap

/-!
# Every copy of a pattern with movers lies in a copy of a closed one

`fill`: let ρ be a copy of the pattern D along any index order α. Then there is a closed pattern Q on finitely many more seeds, with the movers of D and finitely
many new ones, and a copy of Q along α that is ρ on the old seeds.

What is added. Every gap of the copy is a sum of powers of ω. After each partial sum q, before the next power ω^e, put the seeds q + 1, q + ω, …, q + ω^e,
and for each k < e a mover that moves q to q + ω^k and fixes q + ω^(k+1). (If e is not finite, the powers that occur in the copy are numbered.)
Along ω all gaps are finite. Then no new mover is needed: it is enough to add all numbers below the last seed.
`one_first`, `one_second`: the two closed patterns for the pattern of `one_mover`.
-/

namespace LogicUnity.CrossRepo.MainMeasBoth
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm put ltG Right Down sm_put down_put ltG_iff pw_pos pw_absorb sm_lt)
open LogicUnity.CrossRepo.MainMeasMov

set_option autoImplicit false

universe u

/-! ### Sums of powers of ω -/

theorem exists_sum (γ : Ordinal.{u}) : ∃ L : List Ordinal.{u}, sm id L = γ := by
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    by_cases z : γ = 0
    · exact ⟨[], z.symm⟩
    have le : ω ^ log ω γ ≤ γ := opow_log_le_self ω z
    have e := Ordinal.add_sub_cancel_of_le le
    have lt : γ - ω ^ log ω γ < γ := by
      refine lt_of_le_of_ne (Ordinal.sub_le_self _ _) fun c => ?_
      rw [c] at e
      have := add_le_right_iff_mul_omega0_le.mp e.le
      rw [← opow_succ] at this
      exact absurd (lt_opow_succ_log_self one_lt_omega0 γ) (not_lt.mpr this)
    obtain ⟨L, hL⟩ := ih _ lt
    exact ⟨log ω γ :: L, by rw [sm, hL]; exact e⟩

/-- Finitely many ordinals can be numbered in their order. -/
theorem exists_number (S : Finset Ordinal.{u}) : ∃ h : ℕ → Ordinal.{u}, StrictMono h ∧ ∀ x ∈ S, ∃ k, h k = x := by
  classical
  have : ∃ (h : ℕ → Ordinal.{u}) (n : ℕ), StrictMono h ∧ (∀ x ∈ S, ∃ k < n, h k = x) ∧ ∀ k < n, h k ∈ S := by
    induction S using Finset.induction_on_max with
    | empty => exact ⟨Nat.cast, 0, Nat.strictMono_cast, by simp, by simp⟩
    | insert a S ha ih =>
      obtain ⟨h, n, h1, h2, h3⟩ := ih
      refine ⟨fun k => if k < n then h k else a + ((k - n : ℕ) : Ordinal.{u}), n + 1, fun i j l => ?_, fun x hx => ?_, fun k hk => ?_⟩
      · dsimp only
        split_ifs with c d d
        · exact h1 l
        · exact (ha _ (h3 i c)).trans_le le_self_add
        · omega
        · exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (by omega))
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨n, by omega, by simp⟩
        · obtain ⟨k, hk, e⟩ := h2 x hx
          exact ⟨k, by omega, by simp [hk, e]⟩
      · dsimp only
        split_ifs with c
        · exact Finset.mem_insert_of_mem (h3 k c)
        · rw [show k - n = 0 by omega]; simp
  obtain ⟨h, n, h1, h2, -⟩ := this
  exact ⟨h, h1, fun x hx => (h2 x hx).imp fun _ k => k.2⟩

theorem sm_map (h : ℕ → Ordinal.{u}) : ∀ l : List ℕ, sm id (l.map h) = sm h l
  | [] => rfl
  | a :: l => by rw [List.map_cons, sm, sm, sm_map h l]; rfl

/-! ### Stairs -/

/-- Every exponent is 0 or one more than the one before. -/
def Stair (e : List ℕ) : Prop := ∀ t < e.length, e.getD t 0 = 0 ∨ (0 < t ∧ e.getD t 0 = e.getD (t-1) 0 + 1)

theorem stair_range (n : ℕ) : Stair (List.range n) := by
  intro t ht
  rw [List.length_range] at ht
  rcases Nat.eq_zero_or_pos t with rfl | p
  · left; simp [List.getD_eq_getElem?_getD, ht]
  · right; refine ⟨p, ?_⟩
    simp [List.getD_eq_getElem?_getD, ht, show t - 1 < n by omega]; omega

theorem stair_app {e e' : List ℕ} (h : Stair e) (h' : Stair e') : Stair (e ++ e') := by
  intro t ht
  rw [List.length_append] at ht
  by_cases c : t < e.length
  · rw [List.getD_append _ _ _ _ c, List.getD_append _ _ _ _ (by omega)]
    exact h t c
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    rcases h' (t - e.length) (by omega) with z | ⟨p, z⟩
    · exact .inl z
    · refine .inr ⟨by omega, ?_⟩
      rw [List.getD_append_right _ _ _ _ (by omega), z, show t - 1 - e.length = t - e.length - 1 by omega]

theorem stair_flat {A : Type*} (f : A → List ℕ) (hf : ∀ a, Stair (f a)) : ∀ l : List A, Stair (l.flatMap f)
  | [] => fun _ h => absurd h (Nat.not_lt_zero _)
  | a :: l => by rw [List.flatMap_cons]; exact stair_app (hf a) (stair_flat f hf l)

theorem Stair.back {e : List ℕ} (h : Stair e) {t : ℕ} (ht : t < e.length) : ∀ s ≤ e.getD t 0, s ≤ t ∧ e.getD (t-s) 0 = e.getD t 0 - s := by
  intro s
  induction s with
  | zero => intro _; exact ⟨Nat.zero_le _, rfl⟩
  | succ s ih =>
    intro hs
    obtain ⟨h1, h2⟩ := ih (by omega)
    rcases h (t-s) (by omega) with z | ⟨p, z⟩
    · omega
    · rw [show t - (s+1) = t - s - 1 by omega]
      exact ⟨by omega, by omega⟩

/-- Inside a stair the places are the powers of ω. -/
theorem Stair.place {e : List ℕ} (h : Stair e) {φ : ℕ → Ordinal.{u}} (hφ : StrictMono φ) {t : ℕ} (ht : t < e.length) :
    ∀ r ≤ e.getD t 0, plc φ e (t - e.getD t 0 + r + 1) = plc φ e (t - e.getD t 0) + ω ^ φ r := by
  intro r
  have g (r : ℕ) (hr : r ≤ e.getD t 0) : e.getD (t - e.getD t 0 + r) 0 = r := by
    have h1 := (h.back ht _ le_rfl).1
    have h2 := (h.back ht (e.getD t 0 - r) (by omega)).2
    rw [show t - e.getD t 0 + r = t - (e.getD t 0 - r) by omega, h2]
    omega
  have h1 := (h.back ht _ le_rfl).1
  induction r with
  | zero =>
    intro hr
    have := g 0 hr
    rw [Nat.add_zero] at this ⊢
    rw [plc_succ φ e (by omega), this]
  | succ r ih =>
    intro hr
    rw [plc_succ φ e (by omega), g _ hr, show t - e.getD t 0 + (r + 1) = t - e.getD t 0 + r + 1 by omega, ih (by omega), add_assoc,
      pw_absorb ((opow_lt_opow_iff_right one_lt_omega0).mpr (hφ (Nat.lt_succ_self r))) le_rfl]

theorem sm_range {h : ℕ → Ordinal.{u}} (hh : StrictMono h) (x : ℕ) : sm h (List.range (x+1)) = ω ^ h x := by
  rw [List.range_succ, sm_app]
  have : sm h (List.range x) < ω ^ h x := by
    have : ∀ l : List ℕ, (∀ y ∈ l, y < x) → sm h l < ω ^ h x := fun l H => sm_lt (right_nl hh) fun y hy => hh (H y hy)
    exact this _ fun y hy => List.mem_range.mp hy
  simp only [sm, add_zero]
  exact pw_absorb this le_rfl

/-- The stairs for a list of exponents. -/
def blk (l : List ℕ) : List ℕ := l.flatMap fun x => List.range (x+1)

theorem sm_blk {h : ℕ → Ordinal.{u}} (hh : StrictMono h) : ∀ l : List ℕ, sm h (blk l) = sm h l
  | [] => rfl
  | x :: l => by
    have : blk (x :: l) = List.range (x+1) ++ blk l := List.flatMap_cons
    rw [this, sm_app, sm_range hh, sm_blk hh l, sm]

/-! ### Filling the gaps -/

/-- The new movers. -/
def wit (e : List ℕ) : List (List (ℕ × ℕ)) :=
  ((List.range e.length).filter fun t => decide (e.getD t 0 ≠ 0)).map fun t => [(t - e.getD t 0, t), (t+1, t+1)]

/-- The old movers at the new places. -/
def old (D : Data) (P : ℕ → ℕ) : List (List (ℕ × ℕ)) :=
  D.2.map fun l => (l.filter fun p => decide (p.1 < D.1 ∧ p.2 < D.1)).map fun p => (P p.1, P p.2)

/-- The filled pattern. -/
def filled (D : Data) (P : ℕ → ℕ) (e : List ℕ) : Data := (e.length + 1, old D P ++ wit e)

theorem mem_wit {e : List ℕ} {l : List (ℕ × ℕ)} : l ∈ wit e ↔ ∃ t < e.length, e.getD t 0 ≠ 0 ∧ l = [(t - e.getD t 0, t), (t+1, t+1)] := by
  simp only [wit, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩; exact ⟨t, h1, h2, rfl⟩
  · rintro ⟨t, h1, h2, rfl⟩; exact ⟨t, ⟨h1, h2⟩, rfl⟩

theorem mem_old {D : Data} {P : ℕ → ℕ} {l : List (ℕ × ℕ)} (h : l ∈ old D P) : ∃ l' ∈ D.2, ∀ p ∈ l, ∃ a b : Fin D.1, (a.val, b.val) ∈ l' ∧
    p = (P a, P b) := by
  obtain ⟨l', hl, rfl⟩ := List.mem_map.mp h
  refine ⟨l', hl, fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hq
  have h2 := of_decide_eq_true h2
  exact ⟨⟨_, h2.1⟩, ⟨_, h2.2⟩, h1, rfl⟩

section
variable {α : Ordinal.{u}} {D : Data} {ρ : Fin D.1 → Iio α} (hρ : StrictMono ρ) (E : Ext (rel D) ρ) {P : ℕ → ℕ} {e : List ℕ} (S : Stair e)
  {h : ℕ → Ordinal.{u}} (hh : StrictMono h) (hP : ∀ i : Fin D.1, P i ≤ e.length ∧ plc h e (P i) = ρ i) (lt : plc h e e.length < α)
include hρ hP

theorem place_le (a b : Fin D.1) : P a ≤ P b ↔ a ≤ b := by
  constructor
  · intro l
    have := plc_mono h e l
    rw [(hP a).2, (hP b).2] at this
    exact hρ.le_iff_le.mp this
  · intro l
    by_contra c
    have := plc_lt h e (not_le.mp c) (hP a).1
    rw [(hP a).2, (hP b).2] at this
    exact absurd (hρ.monotone l) (not_le.mpr this)

include E S hh lt

/-- All movers of the filled pattern satisfy the inequalities. -/
theorem filled_pairs : ∀ l ∈ (filled D P e).2, ∀ p ∈ l, ∀ q ∈ l, p.1 ≤ p.2 ∧ p.2 ≤ e.length ∧
    (p.1 ≤ q.1 → plc h e p.2 + (plc h e q.1 - plc h e p.1) ≤ plc h e q.2) ∧ plc h e p.2 + (α - plc h e p.1) ≤ α := by
  intro l hl p hp q hq
  rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨l', hl', H⟩ := mem_old hl
    obtain ⟨a, b, g, rfl⟩ := H p hp
    obtain ⟨a', b', g', rfl⟩ := H q hq
    obtain ⟨h1, h2, h3⟩ := (ext_iff hρ).mp E ⟨l', hl'⟩ a b g
    refine ⟨(place_le hρ hP a b).mpr h1, (hP b).1, fun c => ?_, ?_⟩
    · have := h3 a' b' g' ((place_le hρ hP a a').mp c)
      rwa [(hP a).2, (hP b).2, (hP a').2, (hP b').2]
    · rwa [(hP a).2, (hP b).2]
  · obtain ⟨t, ht, ne, rfl⟩ := mem_wit.mp hl
    have bt := (S.back ht _ le_rfl).1
    have st := S.place hh ht (e.getD t 0 - 1) (by omega)
    have st' := S.place hh ht (e.getD t 0) le_rfl
    rw [show t - e.getD t 0 + (e.getD t 0 - 1) + 1 = t by omega] at st
    rw [show t - e.getD t 0 + e.getD t 0 + 1 = t + 1 by omega] at st'
    have ab : ω ^ h (e.getD t 0 - 1) < ω ^ h (e.getD t 0) := (opow_lt_opow_iff_right one_lt_omega0).mpr (hh (by omega))
    have fix (β : Ordinal.{u}) (hβ : plc h e (t+1) ≤ β) : plc h e t + (β - plc h e (t - e.getD t 0)) ≤ β := by
      have le : plc h e (t - e.getD t 0) ≤ β := (plc_mono h e (by omega)).trans hβ
      rw [st, add_assoc, pw_absorb ab, Ordinal.add_sub_cancel_of_le le]
      rw [← add_le_add_iff_left (plc h e (t - e.getD t 0)), Ordinal.add_sub_cancel_of_le le, ← st']
      exact hβ
    have top : plc h e (t+1) < α := (plc_mono h e ht).trans_lt lt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact ⟨Nat.sub_le _ _, ht.le, fun _ => by rw [Ordinal.sub_self, add_zero], fix α top.le⟩
    · exact ⟨by dsimp only; omega, ht.le, fun _ => fix _ le_rfl, fix α top.le⟩
    · exact ⟨le_rfl, ht, fun c => by dsimp only at c; omega, (Ordinal.add_sub_cancel_of_le top.le).le⟩
    · exact ⟨le_rfl, ht, fun _ => by rw [Ordinal.sub_self, add_zero], (Ordinal.add_sub_cancel_of_le top.le).le⟩

/-- **The filled pattern is closed.** -/
theorem filled_gaps : Gaps (filled D P e) e := by
  refine ⟨rfl, fun i hi => ?_, fun l hl p hp q hq _ _ _ _ => ?_⟩
  · have hi : i < e.length := hi
    rcases S i hi with z | ⟨p, z⟩
    · exact .inl z
    · have bt := (S.back hi _ le_rfl).1
      exact .inr ⟨_, List.mem_append_right _ (mem_wit.mpr ⟨i, hi, by omega, rfl⟩), by simp, i-1, by omega, z, i - e.getD i 0, by omega, by omega, by simp⟩
  · obtain ⟨h1, h2, h3, -⟩ := filled_pairs hρ E S hh hP lt l hl p hp q hq
    refine ⟨h1, fun c => (leB_iff hh _ _).mpr ?_⟩
    rw [sm_app, ← plc_sub h e c]
    exact h3 c

/-- **The filled places are a copy of the filled pattern.** -/
theorem filled_copy : ∃ X : Fin (filled D P e).1 → Iio α, StrictMono X ∧ Ext (rel (filled D P e)) X ∧ ∀ i, (X i : Ordinal.{u}) = plc h e i := by
  have b (i : Fin (filled D P e).1) : plc h e i < α := (plc_mono h e (Nat.le_of_lt_succ i.2)).trans_lt lt
  have st : StrictMono fun i : Fin (filled D P e).1 => (⟨plc h e i, b i⟩ : Iio α) := fun i j l => plc_lt h e l (Nat.le_of_lt_succ j.2)
  refine ⟨_, st, (ext_iff st).mpr fun a i j g => ?_, fun _ => rfl⟩
  obtain ⟨h1, -, -, h4⟩ := filled_pairs hρ E S hh hP lt a.1 a.2 _ g _ g
  exact ⟨h1, h4, fun i' j' g' l => (filled_pairs hρ E S hh hP lt a.1 a.2 _ g _ g').2.2.1 l⟩

end

/-- Q contains D: the seeds of D are at the places P, and every mover of D is part of a mover of Q. -/
def Contains (D Q : Data) (P : Fin D.1 → Fin Q.1) : Prop :=
  StrictMono P ∧ ∀ l ∈ D.2, ∃ l' ∈ Q.2, ∀ i j : Fin D.1, (i.val, j.val) ∈ l → ((P i).val, (P j).val) ∈ l'

/-- A finite tuple is given by a stair. -/
theorem exists_stair {α : Ordinal.{u}} {m : ℕ} (ρ : Fin (m+1) → Iio α) (hρ : StrictMono ρ) : ∃ (P : ℕ → ℕ) (e : List ℕ) (h : ℕ → Ordinal.{u}),
    Stair e ∧ StrictMono h ∧ (∀ i : Fin (m+1), P i ≤ e.length ∧ plc h e (P i) = ρ i) ∧ plc h e e.length < α := by
  classical
  let r (k : ℕ) : Ordinal.{u} := if hk : k < m + 1 then ρ ⟨k, hk⟩ else 0
  let γ (k : ℕ) : Ordinal.{u} := r k - if k = 0 then 0 else r (k-1)
  choose L hL using fun k => exists_sum (γ k)
  obtain ⟨h, hh, H⟩ := exists_number ((Finset.range (m+1)).biUnion fun k => (L k).toFinset)
  choose! inv hinv using H
  let l (k : ℕ) : List ℕ := (L k).map inv
  have hl (k : ℕ) (hk : k < m + 1) : sm h (l k) = γ k := by
    rw [← hL k, ← sm_map]
    congr 1
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (L k)]
    exact List.map_congr_left fun x hx => hinv x (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, List.mem_toFinset.mpr hx⟩)
  let B (k : ℕ) : List ℕ := (List.range (k+1)).flatMap fun k => blk (l k)
  have B1 (k : ℕ) : B (k+1) = B k ++ blk (l (k+1)) := by simp [B, List.range_succ, List.flatMap_append]
  have B0 : B 0 = blk (l 0) := by simp [B]
  have val : ∀ k (hk : k < m + 1), sm h (B k) = ρ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [B0, sm_blk hh, hl 0 hk]
      simp [γ, r]
    | succ k ih =>
      intro hk
      rw [B1, sm_app, sm_blk hh, hl _ hk, ih (by omega)]
      have e1 : γ (k+1) = ρ ⟨k+1, hk⟩ - ρ ⟨k, by omega⟩ := by
        simp only [γ, r, dif_pos hk, Nat.add_sub_cancel, dif_pos (show k < m + 1 by omega), Nat.succ_ne_zero, if_false]
      rw [e1]
      exact Ordinal.add_sub_cancel_of_le (hρ.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k)))
  have pre : ∀ {k n : ℕ}, k ≤ n → B k <+: B n := by
    intro k n kn
    induction n, kn using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ n _ ih => rw [B1]; exact ih.trans (List.prefix_append _ _)
  have tk {k n : ℕ} (kn : k ≤ n) : plc h (B n) (B k).length = sm h (B k) := by
    rw [plc, ← List.prefix_iff_eq_take.mp (pre kn)]
  refine ⟨fun k => (B k).length, B m, h, stair_flat _ (fun k => stair_flat _ (fun x => stair_range _) _) _, hh, fun i => ?_, ?_⟩
  · exact ⟨(pre (Nat.le_of_lt_succ i.2)).length_le, by rw [tk (Nat.le_of_lt_succ i.2), val _ i.2]⟩
  · rw [tk le_rfl, val m (Nat.lt_succ_self m)]
    exact (ρ _).2

/-- **Every copy of a pattern lies in a copy of a closed pattern that contains the pattern**, along every index order. -/
theorem fill {α : Ordinal.{u}} (D : Data) {ρ : Fin D.1 → Iio α} (hρ : StrictMono ρ) (E : Ext (rel D) ρ) :
    ∃ (Q : Data) (P : Fin D.1 → Fin Q.1) (X : Fin Q.1 → Iio α), Closed Q ∧ Contains D Q P ∧ StrictMono X ∧ Ext (rel Q) X ∧ X ∘ P = ρ := by
  obtain ⟨m, M⟩ := D
  cases m with
  | zero =>
    refine ⟨(0, M), id, ρ, ⟨[], by simp [box], rfl, by simp, ?_⟩, ⟨strictMono_id, fun l hl => ⟨l, hl, fun _ _ h => h⟩⟩, hρ, E, rfl⟩
    exact fun _ _ _ _ _ _ c => absurd c (Nat.not_lt_zero _)
  | succ m =>
    obtain ⟨P, e, h, S, hh, hP, lt⟩ := exists_stair ρ hρ
    obtain ⟨X, h1, h2, h3⟩ := filled_copy (D := (m+1, M)) hρ E S hh hP lt
    refine ⟨filled (m+1, M) P e, fun i => ⟨P i, Nat.lt_succ_of_le (hP i).1⟩, X, (filled_gaps (D := (m+1, M)) hρ E S hh hP lt).closed,
      ⟨fun i j l => ?_, fun l hl => ⟨_, List.mem_append_left _ (List.mem_map_of_mem hl), fun i j g => ?_⟩⟩, h1, h2, ?_⟩
    · exact not_le.mp fun c => absurd ((place_le (D := (m+1, M)) hρ hP j i).mp c) (not_le.mpr l)
    · exact List.mem_map.mpr ⟨(i.val, j.val), List.mem_filter.mpr ⟨g, decide_eq_true ⟨i.2, j.2⟩⟩, rfl⟩
    · exact funext fun i => Subtype.ext ((h3 _).trans (hP i).2)

/-- A copy of a pattern that contains D gives a copy of D. -/
theorem Contains.copy {D Q : Data} {P : Fin D.1 → Fin Q.1} (c : Contains D Q P) {I : Type*} [Preorder I] {X : Fin Q.1 → I} (h : StrictMono X)
    (E : Ext (rel Q) X) : StrictMono (X ∘ P) ∧ Ext (rel D) (X ∘ P) := by
  refine ⟨h.comp c.1, fun a => ?_⟩
  obtain ⟨l', hl, H⟩ := c.2 a.1 a.2
  obtain ⟨σ, hσ, K⟩ := E ⟨l', hl⟩
  exact ⟨σ, hσ, fun i j g => K _ _ (H i j g)⟩

/-- **Below each copy lies the restriction of the least copy of a closed pattern.** The minimal copies of D are such restrictions. -/
theorem below_fill {α : Ordinal.{u}} (D : Data) {ρ : Fin D.1 → Iio α} (hρ : StrictMono ρ) (E : Ext (rel D) ρ) :
    ∃ (Q : Data) (e : List ℕ) (P : Fin D.1 → Fin Q.1) (b : ∀ i : Fin D.1, pl e (P i) < α), Gaps Q e ∧ Contains D Q P ∧
      StrictMono (fun i => (⟨_, b i⟩ : Iio α)) ∧ Ext (rel D) (fun i => (⟨_, b i⟩ : Iio α)) ∧ ∀ i, (⟨_, b i⟩ : Iio α) ≤ ρ i := by
  obtain ⟨Q, P, X, ⟨e, -, g⟩, c, h1, h2, h3⟩ := fill D hρ E
  obtain ⟨b, s, E', le⟩ := closed_least g h1 h2
  obtain ⟨s', E''⟩ := c.copy s E'
  exact ⟨Q, e, P, fun i => b (P i), g, c, s', E'', fun i => by rw [← h3]; exact le (P i)⟩

/-! ### The pattern of `one_mover` -/

/-- The first closed pattern: two seeds more. -/
def oneFirst : Data := (11, [[(0, 3), (3, 6), (4, 8), (6, 10)]])

/-- The second one: one seed more. -/
def oneSecond : Data := (10, [[(0, 3), (3, 6), (5, 8), (6, 9)]])

/-- **What must be added to the pattern of `one_mover`**: a seed between the seeds 4 and 5 and one before the last, or a seed between 3 and 4. Both patterns are closed
and contain the pattern. -/
theorem one_both : Closed oneFirst ∧ Closed oneSecond ∧
    Contains (MainBench.single MainBench.oneCode) oneFirst (![0, 1, 2, 3, 4, 6, 7, 8, 10] : Fin 9 → Fin 11) ∧
    Contains (MainBench.single MainBench.oneCode) oneSecond (![0, 1, 2, 3, 5, 6, 7, 8, 9] : Fin 9 → Fin 10) := by
  refine ⟨Gaps.closed (e := List.replicate 10 0) ⟨rfl, ?_, ?_⟩, Gaps.closed (e := List.replicate 9 0) ⟨rfl, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact fun i hi => .inl ((by decide : ∀ i < 10, (List.replicate 10 0).getD i 0 = 0) i hi)
  · unfold All oneFirst; decide
  · exact fun i hi => .inl ((by decide : ∀ i < 9, (List.replicate 9 0).getD i 0 = 0) i hi)
  · unfold All oneSecond; decide
  · change StrictMono (![0, 1, 2, 3, 4, 6, 7, 8, 10] : Fin 9 → Fin 11); decide
  · intro l hl
    refine ⟨_, List.mem_cons_self, ?_⟩
    obtain rfl := List.mem_singleton.mp hl
    decide
  · change StrictMono (![0, 1, 2, 3, 5, 6, 7, 8, 9] : Fin 9 → Fin 10); decide
  · intro l hl
    refine ⟨_, List.mem_cons_self, ?_⟩
    obtain rfl := List.mem_singleton.mp hl
    decide

end LogicUnity.CrossRepo.MainMeasBoth
