import LogicUnity.CrossRepo.RoadCrossRootMainBenchElfLift

/-!
# Order with marks for successors and limits

`suc : Cal (ω * ω)`: a set of ordinals is closed if with δ + 1 it contains δ; a pattern is a list of marks, `true` for 0 or a successor, `false` for a limit. This is the calculus on the exponents that belongs
to the level `enx`.
-/

namespace LogicUnity.CrossRepo.MainBenchElf
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (Right)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainBenchEnx (Mk ov nlp right_ov right_nlp ov_lt ov_surj ov_inj ov_lim nlp_primrec lim_step lim_add sinj)

set_option autoImplicit false

universe u v

/-- The mark of place i. -/
def mk (m : List Bool) (i : ℕ) : Bool := m.getD i false

/-- Copies: increasing; marked exactly at 0 and successors; with δ + 1 also δ. -/
def CopyS (m : List Bool) (c : ℕ → Ordinal.{u}) : Prop := Inc m.length c ∧ (∀ i < m.length, mk m i = true ↔ Mk (c i)) ∧ ∀ i < m.length, ∀ δ, c i = δ + 1 → ∃ j < m.length, c j = δ

/-- The least values ω·a + b. -/
def vl (m : List Bool) : ℕ → ℕ × ℕ
  | 0 => if mk m 0 then (0, 0) else (1, 0)
  | i+1 => if mk m (i+1) then ((vl m i).1, (vl m i).2 + 1) else ((vl m i).1 + 1, 0)

theorem ov_zero : ov.{u} (0, 0) = 0 := by simp [ov]
theorem ov_succ (a b : ℕ) : ov.{u} (a, b+1) = ov (a, b) + 1 := by simp [ov, add_assoc]
theorem ov_next (a b : ℕ) : ov.{u} (a+1, 0) = ov (a, b) + ω := by
  have : (b : Ordinal.{u}) + ω = ω := Ordinal.natCast_add_omega0 b
  simp [ov, mul_add, add_assoc, this]

theorem vl_mk (m : List Bool) (i : ℕ) : mk m i = true ↔ Mk (ov.{u} (vl m i)) := by
  rcases i with _ | i
  · rw [vl]; split
    · next h => exact iff_of_true h (.inl ov_zero)
    · next h => exact iff_of_false h (ov_lim 0)
  · rw [vl]; split
    · next h => exact iff_of_true h (.inr ⟨_, ov_succ _ _⟩)
    · next h => exact iff_of_false h (ov_lim _)

theorem vl_mono (m : List Bool) : StrictMono fun i => ov.{u} (vl m i) := strictMono_nat_of_lt_succ fun i => by
  rw [vl]; split
  · rw [ov_succ]; exact lt_add_of_pos_right _ one_pos
  · rw [ov_next _ (vl m i).2]; exact lt_add_of_pos_right _ omega0_pos

section
variable {m : List Bool} {c : ℕ → Ordinal.{u}} (h : CopyS m c)
include h

theorem cs_zero (h0 : 0 < m.length) (k : mk m 0 = true) : c 0 = 0 := by
  rcases (h.2.1 0 h0).mp k with e | ⟨δ, e⟩
  · exact e
  · obtain ⟨j, hj, e'⟩ := h.2.2 0 h0 δ e
    have a : c j < c 0 := by rw [e, e']; exact lt_add_of_pos_right _ one_pos
    rcases Nat.eq_zero_or_pos j with rfl | l
    exacts [absurd a (lt_irrefl _), absurd a (lt_asymm (h.1 0 j l hj))]

theorem cs_succ {i : ℕ} (hi : i + 1 < m.length) (k : mk m (i+1) = true) : c (i+1) = c i + 1 := by
  have l := h.1 i (i+1) (by omega) hi
  rcases (h.2.1 _ hi).mp k with e | ⟨δ, e⟩
  · rw [e] at l; exact absurd l (not_lt.mpr zero_le)
  · obtain ⟨j, hj, e'⟩ := h.2.2 _ hi δ e
    have a : c j < c (i+1) := by rw [e, e']; exact lt_add_of_pos_right _ one_pos
    have ji : j ≤ i := by
      by_contra q
      rcases (show i + 1 ≤ j by omega).eq_or_lt with rfl | q
      exacts [lt_irrefl _ a, lt_asymm a (h.1 _ _ q hj)]
    have b : δ ≤ c i := by
      rw [← e']; rcases ji.eq_or_lt with rfl | q
      exacts [le_rfl, (h.1 _ _ q (by omega)).le]
    rw [e, ← Order.succ_eq_add_one, Order.lt_succ_iff] at l
    rw [e, le_antisymm b l]

theorem cs_lim0 (h0 : 0 < m.length) (k : ¬ mk m 0 = true) : ω ≤ c 0 := by
  have n := (h.2.1 0 h0).not.mp k
  have := lim_step (pos_iff_ne_zero.mpr fun e => n (.inl e)) n
  rwa [zero_add] at this

theorem cs_lim {i : ℕ} (hi : i + 1 < m.length) (k : ¬ mk m (i+1) = true) : c i + ω ≤ c (i+1) := lim_step (h.1 i (i+1) (by omega) hi) ((h.2.1 _ hi).not.mp k)
end

theorem lowS_copy (m : List Bool) : CopyS m fun i => ov.{u} (vl m i) := by
  refine ⟨fun i j l _ => vl_mono m l, fun i _ => vl_mk m i, fun i hi δ e => ?_⟩
  have k := (vl_mk.{u} m i).mpr (.inr ⟨δ, e⟩)
  rcases i with _ | i
  · beta_reduce at e
    rw [vl, if_pos k, ov_zero] at e
    exact absurd e (lt_of_lt_of_le one_pos (le_add_self : (1 : Ordinal.{u}) ≤ δ + 1)).ne
  · beta_reduce at e
    rw [vl, if_pos k, ov_succ] at e
    exact ⟨i, by omega, sinj e⟩

theorem lowS_le {m : List Bool} {c : ℕ → Ordinal.{u}} (h : CopyS m c) : ∀ i < m.length, ov (vl m i) ≤ c i := by
  intro i
  induction i with
  | zero =>
    intro h0; rw [vl]; split
    · rw [ov_zero]; exact zero_le
    · next k => have := cs_lim0 h h0 k; simpa [ov] using this
  | succ i ih =>
    intro hi; rw [vl]; split
    · next k => rw [ov_succ, cs_succ h hi k]; exact add_le_add_left (ih (by omega)) 1
    · next k => rw [ov_next _ (vl m i).2]; exact (add_le_add_left (ih (by omega)) ω).trans (cs_lim h hi k)

/-! ### Closed sets -/

/-- Below each point there are finitely many points that a closed set with it must contain. -/
theorem below_suc (z : Ordinal.{u}) : ∃ S : Set Ordinal.{u}, S.Finite ∧ z ∈ S ∧ (∀ δ, δ + 1 ∈ S → δ ∈ S) ∧ (∀ y ∈ S, y ≤ z) ∧ ∀ S', z ∈ S' → (∀ δ, δ + 1 ∈ S' → δ ∈ S') → S ⊆ S' := by
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    by_cases h : ∃ δ, z = δ + 1
    · obtain ⟨δ, rfl⟩ := h
      have l : δ < δ + 1 := lt_add_of_pos_right _ one_pos
      obtain ⟨S, h1, h2, h3, h4, h5⟩ := ih δ l
      refine ⟨insert (δ+1) S, h1.insert _, .inl rfl, ?_, ?_, fun S' a b => Set.insert_subset a (h5 S' (b δ a) b)⟩
      · rintro η (e | e)
        · rw [sinj e]; exact .inr h2
        · exact .inr (h3 η e)
      · rintro y (rfl | hy)
        exacts [le_rfl, (h4 y hy).trans l.le]
    · refine ⟨{z}, Set.finite_singleton z, rfl, fun δ e => absurd ⟨δ, Eq.symm e⟩ h, fun y hy => le_of_eq hy, fun S' a _ => Set.singleton_subset_iff.mpr a⟩

open Classical in
theorem copyS_of {S : Set Ordinal.{u}} (h : S.Finite) (c : ∀ δ, δ + 1 ∈ S → δ ∈ S) : ∃ m x, CopyS m x ∧ rng m.length x = S := by
  obtain ⟨n, x, hx, rfl⟩ := exists_enum h
  have len : ((List.range n).map fun i => decide (Mk (x i))).length = n := by simp
  refine ⟨(List.range n).map fun i => decide (Mk (x i)), x, ⟨fun i j l hj => hx l (len ▸ hj), fun i hi => ?_, fun i hi δ e => ?_⟩, by rw [len]⟩
  · have hi : i < n := len ▸ hi
    simp [mk, hi]
  · rw [len] at hi ⊢; exact c δ ⟨i, hi, e⟩

theorem hullS (F : Set Ordinal.{u}) (hF : F.Finite) : ∃ m x, CopyS m x ∧ F ⊆ rng m.length x ∧ (∀ i < m.length, ∃ y ∈ F, x i ≤ y) ∧ ∀ m' x', CopyS m' x' → F ⊆ rng m'.length x' → rng m.length x ⊆ rng m'.length x' := by
  choose H h1 h2 h3 h4 h5 using below_suc.{u}
  obtain ⟨m, x, hx, e⟩ := copyS_of (hF.biUnion fun z _ => h1 z) (S := ⋃ z ∈ F, H z) fun δ hδ => by
    obtain ⟨z, hz, k⟩ := Set.mem_iUnion₂.mp hδ
    exact Set.mem_iUnion₂.mpr ⟨z, hz, h3 z δ k⟩
  refine ⟨m, x, hx, fun z hz => e ▸ Set.mem_iUnion₂.mpr ⟨z, hz, h2 z⟩, fun i hi => ?_, fun m' x' h' F' => ?_⟩
  · obtain ⟨z, hz, k⟩ := Set.mem_iUnion₂.mp (e ▸ ⟨i, hi, rfl⟩ : x i ∈ ⋃ z ∈ F, H z)
    exact ⟨z, hz, h4 z _ k⟩
  · rw [e]
    refine Set.iUnion₂_subset fun z hz => h5 z _ (F' hz) ?_
    rintro δ ⟨i, hi, e⟩
    exact h'.2.2 i hi δ e

/-! ### Names -/

/-- The marks of the block of the points ω·a + b with a ≤ A, b ≤ N. -/
def blk (N k : ℕ) : List Bool := (List.range k).map fun i => decide (i = 0 ∨ i % (N+1) ≠ 0)

theorem blk_vl (N k : ℕ) : ∀ i < k, vl (blk N k) i = (i / (N+1), i % (N+1)) := by
  have mv (i : ℕ) (hi : i < k) : mk (blk N k) i = decide (i = 0 ∨ i % (N+1) ≠ 0) := by simp [mk, blk, hi]
  intro i
  induction i with
  | zero => intro hi; rw [vl, mv 0 hi]; simp
  | succ i ih =>
    intro hi
    rw [vl, mv _ hi, ih (by omega)]
    have e := Nat.div_add_mod i (N+1)
    have l := Nat.mod_lt i (Nat.succ_pos N)
    set q := i / (N+1)
    set r := i % (N+1)
    by_cases c : r + 1 < N + 1
    · have e1 : i + 1 = (N+1) * q + (r+1) := by omega
      have a : (i+1) % (N+1) = r + 1 := by rw [e1, Nat.mul_add_mod, Nat.mod_eq_of_lt c]
      have b : (i+1) / (N+1) = q := by rw [e1, Nat.mul_add_div (Nat.succ_pos N), Nat.div_eq_of_lt c, Nat.add_zero]
      rw [a, b]; simp
    · have e1 : i + 1 = (N+1) * (q+1) := by rw [Nat.mul_add]; omega
      have a : (i+1) % (N+1) = 0 := by rw [e1, Nat.mul_mod_right]
      have b : (i+1) / (N+1) = q + 1 := by rw [e1, Nat.mul_div_cancel_left _ (Nat.succ_pos N)]
      rw [a, b]; simp

theorem jointS (F : Set Ordinal.{u}) (hF : F.Finite) (h : F ⊆ Iio (ω * ω)) : ∃ m : List Bool, F ⊆ rng m.length fun i => ov (vl m i) := by
  choose! p hp using fun z (hz : z ∈ F) => ov_surj (h hz)
  obtain ⟨A, hA⟩ := (hF.image fun z => (p z).1).bddAbove
  obtain ⟨N, hN⟩ := (hF.image fun z => (p z).2).bddAbove
  refine ⟨blk N ((N+1) * (A+1)), fun z hz => ?_⟩
  have a : (p z).1 ≤ A := hA ⟨z, hz, rfl⟩
  have b : (p z).2 ≤ N := hN ⟨z, hz, rfl⟩
  have len : (blk N ((N+1) * (A+1))).length = (N+1) * (A+1) := by simp [blk]
  have l : (N+1) * (p z).1 + (p z).2 < (N+1) * (A+1) := by
    have := Nat.mul_le_mul_left (N+1) a
    rw [Nat.mul_add (N+1) A 1]; omega
  refine ⟨(N+1) * (p z).1 + (p z).2, l.trans_eq len.symm, ?_⟩
  beta_reduce
  rw [blk_vl _ _ _ l, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), Nat.mul_add_div (Nat.succ_pos N), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  exact hp z hz

/-! ### Embeddings -/

/-- The embeddings: increasing, 0 to 0, successors to successors, limits to limits. -/
def EmbS (A : Set Ordinal.{u}) (g : Ordinal.{u} → Ordinal.{u}) : Prop := StrictMonoOn g A ∧ (0 ∈ A → g 0 = 0) ∧ (∀ ε : Ordinal.{u}, ε + 1 ∈ A → g (ε + 1) = g ε + 1) ∧ ∀ ε ∈ A, Mk (g ε) → Mk ε

theorem embS_iff {A : Set Ordinal.{u}} {g : Ordinal.{u} → Ordinal.{u}} (hA : IsLowerSet A) :
    EmbS A g ↔ ∀ m c, CopyS m c → (∀ i < m.length, c i ∈ A) → CopyS m (g ∘ c) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ m c ⟨a1, a2, a3⟩ b
    refine ⟨fun i j l hj => h1 (b i (l.trans hj)) (b j hj) (a1 i j l hj), fun i hi => (a2 i hi).trans ⟨?_, h4 _ (b i hi)⟩, fun i hi δ e => ?_⟩
    · rintro (e | ⟨δ, e⟩)
      · exact .inl (by rw [Function.comp, e]; exact h2 (e ▸ b i hi))
      · exact .inr ⟨g δ, by rw [Function.comp, e]; exact h3 δ (e ▸ b i hi)⟩
    · have e : g (c i) = δ + 1 := e
      rcases h4 _ (b i hi) (.inr ⟨δ, e⟩) with q | ⟨η, q⟩
      · rw [q, h2 (q ▸ b i hi)] at e
        exact absurd e (lt_of_lt_of_le one_pos (le_add_self : (1 : Ordinal.{u}) ≤ δ + 1)).ne
      · obtain ⟨j, hj, k⟩ := a3 i hi η q
        rw [q, h3 η (q ▸ b i hi)] at e
        exact ⟨j, hj, by rw [Function.comp, k]; exact sinj e⟩
  · intro H
    have cover (F : Set Ordinal.{u}) (hF : F.Finite) (FA : F ⊆ A) : ∃ m c, CopyS m c ∧ CopyS m (g ∘ c) ∧ F ⊆ rng m.length c := by
      obtain ⟨m, c, hc, sub, bd, -⟩ := hullS F hF
      exact ⟨m, c, hc, H m c hc fun i hi => by obtain ⟨y, hy, l⟩ := bd i hi; exact hA l (FA hy), sub⟩
    refine ⟨fun a ha b hb l => ?_, fun z => ?_, fun ε hε => ?_, fun ε hε k => ?_⟩
    · obtain ⟨m, c, hc, hc', sub⟩ := cover {a, b} (Set.toFinite _) (by rintro z (rfl | rfl) <;> assumption)
      obtain ⟨i, hi, rfl⟩ := sub (Or.inl rfl)
      obtain ⟨j, hj, rfl⟩ := sub (Or.inr rfl)
      refine hc'.1 i j ?_ hj
      by_contra q
      rcases (not_lt.mp q).eq_or_lt with rfl | q
      exacts [lt_irrefl _ l, lt_asymm l (hc.1 _ _ q hi)]
    · obtain ⟨m, c, hc, hc', sub⟩ := cover {0} (Set.finite_singleton _) (Set.singleton_subset_iff.mpr z)
      obtain ⟨i, hi, e⟩ := sub rfl
      obtain rfl : i = 0 := by
        by_contra q
        have := hc.1 0 i (by omega) hi
        rw [e] at this; exact absurd this (not_lt.mpr zero_le)
      have := cs_zero hc' hi ((hc.2.1 0 hi).mpr (.inl e))
      rwa [Function.comp, e] at this
    · obtain ⟨m, c, hc, hc', sub⟩ := cover {ε + 1} (Set.finite_singleton _) (Set.singleton_subset_iff.mpr hε)
      obtain ⟨i, hi, e⟩ := sub rfl
      have k := (hc.2.1 i hi).mpr (.inr ⟨ε, e⟩)
      rcases i with _ | i
      · have := cs_zero hc hi k
        rw [e] at this; exact absurd this.symm (lt_of_lt_of_le one_pos (le_add_self : (1 : Ordinal.{u}) ≤ ε + 1)).ne
      · have a := cs_succ hc hi k
        have b := cs_succ hc' hi k
        rw [e] at a
        rwa [Function.comp, Function.comp, e, ← sinj a] at b
    · obtain ⟨m, c, hc, hc', sub⟩ := cover {ε} (Set.finite_singleton _) (Set.singleton_subset_iff.mpr hε)
      obtain ⟨i, hi, rfl⟩ := sub rfl
      exact (hc.2.1 i hi).mp ((hc'.2.1 i hi).mpr k)

open Classical in
/-- The limits of a copy, filled up. -/
noncomputable def xs (m : List Bool) (c : ℕ → Ordinal.{u}) : ℕ → Ordinal.{u}
  | 0 => 0
  | a+1 => if q : ∃ i < m.length, vl m i = (a+1, 0) then c q.choose else xs m c a + ω

theorem vl_inj {m : List Bool} {i j : ℕ} (h : vl m i = vl m j) : i = j := (vl_mono.{0} m).injective (congrArg ov h)

theorem xs_eq {m : List Bool} {c : ℕ → Ordinal.{u}} (h : CopyS m c) : ∀ i < m.length, c i = xs m c (vl m i).1 + (vl m i).2 := by
  have lim {i a : ℕ} (hi : i < m.length) (e : vl m i = (a+1, 0)) : c i = xs m c (a+1) + ((0 : ℕ) : Ordinal.{u}) := by
    have q : ∃ i < m.length, vl m i = (a+1, 0) := ⟨i, hi, e⟩
    rw [xs, dif_pos q, Nat.cast_zero, add_zero, vl_inj (q.choose_spec.2.trans e.symm)]
  intro i
  induction i with
  | zero =>
    intro hi
    by_cases k : mk m 0 = true
    · rw [vl, if_pos k, cs_zero h hi k]; simp [xs]
    · have e : vl m 0 = (0+1, 0) := by rw [vl, if_neg k]
      rw [e]; exact lim hi e
  | succ i ih =>
    intro hi
    by_cases k : mk m (i+1) = true
    · rw [vl, if_pos k, cs_succ h hi k, ih (by omega), Nat.cast_add, Nat.cast_one, add_assoc]
    · have e : vl m (i+1) = ((vl m i).1 + 1, 0) := by rw [vl, if_neg k]
      rw [e]; exact lim hi e

theorem xs_step {m : List Bool} {c : ℕ → Ordinal.{u}} (h : CopyS m c) (a : ℕ) : xs m c a + ω ≤ xs m c (a+1) ∧ ¬ Mk (xs m c (a+1)) := by
  by_cases q : ∃ i < m.length, vl m i = (a+1, 0)
  · obtain ⟨i, hi, e⟩ := q
    have ei := xs_eq h i hi
    rw [e, Nat.cast_zero, add_zero] at ei
    have um : ¬ mk m i = true := fun k => ov_lim.{u} a (e ▸ (vl_mk m i).mp k)
    rw [← ei]
    refine ⟨?_, (h.2.1 i hi).not.mp um⟩
    rcases i with _ | i
    · rw [vl, if_neg um] at e
      obtain rfl : a = 0 := by simpa using (congrArg Prod.fst e).symm
      rw [xs, zero_add]; exact cs_lim0 h hi um
    · rw [vl, if_neg um] at e
      have e : (vl m i).1 = a := by simpa using congrArg Prod.fst e
      have l := cs_lim h hi um
      rw [xs_eq h i (by omega), e, add_assoc, Ordinal.natCast_add_omega0] at l; exact l
  · rw [xs, dif_neg q]; exact ⟨le_rfl, lim_add _⟩

theorem embedS {m : List Bool} {c : ℕ → Ordinal.{u}} (h : CopyS m c) : ∃ g, EmbS (Iio (ω * ω)) g ∧ ∀ i < m.length, g (ov (vl m i)) = c i := by
  classical
  let ψ : ℕ × ℕ → Ordinal.{u} := fun p => xs m c p.1 + p.2
  have R : Right nlp ψ fun _ => True := right_nlp fun a => (xs_step h a).1
  let g : Ordinal.{u} → Ordinal.{u} := fun z => if q : ∃ p, ov p = z then ψ q.choose else 0
  have gv (p : ℕ × ℕ) : g (ov p) = ψ p := by
    have q : ∃ p', ov.{u} p' = ov p := ⟨p, rfl⟩
    change dite _ _ _ = _
    rw [dif_pos q, ov_inj q.choose_spec]
  refine ⟨g, ⟨fun a ha b hb l => ?_, fun _ => ?_, fun ε hε => ?_, fun ε hε k => ?_⟩, fun i hi => (gv _).trans (xs_eq h i hi).symm⟩
  · obtain ⟨p, rfl⟩ := ov_surj ha; obtain ⟨q, rfl⟩ := ov_surj hb
    rw [gv, gv]; exact (R _ _ trivial trivial).mp ((right_ov _ _ trivial trivial).mpr l)
  · rw [← ov_zero, gv]; simp [ψ, xs, ov]
  · obtain ⟨⟨a, b⟩, rfl⟩ := ov_surj (lt_of_le_of_lt le_self_add hε)
    rw [← ov_succ, gv, gv]; simp [ψ, add_assoc]
  · obtain ⟨⟨a, b⟩, rfl⟩ := ov_surj hε
    rw [gv] at k
    rcases b with _ | b
    · rcases a with _ | a
      · exact .inl ov_zero
      · exact absurd (by simpa [ψ] using k) (xs_step h a).2
    · exact .inr ⟨_, ov_succ _ _⟩

/-! ### The calculus -/

theorem mk_primrec {A : Type*} [Primcodable A] {m : A → List Bool} {i : A → ℕ} (hm : Primrec m) (hi : Primrec i) : PrimrecPred fun a => mk (m a) (i a) = true :=
  Primrec.eq.comp ((Primrec.list_getD false).comp hm hi) (Primrec.const true)

theorem vl_primrec : Primrec₂ vl := by
  have f : Primrec fun m : List Bool => if mk m 0 = true then ((0, 0) : ℕ × ℕ) else (1, 0) := Primrec.ite (mk_primrec Primrec.id (Primrec.const 0)) (Primrec.const _) (Primrec.const _)
  have g : Primrec₂ fun (m : List Bool) (p : ℕ × ℕ × ℕ) => if mk m (p.1+1) = true then (p.2.1, p.2.2 + 1) else (p.2.1 + 1, 0) := by
    have a : Primrec fun x : List Bool × ℕ × ℕ × ℕ => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have b : Primrec fun x : List Bool × ℕ × ℕ × ℕ => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    exact Primrec.ite (mk_primrec Primrec.fst (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))) (Primrec.pair a (Primrec.succ.comp b)) (Primrec.pair (Primrec.succ.comp a) (Primrec.const 0))
  refine (Primrec.nat_rec f g).of_eq fun m i => ?_
  induction i with
  | zero => rfl
  | succ i ih => simp only [vl]; rw [← ih]

/-- **Order with marks for successors and limits**, ceiling ω·ω. -/
noncomputable def suc : Cal.{u} (ω * ω) where
  Pat := List Bool
  size := List.length
  size_prim := Primrec.list_length
  few n := List.finite_length_eq Bool n
  Copy := CopyS
  congr {m c c'} h e := by
    refine ⟨fun i j l hj => by rw [← e i (l.trans hj), ← e j hj]; exact h.1 i j l hj, fun i hi => by rw [← e i hi]; exact h.2.1 i hi, fun i hi δ q => ?_⟩
    obtain ⟨j, hj, k⟩ := h.2.2 i hi δ ((e i hi).trans q)
    exact ⟨j, hj, (e j hj).symm.trans k⟩
  mono h _ _ l hj := h.1 _ _ l hj
  low m i := ov (vl m i)
  low_copy := lowS_copy
  low_le h := lowS_le h
  low_lt _ _ _ := ov_lt _
  lt p q := nlp (vl p.1 p.2) (vl q.1 q.2)
  lt_prim := Primrec₂.mk (nlp_primrec.comp (vl_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)) (vl_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
  lt_iff _ _ _ _ := right_ov _ _ trivial trivial
  hull := hullS
  joint := jointS
  Emb := EmbS
  emb_iff hA := embS_iff hA
  embed h := embedS h
  uniq {m m'} l h := by
    refine List.ext_getElem l fun i h1 h2 => ?_
    have a := (vl_mk.{u} m i).trans (Iff.trans (by rw [h i h1]) (vl_mk.{u} m' i).symm)
    rw [mk, mk, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at a
    exact Bool.eq_iff_iff.mpr a

theorem suc_closed (S : Set Ordinal.{u}) : suc.Closed S ↔ S.Finite ∧ ∀ δ, δ + 1 ∈ S → δ ∈ S := by
  constructor
  · rintro ⟨m, x, h, rfl⟩
    refine ⟨rng_fin _ _, ?_⟩
    rintro δ ⟨i, hi, e⟩
    exact h.2.2 i hi δ e
  · rintro ⟨h, c⟩; exact copyS_of h c

end LogicUnity.CrossRepo.MainBenchElf
