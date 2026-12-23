import LogicUnity.CrossRepo.RoadCrossRootMainMeasMovDeg

/-!
# Copies along ω: a bound and programs

* `one_mover`: one mover on nine seeds that has copies along every infinite well-order and a least copy along none.
* `nat_occurs_iff`: which patterns occur along ω.
* `cut_copy`, `minimal_bound`: every copy lies above a copy with the i-th seed below 2^i. So the minimal copies are
  among finitely many known tuples.
* `minCopies`: a program that lists all minimal copies (`minCopies_iff`).
* `Occurs`, `OccursPow`: tests for occurrence along ω and along ω^r (`occurs_iff_copy`, `occursPow_iff`).
-/

namespace LogicUnity.CrossRepo.MainMeasMov
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart LogicUnity.CrossRepo.MainMeasCalc

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u w

variable {ι : Type w} {m : ℕ}

/-! ### One mover, no least copy -/

/-- 0 ↦ 3, 3 ↦ 5, 4 ↦ 7, 5 ↦ 8. -/
def one (_ : Unit) (i j : Fin 9) : Prop :=
  (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 5) ∨ (i = 4 ∧ j = 7) ∨ (i = 5 ∧ j = 8)

theorem nat_add_omega {α : Ordinal.{u}} (h : ω ≤ α) (n : ℕ) : (n : Ordinal.{u}) + α = α := by
  rw [← Ordinal.add_sub_cancel_of_le h, ← add_assoc, natCast_add_omega0]

/-- **One mover is enough to destroy least copies**, along every infinite well-order. -/
theorem one_mover {α : Ordinal.{u}} (h : ω ≤ α) :
    (∃ ρ : Fin 9 → Iio α, StrictMono ρ ∧ Ext one ρ) ∧
    ¬ ∃ ρ : Fin 9 → Iio α, (StrictMono ρ ∧ Ext one ρ) ∧
      ∀ ρ' : Fin 9 → Iio α, StrictMono ρ' → Ext one ρ' → ∀ i, ρ i ≤ ρ' i := by
  have fin (n : ℕ) : (n : Ordinal.{u}) < α := (natCast_lt_omega0 n).trans_le h
  have copy (s : Fin 9 → ℕ) (hs : StrictMono s)
      (H : ∀ i j, one () i j → ∀ i' j', one () i' j' → i ≤ i' → s j + (s i' - s i) ≤ s j') :
      StrictMono (fun i => (⟨s i, fin _⟩ : Iio α)) ∧ Ext one (fun i => (⟨s i, fin _⟩ : Iio α)) := by
    have st : StrictMono (fun i => (⟨s i, fin _⟩ : Iio α)) := fun i j l =>
      Subtype.coe_lt_coe.mp (Nat.cast_lt.mpr (hs l))
    refine ⟨st, (ext_iff st).mpr fun a i j g => ⟨?_, ?_, fun i' j' g' l => ?_⟩⟩
    · rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · exact (add_le_add_right (Ordinal.sub_le_self _ _) _).trans (nat_add_omega h _).le
    · dsimp only
      rw [← Ordinal.natCast_sub, ← Nat.cast_add]
      exact Nat.cast_le.mpr (H i j g i' j' g' l)
  have c1 := copy ![0, 1, 2, 3, 4, 6, 7, 8, 10] (by decide) (by unfold one; decide)
  have c2 := copy ![0, 1, 2, 3, 5, 6, 7, 8, 9] (by decide) (by unfold one; decide)
  refine ⟨⟨_, c1⟩, ?_⟩
  rintro ⟨ρ, ⟨hρ, E⟩, least⟩
  have a4 : (ρ 4 : Ordinal.{u}) ≤ (4 : ℕ) := least _ c1.1 c1.2 4
  have a8 : (ρ 8 : Ordinal.{u}) ≤ (9 : ℕ) := least _ c2.1 c2.2 8
  have ex (i : Fin 9) : ∃ k : ℕ, (ρ i : Ordinal.{u}) = k :=
    lt_omega0.mp ((le_trans (Subtype.coe_le_coe.mpr (hρ.monotone (Fin.le_last i))) a8).trans_lt
      (natCast_lt_omega0 9))
  choose k hk using ex
  rw [hk, Nat.cast_le] at a4 a8
  have st {i j : Fin 9} (l : i < j) : k i < k j := by
    have : (ρ i : Ordinal.{u}) < ρ j := hρ l
    rwa [hk, hk, Nat.cast_lt] at this
  have key {i j i' j' : Fin 9} (g : one () i j) (g' : one () i' j') (l : i ≤ i') : k j + (k i' - k i) ≤ k j' := by
    have := ((ext_iff hρ).mp E () i j g).2.2 i' j' g' l
    rwa [hk, hk, hk, hk, ← Ordinal.natCast_sub, ← Nat.cast_add, Nat.cast_le] at this
  have g1 := key (.inl ⟨rfl, rfl⟩) (.inr (.inl ⟨rfl, rfl⟩)) (by decide)
  have g2 := key (.inr (.inr (.inl ⟨rfl, rfl⟩))) (.inr (.inr (.inr ⟨rfl, rfl⟩))) (by decide)
  have := st (show (0 : Fin 9) < 1 by decide)
  have := st (show (1 : Fin 9) < 2 by decide)
  have := st (show (2 : Fin 9) < 3 by decide)
  have := st (show (3 : Fin 9) < 4 by decide)
  have := st (show (4 : Fin 9) < 5 by decide)
  have := st (show (5 : Fin 9) < 6 by decide)
  have := st (show (6 : Fin 9) < 7 by decide)
  omega

/-! ### Copies along ω -/

/-- `Ext` along ω: no seed moves down and no gap shrinks. -/
theorem ext_nat {G : ι → Fin m → Fin m → Prop} {ρ : Fin m → ℕ} :
    Ext G ρ ↔ ∀ a i j, G a i j → ∀ i' j', G a i' j' → Fit (ρ i, ρ j) (ρ i', ρ j') := by
  classical
  refine forall_congr' fun a => ?_
  let S : Finset (ℕ × ℕ) := (Finset.univ.filter fun p : Fin m × Fin m => G a p.1 p.2).image fun p => (ρ p.1, ρ p.2)
  have mem (q : ℕ × ℕ) : q ∈ S.toList ↔ ∃ i j, G a i j ∧ (ρ i, ρ j) = q := by simp [S]
  have := nat_iff S.toList
  constructor
  · rintro ⟨σ, hσ, H⟩ i j g i' j' g'
    refine this.mp ⟨σ, hσ, fun p hp => ?_⟩ _ ((mem _).mpr ⟨i, j, g, rfl⟩) _ ((mem _).mpr ⟨i', j', g', rfl⟩)
    obtain ⟨i, j, g, rfl⟩ := (mem p).mp hp
    exact H i j g
  · intro H
    obtain ⟨σ, hσ, K⟩ := this.mpr fun p hp q hq => by
      obtain ⟨i, j, g, rfl⟩ := (mem p).mp hp
      obtain ⟨i', j', g', rfl⟩ := (mem q).mp hq
      exact H i j g i' j' g'
    exact ⟨σ, hσ, fun i j g => K _ ((mem _).mpr ⟨i, j, g, rfl⟩)⟩

/-- **Which patterns occur along ω**: no mover moves a seed down, changes the order of seeds, or fixes a seed
and moves an earlier one. The indices 2^i − 1 then give a copy. -/
theorem nat_occurs_iff {G : ι → Fin m → Fin m → Prop} : (∃ ρ : Fin m → ℕ, StrictMono ρ ∧ Ext G ρ) ↔
    Good G ∧ ∀ a i j i', G a i j → G a i' i' → i < i' → i = j := by
  constructor
  · rintro ⟨ρ, hρ, E⟩
    have g := E.good hρ
    refine ⟨g, fun a i j i' h h' l => ?_⟩
    by_contra ne
    have l1 := hρ (lt_of_le_of_ne (g a i j h).1 ne)
    have l2 := hρ l
    have := (ext_nat.mp E a i j h i' i' h').2 l2.le
    simp only at this
    omega
  · rintro ⟨g, H⟩
    have pw {i j : ℕ} (l : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) l
    have pos (i : ℕ) : 0 < 2 ^ i := Nat.two_pow_pos i
    have st : StrictMono fun i : Fin m => 2 ^ (i : ℕ) - 1 := fun i j l => by
      have := Nat.pow_lt_pow_right (a := 2) (by omega) (show (i : ℕ) < j from l)
      have := pos i
      dsimp only
      omega
    refine ⟨_, st, ext_nat.mpr fun a i j h i' j' h' => ⟨st.monotone (g a i j h).1, fun l => ?_⟩⟩
    have l : i ≤ i' := st.le_iff_le.mp l
    have p1 := pos i; have p2 := pos i'; have p3 := pos j; have p4 := pos j'
    have ij' := pw (show (i' : ℕ) ≤ j' from (g a i' j' h').1)
    have q := pw (show (i : ℕ) ≤ i' from l)
    dsimp only
    rcases l.lt_or_eq with lt | rfl
    · have jj := ((g a i j h).2 i' j' h').mp lt
      by_cases e : i = j
      · subst e; omega
      · have ne : i' ≠ j' := by rintro rfl; exact e (H a i j i' h h' lt)
        have lt : (i' : ℕ) < j' := show i' < j' from lt_of_le_of_ne (g a i' j' h').1 ne
        have jj : (j : ℕ) < j' := jj
        have q1 := pw (show (i' : ℕ) ≤ j' - 1 by omega)
        have q2 := pw (show (j : ℕ) ≤ j' - 1 by omega)
        have q3 : 2 ^ (j' : ℕ) = 2 ^ ((j' : ℕ) - 1) * 2 := by rw [← pow_succ]; congr 1; omega
        omega
    · have : j ≤ j' := not_lt.mp fun c => lt_irrefl i (((g a i j' h').2 i j h).mpr c)
      have := pw (show (j : ℕ) ≤ j' from this)
      omega

/-- Along ω as an ordinal and along ℕ the same patterns occur. -/
theorem along_nat {G : ι → Fin m → Fin m → Prop} :
    (∃ ρ : Fin m → ℕ, StrictMono ρ ∧ Ext G ρ) ↔ Along (W.{u} 1) G := nat_occurs_iff.trans omega_iff.symm

/-! ### Cutting the gaps -/

/-- The gap after seed i is cut at 2^i. -/
def cut (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => cut a i + min (a (i+1) - a i) (2 ^ i)

theorem cut_bound (a : ℕ → ℕ) : ∀ i, cut a i + 1 ≤ 2 ^ i
  | 0 => le_rfl
  | i+1 => by
    have := cut_bound a i
    rw [cut, pow_succ]
    omega

theorem cut_mono (a : ℕ → ℕ) : Monotone (cut a) := monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

/-- A cut distance is at most the distance. -/
theorem cut_sub (a : ℕ → ℕ) {p : ℕ} : ∀ {q : ℕ}, p ≤ q → (∀ t < q, a t ≤ a (t+1)) →
    cut a q + a p ≤ cut a p + a q := by
  intro q h
  induction q, h using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ q h ih =>
    intro H
    have := ih fun t l => H t (l.trans (Nat.lt_succ_self q))
    have := H q (Nat.lt_succ_self q)
    rw [cut]
    omega

/-- Without a cut the distance is the same. -/
theorem cut_eq (a : ℕ → ℕ) {p : ℕ} : ∀ {q : ℕ}, p ≤ q → (∀ t < q, a t ≤ a (t+1)) →
    (∀ t < q, p ≤ t → a (t+1) - a t ≤ 2 ^ t) → cut a q + a p = cut a p + a q := by
  intro q h
  induction q, h using Nat.le_induction with
  | base => intro _ _; rfl
  | succ q h ih =>
    intro H K
    have := ih (fun t l => H t (l.trans (Nat.lt_succ_self q))) fun t l => K t (l.trans (Nat.lt_succ_self q))
    have := H q (Nat.lt_succ_self q)
    have := K q (Nat.lt_succ_self q) h
    rw [cut, min_eq_left this]
    omega

/-- Cutting keeps the condition for a mover. -/
theorem cut_fit (a : ℕ → ℕ) {i j i' j' : ℕ} (H : ∀ t < j', a t ≤ a (t+1)) (h1 : i ≤ i') (h2 : j ≤ j')
    (h3 : i' ≤ j') (h : a j + (a i' - a i) ≤ a j') : cut a j + (cut a i' - cut a i) ≤ cut a j' := by
  have mono : ∀ {p q : ℕ}, p ≤ q → q ≤ j' → a p ≤ a q := by
    intro p q l
    induction q, l using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ q l ih => intro hq; exact (ih (by omega)).trans (H q (by omega))
  by_cases big : ∃ s < j', j ≤ s ∧ i' ≤ s ∧ 2 ^ s < a (s+1) - a s
  · -- a gap that was cut is larger than everything before it
    obtain ⟨s, s1, s2, s3, s4⟩ := big
    have e : cut a (s+1) = cut a s + 2 ^ s := by rw [cut, min_eq_right s4.le]
    have b1 := cut_bound a i'
    have b2 := Nat.pow_le_pow_right (n := 2) (by omega) s3
    have b3 := cut_mono a s2
    have b4 := cut_mono a (show s + 1 ≤ j' from s1)
    omega
  · have big (t : ℕ) (t1 : t < j') (t2 : j ≤ t) (t3 : i' ≤ t) : a (t+1) - a t ≤ 2 ^ t :=
      not_lt.mp fun c => big ⟨t, t1, t2, t3, c⟩
    have m1 := mono h1 h3
    have m2 := cut_mono a h1
    rcases le_total j i' with c | c
    · -- cancel the common part from j to i'
      have e := cut_eq a h3 H fun t t1 t2 => big t t1 (c.trans t2) t2
      rcases le_total i j with d | d
      · have := cut_sub a d fun t l => H t (by omega)
        have := mono d h2
        have := mono c h3
        omega
      · have := cut_mono a h3
        have := cut_mono a d
        omega
    · have e := cut_eq a h2 H fun t t1 t2 => big t t1 t2 (c.trans t2)
      have := cut_sub a h1 fun t l => H t (by omega)
      omega

/-- **Every copy lies above a copy with the i-th seed below 2^i.** -/
theorem cut_copy {G : ι → Fin m → Fin m → Prop} {ρ : Fin m → ℕ} (hρ : StrictMono ρ) (E : Ext G ρ) :
    ∃ ρ' ≤ ρ, (∀ i : Fin m, ρ' i < 2 ^ (i : ℕ)) ∧ StrictMono ρ' ∧ Ext G ρ' := by
  let a (i : ℕ) : ℕ := if h : i < m then ρ ⟨i, h⟩ else 0
  have ha (i : Fin m) : a i = ρ i := by simp only [a, dif_pos i.2]
  have H (t : ℕ) (h : t + 1 < m) : a t < a (t+1) := by
    rw [ha ⟨t, by omega⟩, ha ⟨t+1, h⟩]; exact hρ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self t))
  have g := E.good hρ
  have st : StrictMono fun i : Fin m => cut a i := by
    intro i j l
    have l : (i : ℕ) < j := l
    refine lt_of_lt_of_le ?_ (cut_mono a (show (i : ℕ) + 1 ≤ j from l))
    have := H i (by omega)
    have := Nat.two_pow_pos i
    change cut a i < cut a i + min (a (i+1) - a i) (2 ^ (i : ℕ))
    omega
  refine ⟨fun i => cut a i, fun i => ?_, fun i => cut_bound a i, st, ext_nat.mpr fun c i j h i' j' h' =>
    ⟨cut_mono a (g c i j h).1, fun l => ?_⟩⟩
  · have := cut_sub a (Nat.zero_le (i : ℕ)) fun t l => (H t (by omega)).le
    rw [ha, show cut a 0 = 0 from rfl] at this
    dsimp only
    omega
  · have l : i ≤ i' := st.le_iff_le.mp l
    have k := (ext_nat.mp E c i j h i' j' h').2 (hρ.monotone l)
    have jj : j ≤ j' := not_lt.mp fun d => absurd (((g c i' j' h').2 i j h).mpr d) (not_lt.mpr l)
    simp only [← ha] at k
    exact cut_fit a (fun t l => (H t (by omega)).le) l jj (g c i' j' h').1 k

/-- **The minimal copies are bounded**: their i-th seed lies below 2^i, whatever the movers are. -/
theorem minimal_bound {G : ι → Fin m → Fin m → Prop} {ρ : Fin m → ℕ}
    (h : Minimal (fun ρ : Fin m → ℕ => StrictMono ρ ∧ Ext G ρ) ρ) (i : Fin m) : ρ i < 2 ^ (i : ℕ) := by
  obtain ⟨ρ', le, b, c⟩ := cut_copy h.prop.1 h.prop.2
  exact (h.le_of_le c le i).trans_lt (b i)

/-! ### Programs -/

/-- A pattern as data: the number of seeds, and for each mover the list of its pairs. Pairs that mention a
seed that does not exist are ignored. -/
abbrev Data := ℕ × List (List (ℕ × ℕ))

/-- The movers of the data. -/
def rel (D : Data) (l : {l // l ∈ D.2}) (i j : Fin D.1) : Prop := (i.val, j.val) ∈ l.1

/-- The condition of `Good` and `nat_occurs_iff` for two pairs. -/
def GoodPair (m : ℕ) (p q : ℕ × ℕ) : Prop :=
  p.1 < m → p.2 < m → q.1 < m → q.2 < m → p.1 ≤ p.2 ∧ (p.1 < q.1 → p.2 < q.2) ∧ (p.2 < q.2 → p.1 < q.1)

/-- The condition of a copy v for two pairs. -/
def CopyPair (m : ℕ) (v : List ℕ) (p q : ℕ × ℕ) : Prop :=
  p.1 < m → p.2 < m → q.1 < m → q.2 < m → Fit (v.getD p.1 0, v.getD p.2 0) (v.getD q.1 0, v.getD q.2 0)

/-- A test for two pairs, for all pairs of each mover. -/
def All (D : Data) (T : ℕ × ℕ → ℕ × ℕ → Prop) : Prop := ∀ l ∈ D.2, ∀ p ∈ l, ∀ q ∈ l, T p q

/-- The program for occurrence along ω. -/
def Occurs (D : Data) : Prop := All D fun p q => GoodPair D.1 p q ∧
  (p.1 < D.1 → p.2 < D.1 → q.1 < D.1 → q.2 < D.1 → p.1 < q.1 → q.1 = q.2 → p.1 = p.2)

/-- All lists of length m with entries below B. -/
def box (B : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | m+1 => (box B m).flatMap fun v => (List.range B).map fun x => v ++ [x]

theorem mem_box {B : ℕ} : ∀ {m : ℕ} {v : List ℕ}, v ∈ box B m ↔ v.length = m ∧ ∀ x ∈ v, x < B
  | 0, v => by
    simp only [box, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h, by simp [h]⟩, fun h => h.1⟩
  | m+1, v => by
    simp only [box, List.mem_flatMap, List.mem_map, List.mem_range, mem_box]
    constructor
    · rintro ⟨w, ⟨rfl, h⟩, x, hx, rfl⟩
      refine ⟨by simp, fun y hy => ?_⟩
      rcases List.mem_append.mp hy with hy | hy
      · exact h y hy
      · rwa [List.mem_singleton.mp hy]
    · rintro ⟨hl, h⟩
      have ne : v ≠ [] := by rintro rfl; simp at hl
      refine ⟨v.dropLast, ⟨by simp [hl], fun x hx => h x (List.mem_of_mem_dropLast hx)⟩, v.getLast ne,
        h _ (List.getLast_mem ne), List.dropLast_append_getLast ne⟩

/-- v is a copy. -/
def IsCopy (D : Data) (v : List ℕ) : Prop :=
  (∀ i < D.1, i = 0 ∨ v.getD (i-1) 0 < v.getD i 0) ∧ All D (CopyPair D.1 v)

/-- v is below w. -/
def Below (m : ℕ) (v w : List ℕ) : Prop := ∀ i < m, v.getD i 0 ≤ w.getD i 0

/-- The program for occurrence along ω^r. -/
def OccursPow (r : ℕ) (D : Data) : Prop := (All D fun p q => GoodPair D.1 p q) ∧
  ∃ e ∈ box r (D.1 - 1), All D fun p q => p.1 < D.1 → p.2 < D.1 → q.1 < D.1 → q.2 < D.1 → p.1 < q.1 →
    p.1 < p.2 → FitAt (fun i => e.getD i 0) p.1 p.2 q.1 q.2

section Dec
variable (D : Data) (v w : List ℕ) (m r : ℕ) (p q : ℕ × ℕ)
instance : Decidable (Fit p q) := by unfold Fit; infer_instance
instance : Decidable (GoodPair m p q) := by unfold GoodPair; infer_instance
instance : Decidable (CopyPair m v p q) := by unfold CopyPair; infer_instance
instance (T : ℕ × ℕ → ℕ × ℕ → Prop) [∀ p q, Decidable (T p q)] : Decidable (All D T) := by
  unfold All; infer_instance
instance : Decidable (Occurs D) := by unfold Occurs; infer_instance
instance : Decidable (IsCopy D v) := by unfold IsCopy; infer_instance
instance : Decidable (Below m v w) := by unfold Below; infer_instance
instance (e : ℕ → ℕ) (i j i' j' : ℕ) : Decidable (FitAt e i j i' j') := by unfold FitAt; infer_instance
instance : Decidable (OccursPow r D) := by unfold OccursPow; infer_instance
end Dec

/-- If w is a copy below v, then w is v. -/
def Stays (D : Data) (v w : List ℕ) : Prop := IsCopy D w → Below D.1 w v → Below D.1 v w

instance (D : Data) (v w : List ℕ) : Decidable (Stays D v w) := by unfold Stays; infer_instance

/-- v is a copy, and minimal among those in the box. -/
def IsLow (v : List ℕ) (D : Data) : Prop := IsCopy D v ∧ ∀ w ∈ box (2 ^ D.1) D.1, Stays D v w

instance (v : List ℕ) (D : Data) : Decidable (IsLow v D) :=
  @instDecidableAnd _ _ inferInstance inferInstance

/-- **The list of all minimal copies along ω.** -/
def minCopies (D : Data) : List (List ℕ) := (box (2 ^ D.1) D.1).filter fun v => decide (IsLow v D)

theorem all_iff {D : Data} {T : ℕ × ℕ → ℕ × ℕ → Prop} (H : ∀ p q, (p.1 < D.1 → p.2 < D.1 → q.1 < D.1 →
    q.2 < D.1 → T p q) → T p q) : All D T ↔
      ∀ a i j i' j', rel D a i j → rel D a i' j' → T (i.val, j.val) (i'.val, j'.val) :=
  ⟨fun h a _ _ _ _ g g' => h a.1 a.2 _ g _ g',
    fun h l hl p hp q hq => H p q fun p1 p2 q1 q2 => h ⟨l, hl⟩ ⟨_, p1⟩ ⟨_, p2⟩ ⟨_, q1⟩ ⟨_, q2⟩ hp hq⟩

theorem good_iff (D : Data) : (All D fun p q => GoodPair D.1 p q) ↔ Good (rel D) := by
  rw [all_iff (T := fun p q => GoodPair D.1 p q) fun p q h p1 p2 q1 q2 => h p1 p2 q1 q2 p1 p2 q1 q2]
  constructor
  · intro H a i j g
    refine ⟨(H a i j i j g g i.2 j.2 i.2 j.2).1, fun i' j' g' => ?_⟩
    have := H a i j i' j' g g' i.2 j.2 i'.2 j'.2
    exact ⟨this.2.1, this.2.2⟩
  · intro H a i j i' j' g g' _ _ _ _
    exact ⟨(H a i j g).1, ((H a i j g).2 i' j' g').mp, ((H a i j g).2 i' j' g').mpr⟩

/-- **`Occurs` is right.** -/
theorem occurs_iff_copy (D : Data) : Occurs D ↔ ∃ ρ : Fin D.1 → ℕ, StrictMono ρ ∧ Ext (rel D) ρ := by
  rw [nat_occurs_iff, ← good_iff]
  constructor
  · intro H
    refine ⟨fun l hl p hp q hq => (H l hl p hp q hq).1, fun a i j i' g g' l => ?_⟩
    exact Fin.ext ((H a.1 a.2 _ g _ g').2 i.2 j.2 i'.2 i'.2 l rfl)
  · rintro ⟨H, K⟩ l hl p hp q hq
    refine ⟨H l hl p hp q hq, fun p1 p2 q1 q2 lt e => ?_⟩
    have hq' : (q.1, q.1) ∈ l := by
      have : q = (q.1, q.1) := Prod.ext rfl e.symm
      rw [← this]; exact hq
    exact congrArg Fin.val (K ⟨l, hl⟩ ⟨_, p1⟩ ⟨_, p2⟩ ⟨_, q1⟩ hp hq' lt)

theorem getD_ofFn {m : ℕ} (ρ : Fin m → ℕ) (i : Fin m) : (List.ofFn ρ).getD i 0 = ρ i := by
  rw [List.getD_eq_getElem _ _ (by simp)]; simp

theorem isCopy_iff (D : Data) (ρ : Fin D.1 → ℕ) : IsCopy D (List.ofFn ρ) ↔ StrictMono ρ ∧ Ext (rel D) ρ := by
  refine and_congr ⟨fun h => ?_, fun h i hi => ?_⟩ ?_
  · have key : ∀ k (i j : ℕ) (hj : j < D.1) (e : i + k + 1 = j), ρ ⟨i, by omega⟩ < ρ ⟨j, hj⟩ := by
      intro k
      induction k with
      | zero =>
        intro i j hj e
        have := (h j hj).resolve_left (by omega)
        rw [show j - 1 = i by omega, getD_ofFn ρ ⟨i, by omega⟩, getD_ofFn ρ ⟨j, hj⟩] at this
        exact this
      | succ k ih =>
        intro i j hj e
        refine (ih i (j-1) (by omega) (by omega)).trans ?_
        have := (h j hj).resolve_left (by omega)
        rw [getD_ofFn ρ ⟨j-1, by omega⟩, getD_ofFn ρ ⟨j, hj⟩] at this
        exact this
    exact fun i j l => key (j.val - i.val - 1) i.val j.val j.2 (by have : i.val < j.val := l; omega)
  · by_cases z : i = 0
    · exact .inl z
    · refine .inr ?_
      rw [getD_ofFn ρ ⟨i-1, by omega⟩, getD_ofFn ρ ⟨i, hi⟩]
      exact h (Fin.mk_lt_mk.mpr (by omega))
  · rw [all_iff (T := CopyPair D.1 (List.ofFn ρ)) fun p q h p1 p2 q1 q2 => h p1 p2 q1 q2 p1 p2 q1 q2, ext_nat]
    constructor
    · intro H a i j g i' j' g'
      have := H a i j i' j' g g' i.2 j.2 i'.2 j'.2
      simpa only [getD_ofFn] using this
    · intro H a i j i' j' g g' _ _ _ _
      simpa only [getD_ofFn] using H a i j g i' j' g'

theorem below_iff {m : ℕ} (ρ ρ' : Fin m → ℕ) : Below m (List.ofFn ρ) (List.ofFn ρ') ↔ ρ ≤ ρ' :=
  ⟨fun h i => by have := h i i.2; rwa [getD_ofFn, getD_ofFn] at this,
    fun h i hi => by rw [getD_ofFn ρ ⟨i, hi⟩, getD_ofFn ρ' ⟨i, hi⟩]; exact h _⟩

theorem ofFn_mem_box {m B : ℕ} (ρ : Fin m → ℕ) : List.ofFn ρ ∈ box B m ↔ ∀ i, ρ i < B := by
  rw [mem_box]
  simp

theorem exists_ofFn {m : ℕ} {v : List ℕ} (h : v.length = m) : ∃ ρ : Fin m → ℕ, v = List.ofFn ρ := by
  subst h
  exact ⟨fun i => v[i], (List.ofFn_getElem).symm⟩

/-- **`minCopies` is right**: it lists exactly the minimal copies along ω. -/
theorem minCopies_iff (D : Data) (v : List ℕ) : v ∈ minCopies D ↔ ∃ ρ : Fin D.1 → ℕ, v = List.ofFn ρ ∧
    Minimal (fun ρ : Fin D.1 → ℕ => StrictMono ρ ∧ Ext (rel D) ρ) ρ := by
  have pw (i : Fin D.1) : 2 ^ (i : ℕ) ≤ 2 ^ D.1 := Nat.pow_le_pow_right (by omega) i.2.le
  rw [minCopies, List.mem_filter, decide_eq_true_eq, IsLow]
  constructor
  · rintro ⟨hb, hc, hm⟩
    obtain ⟨ρ, rfl⟩ := exists_ofFn (mem_box.mp hb).1
    refine ⟨ρ, rfl, (isCopy_iff D ρ).mp hc, fun ρ₁ c₁ le => ?_⟩
    obtain ⟨ρ₂, le₂, b, c₂⟩ := cut_copy c₁.1 c₁.2
    have := hm (List.ofFn ρ₂) ((ofFn_mem_box _).mpr fun i => (b i).trans_le (pw i)) ((isCopy_iff D _).mpr c₂)
      ((below_iff _ _).mpr (le₂.trans le))
    exact ((below_iff _ _).mp this).trans le₂
  · rintro ⟨ρ, rfl, hm⟩
    refine ⟨(ofFn_mem_box _).mpr fun i => (minimal_bound hm i).trans_le (pw i), (isCopy_iff D ρ).mpr hm.prop,
      fun w hw cw lw => ?_⟩
    obtain ⟨ρ', rfl⟩ := exists_ofFn (mem_box.mp hw).1
    exact (below_iff _ _).mpr (hm.le_of_le ((isCopy_iff D _).mp cw) ((below_iff _ _).mp lw))

/-- Every copy lies above a listed one. -/
theorem minCopies_below (D : Data) (ρ : Fin D.1 → ℕ) (h : StrictMono ρ) (E : Ext (rel D) ρ) :
    ∃ ρ' ≤ ρ, List.ofFn ρ' ∈ minCopies D := by
  obtain ⟨ρ', le, H⟩ := (minimal_finite (rel D)).2 ρ h E
  exact ⟨ρ', le, (minCopies_iff D _).mpr ⟨ρ', rfl, H⟩⟩

/-- **`OccursPow` is right.** -/
theorem occursPow_iff (r : ℕ) (D : Data) : OccursPow r D ↔ Along (W.{u} r) (rel D) := by
  rw [pow_iff, OccursPow, good_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨e, he, H⟩
    obtain ⟨hl, hb⟩ := mem_box.mp he
    refine ⟨fun i => e.getD i 0, fun i hi => ?_, fun a i j i' j' g g' l l' =>
      H a.1 a.2 _ g _ g' i.2 j.2 i'.2 j'.2 l l'⟩
    dsimp only
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hb _ (List.getElem_mem _)
  · rintro ⟨e, he, H⟩
    have hv (i : ℕ) (hi : i < D.1 - 1) : ((List.range (D.1 - 1)).map e).getD i 0 = e i := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp
    refine ⟨(List.range (D.1 - 1)).map e, mem_box.mpr ⟨by simp, fun x hx => ?_⟩,
      fun l hl p hp q hq p1 p2 q1 q2 lt lt' => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have := List.mem_range.mp hi
      exact he i (by omega)
    · rcases H ⟨l, hl⟩ ⟨_, p1⟩ ⟨_, p2⟩ ⟨_, q1⟩ ⟨_, q2⟩ hp hq lt lt' with ⟨s, h1, h2, h3⟩ | ⟨s, h1, h2, h3, h4⟩
      · have h1 : s < q.1 := h1
        refine .inl ⟨s, h1, h2, fun t t1 t2 => ?_⟩
        have h2 : p.2 ≤ s := h2
        dsimp only
        rw [hv t (by omega), hv s (by omega)]
        exact h3 t t1 t2
      · have h1 : s < q.2 := h1
        refine .inr ⟨s, h1, h2, h3, fun t t1 t2 => ?_⟩
        dsimp only
        rw [hv t (by omega), hv s (by omega)]
        exact h4 t t1 t2

end LogicUnity.CrossRepo.MainMeasMov
