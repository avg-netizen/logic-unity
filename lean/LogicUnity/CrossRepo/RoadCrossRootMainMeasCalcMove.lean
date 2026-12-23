import LogicUnity.CrossRepo.RoadCrossRootMainMeasCalcPat

/-!
# Patterns with movers

Now a pattern also carries partial maps between its points, and a copy must extend each of them to the map of
an increasing map of the indices into themselves.

* `movers_occur_iff`: a pattern with movers occurs along some well-order iff it occurs along ω^ω iff every mover keeps the labels and
  the order of seeds and moves no seed down.
* `not_along_nat`: the index orders do not agree: one mover on three seeds occurs along ω^ω and not along ω.
* `no_least_copy`: along ω there is a pattern of seven seeds with two movers that has copies and no
  pointwise least copy.
* `nat_iff`, `nat_decidable`: whether finitely many pairs belong to one increasing map of ℕ is a primitive
  recursive question.
-/

namespace LogicUnity.CrossRepo.MainMeasCalc
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- Every partial map R a between the points is part of the map of an increasing map of the indices. -/
def Moves {θ : Cardinal.{u}} {I : Type v} [LinearOrder I] {n : ℕ} {ι : Type w} (q : Fin n → Pos θ I)
    (R : ι → Fin n → Fin n → Prop) : Prop :=
  ∀ a, ∃ σ : I → I, StrictMono σ ∧ ∀ x y, R a x y → move σ (q x) = q y

/-- ω^k as an index. -/
noncomputable def wd (k : ℕ) : Dl.{u} := ⟨W k, W_dl (W_strict (Nat.lt_succ_self k))⟩

theorem wd_strict : StrictMono wd.{u} := fun _ _ h => Subtype.coe_lt_coe.mp (W_strict h)

/-- A finite partial increasing map of exponents that moves nothing down extends to an increasing map of
the ordinals below ω^ω. -/
theorem extend_dl (m : ℕ) (G : ℕ → ℕ → Prop) (small : ∀ k l, G k l → k ≤ m) (up : ∀ k l, G k l → k ≤ l)
    (fn : ∀ k l l', G k l → G k l' → l = l') (inc : ∀ k l k' l', G k l → G k' l' → k < k' → l < l') :
    ∃ σ : Dl.{u} → Dl.{u}, StrictMono σ ∧ ∀ k l, G k l → σ (wd k) = wd l := by
  classical
  let P (β : Dl.{u}) (k : ℕ) : Prop := (∃ l, G k l) ∧ W k ≤ (β : Ordinal.{u})
  let g (β : Dl.{u}) : ℕ := Nat.findGreatest (P β) m
  let f (k : ℕ) : ℕ := if h : ∃ l, G k l then h.choose else 0
  have hf {k l : ℕ} (h : G k l) : f k = l := by
    have e : ∃ l, G k l := ⟨l, h⟩
    simp only [f, dif_pos e]
    exact fn _ _ _ e.choose_spec h
  have hg {β : Dl.{u}} (h : ∃ k, P β k) : P β (g β) := by
    obtain ⟨k, hk⟩ := h
    obtain ⟨l, hl⟩ := hk.1
    exact Nat.findGreatest_spec (small _ _ hl) hk
  have ge {β : Dl.{u}} {k : ℕ} (h : P β k) : k ≤ g β := by
    obtain ⟨l, hl⟩ := h.1
    exact Nat.le_findGreatest (small _ _ hl) h
  let s (β : Dl.{u}) : Ordinal.{u} := if ∃ k, P β k then W (f (g β)) + (β - W (g β)) else β
  have dl (β : Dl.{u}) : s β < ω ^ (ω : Ordinal.{u}) := by
    simp only [s]
    split
    · exact isPrincipal_add_omega0_opow _ (wd _).2 ((Ordinal.sub_le_self _ _).trans_lt β.2)
    · exact β.2
  refine ⟨fun β => ⟨s β, dl β⟩, fun β γ l => ?_, fun k l h => Subtype.ext ?_⟩
  · change s β < s γ
    have l' : (β : Ordinal.{u}) < γ := l
    by_cases b : ∃ k, P β k
    · have pb := hg b
      have pc : P γ (g β) := ⟨pb.1, pb.2.trans l'.le⟩
      have c : ∃ k, P γ k := ⟨_, pc⟩
      have pg := hg c
      simp only [s, if_pos b, if_pos c]
      rcases (ge pc).lt_or_eq with lt | eq
      · obtain ⟨x, hx⟩ := pb.1
        obtain ⟨y, hy⟩ := pg.1
        have lo : (β : Ordinal.{u}) < W (g γ) := not_le.mp fun c => absurd (ge ⟨pg.1, c⟩) (not_le.mpr lt)
        have fy : f (g γ) = y := hf hy
        have fx : f (g β) = x := hf hx
        rw [fx, fy]
        refine lt_of_lt_of_le (W_principal y (W_strict (inc _ _ _ _ hx hy lt)) ?_) le_self_add
        refine (Ordinal.sub_le_self _ _).trans_lt (lo.trans_le ?_)
        exact (wd_strict.{u}.monotone (up _ _ hy) : wd (g γ) ≤ wd y)
      · rw [← eq]
        refine (add_lt_add_iff_left _).mpr ?_
        rw [← add_lt_add_iff_left (W (g β)), Ordinal.add_sub_cancel_of_le pb.2,
          Ordinal.add_sub_cancel_of_le pc.2]
        exact l'
    · simp only [s, if_neg b]
      by_cases c : ∃ k, P γ k
      · have pg := hg c
        obtain ⟨y, hy⟩ := pg.1
        rw [if_pos c, hf hy]
        have lo : (β : Ordinal.{u}) < W (g γ) := not_le.mp fun c => b ⟨_, pg.1, c⟩
        exact (lo.trans_le (wd_strict.{u}.monotone (up _ _ hy) : wd (g γ) ≤ wd y)).trans_le le_self_add
      · rw [if_neg c]; exact l'
  · have p : P (wd k) k := ⟨⟨l, h⟩, le_rfl⟩
    have e : g (wd k) = k := by
      refine le_antisymm ?_ (ge p)
      have := (hg ⟨_, p⟩).2
      exact wd_strict.{u}.le_iff_le.mp this
    change s (wd k) = W l
    simp only [s, if_pos (⟨_, p⟩ : ∃ k', P (wd k) k'), e, hf h]
    change W l + (W k - W k) = W l
    rw [Ordinal.sub_self, add_zero]

variable {θ : Cardinal.{u}} {n m : ℕ} {ι : Type w}

/-- What a copy along any well-order needs: every mover keeps the labels and the order of the seeds and moves
no seed down. -/
theorem movers_need (o : Fin n → Pos θ (Fin m)) (R : ι → Fin n → Fin n → Prop) {I : Type v} [LinearOrder I]
    [WellFoundedLT I] {q : Fin n → Pos θ I} (hq : Copy o q) (M : Moves q R) (a : ι) (x y : Fin n)
    (hxy : R a x y) : lab (o x) = lab (o y) ∧ ¬ Before (o y) (o x) ∧
      ∀ x' y', R a x' y' → (Before (o x) (o x') ↔ Before (o y) (o y')) := by
  obtain ⟨ρ, hρ, rfl⟩ := hq
  obtain ⟨σ, hσ, H⟩ := M a
  have e := H x y hxy
  refine ⟨?_, ?_, fun x' y' h' => ?_⟩
  · have := congrArg lab e
    simpa only [Function.comp, lab_move] using this
  · rw [← before_move hρ]
    rintro ⟨i, j, h1, h2, l⟩
    have e : move σ (move ρ (o x)) = move ρ (o y) := e
    rw [← e, idx_move, h2] at h1
    obtain rfl := Option.some.inj h1
    exact absurd l (not_lt.mpr (hσ.le_apply (x := j)))
  · rw [← before_move hρ (o x), ← before_move hρ (o y), ← before_move hσ]
    have e1 : move σ (move ρ (o x)) = move ρ (o y) := e
    have e2 : move σ (move ρ (o x')) = move ρ (o y') := H x' y' h'
    rw [e1, e2]

/-- **Which patterns with movers occur**: exactly those that `movers_need` allows, and all of them occur
along ω^ω. -/
theorem movers_occur_iff (o : Fin n → Pos θ (Fin m)) (R : ι → Fin n → Fin n → Prop) :
    (∃ q : Fin n → Pos θ Dl.{v}, Copy o q ∧ Moves q R) ↔
      ∀ a x y, R a x y → lab (o x) = lab (o y) ∧ ¬ Before (o y) (o x) ∧
        ∀ x' y', R a x' y' → (Before (o x) (o x') ↔ Before (o y) (o y')) := by
  constructor
  · rintro ⟨q, hq, M⟩ a x y hxy
    exact movers_need o R hq M a x y hxy
  · intro H
    refine ⟨move (fun i : Fin m => wd i) ∘ o,
      ⟨_, fun i j l => wd_strict l, rfl⟩, fun a => ?_⟩
    let G (k l : ℕ) : Prop := ∃ x y, ∃ i j : Fin m, R a x y ∧ idx (o x) = some i ∧ idx (o y) = some j ∧
      i.val = k ∧ j.val = l
    obtain ⟨σ, hσ, e⟩ := extend_dl.{v} m G (by rintro _ _ ⟨x, y, i, j, -, -, -, rfl, rfl⟩; exact i.2.le)
      (by
        rintro _ _ ⟨x, y, i, j, r, h1, h2, rfl, rfl⟩
        exact not_lt.mp fun l => (H a x y r).2.1 ⟨j, i, h2, h1, l⟩)
      (by
        rintro _ _ _ ⟨x, y, i, j, r, h1, h2, rfl, rfl⟩ ⟨x', y', i', j', r', h1', h2', e, rfl⟩
        obtain rfl : i' = i := Fin.ext e
        refine le_antisymm (not_lt.mp fun l => ?_) (not_lt.mp fun l => ?_)
        · obtain ⟨c, d, k1, k2, k⟩ := ((H a x' y' r').2.2 x y r).mpr ⟨_, _, h2', h2, l⟩
          rw [h1'] at k1; rw [h1] at k2
          exact k.ne ((Option.some.inj k1).symm.trans (Option.some.inj k2))
        · obtain ⟨c, d, k1, k2, k⟩ := ((H a x y r).2.2 x' y' r').mpr ⟨_, _, h2, h2', l⟩
          rw [h1] at k1; rw [h1'] at k2
          exact k.ne ((Option.some.inj k1).symm.trans (Option.some.inj k2)))
      (by
        rintro _ _ _ _ ⟨x, y, i, j, r, h1, h2, rfl, rfl⟩ ⟨x', y', i', j', r', h1', h2', rfl, rfl⟩ l
        obtain ⟨c, d, k1, k2, k⟩ := ((H a x y r).2.2 x' y' r').mp ⟨_, _, h1, h1', l⟩
        rw [h2] at k1; rw [h2'] at k2
        rw [Option.some.inj k1, Option.some.inj k2]
        exact k)
    refine ⟨σ, hσ, fun x y r => ?_⟩
    have L := (H a x y r).1
    refine pos_ext ?_ (by simp only [Function.comp, lab_move, L])
    simp only [Function.comp, idx_move]
    cases h1 : idx (o x) with
    | none => rw [lab_none.mpr (L ▸ lab_none.mp h1)]; rfl
    | some i =>
      cases h2 : idx (o y) with
      | none =>
        have := lab_none.mpr (L.symm ▸ lab_none.mp h2)
        rw [h1] at this
        exact absurd this (Option.some_ne_none i)
      | some j => exact congrArg some (e i j ⟨x, y, i, j, r, h1, h2, rfl, rfl⟩)

/-! ### Seeds along ω -/

/-- The pattern of m seeds. -/
def seeds (θ : Cardinal.{u}) (m : ℕ) (i : Fin m) : Pos θ (Fin m) := Pos.at i zd

theorem before_seeds (i j : Fin m) : Before (seeds θ m i) (seeds θ m j) ↔ i < j :=
  ⟨fun ⟨_, _, h1, h2, l⟩ => by
    rw [Option.some.inj h1, Option.some.inj h2]; exact l, fun l => ⟨i, j, rfl, rfl, l⟩⟩

/-- A copy of the pattern of seeds with movers, in terms of the indices. -/
theorem moves_seeds {I : Type v} [LinearOrder I] (ρ : Fin m → I) (R : ι → Fin m → Fin m → Prop) :
    Moves (move ρ ∘ seeds θ m) R ↔ ∀ a, ∃ σ : I → I, StrictMono σ ∧ ∀ x y, R a x y → σ (ρ x) = ρ y := by
  refine forall_congr' fun a => exists_congr fun σ => and_congr_right fun _ =>
    forall₂_congr fun x y => imp_congr_right fun _ => ?_
  exact ⟨fun e => Option.some.inj (congrArg idx e), fun e => congrArg (fun i => Pos.at i zd) e⟩

/-- 0 ↦ 1, 2 ↦ 2. -/
def fixer (_ : Unit) (x y : Fin 3) : Prop := (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 2)

/-- **The index orders do not agree on patterns with movers**: a mover that moves seed 0 to seed 1 and fixes
seed 2 occurs along ω^ω, and does not occur along ω. -/
theorem not_along_nat :
    (∃ q : Fin 3 → Pos θ Dl.{v}, Copy (seeds θ 3) q ∧ Moves q fixer) ∧
    ¬ ∃ q : Fin 3 → Pos θ ℕ, Copy (seeds θ 3) q ∧ Moves q fixer := by
  constructor
  · refine (movers_occur_iff _ _).mpr ?_
    intro _ x y h
    refine ⟨rfl, ?_, fun x' y' h' => ?_⟩
    · rw [before_seeds]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rw [before_seeds, before_seeds]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rintro ⟨_, ⟨ρ, hρ, rfl⟩, M⟩
    obtain ⟨σ, hσ, H⟩ := (moves_seeds ρ fixer).mp M ()
    have h0 := H 0 1 (.inl ⟨rfl, rfl⟩)
    have h2 := H 2 2 (.inr ⟨rfl, rfl⟩)
    have l1 : ρ 0 < ρ 1 := hρ (by decide)
    have l2 : ρ 1 < ρ 2 := hρ (by decide)
    have := hσ.add_le_nat (ρ 2 - ρ 0) (ρ 0)
    rw [Nat.sub_add_cancel (l1.trans l2).le, h0, h2] at this
    omega

/-- The first mover: 0 ↦ 3, 3 ↦ 5. The second: 4 ↦ 5, 5 ↦ 6. -/
def two (b : Bool) (x y : Fin 7) : Prop :=
  if b then (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 5) else (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 6)

/-- **No least copy.** The pattern of seven seeds with the two movers `two` has copies along ω, but no copy
is pointwise below all others. -/
theorem no_least_copy :
    (∃ q : Fin 7 → Pos θ ℕ, Copy (seeds θ 7) q ∧ Moves q two) ∧
    ¬ ∃ p : Fin 7 → Pos θ ℕ, (Copy (seeds θ 7) p ∧ Moves p two) ∧
      ∀ q : Fin 7 → Pos θ ℕ, Copy (seeds θ 7) q ∧ Moves q two → ∀ x, p x ≤ q x := by
  have shift (c : ℕ) : StrictMono fun i : ℕ => i + c := fun _ _ h => Nat.add_lt_add_right h c
  have copy (ρ : Fin 7 → ℕ) (hρ : StrictMono ρ) (c : ℕ) (h1 : ρ 0 + 3 = ρ 3) (h2 : ρ 3 + 3 = ρ 5)
      (h3 : ρ 4 + c = ρ 5) (h4 : ρ 5 + c = ρ 6) :
      Copy (seeds θ 7) (move ρ ∘ seeds θ 7) ∧ Moves (move ρ ∘ seeds θ 7) two := by
    refine ⟨⟨ρ, hρ, rfl⟩, (moves_seeds ρ two).mpr fun b => ?_⟩
    cases b
    · refine ⟨_, shift c, fun x y h => ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h3
      · exact h4
    · refine ⟨_, shift 3, fun x y h => ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1
      · exact h2
  have c1 := copy ![0, 1, 2, 3, 4, 6, 8] (by decide) 2 rfl rfl rfl rfl
  have c2 := copy ![0, 1, 2, 3, 5, 6, 7] (by decide) 1 rfl rfl rfl rfl
  refine ⟨⟨_, c1⟩, ?_⟩
  rintro ⟨_, ⟨⟨ρ, hρ, rfl⟩, M⟩, least⟩
  have le (τ : Fin 7 → ℕ) (h : ∀ x, (move ρ ∘ seeds θ 7) x ≤ (move τ ∘ seeds θ 7) x) (x : Fin 7) :
      ρ x ≤ τ x := not_lt.mp fun l => absurd (h x) (not_le.mpr
        (Sum.Lex.inr_lt_inr_iff.mpr (Prod.Lex.toLex_lt_toLex.mpr (.inl l))))
  have a4 : ρ 4 ≤ 4 := le _ (least _ c1) 4
  have a6 : ρ 6 ≤ 7 := le _ (least _ c2) 6
  have M := (moves_seeds ρ two).mp M
  obtain ⟨σ, hσ, H⟩ := M true
  obtain ⟨τ, hτ, K⟩ := M false
  have s1 : σ (ρ 0) = ρ 3 := H 0 3 (.inl ⟨rfl, rfl⟩)
  have s2 : σ (ρ 3) = ρ 5 := H 3 5 (.inr ⟨rfl, rfl⟩)
  have t1 : τ (ρ 4) = ρ 5 := K 4 5 (.inl ⟨rfl, rfl⟩)
  have t2 : τ (ρ 5) = ρ 6 := K 5 6 (.inr ⟨rfl, rfl⟩)
  have l01 : ρ 0 < ρ 1 := hρ (by decide)
  have l12 : ρ 1 < ρ 2 := hρ (by decide)
  have l23 : ρ 2 < ρ 3 := hρ (by decide)
  have l34 : ρ 3 < ρ 4 := hρ (by decide)
  have l45 : ρ 4 < ρ 5 := hρ (by decide)
  have g1 := hσ.add_le_nat (ρ 3 - ρ 0) (ρ 0)
  have g2 := hτ.add_le_nat (ρ 5 - ρ 4) (ρ 4)
  rw [Nat.sub_add_cancel (by omega), s1, s2] at g1
  rw [Nat.sub_add_cancel (by omega), t1, t2] at g2
  omega

/-! ### The question along ω is computable -/

/-- The pairs p and q fit into one increasing map of ℕ. -/
def Fit (p q : ℕ × ℕ) : Prop := p.1 ≤ p.2 ∧ (p.1 ≤ q.1 → p.2 + (q.1 - p.1) ≤ q.2)

/-- **Finitely many pairs belong to one increasing map of ℕ iff any two of them fit.** -/
theorem nat_iff (L : List (ℕ × ℕ)) :
    (∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ p ∈ L, σ p.1 = p.2) ↔ ∀ p ∈ L, ∀ q ∈ L, Fit p q := by
  constructor
  · rintro ⟨σ, hσ, H⟩ p hp q hq
    refine ⟨H p hp ▸ hσ.le_apply, fun l => ?_⟩
    have := hσ.add_le_nat (q.1 - p.1) p.1
    rw [Nat.sub_add_cancel l, H p hp, H q hq] at this
    omega
  · intro H
    let T (n : ℕ) (p : ℕ × ℕ) : ℕ := if p.1 ≤ n then p.2 + (n - p.1) else 0
    let s (n : ℕ) : ℕ := max n (L.toFinset.sup (T n))
    have ge {n : ℕ} {p : ℕ × ℕ} (h : p ∈ L) : T n p ≤ s n :=
      le_max_of_le_right (Finset.le_sup (f := T n) (List.mem_toFinset.mpr h))
    refine ⟨s, strictMono_nat_of_lt_succ fun n => ?_, fun p hp => le_antisymm ?_ ?_⟩
    · refine max_lt (lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _)) ?_
      refine (Finset.sup_lt_iff (lt_of_le_of_lt (Nat.zero_le n)
        (lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _)))).mpr fun p hp => ?_
      have g := ge (n := n + 1) (List.mem_toFinset.mp hp)
      by_cases c : p.1 ≤ n
      · have e1 : T n p = p.2 + (n - p.1) := if_pos c
        have e2 : T (n + 1) p = p.2 + (n + 1 - p.1) := if_pos (c.trans (Nat.le_succ n))
        have lt : T n p < T (n + 1) p := by rw [e1, e2]; omega
        exact lt.trans_le g
      · simp only [T, if_neg c]
        exact lt_of_lt_of_le (Nat.succ_pos n) (le_max_left _ _)
    · refine max_le (H p hp p hp).1 (Finset.sup_le fun q hq => ?_)
      by_cases c : q.1 ≤ p.1
      · simp only [T, if_pos c]
        exact (H q (List.mem_toFinset.mp hq) p hp).2 c
      · simp only [T, if_neg c]
        exact Nat.zero_le _
    · have g := ge (n := p.1) hp
      simpa only [T, if_pos le_rfl, Nat.sub_self, Nat.add_zero] using g

theorem fit_primrec : PrimrecRel Fit := by
  have a : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1 := Primrec.fst.comp Primrec.fst
  have b : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.2 := Primrec.snd.comp Primrec.fst
  have c : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.1 := Primrec.fst.comp Primrec.snd
  have d : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.2 := Primrec.snd.comp Primrec.snd
  have l1 : PrimrecPred fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1 ≤ x.1.2 := Primrec.nat_le.comp a b
  have l2 : PrimrecPred fun x : (ℕ × ℕ) × (ℕ × ℕ) => ¬ x.1.1 ≤ x.2.1 := (Primrec.nat_le.comp a c).not
  have l3 : PrimrecPred fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.2 + (x.2.1 - x.1.1) ≤ x.2.2 :=
    Primrec.nat_le.comp (Primrec.nat_add.comp b (Primrec.nat_sub.comp c a)) d
  exact (l1.and (l2.or l3)).of_eq fun x => and_congr_right fun _ => imp_iff_not_or.symm

/-- **The question is primitive recursive.** -/
theorem nat_decidable : PrimrecPred fun L : List (ℕ × ℕ) =>
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ p ∈ L, σ p.1 = p.2 := by
  have h1 : PrimrecRel fun (L : List (ℕ × ℕ)) (q : ℕ × ℕ) => ∀ p ∈ L, Fit p q := fit_primrec.forall_mem_list
  have h2 : PrimrecRel fun (q : ℕ × ℕ) (L : List (ℕ × ℕ)) => ∀ p ∈ L, Fit p q :=
    h1.comp Primrec.snd Primrec.fst
  have h3 : PrimrecRel fun (L K : List (ℕ × ℕ)) => ∀ q ∈ L, ∀ p ∈ K, Fit p q := h2.forall_mem_list
  have h4 : PrimrecPred fun L : List (ℕ × ℕ) => ∀ q ∈ L, ∀ p ∈ L, Fit p q := h3.comp Primrec.id Primrec.id
  exact h4.of_eq fun L => ⟨fun H => (nat_iff L).mpr fun p hp q hq => H q hq p hp,
    fun H q hq p hp => (nat_iff L).mp H p hp q hq⟩

end LogicUnity.CrossRepo.MainMeasCalc
