import LogicUnity.CrossRepo.RoadFoothillsSteps

/-!
# Chains carry words

A foothill (region U, lane F, 26 December 2026). Order 1 only, over the order alone; nothing on orders 2 and 3, on labelled patterns, or
on the systems E and I.

Let `b 0, …, b (N - 1)` be a word of natural numbers. There are points `X 0 < … < X N` below `ε₀` such that the points up to `v = X N` that reach `v` are exactly the
`X i` (`only`), and `X i` reaches exactly `b i` points further than `X (i + 1)` (`reach`).

* `WF`: first-order formulas on finite words, with `<`, `=` and "the letter at `x` is `c`". `G`: first-order formulas in `<`, `=` and `r`; `toL2`: they are formulas
  of `L2`. `star B φ` says: there is `v` such that the chain of `v` carries a word with letters `≤ B` that satisfies `φ`.
* `translation`: **a first-order sentence `φ` is true in some finite word with letters `≤ B` iff `star B φ` is true in `(ε₀, <, ≤₁)`.**

* `translation'`: the same in `(κ, <, Q)` for any reflexive relation `Q` with finite chains in which every word is carried by some point.

Not in Lean: anything on the complexity of the satisfiability of sentences on words.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsWords
open Ordinal hiding add
open Set RoadFoothillsRule RoadFoothillsTypes RoadFoothillsTower RoadFoothillBase.Jump
open RoadFoothillsCertificate (upto)
open RoadFoothillsSteps (chain_step)

/-! ### The chain of a word -/

theorem ρ_nat (n : ℕ) : ρ (n : O) = n := by
  induction n with
  | zero => simpa using ρ_zero
  | succ n ih =>
    have e : ((n + 1 : ℕ) : O) = ω ^ (0 : O) + n := by rw [opow_zero, add_comm n 1]; push_cast; rfl
    have h1 : (n : O) < ω ^ ((0 : O) + 1) := by rw [zero_add, opow_one]; exact natCast_lt_omega0 n
    have h2 : ω ^ (0 : O) + (n : O) < ε₀ := by rw [← e]; exact (natCast_lt_omega0 _).trans (omega0_lt_epsilon 0)
    rw [e, dec_add h1 h2, ih, ρ_zero, add_zero]

/-- The exponents, from the end of the word. -/
noncomputable def ee (c : ℕ → ℕ) : ℕ → O
  | 0 => 0
  | k + 1 => ω ^ ee c k + c k

theorem ee_lt (c : ℕ → ℕ) (k : ℕ) : ee c k < ε₀ := by
  induction k with
  | zero => exact epsilon_pos 0
  | succ k ih =>
    have := add_pow (c := ε₀) (a := ω ^ ee c k) (b := c k) (pow_lt ih) (by rw [omega0_opow_epsilon]; exact (natCast_lt_omega0 _).trans (omega0_lt_epsilon 0))
    rwa [omega0_opow_epsilon] at this

open RoadFoothillsCertificate (tower tower_succ) in
/-- The exponents stay below the tower: one step for each letter. -/
theorem ee_tower (c : ℕ → ℕ) (k : ℕ) : ee c k < tower (k + 1) := by
  induction k with
  | zero => rw [tower_succ, ee]; exact opow_pos _ omega0_pos
  | succ k ih =>
    have h1 : (c k : O) < ω ^ tower (k + 1) :=
      (natCast_lt_omega0 _).trans_le (le_of_eq_of_le (opow_one ω).symm (pow_mono (Order.one_le_iff_pos.2 (bot_le.trans_lt ih))))
    rw [tower_succ, ee]; exact add_pow (pow_lt ih) h1

section chain
variable (N : ℕ) (b : ℕ → ℕ)

/-- The last exponent of the point number `i`. -/
noncomputable def e (i : ℕ) : O := ee (fun k => b (N - 1 - k)) (N - i)

theorem e_lt (i : ℕ) : e N b i < ε₀ := ee_lt _ _

theorem e_step {i : ℕ} (h : i < N) : e N b i = ω ^ e N b (i + 1) + b i := by
  obtain ⟨k, hk⟩ : ∃ k, N - i = k + 1 := ⟨N - i - 1, by omega⟩
  rw [e, e, hk, ee, show N - (i + 1) = k by omega, show N - 1 - k = i by omega]

noncomputable def P : ℕ → O
  | 0 => 0
  | i + 1 => P i + ω ^ e N b i

/-- The point number `i` of the chain. -/
noncomputable def X (i : ℕ) : O := P N b (i + 1)
/-- The greatest point that `X i` reaches. -/
noncomputable def en (i : ℕ) : O := X N b i + ρ (e N b i)

theorem X_lt {i j : ℕ} (h : i < j) : X N b i < X N b j :=
  strictMono_nat_of_lt_succ (f := P N b) (fun _ => lt_add_of_pos_right _ (opow_pos _ omega0_pos)) (Nat.succ_lt_succ h)

theorem en_lt (i : ℕ) : en N b i < ε₀ := by
  have p : ∀ i, P N b i < ε₀ := fun i => by
    induction i with
    | zero => exact epsilon_pos 0
    | succ i ih =>
      have := add_pow (c := ε₀) (a := P N b i) (b := ω ^ e N b i) (by rwa [omega0_opow_epsilon]) (pow_lt (e_lt N b i))
      rwa [omega0_opow_epsilon] at this
  have r : ρ (e N b i) < ω ^ (ε₀ : O) := (ρ_lt' (e_lt N b i)).trans (pow_lt (RoadFoothillsCertificate.succ_eps (e_lt N b i)))
  have := add_pow (c := ε₀) (a := X N b i) (by rw [omega0_opow_epsilon]; exact p _) r
  rwa [omega0_opow_epsilon] at this

theorem rel_X {i : ℕ} {y : O} : Rel (X N b i) y ↔ X N b i ≤ y ∧ y ≤ en N b i := rel_iff (θ := P N b i) rfl

/-- **`X i` reaches exactly `b i` points further than `X (i + 1)`.** -/
theorem reach {i : ℕ} (h : i < N) : en N b i = en N b (i + 1) + b i := by
  have l : (b i : O) < ω ^ (e N b (i + 1) + 1) :=
    (natCast_lt_omega0 _).trans_le (le_of_eq_of_le (opow_one ω).symm (pow_mono le_add_self))
  have r : ρ (e N b i) = ω ^ e N b (i + 1) + ρ (e N b (i + 1)) + b i := by
    rw [e_step N b h, dec_add l (by rw [← e_step N b h]; exact e_lt N b i), ρ_nat]
  change P N b (i + 1) + ρ (e N b i) = P N b (i + 1) + ω ^ e N b (i + 1) + ρ (e N b (i + 1)) + b i
  rw [r]; simp only [add_assoc]

theorem X_le {i j : ℕ} (h : i ≤ j) : X N b i ≤ X N b j := by
  rcases h.eq_or_lt with rfl | h; exacts [le_rfl, (X_lt N b h).le]

theorem reaches {i : ℕ} (h : i ≤ N) : X N b N ≤ en N b i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  have : ∀ d N i, i + d = N → X N b N ≤ en N b i := fun d => by
    induction d with
    | zero => rintro N i rfl; exact le_self_add
    | succ d ih => intro N i h; rw [reach N b (by omega)]; exact (ih N (i + 1) (by omega)).trans le_self_add
  exact this d _ i rfl

/-- **The points up to `X N` that reach `X N` are exactly the points `X i`.** -/
theorem only {y : O} : Rel y (X N b N) ↔ ∃ i ≤ N, y = X N b i := by
  classical
  constructor
  · intro h
    have ex : ∃ i, y ≤ X N b i := ⟨N, h.le⟩
    refine ⟨Nat.find ex, Nat.find_min' ex h.le, ?_⟩
    have h1 := Nat.find_spec ex
    set i := Nat.find ex with hi
    have iN : i ≤ N := Nat.find_min' ex h.le
    refine h1.eq_or_lt.resolve_right fun h2 => ?_
    have pos : 0 < X N b N := bot_le.trans_lt (h2.trans_le (X_le N b iN))
    have y0 : y ≠ 0 := fun y0 => by rw [y0] at h; exact not_rel_zero pos.ne' h
    have h3 : P N b i < y := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · rw [h0]; exact pos_iff_ne_zero.2 y0
      · have := Nat.find_min ex (m := i - 1) (by omega)
        rw [X, show i - 1 + 1 = i by omega] at this; exact not_le.1 this
    obtain ⟨θ, d, hd⟩ := last_exists y y0
    have mid : Rel y (X N b i) := (rel_iff hd).2 ⟨h2.le, (X_le N b iN).trans ((rel_iff hd).1 h).2⟩
    obtain ⟨η, hη⟩ := exists_add_of_le h3.le
    rw [hη] at h2 h3 mid
    have η0 : η ≠ 0 := by rintro rfl; simp at h3
    rw [X, P, rel_shift η0] at mid
    exact no_cross_pow (e_lt N b i).le (pos_iff_ne_zero.2 η0) (lt_of_add_lt_add_left h2) le_rfl mid
  · rintro ⟨i, hi, rfl⟩
    exact (rel_X N b).2 ⟨X_le N b hi, reaches N b hi⟩
end chain

/-! ### The word of a point, in any structure -/

section word
variable (A : Str.{1})

/-- `x` is before `v` and reaches it. -/
def Ch (v x : A.C) : Prop := A.lt x v ∧ A.r x v
/-- `y` is the next point after `x` that reaches `v`. -/
def Nx (v x y : A.C) : Prop := A.lt x y ∧ A.r y v ∧ ¬ ∃ z, A.lt x z ∧ A.lt z y ∧ A.r z v
/-- There are at least `n` points after `p` that `x` reaches and `y` does not. -/
def Al (x y : A.C) : ℕ → A.C → Prop
  | 0, _ => True
  | n + 1, p => ∃ z, A.lt p z ∧ A.r x z ∧ ¬ A.r y z ∧ Al x y n z
/-- `x` reaches exactly `c` points further than the next point of the chain of `v`. -/
def Le (v x : A.C) (c : ℕ) : Prop := ∃ y, Nx A v x y ∧ Al A x y c y ∧ ¬ Al A x y (c + 1) y

variable {A}
theorem Al.pred {x y : A.C} : ∀ {n : ℕ} {p : A.C}, Al A x y (n + 1) p → Al A x y n p
  | 0, _, _ => trivial
  | _ + 1, _, ⟨z, h1, h2, h3, h4⟩ => ⟨z, h1, h2, h3, Al.pred h4⟩

theorem Al.le {x y p : A.C} {m n : ℕ} (h : m ≤ n) (k : Al A x y n p) : Al A x y m p := by
  induction h with
  | refl => exact k
  | step _ ih => exact ih k.pred
end word

/-- The structure `(ε₀, <, ≤₁)`. -/
noncomputable abbrev W : Str.{1} := upto Rel ε₀

variable {Q : O → O → Prop} {κ : O}

theorem nx_unique {v x y y' : (upto Q κ).C} (h : Nx (upto Q κ) v x y) (h' : Nx (upto Q κ) v x y') : y = y' := by
  rcases lt_trichotomy y.1 y'.1 with l | l | l
  · exact absurd ⟨y, h.1, l, h.2.1⟩ h'.2.2
  · exact Subtype.ext l
  · exact absurd ⟨y', h'.1, l, h'.2.1⟩ h.2.2

theorem le_unique {v x : (upto Q κ).C} {c c' : ℕ} (h : Le (upto Q κ) v x c) (h' : Le (upto Q κ) v x c') : c = c' := by
  obtain ⟨y, h1, h2, h3⟩ := h; obtain ⟨y', h1', h2', h3'⟩ := h'
  obtain rfl := nx_unique h1 h1'
  by_contra k
  rcases Nat.lt_or_gt_of_ne k with l | l
  · exact h3 (h2'.le l)
  · exact h3' (h2.le l)

/-- The chain of `v` carries the word `w`. -/
def Enc (v : (upto Q κ).C) {N : ℕ} (w : Fin N → ℕ) (f : Fin N → (upto Q κ).C) : Prop :=
  (∀ i j, i < j ↔ (upto Q κ).lt (f i) (f j)) ∧ (∀ x, Ch (upto Q κ) v x ↔ ∃ i, x = f i) ∧ ∀ i, Le (upto Q κ) v (f i) (w i)

/-- **Every word is carried by some point.** -/
theorem exists_enc {N : ℕ} (w : Fin N → ℕ) : ∃ (v : W.C) (f : Fin N → W.C), Enc v w f := by
  classical
  let b : ℕ → ℕ := fun i => if h : i < N then w ⟨i, h⟩ else 0
  have Xε : ∀ i, X N b i < ε₀ := fun i => lt_of_le_of_lt le_self_add (en_lt N b i)
  let q : ℕ → W.C := fun i => ⟨X N b i, Xε i⟩
  have inj : ∀ {i j}, X N b i < X N b j ↔ i < j := fun {i j} =>
    ⟨fun h => by by_contra k; exact absurd h (not_lt.2 (X_le N b (not_lt.1 k))), X_lt N b⟩
  refine ⟨q N, fun i => q i, fun i j => (inj (i := i) (j := j)).symm, fun x => ?_, fun i => ?_⟩
  · constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i, hi, e⟩ := (only N b).1 h2
      have : i ≠ N := by rintro rfl; exact (h1 : x.1 < X i b i).ne e
      exact ⟨⟨i, by omega⟩, Subtype.ext e⟩
    · rintro ⟨i, rfl⟩; exact ⟨X_lt N b i.2, (only N b).2 ⟨i, i.2.le, rfl⟩⟩
  · obtain ⟨i, hi⟩ := i
    have bi : b i = w ⟨i, hi⟩ := dif_pos hi
    refine ⟨q (i + 1), ⟨X_lt N b (Nat.lt_succ_self i), (only N b).2 ⟨i + 1, hi, rfl⟩, ?_⟩, ?_, ?_⟩
    · rintro ⟨z, h1, h2, h3⟩
      obtain ⟨j, -, e⟩ := (only N b).1 h3
      have h1' : X N b i < z.1 := h1
      have h2' : z.1 < X N b (i + 1) := h2
      rw [e] at h1' h2'
      have := inj.1 h1'; have := inj.1 h2'; omega
    · -- there are `b i` points
      have key : ∀ n j (p : W.C), n + j ≤ b i → p.1 ≤ en N b (i + 1) + j → Al W (q i) (q (i + 1)) n p := fun n => by
        induction n with
        | zero => intro _ _ _ _; trivial
        | succ n ih =>
          intro j p h1 h2
          have l : en N b (i + 1) + ((j + 1 : ℕ) : O) ≤ en N b i := by
            rw [reach N b hi]; exact add_le_add_right (Nat.cast_le.2 (by omega)) _
          have l1 : en N b (i + 1) < en N b (i + 1) + ((j + 1 : ℕ) : O) := lt_add_of_pos_right _ (pos_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)))
          refine ⟨⟨en N b (i + 1) + ((j + 1 : ℕ) : O), lt_of_le_of_lt l (en_lt N b i)⟩, ?_, ?_, ?_, ih (j + 1) _ (by omega) le_rfl⟩
          · exact h2.trans_lt ((add_lt_add_iff_left _).2 (Nat.cast_lt.2 (Nat.lt_succ_self j)))
          · exact (rel_X N b).2 ⟨((X_lt N b (Nat.lt_succ_self i)).le.trans le_self_add).trans l1.le, l⟩
          · exact fun k => absurd ((rel_X N b).1 k).2 (not_le.2 l1)
      rw [← bi]; exact key (b i) 0 _ (by omega) (le_self_add.trans le_self_add)
    · -- and not more
      have key : ∀ n (j : ℕ) (p : W.C), j ≤ b i → en N b (i + 1) + j ≤ p.1 → Al W (q i) (q (i + 1)) n p → j + n ≤ b i := fun n => by
        induction n with
        | zero => intro j p h _ _; omega
        | succ n ih =>
          rintro j p h1 h2 ⟨z, z1, z2, -, z4⟩
          have h3 : en N b (i + 1) + ((j + 1 : ℕ) : O) ≤ z.1 := by
            rw [Nat.cast_add, Nat.cast_one, ← add_assoc]; exact Order.add_one_le_of_lt (h2.trans_lt z1)
          have h4 := h3.trans ((rel_X N b).1 z2).2
          rw [reach N b hi, add_le_add_iff_left, Nat.cast_le] at h4
          have := ih (j + 1) z h4 h3 z4; omega
      rw [← bi]
      rintro ⟨z, z1, z2, z3, z4⟩
      have h0 : en N b (i + 1) < z.1 := by
        by_contra k; exact z3 ((rel_X N b).2 ⟨(show X N b (i + 1) < z.1 from z1).le, not_lt.1 k⟩)
      have h3 : en N b (i + 1) + ((1 : ℕ) : O) ≤ z.1 := by rw [Nat.cast_one]; exact Order.add_one_le_of_lt h0
      have h4 := h3.trans ((rel_X N b).1 z2).2
      rw [reach N b hi, add_le_add_iff_left, Nat.cast_le] at h4
      have := key (b i) 1 z h4 h3 z4; omega

theorem finite_chain (v : W.C) : Finite {x // Ch W v x} := by
  by_contra h
  rw [not_finite_iff_infinite] at h
  have lt : ∀ x y : {x // Ch W v x}, x.1.1 < y.1.1 → RoadFoothillsSteps.ex y.1.1 < RoadFoothillsSteps.ex x.1.1 := fun x y l => by
    have x0 : x.1.1 ≠ 0 := fun h0 => by
      have k : Rel x.1.1 v.1 := x.2.2
      rw [h0] at k; exact not_rel_zero (bot_le.trans_lt (show x.1.1 < v.1 from x.2.1)).ne' k
    obtain ⟨θ, d, hd⟩ := last_exists _ x0
    have k : Rel x.1.1 y.1.1 := (rel_iff hd).2 ⟨l.le, (show y.1.1 < v.1 from y.2.1).le.trans ((rel_iff hd).1 x.2.2).2⟩
    obtain ⟨θ', hθ'⟩ := RoadFoothillsSteps.ex_spec (bot_le.trans_lt l).ne'
    exact (lt_pow (last_lt hθ' y.1.2)).trans_le (chain_step x0 x.1.2 l k)
  have desc : ∀ u : ℕ → O, ¬ ∀ n, u (n + 1) < u n := fun u hu => by
    obtain ⟨m, ⟨n, rfl⟩, hm⟩ := (wellFounded_lt (α := O)).has_min (Set.range u) ⟨_, 0, rfl⟩
    exact hm _ ⟨n + 1, rfl⟩ (hu n)
  let f := Infinite.natEmbedding {x // Ch W v x}
  have : IsTrans {x // Ch W v x} (fun x y => y.1.1 < x.1.1) := ⟨fun _ _ _ h k => k.trans h⟩
  obtain ⟨g, h | h⟩ := exists_increasing_or_nonincreasing_subseq (fun x y : {x // Ch W v x} => y.1.1 < x.1.1) f
  · exact desc (fun n => (f (g n)).1.1) fun n => h n (n + 1) (Nat.lt_succ_self n)
  · refine desc (fun n => RoadFoothillsSteps.ex (f (g n)).1.1) fun n => lt _ _ ((not_lt.1 (h n (n + 1) (Nat.lt_succ_self n))).lt_of_ne fun k => ?_)
    have := g.injective (f.injective (Subtype.ext (Subtype.ext k))); omega

/-- Every chain in which no point reaches more than `B` points further than the next one carries a word with letters `≤ B`. -/
theorem word_of (rfl' : ∀ x, Q x x) (fin : ∀ v : (upto Q κ).C, Finite {x // Ch (upto Q κ) v x}) {v : (upto Q κ).C} {B : ℕ} (h : ∀ x, Ch (upto Q κ) v x → ¬ ∃ y, Nx (upto Q κ) v x y ∧ Al (upto Q κ) x y (B + 1) y) : ∃ (N : ℕ) (w : Fin N → ℕ) (f : Fin N → (upto Q κ).C), Enc v w f ∧ ∀ i, w i ≤ B := by
  classical
  have lt : ∀ x, Ch (upto Q κ) v x → ∃ c ≤ B, Le (upto Q κ) v x c := fun x hx => by
    obtain ⟨y, ⟨y1, y2⟩, hm⟩ := (InvImage.wf (fun y : (upto Q κ).C => y.1) (wellFounded_lt (α := O))).has_min {y | (upto Q κ).lt x y ∧ (upto Q κ).r y v} ⟨v, hx.1, rfl' _⟩
    have ny : Nx (upto Q κ) v x y := ⟨y1, y2, fun ⟨z, z1, z2, z3⟩ => hm z ⟨z1, z3⟩ z2⟩
    have k : ∃ n, ¬ Al (upto Q κ) x y n y := ⟨B + 1, fun k => h x hx ⟨y, ny, k⟩⟩
    have k0 : Nat.find k ≠ 0 := fun e => Nat.find_spec k (by rw [e]; trivial)
    have kB : Nat.find k ≤ B + 1 := Nat.find_min' k fun k => h x hx ⟨y, ny, k⟩
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero k0
    refine ⟨c, by omega, y, ny, not_not.1 (Nat.find_min k (by omega)), ?_⟩
    have := Nat.find_spec k; rwa [hc] at this
  have := fin v
  have := Fintype.ofFinite {x // Ch (upto Q κ) v x}
  let lo : LinearOrder {x // Ch (upto Q κ) v x} := LinearOrder.lift' (fun x => x.1.1) fun x y h => Subtype.ext (Subtype.ext h)
  let g := Fintype.orderIsoFinOfCardEq {x // Ch (upto Q κ) v x} rfl
  refine ⟨_, fun i => (lt (g i).1 (g i).2).choose, fun i => (g i).1, ⟨fun i j => (g.lt_iff_lt (x := i) (y := j)).symm, fun x => ?_, fun i => (lt (g i).1 (g i).2).choose_spec.2⟩,
    fun i => (lt (g i).1 (g i).2).choose_spec.1⟩
  constructor
  · intro hx; exact ⟨g.symm ⟨x, hx⟩, by change x = (g (g.symm ⟨x, hx⟩)).1; rw [g.apply_symm_apply]⟩
  · rintro ⟨i, rfl⟩; exact (g i).2

/-! ### Formulas on words -/

/-- First-order formulas on words. -/
inductive WF : ℕ → Type
  | lt {k} (i j : Fin k) : WF k
  | eq {k} (i j : Fin k) : WF k
  | let' {k} (c : ℕ) (i : Fin k) : WF k
  | neg {k} (φ : WF k) : WF k
  | and {k} (φ ψ : WF k) : WF k
  | ex {k} (φ : WF (k + 1)) : WF k

/-- Truth in the word `w`; variables are positions. -/
def Sat {N : ℕ} (w : Fin N → ℕ) : ∀ {k : ℕ}, WF k → (Fin k → Fin N) → Prop
  | _, .lt i j, p => p i < p j
  | _, .eq i j, p => p i = p j
  | _, .let' c i, p => w (p i) = c
  | _, .neg φ, p => ¬ Sat w φ p
  | _, .and φ ψ, p => Sat w φ p ∧ Sat w ψ p
  | _, .ex φ, p => ∃ a, Sat w φ (Fin.snoc p a : Fin (_ + 1) → Fin N)

/-- First-order formulas in `<`, `=` and `r`. -/
inductive G : ℕ → Type
  | lt {k} (i j : Fin k) : G k
  | eq {k} (i j : Fin k) : G k
  | re {k} (i j : Fin k) : G k
  | neg {k} (φ : G k) : G k
  | and {k} (φ ψ : G k) : G k
  | ex {k} (φ : G (k + 1)) : G k

def GR (A : Str.{1}) : ∀ {k : ℕ}, G k → (Fin k → A.C) → Prop
  | _, .lt i j, z => A.lt (z i) (z j)
  | _, .eq i j, z => z i = z j
  | _, .re i j, z => A.r (z i) (z j)
  | _, .neg φ, z => ¬ GR A φ z
  | _, .and φ ψ, z => GR A φ z ∧ GR A ψ z
  | _, .ex φ, z => ∃ a, GR A φ (Fin.snoc z a : Fin (_ + 1) → A.C)

open FirstOrder in
/-- The same formula in the language `L2`. -/
def toL2 : ∀ {k : ℕ}, G k → L2.BoundedFormula Empty k
  | _, .lt i j => .rel (l := 2) ⟨true, rfl⟩ ![.var (.inr i), .var (.inr j)]
  | _, .eq i j => .equal (.var (.inr i)) (.var (.inr j))
  | _, .re i j => .rel (l := 2) ⟨false, rfl⟩ ![.var (.inr i), .var (.inr j)]
  | _, .neg φ => ∼(toL2 φ)
  | _, .and φ ψ => toL2 φ ⊓ toL2 ψ
  | _, .ex φ => ∃'(toL2 φ)

open FirstOrder in
theorem real_toL2 {A : Str.{1}} : ∀ {k : ℕ} (φ : G k) (z : Fin k → A.C), (toL2 φ).Realize (default : Empty → A.C) z ↔ GR A φ z
  | _, .lt _ _, _ => Iff.rfl
  | _, .eq _ _, _ => Iff.rfl
  | _, .re _ _, _ => Iff.rfl
  | _, .neg φ, z => by rw [toL2, Language.BoundedFormula.realize_not, real_toL2 φ]; rfl
  | _, .and φ ψ, z => by rw [toL2, Language.BoundedFormula.realize_inf, real_toL2 φ, real_toL2 ψ]; rfl
  | _, .ex φ, z => by rw [toL2, Language.BoundedFormula.realize_ex]; exact exists_congr fun a => real_toL2 φ _

/-! ### The translation -/

section tr
variable {A : Str.{1}} {m : ℕ}

def gNx (v x y : Fin m) : G m := .and (.lt x y) (.and (.re y v) (.neg (.ex (.and (.lt x.castSucc (Fin.last m)) (.and (.lt (Fin.last m) y.castSucc) (.re (Fin.last m) v.castSucc))))))

def gAl : ∀ {m : ℕ} (_ : ℕ) (_ _ _ : Fin m), G m
  | _, 0, x, _, _ => .eq x x
  | m, n + 1, x, y, p => .ex (.and (.lt p.castSucc (Fin.last m)) (.and (.re x.castSucc (Fin.last m)) (.and (.neg (.re y.castSucc (Fin.last m)))
      (gAl n x.castSucc y.castSucc (Fin.last m)))))

def gLe (v x : Fin m) (c : ℕ) : G m := .ex (.and (gNx v.castSucc x.castSucc (Fin.last m)) (.and (gAl c x.castSucc (Fin.last m) (Fin.last m)) (.neg (gAl (c + 1) x.castSucc (Fin.last m) (Fin.last m)))))

theorem real_gNx (v x y : Fin m) (z : Fin m → A.C) : GR A (gNx v x y) z ↔ Nx A (z v) (z x) (z y) := by
  simp only [gNx, GR, Nx, Fin.snoc_castSucc, Fin.snoc_last]

theorem real_gAl : ∀ {m : ℕ} (n : ℕ) (x y p : Fin m) (z : Fin m → A.C), GR A (gAl n x y p) z ↔ Al A (z x) (z y) n (z p)
  | _, 0, _, _, _, _ => by simp [gAl, GR, Al]
  | _, n + 1, x, y, p, z => by simp only [gAl, GR, Al, Fin.snoc_castSucc, Fin.snoc_last, real_gAl n]

theorem real_gLe (v x : Fin m) (c : ℕ) (z : Fin m → A.C) : GR A (gLe v x c) z ↔ Le A (z v) (z x) c := by
  simp only [gLe, GR, Le, real_gNx, real_gAl, Fin.snoc_castSucc, Fin.snoc_last]

/-- The variable `0` is `v`; quantifiers run over the chain of `v`. -/
def tr : ∀ {k : ℕ}, WF k → G (k + 1)
  | _, .lt i j => .lt i.succ j.succ
  | _, .eq i j => .eq i.succ j.succ
  | _, .let' c i => gLe 0 i.succ c
  | _, .neg φ => .neg (tr φ)
  | _, .and φ ψ => .and (tr φ) (tr ψ)
  | k, .ex φ => .ex (.and (.and (.lt (Fin.last (k + 1)) 0) (.re (Fin.last (k + 1)) 0)) (tr φ))

/-- No point of the chain of `v` reaches more than `B` points further than the next one. -/
def good (B : ℕ) : G 1 := .neg (.ex (.and (.and (.lt 1 0) (.re 1 0)) (.ex (.and (gNx 0 1 2) (gAl (B + 1) 1 2 2)))))

/-- "Some point carries a word with letters `≤ B` that satisfies `φ`." -/
def star (B : ℕ) (φ : WF 0) : G 0 := .ex (.and (good B) (tr φ))
end tr

theorem real_tr {v : (upto Q κ).C} {N : ℕ} {w : Fin N → ℕ} {f : Fin N → (upto Q κ).C} (h : Enc v w f) :
    ∀ {k : ℕ} (φ : WF k) (p : Fin k → Fin N), GR (upto Q κ) (tr φ) (Fin.cons v (f ∘ p) : Fin (k + 1) → (upto Q κ).C) ↔ Sat w φ p
  | _, .lt i j, p => by simp only [tr, GR, Fin.cons_succ, Function.comp, Sat]; exact (h.1 _ _).symm
  | _, .eq i j, p => by
      simp only [tr, GR, Fin.cons_succ, Function.comp, Sat]
      refine ⟨fun e => ?_, fun e => by rw [e]⟩
      rcases lt_trichotomy (p i) (p j) with l | l | l
      · have := (h.1 _ _).1 l; rw [e] at this; exact absurd this (lt_irrefl (f (p j)).1)
      · exact l
      · have := (h.1 _ _).1 l; rw [e] at this; exact absurd this (lt_irrefl (f (p j)).1)
  | _, .let' c i, p => by
      simp only [tr, real_gLe, Fin.cons_succ, Fin.cons_zero, Function.comp, Sat]
      exact ⟨fun k => le_unique (h.2.2 _) k, fun e => by rw [← e]; exact h.2.2 _⟩
  | _, .neg φ, p => not_congr (real_tr h φ p)
  | _, .and φ ψ, p => and_congr (real_tr h φ p) (real_tr h ψ p)
  | k, .ex φ, p => by
      have e : ∀ a, (Fin.snoc (Fin.cons v (f ∘ p) : Fin (k + 1) → (upto Q κ).C) (f a) : Fin (k + 1 + 1) → (upto Q κ).C) = Fin.cons v (f ∘ (Fin.snoc p a : Fin (k + 1) → Fin N)) := fun a => by
        rw [← Fin.cons_snoc_eq_snoc_cons, Fin.comp_snoc]
      have e0 : ∀ a : (upto Q κ).C, (Fin.snoc (Fin.cons v (f ∘ p) : Fin (k + 1) → (upto Q κ).C) a : Fin (k + 1 + 1) → (upto Q κ).C) 0 = v := fun a =>
        (Fin.snoc_castSucc (α := fun _ => (upto Q κ).C) a (Fin.cons v (f ∘ p) : Fin (k + 1) → (upto Q κ).C) 0)
      simp only [tr, GR, Sat, Fin.snoc_last, e0]
      constructor
      · rintro ⟨x, hx, h2⟩
        obtain ⟨a, rfl⟩ := (h.2.1 x).1 hx
        rw [e] at h2; exact ⟨a, (real_tr h φ _).1 h2⟩
      · rintro ⟨a, ha⟩; exact ⟨f a, (h.2.1 _).2 ⟨a, rfl⟩, by rw [e]; exact (real_tr h φ _).2 ha⟩

theorem real_good (B : ℕ) (z : Fin 1 → (upto Q κ).C) : GR (upto Q κ) (good B) z ↔ ∀ x, Ch (upto Q κ) (z 0) x → ¬ ∃ y, Nx (upto Q κ) (z 0) x y ∧ Al (upto Q κ) x y (B + 1) y := by
  have a1 : ∀ x : (upto Q κ).C, (Fin.snoc z x : Fin 2 → (upto Q κ).C) 0 = z 0 := fun _ => rfl
  have a2 : ∀ x : (upto Q κ).C, (Fin.snoc z x : Fin 2 → (upto Q κ).C) 1 = x := fun _ => rfl
  have b0 : ∀ x y : (upto Q κ).C, (Fin.snoc (Fin.snoc z x : Fin 2 → (upto Q κ).C) y : Fin 3 → (upto Q κ).C) 0 = z 0 := fun _ _ => rfl
  have b1 : ∀ x y : (upto Q κ).C, (Fin.snoc (Fin.snoc z x : Fin 2 → (upto Q κ).C) y : Fin 3 → (upto Q κ).C) 1 = x := fun _ _ => rfl
  have b2 : ∀ x y : (upto Q κ).C, (Fin.snoc (Fin.snoc z x : Fin 2 → (upto Q κ).C) y : Fin 3 → (upto Q κ).C) 2 = y := fun _ _ => rfl
  simp only [good, GR, real_gNx, real_gAl, a1, a2, b0, b1, b2, Ch, not_exists, not_and]

/-- **The translation works in every `(κ, <, Q)`** in which `Q` is reflexive, only finitely many points before `v` reach `v`, for each `v`, and every
finite word is carried by some point. Nothing else is asked of `Q`. -/
theorem star_iff' (rfl' : ∀ x, Q x x) (fin : ∀ v : (upto Q κ).C, Finite {x // Ch (upto Q κ) v x})
    (all : ∀ (N : ℕ) (w : Fin N → ℕ), ∃ (v : (upto Q κ).C) (f : Fin N → (upto Q κ).C), Enc v w f) (B : ℕ) (φ : WF 0) :
    (∃ (N : ℕ) (w : Fin N → ℕ), (∀ i, w i ≤ B) ∧ Sat w φ default) ↔ GR (upto Q κ) (star B φ) default := by
  have e : ∀ {N : ℕ} (v : (upto Q κ).C) (f : Fin N → (upto Q κ).C),
      (Fin.snoc (default : Fin 0 → (upto Q κ).C) v : Fin 1 → (upto Q κ).C) = Fin.cons v (f ∘ (default : Fin 0 → Fin N)) := fun v f => by
    funext i; obtain rfl : i = 0 := Fin.ext (by omega); rfl
  constructor
  · rintro ⟨N, w, hw, h⟩
    obtain ⟨v, f, hf⟩ := all N w
    refine ⟨v, (real_good B _).2 fun x hx => ?_, by rw [e v f]; exact (real_tr hf φ _).2 h⟩
    obtain ⟨i, rfl⟩ := (hf.2.1 x).1 hx
    rintro ⟨y, h1, h2⟩
    obtain ⟨y', h1', -, h3⟩ := hf.2.2 i
    obtain rfl := nx_unique h1 h1'
    exact h3 (h2.le (Nat.succ_le_succ (hw i)))
  · rintro ⟨v, h1, h2⟩
    obtain ⟨N, w, f, hf, hw⟩ := word_of rfl' fin ((real_good B _).1 h1)
    rw [e v f] at h2
    exact ⟨N, w, hw, (real_tr hf φ _).1 h2⟩

open FirstOrder in
/-- The same with the formula in `L2`. -/
theorem translation' (rfl' : ∀ x, Q x x) (fin : ∀ v : (upto Q κ).C, Finite {x // Ch (upto Q κ) v x})
    (all : ∀ (N : ℕ) (w : Fin N → ℕ), ∃ (v : (upto Q κ).C) (f : Fin N → (upto Q κ).C), Enc v w f) (B : ℕ) (φ : WF 0) :
    (∃ (N : ℕ) (w : Fin N → ℕ), (∀ i, w i ≤ B) ∧ Sat w φ default) ↔ (upto Q κ).C ⊨ toL2 (star B φ) := by
  rw [star_iff' rfl' fin all, ← real_toL2]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

/-- The translation, for `(ε₀, <, Rel)`. -/
theorem star_iff (B : ℕ) (φ : WF 0) : (∃ (N : ℕ) (w : Fin N → ℕ), (∀ i, w i ≤ B) ∧ Sat w φ default) ↔ GR W (star B φ) default :=
  star_iff' (fun _ => .inl rfl) finite_chain (fun _ w => exists_enc w) B φ

open FirstOrder in
/-- **Chains carry words.** Let `R` be `≤₁` over the order alone. A first-order sentence `φ` about words is true in some finite word with letters `≤ B`
iff the first-order sentence `star B φ` in `<` and `≤₁` is true in `(ε₀, <, ≤₁)`. -/
theorem translation {R : O → O → Prop} (h : ResP (fun _ _ _ => False) R) (B : ℕ) (φ : WF 0) :
    (∃ (N : ℕ) (w : Fin N → ℕ), (∀ i, w i ≤ B) ∧ Sat w φ default) ↔ (upto R ε₀).C ⊨ toL2 (star B φ) := by
  have i : Iso (upto R ε₀) W := ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl, fun x y => rule h y.2⟩
  rw [star_iff, sentence_iff (i.same _) _ le_rfl, ← real_toL2]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

#print axioms ee_tower
#print axioms only
#print axioms reach
#print axioms translation
#print axioms translation'
end LogicUnity.CrossRepo.RoadFoothillsWords
