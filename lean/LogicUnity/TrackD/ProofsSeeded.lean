import LogicUnity.TrackD.Targets

/-!
# LogicUnity.TrackD.ProofsSeeded

Track D, round 1 (notes D-R01): the first kill-test for D-I.  All statements are about
seeded tables on `Fin N`, i.e. operations with `a * 1 = a + 1 (mod N)`.

* `rd_seeded_eq_succ` — right self-distributivity leaves exactly one table, `a * b = a + 1`.
* `no_two_sided` — no seeded table with `N ≥ 2` is left and right self-distributive.
* `ld_rightId_impossible` — left self-distributivity with a right identity `a * 0 = a`
  is impossible for `N ≥ 2` (it forces idempotence).  Hence `target_twoSidedLD_impossible`
  holds, but without using right distributivity: the hypothesis `a * 0 = a` of that target
  excludes the Laver tables, in which `a * 0 = 0`.
* `target_medial_flat` — a medial seeded table with right identity is addition.
* `medial_column_zero`, `medial_determined` — without the identity, a medial seeded table
  is determined by its column `0`.
* `IsFlat` (left translation commutes with successor) holds for the three neighbouring
  classes and fails for every left self-distributive seeded table with `N ≥ 2`
  (`ld_not_flat`); the Laver tables `A₁`, `A₂` are given as witnesses that the class is
  not empty.
-/

namespace LogicUnity.TrackD

variable {N : ℕ} {hpos : 0 < N}

/-- Successor on `Fin N`. -/
def S (hpos : 0 < N) (a : Fin N) : Fin N := ⟨(a.val + 1) % N, Nat.mod_lt _ hpos⟩

def zero (hpos : 0 < N) : Fin N := ⟨0, hpos⟩

def one (hpos : 0 < N) : Fin N := ⟨1 % N, Nat.mod_lt _ hpos⟩

theorem seed_eq (T : SeededTable N hpos) (a : Fin N) : T.op a (one hpos) = S hpos a := T.seed a

theorem S_zero : S hpos (zero hpos) = one hpos := by
  ext; simp [S, zero, one]

theorem iter_val (a : Fin N) (k : ℕ) : ((S hpos)^[k] a).val = (a.val + k) % N := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt a.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    show (((S hpos)^[k] a).val + 1) % N = _
    rw [ih, Nat.mod_add_mod]; rfl

theorem reach (a b : Fin N) : ∃ k, (S hpos)^[k] a = b := by
  refine ⟨b.val + (N - a.val), ?_⟩
  ext
  rw [iter_val]
  have h : a.val + (b.val + (N - a.val)) = b.val + N := by have := a.isLt; omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]

theorem iter_N (a : Fin N) : (S hpos)^[N] a = a := by
  ext; rw [iter_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

/-- Induction around the cycle. -/
theorem cyc_ind {Q : Fin N → Prop} (x₀ : Fin N) (h0 : Q x₀) (hs : ∀ b, Q b → Q (S hpos b)) :
    ∀ b, Q b := by
  intro b
  obtain ⟨k, rfl⟩ := reach (hpos := hpos) x₀ b
  induction k with
  | zero => simpa using h0
  | succ k ih => rw [Function.iterate_succ_apply']; exact hs _ ih

/-- Induction around the cycle, downwards. -/
theorem cyc_ind_down {Q : Fin N → Prop} (x₀ : Fin N) (h0 : Q x₀)
    (hs : ∀ b, Q (S hpos b) → Q b) : ∀ b, Q b := by
  have key : ∀ k b, Q ((S hpos)^[k] b) → Q b := by
    intro k
    induction k with
    | zero => intro b h; simpa using h
    | succ k ih =>
      intro b h
      rw [Function.iterate_succ_apply] at h
      exact hs b (ih _ h)
  intro b
  obtain ⟨k, hk⟩ := reach (hpos := hpos) b x₀
  exact key k b (hk ▸ h0)

theorem S_surjective (b : Fin N) : ∃ a, S hpos a = b := by
  refine ⟨(S hpos)^[N - 1] b, ?_⟩
  rw [← Function.iterate_succ_apply' (S hpos)]
  have : (N - 1).succ = N := by omega
  rw [this, iter_N]

theorem S_injective {a b : Fin N} (h : S hpos a = S hpos b) : a = b := by
  have key : ∀ x : Fin N, (S hpos)^[N - 1] (S hpos x) = x := fun x => by
    rw [← Function.iterate_succ_apply (S hpos)]
    have : (N - 1).succ = N := by omega
    rw [this, iter_N]
  rw [← key a, ← key b, h]

theorem S_ne (hN : 2 ≤ N) (x : Fin N) : S hpos x ≠ x := by
  intro h
  have hv : (x.val + 1) % N = x.val := congrArg Fin.val h
  rcases Nat.lt_or_ge (x.val + 1) N with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · have h2 : x.val + 1 = N := by have := x.isLt; omega
    rw [h2, Nat.mod_self] at hv; omega

/-! ### Right self-distributivity -/

theorem rd_diag (T : SeededTable N hpos) (hrd : IsRightDistributive T.op) (a b : Fin N) :
    T.op (S hpos a) (S hpos b) = S hpos (T.op a b) := by
  have h := hrd a b (one hpos)
  simp only [seed_eq] at h
  exact h.symm

/-- **Right self-distributivity is flat**: the only right self-distributive seeded table
is `a * b = a + 1`. -/
theorem rd_seeded_eq_succ (T : SeededTable N hpos) (hrd : IsRightDistributive T.op) :
    ∀ a b, T.op a b = S hpos a := by
  intro a b
  revert a
  refine cyc_ind (hpos := hpos) (Q := fun b => ∀ a, T.op a b = S hpos a) (one hpos)
    (fun a => seed_eq T a) ?_ b
  intro b ih a
  obtain ⟨a', rfl⟩ := S_surjective (hpos := hpos) a
  rw [rd_diag T hrd, ih]

/-- The table `a * b = a + 1`. -/
def succTable (hpos : 0 < N) : SeededTable N hpos := ⟨fun a _ => S hpos a, fun _ => rfl⟩

theorem succTable_rd : IsRightDistributive (succTable hpos).op := fun _ _ _ => rfl

theorem succTable_medial : IsMedial (succTable hpos).op := fun _ _ _ _ => rfl

/-- **No two-sided self-distributive seeded table** for `N ≥ 2`, with no further
hypothesis. -/
theorem no_two_sided (hN : 2 ≤ N) (T : SeededTable N hpos) :
    ¬ (IsLeftDistributive T.op ∧ IsRightDistributive T.op) := by
  rintro ⟨hld, hrd⟩
  have e := rd_seeded_eq_succ T hrd
  have h := hld (zero hpos) (zero hpos) (zero hpos)
  simp only [e] at h
  exact S_ne hN _ h.symm

/-! ### Left self-distributivity with a right identity -/

theorem ld_rightId_idempotent (T : SeededTable N hpos) (hld : IsLeftDistributive T.op)
    (hz : ∀ a, T.op a (zero hpos) = a) : IsIdempotent T.op := by
  intro a
  have h := hld a (zero hpos) (zero hpos)
  rw [hz (zero hpos), hz a] at h
  exact h.symm

/-- Left self-distributivity, the seed and a right identity are incompatible. -/
theorem ld_rightId_impossible (hN : 2 ≤ N) (T : SeededTable N hpos)
    (hz : ∀ a, T.op a (zero hpos) = a) : ¬ IsLeftDistributive T.op := fun hld =>
  no_idempotent_cyclic_table hpos hN T (ld_rightId_idempotent T hld hz)

/-- The supervisor's target holds — already for `N ≥ 2` and without right
distributivity. -/
theorem target_twoSidedLD_impossible : Target_TwoSidedLD_Impossible := by
  intro N hpos hN T hz h
  exact ld_rightId_impossible (by omega) T hz h.1

/-! ### The medial law -/

section medial

variable (T : SeededTable N hpos) (hm : IsMedial T.op)

include hm in
/-- Without any identity: column `b + 1` is column `b` read along column `0`. -/
theorem medial_column_zero (a b : Fin N) :
    S hpos (T.op a b) = T.op (T.op a (zero hpos)) (S hpos b) := by
  have h := hm a b (zero hpos) (one hpos)
  simp only [seed_eq, S_zero] at h
  exact h

variable (hz : ∀ a, T.op a (zero hpos) = a)

include hm hz in
theorem medial_left_succ (a c : Fin N) : T.op (S hpos a) c = S hpos (T.op a c) := by
  have h := hm a (one hpos) c (zero hpos)
  rw [hz c, hz (one hpos)] at h
  simp only [seed_eq] at h
  exact h

include hm hz in
theorem medial_row_zero (c : Fin N) : T.op (zero hpos) c = c := by
  refine cyc_ind (hpos := hpos) (Q := fun c => T.op (zero hpos) c = c) (zero hpos) (hz _) ?_ c
  intro c ih
  have h := hm (zero hpos) (zero hpos) c (one hpos)
  rw [hz (zero hpos), ih] at h
  simp only [seed_eq, S_zero] at h
  exact h

end medial

/-- **The medial law with a right identity is flat**: the table is addition. -/
theorem target_medial_flat : Target_Medial_Flat := by
  intro N hpos _ T hz hm a b
  revert b
  refine cyc_ind (hpos := hpos) (Q := fun a => ∀ b : Fin N, (T.op a b).val = (a.val + b.val) % N)
    (zero hpos) ?_ ?_ a
  · intro b
    rw [medial_row_zero T hm hz]
    simp [zero, Nat.mod_eq_of_lt b.isLt]
  · intro a ih b
    rw [medial_left_succ T hm hz]
    show ((T.op a b).val + 1) % N = ((a.val + 1) % N + b.val) % N
    rw [ih b, Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1; omega

/-- A medial seeded table is determined by its column `0`. -/
theorem medial_determined (T T' : SeededTable N hpos) (hm : IsMedial T.op) (hm' : IsMedial T'.op)
    (h0 : ∀ a, T.op a (zero hpos) = T'.op a (zero hpos)) : ∀ a b, T.op a b = T'.op a b := by
  intro a b
  revert a
  refine cyc_ind_down (hpos := hpos) (Q := fun b => ∀ a, T.op a b = T'.op a b) (one hpos)
    (fun a => by rw [seed_eq, seed_eq]) ?_ b
  intro b ih a
  apply S_injective (hpos := hpos)
  rw [medial_column_zero T hm, medial_column_zero T' hm', ih, h0]

/-! ### Flatness -/

/-- A seeded table is *flat* when left translation commutes with successor:
`(a + 1) * b = a * b + 1`, i.e. `a * b = a + h b` for one function `h`. -/
def IsFlat (T : SeededTable N hpos) : Prop := ∀ a b, T.op (S hpos a) b = S hpos (T.op a b)

theorem flat_of_rd (T : SeededTable N hpos) (hrd : IsRightDistributive T.op) : IsFlat T := by
  intro a b
  rw [rd_seeded_eq_succ T hrd, rd_seeded_eq_succ T hrd]

theorem flat_of_medial_rightId (T : SeededTable N hpos) (hm : IsMedial T.op)
    (hz : ∀ a, T.op a (zero hpos) = a) : IsFlat T := medial_left_succ T hm hz

theorem flat_of_assoc_rightId (hN : 2 ≤ N) (T : SeededTable N hpos) (ha : IsAssociative T.op)
    (hz : ∀ a, T.op a (zero hpos) = a) : IsFlat T := by
  have h := associative_cyclic_table_is_add hpos hN T ha hz
  intro a b
  ext
  rw [h (S hpos a) b]
  show ((a.val + 1) % N + b.val) % N = ((T.op a b).val + 1) % N
  rw [h a b, Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1; omega

theorem flat_iter (T : SeededTable N hpos) (hf : IsFlat T) (a b : Fin N) (k : ℕ) :
    T.op ((S hpos)^[k] a) b = (S hpos)^[k] (T.op a b) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, ih]

/-- **Left self-distributive seeded tables are never flat** (`N ≥ 2`). -/
theorem ld_not_flat (hN : 2 ≤ N) (T : SeededTable N hpos) (hld : IsLeftDistributive T.op) :
    ¬ IsFlat T := by
  intro hf
  have i1 : ∀ a b, T.op a (S hpos b) = T.op (T.op a b) (S hpos a) := by
    intro a b
    have h := hld a b (one hpos)
    simp only [seed_eq] at h
    exact h
  have i2 : ∀ a b, T.op a (S hpos b) = T.op (T.op a b) (S hpos (S hpos a)) := by
    intro a b
    have h := i1 (S hpos a) b
    rw [hf, hf, hf] at h
    exact S_injective h
  have diag : ∀ y, T.op y y = T.op y (S hpos y) := by
    intro y
    obtain ⟨a, rfl⟩ := S_surjective (hpos := hpos) y
    have h1 := i1 a (one hpos)
    have h2 := i2 a (one hpos)
    rw [seed_eq] at h1 h2
    exact h1.symm.trans h2
  have all : ∀ a y, T.op a y = T.op a (S hpos y) := by
    intro a y
    obtain ⟨k, rfl⟩ := reach (hpos := hpos) y a
    rw [flat_iter T hf, flat_iter T hf, diag]
  have const : ∀ a b, T.op a b = S hpos a := by
    intro a
    refine cyc_ind (hpos := hpos) (one hpos) (seed_eq T a) ?_
    intro b ih
    rw [← all]; exact ih
  have h := hld (zero hpos) (zero hpos) (zero hpos)
  simp only [const] at h
  exact S_ne hN _ h.symm

/-! ### Witnesses: the Laver tables `A₁` and `A₂` are seeded and left self-distributive -/

def laver2op : Fin 2 → Fin 2 → Fin 2
  | 0, b => b
  | 1, _ => 0

def laver2 : SeededTable 2 (by decide) := ⟨laver2op, by decide⟩

theorem laver2_ld : IsLeftDistributive laver2.op := by
  unfold IsLeftDistributive; decide

def laver4op : Fin 4 → Fin 4 → Fin 4
  | 0, b => b
  | 1, 1 => 2
  | 1, 3 => 2
  | 1, _ => 0
  | 2, 1 => 3
  | 2, 3 => 3
  | 2, _ => 0
  | 3, _ => 0

def laver4 : SeededTable 4 (by decide) := ⟨laver4op, by decide⟩

theorem laver4_ld : IsLeftDistributive laver4.op := by
  unfold IsLeftDistributive; decide

theorem laver4_not_flat : ¬ IsFlat laver4 := ld_not_flat (by decide) laver4 laver4_ld

end LogicUnity.TrackD

#print axioms LogicUnity.TrackD.rd_seeded_eq_succ
#print axioms LogicUnity.TrackD.no_two_sided
#print axioms LogicUnity.TrackD.target_twoSidedLD_impossible
#print axioms LogicUnity.TrackD.target_medial_flat
#print axioms LogicUnity.TrackD.medial_determined
#print axioms LogicUnity.TrackD.ld_not_flat
#print axioms LogicUnity.TrackD.laver4_ld
