/-! ## Where the longer child gets down to the length of the shorter one -/

theorem completed_long (P : Pat) : P.length ≤ (completed P).length := by
  have : ∀ is : List ℕ, ∀ X : Pat, (∀ i ∈ is, i < X.length) → X.length ≤ (is.foldl (fun X i => fullcomp X (i+1)) X).length := by
    intro is
    induction is with
    | nil => exact fun _ _ => le_rfl
    | cons i is ih =>
      intro X h
      have l := RawStableSweep.full_length (P:=X) (h i List.mem_cons_self)
      have le : X.length ≤ (fullcomp X (i+1)).length := by omega
      exact le.trans (ih _ fun j m => (h j (List.mem_cons_of_mem _ m)).trans_le le)
  exact this _ P fun i m => by simpa using (List.mem_filter.mp m).1
theorem zero_two (c : Raw.case P = .zero) : P.length = 2 := by
  by_contra q
  unfold Raw.case at c
  rw [if_neg q] at c
  split at c
  · cases c
  unfold kind at c
  rw [if_neg q] at c
  split at c
  · cases c
  split at c
  · cases c
  split at c <;> cases c
theorem gate_prefix (v : Valid P) (s : Stable P) (r : Ranked P) (d : D <+: P) (two : 2 ≤ D.length) : Gate D.length P D := by
  have h := (ranked_iff_acc v).mp r
  clear r
  induction h with
  | intro P _ ih =>
    by_cases l : D.length = P.length
    · exact d.eq_of_length l ▸ .here rfl
    have le := d.length_le
    have g : D <+: P.dropLast := List.prefix_of_prefix_length_le d (List.dropLast_prefix P) (by rw [List.length_dropLast]; omega)
    have nz : Raw.case P ≠ .zero := fun c => by
      exact absurd (zero_two c) (by omega)
    have ex : ∃ i Q, rawStep P i = some Q := by
      obtain ⟨Q,e,_⟩ := required_valid_call v (i:=0) (by cases c : Raw.case P <;> simp_all [CheckedRawCallOrder.needs])
      exact ⟨0,Q,e⟩
    exact .step (by omega) ex fun i Q e => ih Q ⟨i,e⟩ (raw_call_valid v e) (raw_stable v s ⟨i,e⟩) (g.trans (RawStablePrefixAccess.stable_step_prefix v s ⟨i,e⟩))
/-- The first rows of the completed form, as many as `P` has. -/
def cut (P : Pat) : Pat := (completed P).take P.length
/-- **Two cases, and no other.** `E` is unstable and a prefix of `F`, and no unstable limit tape is below `F`. Then `F` gets down to `E` itself, by taking rows away, or to the first rows of the completed form of `E`. -/
theorem gate_two : ∀ (N : ℕ) {F : Pat}, F.length ≤ N → Valid F → Ranked F → Tame F → Valid E → ¬ Stable E → E <+: F → Gate E.length F E ∨ Gate E.length F (cut E)
  | 0,F,l,v,_,_,_,_,_ => by have := v.base_len; omega
  | N+1,F,l,v,r,t,vE,u,p => by
    by_cases q : E.length = F.length
    · exact .inl (p.eq_of_length q ▸ .here rfl)
    have le := p.length_le
    have uF : ¬ Stable F := fun s => u (stable_prefix v s p)
    have p' : E <+: F.dropLast := List.prefix_of_prefix_length_le p (List.dropLast_prefix F) (by rw [List.length_dropLast]; omega)
    have down (c : Raw.case F = .del ∨ Raw.case F = .successor) : Gate E.length F E ∨ Gate E.length F (cut E) := by
      have e : rawStep F 0 = some F.dropLast := by rcases c with c|c <;> simp [rawStep,c]
      have w : Reaches F F.dropLast := .call ⟨0,e⟩
      have one : ∀ i Q, rawStep F i = some Q → Q = F.dropLast := fun i Q h => by
        rcases c with c|c <;> · simp [rawStep,c] at h; exact h.2.symm
      exact (gate_two N (by rw [List.length_dropLast]; omega) (raw_call_valid v e) (w.ranked r) (t.step w) vE u p').imp
        (fun g => .step (by omega) ⟨0,_,e⟩ fun i Q h => one i Q h ▸ g) fun g => .step (by omega) ⟨0,_,e⟩ fun i Q h => one i Q h ▸ g
    cases c : Raw.case F with
    | zero => exact absurd (case_zero_stable v c) uF
    | limit => exact absurd (t F (.refl _) c) uF
    | del => exact down (.inl c)
    | successor => exact down (.inr c)
    | M =>
      obtain ⟨X,m⟩ := M_exists c
      have e : rawStep F 0 = some X := by simp [rawStep,c,m]
      have w : Reaches F X := .call ⟨0,e⟩
      have b := M_begin vE p (by omega) m
      have cl : (cut E).length = E.length := by rw [cut,List.length_take,Nat.min_eq_left (completed_long E)]
      have pc : cut E <+: X := (List.take_prefix _ _).trans b
      have g := gate_prefix (raw_call_valid v e) (RawStableSweep.M_stabilizes v m) (w.ranked r) pc (by rw [cl]; have := vE.base_len; omega)
      rw [cl] at g
      exact .inr (.step (by omega) ⟨0,_,e⟩ fun i Q h => by simp [rawStep,c,m] at h; exact h.2 ▸ g)

/-! ## One limit tape -/

/-- For a limit tape the scan is right if and only if it is right between any two children. -/
theorem fit_children {K : ℕ → Pat} (c : Raw.case L = .limit) (r : Ranked L) (kid : ∀ m, rawStep L m = some (K m)) : Fit L ↔ ∀ m n, Cross (K m) (K n) := by
  rw [fit_cross,and_iff_right r]
  constructor
  · intro h m n xs ys a b n1 n2
    have := h (m::xs) (n::ys) a b (n1.cons (kid m)) (n2.cons (kid n))
    rwa [scan₂_both rfl (kid m) (kid n),scan₂_both rfl (kid n) (kid m)] at this
  · intro h xs ys a b n1 n2
    cases xs with
    | nil => have := n1.nil.1; rw [c] at this; cases this
    | cons m xs =>
      cases ys with
      | nil => have := n2.nil.1; rw [c] at this; cases this
      | cons n ys =>
        obtain ⟨A,e1,n1⟩ := n1.tail
        obtain ⟨B,e2,n2⟩ := n2.tail
        obtain rfl := Option.some.inj ((kid m).symm.trans e1)
        obtain rfl := Option.some.inj ((kid n).symm.trans e2)
        rw [scan₂_both rfl (kid m) (kid n),scan₂_both rfl (kid n) (kid m)]
        exact h m n xs ys a b n1 n2
/-- **The exact condition at a limit tape** with the children `K m`: the scan is right for `L` if and only if it is right for each child and, for `m < n`, between `K m` and the tape `V m n` with as many rows below `K n`,
and one of the ranks of `K m`, `K n` is at most that of `V m n`. -/
theorem limit_fit {K : ℕ → Pat} {V : ℕ → ℕ → Pat} {x : ℕ → O} {z : ℕ → ℕ → O} (c : Raw.case L = .limit) (r : Ranked L) (kid : ∀ m, rawStep L m = some (K m)) (rk : ∀ m, HasRankRaw (K m) (x m))
    (g : ∀ m n, m < n → Gate (K m).length (K n) (V m n)) (rv : ∀ m n, m < n → HasRankRaw (V m n) (z m n)) :
    Fit L ↔ (∀ m, Fit (K m)) ∧ ∀ m n, m < n → (x m ≤ z m n ∨ x n ≤ z m n) ∧ Cross (K m) (V m n) := by
  rw [fit_children c r kid]
  constructor
  · exact fun h => ⟨fun m => fit_cross.mpr ⟨⟨_,rk m⟩,h m m⟩,fun m n l => (cross_iff rfl (g m n l) (rk m) (rk n) (rv m n l)).mp (h m n)⟩
  · rintro ⟨h1,h2⟩ m n
    rcases lt_trichotomy m n with l|rfl|l
    · exact (cross_iff rfl (g m n l) (rk m) (rk n) (rv m n l)).mpr (h2 m n l)
    · exact (fit_cross.mp (h1 m)).2
    · exact ((cross_iff rfl (g n m l) (rk n) (rk m) (rv n m l)).mpr (h2 n m l)).symm
