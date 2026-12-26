import LogicUnity.CrossRepo.RoadCrossRootFoothillKinds

/-!
# Which leaves may pass which points

Systems of `RoadFootReachMono`: one row, the last leaf is changed, raised copies. A rule `Ok` says which
points a leaf may pass. Let `E i v` hold if a leaf of kind `i + 1` (which becomes a point of kind `i`)
may pass points of kind `v`.

* `acyclic_wf`: **if `E` has no cycle, all runs end**, whatever the leaves do within `E`; smaller kinds
  may be passed as well.
* `tab_wf`, `tab_loop`: for tables, with greatest reach and with free choice: without a cycle all runs
  end; if a leaf may pass what it becomes, some run does not. (Cycles of length two or more: open.)

*Proof of the first.* Number the kinds so that `lv i < lv v` if `E i v`. A point of kind `k` is written as

  `N (a₀ a₁ … a₍k₋₁₎ (lv k)(contents))`,

`N` a kind above all numbers, `aᵢ` a leaf of kind `lv i + 1`; a leaf of kind `k` is written without the
last part. When a leaf of kind `i + 1` moves, the leaf `aᵢ` moves, and passes all that it should; what
remains is exactly what a point of kind `i` needs. So each call is a chain of calls of a system in which
no leaf passes a point of smaller kind (`code_step`), and there all runs end (`FoothillKinds.free_wf`).
-/

namespace LogicUnity.FoothillTables
open Relation LogicUnity.CrossRepo.RoadFootReachMono LogicUnity.CrossRepo.RoadFootReachMono.F
  LogicUnity.FoothillKinds

section code
variable (lv : ℕ → ℕ) (N : ℕ)

/-- The leaves in reserve. -/
def rs : ℕ → F | 0 => nil | i + 1 => pt (rs i) (lv i + 1) nil
/-- The code of a forest. -/
def co : F → F
  | nil => nil
  | pt S k nil => pt (co S) N (rs lv k)
  | pt S k (pt T l X) => pt (co S) N (pt (rs lv k) (lv k) (co (pt T l X)))
theorem co_leaf (S k) : co lv N (pt S k nil) = pt (co lv N S) N (rs lv k) := by rw [co]
theorem co_pt (S k) {X : F} (h : X ≠ nil) :
    co lv N (pt S k X) = pt (co lv N S) N (pt (rs lv k) (lv k) (co lv N X)) := by
  cases X with
  | nil => exact absurd rfl h
  | pt => rw [co]
/-- The code of a path. -/
def cc : Ctx → Ctx
  | [] => []
  | (P, k) :: C => (rs lv k, lv k) :: (co lv N P, N) :: cc C
theorem cc_app (A B : Ctx) : cc lv N (A ++ B) = cc lv N A ++ cc lv N B := by
  induction A with
  | nil => rfl
  | cons f A ih => simp [cc, ih]
theorem co_plug : ∀ (C : Ctx) {X : F}, X ≠ nil → co lv N (plug C X) = plug (cc lv N C) (co lv N X)
  | [], _, _ => rfl
  | (P, k) :: C, X, h => by
    show co lv N (plug C (pt P k X)) = _
    rw [co_plug C (by simp), co_pt _ _ _ _ h]; rfl

local notation:50 a " ⟶* " b => ReflTransGen (Step (Free Set.univ)) a b
theorem exU (i C) : ∃ A B, C = A ++ B ∧ Free Set.univ i A B := ⟨[], C, rfl, .inl rfl⟩

/-- An empty point may as well have been written as a point with empty contents. -/
theorem co_le (C : Ctx) (S k) (X : F) :
    plug C (pt (co lv N S) N (pt (rs lv k) (lv k) (co lv N X))) ⟶* plug C (co lv N (pt S k X)) := by
  cases X with
  | nil =>
    rw [co_leaf]
    exact (erase' exU ((co lv N S, N) :: C) _ _ _).tail (rem' exU ((co lv N S, N) :: C) _ _)
  | pt T l Y => rw [co_pt lv N S k (show pt T l Y ≠ nil by simp)]

/-- The leaf in reserve does what the leaf does. -/
theorem it_le (S i) (A C : Ctx) : ∀ n,
    plug C (pt (co lv N S) N (it (rs lv i) (lv i) ((co lv N S, N) :: cc lv N A) n)) ⟶*
      plug C (co lv N (it S i A n))
  | 0 => (erase' exU C _ _ _).tail (rem' exU C _ _)
  | n + 1 => by
    show plug C (pt (co lv N S) N (pt (rs lv i) (lv i) (plug (cc lv N A) (pt (co lv N S) N _)))) ⟶*
      plug C (co lv N (pt S i (plug A (it S i A n))))
    refine ReflTransGen.trans ?_ (co_le lv N C S i _)
    have h := it_le S i A (cc lv N A ++ (rs lv i, lv i) :: (co lv N S, N) :: C) n
    rw [plug_app, plug_app] at h
    by_cases e : it S i A n = nil
    · refine ReflTransGen.trans h ?_
      rw [e]
      show plug C (pt (co lv N S) N (pt (rs lv i) (lv i) (plug (cc lv N A) nil))) ⟶* _
      cases A with
      | nil => exact .refl
      | cons f A =>
        -- the innermost point of the path has become a leaf
        obtain ⟨P, k⟩ := f
        have q := co_le lv N (cc lv N A ++ (rs lv i, lv i) :: (co lv N S, N) :: C) P k nil
        rw [plug_app, plug_app, ← co_plug _ _ A (by simp)] at q
        exact q
    · rw [co_plug _ _ A e]; exact h

/-- **Each call is a chain of calls.** -/
theorem code_step {Ok : ℕ → Ctx → Ctx → Prop} (hN : ∀ i, lv i < N)
    (h : ∀ i A B, Ok (i + 1) A B → ∀ f ∈ A, lv i < lv f.2) {w v : F} (s : Step Ok w v) :
    TransGen (Step (Free Set.univ)) (co lv N w) (co lv N v) := by
  cases s with
  | top S =>
    rw [co_leaf]; exact .single (rem' exU [] _ _)
  | zero P j B S k =>
    -- the leaf goes; the contents of the parent are doubled; the second copy shrinks to a leaf of kind 0
    set C := cc lv N B
    have hj : plug ((P, j) :: B) (pt S 0 nil) = plug B (pt P j (pt S 0 nil)) := rfl
    rw [hj, co_plug _ _ B (by simp), co_pt _ _ _ _ (by simp), co_leaf]
    have h1 : plug C (pt (co lv N P) N (pt (rs lv j) (lv j) (pt (co lv N S) N nil))) ⟶*
        plug C (pt (co lv N P) N (pt (rs lv j) (lv j) (pt (co lv N S) 0 nil))) :=
      lower exU ((rs lv j, lv j) :: (co lv N P, N) :: C) _ (Nat.zero_le _)
    have h2 : TransGen (Step (Free Set.univ))
        (plug C (pt (co lv N P) N (pt (rs lv j) (lv j) (pt (co lv N S) 0 nil))))
        (plug C (pt (co lv N P) N (pt (pt (rs lv j) (lv j) (co lv N S)) (lv j) (co lv N S)))) :=
      .single (Step.zero (rs lv j) (lv j) ((co lv N P, N) :: C) (co lv N S) 1)
    have h3 : plug C (pt (co lv N P) N (pt (pt (rs lv j) (lv j) (co lv N S)) (lv j) (co lv N S))) ⟶*
        plug C (pt (co lv N P) N (pt (pt (rs lv j) (lv j) (co lv N S)) 0 nil)) :=
      (erase' exU ((co lv N P, N) :: C) _ _ _).trans (lower exU ((co lv N P, N) :: C) _ (Nat.zero_le _))
    have h4 : plug C (pt (co lv N P) N (pt (pt (rs lv j) (lv j) (co lv N S)) 0 nil)) ⟶*
        plug C (rep (co lv N P) N (pt (rs lv j) (lv j) (co lv N S)) k) :=
      .single (Step.zero (co lv N P) N C _ k)
    have h6 : co lv N (plug B (rep P j S k)) = plug C (co lv N (rep P j S k)) :=
      co_plug _ _ B (by cases k <;> simp [rep])
    rw [h6]
    by_cases e : S = nil
    · subst e
      have h7 : ∀ k, co lv N (rep P j nil k) = rep (co lv N P) N (rs lv j) k := by
        intro k
        induction k with
        | zero => exact co_leaf ..
        | succ k ih => show co lv N (pt (rep P j nil k) j nil) = _; rw [co_leaf, ih]; rfl
      rw [h7]
      refine TransGen.tail' ((erase' exU ((co lv N P, N) :: C) _ _ _).trans
        (lower exU ((co lv N P, N) :: C) _ (Nat.zero_le _))) (Step.zero (co lv N P) N C _ k)
    · have h7 : ∀ k, co lv N (rep P j S k) = rep (co lv N P) N (pt (rs lv j) (lv j) (co lv N S)) k := by
        intro k
        induction k with
        | zero => exact co_pt _ _ _ _ e
        | succ k ih => show co lv N (pt (rep P j S k) j S) = _; rw [co_pt _ _ _ _ e, ih]; rfl
      rw [h7]
      exact TransGen.trans_left (TransGen.trans_right h1 h2) (h3.trans h4)
  | go A B S i k hO =>
    rw [co_plug _ _ (A ++ B) (by simp), co_leaf, cc_app]
    have a := Step.go (Ok := Free Set.univ) ((co lv N S, N) :: cc lv N A) (cc lv N B) (rs lv i) (lv i) k
      (.inr ⟨Set.mem_univ _, by
        intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact hN i
        · have : ∀ A : Ctx, (∀ f ∈ A, lv i < lv f.2) → ∀ f ∈ cc lv N A, lv i + 1 ≤ f.2 := by
            intro A
            induction A with
            | nil => simp [cc]
            | cons g A ih =>
              intro q f hf
              rcases List.mem_cons.1 hf with rfl | hf
              · exact q g (by simp)
              · rcases List.mem_cons.1 hf with rfl | hf
                · exact hN i
                · exact ih (fun f hf => q f (by simp [hf])) f hf
          exact this A (h _ _ _ hO) f hf⟩)
    refine TransGen.trans_left (.single a) ?_
    have b := it_le lv N S i A (cc lv N A ++ cc lv N B) k
    refine ReflTransGen.trans b ?_
    by_cases e : it S i A k = nil
    · rw [e]
      show plug _ nil ⟶* _
      rw [← cc_app]
      cases A ++ B with
      | nil => exact .refl
      | cons f D =>
        obtain ⟨P, k⟩ := f
        show _ ⟶* co lv N (plug D (pt P k nil))
        rw [co_plug _ _ D (by simp)]
        exact co_le lv N (cc lv N D) P k nil
    · rw [co_plug _ _ _ e, cc_app]
end code

/-- Greater kinds than `K` do not come up. -/
def Low (K : ℕ) : F → Prop | nil => True | pt S k X => Low K S ∧ k ≤ K ∧ Low K X
def LowC (K : ℕ) (C : Ctx) : Prop := ∀ f ∈ C, Low K f.1 ∧ f.2 ≤ K
theorem low_plug (K) : ∀ (C : Ctx) (X : F), Low K (plug C X) ↔ LowC K C ∧ Low K X
  | [], X => by simp [LowC, plug]
  | (P, k) :: C, X => by
    show Low K (plug C (pt P k X)) ↔ _
    rw [low_plug K C]; simp only [LowC, Low, List.forall_mem_cons]; tauto
theorem ex_low : ∀ X : F, ∃ K, ∀ K' ≥ K, Low K' X
  | nil => ⟨0, fun _ _ => trivial⟩
  | pt S k X => by
    obtain ⟨a, ha⟩ := ex_low S
    obtain ⟨b, hb⟩ := ex_low X
    exact ⟨a + b + k, fun K' h => ⟨ha _ (by omega), by omega, hb _ (by omega)⟩⟩
theorem low_step {Ok : ℕ → Ctx → Ctx → Prop} {K : ℕ} {w v : F} (s : Step Ok w v) (h : Low K w) :
    Low K v ∧ Step (fun i A B => i ≤ K ∧ (∀ f ∈ A, f.2 ≤ K) ∧ Ok i A B) w v := by
  cases s with
  | top => exact ⟨h.1, .top _⟩
  | zero P j B S k =>
    obtain ⟨h1, h2⟩ := (low_plug K _ _).1 h
    refine ⟨(low_plug K _ _).2 ⟨fun f hf => h1 f (by simp [hf]), ?_⟩, .zero ..⟩
    have q := h1 (P, j) (by simp)
    induction k with
    | zero => exact ⟨q.1, q.2, h2.1⟩
    | succ k ih => exact ⟨ih, q.2, h2.1⟩
  | go A B S i k hO =>
    obtain ⟨h1, h2⟩ := (low_plug K _ _).1 h
    have h3 : LowC K A := fun f hf => h1 f (by simp [hf])
    have h4 : i ≤ K := by have := h2.2.1; omega
    refine ⟨(low_plug K _ _).2 ⟨h1, ?_⟩, .go A B S i k ⟨h2.2.1, fun f hf => (h3 f hf).2, hO⟩⟩
    induction k with
    | zero => exact h2.1
    | succ k ih => exact ⟨h2.1, h4, (low_plug K _ _).2 ⟨h3, ih⟩⟩

/-- **No cycle, no endless run.** `E i v`: leaves of kind `i + 1` may pass points of kind `v`. -/
theorem acyclic_wf {Ok : ℕ → Ctx → Ctx → Prop} {E : ℕ → ℕ → Prop}
    (h : ∀ i A B, Ok (i + 1) A B → ∀ f ∈ A, E i f.2) (ac : ∀ i, ¬ TransGen E i i) :
    WellFounded (Dn Ok) := by
  classical
  refine ⟨fun w => ?_⟩
  obtain ⟨K, hK⟩ := ex_low w
  -- the number of kinds up to `K` from which one comes to `i`
  let lv : ℕ → ℕ := fun i => ((Finset.range (K + 1)).filter fun u => TransGen E u i).card
  have hN : ∀ i, lv i < K + 2 := fun i => by
    have := Finset.card_filter_le (Finset.range (K + 1)) fun u => TransGen E u i
    rw [Finset.card_range] at this
    show Finset.card _ < _
    omega
  have up : ∀ i v, i ≤ K → E i v → lv i < lv v := by
    intro i v hi e
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun u hu => ?_, fun q => ?_⟩)
    · obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hu
      exact Finset.mem_filter.2 ⟨q1, q2.tail e⟩
    · have : i ∈ (Finset.range (K + 1)).filter fun u => TransGen E u v :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), .single e⟩
      rw [← q] at this
      exact ac i (Finset.mem_filter.1 this).2
  have wf := (free_wf Set.univ).transGen
  have key : ∀ x, ∀ w, co lv (K + 2) w = x → Low K w → Acc (Dn Ok) w := by
    intro x
    induction x using wf.induction with
    | _ x ih =>
      rintro w rfl hw
      refine ⟨_, fun v s => ?_⟩
      obtain ⟨h1, h2⟩ := low_step s hw
      have := code_step lv (K + 2) hN (fun i A B q f hf => up i f.2 (by have := q.1; omega) (h i A B q.2.2 f hf)) h2
      exact ih _ (transGen_swap.1 this) v rfl h1
  exact key _ w rfl (hK K le_rfl)

/-- A table: which kinds a leaf may pass. The leaf goes to the first point that it may not pass. -/
def Tab (P : ℕ → ℕ → Prop) (i : ℕ) (A B : Ctx) : Prop :=
  (∀ f ∈ A, P i f.2) ∧ ∀ f B', B = f :: B' → ¬ P i f.2
/-- The same with free choice of the stopping place. -/
def TabF (P : ℕ → ℕ → Prop) (i : ℕ) (A _B : Ctx) : Prop := ∀ f ∈ A, P i f.2
theorem ex_tab (P : ℕ → ℕ → Prop) (i) (C : Ctx) : ∃ A B, C = A ++ B ∧ Tab P i A B := by
  classical
  induction C with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons f C ih =>
    by_cases h : P i f.2
    · obtain ⟨A, B, rfl, h1, h2⟩ := ih
      exact ⟨f :: A, B, rfl, by simpa using ⟨h, by simpa using h1⟩, h2⟩
    · exact ⟨[], f :: C, rfl, by simp, fun g B' e => by cases e; exact h⟩

/-- **A table without a cycle ends**, with greatest reach and with free choice. -/
theorem tab_wf {P : ℕ → ℕ → Prop} (ac : ∀ i, ¬ TransGen (fun i v => P (i + 1) v) i i) :
    WellFounded (Dn (Tab P)) ∧ WellFounded (Dn (TabF P)) :=
  ⟨acyclic_wf (fun _ _ _ q => q.1) ac, acyclic_wf (fun _ _ _ q => q) ac⟩

/-- **A table in which a leaf may pass what it becomes does not end**, neither way. -/
theorem tab_loop {P : ℕ → ℕ → Prop} {i : ℕ} (h : P (i + 1) i) :
    ¬ WellFounded (Dn (Tab P)) ∧ ¬ WellFounded (Dn (TabF P)) :=
  ⟨endless (ex_tab P) fun A q => ⟨fun f hf => by rw [q f hf]; exact h, by simp⟩,
    endless (fun _ C => ⟨[], C, rfl, by simp [TabF]⟩) fun A q f hf => by rw [q f hf]; exact h⟩

end LogicUnity.FoothillTables

#print axioms LogicUnity.FoothillTables.acyclic_wf
#print axioms LogicUnity.FoothillTables.tab_wf
#print axioms LogicUnity.FoothillTables.tab_loop
