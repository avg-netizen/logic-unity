import LogicUnity.CrossRepo.RoadFootZerosUp
import LogicUnity.CrossRepo.RoadFootRankLow

/-!
# The game of `RoadFootRankGame` when kinds above b have the bound 0

Kinds 1, …, b have no bound; a last leaf of kind > b stops at its parent. `ends`: such calls may be added to the unlimited ones, and every
run still ends (the proof of `RoadFootReachEnds`, with one case more). `Mv β k`, `TS β k V`, `Real`: as in `RoadFootRankGame`, for contents of
a point of kind k ≤ b. `coll`: the collapse from level k + 1 to level k, now read in Buchholz's terms: from D_(k+1) τ to D_k τ.
-/

namespace LogicUnity.CrossRepo.RoadFootZerosGame
open RoadFootReachMono RoadFootReachMono.F RoadFootReachCount Relation Ordinal
open RoadFootReachEnds (plug_split nil_ne)
open RoadFootRankLow (uniq ex_last pick)

/-! ## Every run ends -/
/-- Calls that do not reach the bottom, and taking away the last leaf. -/
inductive In : F → F → Prop
  | rm (C S i) : In (plug C (pt S i nil)) (plug C S)
  | zero (P j B S k) : In (plug ((P, j) :: B) (pt S 0 nil)) (plug B (rep P j S k))
  | go (A f B S i k) (h : ∀ g ∈ A, i + 1 ≤ g.2) (h' : f.2 < i + 1) :
      In (plug (A ++ f :: B) (pt S (i + 1) nil)) (plug (A ++ f :: B) (it S i A k))
  | st (C S i k) : In (plug C (pt S (i + 1) nil)) (plug C (it S i [] k))

inductive G (n : ℕ∞) (U : ℕ → F → Prop) : F → Prop
  | mk (X) (h1 : ∀ X', In X X' → G n U X')
      (h2 : ∀ C S j, X = plug C (pt S (j + 1) nil) → (∀ g ∈ C, j + 1 ≤ g.2) → ((j + 1 : ℕ) : ℕ∞) ≤ n → ∀ Z, U j Z →
        G n U (plug C (pt S j Z)))
      (h3 : ∀ C S j, X = plug C (pt S (j + 1) nil) → (∀ g ∈ C, j + 1 ≤ g.2) → n < ((j + 1 : ℕ) : ℕ∞) → ∀ k,
        G n U (plug C (it S j C k))) : G n U X

def W (n : ℕ) : F → Prop := G n fun j Z => ∃ _ : j < n, W j Z
termination_by n
/-- All leaves that nothing stops may be replaced. -/
def Wo : F → Prop := G ⊤ W

/-- Collapse: `Wo` lies in every `W n`. -/
theorem Wo.to {X} (h : Wo X) : ∀ n, W n X := by
  induction h with
  | mk X h1 h2 h3 i1 i2 i3 =>
    intro n; rw [W]
    refine .mk X (fun X' s => ?_) (fun C S j e hC hj Z hZ => ?_) (fun C S j e hC hj k => ?_)
    · have := i1 X' s n; rwa [W] at this
    · have := i2 C S j e hC le_top Z hZ.2 n; rwa [W] at this
    · have key : ∀ k n, W n (plug C (it S j C k)) := fun k => by
        induction k with
        | zero => exact i1 _ (e ▸ .rm C S (j + 1))
        | succ k ih => exact i2 C S j e hC le_top _ (ih j)
      have := key k n; rwa [W] at this

/-- A point of kind `j` with contents from `W j`. -/
theorem point (j : ℕ) : ∀ Z, W j Z → ∀ S, Wo S → Wo (pt S j Z) := by
  induction j using Nat.strong_induction_on with
  | _ j ij =>
    intro Z hZ
    rw [W] at hZ
    induction hZ with
    | mk Z h1 h2 h3 i1 i2 i3 =>
      intro S hS
      refine .mk _ (fun X' s => ?_) (fun C S' i e hC _ Z' hZ' => ?_) (fun _ _ _ _ _ h => absurd h (by simp))
      · generalize e : pt S j Z = X at s
        cases s with
        | rm C S' i =>
          rcases plug_split e with ⟨rfl, e'⟩ | ⟨C', rfl, rfl⟩
          · cases e'; exact hS
          · rw [plug_app]; exact i1 _ (.rm C' S' i) S hS
        | zero P j' B S' k =>
          rcases plug_split e with ⟨h, _⟩ | ⟨C', h, rfl⟩
          · cases h
          · cases C' with
            | nil =>
              cases h
              have a : ∀ T, Wo T → Wo (pt T j S') := i1 _ (.rm [] S' 0)
              show Wo (rep S j S' k)
              induction k with
              | zero => exact a S hS
              | succ k ih => exact a _ ih
            | cons f C' =>
              cases h; show Wo (plug (C' ++ [(S, j)]) _); rw [plug_app]; exact i1 _ (.zero P j' C' S' k) S hS
        | go A f B S' i k h h' =>
          rcases plug_split e with ⟨h, _⟩ | ⟨C', q, rfl⟩
          · simp at h
          · rcases List.eq_nil_or_concat B with rfl | ⟨B', g, rfl⟩
            · obtain ⟨rfl, q'⟩ := List.append_inj' q rfl
              cases q'
              rw [plug_app]
              exact i3 A S' i rfl h (by exact_mod_cast h') k S hS
            · have q2 : (A ++ f :: B') ++ [g] = C' ++ [(S, j)] := by simpa using q
              obtain ⟨rfl, q'⟩ := List.append_inj' q2 rfl
              cases q'
              have := i1 _ (.go A f B' S' i k h h') S hS
              show Wo _
              simpa [plug_app, plug] using this
        | st C S' i k =>
          rcases plug_split e with ⟨rfl, e'⟩ | ⟨C', rfl, rfl⟩
          · cases e'
            show Wo (it S i [] k)
            induction k with
            | zero => exact hS
            | succ k ih => exact ij i (Nat.lt_succ_self i) _ (ih.to i) S hS
          · rw [plug_app]; exact i1 _ (.st C' S' i k) S hS
      · rcases plug_split e with ⟨rfl, e'⟩ | ⟨C', rfl, rfl⟩
        · cases e'; exact ij i (by omega) Z' hZ' S hS
        · have l : i + 1 ≤ j := hC (S, j) (by simp)
          rw [plug_app]
          exact i2 C' S' i rfl (fun g hg => hC g (by simp [hg])) (by exact_mod_cast l) Z' ⟨by omega, hZ'⟩ S hS

theorem all (X : F) : Wo X := by
  induction X with
  | nil =>
    refine .mk _ (fun X' s => ?_) (fun _ _ _ e => absurd e nil_ne) (fun _ _ _ e => absurd e nil_ne)
    generalize e : F.nil = X at s
    cases s <;> exact absurd e nil_ne
  | pt S k X iS iX => exact point k X (iX.to k) S iS

/-! ## The game -/
variable {β : ℕ}
inductive Mv (β k : ℕ) : F → F → Prop
  | rm (C S i) : Mv β k (plug C (pt S i nil)) (plug C S)
  | zero (P j B S n) : Mv β k (plug ((P, j) :: B) (pt S 0 nil)) (plug B (rep P j S n))
  | go (A B S i n) (hb : i + 1 ≤ β) (h : ∀ g ∈ A, i + 1 ≤ g.2) (h' : ∀ f B', B = f :: B' → f.2 ≤ i) (h'' : B = [] → k ≤ i) :
      Mv β k (plug (A ++ B) (pt S (i + 1) nil)) (plug (A ++ B) (it S i A n))
  | st (C S i n) (hb : β ≤ i) : Mv β k (plug C (pt S (i + 1) nil)) (plug C (it S i [] n))
inductive TS (β k : ℕ) (V : ℕ → F) : F → F → Prop
  | inn {X X'} : Mv β k X X' → TS β k V X X'
  | sup (C S i) : i < k → (∀ f ∈ C, i + 1 ≤ f.2) → TS β k V (plug C (pt S (i + 1) nil)) (plug C (pt S i (V i)))

theorem era (k X) : ∀ C, ReflTransGen (Mv β k) (plug C X) (plug C nil) := by
  induction X with
  | nil => exact fun _ => .refl
  | pt S j X ih1 ih2 => exact fun C => ((ih2 ((S, j) :: C)).tail (.rm C S j)).trans (ih1 C)
theorem eraS (k C S j X) : TransGen (Mv β k) (plug C (pt S j X)) (plug C S) := TransGen.tail' (era k X ((S, j) :: C)) (.rm C S j)
theorem era_it (k S i A n) : ∀ C, TransGen (Mv β k) (plug C (it S i A (n + 1))) (plug C (it S i A n)) := by
  induction n with
  | zero => exact fun C => eraS k C S i _
  | succ n ih =>
    intro C
    have := ih (A ++ (S, i) :: C)
    simpa [plug_app, plug, it] using this
theorem mv_pt {k X X'} (h : Mv β k X X') (P K) : Mv β K (pt P k X) (pt P k X') := by
  cases h with
  | rm C S i =>
    change Mv β K (plug [(P, k)] (plug C _)) (plug [(P, k)] (plug C _))
    rw [← plug_app, ← plug_app]; exact .rm _ S i
  | zero Q j B S n =>
    change Mv β K (plug [(P, k)] (plug ((Q, j) :: B) _)) (plug [(P, k)] (plug B _))
    rw [← plug_app, ← plug_app]; exact .zero Q j (B ++ [(P, k)]) S n
  | go A B S i n hb h h' h'' =>
    change Mv β K (plug [(P, k)] (plug (A ++ B) _)) (plug [(P, k)] (plug (A ++ B) _))
    rw [← plug_app, ← plug_app, List.append_assoc]
    refine .go A (B ++ [(P, k)]) S i n hb h (fun f B' e => ?_) (by simp)
    cases B with
    | nil => cases e; exact h'' rfl
    | cons g B => cases e; exact h' _ _ rfl
  | st C S i n hb =>
    change Mv β K (plug [(P, k)] (plug C _)) (plug [(P, k)] (plug C _))
    rw [← plug_app, ← plug_app]; exact .st _ S i n hb
theorem mvs_pt {k X X'} (h : TransGen (Mv β k) X X') (P K) : TransGen (Mv β K) (pt P k X) (pt P k X') :=
  TransGen.lift (fun X => pt P k X) (fun _ _ h => mv_pt h P K) h
theorem ts_pt {k V X X'} (h : TS β k V X X') (P) {K} (hK : k ≤ K) : TS β K V (pt P k X) (pt P k X') := by
  cases h with
  | inn h => exact .inn (mv_pt h P K)
  | sup C S i hi hC =>
    change TS β K V (plug [(P, k)] (plug C _)) (plug [(P, k)] (plug C _))
    rw [← plug_app, ← plug_app]
    refine .sup _ S i (by omega) fun f hf => ?_
    rcases List.mem_append.1 hf with h | h
    · exact hC f h
    · rw [List.mem_singleton.1 h]; exact hi

/-- The game ends, whatever is given from outside. -/
theorem game_ind (k : ℕ) {p : F → Prop} (h : ∀ X, (∀ V X', TS β k V X X' → p X') → p X) (X) : p X := by
  have w := (all X).to k
  rw [W] at w
  induction w with
  | mk X h1 h2 h3 i1 i2 i3 =>
    refine h X fun V X' s => ?_
    cases s with
    | inn s =>
      cases s with
      | rm C S i => exact i1 _ (.rm C S i)
      | zero P j B S n => exact i1 _ (.zero P j B S n)
      | st C S i n hb => exact i1 _ (.st C S i n)
      | go A B S i n hb h h' h'' =>
        cases B with
        | nil =>
          have := i3 A S i (by simp) h (by exact_mod_cast Nat.lt_succ_of_le (h'' rfl)) n
          simpa using this
        | cons f B => exact i1 _ (.go A f B S i n h (Nat.lt_succ_of_le (h' f B rfl)))
    | sup C S i hi hC => exact i2 C S i rfl hC (by exact_mod_cast hi) (V i) ⟨hi, (all _).to i⟩

theorem ts_nil {k V X} (h : TS β k V nil X) : False := by
  generalize e : F.nil = Y at h
  cases h with
  | inn h => cases h <;> exact absurd e nil_ne
  | sup => exact absurd e nil_ne
theorem ts_zero {k V D S X} (h : TS β k V (plug D (pt S 0 nil)) X) : X = plug D S ∨ ∃ P j B n, D = (P, j) :: B ∧ X = plug B (rep P j S n) := by
  generalize e : plug D (pt S 0 nil) = Y at h
  cases h with
  | inn h =>
    cases h with
    | rm C S' i => obtain ⟨rfl, rfl, _⟩ := uniq e; exact .inl rfl
    | zero P j B S' n => obtain ⟨rfl, rfl, _⟩ := uniq e; exact .inr ⟨P, j, B, n, rfl, rfl⟩
    | go A B S' i n => have := (uniq e).2.2; omega
    | st C S' i n => have := (uniq e).2.2; omega
  | sup C S' i => have := (uniq e).2.2; omega
theorem ts_go {k V D S i X} (h : TS β k V (plug D (pt S (i + 1) nil)) X) (hb : i + 1 ≤ β) : X = plug D S ∨
    (∃ A B n, D = A ++ B ∧ (∀ g ∈ A, i + 1 ≤ g.2) ∧ (∀ f B', B = f :: B' → f.2 ≤ i) ∧ (B = [] → k ≤ i) ∧ X = plug D (it S i A n)) ∨
    (i < k ∧ (∀ f ∈ D, i + 1 ≤ f.2) ∧ X = plug D (pt S i (V i))) := by
  generalize e : plug D (pt S (i + 1) nil) = Y at h
  cases h with
  | inn h =>
    cases h with
    | rm C S' i' => obtain ⟨rfl, rfl, _⟩ := uniq e; exact .inl rfl
    | zero P j B S' n => have := (uniq e).2.2; omega
    | go A B S' i' n _ h h' h'' =>
      obtain ⟨rfl, rfl, e'⟩ := uniq e
      obtain rfl : i = i' := by omega
      exact .inr (.inl ⟨A, B, n, rfl, h, h', h'', rfl⟩)
    | st C S' i' n hb' => have := (uniq e).2.2; omega
  | sup C S' i' hi hC =>
    obtain ⟨rfl, rfl, e'⟩ := uniq e
    obtain rfl : i = i' := by omega
    exact .inr (.inr ⟨hi, hC, rfl⟩)
theorem ts_st {k V D S i X} (h : TS β k V (plug D (pt S (i + 1) nil)) X) (hb : β ≤ i) (hk : k ≤ β) : ∃ n, X = plug D (it S i [] n) := by
  generalize e : plug D (pt S (i + 1) nil) = Y at h
  cases h with
  | inn h =>
    cases h with
    | rm C S' i' => obtain ⟨rfl, rfl, _⟩ := uniq e; exact ⟨0, rfl⟩
    | zero P j B S' n => have := (uniq e).2.2; omega
    | go A B S' i' n hb' => have := (uniq e).2.2; omega
    | st C S' i' n hb' =>
      obtain ⟨rfl, rfl, e'⟩ := uniq e
      obtain rfl : i = i' := by omega
      exact ⟨n, rfl⟩
  | sup C S' i' hi hC => have := (uniq e).2.2; omega
theorem stop_uniq {i : ℕ} {A A' B B' : Ctx} (h : ∀ g ∈ A, i + 1 ≤ g.2) (h1 : ∀ f D, B = f :: D → f.2 ≤ i) (h' : ∀ g ∈ A', i + 1 ≤ g.2)
    (h1' : ∀ f D, B' = f :: D → f.2 ≤ i) (e : A ++ B = A' ++ B') : A = A' ∧ B = B' := by
  induction A generalizing A' with
  | nil =>
    cases A' with
    | nil => exact ⟨rfl, e⟩
    | cons g A' => have := h1 g _ e; have := h' g (by simp); omega
  | cons g A ih =>
    cases A' with
    | nil => have := h1' g _ e.symm; have := h g (by simp); omega
    | cons g' A' =>
      obtain ⟨rfl, e2⟩ := List.cons.inj e
      obtain ⟨rfl, rfl⟩ := ih (A' := A') (fun g hg => h g (List.mem_cons_of_mem _ hg)) (fun g hg => h' g (List.mem_cons_of_mem _ hg)) e2
      exact ⟨rfl, rfl⟩
theorem ex_stop (i : ℕ) (D : Ctx) : ∃ A B, D = A ++ B ∧ (∀ g ∈ A, i + 1 ≤ g.2) ∧ ∀ f B', B = f :: B' → f.2 ≤ i := by
  obtain ⟨A, B, e, h⟩ := ex_max Set.univ (i + 1) D
  exact ⟨A, B, e, (h.2 trivial).1, fun f B' e => Nat.le_of_lt_succ ((h.2 trivial).2 f B' e)⟩

/-- After a call there is a greater one, unless the word is a single leaf of kind 0 on the ground. -/
theorem greater {k X X'} (h : Mv β k X X') : (∃ S, X = pt S 0 nil ∧ X' = S) ∨ ∀ V, ∃ X'', TS β k V X X'' ∧ TransGen (Mv β k) X'' X' := by
  cases h with
  | rm C S i =>
    cases i with
    | zero =>
      cases C with
      | nil => exact .inl ⟨S, rfl, rfl⟩
      | cons f B => exact .inr fun V => ⟨_, .inn (.zero f.1 f.2 B S 1), eraS k B (pt f.1 f.2 S) f.2 S⟩
    | succ i =>
      refine .inr fun V => ?_
      by_cases hb : i + 1 ≤ β
      · obtain ⟨A, B, rfl, h, h'⟩ := ex_stop i C
        by_cases q : B = [] ∧ i < k
        · obtain ⟨rfl, q⟩ := q
          exact ⟨_, .sup _ S i q (by simpa using h), eraS k _ S i _⟩
        · exact ⟨_, .inn (.go A B S i 1 hb h h' fun e => by by_contra c; exact q ⟨e, by omega⟩), eraS k _ S i _⟩
      · exact ⟨_, .inn (.st C S i 1 (by omega)), eraS k _ S i _⟩
  | zero P j B S n => exact .inr fun V => ⟨_, .inn (.zero P j B S (n + 1)), eraS k B (rep P j S n) j S⟩
  | go A B S i n hb h h' h'' => exact .inr fun V => ⟨_, .inn (.go A B S i (n + 1) hb h h' h''), era_it k S i A n _⟩
  | st C S i n hb => exact .inr fun V => ⟨_, .inn (.st C S i (n + 1) hb), era_it k S i [] n _⟩

/-- The contents `X` go at least up to the ordinal, as far as `cl` allows to ask. -/
inductive Real (β k : ℕ) (cl : (ℕ → F) → Ordinal.{0} → Prop) : F → Ordinal.{0} → Prop
  | top {S a} : Real β k cl S a → Real β k cl (pt S 0 nil) (a + 1)
  | gap {X a b} : Real β k cl X a → (∀ V i, cl V i → i < b → i < a) → Real β k cl X b
  | lim {X a} (f : ∀ i < a, ∀ V, cl V i → F) (h : ∀ i hi V hV, TS β k V X (f i hi V hV)) (h' : ∀ i hi V hV, Real β k cl (f i hi V hV) (i + 1)) : Real β k cl X a
section real
variable {k : ℕ} {cl : (ℕ → F) → Ordinal.{0} → Prop}
theorem Real.lim' {X a} (h : ∀ i < a, ∀ V, cl V i → ∃ X', TS β k V X X' ∧ Real β k cl X' (i + 1)) : Real β k cl X a := by
  choose f h1 h2 using h
  exact .lim f h1 h2
theorem Real.zero (X) : Real β k cl X 0 := .lim' fun i hi => absurd hi (by simp)
theorem Real.le {X a b} (r : Real β k cl X a) (h : b ≤ a) : Real β k cl X b := r.gap fun _ _ _ hi => hi.trans_le h
theorem Real.inv {X a} (r : Real β k cl X a) : ∀ i < a, ∀ V, cl V i → (∃ S, X = pt S 0 nil ∧ Real β k cl S i) ∨ ∃ X', TS β k V X X' ∧ Real β k cl X' (i + 1) := by
  induction r with
  | top r _ => intro i hi _ _; exact .inl ⟨_, rfl, r.le (Order.lt_add_one_iff.1 hi)⟩
  | gap _ h ih => intro i hi V hV; exact ih i (h V i hV hi) V hV
  | lim f h h' _ => intro i hi V hV; exact .inr ⟨_, h i hi V hV, h' i hi V hV⟩
theorem Real.up {X X' a} (h : Mv β k X X') (r : Real β k cl X' a) : Real β k cl X a := .lim' fun _ hi _ _ => ⟨X', .inn h, r.le (Order.add_one_le_of_lt hi)⟩
theorem Real.ups {X X' a} (h : TransGen (Mv β k) X X') (r : Real β k cl X' a) : Real β k cl X a := by
  induction h with
  | single h => exact r.up h
  | tail _ h ih => exact ih (r.up h)
/-- A call lowers the value. -/
theorem Real.succ : ∀ X, ∀ X' a, TransGen (Mv β k) X X' → Real β k cl X' a → Real β k cl X (a + 1) := by
  refine game_ind (β := β) k fun X ih X' a h r => ?_
  obtain ⟨X1, h1, h2⟩ := TransGen.head'_iff.1 h
  rcases reflTransGen_iff_eq_or_transGen.1 h2 with rfl | h2
  · rcases greater h1 with ⟨S, rfl, rfl⟩ | g
    · exact r.top
    · refine .lim' fun i hi V _ => ?_
      obtain ⟨X2, s, t⟩ := g V
      exact ⟨X2, s, (ih V X2 s _ _ t r).le (Order.add_one_le_of_lt hi)⟩
  · exact (ih (fun _ => nil) X1 (.inn h1) _ _ h2 r).up h1
theorem Real.nil {a} (r : Real β k cl F.nil a) {V i} (h : cl V i) : ¬ i < a := fun hi => by
  rcases r.inv i hi V h with ⟨S, h, _⟩ | ⟨X', h, _⟩
  · cases h
  · exact ts_nil h
end real


/-! ## The collapse -/
section coll
open RoadFootBuchholz RoadFootBuchholz.Bz
open RnDilatorIteratedCollapse (CNF)
open RoadFootRankLow (rk rk_lt)
variable {X : Type} [LinearOrder X] {K : ℕ} (B : Bz (K + 1) X)
theorem vis_fin (k) (q : CNF X) : {e | B.Vis k e q}.Finite := by
  have st : ∀ q : CNF X, (∀ y ∈ q.1, {e | B.Vis k e (B.arg y)}.Finite) → {e | B.Vis k e q}.Finite := fun q h => by
    refine ((List.finite_toSet q.1).biUnion (t := fun y => insert y {e | B.Vis k e (B.arg y)}) fun y hy => (h y hy).insert _).subset fun e g => ?_
    simp only [Set.mem_iUnion]
    cases (g : B.Vis k e q) with
    | pt a b => exact ⟨_, a, .inl rfl⟩
    | go a b c => exact ⟨_, a, .inr c⟩
  exact st q fun y _ => B.wf.induction (C := fun y => {e | B.Vis k e (B.arg y)}.Finite) y fun x ih => st _ ih
/-- What is seen in the argument of a term lies below it. -/
theorem vis_lt {k x e} (hx : B.lv x = k) (h : B.Vis k e (B.arg x)) : e < x := by
  refine (B.lt_iff _ _).2 ?_
  rcases h.lev.lt_or_eq with q | q
  · exact .inl (by omega)
  · exact .inr ⟨by omega, B.nf x _ (by rw [hx]; exact h.gi q)⟩
variable [WellFoundedLT X] (Hz : X → Prop)
/-- The elements of level ≤ k whose points of lower level are all allowed. -/
def Cl (k : ℕ) (g : (ℕ → F) → X → Prop) (V : ℕ → F) (a : Ordinal.{0}) : Prop := ∃ e, B.lv e ≤ k ∧ Hz e ∧ rk e = a ∧ ∀ x, B.Vis (k - 1) x (sg e) → g V x
/-- What is allowed one level higher: `V k` must be above the point. -/
def Up (g : (ℕ → F) → X → Prop) (k : ℕ) (V : ℕ → F) (e : X) : Prop :=
  Real K k (Cl B Hz k g) (V k) (rk e + 1) ∧ ∀ x, B.Vis (k - 1) x (sg e) → g V x
theorem rk_le {a b : X} : rk a ≤ rk b ↔ a ≤ b := by rw [← not_lt, ← not_lt, rk_lt]

variable {B Hz} {k : ℕ} {g : (ℕ → F) → X → Prop} {v' : X → Ordinal.{0}} {cl' : (ℕ → F) → Ordinal.{0} → Prop}
theorem coll (hk : k + 1 ≤ K) (loc : ∀ V V' x, (∀ j < k, V j = V' j) → g V x → g V' x) (hv : StrictMono v')
    (hcl : ∀ V q, B.lv q = k + 1 → Hz q → (∀ e, B.Vis k e (B.arg q) → Up B Hz g k V e) → cl' V (v' q)) (hz : ∀ x q, B.arg x = B.arg q → Hz x → Hz q)
    (HZB : ∀ x b, B.lv x = k → B.Vis k b (B.arg x) → Hz x → Hz b)
    (tr : ∀ V x b, B.lv x = k → B.Vis k b (B.arg x) → (∀ y, B.Vis (k - 1) y (sg x) → g V y) → ∀ y, B.Vis (k - 1) y (sg b) → g V y)
    (hpt : ∀ P X' x, B.lv x < k → Real K k (Cl B Hz k g) (pt P (k + 1) X') (rk x + 1)) :
    ∀ Y P X', Y = pt P (k + 1) X' → ∀ x0 q0, B.lv x0 = k → B.lv q0 = k + 1 → B.arg x0 = B.arg q0 → Real K (k + 1) cl' X' (v' q0 + 1) →
      (∀ e, B.Vis k e (B.arg x0) → Real K k (Cl B Hz k g) Y (rk e + 1)) → Real K k (Cl B Hz k g) Y (rk x0 + 1) := by
  refine game_ind (β := K) k fun Y IH P X' hY x0 q0 lx0 lq0 ax0 hX0 hp0 => ?_
  subst hY
  have nl : ∀ {P X' S}, pt P (k + 1) X' ≠ pt S 0 nil := fun h => by cases h
  -- one element at a time
  have core : ∀ x q, B.lv x = k → B.lv q = k + 1 → B.arg x = B.arg q → q ≤ q0 → (∀ e, B.Vis k e (B.arg x) → Real K k (Cl B Hz k g) (pt P (k + 1) X') (rk e + 1)) →
      ∀ V, Hz x → (∀ y, B.Vis (k - 1) y (sg x) → g V y) → ∃ Y', TS K k V (pt P (k + 1) X') Y' ∧ Real K k (Cl B Hz k g) Y' (rk x + 1) := by
    intro x q lx lq ax hq hp V hzx hg
    have hX := hX0.le (add_le_add_left (hv.monotone hq) 1)
    have hgp : ∀ b, B.Vis k b (B.arg x) → ∀ y, B.Vis (k - 1) y (sg b) → g V y := fun b hb => tr V x b lx hb hg
    have fin : {e | B.Vis k e (B.arg x)}.Finite := vis_fin B k _
    have parts : ∀ b, B.Vis k b (B.arg x) → ∃ Y', TS K k V (pt P (k + 1) X') Y' ∧ Real K k (Cl B Hz k g) Y' (rk b + 1) := fun b hb => by
      have hzb : Hz b := HZB x b lx hb hzx
      exact ((hp b hb).inv (rk b) (lt_add_one _) V ⟨b, hb.lev, hzb, rfl, hgp b hb⟩).resolve_left fun ⟨S, h, _⟩ => nl h
    have inv0 : ∀ Z, (∀ b, B.Vis k b (B.arg x) → Real K k (Cl B Hz k g) Z (rk b + 1)) →
        (∃ S, X' = pt S 0 nil ∧ Real K (k + 1) cl' S (v' q)) ∨ ∃ X'', TS K (k + 1) (Function.update V k Z) X' X'' ∧ Real K (k + 1) cl' X'' (v' q + 1) := fun Z hZ => by
      refine hX.inv (v' q) (lt_add_one _) _ (hcl _ q lq (hz x q ax hzx) fun b hb => ?_)
      rw [← ax] at hb
      exact ⟨by rw [Function.update_self]; exact hZ b hb, fun y hy => loc V _ y (fun j hj => (Function.update_of_ne hj.ne _ _).symm) (hgp b hb y hy)⟩
    have closed : ∀ γ : ℕ → F, (∀ n, Mv K (k + 1) X' (γ n)) → (∀ n, TransGen (Mv K (k + 1)) (γ (n + 1)) (γ n)) → (∀ V X'', TS K (k + 1) V X' X'' → ∃ n, X'' = γ n) →
        (∀ Y', TS K k V (pt P (k + 1) X') Y' → ∃ n, Y' = pt P (k + 1) (γ n)) → (∀ S, X' ≠ pt S 0 nil) →
        ∃ Y', TS K k V (pt P (k + 1) X') Y' ∧ Real K k (Cl B Hz k g) Y' (rk x + 1) := by
      intro γ g1 g2 g3 g4 g5
      obtain ⟨X'', s, r⟩ := (inv0 _ hp).resolve_left fun ⟨S, h, _⟩ => g5 S h
      obtain ⟨n0, rfl⟩ := g3 _ _ s
      obtain ⟨n1, hn⟩ := pick fin (p := fun e n => Real K k (Cl B Hz k g) (pt P (k + 1) (γ n)) (rk e + 1)) (fun e he => by
        obtain ⟨Y', s, r⟩ := parts e he
        obtain ⟨n, rfl⟩ := g4 _ s
        exact ⟨n, r⟩) fun e n h => h.ups (mvs_pt (g2 n) P k)
      have r1 : ∀ j, Real K (k + 1) cl' (γ (n0 + j)) (v' q + 1) := fun j => by
        induction j with
        | zero => exact r
        | succ j ih => exact ih.ups (g2 _)
      have r2 : ∀ j, ∀ e, B.Vis k e (B.arg x) → Real K k (Cl B Hz k g) (pt P (k + 1) (γ (n1 + j))) (rk e + 1) := fun j => by
        induction j with
        | zero => exact hn
        | succ j ih => exact fun e he => (ih e he).ups (mvs_pt (g2 _) P k)
      have s : TS K k V (pt P (k + 1) X') (pt P (k + 1) (γ (n0 + n1))) := .inn (mv_pt (g1 _) P k)
      exact ⟨_, s, IH V _ s P _ rfl x q lx lq ax (r1 n1) (by rw [add_comm n0 n1]; exact r2 n0)⟩
    by_cases hn : X' = nil
    · subst hn
      rcases inv0 _ hp with ⟨S, h, _⟩ | ⟨_, h, _⟩
      · cases h
      · exact (ts_nil h).elim
    obtain ⟨D, S, i, rfl⟩ := ex_last X' hn
    have pp : ∀ Z, pt P (k + 1) (plug D Z) = plug (D ++ [(P, k + 1)]) Z := fun Z => by rw [plug_app]; rfl
    cases i with
    | zero =>
      cases D with
      | nil =>
        have hS : Real K (k + 1) cl' S (v' q) := by
          rcases inv0 _ hp with ⟨S', h, r⟩ | ⟨X'', h, r⟩
          · cases h; exact r
          · rcases ts_zero h with rfl | ⟨_, _, _, _, h, _⟩
            · exact r.le le_self_add
            · cases h
        obtain ⟨n, hn⟩ := pick fin (p := fun e n => Real K k (Cl B Hz k g) (rep P (k + 1) S n) (rk e + 1)) (fun e he => by
          obtain ⟨Y', s, r⟩ := parts e he
          change TS K k V (plug [(P, k + 1)] (pt S 0 nil)) Y' at s
          rcases ts_zero s with rfl | ⟨_, _, _, n, h, rfl⟩
          · exact ⟨0, r⟩
          · cases h; exact ⟨n, r⟩) fun e n h => h.ups (eraS k [] _ (k + 1) S)
        obtain ⟨P', hP'⟩ : ∃ P', rep P (k + 1) S n = pt P' (k + 1) S := by cases n with | zero => exact ⟨_, rfl⟩ | succ n => exact ⟨_, rfl⟩
        have s1 : TS K k V (pt P (k + 1) (pt S 0 nil)) (rep P (k + 1) S n) := .inn (.zero P (k + 1) [] S n)
        have low : ∀ e < x, B.lv e ≤ k → Real K k (Cl B Hz k g) (rep P (k + 1) S n) (rk e + 1) := fun e => by
          induction e using WellFoundedLT.induction with
          | ind e ihe =>
            intro l le
            rcases le.lt_or_eq with le | le
            · rw [hP']; exact hpt _ _ _ le
            · have la : B.arg e < B.arg x := (((B.lt_iff _ _).1 l).resolve_left (by omega)).2
              obtain ⟨q', lq', aq'⟩ := B.ex (k + 1) (by omega) (B.arg e) fun σ h => B.nf e σ (h.anti (by omega))
              have lqq : q' < q := (B.lt_iff _ _).2 (.inr ⟨by omega, by rw [aq', ← ax]; exact la⟩)
              refine IH V _ s1 P' S hP' e q' le lq' aq'.symm (hS.le (Order.add_one_le_of_lt (hv lqq))) fun b hb => ?_
              have := vis_lt B le hb
              exact ihe b this (this.trans l) hb.lev
        have r : Real K k (Cl B Hz k g) (rep P (k + 1) S n) (rk x) := .lim' fun i hi V' hV' => by
          obtain ⟨e, h1, h2, rfl, he⟩ := hV'
          exact ((low e (rk_lt.1 hi) h1).inv _ (lt_add_one _) V' ⟨e, h1, h2, rfl, he⟩).resolve_left fun ⟨_, h, _⟩ => nl (hP' ▸ h)
        exact ⟨_, .inn (.zero P (k + 1) [] S (n + 1)), Real.succ _ _ _ (eraS k [] _ (k + 1) S) r⟩
      | cons f D =>
        obtain ⟨Q, j⟩ := f
        refine closed (fun n => plug D (rep Q j S n)) (fun n => .zero Q j D S n) (fun n => eraS _ D _ j S) (fun V X'' h => ?_) (fun Y' s => ?_)
          (fun S' h => by have := (uniq (D' := []) h).1; cases this)
        · rcases ts_zero (D := (Q, j) :: D) h with rfl | ⟨_, _, _, n, h0, rfl⟩
          · exact ⟨0, rfl⟩
          · cases h0; exact ⟨n, rfl⟩
        · rw [pp] at s
          rcases ts_zero s with rfl | ⟨_, _, _, n, h, rfl⟩
          · exact ⟨0, (pp _).symm⟩
          · cases h; exact ⟨n, plug_app D [(P, k + 1)] _⟩
    | succ i =>
      by_cases hiK : i + 1 ≤ K
      swap
      · -- a kind with the bound 0
        have hiK : K ≤ i := by omega
        refine closed (fun n => plug D (it S i [] n)) (fun n => .st D S i n hiK) (fun n => era_it _ S i [] n _) (fun V X'' h => ts_st h hiK hk) (fun Y' s => ?_)
          (fun S' h => by have := (uniq (D' := []) h).2.2; omega)
        rw [pp] at s
        obtain ⟨n, rfl⟩ := ts_st s hiK (by omega)
        exact ⟨n, (pp _).symm⟩
      obtain ⟨A, C, rfl, hA, hB⟩ := ex_stop i D
      by_cases c : C = [] → k + 1 ≤ i
      · -- the last leaf is stopped inside
        have hB' : ∀ f B', C ++ [(P, k + 1)] = f :: B' → f.2 ≤ i := fun f B' e => by
          cases C with
          | nil => cases e; exact c rfl
          | cons g C => cases e; exact hB _ _ rfl
        refine closed (fun n => plug (A ++ C) (it S i A n)) (fun n => .go A C S i n hiK hA hB c) (fun n => era_it _ S i A n _) (fun V X'' h => ?_) (fun Y' s => ?_)
          (fun S' h => by have := (uniq (D' := []) h).2.2; omega)
        · rcases ts_go h hiK with rfl | ⟨A', B', n, e, h1, h2, h3, rfl⟩ | ⟨h1, h2, _⟩
          · exact ⟨0, rfl⟩
          · obtain ⟨rfl, rfl⟩ := stop_uniq hA hB h1 h2 e; exact ⟨n, rfl⟩
          · cases C with
            | nil => have := c rfl; omega
            | cons f C => have := h2 f (by simp); have := hB f C rfl; omega
        · rw [pp] at s
          rcases ts_go s hiK with rfl | ⟨A', B', n, e, h1, h2, h3, rfl⟩ | ⟨h1, h2, _⟩
          · exact ⟨0, (pp _).symm⟩
          · rw [List.append_assoc] at e
            obtain ⟨rfl, _⟩ := stop_uniq hA hB' h1 h2 e; exact ⟨n, (pp _).symm⟩
          · cases C with
            | nil => have := c rfl; omega
            | cons f C => have := h2 f (by simp); have := hB f C rfl; omega
      · obtain ⟨rfl, ck⟩ : C = [] ∧ i ≤ k := by
          by_cases h : C = []
          · exact ⟨h, by by_contra q; exact c fun _ => by omega⟩
          · exact absurd (fun h' => absurd h' h) c
        clear c
        have c := ck
        rw [List.append_nil] at *
        have hA' : ∀ f ∈ A ++ [(P, k + 1)], i + 1 ≤ f.2 := fun f hf => by
          rcases List.mem_append.1 hf with h | h
          · exact hA f h
          · rw [List.mem_singleton.1 h]; exact Nat.succ_le_succ c
        have no : ∀ {A' B' : Ctx}, A = A' ++ B' → (∀ f D, B' = f :: D → f.2 ≤ i) → (B' = [] → k + 1 ≤ i) → False := fun {A' B'} e h2 h3 => by
          cases B' with
          | nil => have := h3 rfl; omega
          | cons f B' => have := h2 f B' rfl; have := hA f (by rw [e]; simp); omega
        rcases c.lt_or_eq with c | rfl
        · -- it is replaced from outside, by both
          have r1 : Real K (k + 1) cl' (plug A (pt S i (V i))) (v' q + 1) := by
            rcases inv0 _ hp with ⟨S', h, _⟩ | ⟨X'', h, r⟩
            · have := (uniq (D' := []) h).2.2; omega
            · rcases ts_go h hiK with rfl | ⟨A', B', n, e, h1, h2, h3, rfl⟩ | ⟨h1, h2, rfl⟩
              · exact r.ups (eraS _ A S i _)
              · exact (no e h2 h3).elim
              · rwa [Function.update_of_ne c.ne] at r
          have s : TS K k V (pt P (k + 1) (plug A (pt S (i + 1) nil))) (pt P (k + 1) (plug A (pt S i (V i)))) := by rw [pp, pp]; exact .sup _ S i c hA'
          refine ⟨_, s, IH V _ s P _ rfl x q lx lq ax r1 fun b hb => ?_⟩
          obtain ⟨Y', s', r⟩ := parts b hb
          rw [pp] at s' ⊢
          rcases ts_go s' hiK with rfl | ⟨A', B', n, e, h1, h2, h3, rfl⟩ | ⟨h1, h2, rfl⟩
          · exact r.ups (eraS _ _ S i _)
          · exfalso
            cases B' with
            | nil => have := h3 rfl; omega
            | cons f B' => have := h2 f B' rfl; have := hA' f (by rw [e]; simp); omega
          · exact r
        · -- it brings up the point itself
          set A' := A ++ [(P, i + 1)] with hAA
          let Z : ℕ → F := fun n => plug A' (it S i A' n)
          have st : ∀ n, TS K i V (pt P (i + 1) (plug A (pt S (i + 1) nil))) (Z n) := fun n => by
            rw [pp]; have := Mv.go (β := K) (k := i) A' [] S i n hiK hA' (by simp) fun _ => le_rfl
            simpa using TS.inn (V := V) this
          have up : ∀ n, TransGen (Mv K i) (Z (n + 1)) (Z n) := fun n => era_it _ S i A' n _
          obtain ⟨n, hn⟩ := pick fin (p := fun e n => Real K i (Cl B Hz i g) (Z n) (rk e + 1)) (fun e he => by
            obtain ⟨Y', s, r⟩ := parts e he
            rw [pp] at s
            rcases ts_go s hiK with rfl | ⟨A1, B1, n, e, h1, h2, h3, rfl⟩ | ⟨h1, h2, _⟩
            · exact ⟨0, r⟩
            · obtain ⟨e1, _⟩ := stop_uniq (B := []) hA' (by simp) h1 h2 (by simpa using e)
              exact ⟨n, by rw [← e1] at r; exact r⟩
            · omega) fun e n h => h.ups (up n)
          have r1 : Real K (i + 1) cl' (plug A (pt S i (Z n))) (v' q + 1) := by
            rcases inv0 _ hn with ⟨S', h, _⟩ | ⟨X'', h, r⟩
            · have := (uniq (D' := []) h).2.2; omega
            · rcases ts_go h hiK with rfl | ⟨A', B', n, e, h1, h2, h3, rfl⟩ | ⟨h1, h2, rfl⟩
              · exact r.ups (eraS _ A S i _)
              · exact (no e h2 h3).elim
              · rwa [Function.update_self] at r
          have e : Z (n + 1) = pt P (i + 1) (plug A (pt S i (Z n))) := (pp _).symm
          exact ⟨_, st (n + 1), IH V _ (st (n + 1)) P _ e x q lx lq ax r1 fun b hb => (hn b hb).ups (up n)⟩
  suffices ∀ e ≤ x0, B.lv e ≤ k → Real K k (Cl B Hz k g) (pt P (k + 1) X') (rk e + 1) from this _ le_rfl lx0.le
  intro e
  induction e using WellFoundedLT.induction with
  | ind e ihe =>
    intro l le
    rcases le.lt_or_eq with le | le
    · exact hpt _ _ _ le
    have hb : ∀ b, B.Vis k b (B.arg e) → Real K k (Cl B Hz k g) (pt P (k + 1) X') (rk b + 1) := fun b hb => by
      have := vis_lt B le hb
      exact ihe b this (this.le.trans l) hb.lev
    obtain ⟨q, lq, aq, hq⟩ : ∃ q, B.lv q = k + 1 ∧ B.arg e = B.arg q ∧ q ≤ q0 := by
      rcases l.lt_or_eq with l | rfl
      · have la : B.arg e < B.arg x0 := (((B.lt_iff _ _).1 l).resolve_left (by omega)).2
        obtain ⟨q', lq', aq'⟩ := B.ex (k + 1) (by omega) (B.arg e) fun σ h => B.nf e σ (h.anti (by omega))
        exact ⟨q', lq', aq'.symm, ((B.lt_iff _ _).2 (.inr ⟨by omega, by rw [aq', ← ax0]; exact la⟩)).le⟩
      · exact ⟨q0, lq0, ax0, le_rfl⟩
    refine .lim' fun i hi V hV => ?_
    obtain ⟨e1, h1, h2, rfl, he⟩ := hV
    rcases (rk_le.1 (Order.lt_add_one_iff.1 hi)).lt_or_eq with h | rfl
    · exact ((ihe e1 h (h.le.trans l) h1).inv _ (lt_add_one _) V ⟨e1, h1, h2, rfl, he⟩).resolve_left fun ⟨_, h, _⟩ => nl h
    · exact core e1 q le lq aq hq hb V h2 he
end coll
end LogicUnity.CrossRepo.RoadFootZerosGame
