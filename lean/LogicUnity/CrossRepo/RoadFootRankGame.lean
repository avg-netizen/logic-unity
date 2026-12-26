import LogicUnity.CrossRepo.RoadFoothillIter
import LogicUnity.CrossRepo.RoadFootRankLow

/-!
# Contents of a point of kind k as a game, and the collapse from level k + 1 to level k

No bound on the reach. `Mv k X X'`: a call inside the contents `X` of a point of kind `k`; a leaf of kind > k that nothing in `X` stops
stops at the bottom of `X`. `TS k V`: moreover, a leaf of kind i + 1 ≤ k that nothing stops may be replaced by a point of kind i with the
contents `V i`, given from outside. The game ends (`game_ind`).

`Real k cl X a`: `X` goes at least up to the ordinal `a`, where only such ordinals are asked for, and with such `V`, for which `cl` holds.

`coll`: **the collapse, for every kind.** Let E be a level of a nested collapse and q an element of the next one. If `X` realizes more than
q on level k + 1, then `P (k+1)(X)` realizes ϑ(q) on level k, as soon as it realizes all points in q.
-/

namespace LogicUnity.CrossRepo.RoadFootRankGame
open RoadFootReachMono RoadFootReachMono.F RoadFootReachEnds RoadFootReachCount Relation Ordinal LogicUnity.FoothillSystems
open RoadFootRankLow (St in_era in_eraS in_it uniq ex_last pick rk rk_lt rk_le_of)

inductive Mv (k : ℕ) : F → F → Prop
  | rm (C S i) : Mv k (plug C (pt S i nil)) (plug C S)
  | zero (P j B S n) : Mv k (plug ((P, j) :: B) (pt S 0 nil)) (plug B (rep P j S n))
  | go (A B S i n) (h : ∀ g ∈ A, i + 1 ≤ g.2) (h' : ∀ f B', B = f :: B' → f.2 ≤ i) (h'' : B = [] → k ≤ i) :
      Mv k (plug (A ++ B) (pt S (i + 1) nil)) (plug (A ++ B) (it S i A n))
inductive TS (k : ℕ) (V : ℕ → F) : F → F → Prop
  | inn {X X'} : Mv k X X' → TS k V X X'
  | sup (C S i) : i < k → (∀ f ∈ C, i + 1 ≤ f.2) → TS k V (plug C (pt S (i + 1) nil)) (plug C (pt S i (V i)))

theorem mv_of_in {k X X'} (h : In X X') : Mv k X X' := by
  cases h with
  | rm C S i => exact .rm C S i
  | zero P j B S n => exact .zero P j B S n
  | go A f B S i n h h' => exact .go A (f :: B) S i n h (fun g B' e => by cases e; omega) (by simp)
theorem mvs {k X X'} (h : TransGen In X X') : TransGen (Mv k) X X' := TransGen.mono (fun _ _ => mv_of_in) h
theorem st_of_mv {k X X'} (h : Mv k X X') : St X X' := by
  cases h with
  | rm C S i => exact rem C S i
  | zero P j B S n => exact .zero P j B S n
  | go A B S i n h h' h'' => exact .go A B S i n ⟨fun h => absurd trivial h, fun _ => ⟨h, fun f B' e => Nat.lt_succ_of_le (h' f B' e)⟩⟩
theorem mv_pt {k X X'} (h : Mv k X X') (P K) : Mv K (pt P k X) (pt P k X') := by
  cases h with
  | rm C S i =>
    change Mv K (plug [(P, k)] (plug C _)) (plug [(P, k)] (plug C _))
    rw [← plug_app, ← plug_app]; exact .rm _ S i
  | zero Q j B S n =>
    change Mv K (plug [(P, k)] (plug ((Q, j) :: B) _)) (plug [(P, k)] (plug B _))
    rw [← plug_app, ← plug_app]; exact .zero Q j (B ++ [(P, k)]) S n
  | go A B S i n h h' h'' =>
    change Mv K (plug [(P, k)] (plug (A ++ B) _)) (plug [(P, k)] (plug (A ++ B) _))
    rw [← plug_app, ← plug_app, List.append_assoc]
    refine .go A (B ++ [(P, k)]) S i n h (fun f B' e => ?_) (by simp)
    cases B with
    | nil => cases e; exact h'' rfl
    | cons g B => cases e; exact h' _ _ rfl
theorem mvs_pt {k X X'} (h : TransGen (Mv k) X X') (P K) : TransGen (Mv K) (pt P k X) (pt P k X') :=
  TransGen.lift (fun X => pt P k X) (fun _ _ h => mv_pt h P K) h
theorem ts_pt {k V X X'} (h : TS k V X X') (P) {K} (hK : k ≤ K) : TS K V (pt P k X) (pt P k X') := by
  cases h with
  | inn h => exact .inn (mv_pt h P K)
  | sup C S i hi hC =>
    change TS K V (plug [(P, k)] (plug C _)) (plug [(P, k)] (plug C _))
    rw [← plug_app, ← plug_app]
    refine .sup _ S i (by omega) fun f hf => ?_
    rcases List.mem_append.1 hf with h | h
    · exact hC f h
    · rw [List.mem_singleton.1 h]; exact hi

/-- The game ends, whatever is given from outside. -/
theorem game_ind (k : ℕ) {p : F → Prop} (h : ∀ X, (∀ V X', TS k V X X' → p X') → p X) (X) : p X := by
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
      | go A B S i n h h' h'' =>
        cases B with
        | nil =>
          have := i3 A S i (by simp) h (by exact_mod_cast Nat.lt_succ_of_le (h'' rfl)) n
          simpa using this
        | cons f B => exact i1 _ (.go A f B S i n h (Nat.lt_succ_of_le (h' f B rfl)))
    | sup C S i hi hC => exact i2 C S i rfl hC (by exact_mod_cast hi) (V i) ⟨hi, (all _).to i⟩

theorem ts_nil {k V X} (h : TS k V nil X) : False := by
  generalize e : F.nil = Y at h
  cases h with
  | inn h => cases h <;> exact absurd e nil_ne
  | sup => exact absurd e nil_ne
theorem ts_zero {k V D S X} (h : TS k V (plug D (pt S 0 nil)) X) : X = plug D S ∨ ∃ P j B n, D = (P, j) :: B ∧ X = plug B (rep P j S n) := by
  generalize e : plug D (pt S 0 nil) = Y at h
  cases h with
  | inn h =>
    cases h with
    | rm C S' i => obtain ⟨rfl, rfl, _⟩ := uniq e; exact .inl rfl
    | zero P j B S' n => obtain ⟨rfl, rfl, _⟩ := uniq e; exact .inr ⟨P, j, B, n, rfl, rfl⟩
    | go A B S' i n => have := (uniq e).2.2; omega
  | sup C S' i => have := (uniq e).2.2; omega
theorem ts_go {k V D S i X} (h : TS k V (plug D (pt S (i + 1) nil)) X) : X = plug D S ∨
    (∃ A B n, D = A ++ B ∧ (∀ g ∈ A, i + 1 ≤ g.2) ∧ (∀ f B', B = f :: B' → f.2 ≤ i) ∧ (B = [] → k ≤ i) ∧ X = plug D (it S i A n)) ∨
    (i < k ∧ (∀ f ∈ D, i + 1 ≤ f.2) ∧ X = plug D (pt S i (V i))) := by
  generalize e : plug D (pt S (i + 1) nil) = Y at h
  cases h with
  | inn h =>
    cases h with
    | rm C S' i' => obtain ⟨rfl, rfl, _⟩ := uniq e; exact .inl rfl
    | zero P j B S' n => have := (uniq e).2.2; omega
    | go A B S' i' n h h' h'' =>
      obtain ⟨rfl, rfl, e'⟩ := uniq e
      obtain rfl : i = i' := by omega
      exact .inr (.inl ⟨A, B, n, rfl, h, h', h'', rfl⟩)
  | sup C S' i' hi hC =>
    obtain ⟨rfl, rfl, e'⟩ := uniq e
    obtain rfl : i = i' := by omega
    exact .inr (.inr ⟨hi, hC, rfl⟩)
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
theorem greater {k X X'} (h : Mv k X X') : (∃ S, X = pt S 0 nil ∧ X' = S) ∨ ∀ V, ∃ X'', TS k V X X'' ∧ TransGen (Mv k) X'' X' := by
  cases h with
  | rm C S i =>
    cases i with
    | zero =>
      cases C with
      | nil => exact .inl ⟨S, rfl, rfl⟩
      | cons f B => exact .inr fun V => ⟨_, .inn (.zero f.1 f.2 B S 1), mvs (in_eraS B (pt f.1 f.2 S) f.2 S)⟩
    | succ i =>
      refine .inr fun V => ?_
      obtain ⟨A, B, rfl, h, h'⟩ := ex_stop i C
      by_cases q : B = [] ∧ i < k
      · obtain ⟨rfl, q⟩ := q
        exact ⟨_, .sup _ S i q (by simpa using h), mvs (in_eraS _ S i _)⟩
      · exact ⟨_, .inn (.go A B S i 1 h h' fun e => by by_contra c; exact q ⟨e, by omega⟩), mvs (in_eraS _ S i _)⟩
  | zero P j B S n => exact .inr fun V => ⟨_, .inn (.zero P j B S (n + 1)), mvs (in_eraS B (rep P j S n) j S)⟩
  | go A B S i n h h' h'' => exact .inr fun V => ⟨_, .inn (.go A B S i (n + 1) h h' h''), mvs (in_it S i A n _)⟩

/-- The contents `X` go at least up to the ordinal, as far as `cl` allows to ask. -/
inductive Real (k : ℕ) (cl : (ℕ → F) → Ordinal.{0} → Prop) : F → Ordinal.{0} → Prop
  | top {S a} : Real k cl S a → Real k cl (pt S 0 nil) (a + 1)
  | gap {X a b} : Real k cl X a → (∀ V i, cl V i → i < b → i < a) → Real k cl X b
  | lim {X a} (f : ∀ i < a, ∀ V, cl V i → F) (h : ∀ i hi V hV, TS k V X (f i hi V hV)) (h' : ∀ i hi V hV, Real k cl (f i hi V hV) (i + 1)) : Real k cl X a
section real
variable {k : ℕ} {cl : (ℕ → F) → Ordinal.{0} → Prop}
theorem Real.lim' {X a} (h : ∀ i < a, ∀ V, cl V i → ∃ X', TS k V X X' ∧ Real k cl X' (i + 1)) : Real k cl X a := by
  choose f h1 h2 using h
  exact .lim f h1 h2
theorem Real.zero (X) : Real k cl X 0 := .lim' fun i hi => absurd hi (by simp)
theorem Real.le {X a b} (r : Real k cl X a) (h : b ≤ a) : Real k cl X b := r.gap fun _ _ _ hi => hi.trans_le h
theorem Real.inv {X a} (r : Real k cl X a) : ∀ i < a, ∀ V, cl V i → (∃ S, X = pt S 0 nil ∧ Real k cl S i) ∨ ∃ X', TS k V X X' ∧ Real k cl X' (i + 1) := by
  induction r with
  | top r _ => intro i hi _ _; exact .inl ⟨_, rfl, r.le (Order.lt_add_one_iff.1 hi)⟩
  | gap _ h ih => intro i hi V hV; exact ih i (h V i hV hi) V hV
  | lim f h h' _ => intro i hi V hV; exact .inr ⟨_, h i hi V hV, h' i hi V hV⟩
theorem Real.up {X X' a} (h : Mv k X X') (r : Real k cl X' a) : Real k cl X a := .lim' fun _ hi _ _ => ⟨X', .inn h, r.le (Order.add_one_le_of_lt hi)⟩
theorem Real.ups {X X' a} (h : TransGen (Mv k) X X') (r : Real k cl X' a) : Real k cl X a := by
  induction h with
  | single h => exact r.up h
  | tail _ h ih => exact ih (r.up h)
/-- A call lowers the value. -/
theorem Real.succ : ∀ X, ∀ X' a, TransGen (Mv k) X X' → Real k cl X' a → Real k cl X (a + 1) := by
  refine game_ind k fun X ih X' a h r => ?_
  obtain ⟨X1, h1, h2⟩ := TransGen.head'_iff.1 h
  rcases reflTransGen_iff_eq_or_transGen.1 h2 with rfl | h2
  · rcases greater h1 with ⟨S, rfl, rfl⟩ | g
    · exact r.top
    · refine .lim' fun i hi V _ => ?_
      obtain ⟨X2, s, t⟩ := g V
      exact ⟨X2, s, (ih V X2 s _ _ t r).le (Order.add_one_le_of_lt hi)⟩
  · exact (ih (fun _ => nil) X1 (.inn h1) _ _ h2 r).up h1
theorem Real.nil {a} (r : Real k cl F.nil a) {V i} (h : cl V i) : ¬ i < a := fun hi => by
  rcases r.inv i hi V h with ⟨S, h, _⟩ | ⟨X', h, _⟩
  · cases h
  · exact ts_nil h
end real

/-! ## The collapse -/
section coll
variable {G : WSys} {X E E' : Type} [LinearOrder X] [LinearOrder E] [LinearOrder E'] [WellFoundedLT E]
/-- The elements whose points are all allowed. -/
def Cl {D : WSys} (K : Col D.D X E) (g : (ℕ → F) → X → Prop) (V : ℕ → F) (a : Ordinal.{0}) : Prop := ∃ e : E, rk e = a ∧ ∀ x, K.Par x e → g V x
/-- What is allowed one level higher: `V k` must be above the point. -/
def Up {D : WSys} (K : Col D.D X E) (g : (ℕ → F) → X → Prop) (k : ℕ) (V : ℕ → F) (e : E) : Prop :=
  Real k (Cl K g) (V k) (rk e + 1) ∧ ∀ x, K.Par x e → g V x
theorem rk_le {a b : E} : rk a ≤ rk b ↔ a ≤ b := by rw [← not_lt, ← not_lt, rk_lt]
theorem rk_inj {a b : E} (h : rk a = rk b) : a = b := le_antisymm (rk_le.1 h.le) (rk_le.1 h.ge)

variable {K : Col G.next.D X E} (N : Lev K E') {k : ℕ} {g : (ℕ → F) → X → Prop} {v' : E' → Ordinal.{0}} {cl' : (ℕ → F) → Ordinal.{0} → Prop}
omit [WellFoundedLT E] in
theorem cases₀ (e : E) : (∃ x, e = K.at' x) ∨ ∃ q, e = N.th q :=
  N.gen {e | (∃ x, e = K.at' x) ∨ ∃ q, e = N.th q} (fun x => .inl ⟨x, rfl⟩) (fun q _ => .inr ⟨q, rfl⟩) e
omit [WellFoundedLT E] in
theorem th_lt_cases {q q'} (h : N.th q' < N.th q) : (q' < q ∧ ∀ e, N.C.Par e q' → e < N.th q') ∨ ∃ e, N.C.Par e q ∧ N.th q' ≤ e := by
  rcases lt_trichotomy q' q with l | rfl | l
  · exact .inl ⟨l, N.arg q'⟩
  · exact absurd h (lt_irrefl _)
  · by_contra c; push Not at c
    exact absurd (N.th_lt _ _ l c.2) h.asymm

theorem coll (loc : ∀ V V' x, (∀ j < k, V j = V' j) → g V x → g V' x) (hv : StrictMono v') (hcl : ∀ V q, (∀ e, N.C.Par e q → Up K g k V e) → cl' V (v' q))
    (hpt : ∀ P X' x, Real k (Cl K g) (pt P (k + 1) X') (rk (K.at' x) + 1)) :
    ∀ Y P X', Y = pt P (k + 1) X' → ∀ q, Real (k + 1) cl' X' (v' q + 1) → (∀ e, N.C.Par e q → Real k (Cl K g) Y (rk e + 1)) →
      Real k (Cl K g) Y (rk (N.th q) + 1) := by
  refine game_ind k fun Y IH P X' hY q0 hX0 hp0 => ?_
  subst hY
  have nl : ∀ {P X' S}, pt P (k + 1) X' ≠ pt S 0 nil := fun h => by cases h
  -- one element at a time
  have core : ∀ q ≤ q0, (∀ e, N.C.Par e q → Real k (Cl K g) (pt P (k + 1) X') (rk e + 1)) → ∀ V, (∀ x, K.Par x (N.th q) → g V x) →
      ∃ Y', TS k V (pt P (k + 1) X') Y' ∧ Real k (Cl K g) Y' (rk (N.th q) + 1) := by
    intro q hq hp V hg
    have hX := hX0.le (add_le_add_left (hv.monotone hq) 1)
    have hgp : ∀ b, N.C.Par b q → ∀ x, K.Par x b → g V x := fun b hb x hx => hg x ((N.par _ _).2 ⟨b, hb, hx⟩)
    have fin : {e | N.C.Par e q}.Finite := N.C.par_fin q
    have parts : ∀ b, N.C.Par b q → ∃ Y', TS k V (pt P (k + 1) X') Y' ∧ Real k (Cl K g) Y' (rk b + 1) := fun b hb =>
      ((hp b hb).inv (rk b) (lt_add_one _) V ⟨b, rfl, hgp b hb⟩).resolve_left fun ⟨S, h, _⟩ => nl h
    have inv0 : ∀ Z, (∀ b, N.C.Par b q → Real k (Cl K g) Z (rk b + 1)) →
        (∃ S, X' = pt S 0 nil ∧ Real (k + 1) cl' S (v' q)) ∨ ∃ X'', TS (k + 1) (Function.update V k Z) X' X'' ∧ Real (k + 1) cl' X'' (v' q + 1) := fun Z hZ => by
      refine hX.inv (v' q) (lt_add_one _) _ (hcl _ q fun b hb => ⟨by rw [Function.update_self]; exact hZ b hb, fun x hx => ?_⟩)
      exact loc V _ x (fun j hj => (Function.update_of_ne hj.ne _ _).symm) (hgp b hb x hx)
    have closed : ∀ γ : ℕ → F, (∀ n, Mv (k + 1) X' (γ n)) → (∀ n, TransGen (Mv (k + 1)) (γ (n + 1)) (γ n)) → (∀ V X'', TS (k + 1) V X' X'' → ∃ n, X'' = γ n) →
        (∀ Y', TS k V (pt P (k + 1) X') Y' → ∃ n, Y' = pt P (k + 1) (γ n)) → (∀ S, X' ≠ pt S 0 nil) →
        ∃ Y', TS k V (pt P (k + 1) X') Y' ∧ Real k (Cl K g) Y' (rk (N.th q) + 1) := by
      intro γ g1 g2 g3 g4 g5
      obtain ⟨X'', s, r⟩ := (inv0 _ hp).resolve_left fun ⟨S, h, _⟩ => g5 S h
      obtain ⟨n0, rfl⟩ := g3 _ _ s
      obtain ⟨n1, hn⟩ := pick fin (p := fun e n => Real k (Cl K g) (pt P (k + 1) (γ n)) (rk e + 1)) (fun e he => by
        obtain ⟨Y', s, r⟩ := parts e he
        obtain ⟨n, rfl⟩ := g4 _ s
        exact ⟨n, r⟩) fun e n h => h.ups (mvs_pt (g2 n) P k)
      have r1 : ∀ j, Real (k + 1) cl' (γ (n0 + j)) (v' q + 1) := fun j => by
        induction j with
        | zero => exact r
        | succ j ih => exact ih.ups (g2 _)
      have r2 : ∀ j, ∀ e, N.C.Par e q → Real k (Cl K g) (pt P (k + 1) (γ (n1 + j))) (rk e + 1) := fun j => by
        induction j with
        | zero => exact hn
        | succ j ih => exact fun e he => (ih e he).ups (mvs_pt (g2 _) P k)
      have s : TS k V (pt P (k + 1) X') (pt P (k + 1) (γ (n0 + n1))) := .inn (mv_pt (g1 _) P k)
      exact ⟨_, s, IH V _ s P _ rfl q (r1 n1) (by rw [add_comm n0 n1]; exact r2 n0)⟩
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
        have hS : Real (k + 1) cl' S (v' q) := by
          rcases inv0 _ hp with ⟨S', h, r⟩ | ⟨X'', h, r⟩
          · cases h; exact r
          · rcases ts_zero h with rfl | ⟨_, _, _, _, h, _⟩
            · exact r.le le_self_add
            · cases h
        obtain ⟨n, hn⟩ := pick fin (p := fun e n => Real k (Cl K g) (rep P (k + 1) S n) (rk e + 1)) (fun e he => by
          obtain ⟨Y', s, r⟩ := parts e he
          change TS k V (plug [(P, k + 1)] (pt S 0 nil)) Y' at s
          rcases ts_zero s with rfl | ⟨_, _, _, n, h, rfl⟩
          · exact ⟨0, r⟩
          · cases h; exact ⟨n, r⟩) fun e n h => h.ups (mvs (in_eraS [] _ (k + 1) S))
        obtain ⟨P', hP'⟩ : ∃ P', rep P (k + 1) S n = pt P' (k + 1) S := by cases n with | zero => exact ⟨_, rfl⟩ | succ n => exact ⟨_, rfl⟩
        have s1 : TS k V (pt P (k + 1) (pt S 0 nil)) (rep P (k + 1) S n) := .inn (.zero P (k + 1) [] S n)
        have low : ∀ e < N.th q, Real k (Cl K g) (rep P (k + 1) S n) (rk e + 1) := fun e => by
          induction e using WellFoundedLT.induction with
          | ind e ihe =>
            intro l
            rcases cases₀ N e with ⟨x, rfl⟩ | ⟨q', rfl⟩
            · rw [hP']; exact hpt _ _ _
            · rcases th_lt_cases N l with ⟨l1, l2⟩ | ⟨b, hb, l1⟩
              · exact IH V _ s1 P' S hP' q' (hS.le (Order.add_one_le_of_lt (hv l1))) fun b hb => ihe b (l2 b hb) ((l2 b hb).trans l)
              · exact (hn b hb).le (add_le_add_left (rk_le.2 l1) 1)
        have r : Real k (Cl K g) (rep P (k + 1) S n) (rk (N.th q)) := .lim' fun i hi V' hV' => by
          obtain ⟨e, rfl, he⟩ := hV'
          exact ((low e (rk_lt.1 hi)).inv _ (lt_add_one _) V' ⟨e, rfl, he⟩).resolve_left fun ⟨_, h, _⟩ => nl (hP' ▸ h)
        exact ⟨_, .inn (.zero P (k + 1) [] S (n + 1)), Real.succ _ _ _ (mvs (in_eraS [] _ (k + 1) S)) r⟩
      | cons f B =>
        obtain ⟨Q, j⟩ := f
        refine closed (fun n => plug B (rep Q j S n)) (fun n => .zero Q j B S n) (fun n => mvs (in_eraS B _ j S)) (fun V X'' h => ?_) (fun Y' s => ?_)
          (fun S' h => by have := (uniq (D' := []) h).1; cases this)
        · rcases ts_zero (D := (Q, j) :: B) h with rfl | ⟨_, _, _, n, h0, rfl⟩
          · exact ⟨0, rfl⟩
          · cases h0; exact ⟨n, rfl⟩
        · rw [pp] at s
          rcases ts_zero s with rfl | ⟨_, _, _, n, h, rfl⟩
          · exact ⟨0, (pp _).symm⟩
          · cases h; exact ⟨n, plug_app B [(P, k + 1)] _⟩
    | succ i =>
      obtain ⟨A, B, rfl, hA, hB⟩ := ex_stop i D
      by_cases c : B = [] → k + 1 ≤ i
      · -- the last leaf is stopped inside
        have hB' : ∀ f B', B ++ [(P, k + 1)] = f :: B' → f.2 ≤ i := fun f B' e => by
          cases B with
          | nil => cases e; exact c rfl
          | cons g B => cases e; exact hB _ _ rfl
        refine closed (fun n => plug (A ++ B) (it S i A n)) (fun n => .go A B S i n hA hB c) (fun n => mvs (in_it S i A n _)) (fun V X'' h => ?_) (fun Y' s => ?_)
          (fun S' h => by have := (uniq (D' := []) h).2.2; omega)
        · rcases ts_go h with rfl | ⟨A', B', n, e, h1, h2, h3, rfl⟩ | ⟨h1, h2, _⟩
          · exact ⟨0, rfl⟩
          · obtain ⟨rfl, rfl⟩ := stop_uniq hA hB h1 h2 e; exact ⟨n, rfl⟩
          · cases B with
            | nil => have := c rfl; omega
            | cons f B => have := h2 f (by simp); have := hB f B rfl; omega
        · rw [pp] at s
          rcases ts_go s with rfl | ⟨A', B', n, e, h1, h2, h3, rfl⟩ | ⟨h1, h2, _⟩
          · exact ⟨0, (pp _).symm⟩
          · rw [List.append_assoc] at e
            obtain ⟨rfl, _⟩ := stop_uniq hA hB' h1 h2 e; exact ⟨n, (pp _).symm⟩
          · cases B with
            | nil => have := c rfl; omega
            | cons f B => have := h2 f (by simp); have := hB f B rfl; omega
      · obtain ⟨rfl, ck⟩ : B = [] ∧ i ≤ k := by
          by_cases h : B = []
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
          have r1 : Real (k + 1) cl' (plug A (pt S i (V i))) (v' q + 1) := by
            rcases inv0 _ hp with ⟨S', h, _⟩ | ⟨X'', h, r⟩
            · have := (uniq (D' := []) h).2.2; omega
            · rcases ts_go h with rfl | ⟨A', B', n, e, h1, h2, h3, rfl⟩ | ⟨h1, h2, rfl⟩
              · exact r.ups (mvs (in_eraS A S i _))
              · exact (no e h2 h3).elim
              · rwa [Function.update_of_ne c.ne] at r
          have s : TS k V (pt P (k + 1) (plug A (pt S (i + 1) nil))) (pt P (k + 1) (plug A (pt S i (V i)))) := by rw [pp, pp]; exact .sup _ S i c hA'
          refine ⟨_, s, IH V _ s P _ rfl q r1 fun b hb => ?_⟩
          obtain ⟨Y', s', r⟩ := parts b hb
          rw [pp] at s' ⊢
          rcases ts_go s' with rfl | ⟨A', B', n, e, h1, h2, h3, rfl⟩ | ⟨h1, h2, rfl⟩
          · exact r.ups (mvs (in_eraS _ S i _))
          · exfalso
            cases B' with
            | nil => have := h3 rfl; omega
            | cons f B' => have := h2 f B' rfl; have := hA' f (by rw [e]; simp); omega
          · exact r
        · -- it brings up the point itself
          set A' := A ++ [(P, i + 1)] with hAA
          let Z : ℕ → F := fun n => plug A' (it S i A' n)
          have st : ∀ n, TS i V (pt P (i + 1) (plug A (pt S (i + 1) nil))) (Z n) := fun n => by
            rw [pp]; have := Mv.go (k := i) A' [] S i n hA' (by simp) fun _ => le_rfl
            simpa using TS.inn (V := V) this
          have up : ∀ n, TransGen (Mv i) (Z (n + 1)) (Z n) := fun n => mvs (in_it S i A' n _)
          obtain ⟨n, hn⟩ := pick fin (p := fun e n => Real i (Cl K g) (Z n) (rk e + 1)) (fun e he => by
            obtain ⟨Y', s, r⟩ := parts e he
            rw [pp] at s
            rcases ts_go s with rfl | ⟨A1, B1, n, e, h1, h2, h3, rfl⟩ | ⟨h1, h2, _⟩
            · exact ⟨0, r⟩
            · obtain ⟨e1, _⟩ := stop_uniq (B := []) hA' (by simp) h1 h2 (by simpa using e)
              exact ⟨n, by rw [← e1] at r; exact r⟩
            · omega) fun e n h => h.ups (up n)
          have r1 : Real (i + 1) cl' (plug A (pt S i (Z n))) (v' q + 1) := by
            rcases inv0 _ hn with ⟨S', h, _⟩ | ⟨X'', h, r⟩
            · have := (uniq (D' := []) h).2.2; omega
            · rcases ts_go h with rfl | ⟨A', B', n, e, h1, h2, h3, rfl⟩ | ⟨h1, h2, rfl⟩
              · exact r.ups (mvs (in_eraS A S i _))
              · exact (no e h2 h3).elim
              · rwa [Function.update_self] at r
          have e : Z (n + 1) = pt P (i + 1) (plug A (pt S i (Z n))) := (pp _).symm
          exact ⟨_, st (n + 1), IH V _ (st (n + 1)) P _ e q r1 fun b hb => (hn b hb).ups (up n)⟩
  suffices ∀ e ≤ N.th q0, Real k (Cl K g) (pt P (k + 1) X') (rk e + 1) from this _ le_rfl
  intro e
  induction e using WellFoundedLT.induction with
  | ind e ihe =>
    intro l
    have go : ∀ q ≤ q0, e = N.th q → (∀ b, N.C.Par b q → Real k (Cl K g) (pt P (k + 1) X') (rk b + 1)) → Real k (Cl K g) (pt P (k + 1) X') (rk e + 1) := by
      rintro q hq rfl hb
      refine .lim' fun i hi V hV => ?_
      obtain ⟨e1, rfl, he⟩ := hV
      rcases (rk_le.1 (Order.lt_add_one_iff.1 hi)).lt_or_eq with h | rfl
      · exact ((ihe e1 h (h.le.trans l)).inv _ (lt_add_one _) V ⟨e1, rfl, he⟩).resolve_left fun ⟨_, h, _⟩ => nl h
      · exact core q hq hb V he
    rcases cases₀ N e with ⟨x, rfl⟩ | ⟨q', rfl⟩
    · exact hpt _ _ _
    · rcases l.lt_or_eq with l1 | l1
      · rcases th_lt_cases N l1 with ⟨l2, l3⟩ | ⟨b, hb, l2⟩
        · exact go q' l2.le rfl fun b hb => ihe b (l3 b hb) ((l3 b hb).le.trans l)
        · exact (hp0 b hb).le (add_le_add_left (rk_le.2 l2) 1)
      · exact go q0 le_rfl l1 hp0

/-- Every element whose points have realizers has one. -/
theorem real_step {n : ℕ} (hk : k + 1 ≤ n) (loc : ∀ V V' x, (∀ j < k, V j = V' j) → g V x → g V' x) (hv : StrictMono v')
    (hcl : ∀ V q, (∀ e, N.C.Par e q → Up K g k V e) → cl' V (v' q))
    (hpt : ∀ P X' x, Real k (Cl K g) (pt P (k + 1) X') (rk (K.at' x) + 1)) (Av : X → Prop)
    (hr : ∀ q, (∀ e, N.C.Par e q → ∃ Y, Kd n Y ∧ Real k (Cl K g) Y (rk e + 1)) → ∃ X', Kd n X' ∧ Real (k + 1) cl' X' (v' q + 1)) :
    ∀ e, (∀ x, K.Par x e → Av x) → ∃ Y, Kd n Y ∧ Real k (Cl K g) Y (rk e + 1) := by
  refine N.gen {e | (∀ x, K.Par x e → Av x) → ∃ Y, Kd n Y ∧ Real k (Cl K g) Y (rk e + 1)} (fun x _ => ⟨pt nil (k + 1) nil, ⟨trivial, hk, trivial⟩, hpt _ _ _⟩) fun q hq h => ?_
  have hq : ∀ e, N.C.Par e q → ∃ Y, Kd n Y ∧ Real k (Cl K g) Y (rk e + 1) := fun e he => hq e he fun x hx => h x ((N.par _ _).2 ⟨e, he, hx⟩)
  obtain ⟨P, kP, hP⟩ : ∃ P, Kd n P ∧ ∀ e, N.C.Par e q → Real k (Cl K g) P (rk e + 1) := by
    rcases Set.eq_empty_or_nonempty {e | N.C.Par e q} with h | h
    · exact ⟨nil, trivial, fun e he => absurd (show e ∈ {e | N.C.Par e q} from he) (by rw [h]; simp)⟩
    · obtain ⟨m, hm, hm'⟩ := Set.exists_max_image _ id (N.C.par_fin q) h
      obtain ⟨V, k1, l⟩ := hq m hm
      exact ⟨V, k1, fun e he => l.le (add_le_add_left (rk_le.2 (hm' e he)) 1)⟩
  obtain ⟨X', kX, hX⟩ := hr q hq
  exact ⟨pt P (k + 1) X', ⟨kP, hk, kX⟩, coll N loc hv hcl hpt _ P X' rfl q hX fun e he => (hP e he).ups (mvs (in_eraS [] P (k + 1) X'))⟩
end coll
end LogicUnity.CrossRepo.RoadFootRankGame
