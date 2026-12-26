import LogicUnity.CrossRepo.RoadCrossRootFoothillTables

/-!
# The cycle 0 → 1 → 0: all runs end

Systems of `RoadFootReachMono`: one row, last leaf changed, raised copies and copies beside each other.
Points of kinds 0 and 1, leaves of kinds 0, 1 and 2. A leaf of kind 1 passes points of kind 1, a leaf of
kind 2 passes points of kind 0 and stops at the first point of kind 1. So each kind of leaf passes the
points that the other one makes, and there is no order of the kinds as in `FoothillTables.acyclic_wf`.

* `cycle_wf`: **all runs end**, from every forest in which kind 2 occurs at leaves only.
* `cycle_tab`: the same for tables: `0 ∉ P 1`, `1 ∉ P 2`, `0 ∈ P 2`.

*Proof.* Each point gets a number when it is made, and a leaf passes only points with greater numbers.
Let `m` count the leaves of kind 2 that stand in a list, one before the other or in a point of kind 0 of
the list (`m`). A leaf of kind 2 behind the list `S` makes a point with number `2 m(S) + 1`; a leaf of
kind 1 makes a point with number `2 m(contents)`. Points of kind 1 do not count for `m`, whatever they
contain, so copies beside each other do not raise it. With these numbers as kinds the system becomes one
in which no leaf passes a point of smaller kind (`code`, as in `FoothillTables`).
-/

namespace LogicUnity.FoothillCycle
open Relation LogicUnity.CrossRepo.RoadFootReachMono LogicUnity.CrossRepo.RoadFootReachMono.F
  LogicUnity.FoothillKinds

/-! ### Points with a kind and a number

Both are put into one natural number. -/

def kd (κ : ℕ) : ℕ := κ % 3
def lv (κ : ℕ) : ℕ := κ / 3
theorem kd_mk {k μ : ℕ} (h : k < 3) : kd (3 * μ + k) = k := by unfold kd; omega
theorem lv_mk {k μ : ℕ} (h : k < 3) : lv (3 * μ + k) = μ := by unfold lv; omega
theorem kd_lt (κ) : kd κ < 3 := Nat.mod_lt _ (by omega)

/-- Calls with numbers below `N`: a leaf passes points with greater numbers than the new point gets. -/
inductive Lb (N : ℕ) : F → F → Prop
  | top (S κ) : Lb N (pt S κ nil) S
  | zero (P j B S κ k) : Lb N (plug ((P, j) :: B) (pt S κ nil)) (plug B (rep P j S k))
  | go (A B S κ κ' k) : kd κ = kd κ' + 1 → lv κ' < N → (∀ f ∈ A, lv κ' < lv f.2) →
      Lb N (plug (A ++ B) (pt S κ nil)) (plug (A ++ B) (it S κ' A k))

section code
variable (N : ℕ)
def rs : ℕ → F | 0 => nil | i + 1 => pt (rs i) N nil
def co : F → F
  | nil => nil
  | pt S κ nil => pt (co S) N (rs N (kd κ))
  | pt S κ (pt T l X) => pt (co S) N (pt (rs N (kd κ)) (lv κ) (co (pt T l X)))
theorem co_leaf (S κ) : co N (pt S κ nil) = pt (co N S) N (rs N (kd κ)) := by rw [co]
theorem co_pt (S κ) {X : F} (h : X ≠ nil) :
    co N (pt S κ X) = pt (co N S) N (pt (rs N (kd κ)) (lv κ) (co N X)) := by
  cases X with
  | nil => exact absurd rfl h
  | pt => rw [co]
def cc : Ctx → Ctx
  | [] => []
  | (P, κ) :: C => (rs N (kd κ), lv κ) :: (co N P, N) :: cc C
theorem cc_app (A B : Ctx) : cc N (A ++ B) = cc N A ++ cc N B := by
  induction A with
  | nil => rfl
  | cons f A ih => simp [cc, ih]
theorem co_plug : ∀ (C : Ctx) {X : F}, X ≠ nil → co N (plug C X) = plug (cc N C) (co N X)
  | [], _, _ => rfl
  | (P, κ) :: C, X, h => by
    show co N (plug C (pt P κ X)) = _
    rw [co_plug C (by simp), co_pt _ _ _ h]; rfl

local notation:50 a " ⟶* " b => ReflTransGen (Step (Free Set.univ)) a b
theorem exU (i C) : ∃ A B, C = A ++ B ∧ Free Set.univ i A B := ⟨[], C, rfl, .inl rfl⟩

theorem co_le (C : Ctx) (S κ) (X : F) :
    plug C (pt (co N S) N (pt (rs N (kd κ)) (lv κ) (co N X))) ⟶* plug C (co N (pt S κ X)) := by
  cases X with
  | nil =>
    rw [co_leaf]
    exact (erase' exU ((co N S, N) :: C) _ _ _).tail (rem' exU ((co N S, N) :: C) _ _)
  | pt T l Y => rw [co_pt N S κ (show pt T l Y ≠ nil by simp)]

theorem it_le (S κ) (A C : Ctx) : ∀ n,
    plug C (pt (co N S) N (it (rs N (kd κ)) (lv κ) ((co N S, N) :: cc N A) n)) ⟶*
      plug C (co N (it S κ A n))
  | 0 => (erase' exU C _ _ _).tail (rem' exU C _ _)
  | n + 1 => by
    show plug C (pt (co N S) N (pt (rs N (kd κ)) (lv κ) (plug (cc N A) (pt (co N S) N _)))) ⟶*
      plug C (co N (pt S κ (plug A (it S κ A n))))
    refine ReflTransGen.trans ?_ (co_le N C S κ _)
    have h := it_le S κ A (cc N A ++ (rs N (kd κ), lv κ) :: (co N S, N) :: C) n
    rw [plug_app, plug_app] at h
    by_cases e : it S κ A n = nil
    · refine ReflTransGen.trans h ?_
      rw [e]
      show plug C (pt (co N S) N (pt (rs N (kd κ)) (lv κ) (plug (cc N A) nil))) ⟶* _
      cases A with
      | nil => exact .refl
      | cons f A =>
        obtain ⟨P, k⟩ := f
        have q := co_le N (cc N A ++ (rs N (kd κ), lv κ) :: (co N S, N) :: C) P k nil
        rw [plug_app, plug_app, ← co_plug _ A (by simp)] at q
        exact q
    · rw [co_plug _ A e]; exact h

theorem code {w v : F} (s : Lb N w v) : TransGen (Step (Free Set.univ)) (co N w) (co N v) := by
  cases s with
  | top κ => rw [co_leaf]; exact .tail' (erase' exU [] _ _ _) (rem' exU [] _ _)
  | zero P j B S κ k =>
    set C := cc N B
    have hj : plug ((P, j) :: B) (pt S κ nil) = plug B (pt P j (pt S κ nil)) := rfl
    rw [hj, co_plug _ B (by simp), co_pt _ _ _ (by simp), co_leaf]
    have h1 : plug C (pt (co N P) N (pt (rs N (kd j)) (lv j) (pt (co N S) N (rs N (kd κ))))) ⟶*
        plug C (pt (co N P) N (pt (rs N (kd j)) (lv j) (pt (co N S) 0 nil))) :=
      (erase' exU ((rs N (kd j), lv j) :: (co N P, N) :: C) _ _ _).trans
        (lower exU ((rs N (kd j), lv j) :: (co N P, N) :: C) _ (Nat.zero_le _))
    have h2 : TransGen (Step (Free Set.univ))
        (plug C (pt (co N P) N (pt (rs N (kd j)) (lv j) (pt (co N S) 0 nil))))
        (plug C (pt (co N P) N (pt (pt (rs N (kd j)) (lv j) (co N S)) (lv j) (co N S)))) :=
      .single (Step.zero (rs N (kd j)) (lv j) ((co N P, N) :: C) (co N S) 1)
    have h3 : plug C (pt (co N P) N (pt (pt (rs N (kd j)) (lv j) (co N S)) (lv j) (co N S))) ⟶*
        plug C (pt (co N P) N (pt (pt (rs N (kd j)) (lv j) (co N S)) 0 nil)) :=
      (erase' exU ((co N P, N) :: C) _ _ _).trans (lower exU ((co N P, N) :: C) _ (Nat.zero_le _))
    have h4 : plug C (pt (co N P) N (pt (pt (rs N (kd j)) (lv j) (co N S)) 0 nil)) ⟶*
        plug C (rep (co N P) N (pt (rs N (kd j)) (lv j) (co N S)) k) :=
      .single (Step.zero (co N P) N C _ k)
    have h6 : co N (plug B (rep P j S k)) = plug C (co N (rep P j S k)) :=
      co_plug _ B (by cases k <;> simp [rep])
    rw [h6]
    by_cases e : S = nil
    · subst e
      have h7 : ∀ k, co N (rep P j nil k) = rep (co N P) N (rs N (kd j)) k := by
        intro k
        induction k with
        | zero => exact co_leaf ..
        | succ k ih => show co N (pt (rep P j nil k) j nil) = _; rw [co_leaf, ih]; rfl
      rw [h7]
      refine TransGen.tail' ((erase' exU ((co N P, N) :: C) _ _ _).trans
        (lower exU ((co N P, N) :: C) _ (Nat.zero_le _))) (Step.zero (co N P) N C _ k)
    · have h7 : ∀ k, co N (rep P j S k) = rep (co N P) N (pt (rs N (kd j)) (lv j) (co N S)) k := by
        intro k
        induction k with
        | zero => exact co_pt _ _ _ e
        | succ k ih => show co N (pt (rep P j S k) j S) = _; rw [co_pt _ _ _ e, ih]; rfl
      rw [h7]
      exact TransGen.trans_left (TransGen.trans_right h1 h2) (h3.trans h4)
  | go A B S κ κ' k hk hN hA =>
    rw [co_plug _ (A ++ B) (by simp), co_leaf, cc_app, hk]
    have a0 : plug (cc N A ++ cc N B) (pt (co N S) N (rs N (kd κ' + 1))) ⟶*
        plug (cc N A ++ cc N B) (pt (co N S) N (pt (rs N (kd κ')) (lv κ' + 1) nil)) :=
      lower exU ((co N S, N) :: (cc N A ++ cc N B)) (rs N (kd κ')) hN
    have a := Step.go (Ok := Free Set.univ) ((co N S, N) :: cc N A) (cc N B) (rs N (kd κ')) (lv κ') k
      (.inr ⟨Set.mem_univ _, by
        intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact hN
        · have : ∀ A : Ctx, (∀ f ∈ A, lv κ' < lv f.2) → ∀ f ∈ cc N A, lv κ' + 1 ≤ f.2 := by
            intro A
            induction A with
            | nil => simp [cc]
            | cons g A ih =>
              intro q f hf
              rcases List.mem_cons.1 hf with rfl | hf
              · exact q g (by simp)
              · rcases List.mem_cons.1 hf with rfl | hf
                · exact hN
                · exact ih (fun f hf => q f (by simp [hf])) f hf
          exact this A hA f hf⟩)
    refine TransGen.trans_left (TransGen.tail' a0 a) ?_
    refine ReflTransGen.trans (it_le N S κ' A (cc N A ++ cc N B) k) ?_
    by_cases e : it S κ' A k = nil
    · rw [e]
      show plug _ nil ⟶* _
      rw [← cc_app]
      cases A ++ B with
      | nil => exact .refl
      | cons f D =>
        obtain ⟨P, k⟩ := f
        show _ ⟶* co N (plug D (pt P k nil))
        rw [co_plug _ D (by simp)]
        exact co_le N (cc N D) P k nil
    · rw [co_plug _ _ e, cc_app]

theorem lb_wf : WellFounded fun v w => Lb N w v :=
  Subrelation.wf (fun {_ _} s => transGen_swap.1 (code N s)) (InvImage.wf (co N) (free_wf Set.univ).transGen)
end code

/-! ### The numbers -/

/-- Leaves of kind 2, one before the other, also inside points of kind 0. -/
def m : F → ℕ
  | nil => 0
  | pt S κ X => max (m S) (if kd κ = 2 then m S + 1 else if kd κ = 0 then m X else 0)

variable (M : ℕ)
/-- Good numbers in a list. `t`: the list stands in a point of kind 1, or at the bottom. -/
def Iv : Bool → F → Prop
  | _, nil => True
  | t, pt S κ X => Iv t S ∧ (X = nil ∨ m X ≤ M ∧
      (kd κ = 0 ∧ Iv false X ∧ 2 * m X ≤ lv κ ∨
       kd κ = 1 ∧ Iv true X ∧ (t = true → 2 * M + 1 ≤ lv κ) ∧ (t = false → 2 * m S < lv κ)))
/-- In what kind of list the end of a path stands. -/
def ty : Ctx → Bool → Bool | [], t => t | (_, κ) :: _, _ => decide (kd κ = 1)

theorem m_le (S κ X) : m S ≤ m (pt S κ X) := le_max_left _ _
theorem m_one {κ} (h : kd κ = 1) (S X) : m (pt S κ X) = m S := by simp [m, h]
theorem m_zero {κ} (h : kd κ = 0) (S X) : m (pt S κ X) = max (m S) (m X) := by simp [m, h]
theorem m_two {κ} (h : kd κ = 2) (S X) : m (pt S κ X) = m S + 1 := by simp [m, h]

variable {M}
theorem weaken : ∀ {X : F}, Iv M true X → m X ≤ M → Iv M false X
  | nil, _, _ => trivial
  | pt S κ X, h, hm => by
    have hs := (m_le S κ X).trans hm
    refine ⟨weaken h.1 hs, h.2.imp id fun q => ⟨q.1, q.2.imp id fun q => ⟨q.1, q.2.1, by simp, fun _ => ?_⟩⟩⟩
    have := q.2.2.1 rfl; omega
theorem weak {t} {X : F} (h : Iv M t X) (hm : m X ≤ M) : Iv M false X := by
  cases t with
  | false => exact h
  | true => exact weaken h hm

theorem sub : ∀ (C : Ctx) {t} {X : F}, X ≠ nil → Iv M t (plug C X) → m (plug C X) ≤ M →
    Iv M (ty C t) X ∧ m X ≤ M
  | [], _, _, _, h, hm => ⟨h, hm⟩
  | (P, κ) :: C, t, X, hX, h, hm => by
    obtain ⟨h1, -⟩ := sub C (X := pt P κ X) (by simp) h hm
    obtain ⟨q1, q2 | q2⟩ := h1.2.resolve_left hX
    · exact ⟨by simpa [ty, q2.1] using q2.2.1, q1⟩
    · exact ⟨by simpa [ty, q2.1] using q2.2.1, q1⟩

/-- The end of a path is replaced. -/
theorem repl : ∀ (C : Ctx) {t} {X X' : F}, X ≠ nil → Iv M t (plug C X) → m (plug C X) ≤ M →
    Iv M (ty C t) X' → m X' ≤ M → (ty C t = false → m X' ≤ m X) →
    Iv M t (plug C X') ∧ m (plug C X') ≤ M ∧ (t = false → m (plug C X') ≤ m (plug C X))
  | [], _, _, _, _, _, _, h1, h2, h3 => ⟨h1, h2, h3⟩
  | (P, κ) :: C, t, X, X', hX, h, hm, h1, h2, h3 => by
    obtain ⟨a, am⟩ := sub C (X := pt P κ X) (by simp) h hm
    obtain ⟨q1, q⟩ := a.2.resolve_left hX
    have pm := (m_le P κ X).trans am
    refine repl C (X := pt P κ X) (X' := pt P κ X') (by simp) h hm ?_ ?_ ?_
    · refine ⟨a.1, .inr ⟨h2, ?_⟩⟩
      rcases q with q | q
      · simp only [ty, q.1] at h1 h3
        have := h3 (by simp)
        exact .inl ⟨q.1, by simpa using h1, by omega⟩
      · simp only [ty, q.1] at h1
        exact .inr ⟨q.1, by simpa using h1, q.2.2⟩
    · rcases q with q | q
      · rw [m_zero q.1]; exact max_le pm h2
      · rw [m_one q.1]; exact pm
    · intro _
      rcases q with q | q
      · simp only [ty, q.1] at h3
        rw [m_zero q.1, m_zero q.1]; exact max_le_max le_rfl (h3 (by simp))
      · rw [m_one q.1, m_one q.1]

/-- What a leaf of kind 1 passes has greater numbers. -/
theorem pass_one : ∀ (A : Ctx) {X : F}, X ≠ nil → Iv M false (plug A X) → m (plug A X) ≤ M →
    (∀ f ∈ A, kd f.2 = 1) → ∀ f ∈ A, 2 * m (plug A X) < lv f.2
  | [], _, _, _, _, _ => by simp
  | (P, κ) :: A, X, hX, h, hm, k => by
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · have hk : kd κ = 1 := k (P, κ) (by simp)
      obtain ⟨a, am⟩ := sub A (X := pt P κ X) (by simp) h hm
      obtain ⟨-, q | q⟩ := a.2.resolve_left hX
      · omega
      · cases A with
        | nil =>
          have := q.2.2.2 rfl
          show 2 * m (pt P κ X) < _
          rw [m_one hk]; exact this
        | cons g A =>
          have e : ty (g :: A) false = true := by
            simp only [ty, decide_eq_true_eq]; exact k g (by simp)
          have := q.2.2.1 e
          show 2 * m (plug (g :: A) (pt P κ X)) < _
          have hm' : m (plug (g :: A) (pt P κ X)) ≤ M := hm
          show _ < lv κ
          omega
    · exact pass_one A (X := pt P κ X) (by simp) h hm (fun f hf => k f (by simp [hf])) f hf
/-- What a leaf of kind 2 passes has greater numbers. -/
theorem pass_two : ∀ (A : Ctx) {t} {X : F}, X ≠ nil → Iv M t (plug A X) → m (plug A X) ≤ M →
    (∀ f ∈ A, kd f.2 = 0) → ∀ f ∈ A, 2 * m X ≤ lv f.2
  | [], _, _, _, _, _, _ => by simp
  | (P, κ) :: A, t, X, hX, h, hm, k => by
    have hk : kd κ = 0 := k (P, κ) (by simp)
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · obtain ⟨a, -⟩ := sub A (X := pt P κ X) (by simp) h hm
      obtain ⟨-, q | q⟩ := a.2.resolve_left hX
      · exact q.2.2
      · omega
    · have := pass_two A (X := pt P κ X) (by simp) h hm (fun f hf => k f (by simp [hf])) f hf
      rw [m_zero hk] at this
      have := le_max_right (m P) (m X)
      omega

/-! ### Each call keeps the numbers good -/

theorem good_zero {P S : F} {j κ : ℕ} {B : Ctx} (h : Iv M true (plug ((P, j) :: B) (pt S κ nil)))
    (hm : m (plug ((P, j) :: B) (pt S κ nil)) ≤ M) (k : ℕ) :
    Iv M true (plug B (rep P j S k)) ∧ m (plug B (rep P j S k)) ≤ M := by
  obtain ⟨a, am⟩ := sub B (X := pt P j (pt S κ nil)) (by simp) h hm
  obtain ⟨q1, q⟩ := a.2.resolve_left (by simp)
  have ms := m_le S κ nil
  have key : ∀ k, Iv M (ty B true) (rep P j S k) ∧ m (rep P j S k) ≤ m (pt P j (pt S κ nil)) ∧
      (kd j = 1 → m (rep P j S k) = m P) := by
    have one : ∀ R, Iv M (ty B true) R → m R ≤ m (pt P j (pt S κ nil)) → (kd j = 1 → m R = m P) →
        Iv M (ty B true) (pt R j S) ∧ m (pt R j S) ≤ m (pt P j (pt S κ nil)) ∧ (kd j = 1 → m (pt R j S) = m P) := by
      intro R r1 r2 r3
      rcases q with q | q
      · refine ⟨⟨r1, .inr ⟨ms.trans q1, .inl ⟨q.1, q.2.1.1, by omega⟩⟩⟩, ?_, fun e => by omega⟩
        rw [m_zero q.1]
        refine max_le r2 ?_
        rw [m_zero q.1]; exact ms.trans (le_max_right _ _)
      · refine ⟨⟨r1, .inr ⟨ms.trans q1, .inr ⟨q.1, q.2.1.1, q.2.2.1, by rw [r3 q.1]; exact q.2.2.2⟩⟩⟩, ?_, fun e => ?_⟩
        · rw [m_one q.1]; exact r2
        · rw [m_one q.1]; exact r3 q.1
    intro k
    induction k with
    | zero => exact one P a.1 (m_le _ _ _) fun _ => rfl
    | succ k ih => exact one _ ih.1 ih.2.1 ih.2.2
  obtain ⟨r1, r2, -⟩ := key k
  obtain ⟨z1, z2, -⟩ := repl B (X := pt P j (pt S κ nil)) (by simp) h hm r1 (r2.trans am) fun _ => r2
  exact ⟨z1, z2⟩

theorem good_one {S : F} {κ : ℕ} {A B : Ctx} (hκ : kd κ = 1) (h : Iv M true (plug (A ++ B) (pt S κ nil)))
    (hm : m (plug (A ++ B) (pt S κ nil)) ≤ M) (hA : ∀ f ∈ A, kd f.2 = 1) :
    ∃ κ', kd κ' = 0 ∧ lv κ' < 2 * M + 2 ∧ (∀ f ∈ A, lv κ' < lv f.2) ∧ ∀ n,
      Iv M true (plug (A ++ B) (it S κ' A n)) ∧ m (plug (A ++ B) (it S κ' A n)) ≤ M := by
  set X := pt S κ nil with hX
  have nX : X ≠ nil := by simp [hX]
  have nA : plug A X ≠ nil := plug_ne A nX
  rw [plug_app] at h hm
  obtain ⟨a, am⟩ := sub B nA h hm
  have a' := weak a am
  refine ⟨3 * (2 * m (plug A X)) + 0, kd_mk (by omega), by rw [lv_mk (by omega)]; omega, ?_, ?_⟩
  · rw [lv_mk (by omega)]; exact pass_one A nX a' am hA
  generalize hκ' : 3 * (2 * m (plug A X)) + 0 = κ'
  have k0 : kd κ' = 0 := by rw [← hκ']; exact kd_mk (by omega)
  have l0 : lv κ' = 2 * m (plug A X) := by rw [← hκ']; exact lv_mk (by omega)
  have mX : m X = m S := m_one hκ _ _
  obtain ⟨s1, sm⟩ := sub A nX a' am
  obtain ⟨s2, -⟩ := sub A nX a am
  have key : ∀ n, Iv M (ty A false) (it S κ' A n) ∧ Iv M (ty A (ty B true)) (it S κ' A n) ∧
      m (it S κ' A n) ≤ M ∧ (A = [] → m (it S κ' A n) ≤ m X) := by
    intro n
    induction n with
    | zero => exact ⟨s1.1, s2.1, by show m S ≤ M; omega, fun _ => by show m S ≤ _; omega⟩
    | succ n ih =>
      have e : ty A false = false → m (it S κ' A n) ≤ m X := by
        intro e
        cases A with
        | nil => exact ih.2.2.2 rfl
        | cons g A => simp [ty, hA g (by simp)] at e
      obtain ⟨y1, y2, y3⟩ := repl A nX a' am ih.1 ih.2.2.1 e
      have y3 := y3 rfl
      have p : m (plug A (it S κ' A n)) ≤ M ∧ (kd κ' = 0 ∧ Iv M false (plug A (it S κ' A n)) ∧
        2 * m (plug A (it S κ' A n)) ≤ lv κ') := ⟨y2, k0, y1, by omega⟩
      refine ⟨⟨s1.1, .inr ⟨p.1, .inl p.2⟩⟩, ⟨s2.1, .inr ⟨p.1, .inl p.2⟩⟩, ?_, fun e => ?_⟩
      · show m (pt S κ' _) ≤ M
        rw [m_zero k0]; exact max_le (by omega) y2
      · show m (pt S κ' _) ≤ _
        rw [m_zero k0]
        subst e
        exact max_le (by omega) y3
  intro n
  obtain ⟨r1, r2, r3, r4⟩ := key n
  have e : ty A (ty B true) = false → m (it S κ' A n) ≤ m X := by
    intro e
    cases A with
    | nil => exact r4 rfl
    | cons g A => simp [ty, hA g (by simp)] at e
  obtain ⟨y1, y2, y3⟩ := repl A nX a am r2 r3 e
  rw [plug_app]
  obtain ⟨z1, z2, -⟩ := repl B nA h hm y1 y2 y3
  exact ⟨z1, z2⟩

theorem good_two {S : F} {κ : ℕ} {A B : Ctx} (hκ : kd κ = 2) (h : Iv M true (plug (A ++ B) (pt S κ nil)))
    (hm : m (plug (A ++ B) (pt S κ nil)) ≤ M) (hA : ∀ f ∈ A, kd f.2 = 0) (hB : ty B true = true) :
    ∃ κ', kd κ' = 1 ∧ lv κ' < 2 * M + 2 ∧ (∀ f ∈ A, lv κ' < lv f.2) ∧ ∀ n,
      Iv M true (plug (A ++ B) (it S κ' A n)) ∧ m (plug (A ++ B) (it S κ' A n)) ≤ M := by
  set X := pt S κ nil with hX
  have nX : X ≠ nil := by simp [hX]
  have nA : plug A X ≠ nil := plug_ne A nX
  rw [plug_app] at h hm
  obtain ⟨a, am⟩ := sub B nA h hm
  rw [hB] at a
  have mX : m X = m S + 1 := m_two hκ _ _
  obtain ⟨s1, sm⟩ := sub A nX a am
  obtain ⟨μ, m1, m2, m3, m4⟩ : ∃ μ, μ < 2 * M + 2 ∧ (∀ f ∈ A, μ < lv f.2) ∧
      (ty A true = true → 2 * M + 1 ≤ μ) ∧ (ty A true = false → 2 * m S < μ) := by
    cases A with
    | nil => exact ⟨2 * M + 1, by omega, by simp, fun _ => le_rfl, by simp [ty]⟩
    | cons g A =>
      refine ⟨2 * m S + 1, by omega, fun f hf => ?_, fun e => ?_, fun _ => by omega⟩
      · have := pass_two (g :: A) nX a am hA f hf; omega
      · simp [ty, hA g (by simp)] at e
  refine ⟨3 * μ + 1, kd_mk (by omega), by rw [lv_mk (by omega)]; exact m1, by rw [lv_mk (by omega)]; exact m2, ?_⟩
  generalize hκ' : 3 * μ + 1 = κ'
  have k0 : kd κ' = 1 := by rw [← hκ']; exact kd_mk (by omega)
  have l0 : lv κ' = μ := by rw [← hκ']; exact lv_mk (by omega)
  have key : ∀ n, Iv M (ty A true) (it S κ' A n) ∧ m (it S κ' A n) = m S := by
    intro n
    induction n with
    | zero => exact ⟨s1.1, rfl⟩
    | succ n ih =>
      obtain ⟨y1, y2, -⟩ := repl A nX a am ih.1 (by omega) fun _ => by omega
      exact ⟨⟨s1.1, .inr ⟨y2, .inr ⟨k0, y1, by rw [l0]; exact m3, by rw [l0]; exact m4⟩⟩⟩, m_one k0 _ _⟩
  intro n
  obtain ⟨r1, r2⟩ := key n
  obtain ⟨y1, y2, -⟩ := repl A nX a am r1 (by omega) fun _ => by omega
  rw [plug_app]
  obtain ⟨z1, z2, -⟩ := repl B nA h hm (by rw [hB]; exact y1) y2 fun e => by rw [hB] at e; cases e
  exact ⟨z1, z2⟩

/-! ### Without the numbers -/

def er : F → F | nil => nil | pt S κ X => pt (er S) (kd κ) (er X)
def ec (C : Ctx) : Ctx := C.map fun f => (er f.1, kd f.2)
theorem er_plug : ∀ (C : Ctx) (X : F), er (plug C X) = plug (ec C) (er X)
  | [], _ => rfl
  | (P, κ) :: C, X => er_plug C (pt P κ X)
theorem er_it (S κ) (A : Ctx) : ∀ n, er (it S κ A n) = it (er S) (kd κ) (ec A) n
  | 0 => rfl
  | n + 1 => by
    show pt (er S) (kd κ) (er (plug A (it S κ A n))) = _
    rw [er_plug, er_it S κ A n]; rfl
theorem er_rep (P j S) : ∀ n, er (rep P j S n) = rep (er P) (kd j) (er S) n
  | 0 => rfl
  | n + 1 => by show pt (er (rep P j S n)) (kd j) (er S) = _; rw [er_rep P j S n]; rfl
theorem leaf_ex : ∀ X : F, X ≠ nil → ∃ C S κ, X = plug C (pt S κ nil)
  | nil, h => absurd rfl h
  | pt S κ nil, _ => ⟨[], S, κ, rfl⟩
  | pt S κ (pt T l Y), _ => by
    obtain ⟨C, S', κ', e⟩ := leaf_ex (pt T l Y) (by simp)
    exact ⟨C ++ [(S, κ)], S', κ', by rw [plug_app, ← e]; rfl⟩

/-- Kind 2 at leaves only, no greater kinds. -/
def Two : F → Prop | nil => True | pt S k X => Two S ∧ k ≤ 2 ∧ (X ≠ nil → k ≤ 1) ∧ Two X

/-- What is asked of the rule, on paths with points of kinds 0 and 1. -/
structure Cyc (Ok : ℕ → Ctx → Ctx → Prop) : Prop where
  one : ∀ A B, Ok 1 A B → (∀ f ∈ A ++ B, f.2 ≤ 1) → ∀ f ∈ A, f.2 = 1
  two : ∀ A B, Ok 2 A B → (∀ f ∈ A ++ B, f.2 ≤ 1) → (∀ f ∈ A, f.2 = 0) ∧ ∀ f B', B = f :: B' → f.2 = 1

theorem low_path : ∀ (C : Ctx) {t} {X : F}, X ≠ nil → Iv M t (plug C X) → m (plug C X) ≤ M →
    ∀ f ∈ C, kd f.2 ≤ 1
  | [], _, _, _, _, _ => by simp
  | (P, κ) :: C, t, X, hX, h, hm => by
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · obtain ⟨a, -⟩ := sub C (X := pt P κ X) (by simp) h hm
      obtain ⟨-, q | q⟩ := a.2.resolve_left hX
      · show kd κ ≤ 1; omega
      · show kd κ ≤ 1; omega
    · exact low_path C (X := pt P κ X) (by simp) h hm f hf

theorem lift {Ok : ℕ → Ctx → Ctx → Prop} (ok : Cyc Ok) {x w v : F} (h : Iv M true x) (hm : m x ≤ M)
    (e : er x = w) (s : Step Ok w v) : ∃ x', er x' = v ∧ (Iv M true x' ∧ m x' ≤ M) ∧ Lb (2 * M + 2) x x' := by
  have nx : x ≠ nil := by
    rintro rfl
    change nil = w at e
    subst e
    generalize e : (nil : F) = w at s
    cases s with
    | top => cases e
    | zero P j B S k => exact absurd e.symm (plug_ne _ (by simp))
    | go A B S i k h => exact absurd e.symm (plug_ne _ (by simp))
  obtain ⟨C, S, κ, rfl⟩ := leaf_ex x nx
  rw [er_plug] at e
  change plug (ec C) (pt (er S) (kd κ) nil) = w at e
  cases s with
  | top S' =>
    obtain ⟨h1, h2, h3⟩ := plug_inj (C' := []) e
    obtain rfl : C = [] := by simpa [ec] using h1
    exact ⟨S, h2, ⟨h.1, (m_le _ _ _).trans hm⟩, .top S κ⟩
  | zero P j B S' k =>
    obtain ⟨h1, rfl, h3⟩ := plug_inj e
    cases C with
    | nil => cases h1
    | cons g C =>
      obtain ⟨P', j'⟩ := g
      simp only [ec, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h1
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
      exact ⟨plug C (rep P' j' S k), by rw [er_plug, er_rep]; rfl, good_zero h hm k, .zero ..⟩
  | go A B S' i k hO =>
    obtain ⟨h1, rfl, h3⟩ := plug_inj e
    obtain ⟨A', B', rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 h1
    have low := low_path (A' ++ B') (by simp) h hm
    have low' : ∀ f ∈ ec A' ++ ec B', f.2 ≤ 1 := by
      intro f hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (show f ∈ ec (A' ++ B') by rw [h1]; exact hf)
      exact low g hg
    have hi : i = 0 ∨ i = 1 := by have := kd_lt κ; omega
    have fin : ∀ κ', kd κ' = i → lv κ' < 2 * M + 2 → (∀ f ∈ A', lv κ' < lv f.2) →
        (∀ n, Iv M true (plug (A' ++ B') (it S κ' A' n)) ∧ m (plug (A' ++ B') (it S κ' A' n)) ≤ M) →
        ∃ x', er x' = plug (ec A' ++ ec B') (it (er S) i (ec A') k) ∧ (Iv M true x' ∧ m x' ≤ M) ∧
          Lb (2 * M + 2) (plug (A' ++ B') (pt S κ nil)) x' := by
      intro κ' k1 k2 k3 k4
      refine ⟨_, ?_, k4 k, .go A' B' S κ κ' k (by omega) k2 k3⟩
      rw [er_plug, er_it, k1]; simp [ec]
    rcases hi with rfl | rfl
    · have hA := ok.one _ _ hO low'
      obtain ⟨κ', k1, k2, k3, k4⟩ := good_one (A := A') (B := B') (κ := κ) (by omega) h hm fun f hf =>
        hA (er f.1, kd f.2) (List.mem_map.2 ⟨f, hf, rfl⟩)
      exact fin κ' k1 k2 k3 k4
    · obtain ⟨hA, hB⟩ := ok.two _ _ hO low'
      obtain ⟨κ', k1, k2, k3, k4⟩ := good_two (A := A') (B := B') (κ := κ) (by omega) h hm (fun f hf =>
        hA (er f.1, kd f.2) (List.mem_map.2 ⟨f, hf, rfl⟩)) (by
          cases B' with
          | nil => rfl
          | cons g B' =>
            have := hB (er g.1, kd g.2) (ec B') rfl
            simp only [ty, decide_eq_true_eq]; exact this)
      exact fin κ' k1 k2 k3 k4

/-- The start: all numbers large. -/
def sz : F → ℕ | nil => 0 | pt S _ X => sz S + sz X + 1
def lb (L : ℕ) : F → F | nil => nil | pt S k X => pt (lb L S) (3 * L + k) (lb L X)
theorem er_lb (L) : ∀ w : F, Two w → er (lb L w) = w
  | nil, _ => rfl
  | pt S k X, h => by
    show pt (er (lb L S)) (kd (3 * L + k)) (er (lb L X)) = _
    rw [er_lb L S h.1, er_lb L X h.2.2.2, kd_mk (by have := h.2.1; omega)]
theorem m_sz : ∀ X : F, m X ≤ sz X
  | nil => le_rfl
  | pt S κ X => by
    have h1 := m_sz S
    have h2 := m_sz X
    show max (m S) _ ≤ sz S + sz X + 1
    refine max_le (by omega) ?_
    split_ifs <;> omega
theorem sz_lb (L) : ∀ w : F, sz (lb L w) = sz w
  | nil => rfl
  | pt S k X => by show sz (lb L S) + sz (lb L X) + 1 = _; rw [sz_lb L S, sz_lb L X]; rfl
theorem iv_lb : ∀ (w : F) (t : Bool), Two w → sz w ≤ M → Iv M t (lb (2 * M + 1) w)
  | nil, _, _, _ => trivial
  | pt S k X, t, h, hs => by
    have hs : sz S + sz X + 1 ≤ M := hs
    refine ⟨iv_lb S t h.1 (by omega), ?_⟩
    by_cases e : X = nil
    · exact .inl (by rw [e]; rfl)
    · have k1 := h.2.2.1 e
      have a : m (lb (2 * M + 1) X) ≤ M := (m_sz _).trans (by rw [sz_lb]; omega)
      have b : m (lb (2 * M + 1) S) ≤ M := (m_sz _).trans (by rw [sz_lb]; omega)
      have l : lv (3 * (2 * M + 1) + k) = 2 * M + 1 := lv_mk (by omega)
      have d : kd (3 * (2 * M + 1) + k) = k := kd_mk (by omega)
      refine .inr ⟨a, ?_⟩
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · exact .inl ⟨d, iv_lb X false h.2.2.2 (by omega), by rw [l]; omega⟩
      · exact .inr ⟨d, iv_lb X true h.2.2.2 (by omega), fun _ => by rw [l], fun _ => by rw [l]; omega⟩

/-- **The cycle does no harm.** Kind 1 passes kind 1, kind 2 passes kind 0 up to the first point of kind 1:
all runs end, from every forest in which kind 2 occurs at leaves only. -/
theorem cycle_wf {Ok : ℕ → Ctx → Ctx → Prop} (ok : Cyc Ok) (w : F) (hw : Two w) : Acc (Dn Ok) w := by
  have key : ∀ x : F, Iv (sz w) true x → m x ≤ sz w → Acc (Dn Ok) (er x) := by
    intro x
    induction x using (lb_wf (2 * sz w + 2)).induction with
    | _ x ih =>
      intro h hm
      refine ⟨_, fun v s => ?_⟩
      obtain ⟨x', rfl, h', s'⟩ := lift ok h hm rfl s
      exact ih x' s' h'.1 h'.2
  have := key (lb (2 * sz w + 1) w) (iv_lb w true hw le_rfl) ((m_sz _).trans (by rw [sz_lb]))
  rwa [er_lb _ w hw] at this

/-- For tables with greatest reach: `0 ∉ P 1`, `1 ∉ P 2`, `0 ∈ P 2`. -/
theorem cycle_tab {P : ℕ → ℕ → Prop} (h1 : ¬ P 1 0) (h2 : ¬ P 2 1) (h3 : P 2 0) (w : F) (hw : Two w) :
    Acc (Dn (FoothillTables.Tab P)) w := by
  refine cycle_wf ⟨fun A B q l f hf => ?_, fun A B q l => ⟨fun f hf => ?_, fun f B' e => ?_⟩⟩ w hw
  · have := l f (by simp [hf])
    rcases (show f.2 = 0 ∨ f.2 = 1 by omega) with e | e
    · exact absurd (e ▸ q.1 f hf) h1
    · exact e
  · have := l f (by simp [hf])
    rcases (show f.2 = 0 ∨ f.2 = 1 by omega) with e | e
    · exact e
    · exact absurd (e ▸ q.1 f hf) h2
  · have := l f (by simp [e])
    rcases (show f.2 = 0 ∨ f.2 = 1 by omega) with e' | e'
    · exact absurd (e' ▸ h3) (q.2 f B' e)
    · exact e'

end LogicUnity.FoothillCycle

#print axioms LogicUnity.FoothillCycle.lb_wf
#print axioms LogicUnity.FoothillCycle.cycle_wf
#print axioms LogicUnity.FoothillCycle.cycle_tab
