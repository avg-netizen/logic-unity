import LogicUnity.CrossRepo.RoadFootOnesLow

/-!
# Only bounds 0 at the end: the lower half, with any swallowed kinds between

As `RoadFootOnesLow`, for lists without a bound 1 behind the last kind without a bound. T = K + 1. A T-point whose contents begin with i empty T-points is one
point of the i-th kind with the bound 0. The kinds in use may lie anywhere among the others (`κ`), so kinds with bounds 0 or 1 between them are allowed.
-/

namespace LogicUnity.CrossRepo.RoadFootAllLow
open Relation Ordinal RoadFootReachMono RoadFootReachMono.F RoadFootReachEnds
open RoadFootReachOne (Li Fr lift_rank)
open RoadFootRankLow (uniq)
open RoadFootTwoAll (start)
open RoadFootOnesLow (tw U u_go w_go plug_li it_li)

/-- Where a row stands: anywhere, or in a T-point that begins with i empty T-points. -/
inductive Mo | r | o (i : ℕ)
def bs (K : ℕ) : Mo → F | .r => nil | .o i => tw K i
section
variable (K e : ℕ) (κ : ℕ → ℕ)
inductive Im : Mo → F → F → Prop
  | base (M) : Im M (bs K M) nil
  | low {M S s k X x} : k ≤ K → Im M S s → Im .r X x → Im M (pt S k X) (pt s (κ k) x)
  | one {S s i Y y} : i ≤ e → Im .r S s → Im (.o i) Y y → Im .r (pt S (K + 1) Y) (pt s (κ (K + 1 + i)) y)
inductive ImC : Mo → Ctx → Ctx → Prop
  | nil : ImC .r [] []
  | low {M C C' S s k} : ImC M C C' → k ≤ K → Im K e κ M S s → ImC .r ((S, k) :: C) ((s, κ k) :: C')
  | one {C C' S s i} : ImC .r C C' → i ≤ e → Im K e κ .r S s → ImC (.o i) ((S, K + 1) :: C) ((s, κ (K + 1 + i)) :: C')
inductive Lf : Mo → F → F → Prop
  | low {M S s k} : Im K e κ M S s → k ≤ K → Lf M (pt S k nil) (pt s (κ k) nil)
  | one {S s i} : Im K e κ .r S s → i ≤ e → Lf .r (pt S (K + 1) (tw K i)) (pt s (κ (K + 1 + i)) nil)
end
section
variable {K e : ℕ} {κ : ℕ → ℕ}
theorem plug_im {M C C'} (h : ImC K e κ M C C') : ∀ {X x}, Im K e κ M X x → Im K e κ .r (plug C X) (plug C' x) := by
  induction h with
  | nil => exact fun h => h
  | low _ hk hS ih => exact fun h => ih (.low hk hS h)
  | one _ hi hS ih => exact fun h => ih (.one hi hS h)
theorem inv {M X x} (h : Im K e κ M X x) : ∀ {C C'}, ImC K e κ M C C' → (X = bs K M ∧ x = nil) ∨
    ∃ M' D D' Z z, ImC K e κ M' D D' ∧ Lf K e κ M' Z z ∧ plug C X = plug D Z ∧ plug C' x = plug D' z := by
  induction h with
  | base M => exact fun _ => .inl ⟨rfl, rfl⟩
  | low hk hS _ _ ih =>
    intro C C' hC
    rcases ih (.low hC hk hS) with ⟨rfl, rfl⟩ | ⟨M', D, D', Z, z, h1, h2, h3, h4⟩
    · exact .inr ⟨_, C, C', _, _, hC, .low hS hk, rfl, rfl⟩
    · exact .inr ⟨M', D, D', Z, z, h1, h2, h3, h4⟩
  | one hi hS _ _ ih =>
    intro C C' hC
    rcases ih (.one hC hi hS) with ⟨rfl, rfl⟩ | ⟨M', D, D', Z, z, h1, h2, h3, h4⟩
    · exact .inr ⟨_, C, C', _, _, hC, .one hS hi, rfl, rfl⟩
    · exact .inr ⟨M', D, D', Z, z, h1, h2, h3, h4⟩
theorem it_im {M S s k A A'} (hA : ∀ {X x}, Im K e κ M X x → Im K e κ .r (plug A X) (plug A' x)) (hS : Im K e κ M S s) (hk : k ≤ K) :
    ∀ n, Im K e κ M (it S k A n) (it s (κ k) A' n)
  | 0 => hS
  | n + 1 => .low hk hS (hA (it_im hA hS hk n))
theorem rep_im {M P j B D' S s} (h : ImC K e κ M ((P, j) :: B) D') (hS : Im K e κ M S s) :
    ∃ p j' B', D' = (p, j') :: B' ∧ ∀ n, Im K e κ .r (plug B (rep P j S n)) (plug B' (rep p j' s n)) := by
  cases h with
  | low hC hk hP =>
    refine ⟨_, _, _, rfl, fun n => plug_im hC ?_⟩
    induction n with
    | zero => exact .low hk hP hS
    | succ n ih => exact .low hk ih hS
  | one hC hi hP =>
    refine ⟨_, _, _, rfl, fun n => plug_im hC ?_⟩
    induction n with
    | zero => exact .one hi hP hS
    | succ n ih => exact .one hi ih hS
theorem head_r {B B'} (h : ImC K e κ .r B B') : (B = [] ∧ B' = []) ∨ ∃ P k C p C', B = (P, k) :: C ∧ B' = (p, κ k) :: C' ∧ k ≤ K := by
  cases h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | low _ hk _ => exact .inr ⟨_, _, _, _, _, rfl, rfl, hk⟩
theorem split (hκ : StrictMono κ) : ∀ {A B M D'}, ImC K e κ M (A ++ B) D' → (∀ f B', B = f :: B' → f.2 ≤ K) → ∃ A' B', D' = A' ++ B' ∧ ImC K e κ .r B B' ∧
    (∀ {X x}, Im K e κ M X x → Im K e κ .r (plug A X) (plug A' x)) ∧ ∀ j ≤ K, (∀ f ∈ A, j ≤ f.2) → ∀ f ∈ A', κ j ≤ f.2
  | [], B, M, D', h, hB => by
    have : M = .r := by
      cases h with
      | nil => rfl
      | low => rfl
      | one => have := hB _ _ rfl; simp at this
    subst this
    exact ⟨[], D', rfl, h, fun h => h, fun _ _ _ f h => by simp at h⟩
  | f :: A, B, M, D', h, hB => by
    cases h with
    | low hC hk hP =>
      obtain ⟨A', B', rfl, h1, h2, h3⟩ := split hκ hC hB
      refine ⟨_ :: A', B', rfl, h1, fun h => h2 (.low hk hP h), fun j hj hA g hg => ?_⟩
      rcases List.mem_cons.1 hg with rfl | hg
      · exact hκ.monotone (hA _ List.mem_cons_self)
      · exact h3 j hj (fun f hf => hA f (List.mem_cons_of_mem _ hf)) g hg
    | one hC hi hP =>
      obtain ⟨A', B', rfl, h1, h2, h3⟩ := split hκ hC hB
      refine ⟨_ :: A', B', rfl, h1, fun h => h2 (.one hi hP h), fun j hj hA g hg => ?_⟩
      rcases List.mem_cons.1 hg with rfl | hg
      · exact hκ.monotone (by omega)
      · exact h3 j hj (fun f hf => hA f (List.mem_cons_of_mem _ hf)) g hg
/-- The kinds in use: κ 1, …, κ K without a bound, then e + 1 kinds with the bound 0. -/
structure Kp (K : ℕ) (κ : ℕ → ℕ) (m : ℕ → ℕ∞) : Prop where
  mono : StrictMono κ
  z : κ 0 = 0
  hi : ∀ j, 1 ≤ j → j ≤ K → m (κ j) = ⊤
variable {m : ℕ → ℕ∞}
/-- **Each call without bounds has an answer.** -/
theorem step (h : Kp K κ m) {u w u'} (hw : Im K e κ .r u w) (s : U u u') :
    ∃ w1 v', Step (Bd m) w w1 ∧ Im K e κ .r u' v' ∧ Li 0 v' w1 := by
  have pre : ∀ j, ∃ r, κ (j + 1) = r + 1 ∧ κ j ≤ r := fun j => by
    have : κ j < κ (j + 1) := h.mono (Nat.lt_succ_self j)
    exact ⟨κ (j + 1) - 1, by omega, by omega⟩
  rcases inv hw .nil with ⟨rfl, rfl⟩ | ⟨M, D, D', Z, z, hD, hz, eu, ew'⟩
  · exfalso
    generalize e' : bs K .r = Y at s
    change F.nil = Y at e'
    cases s with
    | top => cases e'
    | zero P j B S k => exact nil_ne e'
    | go A B S i k h => exact nil_ne e'
  change u = _ at eu; change w = _ at ew'
  subst eu ew'
  cases hz with
  | @low _ S s' k hS hk =>
    cases k with
    | zero =>
      rw [h.z]
      generalize e' : plug D (pt S 0 nil) = Y at s
      cases s with
      | top S' =>
        obtain ⟨rfl, rfl, _⟩ := uniq (D' := []) e'
        cases hD
        exact ⟨_, _, .top _, hS, .refl _ _⟩
      | zero P j B S' n =>
        obtain ⟨rfl, rfl, _⟩ := uniq e'
        obtain ⟨p, j', B', rfl, hn⟩ := rep_im hD hS
        exact ⟨_, _, .zero p j' B' s' n, hn n, .refl _ _⟩
      | go A B S' i n _ => have := (uniq e').2.2; omega
    | succ i =>
      obtain ⟨A, B, rfl, hA, hB⟩ := RoadFootZerosGame.ex_stop i D
      obtain ⟨n, rfl⟩ := u_go s rfl hA hB
      obtain ⟨A', B', rfl, h1, h2, h3⟩ := split h.mono hD fun f B' e => (hB f B' e).trans (by omega)
      obtain ⟨r, hr, hr'⟩ := pre i
      have hm := h.hi (i + 1) (by omega) hk
      refine ⟨_, plug (A' ++ B') (it s' (κ i) A' n), w_go hr rfl (h3 (i + 1) hk hA) (by rw [hm]; exact le_top) (fun f C e hf => ?_) n,
        plug_im hD (it_im h2 hS (by omega) n), plug_li _ (it_li hr' n) 0⟩
      exfalso
      rcases head_r h1 with ⟨_, e2⟩ | ⟨P, k, C1, p, C', e1, e2, _⟩
      · rw [e2] at e; cases e
      · rw [e2] at e; cases e
        have := hB _ _ e1
        have := h.mono.monotone this
        have := h.mono (Nat.lt_succ_self i)
        simp only at *; omega
  | @one S s' i hS hi =>
    have nh : ∀ j, K < j → ∀ f B', D' = f :: B' → κ j ≤ f.2 → False := fun j hj f C e hf => by
      rcases head_r hD with ⟨_, e2⟩ | ⟨P, k, C1, p, C', e1, e2, hk⟩
      · rw [e2] at e; cases e
      · rw [e2] at e; cases e
        have := h.mono (lt_of_le_of_lt hk hj)
        simp only at *; omega
    have hB : ∀ f B', D = f :: B' → f.2 ≤ K := fun f B' e => by
      rcases head_r hD with ⟨e2, _⟩ | ⟨P, k, C1, p, C', e1, e2, hk⟩
      · rw [e2] at e; cases e
      · rw [e1] at e; cases e; exact hk
    cases i with
    | zero =>
      obtain ⟨n, rfl⟩ := u_go (A := []) (B := D) s rfl (by simp) hB
      obtain ⟨r, hr, hr'⟩ := pre K
      exact ⟨_, plug D' (it s' (κ K) [] n), w_go (A := []) hr rfl (by simp) (by simp) (fun f C e hf => (nh (K + 1) (by omega) f C e hf).elim) n,
        plug_im hD (it_im (A := []) (A' := []) (fun h => h) hS le_rfl n), plug_li _ (it_li hr' n) 0⟩
    | succ i =>
      have s2 : U (plug ((S, K + 1) :: D) (pt (tw K i) (K + 1) nil)) u' := s
      obtain ⟨n, rfl⟩ := u_go (A := [(S, K + 1)]) (B := D) s2 rfl (by simp) hB
      obtain ⟨r, hr, hr'⟩ := pre (K + 1 + i)
      have key : ∀ n, ∃ x, Im K e κ (.o i) (it (tw K i) K [(S, K + 1)] n) x ∧
          ∀ q, Li q (pt s' (κ (K + 1 + i)) x) (it s' r [] (2 * n + 1)) := fun n => by
        induction n with
        | zero => exact ⟨nil, .base (.o i), fun q => .pt (.refl _ _) hr' (.bot _ _)⟩
        | succ n ih =>
          obtain ⟨x, h1, h2⟩ := ih
          refine ⟨_, .low le_rfl (.base (.o i)) (.one (by omega) hS h1), fun q => ?_⟩
          rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring]
          exact .pt (.refl _ _) hr' (.pt (.bot _ _) ((h.mono.monotone (by omega)).trans hr') (h2 _))
      obtain ⟨x, h1, h2⟩ := key n
      exact ⟨_, _, w_go (A := []) (B := D') (j := κ (K + 1 + i + 1)) hr rfl (by simp) (by simp) (fun f C e hf => (nh _ (by omega) f C e hf).elim) (2 * n + 1),
        plug_im hD (.one (by omega) hS h1), plug_li _ h2 0⟩
theorem rank_le (h : Kp K κ m) (h01 : ∀ i, m i = 0 ∨ m i = 1 ∨ m i = ⊤) {u} (a : Acc (Dn (RoadFootReachMono.Max Set.univ)) u) :
    ∀ {w}, Im K e κ .r u w → a.rank ≤ (ends_bd m w).rank := by
  induction a with
  | intro u a ih =>
    intro w hw
    rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun ⟨u', s⟩ => Order.succ_le_of_lt ?_
    obtain ⟨w1, v', s1, h1, h2⟩ := step h hw s
    obtain ⟨b, hb⟩ := lift_rank h01 (Ok := Bd m) (fun i A B b => ⟨b.1, b.2.1⟩) (ends_bd m w1) h2
    exact ((ih u' s h1).trans hb).trans_lt (Acc.rank_lt_of_rel (ends_bd m w) (r := Dn (Bd m)) s1)
/-- **0 T(T^(e+1)) without bounds is not above 0 (t + 2) with the bounds**, if t is at least the last kind in use. -/
theorem start_ge (h : Kp K κ m) (h01 : ∀ i, m i = 0 ∨ m i = 1 ∨ m i = ⊤) {t} (ht : κ (K + 1 + e) ≤ t) :
    (ends (pt nil 0 (pt nil (K + 1) (tw K (e + 1))))).rank ≤ (ends_bd m (start t)).rank := by
  rw [Acc.rank_eq]
  refine Ordinal.iSup_le fun ⟨u, s⟩ => Order.succ_le_of_lt ?_
  have s2 : U (plug ((nil, K + 1) :: [(nil, 0)]) (pt (tw K e) (K + 1) nil)) u := s
  obtain ⟨n, rfl⟩ := u_go (A := [(nil, K + 1)]) (B := [(nil, 0)]) s2 rfl (by simp) fun f B' e => by cases e; exact Nat.zero_le _
  have key : ∀ n, ∃ x, Im K e κ (.o e) (it (tw K e) K [(nil, K + 1)] n) x ∧ ∀ q, Li q (pt nil (κ (K + 1 + e)) x) (it nil t [] (2 * n + 1)) := fun n => by
    induction n with
    | zero => exact ⟨nil, .base (.o e), fun q => .pt (.refl _ _) ht (.bot _ _)⟩
    | succ n ih =>
      obtain ⟨x, h1, h2⟩ := ih
      refine ⟨_, .low le_rfl (.base (.o e)) (.one le_rfl (.base .r) h1), fun q => ?_⟩
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring]
      exact .pt (.refl _ _) ht (.pt (.bot _ _) ((h.mono.monotone (by omega)).trans ht) (h2 _))
  obtain ⟨x, h1, h2⟩ := key n
  have i1 := Im.low (K := K) (e := e) (κ := κ) (Nat.zero_le K) (.base .r) (.one le_rfl (.base .r) h1)
  rw [h.z] at i1
  have r1 := rank_le h h01 (ends _) i1
  obtain ⟨b, hb⟩ := lift_rank h01 (Ok := Bd m) (fun i A B b => ⟨b.1, b.2.1⟩) (ends_bd m _) (Li.pt (q := 0) (k := 0) (.refl nil _) le_rfl (h2 0))
  refine (r1.trans hb).trans_lt (Acc.rank_lt_of_rel (ends_bd m (start t)) (r := Dn (Bd m)) ?_)
  exact .go [] [(nil, 0)] nil t _ ⟨by simp, by simp, fun f B' e h => by cases e; simp at h⟩
end
end LogicUnity.CrossRepo.RoadFootAllLow
