import LogicUnity.CrossRepo.RoadFootReachOne
import LogicUnity.CrossRepo.RoadFootRankLow
import LogicUnity.CrossRepo.RoadFootZerosGame

/-!
# Bounds 0 and 1 at the end: the lower half, by words without bounds

T = K + 1. A child T (…) of the contents of a T-point stands for a term Ω^a · ω^x of the exponent if its contents are a - 1 empty T-points and then x.
In a system with bounds such a child is one point of another kind: of the a-th kind with the bound 1. A T-point whose contents begin with i copies of
T (T … T), c times T inside, is one point of the i-th kind with the bound 0. `Im` says that a word with bounds is the picture of a word without
bounds in this sense; the kinds used for this may lie anywhere among the others (`κ`).
`step`: each call without bounds has an answer in the picture that gives at least the picture of the result (in the sense of `RoadFootReachOne.Li`: more
points, greater kinds, lifted beginnings). `rank_le`: so the picture has at least the rank of the word without bounds. `start_ge`: the word 0 (t + 2) with
bounds has at least the rank of 0 T(E^(e+1)) without bounds, E = T (T^c), T(X) a point of kind T with contents X.
-/

namespace LogicUnity.CrossRepo.RoadFootOnesLow
open Relation Ordinal RoadFootReachMono RoadFootReachMono.F RoadFootReachEnds
open RoadFootReachOne (Li Fr lift_rank)
open RoadFootRankLow (uniq)
open RoadFootTwoAll (start)

/-- n empty points of kind K + 1. -/
def tw (K : ℕ) : ℕ → F | 0 => nil | n + 1 => pt (tw K n) (K + 1) nil
/-- i points of kind K + 1, each with c empty points of this kind as contents. -/
def ew (K c : ℕ) : ℕ → F | 0 => nil | i + 1 => pt (ew K c i) (K + 1) (tw K c)

/-- Where a row stands: anywhere, in a first T-point that begins with i copies of E, in a second one that begins with a - 1 empty T-points. -/
inductive Mo | r | o (i : ℕ) | s (a : ℕ)
def bs (K c : ℕ) : Mo → F | .r => nil | .o i => ew K c i | .s a => tw K (a - 1)

section
variable (K c e : ℕ) (κ : ℕ → ℕ)
inductive Im : Mo → F → F → Prop
  | base (M) : Im M (bs K c M) nil
  | low {M S s k X x} : k ≤ K → Im M S s → Im .r X x → Im M (pt S k X) (pt s (κ k) x)
  | one {S s i Y y} : i ≤ e → Im .r S s → Im (.o i) Y y → Im .r (pt S (K + 1) Y) (pt s (κ (K + c + i)) y)
  | two {i S s a X x} : 1 ≤ a → a ≤ c → Im (.o i) S s → Im (.s a) X x → Im (.o i) (pt S (K + 1) X) (pt s (κ (K + a)) x)
inductive ImC : Mo → Ctx → Ctx → Prop
  | nil : ImC .r [] []
  | low {M C C' S s k} : ImC M C C' → k ≤ K → Im K c e κ M S s → ImC .r ((S, k) :: C) ((s, κ k) :: C')
  | one {C C' S s i} : ImC .r C C' → i ≤ e → Im K c e κ .r S s → ImC (.o i) ((S, K + 1) :: C) ((s, κ (K + c + i)) :: C')
  | two {i C C' S s a} : ImC (.o i) C C' → 1 ≤ a → a ≤ c → Im K c e κ (.o i) S s → ImC (.s a) ((S, K + 1) :: C) ((s, κ (K + a)) :: C')
/-- A last point of the picture and what it stands for. -/
inductive Lf : Mo → F → F → Prop
  | low {M S s k} : Im K c e κ M S s → k ≤ K → Lf M (pt S k nil) (pt s (κ k) nil)
  | one {S s i} : Im K c e κ .r S s → i ≤ e → Lf .r (pt S (K + 1) (ew K c i)) (pt s (κ (K + c + i)) nil)
  | two {i S s a} : Im K c e κ (.o i) S s → 1 ≤ a → a ≤ c → Lf (.o i) (pt S (K + 1) (tw K (a - 1))) (pt s (κ (K + a)) nil)
end

section
variable {K c e : ℕ} {κ : ℕ → ℕ}
theorem plug_im {M C C'} (h : ImC K c e κ M C C') : ∀ {X x}, Im K c e κ M X x → Im K c e κ .r (plug C X) (plug C' x) := by
  induction h with
  | nil => exact fun h => h
  | low _ hk hS ih => exact fun h => ih (.low hk hS h)
  | one _ hi hS ih => exact fun h => ih (.one hi hS h)
  | two _ h1 h2 hS ih => exact fun h => ih (.two h1 h2 hS h)
theorem inv {M X x} (h : Im K c e κ M X x) : ∀ {C C'}, ImC K c e κ M C C' → (X = bs K c M ∧ x = nil) ∨
    ∃ M' D D' Z z, ImC K c e κ M' D D' ∧ Lf K c e κ M' Z z ∧ plug C X = plug D Z ∧ plug C' x = plug D' z := by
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
  | two h1 h2 hS _ _ ih =>
    intro C C' hC
    rcases ih (.two hC h1 h2 hS) with ⟨rfl, rfl⟩ | ⟨M', D, D', Z, z, k1, k2, k3, k4⟩
    · exact .inr ⟨_, C, C', _, _, hC, .two hS h1 h2, rfl, rfl⟩
    · exact .inr ⟨M', D, D', Z, z, k1, k2, k3, k4⟩

theorem plug_li : ∀ C {Y Y'}, (∀ r, Li r Y Y') → ∀ r, Li r (plug C Y) (plug C Y')
  | [], _, _, h => h
  | _ :: C, _, _, h => plug_li C fun _ => .pt (.refl _ _) le_rfl (h _)
theorem it_li {s k k' A} (hk : k ≤ k') : ∀ n q, Li q (it s k A n) (it s k' A n)
  | 0, q => .refl _ q
  | n + 1, _ => .pt (.refl _ _) hk (plug_li A (it_li hk n) _)
theorem it_im {M S s k A A'} (hA : ∀ {X x}, Im K c e κ M X x → Im K c e κ .r (plug A X) (plug A' x)) (hS : Im K c e κ M S s) (hk : k ≤ K) :
    ∀ n, Im K c e κ M (it S k A n) (it s (κ k) A' n)
  | 0 => hS
  | n + 1 => .low hk hS (hA (it_im hA hS hk n))
theorem rep_im {M P j B D' S s} (h : ImC K c e κ M ((P, j) :: B) D') (hS : Im K c e κ M S s) :
    ∃ p j' B', D' = (p, j') :: B' ∧ ∀ n, Im K c e κ .r (plug B (rep P j S n)) (plug B' (rep p j' s n)) := by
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
  | two hC h1 h2 hP =>
    refine ⟨_, _, _, rfl, fun n => plug_im hC ?_⟩
    induction n with
    | zero => exact .two h1 h2 hP hS
    | succ n ih => exact .two h1 h2 ih hS
/-- The first point around a row that may stand anywhere has a kind ≤ K. -/
theorem head_r {B B'} (h : ImC K c e κ .r B B') : (B = [] ∧ B' = []) ∨ ∃ P k C p C', B = (P, k) :: C ∧ B' = (p, κ k) :: C' ∧ k ≤ K := by
  cases h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | low _ hk _ => exact .inr ⟨_, _, _, _, _, rfl, rfl, hk⟩
theorem split (hκ : StrictMono κ) : ∀ {A B M D'}, ImC K c e κ M (A ++ B) D' → (∀ f B', B = f :: B' → f.2 ≤ K) → ∃ A' B', D' = A' ++ B' ∧ ImC K c e κ .r B B' ∧
    (∀ {X x}, Im K c e κ M X x → Im K c e κ .r (plug A X) (plug A' x)) ∧ ∀ j ≤ K, (∀ f ∈ A, j ≤ f.2) → ∀ f ∈ A', κ j ≤ f.2
  | [], B, M, D', h, hB => by
    have : M = .r := by
      cases h with
      | nil => rfl
      | low => rfl
      | one => have := hB _ _ rfl; simp at this
      | two => have := hB _ _ rfl; simp at this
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
    | two hC k1 k2 hP =>
      obtain ⟨A', B', rfl, h1, h2, h3⟩ := split hκ hC hB
      refine ⟨_ :: A', B', rfl, h1, fun h => h2 (.two k1 k2 hP h), fun j hj hA g hg => ?_⟩
      rcases List.mem_cons.1 hg with rfl | hg
      · exact hκ.monotone (by omega)
      · exact h3 j hj (fun f hf => hA f (List.mem_cons_of_mem _ hf)) g hg

/-- The kinds of the picture: κ 1, …, κ K without a bound, then c kinds with the bound 1, then e kinds with the bound 0. -/
structure Kp (K c e : ℕ) (κ : ℕ → ℕ) (m : ℕ → ℕ∞) : Prop where
  mono : StrictMono κ
  z : κ 0 = 0
  hi : ∀ j, 1 ≤ j → j ≤ K → m (κ j) = ⊤
  one : ∀ j, K < j → j ≤ K + c → m (κ j) = 1
  lo : ∀ j, K + c < j → j ≤ K + c + e → m (κ j) = 0
abbrev U : F → F → Prop := Step (RoadFootReachMono.Max Set.univ)
/-- A call without bounds of a leaf of kind i + 1 > 0. -/
theorem u_go {D S i u} (h : U (plug D (pt S (i + 1) nil)) u) {A B} (e : D = A ++ B) (hA : ∀ f ∈ A, i + 1 ≤ f.2) (hB : ∀ f B', B = f :: B' → f.2 ≤ i) :
    ∃ n, u = plug D (it S i A n) := by
  generalize e' : plug D (pt S (i + 1) nil) = Y at h
  cases h with
  | top S' => have := (uniq (D' := []) e').2.2; omega
  | zero P j B S n => have := (uniq e').2.2; omega
  | go A' B' S' i' n h =>
    obtain ⟨rfl, rfl, e2⟩ := uniq e'
    obtain rfl : i = i' := by omega
    obtain ⟨h1, h2⟩ := h.2 trivial
    obtain ⟨rfl, rfl⟩ := RoadFootZerosGame.stop_uniq h1 (fun f B e => Nat.le_of_lt_succ (h2 f B e)) hA hB e
    exact ⟨n, rfl⟩
variable {m : ℕ → ℕ∞}
/-- A call in the picture. -/
theorem w_go {D s j r A B} (hr : j = r + 1) (e : D = A ++ B) (hA : ∀ f ∈ A, j ≤ f.2) (hm : (A.length : ℕ∞) ≤ m j)
    (hB : ∀ f B', B = f :: B' → j ≤ f.2 → (A.length : ℕ∞) = m j) (n) : Step (Bd m) (plug D (pt s j nil)) (plug D (it s r A n)) := by
  subst hr e; exact .go A B s r n ⟨hA, hm, hB⟩

/-- **Each call without bounds has an answer.** -/
theorem step (h : Kp K c e κ m) (c1 : 1 ≤ c) {u w u'} (hw : Im K c e κ .r u w) (s : U u u') :
    ∃ w1 v', Step (Bd m) w w1 ∧ Im K c e κ .r u' v' ∧ Li 0 v' w1 := by
  have pre : ∀ j, ∃ r, κ (j + 1) = r + 1 ∧ κ j ≤ r := fun j => by
    have : κ j < κ (j + 1) := h.mono (Nat.lt_succ_self j)
    exact ⟨κ (j + 1) - 1, by omega, by omega⟩
  rcases inv hw .nil with ⟨rfl, rfl⟩ | ⟨M, D, D', Z, z, hD, hz, eu, ew'⟩
  · exfalso
    generalize e' : bs K c .r = Y at s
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
      obtain ⟨r, hr, hr'⟩ := pre (K + c - 1)
      rw [show K + c - 1 + 1 = K + c by omega] at hr
      have hr2 : κ K ≤ r := (h.mono.monotone (by omega : K ≤ K + c - 1)).trans hr'
      exact ⟨_, plug D' (it s' (κ K) [] n), w_go (A := []) hr rfl (by simp) (by simp) (fun f C e hf => (nh (K + c) (by omega) f C e hf).elim) n,
        plug_im hD (it_im (A := []) (A' := []) (fun h => h) hS le_rfl n), plug_li _ (it_li hr2 n) 0⟩
    | succ i =>
      obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      have s2 : U (plug ((ew K (c + 1) i, K + 1) :: (S, K + 1) :: D) (pt (tw K c) (K + 1) nil)) u' := s
      obtain ⟨n, rfl⟩ := u_go (A := [(ew K (c + 1) i, K + 1), (S, K + 1)]) (B := D) s2 rfl (by simp) hB
      obtain ⟨r, hr, hr'⟩ := pre (K + (c + 1) + i)
      have key : ∀ n, ∃ x, Im K (c + 1) e κ (.s (c + 1)) (it (tw K c) K [(ew K (c + 1) i, K + 1), (S, K + 1)] n) x ∧
          ∀ q, Li q (pt s' (κ (K + (c + 1) + i)) (pt nil (κ (K + (c + 1))) x)) (it s' r [] (3 * n + 2)) := fun n => by
        induction n with
        | zero => exact ⟨nil, .base (.s (c + 1)), fun q => .pt (.refl _ _) hr' (.pt (.bot _ _) ((h.mono.monotone (by omega)).trans hr') (.bot _ _))⟩
        | succ n ih =>
          obtain ⟨x, h1, h2⟩ := ih
          refine ⟨_, .low le_rfl (.base (.s (c + 1))) (.one (by omega) hS (.two (by omega) le_rfl (.base (.o i)) h1)), fun q => ?_⟩
          rw [show 3 * (n + 1) + 2 = 3 * n + 2 + 1 + 1 + 1 by ring]
          exact .pt (.refl _ _) hr' (.pt (.bot _ _) ((h.mono.monotone (by omega)).trans hr') (.pt (.bot _ _) ((h.mono.monotone (by omega)).trans hr') (h2 _)))
      obtain ⟨x, h1, h2⟩ := key n
      exact ⟨_, _, w_go (A := []) (B := D') (j := κ (K + (c + 1) + i + 1)) hr rfl (by simp) (by simp) (fun f C e hf => (nh _ (by omega) f C e hf).elim) (3 * n + 2),
        plug_im hD (.one (by omega) hS (.two (by omega) le_rfl (.base (.o i)) h1)), plug_li _ h2 0⟩
  | @two i S s' a hS a1 a2 =>
    cases hD with
    | @one D D' P p _ hD hi hP =>
      have hB : ∀ f B', D = f :: B' → f.2 ≤ K := fun f B' e => by
        rcases head_r hD with ⟨e2, _⟩ | ⟨P, k, C1, p, C', e1, e2, hk⟩
        · rw [e2] at e; cases e
        · rw [e1] at e; cases e; exact hk
      have hq : κ (K + a) ≤ κ (K + c + i) := h.mono.monotone (by omega)
      have hm := h.one (K + a) (by omega) (by omega)
      have go : ∀ {r}, κ (K + a) = r + 1 → ∀ n, Step (Bd m) (plug ((p, κ (K + c + i)) :: D') (pt s' (κ (K + a)) nil)) (plug ((p, κ (K + c + i)) :: D') (it s' r [(p, κ (K + c + i))] n)) :=
        fun hr n => w_go (A := [(p, κ (K + c + i))]) (B := D') hr rfl (by simpa using hq) (by rw [hm]; simp) (fun _ _ _ _ => by rw [hm]; simp) n
      obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨r, hr, hr'⟩ := pre (K + a)
      cases a with
      | zero =>
        obtain ⟨n, rfl⟩ := u_go (A := [(P, K + 1)]) (B := D) s rfl (by simp) hB
        exact ⟨_, _, go hr n, plug_im (.one hD hi hP) (it_im (A := [(P, K + 1)]) (A' := [(p, κ (K + c + i))]) (fun h => .one hi hP h) hS le_rfl n), plug_li _ (it_li hr' n) 0⟩
      | succ a =>
        have s2 : U (plug ((S, K + 1) :: (P, K + 1) :: D) (pt (tw K a) (K + 1) nil)) u' := s
        obtain ⟨n, rfl⟩ := u_go (A := [(S, K + 1), (P, K + 1)]) (B := D) s2 rfl (by simp) hB
        have key : ∀ n, ∃ x, Im K c e κ (.s (a + 1)) (it (tw K a) K [(S, K + 1), (P, K + 1)] n) x ∧
            ∀ q, Li q (pt s' (κ (K + (a + 1))) x) (it s' r [(p, κ (K + c + i))] (2 * n + 1)) := fun n => by
          induction n with
          | zero => exact ⟨nil, .base (.s (a + 1)), fun q => .pt (.refl _ _) hr' (.bot _ _)⟩
          | succ n ih =>
            obtain ⟨x, h1, h2⟩ := ih
            refine ⟨_, .low le_rfl (.base (.s (a + 1))) (.one hi hP (.two (by omega) (by omega) hS h1)), fun q => ?_⟩
            rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring]
            refine .pt (.refl _ _) hr' (.pt (.bot _ _) (h.mono.monotone (by omega)) (.lift _ ((h.mono.monotone (by omega)).trans hr') ?_))
            exact .pt (.refl _ _) le_rfl (h2 _)
        obtain ⟨x, h1, h2⟩ := key n
        exact ⟨_, _, go hr (2 * n + 1), plug_im (.one hD hi hP) (.two (by omega) (by omega) hS h1), plug_li _ h2 0⟩

/-- **The picture has at least the rank of the word without bounds.** -/
theorem rank_le (h : Kp K c e κ m) (c1 : 1 ≤ c) (h01 : ∀ i, m i = 0 ∨ m i = 1 ∨ m i = ⊤) {u} (a : Acc (Dn (RoadFootReachMono.Max Set.univ)) u) :
    ∀ {w}, Im K c e κ .r u w → a.rank ≤ (ends_bd m w).rank := by
  induction a with
  | intro u a ih =>
    intro w hw
    rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun ⟨u', s⟩ => Order.succ_le_of_lt ?_
    obtain ⟨w1, v', s1, h1, h2⟩ := step h c1 hw s
    obtain ⟨b, hb⟩ := lift_rank h01 (Ok := Bd m) (fun i A B b => ⟨b.1, b.2.1⟩) (ends_bd m w1) h2
    exact ((ih u' s h1).trans hb).trans_lt (Acc.rank_lt_of_rel (ends_bd m w) (r := Dn (Bd m)) s1)

/-- **0 T(E^(e+1)) without bounds is not above 0 (t + 2) with the bounds**, if t is at least the last kind of the picture. -/
theorem start_ge (h : Kp K c e κ m) (c1 : 1 ≤ c) (h01 : ∀ i, m i = 0 ∨ m i = 1 ∨ m i = ⊤) {t} (ht : κ (K + c + e) ≤ t) :
    (ends (pt nil 0 (pt nil (K + 1) (ew K c (e + 1))))).rank ≤ (ends_bd m (start t)).rank := by
  rw [Acc.rank_eq]
  refine Ordinal.iSup_le fun ⟨u, s⟩ => Order.succ_le_of_lt ?_
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have s2 : U (plug ((ew K (c + 1) e, K + 1) :: (nil, K + 1) :: [(nil, 0)]) (pt (tw K c) (K + 1) nil)) u := s
  obtain ⟨n, rfl⟩ := u_go (A := [(ew K (c + 1) e, K + 1), (nil, K + 1)]) (B := [(nil, 0)]) s2 rfl (by simp) fun f B' e => by cases e; exact Nat.zero_le _
  have key : ∀ n, ∃ x, Im K (c + 1) e κ (.s (c + 1)) (it (tw K c) K [(ew K (c + 1) e, K + 1), (nil, K + 1)] n) x ∧
      ∀ q, Li q (pt nil (κ (K + (c + 1) + e)) (pt nil (κ (K + (c + 1))) x)) (it nil t [] (3 * n + 2)) := fun n => by
    induction n with
    | zero => exact ⟨nil, .base (.s (c + 1)), fun q => .pt (.refl _ _) ht (.pt (.bot _ _) ((h.mono.monotone (by omega)).trans ht) (.bot _ _))⟩
    | succ n ih =>
      obtain ⟨x, h1, h2⟩ := ih
      refine ⟨_, .low le_rfl (.base (.s (c + 1))) (.one le_rfl (.base .r) (.two (by omega) le_rfl (.base (.o e)) h1)), fun q => ?_⟩
      rw [show 3 * (n + 1) + 2 = 3 * n + 2 + 1 + 1 + 1 by ring]
      exact .pt (.refl _ _) ht (.pt (.bot _ _) ((h.mono.monotone (by omega)).trans ht) (.pt (.bot _ _) ((h.mono.monotone (by omega)).trans ht) (h2 _)))
  obtain ⟨x, h1, h2⟩ := key n
  have i1 := Im.low (K := K) (c := c + 1) (e := e) (κ := κ) (Nat.zero_le K) (.base .r) (.one le_rfl (.base .r) (.two (by omega) le_rfl (.base (.o e)) h1))
  rw [h.z] at i1
  have r1 := rank_le h c1 h01 (ends _) i1
  obtain ⟨b, hb⟩ := lift_rank h01 (Ok := Bd m) (fun i A B b => ⟨b.1, b.2.1⟩) (ends_bd m _) (Li.pt (q := 0) (k := 0) (.refl nil _) le_rfl (h2 0))
  refine (r1.trans hb).trans_lt (Acc.rank_lt_of_rel (ends_bd m (start t)) (r := Dn (Bd m)) ?_)
  exact .go [] [(nil, 0)] nil t _ ⟨by simp, by simp, fun f B' e h => by cases e; simp at h⟩
end
end LogicUnity.CrossRepo.RoadFootOnesLow
