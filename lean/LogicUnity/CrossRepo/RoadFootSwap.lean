import LogicUnity.CrossRepo.RoadFootWords

/-!
# Two different lists of limits never order the words in the same way

System: `RoadFootWords.call m k w`, words of natural numbers that begin with 0; a last letter with jump `j` goes on over at most `m j`
letters (`none`: no limit). Two words for each jump `j` = i + 2 and each `n`, here for j = 2:

* `W 0 n` = 0 2 4 … 2(n+2);
* `V 0 n` = 0 2 … 2(n+1), 2n+3, 2n+5, …, 4n+5, 4n+6. Without its last letter (`U`) it is a call of `W` without limits (`first_call`).

In general `W` = 0 j 2j … (n+2)j.

**Theorem** (`swap`): let jump `j` ≥ 2 have the limit `n` in `m`, and no limit or a greater one in `m'`; the limits of the other jumps are
arbitrary. Then `W` has the smaller rank for `m`, and `V` has the smaller rank for `m'`.

**Theorem** (`limits_differ`): if `m j ≠ m' j` for some `j` ≥ 2, there are two words that `m` and `m'` order in opposite ways. This although
all limits from 2 on give the words 0 N the same rank (`RoadFootWords.two_is_enough`): the size does not see the limits, the order does.

Reason: with the limit `n`, the calls of `W` are its beginning and the calls of `U`; so `W` and `U` have the same rank (`same_rank_u`).
-/

namespace LogicUnity.CrossRepo.RoadFootSwap
open Relation RoadFootWords RoadFootReachMono RoadFootReachMono.F

def W (i n : ℕ) : List ℕ := (List.range (n + 3)).map ((i + 2) * ·)
def U (i n : ℕ) : List ℕ :=
  (List.range (n + 2)).map ((i + 2) * ·) ++ (List.range (n + 2)).map ((i + 2) * · + ((i + 2) * (n + 1) + i + 1))
def V (i n : ℕ) : List ℕ := U i n ++ [2 * ((i + 2) * (n + 1)) + i + 2]

example : W 0 1 = [0, 2, 4, 6] ∧ V 0 1 = [0, 2, 4, 5, 7, 9, 10] := by decide
example : W 1 0 = [0, 3, 6] ∧ V 1 0 = [0, 3, 5, 8, 9] := by decide

/-! ## As forests -/
/-- `n` points of kind i + 1, each the contents of the one before. -/
def o (i n : ℕ) : Ctx := List.replicate n (nil, i + 1)
def C (i n : ℕ) : Ctx := o i (n + 1) ++ [(nil, 0)]
def w (i n : ℕ) : F := plug (C i n) (pt nil (i + 1) nil)
def u (i n : ℕ) : F := plug (C i n) (pt nil i (plug (o i (n + 1)) nil))
def v (i n : ℕ) : F := plug (C i n) (pt nil i (plug (o i (n + 1)) (pt nil 0 nil)))

variable {i : ℕ}
theorem o_snoc (n) (X) : plug (o i (n + 1)) X = pt nil (i + 1) (plug (o i n) X) := by
  have : o i (n + 1) = o i n ++ [(nil, i + 1)] := by simp [o, List.replicate_succ']
  rw [this, plug_app]; rfl
/-- The letter before a row and the row in `n` points. -/
theorem wd_o (n b X) : b :: wd (b + 1) (plug (o i n) X) =
    (List.range (n + 1)).map ((i + 2) * · + b) ++ wd (b + (i + 2) * n + 1) X := by
  induction n generalizing b with
  | zero => simp [o, plug]
  | succ n ih =>
    rw [o_snoc, wd, wd, List.nil_append, show b + 1 + (i + 1) + 1 = (b + (i + 2)) + 1 by ring, show b + 1 + (i + 1) = b + (i + 2) by ring,
      ih, List.range_succ_eq_map (n := n + 1)]
    simp only [List.map_cons, List.map_map, List.cons_append]
    congr 1
    · omega
    · congr 1
      · apply List.map_congr_left; intro x _; simp only [Function.comp, Nat.succ_eq_add_one]; ring
      · congr 1; ring
theorem wd_C (n X) : wd 0 (plug (C i n) X) = (List.range (n + 2)).map ((i + 2) * ·) ++ wd ((i + 2) * (n + 1) + 1) X := by
  rw [C, plug_app]
  change 0 :: wd (0 + 1) (plug (o i (n + 1)) X) = _
  rw [wd_o]; simp
theorem wd_w (n) : wd 0 (w i n) = W i n := by
  rw [w, wd_C, W, List.range_succ (n := n + 2), List.map_append]
  simp only [wd, List.nil_append, List.map_cons, List.map_nil]
  congr 2; ring
theorem wd_pt (n b X) : wd b (pt nil i (plug (o i (n + 1)) X)) =
    (List.range (n + 2)).map ((i + 2) * · + (b + i)) ++ wd (b + i + (i + 2) * (n + 1) + 1) X := by
  rw [wd, wd, List.nil_append, wd_o]
theorem wd_u (n) : wd 0 (u i n) = U i n := by
  rw [u, wd_C, wd_pt, U, show (i + 2) * (n + 1) + 1 + i = (i + 2) * (n + 1) + i + 1 by ring]; simp [wd]
theorem wd_v (n) : wd 0 (v i n) = V i n := by
  rw [v, wd_C, wd_pt, V, U, show (i + 2) * (n + 1) + 1 + i = (i + 2) * (n + 1) + i + 1 by ring, List.append_assoc]
  simp only [wd, List.nil_append]
  congr 3; ring

theorem ni_o {n X} (h : NI X) : NI (plug (o i n) X) :=
  ni_plug.2 ⟨fun f hf => by rw [List.eq_of_mem_replicate hf]; exact ⟨trivial, trivial⟩, h⟩
theorem good_C {n X} (h : NI X) : Same (wd 0 (plug (C i n) X)) (plug (C i n) X) := by
  refine ⟨rfl, ?_, (z_plug _ _ _ _).2 ⟨rfl, trivial⟩⟩
  rw [C, plug_app]; exact ⟨trivial, trivial, ni_o h⟩
theorem same_w (n) : Same (W i n) (w i n) := wd_w n ▸ good_C ⟨trivial, trivial, trivial⟩
theorem same_u (n) : Same (U i n) (u i n) := wd_u n ▸ good_C ⟨trivial, trivial, ni_o trivial⟩
theorem same_v (n) : Same (V i n) (v i n) := wd_v n ▸ good_C ⟨trivial, trivial, ni_o ⟨trivial, trivial, trivial⟩⟩

/-! ## Calls -/
variable {m : ℕ → Option ℕ}
abbrev St (m : ℕ → Option ℕ) (X Y : F) : Prop := Step (Bd (bound m)) X Y
/-- The last point can be taken away, whatever the limits. -/
theorem drop (f) (D : Ctx) (i) : St m (plug (f :: D) (pt nil i nil)) (plug (f :: D) nil) := by
  cases i with
  | zero => exact .zero f.1 f.2 D nil 0
  | succ i =>
    obtain ⟨A, B, e, hb⟩ := RoadFootReachCount.ex_bd (bound m) (i + 1) (f :: D)
    rw [e]; exact .go A B nil i 0 hb
theorem clear (f) (D A : Ctx) (h : ∀ g ∈ A, g.1 = nil) : ReflTransGen (St m) (plug (f :: D) (plug A nil)) (plug (f :: D) nil) := by
  induction A with
  | nil => exact .refl
  | cons g A ih =>
    refine .head ?_ (ih fun g hg => h g (by simp [hg]))
    obtain ⟨P, k⟩ := g
    obtain rfl : P = nil := h (P, k) (by simp)
    have e : ∀ X, plug (f :: D) (plug A X) = plug (A ++ f :: D) X := fun X => (plug_app _ _ _).symm
    change St m (plug (f :: D) (plug A (pt nil k nil))) _
    rw [e, e]
    cases A with
    | nil => exact drop _ _ _
    | cons g A => exact drop _ _ _
theorem o_nil {n} : ∀ g ∈ o i n, g.1 = nil := fun g hg => by rw [List.eq_of_mem_replicate hg]
theorem drops (f) (D : Ctx) (n) : ReflTransGen (St m) (plug (f :: D) (plug (o i n) nil)) (plug (f :: D) nil) := clear f D _ o_nil
/-- A last letter becomes one with jump 1. -/
theorem down (f) (D : Ctx) (h : ∀ g ∈ f :: D, g.1 = nil) (i) :
    ReflTransGen (St m) (plug (f :: D) (pt nil i nil)) (plug (f :: D) (pt nil 0 nil)) := by
  induction i with
  | zero => exact .refl
  | succ i ih =>
    obtain ⟨A, B, e, hb⟩ := RoadFootReachCount.ex_bd (bound m) (i + 1) (f :: D)
    have s : St m (plug (f :: D) (pt nil (i + 1) nil)) (plug (f :: D) (pt nil i (plug A nil))) := by
      rw [e]; exact .go A B nil i 1 hb
    exact .head s (.trans (clear (nil, i) (f :: D) A fun g hg => h g (by rw [e]; simp [hg])) ih)
theorem v_u (n) : St m (v i n) (u i n) := by
  have := Step.zero (Ok := Bd (bound m)) nil (i + 1) (o i n ++ (nil, i) :: C i n) nil 0
  have e : ∀ X, plug (o i n ++ (nil, i) :: C i n) (pt nil (i + 1) X) = plug (C i n) (pt nil i (plug (o i (n + 1)) X)) := fun X => by
    rw [plug_app]; rfl
  simp only [plug, rep, e] at this
  exact this
theorem u_low (n) : TransGen (St m) (u i n) (plug (C i n) nil) :=
  .tail' (drops (nil, i) (C i n) (n + 1)) (drop (nil, i + 1) (o i n ++ [(nil, 0)]) i)

theorem bound_eq (m : ℕ → Option ℕ) (i) : bound m (i + 1) = (m (i + 2)).elim ⊤ fun n => (n : ℕ∞) := rfl
/-- With a limit `n` the calls of `W` are its beginning and calls of `U`. -/
theorem w_calls {n} (h : m (i + 2) = some n) (k) : call m k (W i n) = wd 0 (plug (C i n) (it nil i (o i n) k)) := by
  have hb : bound m (i + 1) = (n : ℕ∞) := by rw [bound_eq, h]; rfl
  rw [← wd_w]
  have e : ∀ X, plug (o i n ++ [(nil, i + 1), (nil, 0)]) X = plug (C i n) X := fun X => by
    rw [show o i n ++ [(nil, i + 1), (nil, 0)] = C i n by simp [C, o, List.replicate_succ']]
  have hg : NI (plug (o i n ++ [(nil, i + 1), (nil, 0)]) (pt nil (i + 1) nil)) ∧ Z (plug (o i n ++ [(nil, i + 1), (nil, 0)]) (pt nil (i + 1) nil)) := by
    rw [e]; exact (same_w n).2
  have := call_go (m := m) (A := o i n) (B := [(nil, i + 1), (nil, 0)]) (S := nil) (i := i) (ni_plug.1 hg.1).1 trivial trivial hg.2
    ⟨fun f hf => by rw [List.eq_of_mem_replicate hf], by rw [hb]; simp [o], fun _ _ _ _ => by rw [hb]; simp [o]⟩ k
  rw [e, e] at this; exact this
theorem u_bd {n} (h : m (i + 2) = some n) : Bd (bound m) (i + 1) (o i n) ((nil, i) :: C i n) := by
  have hb : bound m (i + 1) = (n : ℕ∞) := by rw [bound_eq, h]; rfl
  exact ⟨fun f hf => by rw [List.eq_of_mem_replicate hf], by rw [hb]; simp [o], fun f B e q => by cases e; exact absurd q (by simp)⟩
theorem u_calls {n} (h : m (i + 2) = some n) (k) : call m k (U i n) = wd 0 (plug (C i n) (it nil i (o i n) (k + 1))) := by
  have e : ∀ X, plug (o i n ++ (nil, i) :: C i n) X = plug (C i n) (pt nil i (plug (o i n) X)) := fun X => by rw [plug_app]; rfl
  have e' : u i n = plug (o i n ++ (nil, i) :: C i n) (pt nil (i + 1) nil) := by rw [e]; rfl
  have hg := (same_u (i := i) n).2
  rw [e'] at hg
  rw [← wd_u, e']
  have := call_go (m := m) (S := nil) (i := i) (ni_plug.1 hg.1).1 trivial trivial hg.2 (u_bd h) k
  rw [this, e]; rfl
theorem u_step {n} (h : m (i + 2) = some n) (k) : St m (u i n) (plug (C i n) (it nil i (o i n) (k + 1))) := by
  have := Step.go (Ok := Bd (bound m)) (o i n) ((nil, i) :: C i n) nil i k (u_bd h)
  rw [plug_app, plug_app] at this
  exact this

/-- With a greater limit, or none, `V` is reached from `W`. -/
theorem w_v {n} (h : ∀ b, m (i + 2) = some b → n < b) :
    TransGen (St m) (w i n) (v i n) := by
  have hb : ((n + 1 : ℕ) : ℕ∞) ≤ bound m (i + 1) := by
    rw [bound_eq]
    cases q : m (i + 2) with
    | none => exact le_top
    | some b => exact Nat.cast_le.2 (h b q)
  have s : St m (w i n) _ := Step.go (Ok := Bd (bound m)) (o i (n + 1)) [(nil, 0)] nil i 2
    ⟨fun f hf => by rw [List.eq_of_mem_replicate hf], by simpa [o] using hb, fun f B e q => by cases e; exact absurd q (by simp)⟩
  have v' : ReflTransGen (St m) (plug (C i n) (pt nil i (plug (o i (n + 1)) (pt nil i nil)))) (v i n) := by
    have := down (m := m) (nil, i + 1) (o i n ++ (nil, i) :: C i n) (fun g hg => by
      simp only [C, List.mem_cons, List.mem_append] at hg
      rcases hg with rfl | hg | rfl | hg | hg
      · rfl
      · exact o_nil g hg
      · rfl
      · exact o_nil g hg
      · rcases hg with rfl | hg
        · rfl
        · cases hg) i
    have e : ∀ X, plug ((nil, i + 1) :: (o i n ++ (nil, i) :: C i n)) X = plug (C i n) (pt nil i (plug (o i (n + 1)) X)) := fun X => by
      change plug (o i n ++ (nil, i) :: C i n) (pt nil (i + 1) X) = _
      rw [plug_app]; rfl
    rw [e, e] at this
    exact this
  refine .head' s (.trans ?_ v')
  have := drops (m := m) (i := i) (nil, i) (o i (n + 1) ++ (nil, i) :: C i n) (n + 1)
  simp only [plug, plug_app] at this
  exact this
theorem first_call (n) : call (fun _ => none) 1 (W i n) = U i n := by
  rw [← wd_w, ← wd_u]
  refine call_go (A := o i (n + 1)) (B := [(nil, 0)]) (S := nil) (i := i) (ni_plug.1 (same_w n).2.1).1 trivial trivial (same_w n).2.2 ?_ 1
  exact ⟨fun f hf => by rw [List.eq_of_mem_replicate hf], le_top, fun f B e q => by cases e; exact absurd q (by simp)⟩

/-! ## Ranks -/
theorem acc {x X} (h : Same x X) (m : ℕ → Option ℕ) : Acc (Called m) x := (to_forest h (RoadFootReachEnds.ends_bd _ _)).1
theorem lt_of {x y X Y} (h : Same x X) (h' : Same y Y) (t : TransGen (St m) X Y) (a : Acc (Called m) x) (b : Acc (Called m) y) :
    b.rank < a.rank := by
  obtain ⟨a', la⟩ := to_word h a
  obtain ⟨b', lb⟩ := rank_trans a' t
  obtain ⟨_, l⟩ := to_forest h' b'
  exact l.trans_lt (lb.trans_le la)
/-- With the limit `n`, the words `W i n` and `U i n` have the same rank. -/
theorem same_rank_u {n} (h : m (i + 2) = some n) (a : Acc (Called m) (W i n)) (b : Acc (Called m) (U i n)) : a.rank = b.rank := by
  have gi : ∀ k, NI (it nil i (o i n) k) := fun k => by
    induction k with
    | zero => trivial
    | succ k ih => exact ⟨trivial, trivial, ni_o ih⟩
  have hw : ∀ k, Called m (wd 0 (plug (C i n) (it nil i (o i n) k))) (W i n) := fun k => ⟨by simp [W], k, (w_calls h k).symm⟩
  apply le_antisymm
  · rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun ⟨y, hy⟩ => Order.succ_le_of_lt ?_
    obtain ⟨_, k, rfl⟩ := hy
    have e := w_calls h k
    suffices t : TransGen (St m) (u i n) (plug (C i n) (it nil i (o i n) k)) by
      have l := fun y (q : y = wd 0 (plug (C i n) (it nil i (o i n) k))) (b' : Acc (Called m) y) =>
        lt_of (same_u n) (q ▸ good_C (gi k)) t b b'
      exact l _ e _
    cases k with
    | zero => exact u_low n
    | succ k => exact .single (u_step h k)
  · rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun ⟨y, hy⟩ => Order.succ_le_of_lt ?_
    obtain ⟨_, k, rfl⟩ := hy
    have e : call m k (U i n) = call m (k + 1) (W i n) := (u_calls h k).trans (w_calls h (k + 1)).symm
    have l := fun y (q : y = call m (k + 1) (W i n)) =>
      (Acc.rank_lt_of_rel a (show Called m y (W i n) from ⟨by simp [W], k + 1, q⟩) : _ < a.rank)
    exact l _ e
/-- **The order is turned round.** Jump i + 2 has the limit n in m, and a greater one or none in m'; the other limits are arbitrary. -/
theorem swap {m m' : ℕ → Option ℕ} {n} (h : m (i + 2) = some n) (h' : ∀ b, m' (i + 2) = some b → n < b)
    (a : Acc (Called m) (W i n)) (b : Acc (Called m) (V i n)) (a' : Acc (Called m') (W i n)) (b' : Acc (Called m') (V i n)) :
    a.rank < b.rank ∧ b'.rank < a'.rank := by
  refine ⟨?_, lt_of (same_w n) (same_v n) (w_v h') a' b'⟩
  have c := acc (same_u (i := i) n) m
  rw [same_rank_u h a c]
  exact lt_of (same_v n) (same_u n) (.single (v_u n)) b c
/-- **Two different limits never give the same order.** If m and m' have different limits for some jump j ≥ 2 (none counts as a limit),
there are two words x, y that begin with 0, x of smaller rank than y for m and y of smaller rank than x for m'. -/
theorem limits_differ {m m' : ℕ → Option ℕ} {j} (hj : 2 ≤ j) (h : m j ≠ m' j) : ∃ x y : List ℕ, x.head? = some 0 ∧ y.head? = some 0 ∧
    ∃ (a : Acc (Called m) x) (b : Acc (Called m) y) (a' : Acc (Called m') x) (b' : Acc (Called m') y),
      a.rank < b.rank ∧ b'.rank < a'.rank := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  have hW : ∀ n, (W i n).head? = some 0 := fun n => by simp [W, List.range_succ_eq_map]
  have hV : ∀ n, (V i n).head? = some 0 := fun n => by simp [V, U, List.range_succ_eq_map]
  have one : ∀ {m m' : ℕ → Option ℕ} {n}, m (i + 2) = some n → (∀ b, m' (i + 2) = some b → n < b) → ∃ (a : Acc (Called m) (W i n))
      (b : Acc (Called m) (V i n)) (a' : Acc (Called m') (W i n)) (b' : Acc (Called m') (V i n)), a.rank < b.rank ∧ b'.rank < a'.rank :=
    fun h h' => ⟨acc (same_w _) _, acc (same_v _) _, acc (same_w _) _, acc (same_v _) _, swap h h' _ _ _ _⟩
  have two : ∀ {n}, m' (i + 2) = some n → (∀ b, m (i + 2) = some b → n < b) → ∃ x y : List ℕ, x.head? = some 0 ∧ y.head? = some 0 ∧
      ∃ (a : Acc (Called m) x) (b : Acc (Called m) y) (a' : Acc (Called m') x) (b' : Acc (Called m') y),
        a.rank < b.rank ∧ b'.rank < a'.rank := fun {n} h h' => by
    obtain ⟨a, b, a', b', l, l'⟩ := one h h'
    exact ⟨V i n, W i n, hV n, hW n, b', a', b, a, l', l⟩
  cases q : m (i + 2) with
  | none =>
    cases q' : m' (i + 2) with
    | none => exact absurd (q.trans q'.symm) h
    | some n => exact two q' fun b e => by rw [q] at e; cases e
  | some n =>
    cases q' : m' (i + 2) with
    | none => exact ⟨W i n, V i n, hW n, hV n, one q fun b e => by rw [q'] at e; cases e⟩
    | some k =>
      rcases lt_trichotomy n k with l | l | l
      · exact ⟨W i n, V i n, hW n, hV n, one q fun b e => by rw [q'] at e; cases e; exact l⟩
      · exact absurd (by rw [q, q', l]) h
      · exact two q' fun b e => by rw [q] at e; cases e; exact l
#print axioms limits_differ
#print axioms swap
#print axioms first_call
end LogicUnity.CrossRepo.RoadFootSwap
