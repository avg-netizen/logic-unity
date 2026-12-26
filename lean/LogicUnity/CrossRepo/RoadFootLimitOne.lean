import LogicUnity.CrossRepo.RoadFootRowAll
import LogicUnity.CrossRepo.RoadFootOnesUp

/-!
# One kind with the limit 1: a translation into words without limits

A general system, one row of letters, changed at the end only, kinds 0 and 1 (jumps 1 and 2); a last leaf of kind 1 may pass over one point at most.
`o`, `t`, `n` translate a row into rows without limits: as contents of a point of kind 0, as contents of a point of kind 1, and closed (points of kind 0 only).
A point 1(X) behind S counts as 1(t X) in a point of kind 0. Inside a point of kind 1 it counts as 1(o X), if X has no point of kind 1 at the top, and
otherwise as 1(n (S 1(X))): the leaf two points up lands inside the row, so the row up to here is a finished number.

`rank_o`: **the rank of a word with the limit 1 is the rank of its translation without limits**; `word_rank_o` for words as lists of numbers.

The proof compares values (`RoadFootRowAll.v`): the values of the calls of `w` rise to the value of `o w` (`IR`, from the end of the word outwards).
-/

namespace LogicUnity.CrossRepo.RoadFootLimitOne
open RoadFootReachMono RoadFootReachEnds RoadFootRowAll Relation Filter
open RoadFootReachCount (Kd)
open RoadFootRankNest (kd_plug)
open RoadFootOnesUp (kd_step')
open RoadFootRowOrder hiding Gp Gc Nd N0 Nc gp_cn nd_cn n0_nil nd_add gp_add nd_mem gp_mem n0_part sz_part gp_ev gp_cut nd_cut gp_prefix n0_cut n0_put
  D chd app dat Good GoodC good_chd good_app good_dat M CL RL cof_ev m_le m_later put_lim cl_rl cl_zero rl_cl climb rp_cof dat_leaf dat_succ copies J3 JC JR
  jr_app jr_chd jr_chain jr_base LR lr_chain lr_base climbing key main le_rank rank_le_iff rank_eq_iff word_le_iff
open RoadFootRowOrder.T

/-! ## The translation -/
/-- Is there a point of kind ≥ 1 at the top? -/
def one : F → Bool | F.nil => false | F.pt S 0 _ => one S | F.pt _ (_ + 1) _ => true
/-- The three translations of a row: `o`, `t`, `n`. -/
def d : F → F × F × F
  | F.nil => (F.nil, F.nil, F.nil)
  | F.pt S 0 X => (F.pt (d S).1 0 (d X).1, F.pt (d S).2.1 0 (d X).1, F.pt (d S).2.2 0 (d X).1)
  | F.pt S (_ + 1) X => (F.pt (d S).1 1 (d X).2.1,
      F.pt (d S).2.1 1 (if one X = true then F.pt (d S).2.2 0 (F.pt (d S).1 1 (d X).2.1) else (d X).1), F.pt (d S).2.2 0 (F.pt (d S).1 1 (d X).2.1))
/-- As contents of a point of kind 0; also the translation of words. -/
def o (X : F) : F := (d X).1
/-- As contents of a point of kind 1. -/
def t (X : F) : F := (d X).2.1
/-- Closed: points of kind 0 only. -/
def n (X : F) : F := (d X).2.2
theorem o0 (S X) : o (F.pt S 0 X) = F.pt (o S) 0 (o X) := rfl
theorem t0 (S X) : t (F.pt S 0 X) = F.pt (t S) 0 (o X) := rfl
theorem n0 (S X) : n (F.pt S 0 X) = F.pt (n S) 0 (o X) := rfl
theorem o1 (S X) : o (F.pt S 1 X) = F.pt (o S) 1 (t X) := rfl
theorem t1 (S X) : t (F.pt S 1 X) = F.pt (t S) 1 (if one X = true then F.pt (n S) 0 (F.pt (o S) 1 (t X)) else o X) := rfl
theorem n1 (S X) : n (F.pt S 1 X) = F.pt (n S) 0 (F.pt (o S) 1 (t X)) := rfl
theorem t_eq : ∀ {S}, one S = false → t S = o S
  | F.nil, _ => rfl
  | F.pt S 0 X, h => by rw [t0, o0, t_eq (S := S) h]
  | F.pt _ (_ + 1) _, h => absurd h (by simp [one])

/-! ## Rising points beside each other: only the last one counts -/
theorem later_mg {a m1 m2 : RoadFootRowOrder.T × Bool} (h : Dn m2 m1) : later (later a m1) m2 = later a m2 := by
  rcases le_or_gt m2.1 a.1 with q | q
  · rw [later_ge q, later_ge (h.1.trans q)]; exact later_ge q
  · rw [later_lt q]
    rcases h.1.lt_or_eq with l | l
    · exact later_lt (by rw [later_fst]; exact max_lt q l)
    · have e : later a m1 = m1 := later_lt (l ▸ q)
      rw [e, later_ge l.ge]
      refine Prod.ext l ?_
      cases b : m2.2 with
      | false => rfl
      | true =>
        rcases h.2 b with h | h
        · exact absurd l h.ne
        · rw [h] at q; exact absurd q (not_lt_nil _)
theorem put_mg {V : RoadFootRowOrder.T} {e1 e2} {m1 m2 : RoadFootRowOrder.T × Bool} (g : e1 < e2) (h : Dn m2 m1) : put (put V e1 m1) e2 m2 = put V e2 m2 := by
  rw [put_put g]
  rcases h.1.lt_or_eq with l | l
  · rw [later_lt l]
  · rw [later_ge l.ge]
    cases b : m2.2 with
    | false => exact congrArg _ (Prod.ext l b.symm)
    | true =>
      have z : m2.1 = nil := (h.2 b).resolve_left l.not_lt
      rw [put_le (by rw [l, z]; exact nil_le _), put_le (by rw [z]; exact nil_le _)]
/-- The same values on all levels. -/
def Eqv (X Y : F) : Prop := ∀ j, v j X = v j Y ∧ s j X = s j Y
theorem Eqv.trans {X Y Z} (h : Eqv X Y) (h' : Eqv Y Z) : Eqv X Z := fun j => ⟨(h j).1.trans (h' j).1, (h j).2.trans (h' j).2⟩
theorem Eqv.symm {X Y} (h : Eqv X Y) : Eqv Y X := fun j => ⟨(h j).1.symm, (h j).2.symm⟩
theorem eqv_pt {S S' k X} (hk : k ≤ 1) (h : Eqv S S') : Eqv (F.pt S k X) (F.pt S' k X) := fun j => by
  rw [v_pt, v_pt, s_pt, s_pt, e_le (by omega), e_le (by omega), (h j).1, (h j).2]; exact ⟨rfl, rfl⟩
theorem mg {k a b} (hk : k ≤ 1) (h : v k a < v k b) (h' : ∀ j, Dn (m j k b) (m j k a)) (Q) : Eqv (F.pt (F.pt Q k a) k b) (F.pt Q k b) := fun j => by
  rw [v_pt, v_pt, v_pt, s_pt, s_pt, s_pt, e_le (by omega), e_le (by omega), e_le (by omega)]
  exact ⟨put_mg (ch_lt.2 (.inr ⟨rfl, h⟩)) (h' j), later_mg (h' j)⟩
theorem dn0 {a b} (h : v 0 a < v 0 b) (j) : Dn (m j 0 b) (m j 0 a) := by
  rcases Nat.eq_zero_or_pos j with rfl | q
  · rw [m_eq, m_eq]; exact ⟨h.le, fun _ => .inl h⟩
  · rw [m_lt q, m_lt q]; exact ⟨le_rfl, fun h => absurd h (by simp)⟩
theorem dn1 {a b} (h : Bl 0 b a) (j) : Dn (m j 1 b) (m j 1 a) := by
  rcases lt_trichotomy 1 j with q | rfl | q
  · rw [m_lt q, m_lt q]; exact ⟨le_rfl, fun h => absurd h (by simp)⟩
  · rw [m_eq, m_eq]; exact ⟨(h 1 (Nat.zero_le _)).1.le, fun _ => .inl (h 1 (Nat.zero_le _)).1⟩
  · rw [m_gt q, m_gt q]; exact (h j (Nat.zero_le _)).2
theorem bl0 {a b} (h : v 0 a < v 0 b) (Q) : Bl 0 (F.pt Q 0 b) (F.pt Q 0 a) := fun j _ => by
  rw [v_pt, v_pt, s_pt, s_pt, e_le (by omega), e_le (by omega)]
  exact ⟨put_dn (ch_lt.2 (.inr ⟨rfl, h⟩)) (dn0 h j), dn_later (dn0 h j)⟩
theorem bl_pre (S k X) : Bl 0 (F.pt S k X) S := fun j _ => by
  rw [v_pt, s_pt]
  refine ⟨lt_put _ _ _, by rw [later_fst]; exact le_max_left _ _, fun h => .inl ?_⟩
  rcases le_or_gt (m j k X).1 (s j S).1 with q | q
  · rw [later_ge q] at h; exact absurd h (by simp)
  · rw [later_lt q]; exact q
/-- Points x 0, x 1, …, x k beside each other behind Q. -/
def sq (Q : F) (k : ℕ) (x : ℕ → F) : ℕ → F | 0 => F.pt Q k (x 0) | i + 1 => F.pt (sq Q k x i) k (x (i + 1))
theorem sq_e {Q k x} (hk : k ≤ 1) (h : ∀ i, v k (x i) < v k (x (i + 1))) (h' : ∀ i j, Dn (m j k (x (i + 1))) (m j k (x i))) :
    ∀ i, Eqv (sq Q k x i) (F.pt Q k (x i))
  | 0 => fun _ => ⟨rfl, rfl⟩
  | i + 1 => (eqv_pt hk (sq_e hk h h' i)).trans (mg hk (h i) (h' i) Q)
theorem RL.eqv {X X'} {Y Z : ℕ → F} (h : RL X Y) (e : Eqv X X') (h' : ∀ i, Eqv (Z i) (Y i)) : RL X' Z := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have := h.l j; rw [(e j).1] at this; simpa only [fun i => ((h' i) j).1] using this
  · have := h.m j; rw [(e j).2] at this; simpa only [fun i => ((h' i) j).2] using this
/-- Points of kind 0 only, with values below b. -/
def Lo (b : RoadFootRowOrder.T) : F → Prop | F.nil => True | F.pt S k X => Lo b S ∧ k = 0 ∧ v 0 X < b
theorem lo_abs {y} : ∀ {Q}, Lo (v 0 y) Q → Eqv (F.pt Q 0 y) (F.pt F.nil 0 y)
  | F.nil, _ => fun _ => ⟨rfl, rfl⟩
  | F.pt S k X, h => by
    obtain ⟨h1, rfl, h2⟩ := h
    exact (mg (Nat.zero_le _) h2 (dn0 h2) S).trans (lo_abs h1)
theorem seen0 (S X) : v 0 X ≤ (s 0 (F.pt S 0 X)).1 := by rw [s_pt, later_fst, m_eq]; exact le_max_right _ _
theorem s_pre (j S k X) : (s j S).1 ≤ (s j (F.pt S k X)).1 := by rw [s_pt, later_fst]; exact le_max_left _ _
theorem v_pre (j S k X) : v j S < v j (F.pt S k X) := by rw [v_pt]; exact lt_put _ _ _
theorem lo_n {b} : ∀ {P}, v 0 (o P) < b → Lo b (n P)
  | F.nil, _ => trivial
  | F.pt S 0 X, h => ⟨lo_n ((v_pre 0 (o S) 0 (o X)).trans h), rfl, ((seen0 (o S) (o X)).trans (sv 0 _)).trans_lt h⟩
  | F.pt S (_ + 1) X, h => ⟨lo_n ((v_pre 0 (o S) 1 (t X)).trans h), rfl, h⟩
theorem lo_o {b} : ∀ {S}, one S = false → (s 0 (o S)).1 < b → Lo b (o S)
  | F.nil, _, _ => trivial
  | F.pt S 0 X, h, l => ⟨lo_o (S := S) h ((s_pre 0 (o S) 0 (o X)).trans_lt l), rfl, (seen0 (o S) (o X)).trans_lt l⟩
  | F.pt _ (_ + 1) _, h, _ => absurd h (by simp [one])

/-! ## What the calls of a row do to the three translations -/
/-- The calls `X' i` of `X`: the values rise to the value of `X`. -/
structure IR (X : F) (X' : ℕ → F) : Prop where
  o : Lm 0 (v 0 (o X)) fun i => v 0 (o (X' i))
  t : RL (t X) fun i => t (X' i)
  n : RL (n X) fun i => n (X' i)
  one : ∀ i, one (X' i) = one X
  z : RoadFootLimitOne.one X = false → RL (RoadFootLimitOne.o X) fun i => RoadFootLimitOne.o (X' i)
theorem w0 {x} {x' : ℕ → F} (h : Lm 0 (v 0 x) fun i => v 0 (x' i)) (P) : RL (F.pt P 0 x) fun i => F.pt P 0 (x' i) := wrap h (fun j q => absurd q (by omega)) P
theorem w1 {x} {x' : ℕ → F} (h : RL x x') (P) : RL (F.pt P 1 x) fun i => F.pt P 1 (x' i) := wrap (h.l 1) (fun j _ => h.m j) P
theorem wrap0 {X} {X' : ℕ → F} (h : Lm 0 (v 0 (o X)) fun i => v 0 (o (X' i))) (P) : IR (F.pt P 0 X) fun i => F.pt P 0 (X' i) :=
  ⟨(w0 h (o P)).l 0, w0 h (t P), w0 h (n P), fun _ => rfl, fun _ => w0 h (o P)⟩
theorem wrap1 {X} {X' : ℕ → F} (h : IR X X') (P) : IR (F.pt P 1 X) fun i => F.pt P 1 (X' i) := by
  have c := w1 h.t (o P)
  have c0 := w0 (c.l 0) (n P)
  refine ⟨c.l 0, ?_, c0, fun _ => rfl, fun h => absurd h (by simp [one])⟩
  simp only [t1, h.one]
  cases q : one X with
  | true => simpa using w1 c0 (t P)
  | false => simpa using w1 (h.z q) (t P)
theorem climbs : ∀ {B : Ctx} {X} {X' : ℕ → F}, IR X X' → (∀ f ∈ B, f.2 ≤ 1) → IR (plug B X) fun i => plug B (X' i)
  | [], _, _, h, _ => h
  | (P, k) :: B, X, X', h, hB => by
    have hk : k ≤ 1 := hB (P, k) (by simp)
    refine climbs (B := B) ?_ fun f hf => hB f (by simp [hf])
    interval_cases k
    · exact wrap0 h.o P
    · exact wrap1 h P

/-! ## A leaf of kind 0 -/
theorem o_rep0 (P S) : ∀ i, o (rep P 0 S i) = rep (o P) 0 (o S) i | 0 => rfl | i + 1 => by rw [rep, o0, o_rep0 P S i]; rfl
theorem t_rep0 (P S) : ∀ i, t (rep P 0 S i) = rep (t P) 0 (o S) i | 0 => rfl | i + 1 => by rw [rep, t0, t_rep0 P S i]; rfl
theorem n_rep0 (P S) : ∀ i, n (rep P 0 S i) = rep (n P) 0 (o S) i | 0 => rfl | i + 1 => by rw [rep, n0, n_rep0 P S i]; rfl
theorem one_rep0 (P S) : ∀ i, one (rep P 0 S i) = one P | 0 => rfl | i + 1 => one_rep0 P S i
theorem o_rep1 (P S) : ∀ i, o (rep P 1 S i) = rep (o P) 1 (t S) i | 0 => rfl | i + 1 => by rw [rep, o1, o_rep1 P S i]; rfl
theorem n_rep1 (P S) : ∀ i, n (rep P 1 S i) = sq (n P) 0 (rep (o P) 1 (t S)) i
  | 0 => rfl
  | i + 1 => by rw [rep, n1, n_rep1 P S i, o_rep1]; rfl
theorem t_rep1 (P S) (h : one S = true) : ∀ i, t (rep P 1 S i) = sq (t P) 1 (sq (n P) 0 (rep (o P) 1 (t S))) i
  | 0 => by rw [rep, t1, if_pos h]; rfl
  | i + 1 => by rw [rep, t1, if_pos h, t_rep1 P S h i, n_rep1, o_rep1]; rfl
theorem t_rep1' (P S) (h : one S = false) : ∀ i, t (rep P 1 S i) = rep (t P) 1 (o S) i
  | 0 => by rw [rep, t1, h]; rfl
  | i + 1 => by rw [rep, t1, t_rep1' P S h i, h]; rfl
theorem one_rep1 (P S) : ∀ i, one (rep P 1 S i) = true | 0 => rfl | _ + 1 => rfl
theorem zero0 (P S) : IR (F.pt P 0 (F.pt S 0 F.nil)) (rep P 0 S) := by
  refine ⟨?_, ?_, ?_, one_rep0 P S, fun _ => ?_⟩ <;> simp only [o_rep0, t_rep0, n_rep0]
  exacts [(copies (o P) 0 (o S)).l 0, copies (t P) 0 (o S), copies (n P) 0 (o S), copies (o P) 0 (o S)]
theorem zero1 (P S) : IR (F.pt P 1 (F.pt S 0 F.nil)) (rep P 1 S) := by
  have c := copies (o P) 1 (t S)
  have up : ∀ i, v 0 (rep (o P) 1 (t S) i) < v 0 (rep (o P) 1 (t S) (i + 1)) := fun i => v_pre 0 _ 1 _
  have e : ∀ i, Eqv (sq (n P) 0 (rep (o P) 1 (t S)) i) (F.pt (n P) 0 (rep (o P) 1 (t S) i)) := sq_e (Nat.zero_le _) up fun i => dn0 (up i)
  have c0 := w0 (c.l 0) (n P)
  have cn : RL (F.pt (n P) 0 (F.pt (o P) 1 (t (F.pt S 0 F.nil)))) (sq (n P) 0 (rep (o P) 1 (t S))) := RL.eqv c0 (fun _ => ⟨rfl, rfl⟩) e
  refine ⟨?_, ?_, ?_, one_rep1 P S, fun h => absurd h (by simp [one])⟩
  · simp only [o_rep1]; exact c.l 0
  · cases q : one S with
    | true =>
      simp only [t_rep1 P S q]
      rw [t1, if_pos (show one (F.pt S 0 F.nil) = true from q)]
      have b : ∀ i, Bl 0 (sq (n P) 0 (rep (o P) 1 (t S)) (i + 1)) (sq (n P) 0 (rep (o P) 1 (t S)) i) := fun i => bl_pre _ _ _
      exact RL.eqv (w1 cn (t P)) (fun _ => ⟨rfl, rfl⟩) (sq_e le_rfl (fun i => (b i 1 (Nat.zero_le _)).1) fun i => dn1 (b i))
    | false =>
      simp only [t_rep1' P S q]
      rw [t1, if_neg (by rw [show one (F.pt S 0 F.nil) = false from q]; simp)]
      exact copies (t P) 1 (o S)
  · simp only [n_rep1]; exact cn

/-! ## A leaf of kind 1 -/
theorem o_it0 (S) : ∀ i, o (it S 0 [] i) = it (o S) 0 [] i | 0 => rfl | i + 1 => by rw [it, plug, o0, o_it0 S i]; rfl
theorem stay (S) : Lm 0 (v 0 (o (F.pt S 1 F.nil))) fun i => v 0 (o (it S 0 [] i)) := by
  simp only [o_it0]; exact go_i (i := 0) (A := []) (o S) (by simp)
theorem t_it (P S) : ∀ i, t (it S 0 [(P, 1)] i) = it (t S) 0 [(o P, 1)] i
  | 0 => rfl
  | i + 1 => by rw [it, plug, plug, t0, o1, t_it P S i]; rfl
theorem one_it (P S) : ∀ i, one (it S 0 [(P, 1)] i) = one S | 0 => rfl | _ + 1 => rfl
/-- The same limit from the second place on. -/
theorem RL.shift {X} {Y Z : ℕ → F} (h : RL X Y) (e : ∀ i, Z (i + 1) = Y i) (h0 : ∀ j, v j (Z 0) < v j X)
    (h1 : ∀ j, (s j X).2 = true ∧ (s j (Z 0)).1 < (s j X).1 ∨ (s j X).2 = false ∧ (s j (Z 0)).1 = (s j X).1) : RL X Z := by
  refine ⟨fun j => ⟨fun i => ?_, fun g hg l => ev_shift ?_⟩, fun j => ?_⟩
  · cases i with
    | zero => exact h0 j
    | succ i => rw [e]; exact (h.l j).lt i
  · simp only [e]; exact (h.l j).co g hg l
  · rcases h.m j with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · refine .inl ⟨a, fun i => ?_, c.imp id fun c => ev_shift (by simpa only [e] using c)⟩
      cases i with
      | zero =>
        rcases h1 j with ⟨q, r⟩ | ⟨_, r⟩
        · rcases a with a | a
          · rw [q] at a; exact absurd a (by simp)
          · rw [a] at r; exact absurd r (not_lt_nil _)
        · exact r
      | succ i => simpa only [e] using b i
    · refine .inr ⟨a, fun i => ?_, fun g hg l => ev_shift (by simpa only [e] using c g hg l)⟩
      cases i with
      | zero =>
        rcases h1 j with ⟨_, r⟩ | ⟨q, _⟩
        · exact r
        · rw [q] at a; exact absurd a (by simp)
      | succ i => simpa only [e] using b i
theorem pass (P S) : IR (F.pt P 1 (F.pt S 1 F.nil)) fun i => F.pt P 1 (it S 0 [(P, 1)] i) := by
  set x := F.pt (o P) 1 (F.pt (t S) 1 F.nil) with hx
  set y : ℕ → F := fun i => F.pt (o P) 1 (it (t S) 0 [(o P, 1)] i) with hy
  have L : Lm 0 (v 0 x) fun i => v 0 (y i) := go_i (i := 0) (A := [(o P, 1)]) (t S) (by simp)
  have ox : o (F.pt P 1 (F.pt S 1 F.nil)) = x := by rw [o1, t1, if_neg (by simp [one])]; rfl
  have oy : ∀ i, o (F.pt P 1 (it S 0 [(P, 1)] i)) = y i := fun i => by rw [o1, t_it]
  refine ⟨by simp only [ox, oy]; exact L, ?_, ?_, fun _ => rfl, fun h => absurd h (by simp [one])⟩
  · have c0 := w0 L (n P)
    have e1 : t (F.pt P 1 (F.pt S 1 F.nil)) = F.pt (t P) 1 (F.pt (n P) 0 x) := by rw [t1, if_pos (by simp [one]), ← o1, ox]
    simp only [e1, t1, one_it, ← o1, oy]
    cases q : one S with
    | true => simpa using w1 c0 (t P)
    | false =>
      simp only [Bool.false_eq_true, if_false]
      refine w1 ?_ (t P)
      have hS : (s 0 (o S)).1 < v 0 x := by
        refine lt_of_le_of_lt ?_ (L.lt 1)
        refine le_trans ?_ (sv 0 (y 1))
        change _ ≤ (s 0 (F.pt (o P) 1 (F.pt (t S) 0 (y 0)))).1
        rw [s_pt, later_fst, m_gt (Nat.zero_lt_one), t_eq q]
        exact (s_pre 0 (o S) 0 (y 0)).trans (le_max_right _ _)
      have a1 : Lo (v 0 x) (n P) := lo_n (v_pre 0 _ 1 _)
      have a2 : Lo (v 0 x) (o S) := lo_o q hS
      have c : RL (F.pt (n P) 0 x) fun i => F.pt (o S) 0 (y i) :=
        RL.eqv (w0 L (o S)) ((lo_abs a2).trans (lo_abs a1).symm) fun _ _ => ⟨rfl, rfl⟩
      have ab := (lo_abs a1).trans (lo_abs a2).symm
      refine RL.shift c (fun i => by rw [it, o0, plug, plug, oy]) (fun j => ?_) fun j => ?_
      · rw [(ab j).1]; exact v_pre j _ 0 _
      · rw [(ab j).2, s_pt]
        change _ ∧ (s j (o S)).1 < _ ∨ _ ∧ (s j (o S)).1 = _
        rcases Nat.eq_zero_or_pos j with rfl | r
        · left; rw [m_eq, later_lt hS]; exact ⟨rfl, hS⟩
        · right; rw [m_lt r, later_ge (nil_le _)]; exact ⟨rfl, rfl⟩
  · have c0 := w0 L (n P)
    simp only [n1, ← o1, ox, oy]; exact c0

/-! ## The ranks -/
open RoadFootWords (Z z_plug z_swap Same Called)
theorem z_one : ∀ {w}, Z w → one w = false | F.nil, _ => rfl | F.pt S 0 _, h => z_one (w := S) h.2 | F.pt _ (_ + 1) _, h => absurd h.1 (by simp)
theorem z_o : ∀ {w}, Z w → Z (o w) | F.nil, _ => trivial | F.pt S 0 _, h => ⟨rfl, z_o (w := S) h.2⟩ | F.pt _ (_ + 1) _, h => absurd h.1 (by simp)
theorem top_ir {w} {w' : ℕ → F} (h : IR w w') (hz : Z w) (i) : key (o (w' i)) < key (o w) := ((h.z (z_one hz)).l 1).lt i
theorem top_co {w} {w' : ℕ → F} (h : IR w w') (hz : Z w) {g} (hg : N 1 g) (l : g < key (o w)) : ∃ i, g ≤ key (o (w' i)) :=
  let ⟨i, h⟩ := (((h.z (z_one hz)).l 1).co g hg l).exists; ⟨i, h.le⟩
variable {b : ℕ → ℕ∞} (hb : b 1 = 1)
include hb
/-- **The calls of `w` with the limit 1 have values below that of `o w`, and nothing below is left out.** -/
theorem main1 {w u : F} (h : Step (Bd b) w u) (hz : Z w) (hk : Kd 1 w) :
    key (o u) < key (o w) ∧ ∀ g, N 1 g → g < key (o w) → ∃ v, Step (Bd b) w v ∧ g ≤ key (o v) := by
  cases h with
  | top =>
    rw [o0, key, key, show o F.nil = F.nil from rfl, v_leaf]
    exact ⟨lt_add _ _, fun g _ l => ⟨u, .top u, le_of_lt_succ l⟩⟩
  | zero P j B S k =>
    obtain ⟨h1, _⟩ := kd_plug.1 hk
    have hj : j ≤ 1 := (h1 (P, j) (by simp)).2
    have r : IR (plug ((P, j) :: B) (F.pt S 0 F.nil)) fun i => plug B (rep P j S i) := by
      refine climbs (B := B) (X := F.pt P j (F.pt S 0 F.nil)) ?_ fun f hf => (h1 f (by simp [hf])).2
      interval_cases j
      exacts [zero0 P S, zero1 P S]
    refine ⟨top_ir r hz k, fun g hg l => ?_⟩
    obtain ⟨i, q⟩ := top_co r hz hg l
    exact ⟨_, .zero P j B S i, q⟩
  | go A B S i k h =>
    obtain ⟨h1, _, h2, _⟩ := kd_plug.1 hk
    obtain rfl : i = 0 := by omega
    obtain ⟨a1, a2, a3⟩ := id h
    have r : IR (plug (A ++ B) (F.pt S 1 F.nil)) fun i => plug (A ++ B) (it S 0 A i) := by
      rw [zero_add, hb] at a2
      rw [zero_add] at a1 a3
      rw [hb] at a3
      match A, a1, a2, a3, h1 with
      | [], _, _, a3, h1 =>
        match B, a3, h1, hz with
        | [], _, _, hz => exact absurd hz.1 (by simp)
        | (P, q) :: B, a3, h1, _ =>
          have : q = 0 := by
            by_contra c
            exact absurd (a3 _ _ rfl (show 1 ≤ q by omega)) (by simp)
          subst this
          exact climbs (B := B) (wrap0 (stay S) P) fun f hf => (h1 f (by simp [hf])).2
      | [(P, q)], a1, _, _, h1 =>
        obtain rfl : q = 1 := le_antisymm (h1 (P, q) (by simp)).2 (a1 (P, q) (by simp))
        exact climbs (B := B) (pass P S) fun f hf => (h1 f (by simp [hf])).2
      | _ :: _ :: A, _, a2, _, _ =>
        exfalso
        have : A.length + 1 + 1 ≤ 1 := by exact_mod_cast a2
        omega
    refine ⟨top_ir r hz k, fun g hg l => ?_⟩
    obtain ⟨i, q⟩ := top_co r hz hg l
    exact ⟨_, .go A B S 0 i h, q⟩
omit hb in
theorem z_step1 {w v : F} (h : Step (Bd b) w v) (hz : Z w) : Z v := by
  cases h with
  | top => exact hz.2
  | zero P j B S k => exact RoadFootRowOrder.z_step (.zero P j B S k) hz
  | go A B S i k h =>
    refine z_swap (fun e => ?_) hz
    rw [e] at hz; exact absurd hz.1 (by simp)
/-- **The rank of a word with the limit 1 on kind 1 is the rank of its translation without limits.** Kinds 0 and 1, the points of the lowest row of kind 0. -/
theorem rank_o {w} (hz : Z w) (hk : Kd 1 w) : (ends_bd b w).rank = (ends (o w)).rank := by
  generalize ends_bd b w = a
  induction a with
  | intro w a ih =>
    have ih := fun v (s : Step (Bd b) w v) => ih v s (z_step1 s hz) (kd_step' s hk)
    apply le_antisymm
    · rw [Acc.rank_eq]
      refine Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt ?_
      rw [ih v s]
      refine lt_of_le_of_ne ((rank_le_iff (z_o (z_step1 s hz)) (z_o hz)).2 (main1 hb s hz hk).1.le) fun e => ?_
      exact (main1 hb s hz hk).1.ne ((rank_eq_iff (z_o (z_step1 s hz)) (z_o hz)).1 e)
    · rw [Acc.rank_eq (ends (o w))]
      refine Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt ?_
      have ne : w ≠ F.nil := by
        rintro rfl
        exact not_lt_nil _ (main s (z_o hz)).1
      obtain ⟨u, su⟩ : ∃ u, Step (Bd b) w u := by
        obtain rfl | ⟨C, S, i, rfl⟩ := RoadFootWords.last w
        · exact absurd rfl ne
        · exact ⟨_, rem' (RoadFootReachCount.ex_bd b) C S i⟩
      obtain ⟨u, su, l⟩ := (main1 hb su hz hk).2 _ ((good v).n 1) (main s (z_o hz)).1
      refine ((rank_le_iff (RoadFootRowOrder.z_step s (z_o hz)) (z_o (z_step1 su hz))).2 l).trans_lt ?_
      rw [← ih u su]
      exact Acc.rank_lt_of_rel (Acc.intro w a) su


/-! ## Words as lists of numbers -/
open RoadFootWords (NI hi wd bound)
omit hb in
theorem hi_0 : ∀ X, hi 0 X | F.nil => trivial | F.pt _ l _ => Nat.zero_le l
omit hb in
/-- The translation of a forest that comes from a word comes from a word. -/
theorem ni_o : ∀ {X}, NI X → NI (o X) ∧ NI (t X) ∧ NI (n X) ∧ (hi 1 X → hi 1 (o X) ∧ hi 1 (t X))
  | F.nil, _ => ⟨trivial, trivial, trivial, fun _ => ⟨trivial, trivial⟩⟩
  | F.pt S 0 X, h => by
    obtain ⟨a1, a2, a3, _⟩ := ni_o (X := S) h.1
    obtain ⟨b1, _⟩ := ni_o (X := X) h.2.2
    exact ⟨⟨a1, hi_0 _, b1⟩, ⟨a2, hi_0 _, b1⟩, ⟨a3, hi_0 _, b1⟩, fun q => absurd (show 1 ≤ 0 from q) (by omega)⟩
  | F.pt S (k + 1) X, h => by
    obtain ⟨a1, a2, a3, a4⟩ := ni_o (X := S) h.1
    obtain ⟨b1, b2, _⟩ := ni_o (X := X) h.2.2
    have q : hi 1 S := by
      have := h.2.1
      cases S with
      | nil => trivial
      | pt _ l _ => exact le_trans (show 1 ≤ k + 1 by omega) this
    have c : NI (F.pt (o S) 1 (t X)) := ⟨a1, (a4 q).1, b2⟩
    refine ⟨c, ⟨a2, (a4 q).2, ?_⟩, ⟨a3, hi_0 _, c⟩, fun _ => ⟨le_refl 1, le_refl 1⟩⟩
    change NI (if one X = true then F.pt (n S) 0 (F.pt (o S) 1 (t X)) else o X)
    split_ifs
    exacts [⟨a3, hi_0 _, c⟩, b1]
omit hb in
/-- **The same for words**, `RoadFootWords.call` with the limit 1 for the jump 2: `X` is the forest of `w` (`RoadFootRowOrder.ex_forest`), `Kd 1 X` says that
all jumps are at most 2, and `wd 0 (o X)` is the translated word. -/
theorem word_rank_o {l : ℕ → Option ℕ} (hl : l 2 = some 1) {w X} (h : Same w X) (hk : Kd 1 X) (a : Acc (Called l) w)
    (a' : Acc (Called fun _ => none) (wd 0 (o X))) : a.rank = a'.rank := by
  obtain ⟨rfl, hn, hz⟩ := id h
  have h' : Same (wd 0 (o X)) (o X) := ⟨rfl, (ni_o hn).1, z_o hz⟩
  rw [RoadFootRowOrder.word_rank h' a', ← rank_o (b := bound l) (by simp [bound, hl]) hz hk]
  exact le_antisymm (RoadFootWords.to_forest h _).2 (RoadFootWords.to_word h a).2
/-- 0 2 4 6 with the limit 1 has the rank of 0 2 4 5 7 9 without limits; 0 2 4 keeps its rank. -/
example : wd 0 (o (F.pt F.nil 0 (F.pt F.nil 1 (F.pt F.nil 1 (F.pt F.nil 1 F.nil))))) = [0, 2, 4, 5, 7, 9] := by decide
example : wd 0 (o (F.pt F.nil 0 (F.pt F.nil 1 (F.pt F.nil 1 F.nil)))) = [0, 2, 4] := by decide

#print axioms rank_o
#print axioms word_rank_o
end LogicUnity.CrossRepo.RoadFootLimitOne
