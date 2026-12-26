import LogicUnity.CrossRepo.RoadFootLimitOne

/-!
# Limits 0 and 1, any number of kinds: a translation into words without limits

A general system, one row of letters, changed at the end only. Each kind i ≥ 1 has the limit 0 or 1 (`μ i`: the limit is 1): a last leaf of kind i stops at
its own point, or passes over one point of at least its kind. `RoadFootLimitOne` is the case of one kind with the limit 1.

Three translations of a row into rows without limits, with kinds 0 and 1 only. W = 1(∅); cc i = number of limits 1 among the kinds 1, …, i;
Ω^c · ω^y is written 0(y) for c = 0 and 1(W … W 0(y)), c − 1 times W, for c > 0 (`E`).
* `o`, contents of a point of kind 0, also whole words: 0(X) goes to 0(o X), j(X) to 1(tp j X).
* `tp k`, contents of a point of kind k: it begins with `bs k`; 0(X) goes to 0(o X); j(X) behind S goes to Ω^c · ω^y with c = cc (min j k) and y the finished
  number `o (S j(X))`. Only if the leaves of kind j can still leave X (limit 1, j ≤ k, `flag`), the contents of X stay visible: 1(n (c − 1) X).
* `n b`, closed rows behind b points W.

`rank_o`: **the rank of a word with the limits is the rank of its translation without limits**; `word_rank_o` for words as lists of numbers. Both halves.

The proof. Without limits a row X has values `v j X`, and on the ground only `v 0` is seen. `tb`: contents of a point of kind j lie below the beginning of the
next kind. `cf`: what is seen in the contents is at most the value of the row on the ground. `os`: a row lies on the ground below each collapse above it.
`col`: an iteration with a greater beginning passes everything that the iteration without limits passes. `stay`, `pass`: so the calls of a leaf that passes no
point, or one, rise to the value of the translation; `climbs` carries this outwards.
-/

namespace LogicUnity.CrossRepo.RoadFootLimitSmall
open RoadFootReachMono RoadFootReachEnds RoadFootRowAll Relation Filter
open RoadFootLimitOne (put_mg later_mg Eqv eqv_pt mg dn0 dn1 bl0 bl_pre sq sq_e RL.eqv seen0 s_pre v_pre w0)
open RoadFootReachCount (Kd)
open RoadFootRankNest (kd_plug)
open RoadFootRowOrder hiding Gp Gc Nd N0 Nc gp_cn nd_cn n0_nil nd_add gp_add nd_mem gp_mem n0_part sz_part gp_ev gp_cut nd_cut gp_prefix n0_cut n0_put
  D chd app dat Good GoodC good_chd good_app good_dat M CL RL cof_ev m_le m_later put_lim cl_rl cl_zero rl_cl climb rp_cof dat_leaf dat_succ copies J3 JC JR
  jr_app jr_chd jr_chain jr_base LR lr_chain lr_base climbing key main le_rank rank_le_iff rank_eq_iff word_le_iff
open RoadFootRowOrder.T
abbrev TT := RoadFootRowOrder.T

/-! ## The translation -/
/-- `b` points W = 1(∅) beside each other. -/
def wb : ℕ → F | 0 => F.nil | b + 1 => F.pt (wb b) 1 F.nil
section defs
variable (μ : ℕ → Bool)
/-- Number of kinds ≤ i with the limit 1. -/
def cc : ℕ → ℕ | 0 => 0 | i + 1 => cc i + if μ (i + 1) = true then 1 else 0
/-- What the contents of a point of kind k begin with. -/
def bs : ℕ → F | 0 => F.nil | 1 => F.nil | j + 2 => F.pt (if μ (j + 1) = true then F.nil else bs (j + 1)) 1 (wb (cc μ (j + 1)))
/-- Is there a last leaf in the row whose reach passes a point of kind k with a limit 1 at most k? -/
def flag (k : ℕ) : F → Bool | F.nil => false | F.pt S 0 _ => flag k S | F.pt S (l + 1) _ => flag k S || decide (0 < cc μ (min (l + 1) k))
/-- `E c V y`: V and then Ω^c · ω^y. -/
def E : ℕ → F → F → F | 0, V, y => F.pt V 0 y | b + 1, V, y => F.pt V 1 (F.pt (wb b) 0 y)
/-- The translations `o`, `n b`, `tp k` of a row in one recursion. -/
def d : F → F × (ℕ → F) × (ℕ → F)
  | F.nil => (F.nil, wb, bs μ)
  | F.pt S 0 X => (F.pt (d S).1 0 (d X).1, fun b => F.pt ((d S).2.1 b) 0 (d X).1, fun k => F.pt ((d S).2.2 k) 0 (d X).1)
  | F.pt S (l + 1) X => (F.pt (d S).1 1 ((d X).2.2 (l + 1)), fun b => F.pt (wb b) 0 (F.pt (d S).1 1 ((d X).2.2 (l + 1))), fun k =>
      if 0 < cc μ (min (l + 1) k) ∧ μ (l + 1) = true ∧ l + 1 ≤ k ∧ flag μ (l + 1) X = false then F.pt ((d S).2.2 k) 1 ((d X).2.1 (cc μ (min (l + 1) k) - 1))
      else E (cc μ (min (l + 1) k)) ((d S).2.2 k) (F.pt (d S).1 1 ((d X).2.2 (l + 1))))
/-- As contents of a point of kind 0. -/
def o (X : F) : F := (d μ X).1
/-- Closed, behind `b` points W. -/
def n (b : ℕ) (X : F) : F := (d μ X).2.1 b
/-- As contents of a point of kind `k ≥ 1`. -/
def tp (k : ℕ) (X : F) : F := (d μ X).2.2 k
end defs
variable {μ : ℕ → Bool}
theorem o0 (S X) : o μ (F.pt S 0 X) = F.pt (o μ S) 0 (o μ X) := rfl
theorem o1 (S l X) : o μ (F.pt S (l + 1) X) = F.pt (o μ S) 1 (tp μ (l + 1) X) := rfl
theorem n0 (b S X) : n μ b (F.pt S 0 X) = F.pt (n μ b S) 0 (o μ X) := rfl
theorem n1 (b S l X) : n μ b (F.pt S (l + 1) X) = F.pt (wb b) 0 (o μ (F.pt S (l + 1) X)) := rfl
theorem tp0 (k S X) : tp μ k (F.pt S 0 X) = F.pt (tp μ k S) 0 (o μ X) := rfl
theorem tp1 (k S l X) : tp μ k (F.pt S (l + 1) X) =
    if 0 < cc μ (min (l + 1) k) ∧ μ (l + 1) = true ∧ l + 1 ≤ k ∧ flag μ (l + 1) X = false then F.pt (tp μ k S) 1 (n μ (cc μ (min (l + 1) k) - 1) X)
    else E (cc μ (min (l + 1) k)) (tp μ k S) (o μ (F.pt S (l + 1) X)) := rfl
theorem tp_cl {k S l X} (h : ¬ (0 < cc μ (min (l + 1) k) ∧ μ (l + 1) = true ∧ l + 1 ≤ k ∧ flag μ (l + 1) X = false)) :
    tp μ k (F.pt S (l + 1) X) = E (cc μ (min (l + 1) k)) (tp μ k S) (o μ (F.pt S (l + 1) X)) := by rw [tp1, if_neg h]
theorem tp_op {k S l X} (h : 0 < cc μ (min (l + 1) k) ∧ μ (l + 1) = true ∧ l + 1 ≤ k ∧ flag μ (l + 1) X = false) :
    tp μ k (F.pt S (l + 1) X) = F.pt (tp μ k S) 1 (n μ (cc μ (min (l + 1) k) - 1) X) := by rw [tp1, if_pos h]
theorem flag1 (k S l X) : flag μ k (F.pt S (l + 1) X) = (flag μ k S || decide (0 < cc μ (min (l + 1) k))) := rfl
theorem cc_mono {i j} (h : i ≤ j) : cc μ i ≤ cc μ j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

/-! ## Values of rows with one kind above 0 -/
theorem put_ub {V W : TT} {e e' m m'} (hW : W < put V e m) (g : e' < e) (h : m'.1 < put V e m) : put W e' m' < put V e m := by
  have key : ∀ K, K < put V e m → add K e' < put V e m := by
    intro K hK
    unfold put at hK ⊢
    split_ifs at hK ⊢ with h1 h2
    · exact add_below hK g
    · exact below_big h2.2 hK g
    · exact add_below hK g
  have : put W e' m' = add W e' ∨ put W e' m' = m'.1 ∨ put W e' m' = add m'.1 e' := by
    unfold put; split_ifs <;> simp
  rcases this with q | q | q <;> rw [q]
  exacts [key _ hW, h, key _ h]
theorem v10 (V u) : v 1 (F.pt V 0 u) = add (v 1 V) (ch 0 (v 0 u)) := by
  rw [v_pt, e_le (by omega), m_lt Nat.zero_lt_one, put_le (nil_le _)]
theorem v11 (V) {y} (h : v 1 y < add nil (ch 1 (v 1 y))) : v 1 (F.pt V 1 y) = add (v 1 V) (ch 1 (v 1 y)) := by
  rw [v_pt, e_le (by omega), m_eq]
  exact if_pos (h.trans_le (add_mono_left (nil_le _) _))
theorem v01 (V y) : v 0 (F.pt V 1 y) = put (v 0 V) (ch 1 (v 1 y)) (s 0 y) := by rw [v_pt, e_le (by omega), m_gt Nat.zero_lt_one]
theorem v00 (V y) : v 0 (F.pt V 0 y) = put (v 0 V) (ch 0 (v 0 y)) (v 0 y, true) := by rw [v_pt, e_le (by omega), m_eq]
theorem s01 (V y) : (s 0 (F.pt V 1 y)).1 = max (s 0 V).1 (s 0 y).1 := by rw [s_pt, later_fst, m_gt Nat.zero_lt_one]
theorem s00 (V y) : (s 0 (F.pt V 0 y)).1 = max (s 0 V).1 (v 0 y) := by rw [s_pt, later_fst, m_eq]
theorem c01 {x y} : ch 0 x < ch 1 y := ch_lt.2 (.inl Nat.zero_lt_one)
theorem ck {k x y} (h : x < y) : ch k x < ch k y := ch_lt.2 (.inr ⟨rfl, h⟩)
theorem s_wb : ∀ b, (s 0 (wb b)).1 = nil | 0 => rfl | b + 1 => by rw [wb, s01, s_wb b]; exact max_self _
theorem sm_nil {z} : v 1 F.nil < add nil (ch 1 z) := lt_add _ _
theorem wv_s (b) : v 1 (wb (b + 1)) = add (v 1 (wb b)) (ch 1 nil) := by rw [wb, v11 _ sm_nil]; rfl
theorem wv_lt {a b} (h : a < b) : v 1 (wb a) < v 1 (wb b) := by
  induction h with
  | refl => rw [wv_s]; exact lt_add _ _
  | step _ ih => rw [wv_s]; exact ih.trans (lt_add _ _)
theorem wv_le {a b} (h : a ≤ b) : v 1 (wb a) ≤ v 1 (wb b) := h.lt_or_eq.elim (fun h => (wv_lt h).le) fun h => by rw [h]
/-- Points of kind 0 behind `b` points W. -/
inductive Zr (b : ℕ) : F → Prop
  | wb : Zr b (wb b)
  | pt {S} (u) : Zr b S → Zr b (F.pt S 0 u)
theorem Zr.q {b y z} (hz : nil < z) (h : Zr b y) : v 1 y < add nil (ch 1 z) := by
  induction h with
  | wb =>
    induction b with
    | zero => exact lt_add _ _
    | succ b ih => rw [wv_s]; exact add_below ih (ck hz)
  | pt u _ ih => rw [v10]; exact add_below ih c01
theorem Zr.sm {b y} (h : Zr b y) : v 1 y < add nil (ch 1 (v 1 y)) := by
  rcases (nil_le (v 1 y)).lt_or_eq with q | q
  · exact h.q q
  · rw [← q]; exact lt_add _ _
theorem Zr.lt {b y} (h : Zr b y) : v 1 y < v 1 (RoadFootLimitSmall.wb (b + 1)) := by
  induction h with
  | wb => exact wv_lt (Nat.lt_succ_self _)
  | pt u _ ih => rw [v10]; rw [wv_s] at ih ⊢; exact add_below ih c01
theorem Zr.abs {b y x} (h : Zr b y) (l : (s 0 y).1 < v 0 x) : Eqv (F.pt y 0 x) (F.pt (RoadFootLimitSmall.wb b) 0 x) := by
  induction h with
  | wb => exact fun _ => ⟨rfl, rfl⟩
  | @pt S u _ ih =>
    rw [s00] at l
    exact (mg (Nat.zero_le _) (max_lt_iff.1 l).2 (dn0 (max_lt_iff.1 l).2) S).trans (ih (max_lt_iff.1 l).1)
theorem zr_n (b) : ∀ X, Zr b (n μ b X)
  | F.nil => .wb
  | F.pt S 0 _ => .pt _ (zr_n b S)
  | F.pt _ (_ + 1) _ => .pt _ .wb
/-- The entry that `E c V y` adds on level 1. -/
noncomputable def en : ℕ → F → Ch | 0, y => ch 0 (v 0 y) | b + 1, y => ch 1 (v 1 (F.pt (wb b) 0 y))
theorem v1E (c V y) : v 1 (E c V y) = add (v 1 V) (en c y) := by
  cases c with
  | zero => exact v10 V y
  | succ b => exact v11 V (Zr.pt y Zr.wb).sm
theorem sE (c V y) : (s 0 (E c V y)).1 = max (s 0 V).1 (v 0 y) := by
  cases c with
  | zero => exact s00 V y
  | succ b => rw [E, s01, s00, s_wb, max_eq_right (nil_le _)]
theorem en_lt (c y) : en c y < ch 1 (v 1 (wb c)) := by
  cases c with
  | zero => exact c01
  | succ b => exact ck (Zr.pt y Zr.wb).lt
theorem en_mono {c y y'} (h : v 0 y < v 0 y') : en c y < en c y' := by
  cases c with
  | zero => exact ck h
  | succ b => refine ck ?_; rw [v10, v10]; exact add_mono_right (ck h)

/-! ## Bounds for the translations -/
theorem bs_v (j) : v 1 (bs μ (j + 2)) = add (v 1 (if μ (j + 1) = true then F.nil else bs μ (j + 1))) (ch 1 (v 1 (wb (cc μ (j + 1))))) := v11 _ Zr.wb.sm
theorem bs_lt : ∀ j {a}, cc μ j < a → v 1 (bs μ (j + 1)) < add nil (ch 1 (v 1 (wb a)))
  | 0, a, _ => lt_add _ _
  | j + 1, a, h => by
    rw [bs_v]
    refine add_below ?_ (ck (wv_lt h))
    split_ifs
    · exact lt_add _ _
    · exact bs_lt j ((cc_mono (Nat.le_succ j)).trans_lt h)
theorem bs_s : ∀ j, (s 0 (bs μ j)).1 = nil
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    rw [bs, s01, s_wb]
    split_ifs
    · exact max_self _
    · rw [bs_s (j + 1)]; exact max_self _
/-- An entry of `tp`. -/
theorem tp_v (k S l X) : ∃ e, v 1 (tp μ k (F.pt S (l + 1) X)) = add (v 1 (tp μ k S)) e ∧ e < ch 1 (v 1 (wb (cc μ (min (l + 1) k)))) := by
  rw [tp1]; split_ifs with h
  · refine ⟨_, v11 _ (zr_n _ X).sm, ck ?_⟩
    have := (zr_n (μ := μ) (cc μ (min (l + 1) k) - 1) X).lt
    rwa [Nat.sub_add_cancel h.1] at this
  · exact ⟨_, v1E _ _ _, en_lt _ _⟩
/-- **Contents of a point of kind j + 1 lie below the beginning for the next kind.** -/
theorem tb (j) : ∀ X, v 1 (tp μ (j + 1) X) < v 1 (bs μ (j + 2))
  | F.nil => by
    change v 1 (bs μ (j + 1)) < _
    rw [bs_v]
    split_ifs with h
    · exact bs_lt j (by rw [cc, if_pos h]; omega)
    · exact lt_add _ _
  | F.pt S 0 X => by
    have := tb j S
    rw [bs_v] at this ⊢
    rw [tp0, v10]; exact add_below this c01
  | F.pt S (l + 1) X => by
    have := tb j S
    obtain ⟨e, h1, h2⟩ := tp_v (μ := μ) (j + 1) S l X
    rw [bs_v] at this ⊢
    rw [h1]
    refine add_below this (h2.trans_le ?_)
    rcases (wv_le (cc_mono (μ := μ) (min_le_right (l + 1) (j + 1)))).lt_or_eq with q | q
    · exact (ck q).le
    · rw [q]
theorem bs_mono {i j} (h : i ≤ j) : v 1 (bs μ (i + 1)) ≤ v 1 (bs μ (j + 1)) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (tb _ F.nil).le
theorem tp_pre (k S l X) : ∃ i y, tp μ k (F.pt S l X) = F.pt (tp μ k S) i y := by
  cases l with
  | zero => exact ⟨_, _, rfl⟩
  | succ l =>
    rw [tp1]; split_ifs
    · exact ⟨_, _, rfl⟩
    · cases cc μ (min (l + 1) k) with
      | zero => exact ⟨_, _, rfl⟩
      | succ b => exact ⟨_, _, rfl⟩
theorem tp_ge (k) : ∀ S, v 1 (bs μ k) ≤ v 1 (tp μ k S)
  | F.nil => le_rfl
  | F.pt S l X => by obtain ⟨i, y, h⟩ := tp_pre (μ := μ) k S l X; rw [h]; exact (tp_ge k S).trans (v_pre 1 _ _ _).le
theorem c_of_flag {k S l X} (h : flag μ k (F.pt S (l + 1) X) = false) : flag μ k S = false ∧ cc μ (min (l + 1) k) = 0 := by
  rw [flag1, Bool.or_eq_false_iff] at h
  exact ⟨h.1, by simpa using h.2⟩
theorem tp_fl {k S l X} (h : cc μ (min (l + 1) k) = 0) : tp μ k (F.pt S (l + 1) X) = F.pt (tp μ k S) 0 (o μ (F.pt S (l + 1) X)) := by
  rw [tp_cl (by omega), h]; rfl
theorem n_tp {k b} : ∀ {X}, flag μ k X = false → (s 0 (n μ b X)).1 ≤ (s 0 (tp μ k X)).1
  | F.nil, _ => (s_wb b).le.trans (nil_le _)
  | F.pt S 0 X, h => by rw [n0, tp0, s00, s00]; exact max_le_max_right _ (n_tp (X := S) h)
  | F.pt S (l + 1) X, h => by
    rw [n1, tp_fl (c_of_flag h).2, s00, s00, s_wb]; exact max_le_max_right _ (nil_le _)
/-- **What is seen in the contents is at most the value of the row on the ground.** -/
theorem cf : ∀ S k, (s 0 (tp μ k S)).1 ≤ v 0 (o μ S)
  | F.nil, k => (bs_s k).le
  | F.pt S 0 X, k => by
    rw [tp0, s00, o0]
    exact max_le ((cf S k).trans (v_pre 0 _ _ _).le) ((seen0 _ _).trans (sv 0 _))
  | F.pt S (l + 1) X, k => by
    have h1 : (s 0 (tp μ k S)).1 ≤ v 0 (o μ (F.pt S (l + 1) X)) := (cf S k).trans (v_pre 0 _ _ _).le
    rw [tp1]; split_ifs with h
    · rw [s01]
      refine max_le h1 ((n_tp h.2.2.2).trans (le_trans ?_ (sv 0 _)))
      rw [o1, s01]; exact le_max_right _ _
    · rw [sE]; exact max_le h1 le_rfl
theorem tp_n {k b} : ∀ {X}, flag μ k X = false → (s 0 (tp μ k X)).1 ≤ (s 0 (n μ b X)).1
  | F.nil, _ => (bs_s k).le.trans (nil_le _)
  | F.pt S 0 X, h => by rw [n0, tp0, s00, s00]; exact max_le_max_right _ (tp_n (X := S) h)
  | F.pt S (l + 1) X, h => by
    rw [n1, tp_fl (c_of_flag h).2, s00, s00]
    exact max_le (((cf S k).trans (v_pre 0 _ _ _).le).trans (le_max_right _ _)) (le_max_right _ _)
theorem tp_flat {k z} : ∀ {X}, flag μ k X = false → v 1 (tp μ k X) < add (v 1 (bs μ k)) (ch 1 z)
  | F.nil, _ => lt_add _ _
  | F.pt S 0 X, h => by rw [tp0, v10]; exact add_below (tp_flat (X := S) h) c01
  | F.pt S (l + 1) X, h => by rw [tp_fl (c_of_flag h).2, v10]; exact add_below (tp_flat (c_of_flag h).1) c01
/-- **A row lies on the ground below each collapse that is above it as contents.** -/
theorem os {k V r m} : ∀ {S}, v 1 (tp μ (k + 1) S) < r → (s 0 (tp μ (k + 1) S)).1 < put V (ch 1 r) m → v 0 (o μ S) < put V (ch 1 r) m
  | F.nil, _, _ => (nil_le _).trans_lt (lt_put _ _ _)
  | F.pt S 0 X, h, h' => by
    rw [tp0] at h h'
    rw [s00] at h'
    rw [o0, v00]
    exact put_ub (os ((v_pre 1 _ _ _).trans h) (max_lt_iff.1 h').1) c01 (max_lt_iff.1 h').2
  | F.pt S (l + 1) X, h, h' => by
    by_cases q : 0 < cc μ (min (l + 1) (k + 1)) ∧ μ (l + 1) = true ∧ l + 1 ≤ k + 1 ∧ flag μ (l + 1) X = false
    · rw [tp_op q] at h h'
      rw [s01] at h'
      rw [v11 _ (zr_n _ X).sm] at h
      rw [o1, v01]
      refine put_ub (os ((lt_add _ _).trans h) (max_lt_iff.1 h').1) (ck ?_) ((tp_n q.2.2.2).trans_lt (max_lt_iff.1 h').2)
      refine (tp_flat (z := v 1 (n μ (cc μ (min (l + 1) (k + 1)) - 1) X)) q.2.2.2).trans_le (le_trans ?_ h.le)
      exact add_mono_left ((bs_mono (by omega)).trans (tp_ge _ S)) _
    · rw [tp_cl q, sE] at h'
      exact (max_lt_iff.1 h').2

/-! ## The iteration -/
def E0 : ℕ → F → F | 0, V => V | b + 1, V => F.pt V 1 (wb b)
theorem gs (O V : F) (c) : ∃ g : ℕ → F, Lm 0 (v 0 (F.pt O 1 (F.pt V 1 (wb c)))) (fun i => v 0 (g i)) ∧ g 0 = F.pt O 1 (E0 c V) ∧
    ∀ i, g (i + 1) = F.pt O 1 (E c V (g i)) := by
  cases c with
  | zero => exact ⟨_, go_i (i := 0) (A := [(O, 1)]) V (by simp), rfl, fun _ => rfl⟩
  | succ b => exact ⟨_, go_i (i := 0) (A := [(V, 1), (O, 1)]) (wb b) (by simp), rfl, fun _ => rfl⟩
/-- **Cofinality**: the iteration may stand behind a greater beginning V', if its values are greater than all that is seen there. -/
theorem col {O V V' : F} {c} {x y : ℕ → F} (hV : v 1 V ≤ v 1 V') (hs : (s 0 V).1 ≤ (s 0 V').1) (hx : ∀ i, x (i + 1) = F.pt O 1 (E c V' (y i)))
    (hxy : ∀ i, v 0 (x i) ≤ v 0 (y i)) (hc : ∀ i, (s 0 V').1 < v 0 (y i)) :
    ∀ g, N 0 g → g < v 0 (F.pt O 1 (F.pt V 1 (wb c))) → ∀ᶠ i in atTop, g < v 0 (x i) := by
  obtain ⟨g, L, g0, gs⟩ := gs O V c
  have all : ∀ k, ∀ᶠ i in atTop, v 0 (g k) < v 0 (x i) := by
    intro k
    induction k with
    | zero =>
      refine ev_shift (.of_forall fun i => ?_)
      rw [g0, hx, v01, v01]
      refine put_dn (ck ?_) ?_
      · rw [v1E]
        cases c with
        | zero => exact hV.trans_lt (lt_add _ _)
        | succ b =>
          rw [E0, v11 _ Zr.wb.sm]
          exact (add_mono_left hV _).trans_lt (add_mono_right (ck (v_pre 1 _ _ _)))
      · have : (s 0 (E0 c V)).1 ≤ (s 0 V').1 := by
          cases c with
          | zero => exact hs
          | succ b => rw [E0, s01, s_wb]; exact max_le hs (nil_le _)
        have l : (s 0 (E0 c V)).1 < (s 0 (E c V' (y i))).1 := by rw [sE]; exact lt_max_of_lt_right (this.trans_lt (hc i))
        exact ⟨l.le, fun _ => .inl l⟩
    | succ k ih =>
      refine ev_shift (ih.mono fun i h => ?_)
      have h := h.trans_le (hxy i)
      rw [gs, hx, v01, v01]
      refine put_dn (ck ?_) ?_
      · rw [v1E, v1E]; exact (add_mono_left hV _).trans_lt (add_mono_right (en_mono h))
      · have l : (s 0 (E c V (g k))).1 < (s 0 (E c V' (y i))).1 := by
          rw [sE, sE]; exact lt_max_of_lt_right (max_lt (hs.trans_lt (hc i)) h)
        exact ⟨l.le, fun _ => .inl l⟩
  intro t ht l
  obtain ⟨k, h⟩ := (L.co t ht l).exists
  exact (all k).mono fun i q => h.trans q

/-! ## What the calls of a row do to the translations -/
/-- The values rise, as contents of a point of kind 1. -/
def P1 (X : F) (X' : ℕ → F) : Prop := Lm 1 (v 1 X) (fun i => v 1 (X' i)) ∧ M 0 (s 0 X) fun i => s 0 (X' i)
theorem pp {X X'} (h : RL X X') : P1 X X' := ⟨h.l 1, h.m 0⟩
theorem P1.cong {X Y Z} (h : P1 X Y) (e : ∀ i, Z i = Y i) : P1 X Z := by rwa [show Z = Y from funext e]
theorem lcong {j t} {a b : ℕ → TT} (h : Lm j t a) (e : ∀ i, b i = a i) : Lm j t b := by rwa [show b = a from funext e]
theorem shl {j t} {a : ℕ → TT} (h : Lm j t a) (q : ℕ) : Lm j t fun i => a (i + q) :=
  ⟨fun i => h.lt _, fun g hg l => (tendsto_add_atTop_nat q).eventually (h.co g hg l)⟩
theorem w1 {x} {x' : ℕ → F} (h : P1 x x') (P) : RL (F.pt P 1 x) fun i => F.pt P 1 (x' i) :=
  wrap h.1 (fun j q => by obtain rfl : j = 0 := by omega
                          exact h.2) P
theorem wE {x} {x' : ℕ → F} (h : Lm 0 (v 0 x) fun i => v 0 (x' i)) (c V) : RL (E c V x) fun i => E c V (x' i) := by
  cases c with
  | zero => exact w0 h V
  | succ b => exact w1 (pp (w0 h (wb b))) V
variable (μ) in
/-- The calls `X' i` of a row `X`, contents of a point of kind `k`: the values of the translations rise. -/
structure IR (k : ℕ) (X : F) (X' : ℕ → F) : Prop where
  o : Lm 0 (v 0 (o μ X)) fun i => v 0 (o μ (X' i))
  n : ∀ b, P1 (n μ b X) fun i => n μ b (X' i)
  tp : P1 (tp μ k X) fun i => tp μ k (X' i)
  fl : ∀ i, flag μ k (X' i) = flag μ k X
theorem wrapZ {X} {X' : ℕ → F} (h : Lm 0 (v 0 (o μ X)) fun i => v 0 (o μ (X' i))) (P k) : IR μ k (F.pt P 0 X) fun i => F.pt P 0 (X' i) :=
  ⟨(w0 h (o μ P)).l 0, fun b => pp (w0 h (n μ b P)), pp (w0 h (tp μ k P)), fun _ => rfl⟩
theorem wrapJ {l X} {X' : ℕ → F} (h : IR μ (l + 1) X X') (P k) : IR μ k (F.pt P (l + 1) X) fun i => F.pt P (l + 1) (X' i) := by
  have c : RL (o μ (F.pt P (l + 1) X)) fun i => o μ (F.pt P (l + 1) (X' i)) := w1 h.tp (o μ P)
  refine ⟨c.l 0, fun b => pp (w0 (c.l 0) (wb b)), ?_, fun _ => rfl⟩
  by_cases q : 0 < cc μ (min (l + 1) k) ∧ μ (l + 1) = true ∧ l + 1 ≤ k ∧ flag μ (l + 1) X = false
  · rw [tp_op q]
    exact (pp (w1 (h.n _) (tp μ k P))).cong fun i => tp_op (by rw [h.fl]; exact q)
  · rw [tp_cl q]
    exact (pp (wE (c.l 0) _ (tp μ k P))).cong fun i => tp_cl (by rw [h.fl]; exact q)
theorem climbs : ∀ {B : Ctx} {X} {X' : ℕ → F}, (∀ k, IR μ k X X') → ∀ k, IR μ k (plug B X) fun i => plug B (X' i)
  | [], _, _, h => h
  | (P, 0) :: B, _, _, h => climbs (B := B) fun k => wrapZ (h 0).o P k
  | (P, l + 1) :: B, _, _, h => climbs (B := B) fun k => wrapJ (h (l + 1)) P k

/-! ## A leaf of kind 0 -/
def rE (c : ℕ) (V : F) (y : ℕ → F) : ℕ → F | 0 => E c V (y 0) | i + 1 => E c (rE c V y i) (y (i + 1))
theorem rE_e {c V y} (h : ∀ i, v 0 (y i) < v 0 (y (i + 1))) : ∀ i, Eqv (rE c V y i) (E c V (y i))
  | 0 => fun _ => ⟨rfl, rfl⟩
  | i + 1 => by
    have ih := rE_e (c := c) (V := V) h i
    cases c with
    | zero => exact (eqv_pt (Nat.zero_le _) ih).trans (mg (Nat.zero_le _) (h i) (dn0 (h i)) V)
    | succ b =>
      have q := bl0 (h i) (wb b)
      exact (eqv_pt le_rfl ih).trans (mg le_rfl (q 1 (Nat.zero_le _)).1 (dn1 q) V)
theorem zero (P j S k) : IR μ k (F.pt P j (F.pt S 0 F.nil)) (rep P j S) := by
  cases j with
  | zero =>
    have a : ∀ i, o μ (rep P 0 S i) = rep (o μ P) 0 (o μ S) i := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [rep, o0, ih]; rfl
    have b : ∀ b i, n μ b (rep P 0 S i) = rep (n μ b P) 0 (o μ S) i := fun b i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [rep, n0, ih]; rfl
    have c : ∀ i, tp μ k (rep P 0 S i) = rep (tp μ k P) 0 (o μ S) i := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [rep, tp0, ih]; rfl
    refine ⟨lcong ((copies (o μ P) 0 (o μ S)).l 0) fun i => by rw [a], fun q => (pp (copies (n μ q P) 0 (o μ S))).cong (b q),
      (pp (copies (tp μ k P) 0 (o μ S))).cong c, fun i => ?_⟩
    induction i with
    | zero => rfl
    | succ i ih => exact ih
  | succ l =>
    have a : ∀ i, o μ (rep P (l + 1) S i) = rep (o μ P) 1 (tp μ (l + 1) S) i := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [rep, o1, ih]; rfl
    have c0 : Lm 0 (v 0 (o μ (F.pt P (l + 1) (F.pt S 0 F.nil)))) fun i => v 0 (o μ (rep P (l + 1) S i)) :=
      lcong ((copies (o μ P) 1 (tp μ (l + 1) S)).l 0) fun i => by rw [a]
    refine ⟨c0, fun b => (pp (w0 c0 (wb b))).cong fun i => by cases i <;> rfl, ?_, fun i => ?_⟩
    · by_cases q : 0 < cc μ (min (l + 1) k) ∧ μ (l + 1) = true ∧ l + 1 ≤ k ∧ flag μ (l + 1) S = false
      · rw [tp_op (X := F.pt S 0 F.nil) q]
        refine (pp (copies (tp μ k P) 1 (n μ (cc μ (min (l + 1) k) - 1) S))).cong fun i => ?_
        induction i with
        | zero => exact tp_op q
        | succ i ih => rw [rep, tp_op q, ih]; rfl
      · rw [tp_cl (X := F.pt S 0 F.nil) q]
        have e : ∀ i, tp μ k (rep P (l + 1) S i) = rE (cc μ (min (l + 1) k)) (tp μ k P) (fun i => o μ (rep P (l + 1) S i)) i := fun i => by
          induction i with
          | zero => exact tp_cl q
          | succ i ih => rw [rep, tp_cl q, ih]; rfl
        refine (pp (RL.eqv (wE c0 _ (tp μ k P)) (fun _ => ⟨rfl, rfl⟩) (rE_e fun i => ?_))).cong e
        exact v_pre 0 _ _ _
    · induction i with
      | zero => rfl
      | succ i ih => rw [rep, flag1, ih, flag1, Bool.or_assoc, Bool.or_self]

/-! ## A leaf that passes no point -/
theorem stay_up (S j) : ∀ i, v 0 (o μ (it S j [] i)) < v 0 (o μ (F.pt S (j + 1) F.nil))
  | 0 => v_pre 0 _ _ _
  | i + 1 => by
    cases j with
    | zero =>
      have e : ∀ i, o μ (it S 0 [] i) = it (o μ S) 0 [] i := fun i => by
        induction i with
        | zero => rfl
        | succ i ih => rw [it, plug, o0, ih]; rfl
      rw [e]; exact (go_i (i := 0) (A := []) (o μ S) (by simp)).lt _
    | succ j =>
      rw [it, plug, o1, o1, v01, v01]
      exact put_ub (lt_put _ _ _) (ck (tb j _)) ((cf _ _).trans_lt (v01 (o μ S) (bs μ (j + 2)) ▸ stay_up S (j + 1) i))
theorem tp_self {k j S Z} (Z0) (hZ : Z = F.pt S (j + 1) Z0) :
    tp μ k (F.pt S (j + 1) Z) = E (cc μ (min (j + 1) k)) (tp μ k S) (o μ (F.pt S (j + 1) Z)) := by
  refine tp_cl fun ⟨h1, _, h3, h4⟩ => ?_
  have := (c_of_flag (hZ ▸ h4)).2
  rw [min_eq_left h3] at h1; rw [min_self] at this; omega
theorem stay (S j) : Lm 0 (v 0 (o μ (F.pt S (j + 1) F.nil))) fun i => v 0 (o μ (it S j [] i)) := by
  refine ⟨stay_up S j, ?_⟩
  cases j with
  | zero =>
    have e : ∀ i, o μ (it S 0 [] i) = it (o μ S) 0 [] i := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [it, plug, o0, ih]; rfl
    simp only [e]; exact (go_i (i := 0) (A := []) (o μ S) (by simp)).co
  | succ j =>
    intro g hg l
    have key := col (O := o μ S) (V := if μ (j + 1) = true then F.nil else bs μ (j + 1)) (V' := tp μ (j + 1) S) (c := cc μ (j + 1))
      (x := fun i => o μ (it S (j + 1) [] (i + 2))) (y := fun i => o μ (it S (j + 1) [] (i + 2))) ?_ ?_ (fun i => ?_) (fun _ => le_rfl) (fun i => ?_) g hg l
    · exact ev_shift (ev_shift key)
    · split_ifs
      · exact nil_le _
      · exact tp_ge _ S
    · refine le_trans (le_of_eq ?_) (nil_le _)
      split_ifs
      exacts [rfl, bs_s _]
    · change o μ (F.pt S (j + 1) (F.pt S (j + 1) (it S (j + 1) [] (i + 1)))) = _
      have h := tp_self (μ := μ) (k := j + 1) (j := j) (S := S) (Z := it S (j + 1) [] (i + 1)) (it S (j + 1) [] i) rfl
      rw [min_self] at h
      rw [o1]; exact congrArg (F.pt (o μ S) 1) h
    · change _ < v 0 (o μ (F.pt S (j + 1) (F.pt S (j + 1) (it S (j + 1) [] i))))
      obtain ⟨a, y, h⟩ := tp_pre (μ := μ) (j + 1) S (j + 1) (it S (j + 1) [] i)
      rw [o1, h]
      refine lt_of_le_of_lt ?_ (bl_wrap (bl_pre (tp μ (j + 1) S) a y) (Nat.zero_le 1) (o μ S) 0 le_rfl).1
      exact (le_max_right _ _).trans ((s01 (o μ S) (tp μ (j + 1) S)).ge.trans (sv 0 _))
theorem cfn (b) : ∀ S, (s 0 (n μ b S)).1 ≤ v 0 (o μ S)
  | F.nil => (s_wb b).le
  | F.pt S 0 X => by
    rw [n0, s00, o0]
    exact max_le ((cfn b S).trans (v_pre 0 _ _ _).le) ((seen0 _ _).trans (sv 0 _))
  | F.pt S (l + 1) X => by rw [n1, s00, s_wb]; exact max_le (nil_le _) le_rfl
/-- Closed numbers rise, whatever points of kind 0 stand before them. -/
theorem nz {b S x} {x' : ℕ → F} (h : Lm 0 (v 0 x) fun i => v 0 (x' i)) (hs : v 0 (o μ S) < v 0 x) :
    RL (F.pt (wb b) 0 x) fun i => F.pt (n μ b S) 0 (x' i) :=
  RL.eqv (w0 h (n μ b S)) ((zr_n b S).abs ((cfn b S).trans_lt hs)) fun _ _ => ⟨rfl, rfl⟩
theorem cc_loc {j k} (h : ¬ (μ (j + 1) = true ∧ j + 1 ≤ k)) : cc μ (min (j + 1) k) = cc μ (min j k) := by
  rcases Nat.lt_or_ge j k with q | q
  · rw [min_eq_left (by omega), min_eq_left q.le, cc, if_neg fun r => h ⟨r, q⟩]; rfl
  · rw [min_eq_right (by omega), min_eq_right q]
/-- A leaf that stops at its own point, of kind k. -/
theorem local_leaf {S j k} (h : ¬ (μ (j + 1) = true ∧ j + 1 ≤ k)) : IR μ k (F.pt S (j + 1) F.nil) fun i => it S j [] (i + 2) := by
  have L := stay (μ := μ) S j
  have T : tp μ k (F.pt S (j + 1) F.nil) = E (cc μ (min j k)) (tp μ k S) (o μ (F.pt S (j + 1) F.nil)) := by
    rw [tp_cl fun q => h ⟨q.2.1, q.2.2.1⟩, cc_loc h]
  cases j with
  | zero =>
    have z : cc μ (min 0 k) = 0 := by rw [Nat.zero_min]; rfl
    refine ⟨shl L 2, fun b => pp (nz (shl L 1) (v_pre 0 _ _ _)), ?_, fun i => ?_⟩
    · rw [T, z]; exact pp (w0 (shl L 1) (tp μ k S))
    · rw [flag1, cc_loc h, z]; simp; rfl
  | succ j =>
    refine ⟨shl L 2, fun b => pp (w0 (shl L 2) (wb b)), ?_, fun i => ?_⟩
    · rw [T]; exact (pp (wE (shl L 2) _ (tp μ k S))).cong fun i => tp_self (it S (j + 1) [] i) rfl
    · rw [flag1, cc_loc h]; rfl

/-! ## A leaf that passes one point -/
theorem pass {P S j l} (hj : j ≤ l) (hμ : μ (j + 1) = true) (k) :
    IR μ k (F.pt P (l + 1) (F.pt S (j + 1) F.nil)) fun i => F.pt P (l + 1) (it S j [(P, l + 1)] (i + 2)) := by
  set Z : ℕ → F := it S j [(P, l + 1)] with hZ
  set X : ℕ → F := fun i => F.pt P (l + 1) (Z i) with hX
  set U := tp μ (l + 1) S with hU
  set R := F.pt U 1 (wb (cc μ j)) with hR
  have c1 : cc μ (min (j + 1) (l + 1)) = cc μ j + 1 := by rw [min_eq_left (by omega), cc, if_pos hμ]
  have T : o μ (F.pt P (l + 1) (F.pt S (j + 1) F.nil)) = F.pt (o μ P) 1 R := by
    rw [o1, tp_op ⟨by omega, hμ, by omega, rfl⟩, c1]; rfl
  obtain ⟨y, hy0, hyj⟩ : ∃ y : ℕ → F, (j = 0 → ∀ i, y i = o μ (X i)) ∧ (j ≠ 0 → ∀ i, y i = o μ (Z (i + 1))) := by
    by_cases q : j = 0
    · exact ⟨fun i => o μ (X i), fun _ _ => rfl, fun h => absurd q h⟩
    · exact ⟨fun i => o μ (Z (i + 1)), fun h => absurd h q, fun _ _ => rfl⟩
  have ht : ∀ i, tp μ (l + 1) (Z (i + 1)) = E (cc μ j) U (y i) := fun i => by
    cases j with
    | zero => rw [hy0 rfl]; rfl
    | succ j =>
      rw [hyj (by omega)]
      have : ¬ (0 < cc μ (min (j + 1) (l + 1)) ∧ μ (j + 1) = true ∧ j + 1 ≤ l + 1 ∧ flag μ (j + 1) (X i) = false) := fun ⟨h1, _, _, h4⟩ => by
        have := (c_of_flag h4).2
        rw [min_comm] at this; omega
      have h := tp_cl this (S := S)
      rw [show min (j + 1) (l + 1) = j + 1 from min_eq_left (by omega)] at h
      exact h
  have hx : ∀ i, o μ (X (i + 1)) = F.pt (o μ P) 1 (E (cc μ j) U (y i)) := fun i => by rw [← ht]; rfl
  have b0 : v 0 (F.pt (o μ P) 1 U) < v 0 (F.pt (o μ P) 1 R) := (bl_wrap (bl_pre U 1 (wb (cc μ j))) (Nat.zero_le 1) (o μ P) 0 le_rfl).1
  have sU : (s 0 U).1 ≤ v 0 (F.pt (o μ P) 1 U) := (le_max_right _ _).trans ((s01 (o μ P) U).ge.trans (sv 0 _))
  have hS : v 0 (o μ S) < v 0 (F.pt (o μ P) 1 R) := by
    have := sU.trans_lt b0
    rw [v01] at this ⊢
    exact os (v_pre 1 _ _ _) this
  have hy : ∀ i, v 0 (o μ (X i)) < v 0 (F.pt (o μ P) 1 R) → v 0 (y i) < v 0 (F.pt (o μ P) 1 R) := fun i h => by
    cases j with
    | zero => rw [hy0 rfl]; exact h
    | succ j =>
      rw [hyj (by omega)]
      change v 0 (F.pt (o μ S) 1 (tp μ (j + 1) (X i))) < _
      have a := (cf (μ := μ) (X i) (j + 1)).trans_lt h
      rw [v01 (o μ P)] at a hS ⊢
      rw [v01]
      exact put_ub hS (ck (((tb j _).trans_le ((bs_mono (show j + 1 ≤ l by omega)).trans (tp_ge _ S))).trans (v_pre 1 _ _ _))) a
  have up : ∀ i, v 0 (o μ (X i)) < v 0 (F.pt (o μ P) 1 R) := fun i => by
    induction i with
    | zero => exact b0
    | succ i ih =>
      have a : (s 0 (E (cc μ j) U (y i))).1 < v 0 (F.pt (o μ P) 1 R) := by rw [sE]; exact max_lt (sU.trans_lt b0) (hy i ih)
      rw [hx]
      rw [v01 (o μ P) R] at a ⊢
      rw [v01]
      refine put_ub (lt_put _ _ _) (ck ?_) a
      rw [v1E, hR, v11 _ Zr.wb.sm]; exact add_mono_right (en_lt _ _)
  have hxy : ∀ i, v 0 (o μ (X i)) ≤ v 0 (y i) := fun i => by
    cases j with
    | zero => rw [hy0 rfl]
    | succ j =>
      rw [hyj (by omega)]
      change _ ≤ v 0 (F.pt (o μ S) 1 (tp μ (j + 1) (F.pt P (l + 1) (Z i))))
      refine le_trans ?_ (sv 0 _)
      rw [s01, tp_cl (fun q => absurd q.2.2.1 (by omega)), sE]
      exact (le_max_right _ _).trans (le_max_right _ _)
  have hc : ∀ i, (s 0 U).1 < v 0 (y (i + 1)) := fun i => by
    refine (sU.trans_lt ?_).trans_le (hxy (i + 1))
    obtain ⟨a, u, h⟩ := tp_pre (μ := μ) (l + 1) S j (X i)
    change _ < v 0 (F.pt (o μ P) 1 (tp μ (l + 1) (F.pt S j (X i))))
    rw [h]
    exact (bl_wrap (bl_pre U a u) (Nat.zero_le 1) (o μ P) 0 le_rfl).1
  have LX : Lm 0 (v 0 (F.pt (o μ P) 1 R)) fun i => v 0 (o μ (X i)) := ⟨up, fun g hg l =>
    ev_shift (col (V := U) (V' := U) (x := fun i => o μ (X (i + 1))) (y := fun i => y (i + 1)) le_rfl le_rfl (fun i => hx (i + 1)) (fun i => hxy (i + 1)) hc g hg l)⟩
  have LY : Lm 0 (v 0 (F.pt (o μ P) 1 R)) fun i => v 0 (y i) :=
    ⟨fun i => hy i (up i), fun g hg l => (LX.co g hg l).mono fun i h => h.trans_le (hxy i)⟩
  refine ⟨by rw [T]; exact shl LX 2, fun b => ?_, ?_, fun _ => rfl⟩
  · rw [n1, T]; exact pp (w0 (shl LX 2) (wb b))
  · rw [tp_cl (fun ⟨_, _, _, h⟩ => by have := (c_of_flag h).2; omega), T]
    have fe : ∀ i, flag μ (l + 1) (Z (i + 1)) = flag μ (l + 1) (Z 1) := fun i => by cases j <;> rfl
    by_cases q : 0 < cc μ (min (l + 1) k) ∧ μ (l + 1) = true ∧ l + 1 ≤ k ∧ flag μ (l + 1) (Z 1) = false
    · obtain ⟨b, hb⟩ : ∃ b, cc μ (min (l + 1) k) = b + 1 := ⟨_, (Nat.sub_add_cancel q.1).symm⟩
      have K : RL (F.pt (wb b) 0 (F.pt (o μ P) 1 R)) fun i => n μ b (Z (i + 2)) := by
        cases j with
        | zero => exact nz (shl LX 1) hS
        | succ j => simp only [hyj (Nat.succ_ne_zero j)] at LY; exact w0 (shl LY 1) (wb b)
      rw [hb]
      refine (pp (w1 (pp K) (tp μ k P))).cong fun i => ?_
      have := tp_op (S := P) (X := Z (i + 2)) (by rw [fe (i + 1)]; exact q)
      rwa [hb] at this
    · exact (pp (wE (shl LX 2) _ (tp μ k P))).cong fun i => tp_cl (by rw [fe (i + 1)]; exact q)

/-! ## The ranks -/
open RoadFootWords (Z z_plug z_swap Same Called)
theorem z_n : ∀ {w}, Z w → n μ 0 w = o μ w
  | F.nil, _ => rfl
  | F.pt S 0 X, h => by rw [n0, o0, z_n (w := S) h.2]
  | F.pt _ (_ + 1) _, h => absurd h.1 (by simp)
theorem z_o : ∀ {w}, Z w → Z (o μ w) | F.nil, _ => trivial | F.pt S 0 _, h => ⟨rfl, z_o (w := S) h.2⟩ | F.pt _ (_ + 1) _, h => absurd h.1 (by simp)
section ranks
variable {b : ℕ → ℕ∞}
local notation:50 a " ⟶* " c => ReflTransGen (Step (Bd b)) a c
theorem it_down (S i A) : ∀ k C, plug C (it S i A (k + 1)) ⟶* plug C (it S i A k)
  | 0, C => (erase' (RoadFootReachCount.ex_bd b) C S i _).tail (rem' (RoadFootReachCount.ex_bd b) C S i)
  | k + 1, C => by
    have := it_down S i A k (A ++ (S, i) :: C)
    rw [plug_app, plug_app] at this
    exact this
theorem z_step {w u : F} (h : Step (Bd b) w u) (hz : Z w) : Z u := by
  cases h with
  | top => exact hz.2
  | zero P j B S k => exact RoadFootRowOrder.z_step (.zero P j B S k) hz
  | go A B S i k h =>
    refine z_swap (fun e => ?_) hz
    rw [e] at hz; exact absurd hz.1 (by simp)
variable (hb : ∀ i, b (i + 1) = if μ (i + 1) = true then 1 else 0)
include hb
/-- For each call `u` of `w` there are calls `w' i` of `w` with values below that of `o w`, passing all below it, and `u` comes from one of them. -/
theorem calls {w u : F} (h : Step (Bd b) w u) (hz : Z w) : ∃ w' : ℕ → F, (∀ i, Step (Bd b) w (w' i)) ∧ (∀ i, key (o μ (w' i)) < key (o μ w)) ∧
    (∀ g, N 1 g → g < key (o μ w) → ∃ i, g ≤ key (o μ (w' i))) ∧ ∃ i, w' i ⟶* u := by
  have fin : ∀ w' : ℕ → F, (∀ i, Step (Bd b) w (w' i)) → IR μ 0 w w' → (∃ i, w' i ⟶* u) → ∃ w' : ℕ → F, (∀ i, Step (Bd b) w (w' i)) ∧
      (∀ i, key (o μ (w' i)) < key (o μ w)) ∧ (∀ g, N 1 g → g < key (o μ w) → ∃ i, g ≤ key (o μ (w' i))) ∧ ∃ i, w' i ⟶* u := fun w' h1 h2 h3 => by
    have L := (h2.n 0).1
    simp only [z_n hz, fun i => z_n (μ := μ) (z_step (h1 i) hz)] at L
    exact ⟨w', h1, L.lt, fun g hg l => (L.co g hg l).exists.imp fun _ h => h.le, h3⟩
  cases h with
  | top =>
    refine ⟨fun _ => u, fun _ => .top u, fun _ => ?_, fun g _ l => ⟨0, ?_⟩, 0, .refl⟩
    · rw [o0, key, key, show o μ F.nil = F.nil from rfl, v_leaf]; exact lt_add _ _
    · rw [o0, key, show o μ F.nil = F.nil from rfl, v_leaf] at l; exact le_of_lt_succ l
  | zero P j B S k => exact fin (fun i => plug B (rep P j S i)) (fun i => .zero P j B S i) (climbs (B := B) (fun k => zero P j S k) 0) ⟨k, .refl⟩
  | go A B S i k h =>
    refine fin (fun q => plug (A ++ B) (it S i A (q + 2))) (fun q => .go A B S i _ h) ?_
      ⟨k, (it_down S i A (k + 1) _).trans (it_down S i A k _)⟩
    obtain ⟨a1, a2, a3⟩ := h
    rw [hb] at a2 a3
    match A, a1, a2, a3 with
    | [], _, _, a3 =>
      match B, a3, hz with
      | [], _, hz => exact absurd hz.1 (by simp)
      | (P, 0) :: B, _, _ => exact climbs (B := B) (fun k => wrapZ (shl (stay S i) 2) P k) 0
      | (P, l + 1) :: B, a3, _ =>
        refine climbs (B := B) (fun k => wrapJ (local_leaf fun q => ?_) P k) 0
        have := a3 _ _ rfl q.2
        rw [if_pos q.1] at this; exact absurd this (by simp)
    | [(P, 0)], a1, _, _ => exact absurd (a1 (P, 0) (by simp)) (by simp)
    | [(P, l + 1)], a1, a2, _ =>
      have q : μ (i + 1) = true := by
        by_contra c
        rw [if_neg c] at a2; exact absurd a2 (by simp)
      exact climbs (B := B) (fun k => pass (Nat.le_of_succ_le_succ (a1 (P, l + 1) (by simp))) q k) 0
    | _ :: _ :: A, _, a2, _ =>
      exfalso
      have : ((A.length + 1 + 1 : ℕ) : ℕ∞) ≤ 1 := a2.trans (by split_ifs <;> simp)
      have : A.length + 1 + 1 ≤ 1 := by exact_mod_cast this
      omega
/-- **Limits 0 and 1 on all kinds: the rank of a word with the limits is the rank of its translation without limits.** `μ i`: the kind `i` has the limit 1. -/
theorem rank_o {w} (hz : Z w) : (ends_bd b w).rank = (ends (o μ w)).rank := by
  have down : ∀ {x y}, (x ⟶* y) → (ends_bd b y).rank ≤ (ends_bd b x).rank := fun h => by
    induction h with
    | refl => exact le_rfl
    | tail _ s ih => exact (Acc.rank_lt_of_rel (ends_bd b _) s).le.trans ih
  induction ends_bd b w with
  | intro w _ ih =>
    have ih := fun v (s : Step (Bd b) w v) => ih v s (z_step s hz)
    have lt : ∀ v, Step (Bd b) w v → key (o μ v) < key (o μ w) → (ends (o μ v)).rank < (ends (o μ w)).rank := fun v s l =>
      lt_of_le_of_ne ((rank_le_iff (z_o (z_step s hz)) (z_o hz)).2 l.le) fun e => l.ne ((rank_eq_iff (z_o (z_step s hz)) (z_o hz)).1 e)
    apply le_antisymm
    · rw [Acc.rank_eq]
      refine Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt ?_
      obtain ⟨w', h1, h2, _, i, h3⟩ := calls hb s hz
      exact (down h3).trans_lt ((ih _ (h1 i)).trans_lt (lt _ (h1 i) (h2 i)))
    · rw [Acc.rank_eq (ends (o μ w))]
      refine Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt ?_
      have ne : w ≠ F.nil := by
        rintro rfl
        exact not_lt_nil _ (main s (z_o hz)).1
      obtain ⟨u, su⟩ : ∃ u, Step (Bd b) w u := by
        obtain rfl | ⟨C, S, i, rfl⟩ := RoadFootWords.last w
        · exact absurd rfl ne
        · exact ⟨_, rem' (RoadFootReachCount.ex_bd b) C S i⟩
      obtain ⟨w', h1, _, h3, _⟩ := calls hb su hz
      obtain ⟨i, l⟩ := h3 _ ((good v).n 1) (main s (z_o hz)).1
      refine ((rank_le_iff (RoadFootRowOrder.z_step s (z_o hz)) (z_o (z_step (h1 i) hz))).2 l).trans_lt ?_
      rw [← ih _ (h1 i)]
      exact Acc.rank_lt_of_rel (ends_bd b w) (h1 i)
end ranks

/-! ## Words as lists of numbers -/
open RoadFootWords (NI hi wd bound)
theorem hi_0 : ∀ X, hi 0 X | F.nil => trivial | F.pt _ l _ => Nat.zero_le l
theorem wb_ni : ∀ b, NI (wb b) ∧ hi 1 (wb b) | 0 => ⟨trivial, trivial⟩ | b + 1 => ⟨⟨(wb_ni b).1, (wb_ni b).2, trivial⟩, le_refl 1⟩
theorem bs_ni : ∀ k, NI (bs μ k) ∧ hi 1 (bs μ k)
  | 0 => ⟨trivial, trivial⟩
  | 1 => ⟨trivial, trivial⟩
  | k + 2 => by
    refine ⟨?_, le_refl 1⟩
    rw [bs]; split_ifs
    exacts [⟨trivial, trivial, (wb_ni _).1⟩, ⟨(bs_ni (k + 1)).1, (bs_ni (k + 1)).2, (wb_ni _).1⟩]
theorem hi_o {l} : ∀ {X}, hi (l + 1) X → hi 1 (o μ X)
  | F.nil, _ => trivial
  | F.pt _ 0 _, h => absurd (show l + 1 ≤ 0 from h) (by omega)
  | F.pt _ (_ + 1) _, _ => le_refl 1
theorem hi_tp {l k} (q : 0 < cc μ (min (l + 1) k)) : ∀ {X}, hi (l + 1) X → hi 1 (tp μ k X)
  | F.nil, _ => (bs_ni k).2
  | F.pt _ 0 _, h => absurd (show l + 1 ≤ 0 from h) (by omega)
  | F.pt S (i + 1) X, h => by
    have h : l + 1 ≤ i + 1 := h
    have q := q.trans_le (cc_mono (μ := μ) (min_le_min_right k h))
    rw [tp1]; split_ifs
    · exact le_refl 1
    · obtain ⟨b, e⟩ : ∃ b, cc μ (min (i + 1) k) = b + 1 := ⟨_, (Nat.sub_add_cancel q).symm⟩
      rw [e]; exact le_refl 1
/-- The translation of a forest that comes from a word comes from a word. -/
theorem ni : ∀ {X}, NI X → NI (o μ X) ∧ (∀ b, NI (n μ b X)) ∧ ∀ k, NI (tp μ k X)
  | F.nil, _ => ⟨trivial, fun b => (wb_ni b).1, fun k => (bs_ni k).1⟩
  | F.pt S 0 X, h => by
    obtain ⟨a1, a2, a3⟩ := ni (X := S) h.1
    obtain ⟨b1, _⟩ := ni (X := X) h.2.2
    exact ⟨⟨a1, hi_0 _, b1⟩, fun b => ⟨a2 b, hi_0 _, b1⟩, fun k => ⟨a3 k, hi_0 _, b1⟩⟩
  | F.pt S (l + 1) X, h => by
    obtain ⟨a1, _, a3⟩ := ni (X := S) h.1
    obtain ⟨_, b2, b3⟩ := ni (X := X) h.2.2
    have c : NI (o μ (F.pt S (l + 1) X)) := ⟨a1, hi_o h.2.1, b3 _⟩
    refine ⟨c, fun b => ⟨(wb_ni b).1, hi_0 _, c⟩, fun k => ?_⟩
    rw [tp1]; split_ifs with q
    · exact ⟨a3 k, hi_tp q.1 h.2.1, b2 _⟩
    · rcases Nat.eq_zero_or_pos (cc μ (min (l + 1) k)) with e | e
      · rw [e]; exact ⟨a3 k, hi_0 _, c⟩
      · obtain ⟨b, e'⟩ : ∃ b, cc μ (min (l + 1) k) = b + 1 := ⟨_, (Nat.sub_add_cancel e).symm⟩
        rw [e']; exact ⟨a3 k, hi_tp e h.2.1, (wb_ni b).1, hi_0 _, c⟩
/-- **The same for words**, `RoadFootWords.call` with limits 0 and 1 for the jumps ≥ 2 (jump i + 2 is kind i + 1). `X` is the forest of `w`; each word that begins
with 0 has one (`RoadFootRowOrder.ex_forest`). `wd 0 (o μ X)` is the translated word; its jumps are at most 2. -/
theorem word_rank_o {l : ℕ → Option ℕ} (hl : ∀ i, l (i + 2) = some (if μ (i + 1) = true then 1 else 0)) {w X} (h : Same w X) (a : Acc (Called l) w)
    (a' : Acc (Called fun _ => none) (wd 0 (o μ X))) : a.rank = a'.rank := by
  obtain ⟨rfl, hn, hz⟩ := id h
  have h' : Same (wd 0 (o μ X)) (o μ X) := ⟨rfl, (ni hn).1, z_o hz⟩
  have hb : ∀ i, bound l (i + 1) = if μ (i + 1) = true then 1 else 0 := fun i => by
    rw [bound, hl]; split_ifs <;> rfl
  rw [RoadFootRowOrder.word_rank h' a', ← rank_o hb hz]
  exact le_antisymm (RoadFootWords.to_forest h _).2 (RoadFootWords.to_word h a).2
/-- Limits (1, 1): 0 3 has the rank of 0 2 4 6 without limits; limits (1, 0): the same; limits (0, 1): 0 3 has the rank of 0 2 4; limits (0, 0): 0 2 4. -/
example : wd 0 (o (fun _ => true) (F.pt F.nil 0 (F.pt F.nil 2 F.nil))) = [0, 2, 4, 6] := by decide
example : wd 0 (o (fun i => i == 1) (F.pt F.nil 0 (F.pt F.nil 2 F.nil))) = [0, 2, 4, 6] := by decide
example : wd 0 (o (fun i => i == 2) (F.pt F.nil 0 (F.pt F.nil 2 F.nil))) = [0, 2, 4] := by decide
example : wd 0 (o (fun _ => false) (F.pt F.nil 0 (F.pt F.nil 2 F.nil))) = [0, 2, 4] := by decide
/-- Limits (1, 1): 0 4 has the rank of 0 2 4 6 6, in agreement with `RoadFootOnesSize.one_one`. -/
example : wd 0 (o (fun _ => true) (F.pt F.nil 0 (F.pt F.nil 3 F.nil))) = [0, 2, 4, 6, 6] := by decide
#print axioms rank_o
#print axioms word_rank_o

end LogicUnity.CrossRepo.RoadFootLimitSmall
