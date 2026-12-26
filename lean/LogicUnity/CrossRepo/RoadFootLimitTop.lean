import LogicUnity.CrossRepo.RoadFootLimitSmall

/-!
# K kinds without limit, then limits 0 and 1: a translation into words without limits

A general system, one row of letters, changed at the end only. The kinds 1, …, K have no limit; the kind K + i, i ≥ 1, has the limit 0 or 1 (`μ i`: the limit
is 1). `RoadFootLimitSmall` is the case K = 0.

The translations `o`, `n b`, `tp k` of a row are those of `RoadFootLimitSmall`, K levels higher: W = (K + 1)(∅), a finished number y is a point K(y), and
q(X) goes to q(o X) for each kind q ≤ K. The translated rows have kinds ≤ K + 1.

`rank_o`: **the rank of a word with the limits is the rank of its translation without limits**; `word_rank_o` for words as lists of numbers. Both halves.

What is new against K = 0. `sl`: on the levels below K the three translations of a row show the same. So the comparison is made on the levels K and K + 1, and
`lowr` carries it downwards. `comm`: a leaf without limit meets the same points in the translation, so its calls are calls of the system without limits.
-/

namespace LogicUnity.CrossRepo.RoadFootLimitTop
open RoadFootReachMono RoadFootReachEnds RoadFootRowAll Relation Filter
open RoadFootLimitOne (put_mg later_mg Eqv RL.eqv bl_pre s_pre v_pre)
open RoadFootLimitSmall (cc cc_mono put_ub ck lcong shl cc_loc)
open RoadFootReachCount (Kd)
open RoadFootRankNest (kd_plug)
open RoadFootRowOrder hiding Gp Gc Nd N0 Nc gp_cn nd_cn n0_nil nd_add gp_add nd_mem gp_mem n0_part sz_part gp_ev gp_cut nd_cut gp_prefix n0_cut n0_put
  D chd app dat Good GoodC good_chd good_app good_dat M CL RL cof_ev m_le m_later put_lim cl_rl cl_zero rl_cl climb rp_cof dat_leaf dat_succ copies J3 JC JR
  jr_app jr_chd jr_chain jr_base LR lr_chain lr_base climbing key main le_rank rank_le_iff rank_eq_iff word_le_iff
open RoadFootRowOrder.T
abbrev TT := RoadFootRowOrder.T

/-! ## The translation -/
section defs
variable (K : ℕ)
/-- `b` points W = (K + 1)(∅) beside each other. -/
def wb : ℕ → F | 0 => F.nil | b + 1 => F.pt (wb b) (K + 1) F.nil
variable (μ : ℕ → Bool)
/-- What the contents of a point of kind K + k begin with. -/
def bs : ℕ → F | 0 => F.nil | 1 => F.nil | j + 2 => F.pt (if μ (j + 1) = true then F.nil else bs (j + 1)) (K + 1) (wb K (cc μ (j + 1)))
/-- Is there a last leaf in the row whose reach passes a point of kind K + k and which has a limit 1 at most there? -/
def flag (k : ℕ) : F → Bool | F.nil => false | F.pt S q _ => flag k S || (decide (K < q) && decide (0 < cc μ (min (q - K) k)))
/-- `E c V y`: V and then Ω^c · ω^y. -/
def E : ℕ → F → F → F | 0, V, y => F.pt V K y | b + 1, V, y => F.pt V (K + 1) (F.pt (wb K b) K y)
/-- The translations `o`, `n b`, `tp k` of a row in one recursion. -/
def d : F → F × (ℕ → F) × (ℕ → F)
  | F.nil => (F.nil, wb K, bs K μ)
  | F.pt S q X => if q ≤ K then (F.pt (d S).1 q (d X).1, fun b => F.pt ((d S).2.1 b) q (d X).1, fun k => F.pt ((d S).2.2 k) q (d X).1) else
      (F.pt (d S).1 (K + 1) ((d X).2.2 (q - K)), fun b => F.pt (wb K b) K (F.pt (d S).1 (K + 1) ((d X).2.2 (q - K))), fun k =>
      if 0 < cc μ (min (q - K) k) ∧ μ (q - K) = true ∧ q - K ≤ k ∧ flag K μ (q - K) X = false
      then F.pt ((d S).2.2 k) (K + 1) ((d X).2.1 (cc μ (min (q - K) k) - 1))
      else E K (cc μ (min (q - K) k)) ((d S).2.2 k) (F.pt (d S).1 (K + 1) ((d X).2.2 (q - K))))
/-- As contents of a point of kind ≤ K. -/
def o (X : F) : F := (d K μ X).1
/-- Closed, behind `b` points W. -/
def n (b : ℕ) (X : F) : F := (d K μ X).2.1 b
/-- As contents of a point of kind `K + k`, `k ≥ 1`. -/
def tp (k : ℕ) (X : F) : F := (d K μ X).2.2 k
end defs
variable {K : ℕ} {μ : ℕ → Bool}
theorem dk (S l X) : d K μ (F.pt S (K + (l + 1)) X) = (F.pt (o K μ S) (K + 1) (tp K μ (l + 1) X),
    fun b => F.pt (wb K b) K (F.pt (o K μ S) (K + 1) (tp K μ (l + 1) X)), fun k =>
      if 0 < cc μ (min (l + 1) k) ∧ μ (l + 1) = true ∧ l + 1 ≤ k ∧ flag K μ (l + 1) X = false
      then F.pt (tp K μ k S) (K + 1) (n K μ (cc μ (min (l + 1) k) - 1) X)
      else E K (cc μ (min (l + 1) k)) (tp K μ k S) (F.pt (o K μ S) (K + 1) (tp K μ (l + 1) X))) := by
  rw [d, if_neg (by omega), Nat.add_sub_cancel_left]; rfl
theorem o0 {q} (h : q ≤ K) (S X) : o K μ (F.pt S q X) = F.pt (o K μ S) q (o K μ X) := by rw [o, d, if_pos h]; rfl
theorem n0 {q} (h : q ≤ K) (b S X) : n K μ b (F.pt S q X) = F.pt (n K μ b S) q (o K μ X) := by rw [n, d, if_pos h]; rfl
theorem tp0 {q} (h : q ≤ K) (k S X) : tp K μ k (F.pt S q X) = F.pt (tp K μ k S) q (o K μ X) := by rw [tp, d, if_pos h]; rfl
theorem o1 (S l X) : o K μ (F.pt S (K + (l + 1)) X) = F.pt (o K μ S) (K + 1) (tp K μ (l + 1) X) := by rw [o, dk]
theorem n1 (b S l X) : n K μ b (F.pt S (K + (l + 1)) X) = F.pt (wb K b) K (o K μ (F.pt S (K + (l + 1)) X)) := by rw [o1, n, dk]
theorem tp1 (k S l X) : tp K μ k (F.pt S (K + (l + 1)) X) =
    if 0 < cc μ (min (l + 1) k) ∧ μ (l + 1) = true ∧ l + 1 ≤ k ∧ flag K μ (l + 1) X = false
    then F.pt (tp K μ k S) (K + 1) (n K μ (cc μ (min (l + 1) k) - 1) X)
    else E K (cc μ (min (l + 1) k)) (tp K μ k S) (o K μ (F.pt S (K + (l + 1)) X)) := by rw [o1, tp, dk]
theorem tp_cl {k S l X} (h : ¬ (0 < cc μ (min (l + 1) k) ∧ μ (l + 1) = true ∧ l + 1 ≤ k ∧ flag K μ (l + 1) X = false)) :
    tp K μ k (F.pt S (K + (l + 1)) X) = E K (cc μ (min (l + 1) k)) (tp K μ k S) (o K μ (F.pt S (K + (l + 1)) X)) := by rw [tp1, if_neg h]
theorem tp_op {k S l X} (h : 0 < cc μ (min (l + 1) k) ∧ μ (l + 1) = true ∧ l + 1 ≤ k ∧ flag K μ (l + 1) X = false) :
    tp K μ k (F.pt S (K + (l + 1)) X) = F.pt (tp K μ k S) (K + 1) (n K μ (cc μ (min (l + 1) k) - 1) X) := by rw [tp1, if_pos h]
theorem flag0 {q} (h : q ≤ K) (k S X) : flag K μ k (F.pt S q X) = flag K μ k S := by rw [flag, decide_eq_false (by omega)]; simp
theorem flag1 (k S l X) : flag K μ k (F.pt S (K + (l + 1)) X) = (flag K μ k S || decide (0 < cc μ (min (l + 1) k))) := by
  rw [flag, decide_eq_true (by omega), Nat.add_sub_cancel_left, Bool.true_and]
/-- Rows, point by point: kinds ≤ K, and kinds above K. -/
theorem F3 {p : F → Prop} (h0 : p F.nil) (h1 : ∀ S q X, q ≤ K → p S → p X → p (F.pt S q X))
    (h2 : ∀ S l X, p S → p X → p (F.pt S (K + (l + 1)) X)) : ∀ X, p X := fun X => by
  induction X with
  | nil => exact h0
  | pt S q X i1 i2 =>
    rcases le_or_gt q K with r | r
    · exact h1 _ _ _ r i1 i2
    · obtain ⟨l, rfl⟩ : ∃ l, q = K + (l + 1) := ⟨q - K - 1, by omega⟩
      exact h2 _ _ _ i1 i2

/-! ## Rising points beside each other, on all levels -/
theorem dn_le {m a b : TT × Bool} (h : Dn m a) (h' : b.1 ≤ a.1) : Dn m b := ⟨h'.trans h.1, fun q => (h.2 q).imp h'.trans_lt id⟩
theorem m_s (j S q a) : (m j q a).1 ≤ (s j (F.pt S q a)).1 := by rw [s_pt, later_fst]; exact le_max_right _ _
theorem mg {k q a b} (hq : q ≤ k) (h : q = k → v k a < v k b) (h' : ∀ j < k, Dn (s j b) (m j q a)) (Q) : Eqv (F.pt (F.pt Q q a) k b) (F.pt Q k b) := by
  have D : ∀ j, Dn (m j k b) (m j q a) := fun j => by
    rcases lt_trichotomy k j with r | rfl | r
    · rw [m_lt r, m_lt (by omega)]; exact ⟨le_rfl, fun h => absurd h (by simp)⟩
    · rw [m_eq]
      rcases hq.lt_or_eq with t | rfl
      · rw [m_lt t]; exact ⟨nil_le _, fun _ => (nil_le _).lt_or_eq.imp id Eq.symm⟩
      · rw [m_eq]; exact ⟨(h rfl).le, fun _ => .inl (h rfl)⟩
    · rw [m_gt r]; exact h' j r
  have es : ∀ j, s j (F.pt (F.pt Q q a) k b) = s j (F.pt Q k b) := fun j => by rw [s_pt, s_pt, s_pt]; exact later_mg (D j)
  have ev : ∀ j, v j (F.pt (F.pt Q q a) k b) = v j (F.pt Q k b) := by
    refine lev k (fun j r => ?_) (fun j r ih => ?_)
    · rw [v_pt, v_pt, v_pt, e_le r, e_le (hq.trans r), e_le r]
      refine put_mg ?_ (D j)
      rcases hq.lt_or_eq with t | rfl
      · exact ch_lt.2 (.inl t)
      · exact ck (h rfl)
    · have l : e j Q q a < ch (j + 1) (v (j + 1) (F.pt Q k b)) := by
        rw [← ih]
        rcases Nat.lt_or_ge (j + 1) q with t | t
        · rw [e_gt t]; exact ck (v_pre _ _ _ _)
        · rw [e_le t]
          rcases t.lt_or_eq with t | rfl
          · exact ch_lt.2 (.inl t)
          · refine ck (lt_of_le_of_lt ?_ (v_pre _ _ _ _))
            have := m_s (j + 1) Q (j + 1) a
            rw [m_eq] at this; exact this.trans (sv _ _)
      have t : Dn (s j (F.pt Q k b)) (m j q a) := by
        rw [← es j]; exact dn_le (bl_pre (F.pt Q q a) k b j (Nat.zero_le _)).2 (m_s j Q q a)
      rw [v_pt' j (F.pt Q q a), v_pt' j Q k b, e_gt r, e_gt r, ih, es, v_pt j Q q a]
      exact put_mg l t
  exact fun j => ⟨ev j, es j⟩
theorem eqvp {S S' k X} (h : Eqv S S') : Eqv (F.pt S k X) (F.pt S' k X) := by
  have ev : ∀ j, v j (F.pt S k X) = v j (F.pt S' k X) := by
    refine lev k (fun j r => ?_) (fun j r ih => ?_)
    · rw [v_pt, v_pt, e_le r, e_le r, (h j).1]
    · rw [v_pt, v_pt, e_gt r, e_gt r, ih, (h j).1]
  exact fun j => ⟨ev j, by rw [s_pt, s_pt, (h j).2]⟩

/-! ## Values of rows with kinds ≤ K + 1 -/
theorem c01 {q x y} (h : q ≤ K) : ch q x < ch (K + 1) y := ch_lt.2 (.inl (by omega))
theorem v10 (V u) {q} (h : q ≤ K) : v (K + 1) (F.pt V q u) = add (v (K + 1) V) (ch q (v q u)) := by
  rw [v_pt, e_le (by omega), m_lt (by omega), put_le (nil_le _)]
theorem v11 (V) {y} (h : v (K + 1) y < add nil (ch (K + 1) (v (K + 1) y))) : v (K + 1) (F.pt V (K + 1) y) = add (v (K + 1) V) (ch (K + 1) (v (K + 1) y)) := by
  rw [v_pt, e_le (by omega), m_eq]
  exact if_pos (h.trans_le (add_mono_left (nil_le _) _))
theorem v01 (V y) : v K (F.pt V (K + 1) y) = put (v K V) (ch (K + 1) (v (K + 1) y)) (s K y) := by rw [v_pt, e_le (by omega), m_gt (by omega)]
theorem v00 (V y) {q} (h : q ≤ K) : v K (F.pt V q y) = put (v K V) (ch q (v q y)) (m K q y) := by rw [v_pt, e_le (by omega)]
theorem s01 (V y) : (s K (F.pt V (K + 1) y)).1 = max (s K V).1 (s K y).1 := by rw [s_pt, later_fst, m_gt (by omega)]
theorem s00 (V q y) : (s K (F.pt V q y)).1 = max (s K V).1 (m K q y).1 := by rw [s_pt, later_fst]
theorem sKK (V y) : (s K (F.pt V K y)).1 = max (s K V).1 (v K y) := by rw [s00, m_eq]
theorem seen0 (S q X) : (m K q X).1 ≤ v K (F.pt S q X) := (m_s K S q X).trans (sv K _)
theorem s_wb (j) : ∀ b, s j (wb K b) = (nil, false) | 0 => rfl | b + 1 => by rw [wb, s_leaf, s_wb j b]
theorem sm_nil {z} : v (K + 1) F.nil < add nil (ch (K + 1) z) := lt_add _ _
theorem wv_s (b) : v (K + 1) (wb K (b + 1)) = add (v (K + 1) (wb K b)) (ch (K + 1) nil) := by rw [wb, v11 _ sm_nil]; rfl
theorem wv_lt {a b} (h : a < b) : v (K + 1) (wb K a) < v (K + 1) (wb K b) := by
  induction h with
  | refl => rw [wv_s]; exact lt_add _ _
  | step _ ih => rw [wv_s]; exact ih.trans (lt_add _ _)
theorem wv_le {a b} (h : a ≤ b) : v (K + 1) (wb K a) ≤ v (K + 1) (wb K b) := h.lt_or_eq.elim (fun h => (wv_lt h).le) fun h => by rw [h]
/-- Points of kind ≤ K behind `b` points W. -/
inductive Zr (K b : ℕ) : F → Prop
  | wb : Zr K b (wb K b)
  | pt {S q} (u) : q ≤ K → Zr K b S → Zr K b (F.pt S q u)
theorem Zr.q {b y z} (hz : nil < z) (h : Zr K b y) : v (K + 1) y < add nil (ch (K + 1) z) := by
  induction h with
  | wb =>
    induction b with
    | zero => exact lt_add _ _
    | succ b ih => rw [wv_s]; exact add_below ih (ck hz)
  | pt u hq _ ih => rw [v10 _ _ hq]; exact add_below ih (c01 hq)
theorem Zr.sm {b y} (h : Zr K b y) : v (K + 1) y < add nil (ch (K + 1) (v (K + 1) y)) := by
  rcases (nil_le (v (K + 1) y)).lt_or_eq with q | q
  · exact h.q q
  · rw [← q]; exact lt_add _ _
theorem Zr.lt {b y} (h : Zr K b y) : v (K + 1) y < v (K + 1) (RoadFootLimitTop.wb K (b + 1)) := by
  induction h with
  | wb => exact wv_lt (Nat.lt_succ_self _)
  | pt u hq _ ih => rw [v10 _ _ hq]; rw [wv_s] at ih ⊢; exact add_below ih (c01 hq)
theorem Zr.abs {b y x} (h : Zr K b y) (l : (s K y).1 < v K x) (l' : ∀ j < K, Dn (s j x) (s j y)) :
    Eqv (F.pt y K x) (F.pt (RoadFootLimitTop.wb K b) K x) := by
  induction h with
  | wb => exact fun _ => ⟨rfl, rfl⟩
  | @pt S q u hq _ ih =>
    rw [s00] at l
    refine (mg hq (fun e => ?_) (fun j r => dn_le (l' j r) (m_s j S q u)) S).trans
      (ih (max_lt_iff.1 l).1 fun j r => dn_le (l' j r) (s_pre j S q u))
    subst e
    have := (max_lt_iff.1 l).2
    rwa [m_eq] at this
theorem zr_n (b) : ∀ X, Zr K b (n K μ b X) := F3 (K := K) .wb (fun S q X h i _ => by rw [n0 h]; exact .pt _ h i) fun S l X _ _ => by rw [n1]; exact .pt _ le_rfl .wb
theorem nf {j} : ∀ {X}, (s j X).1 = nil → s j X = (nil, false)
  | F.nil, _ => rfl
  | F.pt S q X, h => by
    rw [s_pt] at h ⊢
    rcases le_or_gt (m j q X).1 (s j S).1 with r | r
    · rw [later_ge r] at h ⊢; exact Prod.ext h rfl
    · rw [later_lt r] at h; rw [h] at r; exact absurd r (not_lt_nil _)
theorem later_nil (j X) : later (nil, false) (s j X) = s j X := by
  rcases (nil_le (s j X).1).lt_or_eq with h | h
  · exact later_lt h
  · rw [nf h.symm]; exact later_ge le_rfl
/-- The entry that `E c V y` adds on level K + 1. -/
noncomputable def en (K : ℕ) : ℕ → F → Ch | 0, y => ch K (v K y) | b + 1, y => ch (K + 1) (v (K + 1) (F.pt (wb K b) K y))
theorem v1E (c V y) : v (K + 1) (E K c V y) = add (v (K + 1) V) (en K c y) := by
  cases c with
  | zero => exact v10 V y le_rfl
  | succ b => exact v11 V (Zr.pt y le_rfl Zr.wb).sm
theorem sE (c V y) : (s K (E K c V y)).1 = max (s K V).1 (v K y) := by
  cases c with
  | zero => exact sKK V y
  | succ b => rw [E, s01, sKK, s_wb, max_eq_right (nil_le _)]
theorem sEj {j} (h : j < K) (c V y) : s j (E K c V y) = later (s j V) (s j y) := by
  cases c with
  | zero => rw [E, s_pt, m_gt h]
  | succ b => rw [E, s_pt, m_gt (by omega), s_pt, m_gt h, s_wb, later_nil]
theorem en_lt (c y) : en K c y < ch (K + 1) (v (K + 1) (wb K c)) := by
  cases c with
  | zero => exact c01 le_rfl
  | succ b => exact ck (Zr.pt y le_rfl Zr.wb).lt
theorem en_mono {c y y'} (h : v K y < v K y') : en K c y < en K c y' := by
  cases c with
  | zero => exact ck h
  | succ b => refine ck ?_; rw [v10 _ _ le_rfl, v10 _ _ le_rfl]; exact add_mono_right (ck h)

/-! ## Bounds for the translations -/
theorem bs_v (j) : v (K + 1) (bs K μ (j + 2)) =
    add (v (K + 1) (if μ (j + 1) = true then F.nil else bs K μ (j + 1))) (ch (K + 1) (v (K + 1) (wb K (cc μ (j + 1))))) := v11 _ Zr.wb.sm
theorem bs_lt : ∀ j {a}, cc μ j < a → v (K + 1) (bs K μ (j + 1)) < add nil (ch (K + 1) (v (K + 1) (wb K a)))
  | 0, a, _ => lt_add _ _
  | j + 1, a, h => by
    rw [bs_v]
    refine add_below ?_ (ck (wv_lt h))
    split_ifs
    · exact lt_add _ _
    · exact bs_lt j ((cc_mono (Nat.le_succ j)).trans_lt h)
theorem bs_s {i} (hi : i ≤ K) : ∀ j, s i (bs K μ j) = (nil, false)
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    have : s i (if μ (j + 1) = true then F.nil else bs K μ (j + 1)) = (nil, false) := by
      split_ifs
      exacts [rfl, bs_s hi (j + 1)]
    rw [bs, s_pt, m_gt (by omega), s_wb, this]; exact later_ge le_rfl
/-- **On the levels below K the three translations show the same.** -/
theorem sl {j} (h : j < K) : ∀ X, (∀ b, s j (n K μ b X) = s j (o K μ X)) ∧ ∀ k, s j (tp K μ k X) = s j (o K μ X) := by
  refine F3 (K := K) ⟨fun b => s_wb j b, fun k => bs_s h.le k⟩ (fun S q X hq i _ => ⟨fun b => ?_, fun k => ?_⟩) fun S l X i1 i2 => ⟨fun b => ?_, fun k => ?_⟩
  · rw [n0 hq, o0 hq, s_pt, s_pt, i.1]
  · rw [tp0 hq, o0 hq, s_pt, s_pt, i.2]
  · rw [n1, s_pt, m_gt h, s_wb, later_nil]
  · have e : s j (o K μ (F.pt S (K + (l + 1)) X)) = later (s j (o K μ S)) (s j (o K μ X)) := by rw [o1, s_pt, m_gt (by omega), i2.2]
    rw [tp1]; split_ifs
    · rw [s_pt, m_gt (by omega), i1.2, i2.1, e]
    · rw [sEj h, i1.2, e, later_later]
theorem so1 {j} (h : j < K) (S l X) : s j (o K μ (F.pt S (K + (l + 1)) X)) = later (s j (o K μ S)) (s j (o K μ X)) := by
  rw [o1, s_pt, m_gt (by omega), (sl h X).2]
/-- An entry of `tp`. -/
theorem tp_v (k S l X) : ∃ e, v (K + 1) (tp K μ k (F.pt S (K + (l + 1)) X)) = add (v (K + 1) (tp K μ k S)) e ∧
    e < ch (K + 1) (v (K + 1) (wb K (cc μ (min (l + 1) k)))) := by
  rw [tp1]; split_ifs with h
  · refine ⟨_, v11 _ (zr_n _ X).sm, ck ?_⟩
    have := (zr_n (K := K) (μ := μ) (cc μ (min (l + 1) k) - 1) X).lt
    rwa [Nat.sub_add_cancel h.1] at this
  · exact ⟨_, v1E _ _ _, en_lt _ _⟩
/-- **Contents of a point of kind K + j + 1 lie below the beginning for the next kind.** -/
theorem tb (j) : ∀ X, v (K + 1) (tp K μ (j + 1) X) < v (K + 1) (bs K μ (j + 2)) := by
  refine F3 (K := K) ?_ (fun S q X hq this _ => ?_) fun S l X this _ => ?_
  · change v (K + 1) (bs K μ (j + 1)) < _
    rw [bs_v]
    split_ifs with h
    · exact bs_lt j (by rw [cc, if_pos h]; omega)
    · exact lt_add _ _
  · rw [bs_v] at this ⊢
    rw [tp0 hq, v10 _ _ hq]; exact add_below this (c01 hq)
  · obtain ⟨e, h1, h2⟩ := tp_v (K := K) (μ := μ) (j + 1) S l X
    rw [bs_v] at this ⊢
    rw [h1]
    refine add_below this (h2.trans_le ?_)
    rcases (wv_le (K := K) (cc_mono (μ := μ) (min_le_right (l + 1) (j + 1)))).lt_or_eq with q | q
    · exact (ck q).le
    · rw [q]
theorem bs_mono {i j} (h : i ≤ j) : v (K + 1) (bs K μ (i + 1)) ≤ v (K + 1) (bs K μ (j + 1)) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (tb _ F.nil).le
theorem tp_pre (k S l X) : ∃ i y, tp K μ k (F.pt S l X) = F.pt (tp K μ k S) i y := by
  rcases le_or_gt l K with r | r
  · exact ⟨_, _, tp0 r _ _ _⟩
  · obtain ⟨l, rfl⟩ : ∃ m, l = K + (m + 1) := ⟨l - K - 1, by omega⟩
    rw [tp1]; split_ifs
    · exact ⟨_, _, rfl⟩
    · cases cc μ (min (l + 1) k) with
      | zero => exact ⟨_, _, rfl⟩
      | succ b => exact ⟨_, _, rfl⟩
theorem o_pre (S l X) : ∃ i y, o K μ (F.pt S l X) = F.pt (o K μ S) i y := by
  rcases le_or_gt l K with r | r
  · exact ⟨_, _, o0 r _ _⟩
  · obtain ⟨l, rfl⟩ : ∃ m, l = K + (m + 1) := ⟨l - K - 1, by omega⟩
    exact ⟨_, _, o1 _ _ _⟩
theorem vo_pre (j S l X) : v j (o K μ S) < v j (o K μ (F.pt S l X)) := by obtain ⟨i, y, h⟩ := o_pre (K := K) (μ := μ) S l X; rw [h]; exact v_pre _ _ _ _
theorem tp_ge (k) : ∀ S, v (K + 1) (bs K μ k) ≤ v (K + 1) (tp K μ k S)
  | F.nil => le_rfl
  | F.pt S l X => by obtain ⟨i, y, h⟩ := tp_pre (K := K) (μ := μ) k S l X; rw [h]; exact (tp_ge k S).trans (v_pre (K + 1) _ _ _).le
theorem c_of_flag {k S l X} (h : flag K μ k (F.pt S (K + (l + 1)) X) = false) : flag K μ k S = false ∧ cc μ (min (l + 1) k) = 0 := by
  rw [flag1, Bool.or_eq_false_iff] at h
  exact ⟨h.1, by simpa using h.2⟩
theorem tp_fl {k S l X} (h : cc μ (min (l + 1) k) = 0) :
    tp K μ k (F.pt S (K + (l + 1)) X) = F.pt (tp K μ k S) K (o K μ (F.pt S (K + (l + 1)) X)) := by
  rw [tp_cl (by omega), h]; rfl
theorem n_tp {k b} : ∀ X, flag K μ k X = false → (s K (n K μ b X)).1 ≤ (s K (tp K μ k X)).1 := by
  refine F3 (K := K) (fun _ => (congrArg Prod.fst (s_wb K b)).le.trans (nil_le _)) (fun S q X hq i _ h => ?_) fun S l X _ _ h => ?_
  · rw [flag0 hq] at h
    rw [n0 hq, tp0 hq, s00, s00]; exact max_le_max_right _ (i h)
  · rw [n1, tp_fl (c_of_flag h).2, sKK, sKK, s_wb]; exact max_le_max_right _ (nil_le _)
/-- **What is seen in the contents is at most the value of the row on level K.** -/
theorem cf (k) : ∀ S, (s K (tp K μ k S)).1 ≤ v K (o K μ S) := by
  refine F3 (K := K) (congrArg Prod.fst (bs_s le_rfl k)).le (fun S q X hq i _ => ?_) fun S l X i _ => ?_
  · rw [tp0 hq, s00]
    refine max_le (i.trans (vo_pre K _ _ _).le) ?_
    rw [o0 hq]; exact seen0 _ _ _
  · have h1 := i.trans (vo_pre K S (K + (l + 1)) X).le
    rw [tp1]; split_ifs with h
    · rw [s01]
      refine max_le h1 ((n_tp _ h.2.2.2).trans (le_trans ?_ (sv K _)))
      rw [o1, s01]; exact le_max_right _ _
    · rw [sE]; exact max_le h1 le_rfl
theorem tp_n {k b} : ∀ X, flag K μ k X = false → (s K (tp K μ k X)).1 ≤ (s K (n K μ b X)).1 := by
  refine F3 (K := K) (fun _ => (congrArg Prod.fst (bs_s le_rfl k)).le.trans (nil_le _)) (fun S q X hq i _ h => ?_) fun S l X _ _ h => ?_
  · rw [flag0 hq] at h
    rw [n0 hq, tp0 hq, s00, s00]; exact max_le_max_right _ (i h)
  · rw [n1, tp_fl (c_of_flag h).2, sKK, sKK]
    exact max_le (((cf k S).trans (vo_pre K _ _ _).le).trans (le_max_right _ _)) (le_max_right _ _)
theorem tp_flat {k z} : ∀ X, flag K μ k X = false → v (K + 1) (tp K μ k X) < add (v (K + 1) (bs K μ k)) (ch (K + 1) z) := by
  refine F3 (K := K) (fun _ => lt_add _ _) (fun S q X hq i _ h => ?_) fun S l X i _ h => ?_
  · rw [flag0 hq] at h
    rw [tp0 hq, v10 _ _ hq]; exact add_below (i h) (c01 hq)
  · rw [tp_fl (c_of_flag h).2, v10 _ _ le_rfl]; exact add_below (i (c_of_flag h).1) (c01 le_rfl)
/-- **A row lies on level K below each collapse that is above it as contents.** -/
theorem os {k V r m} : ∀ S, v (K + 1) (tp K μ (k + 1) S) < r → (s K (tp K μ (k + 1) S)).1 < put V (ch (K + 1) r) m → v K (o K μ S) < put V (ch (K + 1) r) m := by
  refine F3 (K := K) (fun _ _ => (nil_le _).trans_lt (lt_put _ _ _)) (fun S q X hq i _ h h' => ?_) fun S l X i _ h h' => ?_
  · rw [tp0 hq] at h h'
    rw [s00] at h'
    rw [o0 hq, v00 _ _ hq]
    exact put_ub (i ((v_pre (K + 1) _ _ _).trans h) (max_lt_iff.1 h').1) (c01 hq) (max_lt_iff.1 h').2
  · by_cases q : 0 < cc μ (min (l + 1) (k + 1)) ∧ μ (l + 1) = true ∧ l + 1 ≤ k + 1 ∧ flag K μ (l + 1) X = false
    · rw [tp_op q] at h h'
      rw [s01] at h'
      rw [v11 _ (zr_n _ X).sm] at h
      rw [o1, v01]
      refine put_ub (i ((lt_add _ _).trans h) (max_lt_iff.1 h').1) (ck ?_) ((tp_n _ q.2.2.2).trans_lt (max_lt_iff.1 h').2)
      refine (tp_flat (z := v (K + 1) (n K μ (cc μ (min (l + 1) (k + 1)) - 1) X)) _ q.2.2.2).trans_le (le_trans ?_ h.le)
      exact add_mono_left ((bs_mono (by omega)).trans (tp_ge _ S)) _
    · rw [tp_cl q, sE] at h'
      exact (max_lt_iff.1 h').2

/-! ## The iteration on level K -/
def E0 (K : ℕ) : ℕ → F → F | 0, V => V | b + 1, V => F.pt V (K + 1) (wb K b)
theorem gs (O V : F) (c) : ∃ g : ℕ → F, Lm K (v K (F.pt O (K + 1) (F.pt V (K + 1) (wb K c)))) (fun i => v K (g i)) ∧ g 0 = F.pt O (K + 1) (E0 K c V) ∧
    ∀ i, g (i + 1) = F.pt O (K + 1) (E K c V (g i)) := by
  cases c with
  | zero => exact ⟨_, go_i (i := K) (A := [(O, K + 1)]) V (by simp), rfl, fun _ => rfl⟩
  | succ b => exact ⟨_, go_i (i := K) (A := [(V, K + 1), (O, K + 1)]) (wb K b) (by simp), rfl, fun _ => rfl⟩
/-- **Cofinality**: the iteration may stand behind a greater beginning V', if its values are greater than all that is seen there. -/
theorem col {O V V' : F} {c} {x y : ℕ → F} (hV : v (K + 1) V ≤ v (K + 1) V') (hs : (s K V).1 ≤ (s K V').1)
    (hx : ∀ i, x (i + 1) = F.pt O (K + 1) (E K c V' (y i))) (hxy : ∀ i, v K (x i) ≤ v K (y i)) (hc : ∀ i, (s K V').1 < v K (y i)) :
    ∀ g, N K g → g < v K (F.pt O (K + 1) (F.pt V (K + 1) (wb K c))) → ∀ᶠ i in atTop, g < v K (x i) := by
  obtain ⟨g, L, g0, gs⟩ := gs (K := K) O V c
  have all : ∀ k, ∀ᶠ i in atTop, v K (g k) < v K (x i) := by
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
          exact (add_mono_left hV _).trans_lt (add_mono_right (ck (v_pre (K + 1) _ _ _)))
      · have : (s K (E0 K c V)).1 ≤ (s K V').1 := by
          cases c with
          | zero => exact hs
          | succ b => rw [E0, s01, s_wb]; exact max_le hs (nil_le _)
        have l : (s K (E0 K c V)).1 < (s K (E K c V' (y i))).1 := by rw [sE]; exact lt_max_of_lt_right (this.trans_lt (hc i))
        exact ⟨l.le, fun _ => .inl l⟩
    | succ k ih =>
      refine ev_shift (ih.mono fun i h => ?_)
      have h := h.trans_le (hxy i)
      rw [gs, hx, v01, v01]
      refine put_dn (ck ?_) ?_
      · rw [v1E, v1E]; exact (add_mono_left hV _).trans_lt (add_mono_right (en_mono h))
      · have l : (s K (E K c V (g k))).1 < (s K (E K c V' (y i))).1 := by
          rw [sE, sE]; exact lt_max_of_lt_right (max_lt (hs.trans_lt (hc i)) h)
        exact ⟨l.le, fun _ => .inl l⟩
  intro t ht l
  obtain ⟨k, h⟩ := (L.co t ht l).exists
  exact (all k).mono fun i q => h.trans q

/-! ## What the calls of a row do to the translations -/
/-- The values rise, as contents of a point of kind ≤ K. -/
structure Up (K : ℕ) (X : F) (X' : ℕ → F) : Prop where
  l : ∀ q ≤ K, Lm q (v q X) fun i => v q (X' i)
  m : ∀ q < K, M q (s q X) fun i => s q (X' i)
/-- The values rise, as contents of a point of kind K + 1. -/
structure P1 (K : ℕ) (X : F) (X' : ℕ → F) : Prop where
  l : Lm (K + 1) (v (K + 1) X) fun i => v (K + 1) (X' i)
  m : ∀ q ≤ K, M q (s q X) fun i => s q (X' i)
theorem up {X X'} (h : RL X X') : Up K X X' := ⟨fun q _ => h.l q, fun q _ => h.m q⟩
theorem pp {X X'} (h : RL X X') : P1 K X X' := ⟨h.l _, fun q _ => h.m q⟩
theorem P1.cong {X Y Z} (h : P1 K X Y) (e : ∀ i, Z i = Y i) : P1 K X Z := by rwa [show Z = Y from funext e]
theorem Up.w {x} {x' : ℕ → F} (h : Up K x x') {q} (hq : q ≤ K) (P) : RL (F.pt P q x) fun i => F.pt P q (x' i) :=
  wrap (h.l q hq) (fun j r => h.m j (by omega)) P
theorem wK {x} {x' : ℕ → F} (h : Lm K (v K x) fun i => v K (x' i)) (h' : ∀ q < K, M q (s q x) fun i => s q (x' i)) (P) :
    RL (F.pt P K x) fun i => F.pt P K (x' i) := wrap h h' P
theorem w1 {x} {x' : ℕ → F} (h : P1 K x x') (P) : RL (F.pt P (K + 1) x) fun i => F.pt P (K + 1) (x' i) := wrap h.l (fun j q => h.m j (by omega)) P
theorem wE {x} {x' : ℕ → F} (h : Up K x x') (c V) : RL (E K c V x) fun i => E K c V (x' i) := by
  cases c with
  | zero => exact h.w le_rfl V
  | succ b => exact w1 (pp (h.w le_rfl (wb K b))) V
theorem Mc {j} {m : TT × Bool} {mn : ℕ → TT × Bool} (h : m.2 = false) (h' : ∀ n, mn n = m) : M j m mn :=
  .inl ⟨.inl h, fun n => by rw [h'], .inr (.of_forall fun n => by rw [h']; exact h)⟩
/-- From level K downwards. -/
theorem lowr {V x Y} {x' Y' : ℕ → F} (e : Y = F.pt V (K + 1) x) (e' : ∀ i, Y' i = F.pt V (K + 1) (x' i)) (h : Lm K (v K Y) fun i => v K (Y' i))
    (hs : ∀ q < K, M q (s q Y) fun i => s q (Y' i)) : Up K Y Y' := by
  subst e
  obtain rfl : Y' = fun i => F.pt V (K + 1) (x' i) := funext e'
  refine ⟨?_, hs⟩
  have : ∀ d q, q + d = K → Lm q (v q (F.pt V (K + 1) x)) fun i => v q (F.pt V (K + 1) (x' i)) := fun d => by
    induction d with
    | zero => rintro q rfl; exact h
    | succ d ih =>
      intro q hq
      have hv : ∀ Y, v q (F.pt V (K + 1) Y) = put (v q V) (ch (q + 1) (v (q + 1) (F.pt V (K + 1) Y))) (s q (F.pt V (K + 1) Y)) := fun Y => by
        rw [v_pt', e_gt (by omega)]
      rw [hv]; simp only [hv]
      exact put_lim ((good _).ns q) (ih (q + 1) (by omega)).ch (hs q (by omega))
  exact fun q hq => this (K - q) q (by omega)
variable (K μ) in
/-- The calls `X' i` of a row `X`, contents of a point of kind `K + k`: the values of the translations rise. -/
structure IR (k : ℕ) (X : F) (X' : ℕ → F) : Prop where
  o : Up K (o K μ X) fun i => o K μ (X' i)
  n : ∀ b, P1 K (n K μ b X) fun i => n K μ b (X' i)
  tp : P1 K (tp K μ k X) fun i => tp K μ k (X' i)
  fl : ∀ i, flag K μ k (X' i) = flag K μ k X
theorem irZ {q X} {X' : ℕ → F} (hq : q ≤ K) (h : ∀ V, RL (F.pt V q (o K μ X)) fun i => F.pt V q (o K μ (X' i))) (P k) :
    IR K μ k (F.pt P q X) fun i => F.pt P q (X' i) := by
  refine ⟨?_, fun b => ?_, ?_, fun _ => by rw [flag0 hq, flag0 hq]⟩
  · simp only [o0 hq]; exact up (h _)
  · simp only [n0 hq]; exact pp (h _)
  · simp only [tp0 hq]; exact pp (h _)
theorem wrapJ {l X} {X' : ℕ → F} (h : IR K μ (l + 1) X X') (P k) : IR K μ k (F.pt P (K + (l + 1)) X) fun i => F.pt P (K + (l + 1)) (X' i) := by
  have c : RL (o K μ (F.pt P (K + (l + 1)) X)) fun i => o K μ (F.pt P (K + (l + 1)) (X' i)) := by simp only [o1]; exact w1 h.tp (o K μ P)
  refine ⟨up c, fun b => ?_, ?_, fun _ => by rw [flag1, flag1]⟩
  · simp only [n1]; exact pp ((up c).w le_rfl (wb K b))
  by_cases q : 0 < cc μ (min (l + 1) k) ∧ μ (l + 1) = true ∧ l + 1 ≤ k ∧ flag K μ (l + 1) X = false
  · rw [tp_op q]
    exact (pp (w1 (h.n _) (tp K μ k P))).cong fun i => tp_op (by rw [h.fl]; exact q)
  · rw [tp_cl q]
    exact (pp (wE (up c) _ (tp K μ k P))).cong fun i => tp_cl (by rw [h.fl]; exact q)
theorem climbs : ∀ {B : Ctx} {X} {X' : ℕ → F}, (∀ k, IR K μ k X X') → ∀ k, IR K μ k (plug B X) fun i => plug B (X' i)
  | [], _, _, h => h
  | (P, q) :: B, X, X', h => by
    refine climbs (B := B) (X := F.pt P q X) (X' := fun i => F.pt P q (X' i)) fun k => ?_
    rcases le_or_gt q K with r | r
    · exact irZ r (fun V => (h 0).o.w r V) P k
    · obtain ⟨l, rfl⟩ : ∃ m, q = K + (m + 1) := ⟨q - K - 1, by omega⟩
      exact wrapJ (h (l + 1)) P k

/-! ## A leaf of kind 0 -/
def rE (K c : ℕ) (V : F) (y : ℕ → F) : ℕ → F | 0 => E K c V (y 0) | i + 1 => E K c (rE K c V y i) (y (i + 1))
theorem rE_e {c V y} (h : ∀ i, v K (y i) < v K (y (i + 1))) (h2 : ∀ i, ∀ j < K, Dn (s j (y (i + 1))) (s j (y i))) : ∀ i, Eqv (rE K c V y i) (E K c V (y i))
  | 0 => fun _ => ⟨rfl, rfl⟩
  | i + 1 => by
    have ih := rE_e (c := c) (V := V) h h2 i
    cases c with
    | zero => exact (eqvp ih).trans (mg le_rfl (fun _ => h i) (fun j r => by rw [m_gt r]; exact h2 i j r) V)
    | succ b =>
      refine (eqvp ih).trans (mg le_rfl (fun _ => ?_) (fun j r => ?_) V)
      · rw [v10 _ _ le_rfl, v10 _ _ le_rfl]; exact add_mono_right (ck (h i))
      · rw [m_gt r, s_pt, s_pt]
        refine dn_later ?_
        rcases (Nat.lt_succ_iff.1 r).lt_or_eq with t | rfl
        · rw [m_gt t, m_gt t]; exact h2 i j t
        · rw [m_eq, m_eq]; exact ⟨(h i).le, fun _ => .inl (h i)⟩
theorem zero (P j S k) : IR K μ k (F.pt P j (F.pt S 0 F.nil)) (rep P j S) := by
  have z := Nat.zero_le K
  have e0 : o K μ (F.pt S 0 F.nil) = F.pt (o K μ S) 0 F.nil := by rw [o0 z]; rfl
  rcases le_or_gt j K with hj | hj
  · have a : ∀ i, o K μ (rep P j S i) = rep (o K μ P) j (o K μ S) i := fun i => by
      induction i with
      | zero => exact o0 hj _ _
      | succ i ih => rw [rep, o0 hj, ih]; rfl
    have b : ∀ b i, n K μ b (rep P j S i) = rep (n K μ b P) j (o K μ S) i := fun b i => by
      induction i with
      | zero => exact n0 hj _ _ _
      | succ i ih => rw [rep, n0 hj, ih]; rfl
    have c : ∀ i, tp K μ k (rep P j S i) = rep (tp K μ k P) j (o K μ S) i := fun i => by
      induction i with
      | zero => exact tp0 hj _ _ _
      | succ i ih => rw [rep, tp0 hj, ih]; rfl
    refine ⟨?_, fun q => ?_, ?_, fun i => ?_⟩
    · rw [o0 hj, e0]; simp only [a]; exact up (copies _ _ _)
    · rw [n0 hj, e0]; simp only [b]; exact pp (copies _ _ _)
    · rw [tp0 hj, e0]; simp only [c]; exact pp (copies _ _ _)
    · induction i with
      | zero => rfl
      | succ i ih => rw [rep, flag0 hj, ih]
  · obtain ⟨l, rfl⟩ : ∃ m, j = K + (m + 1) := ⟨j - K - 1, by omega⟩
    have a : ∀ i, o K μ (rep P (K + (l + 1)) S i) = rep (o K μ P) (K + 1) (tp K μ (l + 1) S) i := fun i => by
      induction i with
      | zero => exact o1 _ _ _
      | succ i ih => rw [rep, o1, ih]; rfl
    have e1 : tp K μ (l + 1) (F.pt S 0 F.nil) = F.pt (tp K μ (l + 1) S) 0 F.nil := by rw [tp0 z]; rfl
    have c0 : RL (o K μ (F.pt P (K + (l + 1)) (F.pt S 0 F.nil))) fun i => o K μ (rep P (K + (l + 1)) S i) := by
      rw [o1, e1]; simp only [a]; exact copies _ _ _
    refine ⟨up c0, fun b => ?_, ?_, fun i => ?_⟩
    · rw [n1]; exact (pp ((up c0).w le_rfl (wb K b))).cong fun i => by cases i <;> exact n1 _ _ _ _
    · by_cases q : 0 < cc μ (min (l + 1) k) ∧ μ (l + 1) = true ∧ l + 1 ≤ k ∧ flag K μ (l + 1) S = false
      · rw [tp_op (X := F.pt S 0 F.nil) (by rw [flag0 z]; exact q), n0 z]
        refine (pp (copies (tp K μ k P) (K + 1) (n K μ (cc μ (min (l + 1) k) - 1) S))).cong fun i => ?_
        induction i with
        | zero => exact tp_op q
        | succ i ih => rw [rep, tp_op q, ih]; rfl
      · rw [tp_cl (X := F.pt S 0 F.nil) (by rw [flag0 z]; exact q)]
        have e : ∀ i, tp K μ k (rep P (K + (l + 1)) S i) =
            rE K (cc μ (min (l + 1) k)) (tp K μ k P) (fun i => o K μ (rep P (K + (l + 1)) S i)) i := fun i => by
          induction i with
          | zero => exact tp_cl q
          | succ i ih => rw [rep, tp_cl q, ih]; rfl
        refine (pp (RL.eqv (wE (up c0) _ (tp K μ k P)) (fun _ => ⟨rfl, rfl⟩) (rE_e (fun i => vo_pre K _ _ _) fun i j _ => ?_))).cong e
        change Dn (s j (o K μ (F.pt (rep P (K + (l + 1)) S i) (K + (l + 1)) S))) _
        rw [o1]; exact (bl_pre _ _ _ j (Nat.zero_le _)).2
    · induction i with
      | zero => rfl
      | succ i ih => rw [rep, flag1, ih, flag1, Bool.or_assoc, Bool.or_self]

/-! ## A leaf of kind above K that passes no point -/
theorem it0 (S) : ∀ i, o K μ (it S K [] i) = it (o K μ S) K [] i
  | 0 => rfl
  | i + 1 => by rw [it, plug, o0 le_rfl, it0 S i]; rfl
theorem o_leaf (S) : o K μ (F.pt S (K + (0 + 1)) F.nil) = F.pt (o K μ S) (K + 1) F.nil := o1 _ _ _
theorem stay_up (S j) : ∀ i, v K (o K μ (it S (K + j) [] i)) < v K (o K μ (F.pt S (K + (j + 1)) F.nil))
  | 0 => vo_pre K _ _ _
  | i + 1 => by
    cases j with
    | zero =>
      rw [o_leaf]
      change v K (o K μ (it S K [] (i + 1))) < _
      rw [it0]; exact (go_i (i := K) (A := []) (o K μ S) (by simp)).lt _
    | succ j =>
      have ih := stay_up S (j + 1) i
      rw [o1 S (j + 1), v01] at ih ⊢
      rw [it, plug, o1, v01]
      exact put_ub (lt_put _ _ _) (ck (tb j _)) ((cf _ _).trans_lt ih)
theorem tp_self {k j S Z} (Z0) (hZ : Z = F.pt S (K + (j + 1)) Z0) :
    tp K μ k (F.pt S (K + (j + 1)) Z) = E K (cc μ (min (j + 1) k)) (tp K μ k S) (o K μ (F.pt S (K + (j + 1)) Z)) := by
  refine tp_cl fun ⟨h1, _, h3, h4⟩ => ?_
  have := (c_of_flag (hZ ▸ h4)).2
  rw [min_eq_left h3] at h1; rw [min_self] at this; omega
theorem stay (S j) : Lm K (v K (o K μ (F.pt S (K + (j + 1)) F.nil))) fun i => v K (o K μ (it S (K + j) [] i)) := by
  refine ⟨stay_up S j, ?_⟩
  cases j with
  | zero =>
    rw [o_leaf]
    exact (lcong (go_i (i := K) (A := []) (o K μ S) (by simp)) fun i => congrArg (v K) (it0 S i)).co
  | succ j =>
    intro g hg l
    rw [o1] at l
    have key := col (K := K) (O := o K μ S) (V := if μ (j + 1) = true then F.nil else bs K μ (j + 1)) (V' := tp K μ (j + 1) S) (c := cc μ (j + 1))
      (x := fun i => o K μ (it S (K + (j + 1)) [] (i + 2))) (y := fun i => o K μ (it S (K + (j + 1)) [] (i + 2))) ?_ ?_ (fun i => ?_)
      (fun _ => le_rfl) (fun i => ?_) g hg l
    · exact ev_shift (ev_shift key)
    · split_ifs
      · exact nil_le _
      · exact tp_ge _ S
    · refine le_trans (le_of_eq ?_) (nil_le _)
      split_ifs
      exacts [rfl, congrArg Prod.fst (bs_s le_rfl _)]
    · change o K μ (F.pt S (K + (j + 1)) (F.pt S (K + (j + 1)) (it S (K + (j + 1)) [] (i + 1)))) = _
      have h := tp_self (K := K) (μ := μ) (k := j + 1) (j := j) (S := S) (Z := it S (K + (j + 1)) [] (i + 1)) (it S (K + (j + 1)) [] i) rfl
      rw [min_self] at h
      rw [o1]; exact congrArg (F.pt (o K μ S) (K + 1)) h
    · change _ < v K (o K μ (F.pt S (K + (j + 1)) (F.pt S (K + (j + 1)) (it S (K + (j + 1)) [] i))))
      obtain ⟨a, y, h⟩ := tp_pre (K := K) (μ := μ) (j + 1) S (K + (j + 1)) (it S (K + (j + 1)) [] i)
      rw [o1, h]
      refine lt_of_le_of_lt ?_ (bl_wrap (bl_pre (tp K μ (j + 1) S) a y) (Nat.zero_le (K + 1)) (o K μ S) K (Nat.zero_le _)).1
      exact (le_max_right _ _).trans ((s01 (o K μ S) (tp K μ (j + 1) S)).ge.trans (sv K _))
theorem soK {q} (h : q < K) (S j X) : s q (o K μ (F.pt S (K + j) X)) = later (s q (o K μ S)) (s q (o K μ X)) := by
  cases j with
  | zero => change s q (o K μ (F.pt S K X)) = _; rw [o0 le_rfl, s_pt, m_gt h]
  | succ j => exact so1 h _ _ _
theorem so_leaf {q} (h : q < K) (S j) : s q (o K μ (F.pt S (K + (j + 1)) F.nil)) = ((s q (o K μ S)).1, false) := by
  rw [so1 h]; exact later_ge (nil_le _)
theorem so_it {q} (h : q < K) (S j) : ∀ i, (s q (o K μ (it S (K + j) [] i))).1 = (s q (o K μ S)).1 ∧
    s q (o K μ (it S (K + j) [] (i + 1))) = ((s q (o K μ S)).1, false)
  | 0 => ⟨rfl, by rw [it, plug, soK h]; exact later_ge le_rfl⟩
  | i + 1 => by
    have ih := (so_it h S j i).2
    refine ⟨by rw [ih], ?_⟩
    rw [it, plug, soK h, ih]; exact later_ge le_rfl
theorem stayU (S j) : Up K (o K μ (F.pt S (K + (j + 1)) F.nil)) fun i => o K μ (it S (K + j) [] (i + 1)) := by
  have hs : ∀ q < K, M q (s q (o K μ (F.pt S (K + (j + 1)) F.nil))) fun i => s q (o K μ (it S (K + j) [] (i + 1))) := fun q hq => by
    rw [so_leaf hq]; exact Mc rfl fun i => (so_it hq S j i).2
  cases j with
  | zero =>
    refine ⟨fun q hq => ?_, hs⟩
    rw [o_leaf]
    exact shl (lcong (go_l (i := K) (A := []) (o K μ S) (by simp) (K - q) q (by omega)) fun i => congrArg (v q) (it0 S i)) 1
  | succ j => exact lowr (o1 _ _ _) (fun i => o1 _ _ _) (shl (stay S (j + 1)) 1) hs
theorem Up.sh {X} {X' : ℕ → F} (h : Up K X X') (h' : ∀ q < K, M q (s q X) fun i => s q (X' (i + 1))) : Up K X fun i => X' (i + 1) :=
  ⟨fun q hq => shl (h.l q hq) 1, h'⟩
theorem cfn (b) : ∀ S, (s K (n K μ b S)).1 ≤ v K (o K μ S) := by
  refine F3 (K := K) (congrArg Prod.fst (s_wb K b)).le (fun S q X hq i _ => ?_) fun S l X _ _ => ?_
  · rw [n0 hq, s00]
    refine max_le (i.trans (vo_pre K _ _ _).le) ?_
    rw [o0 hq]; exact seen0 _ _ _
  · rw [n1, sKK, s_wb]; exact max_le (nil_le _) le_rfl
/-- Closed numbers rise, whatever points of kind ≤ K stand before them. -/
theorem nz {b S x} {x' : ℕ → F} (h : Lm K (v K x) fun i => v K (x' i)) (h' : ∀ q < K, M q (s q x) fun i => s q (x' i)) (hs : v K (o K μ S) < v K x)
    (hd : ∀ j < K, Dn (s j x) (s j (o K μ S))) : RL (F.pt (wb K b) K x) fun i => F.pt (n K μ b S) K (x' i) :=
  RL.eqv (wK h h' (n K μ b S)) ((zr_n b S).abs ((cfn b S).trans_lt hs) fun j r => by rw [(sl r S).1]; exact hd j r) fun _ _ => ⟨rfl, rfl⟩
/-- A leaf that stops at its own point, of kind K + k. -/
theorem local_leaf {S j k} (h : ¬ (μ (j + 1) = true ∧ j + 1 ≤ k)) : IR K μ k (F.pt S (K + (j + 1)) F.nil) fun i => it S (K + j) [] (i + 2) := by
  have L := stayU (K := K) (μ := μ) S j
  have L2 : Up K (o K μ (F.pt S (K + (j + 1)) F.nil)) fun i => o K μ (it S (K + j) [] (i + 2)) :=
    L.sh fun q hq => by rw [so_leaf hq]; exact Mc rfl fun i => (so_it hq S j (i + 1)).2
  have T : tp K μ k (F.pt S (K + (j + 1)) F.nil) = E K (cc μ (min j k)) (tp K μ k S) (o K μ (F.pt S (K + (j + 1)) F.nil)) := by
    rw [tp_cl fun q => h ⟨q.2.1, q.2.2.1⟩, cc_loc h]
  cases j with
  | zero =>
    have z : cc μ (min 0 k) = 0 := by rw [Nat.zero_min]; rfl
    refine ⟨L2, fun b => ?_, ?_, fun i => ?_⟩
    · rw [n1]
      refine (pp (nz (S := S) (L.l K le_rfl) L.m (vo_pre K _ _ _) fun j r => ?_)).cong fun i => n0 (q := K) le_rfl _ _ _
      rw [o1]; exact (bl_pre _ _ _ j (Nat.zero_le _)).2
    · rw [T, z]; exact (pp (L.w le_rfl (tp K μ k S))).cong fun i => tp0 (q := K) le_rfl _ _ _
    · rw [flag1, cc_loc h, z]; exact (flag0 (q := K) le_rfl _ _ _).trans (by simp)
  | succ j =>
    refine ⟨L2, fun b => ?_, ?_, fun i => ?_⟩
    · rw [n1]; exact (pp (L2.w le_rfl (wb K b))).cong fun i => n1 _ _ _ _
    · rw [T]; exact (pp (wE L2 _ (tp K μ k S))).cong fun i => tp_self (it S (K + (j + 1)) [] i) rfl
    · rw [flag1, cc_loc h]; exact flag1 _ _ _ _

/-! ## A leaf that passes one point -/
theorem lt1 {a b : TT × Bool} (h : a.1 ≤ b.1) : later a (b.1, false) = (b.1, false) := by
  rcases h.lt_or_eq with h | h
  · exact later_lt h
  · rw [later_ge (b := (b.1, false)) h.ge, h]
theorem lt2 (a b : TT × Bool) : later a (b.1, false) = (max a.1 b.1, false) := by
  rcases le_total a.1 b.1 with h | h
  · rw [lt1 h, max_eq_right h]
  · rw [max_eq_left h]; exact later_ge h
theorem lt3 {a b x : TT × Bool} (h : x.1 = max a.1 b.1) : later a (later b x) = (max a.1 b.1, false) := by
  rcases le_or_gt x.1 b.1 with r | r
  · rw [later_ge r]; exact lt2 a b
  · rw [later_lt r]
    have : a.1 = x.1 := by
      rcases max_choice a.1 b.1 with t | t <;> rw [t] at h
      · exact h.symm
      · exact absurd r h.le.not_gt
    rw [later_ge this.ge, ← h, this]
theorem pass {P S j l} (hj : j ≤ l) (hμ : μ (j + 1) = true) (k) : IR K μ k (F.pt P (K + (l + 1)) (F.pt S (K + (j + 1)) F.nil)) fun i =>
    F.pt P (K + (l + 1)) (it S (K + j) [(P, K + (l + 1))] (i + 2)) := by
  set Z : ℕ → F := it S (K + j) [(P, K + (l + 1))] with hZ
  set X : ℕ → F := fun i => F.pt P (K + (l + 1)) (Z i) with hX
  have Zs : ∀ i, Z (i + 1) = F.pt S (K + j) (X i) := fun _ => rfl
  have oX : ∀ i, o K μ (X i) = F.pt (o K μ P) (K + 1) (tp K μ (l + 1) (Z i)) := fun i => o1 _ _ _
  set U := tp K μ (l + 1) S with hU
  set R := F.pt U (K + 1) (wb K (cc μ j)) with hR
  have c1 : cc μ (min (j + 1) (l + 1)) = cc μ j + 1 := by rw [min_eq_left (by omega), cc, if_pos hμ]
  have T : o K μ (F.pt P (K + (l + 1)) (F.pt S (K + (j + 1)) F.nil)) = F.pt (o K μ P) (K + 1) R := by
    rw [o1, tp_op ⟨by omega, hμ, by omega, rfl⟩, c1]; rfl
  obtain ⟨y, hy0, hyj⟩ : ∃ y : ℕ → F, (j = 0 → ∀ i, y i = o K μ (X i)) ∧ (j ≠ 0 → ∀ i, y i = o K μ (Z (i + 1))) := by
    by_cases q : j = 0
    · exact ⟨fun i => o K μ (X i), fun _ _ => rfl, fun h => absurd q h⟩
    · exact ⟨fun i => o K μ (Z (i + 1)), fun h => absurd h q, fun _ _ => rfl⟩
  have ht : ∀ i, tp K μ (l + 1) (Z (i + 1)) = E K (cc μ j) U (y i) := fun i => by
    cases j with
    | zero => rw [hy0 rfl]; exact tp0 (q := K) le_rfl _ _ _
    | succ j =>
      rw [hyj (by omega), Zs]
      have : ¬ (0 < cc μ (min (j + 1) (l + 1)) ∧ μ (j + 1) = true ∧ j + 1 ≤ l + 1 ∧ flag K μ (j + 1) (X i) = false) := fun ⟨h1, _, _, h4⟩ => by
        have := (c_of_flag h4).2
        rw [min_comm] at this; omega
      have h := tp_cl this (S := S)
      rw [show min (j + 1) (l + 1) = j + 1 from min_eq_left (by omega)] at h
      exact h
  have hx : ∀ i, o K μ (X (i + 1)) = F.pt (o K μ P) (K + 1) (E K (cc μ j) U (y i)) := fun i => by rw [oX, ht]
  have b0 : v K (F.pt (o K μ P) (K + 1) U) < v K (F.pt (o K μ P) (K + 1) R) :=
    (bl_wrap (bl_pre U (K + 1) (wb K (cc μ j))) (Nat.zero_le (K + 1)) (o K μ P) K (Nat.zero_le _)).1
  have sU : (s K U).1 ≤ v K (F.pt (o K μ P) (K + 1) U) := (le_max_right _ _).trans ((s01 (o K μ P) U).ge.trans (sv K _))
  have hS : v K (o K μ S) < v K (F.pt (o K μ P) (K + 1) R) := by
    have := sU.trans_lt b0
    rw [v01] at this ⊢
    exact os _ (v_pre (K + 1) _ _ _) this
  have hy : ∀ i, v K (o K μ (X i)) < v K (F.pt (o K μ P) (K + 1) R) → v K (y i) < v K (F.pt (o K μ P) (K + 1) R) := fun i h => by
    cases j with
    | zero => rw [hy0 rfl]; exact h
    | succ j =>
      rw [hyj (by omega), Zs, o1, v01 (o K μ S)]
      have a := (cf (K := K) (μ := μ) (j + 1) (X i)).trans_lt h
      rw [v01 (o K μ P)] at a hS ⊢
      exact put_ub hS (ck (((tb j _).trans_le ((bs_mono (show j + 1 ≤ l by omega)).trans (tp_ge _ S))).trans (v_pre (K + 1) _ _ _))) a
  have up' : ∀ i, v K (o K μ (X i)) < v K (F.pt (o K μ P) (K + 1) R) := fun i => by
    induction i with
    | zero => rw [oX]; exact b0
    | succ i ih =>
      have a : (s K (E K (cc μ j) U (y i))).1 < v K (F.pt (o K μ P) (K + 1) R) := by rw [sE]; exact max_lt (sU.trans_lt b0) (hy i ih)
      rw [hx]
      rw [v01 (o K μ P) R] at a ⊢
      rw [v01]
      refine put_ub (lt_put _ _ _) (ck ?_) a
      rw [v1E, hR, v11 _ Zr.wb.sm]; exact add_mono_right (en_lt _ _)
  have hxy : ∀ i, v K (o K μ (X i)) ≤ v K (y i) := fun i => by
    cases j with
    | zero => rw [hy0 rfl]
    | succ j =>
      rw [hyj (by omega), Zs, o1 S]
      refine le_trans ?_ (sv K _)
      rw [s01, tp_cl (fun q => absurd q.2.2.1 (by omega)), sE]
      exact (le_max_right _ _).trans (le_max_right _ _)
  have hc : ∀ i, (s K U).1 < v K (y (i + 1)) := fun i => by
    refine (sU.trans_lt ?_).trans_le (hxy (i + 1))
    obtain ⟨a, u, h⟩ := tp_pre (K := K) (μ := μ) (l + 1) S (K + j) (X i)
    rw [oX, Zs, h]
    exact (bl_wrap (bl_pre U a u) (Nat.zero_le (K + 1)) (o K μ P) K (Nat.zero_le _)).1
  have LX : Lm K (v K (F.pt (o K μ P) (K + 1) R)) fun i => v K (o K μ (X i)) := ⟨up', fun g hg l =>
    ev_shift (col (V := U) (V' := U) (x := fun i => o K μ (X (i + 1))) (y := fun i => y (i + 1)) le_rfl le_rfl (fun i => hx (i + 1))
      (fun i => hxy (i + 1)) hc g hg l)⟩
  have LY : Lm K (v K (F.pt (o K μ P) (K + 1) R)) fun i => v K (y i) :=
    ⟨fun i => hy i (up' i), fun g hg l => (LX.co g hg l).mono fun i h => h.trans_le (hxy i)⟩
  -- what is seen on the levels below K does not change
  have sR : ∀ q < K, s q (F.pt (o K μ P) (K + 1) R) = (max (s q (o K μ P)).1 (s q (o K μ S)).1, false) := fun q hq => by
    rw [← T, so1 hq, so_leaf hq]; exact lt2 _ _
  have s1 : ∀ q < K, ∀ i, (s q (o K μ (X i))).1 = max (s q (o K μ P)).1 (s q (o K μ S)).1 ∧
      s q (o K μ (X (i + 1))) = (max (s q (o K μ P)).1 (s q (o K μ S)).1, false) := fun q hq i => by
    have st : ∀ i, (s q (o K μ (X i))).1 = max (s q (o K μ P)).1 (s q (o K μ S)).1 →
        s q (o K μ (X (i + 1))) = (max (s q (o K μ P)).1 (s q (o K μ S)).1, false) := fun i h => by
      rw [show X (i + 1) = F.pt P (K + (l + 1)) (F.pt S (K + j) (X i)) from rfl, so1 hq, soK hq]; exact lt3 h
    induction i with
    | zero =>
      have : (s q (o K μ (X 0))).1 = max (s q (o K μ P)).1 (s q (o K μ S)).1 := by
        rw [show X 0 = F.pt P (K + (l + 1)) S from rfl, so1 hq, later_fst]
      exact ⟨this, st 0 this⟩
    | succ i ih => have := congrArg Prod.fst ih.2; exact ⟨this, st _ this⟩
  have MX : ∀ q < K, M q (s q (F.pt (o K μ P) (K + 1) R)) fun i => s q (o K μ (X (i + 1))) := fun q hq =>
    Mc (by rw [sR q hq]) fun i => by rw [sR q hq, (s1 q hq i).2]
  have dS : ∀ q < K, Dn (s q (F.pt (o K μ P) (K + 1) R)) (s q (o K μ S)) := fun q hq => by
    rw [sR q hq]; exact ⟨le_max_right _ _, fun h => absurd h (by simp)⟩
  have UX : Up K (F.pt (o K μ P) (K + 1) R) fun i => o K μ (X (i + 2)) :=
    lowr rfl (fun i => oX (i + 2)) (shl LX 2) fun q hq => Mc (by rw [sR q hq]) fun i => by rw [sR q hq, (s1 q hq (i + 1)).2]
  refine ⟨by rw [T]; exact UX, fun b => ?_, ?_, fun _ => by rw [flag1, flag1]⟩
  · rw [n1, T]; exact (pp (UX.w le_rfl (wb K b))).cong fun i => n1 _ _ _ _
  · rw [tp_cl (fun ⟨_, _, _, h⟩ => by have := (c_of_flag h).2; omega), T]
    have fe : ∀ i, flag K μ (l + 1) (Z (i + 1)) = flag K μ (l + 1) (Z 1) := fun i => rfl
    by_cases q : 0 < cc μ (min (l + 1) k) ∧ μ (l + 1) = true ∧ l + 1 ≤ k ∧ flag K μ (l + 1) (Z 1) = false
    · obtain ⟨b, hb⟩ : ∃ b, cc μ (min (l + 1) k) = b + 1 := ⟨_, (Nat.sub_add_cancel q.1).symm⟩
      have H : RL (F.pt (wb K b) K (F.pt (o K μ P) (K + 1) R)) fun i => n K μ b (Z (i + 2)) := by
        cases j with
        | zero =>
          have := nz (b := b) (shl LX 1) MX hS dS
          rwa [show (fun i => F.pt (n K μ b S) K (o K μ (X (i + 1)))) = fun i => n K μ b (Z (i + 2)) from
            funext fun i => (n0 (q := K) le_rfl b S (X (i + 1))).symm] at this
        | succ j =>
          simp only [hyj (Nat.succ_ne_zero j)] at LY
          have := wK (shl LY 1) (fun q hq => Mc (by rw [sR q hq]) fun i => by
            rw [sR q hq, Zs, so1 hq, (s1 q hq i).2]
            exact lt1 (b := (max (s q (o K μ P)).1 (s q (o K μ S)).1, false)) (le_max_right _ _)) (wb K b)
          rwa [show (fun i => F.pt (wb K b) K (o K μ (Z (i + 1 + 1)))) = fun i => n K μ b (Z (i + 2)) from
            funext fun i => (n1 b S j (X (i + 1))).symm] at this
      rw [hb]
      refine (pp (w1 (pp H) (tp K μ k P))).cong fun i => ?_
      have := tp_op (S := P) (X := Z (i + 2)) (by rw [fe (i + 1)]; exact q)
      rwa [hb] at this
    · exact (pp (wE UX _ (tp K μ k P))).cong fun i => tp_cl (by rw [fe (i + 1)]; exact q)

/-! ## A leaf without limit -/
/-- The three translations under one name. -/
inductive Rp | o | n (b : ℕ) | tp (k : ℕ)
variable (K μ) in
def tr : Rp → F → F | .o => o K μ | .n b => n K μ b | .tp k => tp K μ k
theorem trK {q} (h : q ≤ K) (r S X) : tr K μ r (F.pt S q X) = F.pt (tr K μ r S) q (o K μ X) := by
  cases r with
  | o => exact o0 h _ _
  | n b => exact n0 h _ _ _
  | tp k => exact tp0 h _ _ _
theorem comm1 {i} (hi : i + 1 ≤ K) (r P q S) (hq : i + 1 ≤ q) : ∃ (B : Ctx) (r' : Rp), (∀ f ∈ B, i + 1 ≤ f.2) ∧
    ∀ Y, (∀ k, flag K μ k Y = flag K μ k S) → tr K μ r (F.pt P q Y) = plug B (tr K μ r' Y) := by
  rcases le_or_gt q K with h | h
  · exact ⟨[(tr K μ r P, q)], .o, by simpa using hq, fun Y _ => trK h _ _ _⟩
  obtain ⟨l, rfl⟩ : ∃ m, q = K + (m + 1) := ⟨q - K - 1, by omega⟩
  cases r with
  | o => exact ⟨[(o K μ P, K + 1)], .tp (l + 1), by simp; omega, fun Y _ => o1 _ _ _⟩
  | n b => exact ⟨[(o K μ P, K + 1), (wb K b, K)], .tp (l + 1), by simp; omega, fun Y _ => by change n K μ b _ = _; rw [n1, o1]; rfl⟩
  | tp k =>
    by_cases c : 0 < cc μ (min (l + 1) k) ∧ μ (l + 1) = true ∧ l + 1 ≤ k ∧ flag K μ (l + 1) S = false
    · exact ⟨[(tp K μ k P, K + 1)], .n (cc μ (min (l + 1) k) - 1), by simp; omega, fun Y hY => tp_op (by rw [hY]; exact c)⟩
    · cases e : cc μ (min (l + 1) k) with
      | zero =>
        refine ⟨[(o K μ P, K + 1), (tp K μ k P, K)], .tp (l + 1), by simp; omega, fun Y hY => ?_⟩
        change tp K μ k _ = _
        rw [tp_cl (by rw [hY]; exact c), e, o1]; rfl
      | succ b =>
        refine ⟨[(o K μ P, K + 1), (wb K b, K), (tp K μ k P, K + 1)], .tp (l + 1), by simp; omega, fun Y hY => ?_⟩
        change tp K μ k _ = _
        rw [tp_cl (by rw [hY]; exact c), e, o1]; rfl
/-- **The points that a leaf without limit passes are points of the same kinds or closings in the translation.** -/
theorem comm {i} (hi : i + 1 ≤ K) (r) : ∀ (A : Ctx) (S), (∀ f ∈ A, i + 1 ≤ f.2) → ∃ (B : Ctx) (r' : Rp), (∀ f ∈ B, i + 1 ≤ f.2) ∧
    ∀ Y, (∀ k, flag K μ k Y = flag K μ k S) → tr K μ r (plug A Y) = plug B (tr K μ r' Y)
  | [], _, _ => ⟨[], r, by simp, fun _ _ => rfl⟩
  | (P, q) :: A, S, hA => by
    obtain ⟨B1, r1, h1, e1⟩ := comm hi r A (F.pt P q S) fun f hf => hA f (by simp [hf])
    obtain ⟨B2, r2, h2, e2⟩ := comm1 (μ := μ) hi r1 P q S (hA (P, q) (by simp))
    refine ⟨B2 ++ B1, r2, fun f hf => (List.mem_append.1 hf).elim (h2 f) (h1 f), fun Y hY => ?_⟩
    rw [plug_app, ← e2 Y hY]; exact e1 _ fun k => rfl
theorem deep {S i} {A : Ctx} (hi : i + 1 ≤ K) (hA : ∀ f ∈ A, i + 1 ≤ f.2) {q} (hq : q ≤ i) (V) :
    RL (F.pt V q (o K μ (plug A (F.pt S (i + 1) F.nil)))) fun k => F.pt V q (o K μ (plug A (it S i A k))) := by
  obtain ⟨B, r, hB, e⟩ := comm (K := K) (μ := μ) hi .o A S hA
  have e1 : o K μ (plug A (F.pt S (i + 1) F.nil)) = plug B (F.pt (tr K μ r S) (i + 1) F.nil) := by
    have := e (F.pt S (i + 1) F.nil) fun k => flag0 hi _ _ _
    rwa [trK hi] at this
  have e2 : ∀ k, o K μ (plug A (it S i A k)) = plug B (it (tr K μ r S) i B k) := fun k => by
    induction k with
    | zero => exact e S fun _ => rfl
    | succ k ih =>
      have := e (it S i A (k + 1)) fun _ => flag0 (by omega) _ _ _
      rw [it, trK (by omega), ih] at this; exact this
  rw [e1]; simp only [e2]
  exact wrap (go_l _ hB (i - q) q (by omega)) (fun j hj => go_s _ hB (by omega)) V

/-! ## The ranks -/
open RoadFootWords (Z z_plug z_swap Same Called)
theorem z_n : ∀ {w}, Z w → n K μ 0 w = o K μ w
  | F.nil, _ => rfl
  | F.pt S q X, h => by obtain ⟨rfl, h⟩ := h; rw [n0 (Nat.zero_le _), o0 (Nat.zero_le _), z_n (w := S) h]
theorem z_o : ∀ {w}, Z w → Z (o K μ w)
  | F.nil, _ => trivial
  | F.pt S q _, h => by obtain ⟨rfl, h⟩ := h; rw [o0 (Nat.zero_le _)]; exact ⟨rfl, z_o (w := S) h⟩
theorem z_v (j) : ∀ {w}, Z w → v (j + 1) w = key w
  | F.nil, _ => rfl
  | F.pt S q X, h => by
    obtain ⟨rfl, h⟩ := h
    have i := z_v j (w := S) h
    rw [key] at i ⊢
    rw [v_pt, v_pt, e_le (by omega), e_le (by omega), m_lt (by omega), m_lt (by omega), i]
theorem z_no {i} : ∀ {A : Ctx} {X}, (∀ f ∈ A, i + 1 ≤ f.2) → (∃ S k Y, X = F.pt S (k + 1) Y) → ¬ Z (plug A X)
  | [], _, _, ⟨S, k, Y, e⟩, h => by subst e; exact absurd h.1 (by simp)
  | (P, q) :: A, X, hA, _, h => by
    obtain ⟨q, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by have := hA (P, q) (by simp); simp only at this; omega⟩
    exact z_no (A := A) (fun f hf => hA f (by simp [hf])) ⟨P, q, X, rfl⟩ h
section ranks
variable {b : ℕ → ℕ∞}
local notation:50 a " ⟶* " c => ReflTransGen (Step (Bd b)) a c
theorem z_step {w u : F} (h : Step (Bd b) w u) (hz : Z w) : Z u := by
  cases h with
  | top => exact hz.2
  | zero P j B S k => exact RoadFootRowOrder.z_step (.zero P j B S k) hz
  | go A B S i k h =>
    refine z_swap (fun e => ?_) hz
    rw [e] at hz; exact absurd hz.1 (by simp)
variable (hb0 : ∀ i < K, b (i + 1) = ⊤) (hb : ∀ j, b (K + (j + 1)) = if μ (j + 1) = true then 1 else 0)
include hb0 hb
/-- For each call `u` of `w` there are calls `w' i` of `w` with values below that of `o w`, passing all below it, and `u` comes from one of them. -/
theorem calls {w u : F} (h : Step (Bd b) w u) (hz : Z w) : ∃ w' : ℕ → F, (∀ i, Step (Bd b) w (w' i)) ∧
    (∀ i, v (K + 1) (o K μ (w' i)) < v (K + 1) (o K μ w)) ∧
    (∀ g, N (K + 1) g → g < v (K + 1) (o K μ w) → ∃ i, g ≤ v (K + 1) (o K μ (w' i))) ∧ ∃ i, w' i ⟶* u := by
  have fin : ∀ w' : ℕ → F, (∀ i, Step (Bd b) w (w' i)) → IR K μ 0 w w' → (∃ i, w' i ⟶* u) → ∃ w' : ℕ → F, (∀ i, Step (Bd b) w (w' i)) ∧
      (∀ i, v (K + 1) (o K μ (w' i)) < v (K + 1) (o K μ w)) ∧
      (∀ g, N (K + 1) g → g < v (K + 1) (o K μ w) → ∃ i, g ≤ v (K + 1) (o K μ (w' i))) ∧ ∃ i, w' i ⟶* u := fun w' h1 h2 h3 => by
    have L := (h2.n 0).l
    simp only [z_n hz, fun i => z_n (K := K) (μ := μ) (z_step (h1 i) hz)] at L
    exact ⟨w', h1, L.lt, fun g hg l => (L.co g hg l).exists.imp fun _ h => h.le, h3⟩
  cases h with
  | top =>
    have e : v (K + 1) (o K μ (F.pt u 0 F.nil)) = add (v (K + 1) (o K μ u)) RoadFootRowOrder.o := by
      rw [o0 (Nat.zero_le _), show o K μ F.nil = F.nil from rfl, v_leaf]
    refine ⟨fun _ => u, fun _ => .top u, fun _ => ?_, fun g _ l => ⟨0, ?_⟩, 0, .refl⟩
    · rw [e]; exact lt_add _ _
    · rw [e] at l; exact le_of_lt_succ l
  | zero P j B S k => exact fin (fun i => plug B (rep P j S i)) (fun i => .zero P j B S i) (climbs (B := B) (fun k => zero P j S k) 0) ⟨k, .refl⟩
  | go A B S i k h =>
    obtain ⟨a1, a2, a3⟩ := id h
    rcases Nat.lt_or_ge i K with r | r
    · refine fin (fun q => plug (A ++ B) (it S i A q)) (fun q => .go A B S i _ h) ?_ ⟨k, .refl⟩
      simp only [plug_app]
      match B, a3, hz with
      | [], _, hz => rw [List.append_nil] at hz; exact absurd hz (z_no a1 ⟨S, i, _, rfl⟩)
      | (P, q) :: B, a3, _ =>
        have hq : q ≤ i := by
          by_contra c
          have := a3 _ _ rfl (show i + 1 ≤ q by omega)
          rw [hb0 i r] at this; exact absurd this (ENat.coe_ne_top _)
        exact climbs (B := B) (fun k => irZ (by omega) (deep (S := S) r a1 hq) P k) 0
    obtain ⟨j, rfl⟩ : ∃ j, i = K + j := ⟨i - K, by omega⟩
    refine fin (fun q => plug (A ++ B) (it S (K + j) A (q + 2))) (fun q => .go A B S _ _ h) ?_
      ⟨k, (RoadFootLimitSmall.it_down S _ A (k + 1) _).trans (RoadFootLimitSmall.it_down S _ A k _)⟩
    rw [show K + j + 1 = K + (j + 1) from rfl, hb] at a2 a3
    match A, a1, a2, a3 with
    | [], _, _, a3 =>
      match B, a3, hz with
      | [], _, hz => exact absurd hz.1 (by simp)
      | (P, q) :: B, a3, _ =>
        rcases le_or_gt q K with t | t
        · refine climbs (B := B) (fun k => irZ t (fun V => ?_) P k) 0
          exact ((stayU (K := K) (μ := μ) S j).sh fun q hq => by rw [so_leaf hq]; exact Mc rfl fun i => (so_it hq S j (i + 1)).2).w t V
        · obtain ⟨l, rfl⟩ : ∃ m, q = K + (m + 1) := ⟨q - K - 1, by omega⟩
          refine climbs (B := B) (fun k => wrapJ (local_leaf fun q => ?_) P k) 0
          have := a3 _ _ rfl (show K + (j + 1) ≤ K + (l + 1) by omega)
          rw [if_pos q.1] at this; exact absurd this (by simp)
    | [(P, q)], a1, a2, _ =>
      have c := a1 (P, q) (by simp)
      simp only at c
      obtain ⟨l, rfl⟩ : ∃ m, q = K + (m + 1) := ⟨q - K - 1, by omega⟩
      have q : μ (j + 1) = true := by
        by_contra c
        rw [if_neg c] at a2; exact absurd a2 (by simp)
      exact climbs (B := B) (fun k => pass (by omega) q k) 0
    | _ :: _ :: A, _, a2, _ =>
      exfalso
      have : ((A.length + 1 + 1 : ℕ) : ℕ∞) ≤ 1 := a2.trans (by split_ifs <;> simp)
      have : A.length + 1 + 1 ≤ 1 := by exact_mod_cast this
      omega
/-- **K kinds without limit, then limits 0 and 1: the rank of a word with the limits is the rank of its translation without limits.** -/
theorem rank_o {w} (hz : Z w) : (ends_bd b w).rank = (ends (o K μ w)).rank := by
  have down : ∀ {x y}, (x ⟶* y) → (ends_bd b y).rank ≤ (ends_bd b x).rank := fun h => by
    induction h with
    | refl => exact le_rfl
    | tail _ s ih => exact (Acc.rank_lt_of_rel (ends_bd b _) s).le.trans ih
  induction ends_bd b w with
  | intro w _ ih =>
    have ih := fun v (s : Step (Bd b) w v) => ih v s (z_step s hz)
    have lt : ∀ v, Step (Bd b) w v → key (o K μ v) < key (o K μ w) → (ends (o K μ v)).rank < (ends (o K μ w)).rank := fun v s l =>
      lt_of_le_of_ne ((rank_le_iff (z_o (z_step s hz)) (z_o hz)).2 l.le) fun e => l.ne ((rank_eq_iff (z_o (z_step s hz)) (z_o hz)).1 e)
    apply le_antisymm
    · rw [Acc.rank_eq]
      refine Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt ?_
      obtain ⟨w', h1, h2, _, i, h3⟩ := calls hb0 hb s hz
      have h2 := h2 i
      rw [z_v K (z_o (z_step (h1 i) hz)), z_v K (z_o hz)] at h2
      exact (down h3).trans_lt ((ih _ (h1 i)).trans_lt (lt _ (h1 i) h2))
    · rw [Acc.rank_eq (ends (o K μ w))]
      refine Ordinal.iSup_le fun ⟨u', s⟩ => Order.succ_le_of_lt ?_
      have ne : w ≠ F.nil := by
        rintro rfl
        exact not_lt_nil _ (main s (z_o hz)).1
      obtain ⟨u, su⟩ : ∃ u, Step (Bd b) w u := by
        obtain rfl | ⟨C, S, i, rfl⟩ := RoadFootWords.last w
        · exact absurd rfl ne
        · exact ⟨_, rem' (RoadFootReachCount.ex_bd b) C S i⟩
      obtain ⟨w', h1, _, h3, _⟩ := calls hb0 hb su hz
      have zu := RoadFootRowOrder.z_step s (z_o hz)
      obtain ⟨i, l⟩ := h3 _ ((good u').n (K + 1)) (by rw [z_v K zu, z_v K (z_o hz)]; exact (main s (z_o hz)).1)
      rw [z_v K zu, z_v K (z_o (z_step (h1 i) hz))] at l
      refine ((rank_le_iff zu (z_o (z_step (h1 i) hz))).2 l).trans_lt ?_
      rw [← ih _ (h1 i)]
      exact Acc.rank_lt_of_rel (ends_bd b w) (h1 i)
end ranks

/-! ## Words as lists of numbers -/
open RoadFootWords (NI hi wd bound)
theorem hi_0 : ∀ X, hi 0 X | F.nil => trivial | F.pt _ l _ => Nat.zero_le l
theorem wb_ni : ∀ b, NI (wb K b) ∧ hi (K + 1) (wb K b) | 0 => ⟨trivial, trivial⟩ | b + 1 => ⟨⟨(wb_ni b).1, (wb_ni b).2, trivial⟩, le_refl (K + 1)⟩
theorem hi_le {p q} (h : p ≤ q) : ∀ {X}, hi q X → hi p X | F.nil, _ => trivial | F.pt _ _ _, h' => h.trans h'
theorem bs_ni : ∀ k, NI (bs K μ k) ∧ hi (K + 1) (bs K μ k)
  | 0 => ⟨trivial, trivial⟩
  | 1 => ⟨trivial, trivial⟩
  | k + 2 => by
    refine ⟨?_, le_refl (K + 1)⟩
    rw [bs]; split_ifs
    exacts [⟨trivial, trivial, (wb_ni _).1⟩, ⟨(bs_ni (k + 1)).1, (bs_ni (k + 1)).2, (wb_ni _).1⟩]
theorem hi_E {q} (hq : q ≤ K) (c V y) : hi q (E K c V y) := by
  cases c with
  | zero => exact hq
  | succ b => exact show q ≤ K + 1 by omega
theorem hi_o {q} (hq : q ≤ K + 1) : ∀ {X}, hi q X → hi q (o K μ X)
  | F.nil, _ => trivial
  | F.pt S p X, h => by
    rcases le_or_gt p K with r | r
    · rw [o0 r]; exact h
    · obtain ⟨l, rfl⟩ : ∃ m, p = K + (m + 1) := ⟨p - K - 1, by omega⟩
      rw [o1]; exact hq
theorem hi_n {q} (hq : q ≤ K) (b) : ∀ {X}, hi q X → hi q (n K μ b X)
  | F.nil, _ => hi_le (by omega) (wb_ni b).2
  | F.pt S p X, h => by
    rcases le_or_gt p K with r | r
    · rw [n0 r]; exact h
    · obtain ⟨l, rfl⟩ : ∃ m, p = K + (m + 1) := ⟨p - K - 1, by omega⟩
      rw [n1]; exact hq
theorem hi_tp {q} (hq : q ≤ K) (k) : ∀ {X}, hi q X → hi q (tp K μ k X)
  | F.nil, _ => hi_le (by omega) (bs_ni k).2
  | F.pt S p X, h => by
    rcases le_or_gt p K with r | r
    · rw [tp0 r]; exact h
    · obtain ⟨l, rfl⟩ : ∃ m, p = K + (m + 1) := ⟨p - K - 1, by omega⟩
      rw [tp1]; split_ifs
      · exact show q ≤ K + 1 by omega
      · exact hi_E hq _ _ _
theorem hi_tpH {l k} (q : 0 < cc μ (min (l + 1) k)) : ∀ {X}, hi (K + (l + 1)) X → hi (K + 1) (tp K μ k X)
  | F.nil, _ => (bs_ni k).2
  | F.pt S p X, h => by
    have h : K + (l + 1) ≤ p := h
    obtain ⟨i, rfl⟩ : ∃ m, p = K + (m + 1) := ⟨p - K - 1, by omega⟩
    have q := q.trans_le (cc_mono (μ := μ) (min_le_min_right k (show l + 1 ≤ i + 1 by omega)))
    rw [tp1]; split_ifs
    · exact le_refl (K + 1)
    · obtain ⟨b, e⟩ : ∃ b, cc μ (min (i + 1) k) = b + 1 := ⟨_, (Nat.sub_add_cancel q).symm⟩
      rw [e]; exact le_refl (K + 1)
/-- The translation of a forest that comes from a word comes from a word. -/
theorem ni : ∀ X, NI X → NI (o K μ X) ∧ (∀ b, NI (n K μ b X)) ∧ ∀ k, NI (tp K μ k X) := by
  refine F3 (K := K) (fun _ => ⟨trivial, fun b => (wb_ni b).1, fun k => (bs_ni k).1⟩) (fun S q X hq i1 i2 h => ?_) fun S l X i1 i2 h => ?_
  · obtain ⟨a1, a2, a3⟩ := i1 h.1
    obtain ⟨b1, _⟩ := i2 h.2.2
    refine ⟨?_, fun b => ?_, fun k => ?_⟩
    · rw [o0 hq]; exact ⟨a1, hi_o (by omega) h.2.1, b1⟩
    · rw [n0 hq]; exact ⟨a2 b, hi_n hq b h.2.1, b1⟩
    · rw [tp0 hq]; exact ⟨a3 k, hi_tp hq k h.2.1, b1⟩
  · obtain ⟨a1, _, a3⟩ := i1 h.1
    obtain ⟨_, b2, b3⟩ := i2 h.2.2
    have c : NI (o K μ (F.pt S (K + (l + 1)) X)) := by rw [o1]; exact ⟨a1, hi_o le_rfl (hi_le (by omega) h.2.1), b3 _⟩
    have w : ∀ b, hi K (wb K b) := fun b => hi_le (by omega) (wb_ni b).2
    refine ⟨c, fun b => by rw [n1]; exact ⟨(wb_ni b).1, w b, c⟩, fun k => ?_⟩
    rw [tp1]; split_ifs with q
    · exact ⟨a3 k, hi_tpH q.1 h.2.1, b2 _⟩
    · rcases Nat.eq_zero_or_pos (cc μ (min (l + 1) k)) with e | e
      · rw [e]; exact ⟨a3 k, hi_tp le_rfl k (hi_le (by omega) h.2.1), c⟩
      · obtain ⟨b, e'⟩ : ∃ b, cc μ (min (l + 1) k) = b + 1 := ⟨_, (Nat.sub_add_cancel e).symm⟩
        rw [e']; exact ⟨a3 k, hi_tpH e h.2.1, (wb_ni b).1, w b, c⟩
/-- **The same for words**, `RoadFootWords.call` with no limit for the jumps 2, …, K + 1 and limits 0 and 1 for the jumps above (jump i + 1 is kind i).
`X` is the forest of `w`; each word that begins with 0 has one (`RoadFootRowOrder.ex_forest`). `wd 0 (o K μ X)` is the translated word; its jumps are at most
K + 2. -/
theorem word_rank_o {l : ℕ → Option ℕ} (hl0 : ∀ i < K, l (i + 2) = none) (hl : ∀ j, l (K + j + 2) = some (if μ (j + 1) = true then 1 else 0)) {w X}
    (h : Same w X) (a : Acc (Called l) w) (a' : Acc (Called fun _ => none) (wd 0 (o K μ X))) : a.rank = a'.rank := by
  obtain ⟨rfl, hn, hz⟩ := id h
  have h' : Same (wd 0 (o K μ X)) (o K μ X) := ⟨rfl, (ni _ hn).1, z_o hz⟩
  have hb0 : ∀ i < K, bound l (i + 1) = ⊤ := fun i hi => by rw [bound, hl0 i hi]; rfl
  have hb : ∀ j, bound l (K + (j + 1)) = if μ (j + 1) = true then 1 else 0 := fun j => by
    change (l (K + j + 2)).elim ⊤ _ = _
    rw [hl]; split_ifs <;> rfl
  rw [RoadFootRowOrder.word_rank h' a', ← rank_o hb0 hb hz]
  exact le_antisymm (RoadFootWords.to_forest h _).2 (RoadFootWords.to_word h a).2
/-- Limits (none, 1): 0 4 has the rank of 0 3 6 9 without limits, in agreement with `RoadFootOnesSize.none_one`; 0 3 has the rank of 0 3. -/
example : wd 0 (o 1 (fun _ => true) (F.pt F.nil 0 (F.pt F.nil 3 F.nil))) = [0, 3, 6, 9] := by decide
example : wd 0 (o 1 (fun _ => true) (F.pt F.nil 0 (F.pt F.nil 2 F.nil))) = [0, 3] := by decide
/-- Limits (none, 1): 0 3 6 has the rank of 0 3 6. -/
example : wd 0 (o 1 (fun _ => true) (F.pt F.nil 0 (F.pt F.nil 2 (F.pt F.nil 2 F.nil)))) = [0, 3, 6] := by decide
#print axioms rank_o
#print axioms word_rank_o

end LogicUnity.CrossRepo.RoadFootLimitTop
