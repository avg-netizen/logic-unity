import LogicUnity.CrossRepo.RoadFootRowOrder

/-!
# Which of two words has the greater rank? All jumps, no limit

As `RoadFootRowOrder`, for all kinds. For each level `j` a row `X` has a value `v j X`, its normal contents as contents of a point of kind `j`, and `s j X`, the
greatest value of a point of kind `j` in it, reached through points of greater kind, and whether its first occurrence stands at the very end. The last
child `y = k(Z)` of `S y` counts on level `j`
* for k ≤ j + 1 as the child `(k, v k Z)`,
* for k ≥ j + 2 as the child `(j + 1, v (j + 1) (S y))`: the row up to it, closed one level higher.
`put` adds it, or puts what is seen in it in the place of what stands before.

`rank_le_iff`, `word_le_iff`: the ranks are ordered as the values `v 1`.
-/

namespace LogicUnity.CrossRepo.RoadFootRowAll
open RoadFootReachMono RoadFootReachEnds Relation Filter
open RoadFootRowOrder hiding Gp Gc Nd N0 Nc gp_cn nd_cn n0_nil nd_add gp_add nd_mem gp_mem n0_part sz_part gp_ev gp_cut nd_cut gp_prefix n0_cut n0_put
  D chd app dat Good GoodC good_chd good_app good_dat M CL RL cof_ev m_le m_later put_lim cl_rl cl_zero rl_cl climb rp_cof dat_leaf dat_succ copies J3 JC JR
  jr_app jr_chd jr_chain jr_base LR lr_chain lr_base climbing key main le_rank rank_le_iff rank_eq_iff word_le_iff
open RoadFootRowOrder.T

/-! ## Normal terms -/
/-- `x` is the contents of a point of kind `j` in the row, reached through points of greater kind. -/
def Gp (j : ℕ) (x : T) : T → Prop | nil => False | cons k X R => (k = j ∧ x = X ∨ j < k ∧ Gp j x X) ∨ Gp j x R
def Gc (j : ℕ) (x : T) (c : Ch) : Prop := (ofLex c).1 = j ∧ x = (ofLex c).2 ∨ j < (ofLex c).1 ∧ Gp j x (ofLex c).2
def Nd : T → Prop
  | nil => True
  | cons k X R => (Nd X ∧ ∀ x, Gp k x X → x < X) ∧ (∀ c, Mem c R → c ≤ ch k X) ∧ Nd R
def N (j : ℕ) (X : T) : Prop := Nd X ∧ ∀ x, Gp j x X → x < X
def Nc (c : Ch) : Prop := N (ofLex c).1 (ofLex c).2
theorem gp_cn {j x f R} : Gp j x (cn f R) ↔ Gc j x f ∨ Gp j x R := Iff.rfl
theorem n_nil (j) : N j nil := ⟨trivial, fun _ h => h.elim⟩
theorem nd_add {V e} (h : Nd V) (he : Nc e) : Nd (add V e) := by
  induction V using T.ind with
  | h => exact ⟨he, fun _ h => h.elim, trivial⟩
  | h' f R ih =>
    rcases lt_or_ge f e with q | q
    · rw [add_lt R q]; exact ⟨he, fun _ h => h.elim, trivial⟩
    · rw [add_ge R q]
      exact ⟨h.1, fun c hc => (mem_add hc).elim (h.2.1 c) (fun h => h ▸ q), ih h.2.2⟩
theorem gp_add {j x V e} (h : Gp j x (add V e)) : Gp j x V ∨ Gc j x e := by
  induction V using T.ind with
  | h => exact h.elim .inr False.elim
  | h' f R ih =>
    rcases lt_or_ge f e with q | q
    · rw [add_lt R q] at h; exact h.elim .inr False.elim
    · rw [add_ge R q] at h
      rcases h with h | h
      · exact .inl (.inl h)
      · exact (ih h).imp .inr id
theorem nd_mem {V c} (h : Nd V) (hc : Mem c V) : Nc c := by
  induction V using T.ind with
  | h => exact hc.elim
  | h' f R ih =>
    rcases hc with rfl | hc
    exacts [h.1, ih h.2.2 hc]
theorem gp_mem {j x V c} (hc : Mem c V) (h : Gc j x c) : Gp j x V := by
  induction V using T.ind with
  | h => exact hc.elim
  | h' f R ih =>
    rcases hc with rfl | hc
    exacts [.inl h, .inr (ih hc)]
theorem n_part {j x} : ∀ {V}, Nd V → Gp j x V → N j x
  | nil, _, h => h.elim
  | cons k X R, hn, h => by
    rcases h with (⟨rfl, rfl⟩ | ⟨h0, h⟩) | h
    · exact hn.1
    · exact n_part hn.1.1 h
    · exact n_part hn.2.2 h
theorem sz_part {j x} : ∀ {V}, Gp j x V → sz x < sz V
  | nil, h => h.elim
  | cons k X R, h => by
    rcases h with (⟨h0, rfl⟩ | ⟨h0, h⟩) | h
    · simp only [sz]; omega
    · have := sz_part h; simp only [sz]; omega
    · have := sz_part h; simp only [sz]; omega
theorem gp_ev {j} {p : T → ℕ → Prop} : ∀ (g : T), (∀ x, Gp j x g → ∀ᶠ n in atTop, p x n) → ∀ᶠ n in atTop, ∀ x, Gp j x g → p x n
  | nil, _ => .of_forall fun _ _ h => h.elim
  | cons k X R, h => by
    have h2 := gp_ev R fun x hx => h x (.inr hx)
    have h1 : ∀ᶠ n in atTop, ∀ x, (k = j ∧ x = X ∨ j < k ∧ Gp j x X) → p x n := by
      rcases lt_trichotomy k j with q | rfl | q
      · exact .of_forall fun n x h => by omega
      · filter_upwards [h X (.inl (.inl ⟨rfl, rfl⟩))] with n a
        rintro x (⟨_, rfl⟩ | ⟨c, _⟩)
        exacts [a, absurd c (lt_irrefl _)]
      · filter_upwards [gp_ev X fun x hx => h x (.inl (.inr ⟨q, hx⟩))] with n a
        rintro x (⟨c, _⟩ | ⟨_, c⟩)
        exacts [absurd c q.ne', a x c]
    filter_upwards [h1, h2] with n a b
    rintro x (c | c)
    exacts [a x c, b x c]
theorem gp_cut {j x e V} (h : Gp j x (cut e V)) : Gp j x V := by
  induction V using T.ind with
  | h => exact h.elim
  | h' f R ih =>
    rcases lt_or_ge f e with q | q
    · rw [cut_lt R q] at h; exact h.elim
    · rw [cut_ge R q] at h; exact h.imp id ih
theorem nd_cut {e V} (h : Nd V) : Nd (cut e V) := by
  induction V using T.ind with
  | h => trivial
  | h' f R ih =>
    rcases lt_or_ge f e with q | q
    · rw [cut_lt R q]; trivial
    · rw [cut_ge R q]; exact ⟨h.1, fun c hc => h.2.1 c (mem_cut hc), ih h.2.2⟩
theorem gp_prefix {j x e V g} (h1 : cut e V ≤ g) (h2 : g < V) (h : Gp j x (cut e V)) : Gp j x g := by
  induction V using T.ind generalizing g with
  | h => exact h.elim
  | h' f R ih =>
    rcases lt_or_ge f e with q | q
    · rw [cut_lt R q] at h; exact h.elim
    · rw [cut_ge R q] at h h1
      rcases g.ca with rfl | ⟨f', R', rfl⟩
      · exact absurd h1 (nil_lt _ _).not_ge
      · rcases cn_le.1 h1 with a | ⟨rfl, a⟩ <;> rcases cn_lt.1 h2 with b | ⟨r, b⟩
        · exact absurd (a.trans b) (lt_irrefl _)
        · exact absurd (r ▸ a) (lt_irrefl _)
        · exact absurd b (lt_irrefl _)
        · exact h.imp id (ih a b)
theorem n0_cut {j e V} (h : N j V) : N j (cut e V) := by
  refine ⟨nd_cut h.1, fun x hx => ?_⟩
  by_contra c
  have a := gp_prefix (not_lt.1 c) (h.2 x (gp_cut hx)) hx
  exact lt_irrefl _ ((n_part h.1 (gp_cut hx)).2 x a)
theorem gp_put {j x V e} {m : T × Bool} (h : Gp j x (put V e m)) : Gp j x V ∨ Gc j x e ∨ Gp j x m.1 := by
  unfold put at h; split_ifs at h
  · exact (gp_add h).imp id .inl
  · exact .inr (.inr h)
  · exact .inr ((gp_add h).symm.imp id id)
theorem n_put {j V e} {m : T × Bool} (h : N j V) (he : Nc e) (hm : N j m.1) (hs : ∀ x, Gc j x e → x ≤ V ∨ x ≤ m.1) : N j (put V e m) := by
  unfold put; split_ifs with h1 h2
  · exact ⟨nd_add h.1 he, fun x hx => (gp_add hx).elim (fun a => (h.2 x a).trans (lt_add _ _)) fun a =>
      (hs x a).elim (fun a => a.trans_lt (lt_add _ _)) fun a => a.trans_lt h1⟩
  · exact hm
  · exact ⟨nd_add hm.1 he, fun x hx => (gp_add hx).elim (fun a => (hm.2 x a).trans (lt_add _ _)) fun a =>
      (hs x a).elim (fun a => (a.trans ((lt_add V e).le.trans (not_lt.1 h1))).trans_lt (lt_add _ _)) fun a => a.trans_lt (lt_add _ _)⟩

/-! ## The values of a forest -/
abbrev D := (ℕ → T) × (ℕ → T × Bool)
/-- What is seen on level `j` in a child of kind `k`. -/
def mm (j k : ℕ) (d : D) : T × Bool := if k < j then (nil, false) else if k = j then (d.1 j, true) else d.2 j
noncomputable def up (a d : D) (k j : ℕ) : T :=
  if k ≤ j + 1 then put (a.1 j) (ch k (d.1 k)) (mm j k d) else put (a.1 j) (ch (j + 1) (up a d k (j + 1))) (mm j k d)
termination_by k - j
noncomputable def dat : F → D
  | F.nil => (fun _ => nil, fun _ => (nil, false))
  | F.pt S k X => (up (dat S) (dat X) k, fun j => later ((dat S).2 j) (mm j k (dat X)))
noncomputable def v (j : ℕ) (X : F) : T := (dat X).1 j
noncomputable def s (j : ℕ) (X : F) : T × Bool := (dat X).2 j
noncomputable def m (j k : ℕ) (X : F) : T × Bool := mm j k (dat X)
noncomputable def e (j : ℕ) (S : F) (k : ℕ) (X : F) : Ch := if k ≤ j + 1 then ch k (v k X) else ch (j + 1) (v (j + 1) (F.pt S k X))
theorem v_nil (j) : v j F.nil = nil := rfl
theorem s_nil (j) : s j F.nil = (nil, false) := rfl
theorem v_pt (j S k X) : v j (F.pt S k X) = put (v j S) (e j S k X) (m j k X) := by
  change up _ _ _ _ = _
  rw [up]; unfold e; split_ifs <;> rfl
theorem s_pt (j S k X) : s j (F.pt S k X) = later (s j S) (m j k X) := rfl
theorem e_le {j k} (h : k ≤ j + 1) (S X) : e j S k X = ch k (v k X) := if_pos h
theorem e_gt {j k} (h : j + 1 < k) (S X) : e j S k X = ch (j + 1) (v (j + 1) (F.pt S k X)) := if_neg h.not_ge
theorem m_lt {j k} (h : k < j) (X) : m j k X = (nil, false) := if_pos h
theorem m_eq (j X) : m j j X = (v j X, true) := by unfold m mm; rw [if_neg (lt_irrefl _), if_pos rfl]; rfl
theorem m_gt {j k} (h : j < k) (X) : m j k X = s j X := by unfold m mm; rw [if_neg h.not_gt, if_neg h.ne']; rfl
theorem sv (j X) : (s j X).1 ≤ v j X := by
  induction X with
  | nil => exact le_rfl
  | pt S k X ih _ =>
    rw [s_pt, later_fst, v_pt]
    exact max_le (ih.trans (lt_put _ _ _).le) (put_seen _ _ _)
/-- What is seen before does not matter: it is at most `V`. -/
theorem put_later {V e} {a m : T × Bool} (h : a.1 ≤ V) : put V e (later a m) = put V e m := by
  unfold later; split_ifs with q
  · rw [put_le (m := (a.1, false)) h, put_le (q.trans h)]
  · rfl
theorem v_pt' (j S k X) : v j (F.pt S k X) = put (v j S) (e j S k X) (s j (F.pt S k X)) := by rw [v_pt, s_pt, put_later (sv j S)]
/-- Induction on the level from above. -/
theorem lev {p : ℕ → Prop} (k : ℕ) (h : ∀ j, k ≤ j + 1 → p j) (h' : ∀ j, j + 1 < k → p (j + 1) → p j) : ∀ j, p j := by
  have : ∀ d j, k ≤ j + 1 + d → p j := fun d => by
    induction d with
    | zero => exact h
    | succ d ih =>
      intro j q
      rcases Nat.lt_or_ge (j + 1) k with r | r
      exacts [h' j r (ih _ (by omega)), h j r]
  exact fun j => this k j (by omega)
structure Good (X : F) : Prop where
  n : ∀ j, N j (v j X)
  ns : ∀ j, N j (s j X).1
  g : ∀ {j i x}, j < i → Gp j x (v i X) → x ≤ (s j X).1
  gs : ∀ {j i x}, j < i → Gp j x (s i X).1 → x ≤ (s j X).1
theorem nm {X} (h : Good X) (j k) : N j (m j k X).1 := by
  rcases lt_trichotomy k j with q | rfl | q
  · rw [m_lt q]; exact n_nil j
  · rw [m_eq]; exact h.n k
  · rw [m_gt q]; exact h.ns j
theorem gm {X} (h : Good X) {j i k x} (l : j < i) (hx : Gp j x (m i k X).1) : x ≤ (m j k X).1 := by
  rcases lt_trichotomy k i with q | rfl | q
  · rw [m_lt q] at hx; exact hx.elim
  · rw [m_eq] at hx; rw [m_gt l]; exact h.g l hx
  · rw [m_gt q] at hx; rw [m_gt (l.trans q)]; exact h.gs l hx
theorem gk {X} (h : Good X) {j k x} (hx : Gc j x (ch k (v k X))) : x ≤ (m j k X).1 := by
  rcases hx with ⟨rfl, a⟩ | ⟨a, b⟩
  · rw [show x = v k X from a]; change _ ≤ (m k k X).1; rw [m_eq]
  · have a : j < k := a
    rw [m_gt a]; exact h.g a b
theorem good (X) : Good X := by
  induction X with
  | nil => exact ⟨n_nil, n_nil, fun _ h => h.elim, fun _ h => h.elim⟩
  | pt S k X i1 i2 =>
    have gs : ∀ {j i x}, j < i → Gp j x (s i (F.pt S k X)).1 → x ≤ (s j (F.pt S k X)).1 := by
      intro j i x l hx
      rw [s_pt, later_fst] at hx ⊢
      rcases max_choice (s i S).1 (m i k X).1 with q | q <;> rw [q] at hx
      exacts [(i1.gs l hx).trans (le_max_left _ _), (gm i2 l hx).trans (le_max_right _ _)]
    have g : ∀ i j x, j < i → Gp j x (v i (F.pt S k X)) → x ≤ (s j (F.pt S k X)).1 := by
      refine lev k (fun i q => ?_) (fun i q ih => ?_) <;> intro j x l hx <;> rw [v_pt] at hx <;> rw [s_pt, later_fst] <;>
        rcases gp_put hx with hx | hx | hx
      · exact (i1.g l hx).trans (le_max_left _ _)
      · rw [e_le q] at hx; exact (gk i2 hx).trans (le_max_right _ _)
      · exact (gm i2 l hx).trans (le_max_right _ _)
      · exact (i1.g l hx).trans (le_max_left _ _)
      · rw [e_gt q] at hx
        rcases hx with ⟨a, _⟩ | ⟨_, hx⟩
        · have a : i + 1 = j := a
          omega
        · have := ih j x (by omega) hx
          rwa [s_pt, later_fst] at this
      · exact (gm i2 l hx).trans (le_max_right _ _)
    refine ⟨?_, fun j => ?_, fun l => g _ _ _ l, gs⟩
    · refine lev k (fun j q => ?_) (fun j q ih => ?_) <;> rw [v_pt]
      · rw [e_le q]; exact n_put (i1.n j) (i2.n k) (nm i2 j k) fun x hx => .inr (gk i2 hx)
      · rw [e_gt q]
        refine n_put (i1.n j) ih (nm i2 j k) fun x hx => ?_
        rcases hx with ⟨a, _⟩ | ⟨_, hx⟩
        · have a : j + 1 = j := a
          omega
        · have := g (j + 1) j x (by omega) hx
          rw [s_pt, later_fst] at this
          exact (le_max_iff.1 this).imp (fun h => h.trans (sv j S)) id
    · rw [s_pt, later_fst]
      rcases max_choice (s j S).1 (m j k X).1 with q | q <;> rw [q]
      exacts [i1.ns j, nm i2 j k]

/-! ## Limits -/
def M (j : ℕ) (m : T × Bool) (mn : ℕ → T × Bool) : Prop :=
  ((m.2 = false ∨ m.1 = nil) ∧ (∀ n, (mn n).1 = m.1) ∧ (m.1 = nil ∨ ∀ᶠ n in atTop, (mn n).2 = false)) ∨
  (m.2 = true ∧ (∀ n, (mn n).1 < m.1) ∧ ∀ g, N j g → g < m.1 → ∀ᶠ n in atTop, Ov g (mn n))
/-- The terms `t n` rise to `t`, seen by normal terms. -/
structure Lm (j : ℕ) (t : T) (t' : ℕ → T) : Prop where
  lt : ∀ n, t' n < t
  co : ∀ g, N j g → g < t → ∀ᶠ n in atTop, g < t' n
structure Lc (e : Ch) (e' : ℕ → Ch) : Prop where
  lt : ∀ n, e' n < e
  co : ∀ g, Nc g → g < e → ∀ᶠ n in atTop, g < e' n
theorem Lm.ch {k t t'} (h : Lm k t t') : Lc (ch k t) fun n => ch k (t' n) := by
  refine ⟨fun n => ch_lt.2 (.inr ⟨rfl, h.lt n⟩), fun g hg l => ?_⟩
  obtain ⟨⟨k', X⟩, rfl⟩ := toLex.surjective g
  rcases ch_lt.1 l with l | ⟨rfl, q⟩
  · exact .of_forall fun n => ch_lt.2 (.inl l)
  · exact (h.co X hg q).mono fun n h => ch_lt.2 (.inr ⟨rfl, h⟩)
theorem cof_ev {g V e} {e' : ℕ → Ch} (hg : Nd g) (h : g < add V e) (H : ∀ g, Nc g → g < e → ∀ᶠ n in atTop, g < e' n) :
    ∀ᶠ n in atTop, g < add V (e' n) := by
  have := fin_ev (p := fun c n => c < e → c < e' n) g fun c hc => by
    by_cases q : c < e
    · exact (H c (nd_mem hg hc) q).mono fun n h _ => h
    · exact .of_forall fun n h => absurd h q
  exact this.mono fun n h' => cof h h'
theorem m_le {j m mn} (h : M j m mn) (n) : (mn n).1 ≤ m.1 := h.elim (fun h => (h.2.1 n).le) fun h => (h.2.1 n).le
theorem later_ge {a b : T × Bool} (h : b.1 ≤ a.1) : later a b = (a.1, false) := if_pos h
theorem later_lt {a b : T × Bool} (h : a.1 < b.1) : later a b = b := if_neg h.not_ge
theorem m_later {j a m mn} (h : M j m mn) : M j (later a m) fun n => later a (mn n) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left
    rcases le_or_gt m.1 a.1 with q | q
    · have e' : ∀ n, later a (mn n) = (a.1, false) := fun n => later_ge ((h2 n).le.trans q)
      simp [later_ge q, e']
    · have e' : ∀ n, later a (mn n) = mn n := fun n => later_lt (q.trans_le (h2 n).ge)
      simp only [later_lt q, e']; exact ⟨h1, h2, h3⟩
  · rcases le_or_gt m.1 a.1 with q | q
    · left
      have e' : ∀ n, later a (mn n) = (a.1, false) := fun n => later_ge ((h2 n).le.trans q)
      simp [later_ge q, e']
    · right
      rw [later_lt q]
      refine ⟨h1, fun n => by rw [later_fst]; exact max_lt q (h2 n), fun g hg l => (h3 g hg l).mono fun n h => ?_⟩
      rcases le_or_gt (mn n).1 a.1 with r | r
      · simp only [later_ge r]; exact .inr ⟨(h.elim le_of_lt And.left).trans r, rfl⟩
      · simp only [later_lt r]; exact h
theorem not_nil {V : T} {e} {x : T} (h : ¬ x < add V e) (h' : x = nil) : False := h (h' ▸ (nil_le _).trans_lt (lt_add _ _))
theorem put_lim {j V e e' m} {mn : ℕ → T × Bool} (hc : N j m.1) (h : Lc e e') (hm : M j m mn) : Lm j (put V e m) fun n => put V (e' n) (mn n) := by
  obtain ⟨lt, co⟩ := h
  by_cases h1 : m.1 < add V e
  · rw [show put V e m = add V e from if_pos h1]
    exact ⟨fun n => put_down le_rfl (lt n) ((m_le hm n).trans_lt h1), fun g hg l =>
      (cof_ev hg.1 l co).mono fun n h => h.trans_le (put_ge _ _ _)⟩
  have h1' := not_lt.1 h1
  by_cases h2 : m.2 = true ∧ Big e m.1
  · rw [show put V e m = m.1 by unfold put; rw [if_neg h1, if_pos h2]]
    rcases hm with ⟨q, _⟩ | ⟨_, l1, l2⟩
    · rcases q with q | q
      · rw [q] at h2; exact absurd h2.1 (by simp)
      · exact (not_nil h1 q).elim
    · refine ⟨fun n => ?_, fun g hg l => (l2 g hg l).mono fun n h => ov_put h⟩
      unfold put; split_ifs
      · exact (add_mono_right (lt n)).trans_le h1'
      · exact l1 n
      · exact below_big h2.2 (l1 n) (lt n)
  · rw [show put V e m = add m.1 e by unfold put; rw [if_neg h1, if_neg h2]]
    refine ⟨fun n => put_down ((lt_add V e).le.trans h1') (lt n) ((m_le hm n).trans_lt (lt_add _ _)), fun g hg l => ?_⟩
    rcases hm with ⟨q, l1, l2⟩ | ⟨q, l1, l2⟩
    · filter_upwards [cof_ev hg.1 l co, l2.resolve_left (not_nil h1)] with n a b
      exact a.trans_le (put_base' (.inr ⟨(l1 n).ge, b⟩) ((add_mono_right (lt n)).le.trans h1'))
    · have nb : ¬ Big e m.1 := fun b => h2 ⟨q, b⟩
      rw [← cut_add] at l
      filter_upwards [cof_ev hg.1 l co, l2 _ (n0_cut hc) (cut_less nb)] with n a b
      exact a.trans_le (put_base b (cut_big _ _) (lt n))
/-- On all levels. -/
structure RL (X : F) (X' : ℕ → F) : Prop where
  l : ∀ j, Lm j (v j X) fun n => v j (X' n)
  m : ∀ j, M j (s j X) fun n => s j (X' n)
theorem wrap {k X} {X' : ℕ → F} (h : Lm k (v k X) fun n => v k (X' n)) (h' : ∀ j < k, M j (s j X) fun n => s j (X' n)) (P : F) :
    RL (F.pt P k X) fun n => F.pt P k (X' n) := by
  have hm : ∀ j, M j (m j k X) fun n => m j k (X' n) := fun j => by
    rcases lt_trichotomy k j with q | rfl | q
    · simp only [m_lt q]; exact .inl ⟨.inl rfl, fun _ => rfl, .inl rfl⟩
    · simp only [m_eq]; exact .inr ⟨rfl, h.lt, fun g hg l => (h.co g hg l).mono fun n h => .inl h⟩
    · simp only [m_gt q]; exact h' j q
  refine ⟨?_, fun j => m_later (hm j)⟩
  refine lev k (fun j q => ?_) (fun j q ih => ?_) <;> simp only [v_pt]
  · simp only [e_le q]; exact put_lim (nm (good X) j k) h.ch (hm j)
  · simp only [e_gt q]; exact put_lim (nm (good X) j k) ih.ch (hm j)
theorem climb {X : F} {X' : ℕ → F} (h : RL X X') (B : Ctx) : RL (plug B X) fun n => plug B (X' n) := by
  induction B generalizing X X' with
  | nil => exact h
  | cons f B ih => exact ih (wrap (h.l f.2) (fun j _ => h.m j) f.1)

/-! ## A leaf of kind 0: copies -/
theorem rp_cof {g V : T} {d e} (hg : Nd g) (h : g < add V e) (H : ∀ c, Nc c → c < e → c ≤ d) : ∀ᶠ n in atTop, g < rp V d n := by
  have key : ∀ V, g < cn e nil → ∀ᶠ n in atTop, g < rp V d n := by
    intro V h
    refine (eventually_gt_atTop (sz g)).mono fun n hn => rp_small ?_ V n hn
    rcases g.ca with rfl | ⟨f, R, rfl⟩
    · exact fun _ h => h.elim
    · have q : f < e := (cn_lt.1 h).elim id fun h => absurd h.2 (not_lt_nil _)
      rintro c (rfl | hc)
      · exact H _ hg.1 q
      · exact H _ (nd_mem hg.2.2 hc) ((hg.2.1 c hc).trans_lt q)
  induction V using T.ind generalizing g with
  | h => exact key _ h
  | h' f R ih =>
    rcases lt_or_ge f e with q | q
    · rw [add_lt R q] at h; exact key _ h
    · rw [add_ge R q] at h
      by_cases hd : d ≤ f
      · rcases g.ca with rfl | ⟨f', R', rfl⟩
        · exact .of_forall fun n => by rw [rp_cn _ hd]; exact nil_lt _ _
        · rcases cn_lt.1 h with h | ⟨rfl, l⟩
          · exact .of_forall fun n => by rw [rp_cn _ hd]; exact cn_lt.2 (.inl h)
          · refine (ih hg.2.2 l ?_).mono fun n h => by rw [rp_cn _ hd]; exact cn_lt.2 (.inr ⟨rfl, h⟩)
            intro V h
            refine (eventually_gt_atTop (sz R')).mono fun n hn => rp_small ?_ V n hn
            intro c hc
            have := nd_mem hg.2.2 hc
            rcases R'.ca with rfl | ⟨f2, R2, rfl⟩
            · exact hc.elim
            · have q : f2 < e := (cn_lt.1 h).elim id fun h => absurd h.2 (not_lt_nil _)
              rcases hc with rfl | hc
              · exact H _ this q
              · exact H _ this ((hg.2.2.2.1 c hc).trans_lt q)
      · have q' : f < d := not_le.1 hd
        have hs : ∀ c, Mem c g → c ≤ d := by
          have h1 : g < cn d nil := h.trans (cn_lt.2 (.inl q'))
          rcases g.ca with rfl | ⟨f', R', rfl⟩
          · exact fun _ h => h.elim
          · have r : f' < d := (cn_lt.1 h1).elim id fun h => absurd h.2 (not_lt_nil _)
            rintro c (rfl | hc)
            exacts [r.le, (hg.2.1 c hc).trans r.le]
        exact (eventually_gt_atTop (sz g)).mono fun n hn => rp_small hs _ n hn

theorem add_again {V W : T} {e} (h : W < add V e) : add W e ≤ add V e := by
  have key : ∀ {W}, W < cn e nil → add W e ≤ cn e nil := by
    intro W h
    rcases W.ca with rfl | ⟨f, R, rfl⟩
    · exact le_rfl
    · rw [add_lt R ((cn_lt.1 h).elim id fun h => absurd h.2 (not_lt_nil _))]
  induction V using T.ind generalizing W with
  | h => exact key h
  | h' f R ih =>
    rcases lt_or_ge f e with q | q
    · rw [add_lt R q] at h ⊢; exact key h
    · rw [add_ge R q] at h ⊢
      have h0 : cn e nil ≤ cn f (add R e) := cn_le.2 ((eq_or_lt_of_le q).elim (fun h => .inr ⟨h, nil_le _⟩) .inl)
      rcases W.ca with rfl | ⟨f', R', rfl⟩
      · exact h0
      · rcases cn_lt.1 h with h | ⟨rfl, l⟩
        · rcases lt_or_ge f' e with r | r
          · rw [add_lt R' r]; exact h0
          · rw [add_ge R' r]; exact cn_le.2 (.inl h)
        · rw [add_ge R' q]; exact cn_le.2 (.inr ⟨rfl, ih l⟩)
theorem add_same {V W : T} {e} (h : V ≤ W) (h' : W < add V e) : add W e = add V e := le_antisymm (add_again h') (add_mono_left h e)
theorem put_congr {V W e m} (h : add V e = add W e) : put V e m = put W e m := by unfold put; rw [h]
/-- Two children, the second one greater: the same as the second alone. -/
theorem put_put {V e1 e2} {m1 m2 : T × Bool} (h : e1 < e2) : put (put V e1 m1) e2 m2 = put V e2 (later m1 m2) := by
  have hU : m1.1 ≤ put V e1 m1 := put_seen _ _ _
  have cases : (add (put V e1 m1) e2 = add V e2 ∧ m1.1 < add V e2) ∨ (add (put V e1 m1) e2 = add m1.1 e2 ∧ V ≤ m1.1) := by
    unfold put; split_ifs with q r
    · exact .inl ⟨add_add h, q.trans (add_mono_right h)⟩
    · exact .inr ⟨rfl, (lt_add _ _).le.trans (not_lt.1 q)⟩
    · exact .inr ⟨add_add h, (lt_add _ _).le.trans (not_lt.1 q)⟩
  rcases le_or_gt m2.1 m1.1 with q | q
  · rw [later_ge q, put_le (q.trans hU)]
    rcases cases with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] <;> unfold put
    · rw [if_pos b]
    · split_ifs with r t
      · exact add_same b r
      · exact absurd t.1 (by simp)
      · rfl
  · rw [later_lt q]
    rcases cases with ⟨a, _⟩ | ⟨a, b⟩
    · exact put_congr a
    · rw [put_congr a]
      by_cases r : m1.1 < add V e2
      · exact put_congr (add_same b r)
      · have r' : ¬ m2.1 < add V e2 := fun t => r (q.trans t)
        unfold put; rw [if_neg r']
        by_cases t : m2.1 < add m1.1 e2
        · rw [if_pos t, if_neg fun b => absurd (add_le_big b.2 q) t.not_ge, add_same q.le t]
        · rw [if_neg t]
theorem m_nil (j k) : (m j k F.nil).1 = nil := by
  rcases lt_trichotomy k j with q | rfl | q
  · rw [m_lt q]
  · rw [m_eq]; rfl
  · rw [m_gt q]; rfl
theorem v_leaf (j S) : v j (F.pt S 0 F.nil) = add (v j S) o := by
  rw [v_pt, e_le (Nat.zero_le _), put_le (by rw [m_nil]; exact nil_le _)]; rfl
theorem s_leaf (j S k) : s j (F.pt S k F.nil) = ((s j S).1, false) := by
  rw [s_pt, later_ge (by rw [m_nil]; exact nil_le _)]
theorem copy_v {j V} {d d' : Ch} {m m' : T × Bool} {w : ℕ → T} (w0 : w 0 = put V d m) (w1 : ∀ n, w (n + 1) = put (w n) d m)
    (H1 : d < d') (H2 : ∀ g, Nc g → g < d' → g ≤ d) (H3 : m' = (m.1, false) ∨ m' = (add m.1 o, true) ∧ o < d') : Lm j (put V d' m') w := by
  have H4 : m.1 ≤ m'.1 := by rcases H3 with h | ⟨h, _⟩ <;> rw [h]; exact (lt_add _ _).le
  have ks : ∀ n, m.1 ≤ w n := fun n => by
    induction n with
    | zero => rw [w0]; exact put_seen _ _ _
    | succ n ih => rw [w1]; exact ih.trans (lt_put _ _ _).le
  have v0 : ∀ n, w n = rp (put V d m) d n := fun n => by
    induction n with
    | zero => exact w0
    | succ n ih => rw [w1, put_le (ks n), ih]; rfl
  have nb : m'.2 = false ∨ ¬ Big d' m'.1 := by
    rcases H3 with h | ⟨h, h'⟩ <;> rw [h]
    · exact .inl rfl
    · exact .inr fun b => absurd (b _ (mem_self _ _)) h'.not_ge
  obtain ⟨B, hB, hV, hB'⟩ := put_form (V := V) (e := d') nb
  obtain ⟨B', h1, h2⟩ : ∃ B', add B d' = add B' d' ∧ B' ≤ put V d m := by
    rcases hB' with rfl | ⟨rfl, _⟩
    · exact ⟨_, rfl, (lt_put _ _ _).le⟩
    · refine ⟨m.1, ?_, put_seen _ _ _⟩
      rcases H3 with h | ⟨h, h'⟩ <;> rw [h]
      exact add_add h'
  have hK : m.1 < add B d' := by
    rcases hB' with rfl | ⟨rfl, _⟩
    · refine lt_of_not_ge fun q => ?_
      have r : ¬ m'.1 < add B d' := (q.trans H4).not_gt
      have : put B d' m' = add m'.1 d' := by
        unfold put; rw [if_neg r, if_neg fun h => nb.elim (fun n => by rw [n] at h; exact absurd h.1 (by simp)) fun n => n h.2]
      rw [hB] at this; rw [this] at r; exact r (lt_add _ _)
    · exact H4.trans_lt (lt_add _ _)
  rw [hB]
  refine ⟨fun n => ?_, fun g hg l => ?_⟩
  · rw [v0]
    induction n with
    | zero => exact put_down hV H1 hK
    | succ n ih => exact add_below ih H1
  · rw [h1] at l
    refine (rp_cof hg.1 l H2).mono fun n h => ?_
    rw [v0]; exact h.trans_le (rp_mono h2 _ _)
theorem copy_s {j a} {m m' : T × Bool} {w : ℕ → T × Bool} (w0 : w 0 = later a m) (w1 : ∀ n, w (n + 1) = later (w n) m)
    (H3 : m' = (m.1, false) ∨ m' = (add m.1 o, true)) : M j (later a m') w := by
  have s1 : ∀ n, (w n).1 = max a.1 m.1 := fun n => by
    induction n with
    | zero => rw [w0]; exact later_fst _ _
    | succ n ih => rw [w1, later_fst, ih, max_assoc, max_self]
  have s2 : ∀ᶠ n in atTop, (w n).2 = false := by
    refine (eventually_gt_atTop 0).mono fun n hn => ?_
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [w1, later_ge (by rw [s1]; exact le_max_right _ _)]
  rcases H3 with h | h <;> rw [h]
  · refine .inl ⟨.inl ?_, fun n => by rw [s1, later_fst], .inr s2⟩
    unfold later; split_ifs <;> rfl
  · rcases le_or_gt (add m.1 o) a.1 with q | q
    · rw [later_ge (b := (add m.1 o, true)) q]
      exact .inl ⟨.inl rfl, fun n => by rw [s1]; exact max_eq_left ((lt_add _ _).le.trans q), .inr s2⟩
    · rw [later_lt (b := (add m.1 o, true)) q]
      refine .inr ⟨rfl, fun n => by rw [s1]; exact max_lt q (lt_add _ _), fun g _ l => s2.mono fun n h => .inr ⟨?_, h⟩⟩
      rw [s1]; exact (le_of_lt_succ l).trans (le_max_right _ _)
theorem later_later (a m) : later a (later a m) = later a m := by
  rcases le_or_gt m.1 a.1 with q | q
  · rw [later_ge q]; exact later_ge le_rfl
  · rw [later_lt q, later_lt q]
theorem copies (P : F) (p) (S : F) : RL (F.pt P p (F.pt S 0 F.nil)) (rep P p S) := by
  have H3 : ∀ j, m j p (F.pt S 0 F.nil) = ((m j p S).1, false) ∨ p = j ∧ m j p (F.pt S 0 F.nil) = (add (m j p S).1 o, true) := fun j => by
    rcases lt_trichotomy p j with q | rfl | q
    · left; rw [m_lt q, m_lt q]
    · right; rw [m_eq, m_eq, v_leaf]; exact ⟨rfl, rfl⟩
    · left; rw [m_gt q, m_gt q, s_leaf]
  have hs : ∀ j, M j (s j (F.pt P p (F.pt S 0 F.nil))) fun n => s j (rep P p S n) := fun j =>
    copy_s (w := fun n => s j (rep P p S n)) rfl (fun _ => rfl) ((H3 j).imp id And.right)
  refine ⟨?_, hs⟩
  refine lev p (fun j q => ?_) (fun j q ih => ?_)
  · rw [v_pt, e_le q, v_leaf]
    refine copy_v (d := ch p (v p S)) (m := m j p S) (by rw [← e_le q P S, ← v_pt]; rfl) (fun n => by rw [← e_le q (rep P p S n) S, ← v_pt]; rfl)
      (ch_lt.2 (.inr ⟨rfl, lt_add _ _⟩)) (fun g _ h => ?_) ((H3 j).imp id fun h => ⟨h.2, ch_lt.2 ?_⟩)
    · obtain ⟨⟨k, X⟩, rfl⟩ := toLex.surjective g
      rcases ch_lt.1 h with h | ⟨rfl, l⟩
      · exact (ch_lt.2 (.inl h)).le
      · exact (le_of_lt_succ l).lt_or_eq.elim (fun h => (ch_lt.2 (.inr ⟨rfl, h⟩)).le) fun h => by rw [show X = _ from h]
    · rcases Nat.eq_zero_or_pos p with h | h
      · exact .inr ⟨h.symm, (nil_le _).trans_lt (lt_add _ _)⟩
      · exact .inl h
  · have hv : ∀ n, v j (rep P p S n) = put (v j P) (ch (j + 1) (v (j + 1) (rep P p S n))) (s j (rep P p S n)) := fun n => by
      induction n with
      | zero => rw [rep, v_pt', e_gt q]
      | succ n ih =>
        rw [rep, v_pt', e_gt q, ih, put_put (ch_lt.2 (.inr ⟨rfl, by rw [v_pt]; exact lt_put _ _ _⟩)), s_pt, later_later]
    rw [v_pt', e_gt q]
    simp only [hv]
    exact put_lim ((good _).ns j) ih.ch (hs j)

/-! ## A leaf of kind i + 1 -/
def Dn (m m' : T × Bool) : Prop := m'.1 ≤ m.1 ∧ (m.2 = true → m'.1 < m.1 ∨ m.1 = nil)
theorem put_dn {V e e' m m'} (g : e' < e) (h : Dn m m') : put V e' m' < put V e m := by
  by_cases h1 : m.1 < add V e
  · rw [show put V e m = add V e from if_pos h1]; exact put_down le_rfl g (h.1.trans_lt h1)
  have h1' := not_lt.1 h1
  by_cases h2 : m.2 = true ∧ Big e m.1
  · rw [show put V e m = m.1 by unfold put; rw [if_neg h1, if_pos h2]]
    have l := (h.2 h2.1).resolve_right (not_nil h1)
    unfold put; split_ifs
    · exact (add_mono_right g).trans_le h1'
    · exact l
    · exact below_big h2.2 l g
  · rw [show put V e m = add m.1 e by unfold put; rw [if_neg h1, if_neg h2]]
    exact put_down ((lt_add V e).le.trans h1') g (h.1.trans_lt (lt_add _ _))
theorem dn_later {a m m'} (h : Dn m m') : Dn (later a m) (later a m') := by
  refine ⟨by rw [later_fst, later_fst]; exact max_le_max_left _ h.1, fun q => ?_⟩
  rcases le_or_gt m.1 a.1 with r | r
  · rw [later_ge r] at q; exact absurd q (by simp)
  · rw [later_lt r] at q ⊢
    exact (h.2 q).imp (fun h => by rw [later_fst]; exact max_lt r h) id
/-- From level `t` on, `Y` lies below `X`. -/
def Bl (t : ℕ) (X Y : F) : Prop := ∀ j, t ≤ j → v j Y < v j X ∧ Dn (s j X) (s j Y)
theorem bl_wrap {t k X Y} (h : Bl t X Y) (q : t ≤ k) (P) : Bl t (F.pt P k X) (F.pt P k Y) := by
  have hm : ∀ j, t ≤ j → Dn (m j k X) (m j k Y) := fun j hj => by
    rcases lt_trichotomy k j with q | rfl | q
    · rw [m_lt q, m_lt q]; exact ⟨le_rfl, fun h => absurd h (by simp)⟩
    · rw [m_eq, m_eq]; exact ⟨(h k hj).1.le, fun _ => .inl (h k hj).1⟩
    · rw [m_gt q, m_gt q]; exact (h j hj).2
  have hv : ∀ j, t ≤ j → v j (F.pt P k Y) < v j (F.pt P k X) := by
    refine lev k (fun j r hj => ?_) (fun j r ih hj => ?_) <;> rw [v_pt, v_pt]
    · rw [e_le r, e_le r]; exact put_dn (ch_lt.2 (.inr ⟨rfl, (h k q).1⟩)) (hm j hj)
    · rw [e_gt r, e_gt r]; exact put_dn (ch_lt.2 (.inr ⟨rfl, ih (by omega)⟩)) (hm j hj)
  exact fun j hj => ⟨hv j hj, dn_later (hm j hj)⟩
theorem bl_chain {t X Y} (h : Bl t X Y) {A : Ctx} (hA : ∀ f ∈ A, t ≤ f.2) : Bl t (plug A X) (plug A Y) := by
  induction A generalizing X Y with
  | nil => exact h
  | cons f A ih => exact ih (bl_wrap h (hA f (by simp)) f.1) fun f hf => hA f (by simp [hf])
theorem bl_zero (S k) : Bl 0 (F.pt S k F.nil) S := fun j _ =>
  ⟨by rw [v_pt]; exact lt_put _ _ _, by rw [s_leaf]; exact ⟨le_rfl, fun h => absurd h (by simp)⟩⟩
theorem bl_base (S i Z) : Bl (i + 1) (F.pt S (i + 1) F.nil) (F.pt S i Z) := fun j hj => by
  have a : Dn (m j (i + 1) F.nil) (m j i Z) := by rw [m_lt (by omega : i < j)]; exact ⟨nil_le _, fun _ => .inr (m_nil _ _)⟩
  refine ⟨?_, dn_later a⟩
  rw [v_pt, v_pt, e_le (by omega), e_le (by omega)]
  exact put_dn (ch_lt.2 (.inl (Nat.lt_succ_self i))) a

/-- All that is seen in `g` on level `i` is below `b`. -/
def Pb (i : ℕ) (b g : T) : Prop := ∀ x, Gp i x g → x < b
def SR (i : ℕ) (b : T) (m m' : T × Bool) : Prop :=
  ((m.2 = false ∨ m.1 = nil) ∧ m'.1 = m.1 ∧ (m'.2 = false ∨ m.1 = nil)) ∨ (m.2 = true ∧ ∀ g, Pb i b g → g < m.1 → g < m'.1)
theorem put_co {i b V e e' m m'} (g : e' < e) (hc : ∀ c, (∀ x, Gc i x c → x < b) → c < e → c < e') (h : SR i b m m') (hb : Pb i b m.1) :
    ∀ g, Pb i b g → g < put V e m → g < put V e' m' := by
  intro x hx l
  have co : ∀ V, x < add V e → x < add V e' := fun V l => cof l fun c hm => hc c fun y hy => hx y (gp_mem hm hy)
  by_cases h1 : m.1 < add V e
  · rw [show put V e m = add V e from if_pos h1] at l; exact (co V l).trans_le (put_ge _ _ _)
  have h1' := not_lt.1 h1
  by_cases h2 : m.2 = true ∧ Big e m.1
  · rw [show put V e m = m.1 by unfold put; rw [if_neg h1, if_pos h2]] at l
    rcases h with ⟨q | q, _⟩ | ⟨_, h⟩
    · rw [q] at h2; exact absurd h2.1 (by simp)
    · exact (not_nil h1 q).elim
    · exact (h x hx l).trans_le (put_seen _ _ _)
  · rw [show put V e m = add m.1 e by unfold put; rw [if_neg h1, if_neg h2]] at l
    rcases h with ⟨_, q, r⟩ | ⟨q, h⟩
    · exact (co _ l).trans_le (put_base' (.inr ⟨q.ge, r.resolve_right (not_nil h1)⟩) ((add_mono_right g).le.trans h1'))
    · rw [← cut_add] at l
      exact (co _ l).trans_le (put_base (.inl (h _ (fun x hx => hb x (gp_cut hx)) (cut_less fun b => h2 ⟨q, b⟩))) (cut_big _ _) g)
theorem sr_later {i b a m m'} (h : SR i b m m') (d : Dn m m') : SR i b (later a m) (later a m') := by
  rcases le_or_gt m.1 a.1 with q | q
  · rw [later_ge q, later_ge (d.1.trans q)]; exact .inl ⟨.inl rfl, rfl, .inl rfl⟩
  · rw [later_lt q]
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · rw [later_lt (q.trans_le h2.ge)]; exact .inl ⟨h1, h2, h3⟩
    · exact .inr ⟨h1, fun g hg l => by rw [later_fst]; exact (h2 g hg l).trans_le (le_max_right _ _)⟩
def Co (i : ℕ) (b : T) (X Y : F) : Prop := ∀ l, i < l → (∀ g, Pb i b g → g < v l X → g < v l Y) ∧ SR i b (s l X) (s l Y)
theorem co_ch {i b k X Y} (hk : i < k) (h : ∀ g, Pb i b g → g < v k X → g < v k Y) :
    ∀ c, (∀ x, Gc i x c → x < b) → c < ch k (v k X) → c < ch k (v k Y) := by
  intro c hc l
  obtain ⟨⟨k', x⟩, rfl⟩ := toLex.surjective c
  rcases ch_lt.1 l with l | ⟨rfl, l'⟩
  · exact ch_lt.2 (.inl l)
  · exact ch_lt.2 (.inr ⟨rfl, h x (fun y hy => hc y (.inr ⟨hk, hy⟩)) l'⟩)
theorem co_wrap {i b k X Y} (h : Co i b X Y) (d : Bl (i + 1) X Y) (hk : i < k) (P) (hb : (s i (F.pt P k X)).1 < b) :
    Co i b (F.pt P k X) (F.pt P k Y) := by
  have hb' : (m i k X).1 < b := by rw [s_pt, later_fst] at hb; exact (le_max_right _ _).trans_lt hb
  have hm : ∀ l, i < l → SR i b (m l k X) (m l k Y) := fun l hl => by
    rcases lt_trichotomy k l with q | rfl | q
    · rw [m_lt q, m_lt q]; exact .inl ⟨.inl rfl, rfl, .inl rfl⟩
    · rw [m_eq, m_eq]; exact .inr ⟨rfl, (h k hl).1⟩
    · rw [m_gt q, m_gt q]; exact (h l hl).2
  have dm : ∀ l, i < l → Dn (m l k X) (m l k Y) := fun l hl => by
    rcases lt_trichotomy k l with q | rfl | q
    · rw [m_lt q, m_lt q]; exact ⟨le_rfl, fun h => absurd h (by simp)⟩
    · rw [m_eq, m_eq]; exact ⟨(d k hl).1.le, fun _ => .inl (d k hl).1⟩
    · rw [m_gt q, m_gt q]; exact (d l hl).2
  have hp : ∀ l, i < l → Pb i b (m l k X).1 := fun l hl x hx => (gm (good X) hl hx).trans_lt hb'
  have dw := bl_wrap d (show i + 1 ≤ k from hk) P
  have hv : ∀ l, i < l → ∀ g, Pb i b g → g < v l (F.pt P k X) → g < v l (F.pt P k Y) := by
    refine lev k (fun l q hl => ?_) (fun l q ih hl => ?_) <;> rw [v_pt, v_pt]
    · rw [e_le q, e_le q]
      exact put_co (ch_lt.2 (.inr ⟨rfl, (d k hk).1⟩)) (co_ch hk (h k hk).1) (hm l hl) (hp l hl)
    · rw [e_gt q, e_gt q]
      exact put_co (ch_lt.2 (.inr ⟨rfl, (dw (l + 1) (by omega)).1⟩)) (co_ch (by omega) (ih (by omega))) (hm l hl) (hp l hl)
  exact fun l hl => ⟨hv l hl, sr_later (hm l hl) (dm l hl)⟩
theorem co_leaf (i) (b : T) : ∀ c, (∀ x, Gc i x c → x < b) → c < ch (i + 1) (v (i + 1) F.nil) → c < ch i b := by
  intro c hc l
  obtain ⟨⟨k, x⟩, rfl⟩ := toLex.surjective c
  rcases ch_lt.1 l with l | ⟨_, l⟩
  · rcases (Nat.lt_succ_iff.1 l).lt_or_eq with l | rfl
    · exact ch_lt.2 (.inl l)
    · exact ch_lt.2 (.inr ⟨rfl, hc x (.inl ⟨rfl, rfl⟩)⟩)
  · exact absurd l (not_lt_nil _)
theorem co_base (S i Z) : Co i (v i Z) (F.pt S (i + 1) F.nil) (F.pt S i Z) := fun l hl => by
  have a : SR i (v i Z) (m l (i + 1) F.nil) (m l i Z) := by
    rw [m_lt hl]; exact .inl ⟨.inr (m_nil _ _), (m_nil _ _).symm, .inl rfl⟩
  have d : Dn (m l (i + 1) F.nil) (m l i Z) := by rw [m_lt hl]; exact ⟨nil_le _, fun _ => .inr (m_nil _ _)⟩
  refine ⟨?_, sr_later a d⟩
  rw [v_pt, v_pt, e_le (by omega), e_le (by omega)]
  exact put_co (ch_lt.2 (.inl (Nat.lt_succ_self i))) (co_leaf i _) a (by rw [m_nil]; exact fun _ h => h.elim)
/-- What is seen on level `j` in the row with the leaf (`m`) and with a child in its place in which `c` is seen (`m'`). -/
def Sq (c : T) (m m' : T × Bool) : Prop :=
  (m.2 = false ∨ m.1 = nil) ∧ m'.1 = max m.1 c ∧ (c ≤ m.1 → m'.2 = false ∨ m.1 = nil)
theorem sq_later {c a m m'} (h : Sq c m m') : Sq c (later a m) (later a m') := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, by rw [later_fst, later_fst, h2, max_assoc], fun q => ?_⟩
  · rcases le_or_gt m.1 a.1 with r | r
    · rw [later_ge r]; exact .inl rfl
    · rw [later_lt r]; exact h1
  · rcases le_or_gt m'.1 a.1 with r | r
    · rw [later_ge r]; exact .inl rfl
    · have r2 : a.1 < m.1 := by
        by_contra t
        rw [later_fst, max_eq_left (not_lt.1 t)] at q
        rw [h2] at r; exact absurd (max_le (not_lt.1 t) q) r.not_ge
      rw [later_lt r, later_lt r2]
      rw [later_lt r2] at q; exact h3 q
theorem sq_chain {j i S Z} (hj : j ≤ i) {A : Ctx} (hA : ∀ f ∈ A, i + 1 ≤ f.2) :
    Sq (m j i Z).1 (s j (plug A (F.pt S (i + 1) F.nil))) (s j (plug A (F.pt S i Z))) := by
  have : ∀ {X Y}, Sq (m j i Z).1 (s j X) (s j Y) → Sq (m j i Z).1 (s j (plug A X)) (s j (plug A Y)) := by
    induction A with
    | nil => exact id
    | cons f A ih =>
      intro X Y h
      refine ih (fun f hf => hA f (by simp [hf])) ?_
      have hj : j < f.2 := by have := hA f (by simp)
                              omega
      change Sq _ (s j (F.pt f.1 f.2 X)) (s j (F.pt f.1 f.2 Y))
      rw [s_pt, s_pt, m_gt hj X, m_gt hj Y]; exact sq_later h
  refine this ?_
  rw [s_leaf, s_pt]
  refine ⟨.inl rfl, later_fst _ _, fun q => .inl ?_⟩
  rw [later_ge (show (m j i Z).1 ≤ (s j S).1 from q)]
theorem s0_chain {j i S} (hj : j ≤ i) {A : Ctx} (hA : ∀ f ∈ A, i + 1 ≤ f.2) :
    (s j (plug A S)).1 = (s j (plug A (F.pt S (i + 1) F.nil))).1 := by
  have : ∀ {X Y}, (s j X).1 = (s j Y).1 → (s j (plug A X)).1 = (s j (plug A Y)).1 := by
    induction A with
    | nil => exact id
    | cons f A ih =>
      intro X Y h
      refine ih (fun f hf => hA f (by simp [hf])) ?_
      have := hA f (by simp)
      rw [s_pt, s_pt, m_gt (by omega), m_gt (by omega), later_fst, later_fst, h]
  refine this ?_
  rw [s_leaf]
theorem co_chain {i S Z} {A : Ctx} (hA : ∀ f ∈ A, i + 1 ≤ f.2) (hb : (s i (plug A (F.pt S (i + 1) F.nil))).1 < v i Z) :
    Co i (v i Z) (plug A (F.pt S (i + 1) F.nil)) (plug A (F.pt S i Z)) := by
  induction A using List.reverseRecOn with
  | nil => exact co_base S i Z
  | append_singleton A f ih =>
    obtain ⟨P, k⟩ := f
    have hk : i < k := hA (P, k) (by simp)
    have hA' : ∀ f ∈ A, i + 1 ≤ f.2 := fun f hf => hA f (by simp [hf])
    rw [plug_app] at hb
    rw [plug_app, plug_app]
    refine co_wrap (ih hA' ?_) (bl_chain (bl_base S i Z) hA') hk P hb
    change (s i (F.pt P k _)).1 < _ at hb
    rw [s_pt, later_fst, m_gt hk] at hb
    exact (le_max_right _ _).trans_lt hb
/-- The last child on level `i`. -/
theorem tops {i S Z} {A : Ctx} (hA : ∀ f ∈ A, i + 1 ≤ f.2) : ∃ V e e',
    v i (plug A (F.pt S (i + 1) F.nil)) = put V e (s i (plug A (F.pt S (i + 1) F.nil))) ∧ v i (plug A (F.pt S i Z)) = put V e' (s i (plug A (F.pt S i Z))) ∧
    e' < e ∧ ((s i (plug A (F.pt S (i + 1) F.nil))).1 < v i Z → ∀ c, (∀ x, Gc i x c → x < v i Z) → c < e → c < e') := by
  rcases List.eq_nil_or_concat A with rfl | ⟨A, ⟨P, k⟩, rfl⟩
  · refine ⟨v i S, ch (i + 1) (v (i + 1) F.nil), ch i (v i Z), ?_, ?_, ch_lt.2 (.inl (Nat.lt_succ_self i)), fun _ => co_leaf i _⟩
    · change v i (F.pt _ _ _) = _; rw [v_pt', e_le le_rfl]; rfl
    · change v i (F.pt _ _ _) = _; rw [v_pt', e_le (Nat.le_succ i)]; rfl
  · rw [List.concat_eq_append] at hA ⊢
    have hk : i < k := hA (P, k) (by simp)
    have hA' : ∀ f ∈ A, i + 1 ≤ f.2 := fun f hf => hA f (by simp [hf])
    have b := bl_chain (bl_base S i Z) hA
    have b' := bl_chain (bl_base S i Z) hA'
    have c := fun hb => co_chain (S := S) (Z := Z) hA hb
    have c' := fun hb => co_chain (S := S) (Z := Z) hA' hb
    simp only [plug_app] at b c ⊢
    change ∃ V e e', v i (F.pt P k _) = put V e (s i (F.pt P k _)) ∧ v i (F.pt P k _) = put V e' (s i (F.pt P k _)) ∧ e' < e ∧ _
    rw [v_pt', v_pt']
    refine ⟨_, _, _, rfl, rfl, ?_⟩
    rcases (Nat.succ_le_of_lt hk).lt_or_eq with q | rfl
    · rw [e_gt q, e_gt q]
      exact ⟨ch_lt.2 (.inr ⟨rfl, (b (i + 1) le_rfl).1⟩), fun hb => co_ch (Nat.lt_succ_self i) (c hb (i + 1) (Nat.lt_succ_self i)).1⟩
    · rw [e_le le_rfl, e_le le_rfl]
      refine ⟨ch_lt.2 (.inr ⟨rfl, (b' (i + 1) le_rfl).1⟩), fun hb => co_ch (Nat.lt_succ_self i) (c' ?_ (i + 1) (Nat.lt_succ_self i)).1⟩
      change (s i (F.pt P _ _)).1 < _ at hb
      rw [s_pt, later_fst, m_gt hk] at hb
      exact (le_max_right _ _).trans_lt hb
/-- A term with smaller parts goes below, the row with `Z` in the place of the leaf stays below. -/
theorem level_i {i S Z} {A : Ctx} (hA : ∀ f ∈ A, i + 1 ≤ f.2) :
    (v i Z < v i (plug A (F.pt S (i + 1) F.nil)) → v i (plug A (F.pt S i Z)) < v i (plug A (F.pt S (i + 1) F.nil))) ∧
    ((s i (plug A (F.pt S (i + 1) F.nil))).1 < v i Z → ∀ g, Pb i (v i Z) g → g < v i (plug A (F.pt S (i + 1) F.nil)) → g < v i (plug A (F.pt S i Z))) := by
  obtain ⟨V, e, e', h1, h2, g, h3⟩ := tops (S := S) (Z := Z) hA
  obtain ⟨q1, q2, _⟩ := sq_chain (S := S) (Z := Z) (le_refl i) hA
  rw [m_eq] at q2
  rw [h1, h2]
  set m := s i (plug A (F.pt S (i + 1) F.nil))
  set m' := s i (plug A (F.pt S i Z))
  have hm : m.1 < put V e m := q1.elim (put_seen' _ _) fun h => by rw [h]; exact (nil_le _).trans_lt (lt_put _ _ _)
  obtain ⟨B, hB, hV, hB'⟩ : ∃ B, put V e m = add B e ∧ V ≤ B ∧ (B = V ∨ B = m.1 ∧ add V e ≤ B) := by
    rcases q1 with q | q
    · exact put_form (.inl q)
    · exact ⟨V, put_le (by rw [q]; exact nil_le _), le_rfl, .inl rfl⟩
  rw [hB] at hm ⊢
  refine ⟨fun hb => put_down hV g (by rw [q2]; exact max_lt hm hb), fun hb x hx l => ?_⟩
  have co : x < add B e' := cof l fun c hc => h3 hb c fun y hy => hx y (gp_mem hc hy)
  refine co.trans_le ?_
  rcases hB' with rfl | ⟨rfl, r⟩
  · exact put_ge _ _ _
  · exact put_base' (.inl (by rw [q2]; exact lt_max_of_lt_right hb)) ((add_mono_right g).le.trans r)
theorem ev_shift {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p (n + 1)) : ∀ᶠ n in atTop, p n := by
  obtain ⟨n, h⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨n + 1, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  exact h k (by omega)
section go
variable {i : ℕ} (S : F) {A : Ctx} (hA : ∀ f ∈ A, i + 1 ≤ f.2)
include hA
theorem go_i : Lm i (v i (plug A (F.pt S (i + 1) F.nil))) fun n => v i (plug A (it S i A n)) := by
  set X := plug A (F.pt S (i + 1) F.nil) with hX
  set b : ℕ → T := fun n => v i (plug A (it S i A n)) with hb
  have L : ∀ n, _ := fun n => level_i (S := S) (Z := plug A (it S i A n)) hA
  have Q : ∀ n, _ := fun n => sq_chain (S := S) (Z := plug A (it S i A n)) (le_refl i) hA
  have lt : ∀ n, b n < v i X := fun n => by
    induction n with
    | zero => exact (bl_chain (bl_zero S (i + 1)) (fun _ _ => Nat.zero_le _) i (Nat.zero_le _)).1
    | succ n ih => exact (L n).1 ih
  have K0 : (s i X).1 ≤ b 0 := (s0_chain (S := S) (le_refl i) hA).ge.trans (sv i (plug A S))
  have K1 : (s i X).1 < b 1 := by
    obtain ⟨_, q2, q3⟩ := Q 0
    rw [m_eq] at q2 q3
    have r : max (s i X).1 (b 0) ≤ b 1 := q2 ▸ sv i (plug A (it S i A 1))
    rcases K0.lt_or_eq with q | q
    · exact q.trans_le ((le_max_right _ _).trans r)
    · obtain ⟨V, e, e', _, h2, _⟩ := tops (S := S) (Z := plug A (it S i A 0)) hA
      have h2 : b 1 = _ := h2
      rcases q3 q.ge with t | t
      · refine lt_of_le_of_lt ?_ (h2 ▸ put_seen' V e' t)
        exact (le_max_left _ _).trans q2.ge
      · rw [h2]; exact (show (s i X).1 = nil from t) ▸ (nil_le _).trans_lt (lt_put _ _ _)
  have up : ∀ n, (s i X).1 < b (n + 1) ∧ b (n + 1) < b (n + 2) := fun n => by
    induction n with
    | zero => exact ⟨K1, (L 1).2 K1 _ ((good _).n i).2 (lt 1)⟩
    | succ n ih => exact ⟨ih.1.trans ih.2, (L (n + 2)).2 (ih.1.trans ih.2) _ ((good _).n i).2 (lt (n + 2))⟩
  have mono : StrictMono fun n => b (n + 1) := strictMono_nat_of_lt_succ fun n => (up n).2
  refine ⟨lt, fun g => ?_⟩
  induction hs : sz g using Nat.strong_induction_on generalizing g with
  | _ t ih =>
    intro hg l
    have := gp_ev (j := i) (p := fun x n => x < b n) g fun x hx =>
      ih (sz x) (hs ▸ sz_part hx) x rfl (n_part hg.1 hx) ((hg.2 x hx).trans l)
    obtain ⟨n, hn, h1⟩ := (this.and (eventually_ge_atTop 1)).exists
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    refine (eventually_ge_atTop (n + 2)).mono fun k hk => ?_
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    exact ((L (n + 1)).2 (up n).1 g hn l).trans_le (mono.monotone (show n + 1 ≤ k by omega))
theorem go_s {j} (hj : j < i) : M j (s j (plug A (F.pt S (i + 1) F.nil))) fun n => s j (plug A (it S i A n)) := by
  have Q : ∀ n, _ := fun n => sq_chain (S := S) (Z := plug A (it S i A n)) hj.le hA
  have h1 : ∀ n, (s j (plug A (it S i A n))).1 = (s j (plug A (F.pt S (i + 1) F.nil))).1 := fun n => by
    induction n with
    | zero => exact s0_chain hj.le hA
    | succ n ih =>
      have := (Q n).2.1
      rw [m_gt hj, ih, max_self] at this
      exact this
  refine .inl ⟨(Q 0).1, h1, ?_⟩
  by_cases h : (s j (plug A (F.pt S (i + 1) F.nil))).1 = nil
  · exact .inl h
  · refine .inr (ev_shift (.of_forall fun n => ?_))
    have := (Q n).2.2 (by rw [m_gt hj, h1])
    exact this.resolve_right h
theorem go_l : ∀ d j, j + d = i → Lm j (v j (plug A (F.pt S (i + 1) F.nil))) fun n => v j (plug A (it S i A n)) := by
  intro d
  induction d with
  | zero => rintro j rfl; exact go_i S hA
  | succ d ih =>
    intro j hj
    have h := ih (j + 1) (by omega)
    have hs := go_s S hA (show j < i by omega)
    have hs' : M j (s j (plug A (F.pt S (i + 1) F.nil))) fun n => s j (plug A (it S i A (n + 1))) := by
      rcases hs with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · exact .inl ⟨a, fun n => b (n + 1), c.imp id fun c => (tendsto_add_atTop_nat 1).eventually c⟩
      · exact .inr ⟨a, fun n => b (n + 1), fun g hg l => (tendsto_add_atTop_nat 1).eventually (c g hg l)⟩
    have h' : Lm (j + 1) (v (j + 1) (plug A (F.pt S (i + 1) F.nil))) fun n => v (j + 1) (plug A (it S i A (n + 1))) :=
      ⟨fun n => h.lt (n + 1), fun g hg l => (tendsto_add_atTop_nat 1).eventually (h.co g hg l)⟩
    obtain ⟨V, e', hc, h1, h2⟩ : ∃ V, ∃ e' : ℕ → Ch, Lc (ch (j + 1) (v (j + 1) (plug A (F.pt S (i + 1) F.nil)))) e' ∧
        v j (plug A (F.pt S (i + 1) F.nil)) = put V (ch (j + 1) (v (j + 1) (plug A (F.pt S (i + 1) F.nil)))) (s j (plug A (F.pt S (i + 1) F.nil))) ∧
        ∀ n, v j (plug A (it S i A (n + 1))) = put V (e' n) (s j (plug A (it S i A (n + 1)))) := by
      rcases List.eq_nil_or_concat A with rfl | ⟨A, ⟨P, k⟩, rfl⟩
      · rcases (show j + 1 ≤ i by omega).lt_or_eq with q | q
        · refine ⟨v j S, _, h'.ch, ?_, fun n => ?_⟩
          · change v j (F.pt _ _ _) = _; rw [v_pt', e_gt (by omega)]; rfl
          · change v j (F.pt _ _ _) = _; rw [v_pt', e_gt q]; rfl
        · subst q
          refine ⟨v j S, _, h.ch, ?_, fun n => ?_⟩
          · change v j (F.pt _ _ _) = _; rw [v_pt', e_gt (by omega)]; rfl
          · change v j (F.pt _ _ _) = _; rw [v_pt', e_le le_rfl]; rfl
      · rw [List.concat_eq_append] at *
        have hk : i < k := hA (P, k) (by simp)
        refine ⟨v j P, _, h'.ch, ?_, fun n => ?_⟩ <;> simp only [plug_app] <;> change v j (F.pt P k _) = _ <;> rw [v_pt', e_gt (by omega)] <;> rfl
    have r := put_lim (V := V) ((good _).ns j) hc hs'
    rw [← h1] at r
    simp only [← h2] at r
    refine ⟨fun n => ?_, fun g hg l => ev_shift (r.co g hg l)⟩
    cases n with
    | zero => exact (bl_chain (bl_zero S (i + 1)) (fun _ _ => Nat.zero_le _) j (Nat.zero_le _)).1
    | succ n => exact r.lt n
end go

/-! ## The order of the ranks -/
open RoadFootWords (Z z_plug z_swap Same Called)
noncomputable def key (w : F) : T := v 1 w
theorem main {w u : F} (h : Step (Max Set.univ) w u) (hz : Z w) :
    key u < key w ∧ ∀ g, N 1 g → g < key w → ∃ v, Step (Max Set.univ) w v ∧ g ≤ key v := by
  cases h with
  | top =>
    rw [key, key, v_leaf]
    exact ⟨lt_add _ _, fun g _ l => ⟨u, .top u, le_of_lt_succ l⟩⟩
  | zero P j B S k =>
    have r := (climb (copies P j S) B).l 1
    refine ⟨r.lt k, fun g hg l => ?_⟩
    obtain ⟨n, h⟩ := (r.co g hg l).exists
    exact ⟨_, .zero P j B S n, h.le⟩
  | go A B S i k h =>
    obtain ⟨hA, hB⟩ := h.2 trivial
    cases B with
    | nil =>
      exfalso
      rw [List.append_nil] at hz
      rcases List.eq_nil_or_concat A with rfl | ⟨A, ⟨P, k⟩, rfl⟩
      · exact absurd hz.1 (by simp)
      · rw [List.concat_eq_append, z_plug] at hz
        have := hA (P, k) (by simp)
        simp only at this; omega
    | cons f B =>
      obtain ⟨P, q⟩ := f
      have hq : q ≤ i := by have := hB _ _ rfl; simp only at this; omega
      have r := (climb (wrap (go_l S hA (i - q) q (by omega)) (fun j hj => go_s S hA (by omega)) P) B).l 1
      refine ⟨by rw [key, key, plug_app, plug_app]; exact r.lt k, fun g hg l => ?_⟩
      rw [key, plug_app] at l
      obtain ⟨n, h'⟩ := (r.co g hg l).exists
      exact ⟨plug (A ++ (P, q) :: B) (it S i A n), .go A ((P, q) :: B) S i n h, by rw [key, plug_app]; exact h'.le⟩
theorem le_rank {w} (hz : Z w) : ∀ {w'}, Z w' → key w ≤ key w' → (ends w).rank ≤ (ends w').rank := by
  generalize ha : ends w = a
  clear ha
  induction a with
  | intro w a ih =>
    intro w' hz' h
    rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt ?_
    have l := (main s hz).1.trans_le h
    have ne : w' ≠ F.nil := by rintro rfl; exact not_lt_nil _ l
    obtain ⟨u, su⟩ := ex_step ne
    obtain ⟨v', s', l'⟩ := (main su hz').2 _ ((good v).n 1) l
    exact (ih v s (z_step s hz) (z_step s' hz') l').trans_lt (Acc.rank_lt_of_rel (ends w') s')
/-- **The order of the ranks**, all kinds, no bound on the reach, the points of the lowest row of kind 0: the ranks are ordered as the values `key`,
read child by child from the left, kind first, then contents, a beginning is smaller. -/
theorem rank_le_iff {w w'} (hz : Z w) (hz' : Z w') : (ends w).rank ≤ (ends w').rank ↔ key w ≤ key w' := by
  refine ⟨fun h => ?_, le_rank hz hz'⟩
  by_contra c
  have c := not_le.1 c
  have ne : w ≠ F.nil := by rintro rfl; exact not_lt_nil _ c
  obtain ⟨u, su⟩ := ex_step ne
  obtain ⟨v, s, l⟩ := (main su hz).2 _ ((good w').n 1) c
  exact absurd ((le_rank hz' (z_step s hz) l).trans_lt (Acc.rank_lt_of_rel (ends w) s)) h.not_gt
theorem rank_eq_iff {w w'} (hz : Z w) (hz' : Z w') : (ends w).rank = (ends w').rank ↔ key w = key w' := by
  rw [le_antisymm_iff, le_antisymm_iff, rank_le_iff hz hz', rank_le_iff hz' hz]
/-- **The same for words**: `RoadFootWords.call` without limits, any two words that begin with 0; `X`, `X'` are their forests (`ex_forest`). -/
theorem word_le_iff {w w' X X'} (h : Same w X) (h' : Same w' X') (a : Acc (Called fun _ => none) w) (a' : Acc (Called fun _ => none) w') :
    a.rank ≤ a'.rank ↔ key X ≤ key X' := by
  rw [word_rank h a, word_rank h' a', rank_le_iff h.2.2 h'.2.2]

#print axioms rank_le_iff
#print axioms word_le_iff
end LogicUnity.CrossRepo.RoadFootRowAll
