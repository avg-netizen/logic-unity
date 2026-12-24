import LogicUnity.CrossRepo.RoadMixedRowsForest
import LogicUnity.CrossRepo.RoadFiniteProofAudOrder

/-!
# Covering of canonical Mixed tapes by a map of row positions, part 3: the forest of an expression, and Theorem 1 on forests

`cE e`: the content of the expression e; `KA j a b s`: what is below the first row of the piece of a move. The level is read from the number of the rows c.
**`le_of_inc`**: if the content of e goes into that of e' and both are reduced and sorted, then e ≤ e' in the order of the library.
For the links, `nt` sums powers of ω along the forest; `nt_le` needs no order of the summands.
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.MixedRows
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open GeminiFiniteProofL2 (cmpCnf cmpCnf_cons_cons CmpPreorder ChainSorted HereditarilySorted HereditarilySortedSum)
open LogicUnity.CrossRepo.RoadFiniteProof.Aud (Red RedSum)
open Frt

/-- n copies of a forest. -/
def rep (F : Frt) : ℕ → Frt | 0 => .nil | n+1 => F ++ rep F n
/-- The links of a notation. -/
def lk : ONote → Frt | .zero => .nil | .oadd a n b => rep (.cons .n (lk a) .nil) n ++ lk b
def pad : ℕ → Frt
  | 0 => .cons .n .nil (.cons .b .nil (.cons .n .nil (.cons .c .nil (.cons .n .nil .nil))))
  | k+1 => pad k ++ .cons .c .nil (.cons .n .nil (.cons .b .nil (.cons .n .nil (.cons .c .nil (.cons .n .nil .nil)))))
/-- The four rows after the first one. -/
def fp : Frt := .cons .a (.cons .b (.cons .g .nil (.cons .nb .nil .nil)) .nil) .nil
mutual
  def pc : Expr → Frt
    | .seed => .nil
    | .move j a b s => pc a ++ .cons .a (pad j ++ .cons .nc (fp ++ pc a) (.cons .nb (fp ++ pc b) (bl j s))) .nil
  def bl (j : ℕ) : Cnf → Frt
    | [] => .nil
    | (none, f) :: s => .cons .k (pad j ++ .cons .n (fp ++ .nil) (lk f.val)) (bl j s)
    | (some u, f) :: s => .cons .k (pad j ++ .cons .n (fp ++ pc u) (lk f.val)) (bl j s)
end
def cE (e : Expr) : Frt := fp ++ pc e
def KA (j : ℕ) (a b : Expr) (s : Cnf) : Frt := pad j ++ .cons .nc (cE a) (.cons .nb (cE b) (bl j s))
theorem pc_move (j : ℕ) (a b : Expr) (s : Cnf) : pc (.move j a b s) = pc a ++ .cons .a (KA j a b s) .nil := by simp only [pc, KA, cE]
theorem bl_some (j : ℕ) (u : Expr) (f : NONote) (s : Cnf) : bl j ((some u, f) :: s) = .cons .k (pad j ++ .cons .n (cE u) (lk f.val)) (bl j s) := by simp only [bl, cE]

/-! ### The labels -/

theorem pad_has {x : Lab} (h : x ≠ .n) (h' : x ≠ .b) (h'' : x ≠ .c) : ∀ j, ¬ Has x (pad j)
  | 0 => by simp [pad, Has, h.symm, h'.symm, h''.symm]
  | j+1 => by simp [pad, Has, pad_has h h' h'' j, h.symm, h'.symm, h''.symm]
theorem has_top {x : Lab} : ∀ {F : Frt}, ¬ Has x F → top x F = 0
  | .nil, _ => rfl
  | .cons l k r, h => by simp only [Has, not_or] at h; simp [top, h.1, has_top h.2.2]
theorem pad_top : ∀ j, top .c (pad j) = 2 * j + 1
  | 0 => rfl
  | j+1 => by simp [pad, top, pad_top j]; omega
theorem lk_has {x : Lab} (h : x ≠ .n) : ∀ o : ONote, ¬ Has x (lk o)
  | .zero => id
  | .oadd a n b => by
    have : ∀ m, ¬ Has x (rep (.cons .n (lk a) .nil) m) := by
      intro m; induction m with
      | zero => exact id
      | succ m i => simp [rep, Has, h.symm, i, lk_has h a]
    simp [lk, this, lk_has h b]
theorem bl_top {x : Lab} (h : x ≠ .k) (j : ℕ) : ∀ s : Cnf, top x (bl j s) = 0
  | [] => by simp [bl, top]
  | (none, _) :: s => by simp [bl, top, bl_top h j s, h.symm]
  | (some _, _) :: s => by simp [bl, top, bl_top h j s, h.symm]
theorem cE_a (e : Expr) : Has .a (cE e) := by simp [cE, fp, Has]

/-! ### The notation of links -/

noncomputable def nt : Frt → Ordinal.{0} | .nil => 0 | .cons _ k r => Ordinal.omega0 ^ nt k + nt r
theorem nt_app : ∀ F G : Frt, nt (F ++ G) = nt F + nt G
  | .nil, G => by simp [nt]
  | .cons l k r, G => by simp only [cons_app, nt, nt_app r G, add_assoc]
theorem nt_le {s : Bool} {F G : Frt} (h : Inc s F G) : nt F ≤ nt G := by
  induction h with
  | nil => exact bot_le
  | mat _ _ _ i i' => exact add_le_add (Ordinal.opow_le_opow_right Ordinal.omega0_pos i) i'
  | down e _ _ i i' =>
    subst e; rw [nt_app]
    exact add_le_add (i.trans (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)) i'
theorem nt_lk : ∀ o : ONote, nt (lk o) = o.repr
  | .zero => rfl
  | .oadd a n b => by
    have : ∀ m : ℕ, nt (rep (.cons .n (lk a) .nil) m) = Ordinal.omega0 ^ a.repr * m := by
      intro m; induction m with
      | zero => simp [rep, nt]
      | succ m i =>
        rw [rep, nt_app, i, nt, nt, add_zero, nt_lk a, Nat.add_comm, Nat.cast_add, mul_add, Nat.cast_one, mul_one]
    rw [lk, nt_app, this, nt_lk b]; rfl
theorem note_le {s : Bool} {f g : NONote} (h : Inc s (lk f.val) (lk g.val)) : f ≤ g := by
  have := nt_le h
  rw [nt_lk, nt_lk] at this
  exact this

/-! ### Reduced and sorted expressions -/

mutual
  def Good : Expr → Prop
    | .seed => True
    | .move j a b s => Good a ∧ Good b ∧ GoodSum s ∧ ChainSorted s ∧ cmpExpr (.move j a b s) (leading s) ≠ .eq
  def GoodSum : Cnf → Prop
    | [] => True
    | (none, _) :: _ => False
    | (some u, _) :: s => Good u ∧ GoodSum s
end
mutual
  theorem good_of {i : ℕ} : ∀ {e : Expr}, Printable i e → HereditarilySorted e → Red e → Good e
    | .seed, _, _, _ => by simp [Good]
    | .move _ a b s, p, h, r => by
      simp only [Printable, HereditarilySorted, Red, Good] at *
      exact ⟨good_of p.2.1 h.1 r.1, good_of p.2.2.1 h.2.1 r.2.1, goodSum_of p.2.2.2 h.2.2.2 r.2.2.1, h.2.2.1, r.2.2.2.2⟩
  theorem goodSum_of {i : ℕ} : ∀ {s : Cnf}, PrintableSum i s → HereditarilySortedSum s → RedSum s → GoodSum s
    | [], _, _, _ => by simp [GoodSum]
    | (none, _) :: _, p, _, _ => by simp [PrintableSum] at p
    | (some _, _) :: s, p, h, r => by
      simp only [PrintableSum, HereditarilySortedSum, RedSum, GoodSum] at *
      exact ⟨good_of p.1 h.1 r.1, goodSum_of p.2 h.2 r.2⟩
end
theorem good_kid {u : Expr} {f : NONote} : ∀ {s : Cnf}, GoodSum s → (some u, f) ∈ s → Good u
  | (none, _) :: _, h, _ => by simp [GoodSum] at h
  | (some v, _) :: s, h, m => by
    simp only [GoodSum] at h
    rcases List.mem_cons.mp m with e | e
    · cases e; exact h.1
    · exact good_kid h.2 e
theorem wt_kid {u : Expr} {f : NONote} : ∀ {s : Cnf}, (some u, f) ∈ s → u.wt < cnfWt s
  | (none, _) :: s, m => by
    rcases List.mem_cons.mp m with e | e
    · cases e
    · have := wt_kid e; simp only [cnfWt]; omega
  | (some v, _) :: s, m => by
    simp only [cnfWt]
    rcases List.mem_cons.mp m with e | e
    · cases e; omega
    · have := wt_kid e; omega

theorem L1 : CmpPreorder := GeminiFiniteProofWired.cmpPreorder
theorem opt_le {u v : Expr} {f g : NONote} (h : cmpOptExp (some u) f (some v) g ≠ .gt) : cmpExpr u v ≠ .gt := by
  intro e; exact h (by simp [cmpOptExp, cmpHead, e])
theorem chain_le {u v : Expr} {f g : NONote} : ∀ {s : Cnf}, GoodSum s → ChainSorted ((some u, f) :: s) → (some v, g) ∈ s → cmpExpr v u ≠ .gt
  | (none, _) :: _, h, _, _ => by simp [GoodSum] at h
  | (some w, e) :: s, h, c, m => by
    simp only [GoodSum] at h
    have a := opt_le c.1
    rcases List.mem_cons.mp m with e | e
    · cases e; exact a
    · exact L1.trans_le _ _ _ (chain_le h.2 c.2 e) a
/-- A kid is below the move. -/
theorem kid_lt {j : ℕ} {a b u : Expr} {f : NONote} {s : Cnf} (h : Good (.move j a b s)) (m : (some u, f) ∈ s) : cmpExpr u (.move j a b s) = .lt := by
  simp only [Good] at h
  obtain ⟨_, _, g, c, r⟩ := h
  have l := L1.move_c_le j a b s
  match s, g, c, r, l, m with
  | (none, _) :: _, g, _, _, _, _ => simp [GoodSum] at g
  | (some w, e) :: s, g, c, r, l, m =>
    have k : cmpExpr w (.move j a b ((some w, e) :: s)) = .lt := by
      have k : cmpExpr w (.move j a b ((some w, e) :: s)) ≠ .gt := by
        intro x; apply l; rw [cmpCnf_cons_cons]; simp [cmpOptExp, cmpHead, x]
      cases x : cmpExpr w (.move j a b ((some w, e) :: s)) with
      | lt => rfl
      | gt => exact (k x).elim
      | eq => exact (r (L1.eq_symm x)).elim
    simp only [GoodSum] at g
    rcases List.mem_cons.mp m with e | e
    · cases e; exact k
    · exact L1.lt_of_le_of_lt (chain_le g.2 c e) k

/-! ### Where a tree can go -/

variable {l : Lab} {k : Frt} {j : ℕ} {a b : Expr} {s : Cnf} {r : Bool}

theorem in_bl (hl : l = .a ∨ l = .n) (ha : Has .a (.cons l k .nil)) : ∀ {s : Cnf}, GoodSum s → Inc r (.cons l k .nil) (bl j s) →
    ∃ u f, (some u, f) ∈ s ∧ ((l = .n ∧ Inc true k (cE u)) ∨ Inc false (.cons l k .nil) (cE u))
  | [], _, h => by rw [bl] at h; exact (Inc.not_nil h).elim
  | (none, _) :: _, h, _ => by simp [GoodSum] at h
  | (some u, f) :: s, g, h => by
    simp only [GoodSum] at g
    rw [bl_some] at h
    rcases Inc.one h with ⟨rfl, _⟩ | h | h
    · simp at hl
    · refine ⟨u, f, List.mem_cons_self, ?_⟩
      rcases Inc.one_app h with h | h
      · exact (pad_has (by simp) (by simp) (by simp) j (h.has ha)).elim
      · rcases Inc.one h with h | h | h
        · exact .inl h
        · exact .inr h
        · exact (lk_has (by simp) _ (h.has ha)).elim
    · obtain ⟨u, f, m, h⟩ := in_bl hl ha g.2 h
      exact ⟨u, f, List.mem_cons_of_mem _ m, h⟩
/-- A tree inside the last piece of a move. -/
theorem in_piece (hl : l = .a ∨ l = .n) (ha : Has .a (.cons l k .nil)) (g : GoodSum s) (h : Inc r (.cons l k .nil) (.cons .a (KA j a b s) .nil)) :
    (l = .a ∧ Inc true k (KA j a b s)) ∨ Inc false (.cons l k .nil) (cE a) ∨ Inc false (.cons l k .nil) (cE b) ∨
      ∃ u f, (some u, f) ∈ s ∧ ((l = .n ∧ Inc true k (cE u)) ∨ Inc false (.cons l k .nil) (cE u)) := by
  rcases Inc.one h with h | h | h
  · exact .inl h
  · refine .inr ?_
    rw [KA] at h
    rcases Inc.one_app h with h | h
    · exact (pad_has (by simp) (by simp) (by simp) j (h.has ha)).elim
    rcases Inc.one h with ⟨rfl, _⟩ | h | h
    · simp at hl
    · exact .inl h
    rcases Inc.one h with ⟨rfl, _⟩ | h | h
    · simp at hl
    · exact .inr (.inl h)
    · exact .inr (.inr (in_bl hl ha g h))
  · exact (Inc.not_nil h).elim

theorem cnf_le {u v : Expr} {f g : NONote} {s t : Cnf} (h : cmpExpr u v = .lt ∨ cmpExpr u v ≠ .gt ∧ f ≤ g) (h' : cmpCnf s t ≠ .gt) :
    cmpCnf ((some u, f) :: s) ((some v, g) :: t) ≠ .gt := by
  rw [cmpCnf_cons_cons]
  rcases h with h | ⟨h, k⟩
  · simp [cmpOptExp, cmpHead, h]
  · cases e : cmpExpr u v with
    | lt => simp [cmpOptExp, cmpHead, e]
    | gt => exact (h e).elim
    | eq =>
      have := (CmpPreorder.cmpNONote_ne_gt_iff f g).mpr k
      simp only [cmpOptExp, cmpHead, e]
      cases e : cmpNONote f g with
      | lt => simp
      | gt => exact (this e).elim
      | eq => exact h'
/-- The sums, if the claims hold for the kids of the second one. -/
theorem sum_le {j j' : ℕ} : ∀ {s' s : Cnf}, (∀ u f, (some u, f) ∈ s' → ∀ p, Good p → (Inc true (cE p) (cE u) → cmpExpr p u ≠ .gt) ∧ (Inc false (.cons .n (cE p) .nil) (cE u) → cmpExpr p u = .lt)) →
    GoodSum s → GoodSum s' → ChainSorted s' → Inc true (bl j s) (bl j' s') → cmpCnf s s' ≠ .gt
  | s', [], _, _, _, _, _ => by cases s' <;> simp
  | _, (none, _) :: _, _, h, _, _, _ => by simp [GoodSum] at h
  | [], (some _, _) :: _, _, _, _, _, h => by rw [bl_some, bl] at h; exact (Inc.not_nil h).elim
  | (none, _) :: _, _, _, _, h, _, _ => by simp [GoodSum] at h
  | (some u', f') :: t', (some u, f) :: t, H, g, g', c, h => by
    have gt := g
    simp only [GoodSum] at g g'
    have H' : ∀ v f, (some v, f) ∈ t' → ∀ p, Good p → (Inc true (cE p) (cE v) → cmpExpr p v ≠ .gt) ∧ (Inc false (.cons .n (cE p) .nil) (cE v) → cmpExpr p v = .lt) :=
      fun v f m => H v f (List.mem_cons_of_mem _ m)
    have Hu := H u' f' List.mem_cons_self u g.1
    rw [bl_some, bl_some] at h
    generalize e₀ : Frt.cons .k (pad j ++ .cons .n (cE u) (lk f.val)) (bl j t) = Z at h
    cases h with
    | nil => cases e₀
    | mat _ h h' =>
      cases e₀
      refine cnf_le ?_ (sum_le H' g.2 g'.2 c.tail h')
      rcases Inc.head (cE_a u) (lk_has (by simp) _) (pad_has (by simp) (by simp) (by simp) j') h with ⟨h, i⟩ | h
      · exact .inr ⟨Hu.1 h, note_le i⟩
      · exact .inl (Hu.2 h)
    | @down _ _ X Y _ _ _ e h h' =>
      cases X with
      | nil =>
        rw [nil_app] at e; subst e; subst e₀
        rw [← bl_some] at h'
        exact L1.cmpCnf_trans_le (sum_le H' gt g'.2 c.tail h') (by rw [c.tail_lt]; simp)
      | cons =>
        rw [← e₀] at e
        simp only [cons_app, Frt.cons.injEq] at e
        obtain ⟨rfl, rfl, e⟩ := e
        have h := Inc.fst (F := .cons .k _ .nil) h
        have : cmpExpr u u' = .lt := by
          apply Hu.2
          rcases Inc.one_app h with h | h
          · exact (pad_has (x := .a) (by simp) (by simp) (by simp) j' (h.has (by simp [Has, cE_a]))).elim
          rcases Inc.one h with ⟨e, _⟩ | h | h
          · cases e
          · exact Inc.child rfl h
          · exact (lk_has (x := .a) (by simp) _ (h.has (by simp [Has, cE_a]))).elim
        rw [cmpCnf_cons_cons]; simp [cmpOptExp, cmpHead, this]

theorem KA_eq : KA j a b s = (pad j ++ .cons .nc (cE a) .nil) ++ .cons .nb (cE b) (bl j s) := by simp [KA]
theorem le_of_lt {u v : Expr} (h : cmpExpr u v = .lt) : cmpExpr u v ≠ .gt := by simp [h]

theorem main (n : ℕ) : ∀ q : Expr, q.wt < n → Good q →
    (∀ j a b s r, Good (.move j a b s) → Inc r (.cons .a (KA j a b s) .nil) (cE q) → cmpExpr (.move j a b s) q ≠ .gt) ∧
    ∀ p r, Good p → Inc r (.cons .n (cE p) .nil) (cE q) → cmpExpr p q = .lt := by
  induction n with
  | zero => intro q h; omega
  | succ n ih =>
    have A : ∀ q : Expr, q.wt < n → Good q → ∀ p, Good p → ∀ r, Inc r (cE p) (cE q) → cmpExpr p q ≠ .gt := by
      intro q w g p g' r h
      cases p with
      | seed => cases q <;> simp [cmpExpr, cmpExprFuel]
      | move j a b s =>
        rw [cE, pc_move] at h
        exact (ih q w g).1 j a b s r g' h.snd.snd
    intro q w g
    cases q with
    | seed =>
      constructor
      · intro j a b s r _ h
        have := h.has (x := .c) (by have := pad_top j; simp only [Has, KA, has_app]; refine .inr (.inl (.inl ?_)); by_contra k; rw [has_top k] at this; omega)
        simp [cE, pc, fp, Has] at this
      · intro p r _ h
        have := h.has (x := .n) (by simp [Has])
        simp [cE, pc, fp, Has] at this
    | move j' a' b' s' =>
      have g₀ := g
      simp only [Good] at g
      obtain ⟨ga, gb, gs, gc, _⟩ := g
      simp only [Expr.wt] at w
      have la := L1.move_p_lt j' a' b' s'
      have lb := L1.move_q_le j' a' b' s'
      have K : ∀ {u f}, (some u, f) ∈ s' → u.wt < n ∧ Good u := fun m => ⟨by have := wt_kid m; omega, good_kid gs m⟩
      constructor
      · intro j a b s r gp h
        have hc : Has .c (.cons .a (KA j a b s) .nil) := by
          have := pad_top j; simp only [Has, KA, has_app]; refine .inr (.inl (.inl ?_)); by_contra k; rw [has_top k] at this; omega
        rw [cE, pc_move] at h
        rcases Inc.one_app h with h | h
        · have := h.has hc; simp [fp, Has] at this
        rcases Inc.one_app h with h | h
        · exact le_of_lt (L1.lt_of_le_of_lt ((ih a' (by omega) ga).1 j a b s r gp (h.left fp)) la)
        rcases in_piece (.inl rfl) (by simp [Has]) gs h with ⟨_, h⟩ | h | h | ⟨u, f, m, ⟨e, _⟩ | h⟩
        · simp only [Good] at gp
          have t := (h.top_le (x := .c) rfl).1
          simp only [KA, top_app, top, pad_top, bl_top (x := .c) (by simp)] at t
          simp at t
          rw [KA_eq, KA_eq] at h
          obtain ⟨G₁, C', G₂, e, h₁, h₂, h₃, _⟩ := Inc.cut rfl h
          obtain ⟨rfl, rfl, rfl⟩ := cut_eq (by simp [top, has_top (pad_has (x := .nb) (by simp) (by simp) (by simp) j')]) (bl_top (by simp) _ _) e.symm
          obtain ⟨G₁, C', G₂, e, _, h₄, _⟩ := Inc.cut (F' := .nil) rfl h₁
          obtain ⟨rfl, rfl, rfl⟩ := cut_eq (has_top (pad_has (by simp) (by simp) (by simp) j')) rfl e.symm
          exact L1.cmpExpr_move_mono (by omega) (A a' (by omega) ga a gp.1 _ h₄) (A b' (by omega) gb b gp.2.1 _ h₂)
            (sum_le (fun u f m p g => ⟨A u (K m).1 (K m).2 p g _, (ih u (K m).1 (K m).2).2 p _ g⟩) gp.2.2.1 gs gc h₃)
        · exact le_of_lt (L1.lt_of_le_of_lt ((ih a' (by omega) ga).1 j a b s _ gp h) la)
        · exact L1.trans_le _ _ _ ((ih b' (by omega) gb).1 j a b s _ gp h) lb
        · cases e
        · exact le_of_lt (L1.lt_of_le_of_lt ((ih u (K m).1 (K m).2).1 j a b s _ gp h) (kid_lt g₀ m))
      · intro p r gp h
        rw [show cE (.move j' a' b' s') = fp ++ (pc a' ++ .cons .a (KA j' a' b' s') .nil) by rw [cE, pc_move]] at h
        rcases Inc.one_app h with h | h
        · have := h.has (x := .n) (by simp [Has]); simp [fp, Has] at this
        rcases Inc.one_app h with h | h
        · exact L1.lt_trans ((ih a' (by omega) ga).2 p r gp (h.left fp)) la
        rcases in_piece (.inr rfl) (by simp [Has, cE_a]) gs h with ⟨e, _⟩ | h | h | ⟨u, f, m, ⟨_, h⟩ | h⟩
        · cases e
        · exact L1.lt_trans ((ih a' (by omega) ga).2 p _ gp h) la
        · exact L1.lt_of_lt_of_le ((ih b' (by omega) gb).2 p _ gp h) lb
        · exact L1.lt_of_le_of_lt (A u (K m).1 (K m).2 p gp _ h) (kid_lt g₀ m)
        · exact L1.lt_trans ((ih u (K m).1 (K m).2).2 p _ gp h) (kid_lt g₀ m)

/-- **Theorem 1 on forests.** -/
theorem le_of_inc {p q : Expr} (g : Good p) (g' : Good q) {r : Bool} (h : Inc r (cE p) (cE q)) : cmpExpr p q ≠ .gt := by
  cases p with
  | seed => cases q <;> simp [cmpExpr, cmpExprFuel]
  | move j a b s =>
    rw [cE, pc_move] at h
    exact (main (q.wt + 1) q (Nat.lt_succ_self _) g').1 j a b s r g h.snd.snd

end LogicUnity.CrossRepo.MixedRows
