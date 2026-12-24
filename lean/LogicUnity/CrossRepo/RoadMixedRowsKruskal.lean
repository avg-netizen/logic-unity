import LogicUnity.CrossRepo.RoadMixedRowsValue

/-!
# Covering of canonical Mixed tapes by a map of row positions, part 4: Theorem 2 on forests

`th i e`: the tree of e at the level i over the operations of `Four`; a step of the level is a node with the label 3. **`inc_of_emb`**: an embedding of these trees gives a map of the contents.
With `Four.wqo` the contents of the printable expressions are well-quasi-ordered by `Inc` (`inc_wqo`).
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.MixedRows
open LogicUnity.CrossRepo.PointerCover LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open Frt

def up3 (X : Four) : ℕ → Four | 0 => X | m+1 => .branch 3 (.atom 0) (.atom 0) (up3 X m)
/-- The tree of a forest of links. -/
def tl : Frt → Four | .nil => .atom 0 | .cons _ k r => .branch 0 (tl k) (tl r) (.atom 0)
mutual
  def th (i : ℕ) : Expr → Four
    | .seed => .atom 0
    | .move j a b s => up3 (.branch 2 (th j a) (th j b) (ts j s)) (j - i)
  def ts (j : ℕ) : Cnf → Four
    | [] => .atom 0
    | (none, f) :: s => .branch 1 (.atom 0) (tl (lk f.val)) (ts j s)
    | (some u, f) :: s => .branch 1 (th j u) (tl (lk f.val)) (ts j s)
end

theorem not_tl {i : Fin 4} {x y z : Four} (h : i ≠ 0) : ∀ {F : Frt}, ¬ Four.Emb (.branch i x y z) (tl F)
  | .nil, e => by cases e
  | .cons _ k r, e => by
    cases e with
    | match3 => exact h rfl
    | one e => exact not_tl h e
    | two e => exact not_tl h e
    | three e => cases e

/-- All labels are n. -/
def Pure : Frt → Prop | .nil => True | .cons l k r => l = .n ∧ Pure k ∧ Pure r
theorem pure_app : ∀ {F G : Frt}, Pure F → Pure G → Pure (F ++ G) | .nil, _, _, h => h | .cons _ _ _, _, ⟨a, b, c⟩, h => ⟨a, b, pure_app c h⟩
theorem pure_lk : ∀ o : ONote, Pure (lk o)
  | .zero => trivial
  | .oadd a n b => by
    refine pure_app ?_ (pure_lk b)
    generalize n.val = m
    induction m with
    | zero => trivial
    | succ m i => exact ⟨rfl, pure_lk a, i⟩
theorem tl_inc : ∀ {G F : Frt}, Pure F → Pure G → Four.Emb (tl F) (tl G) → Inc false F G
  | _, .nil, _, _, _ => .nil _ _
  | .nil, .cons _ _ _, _, _, e => by cases e
  | .cons _ k' r', .cons _ k r, hF, hG, e => by
    obtain ⟨rfl, a, b⟩ := hF
    obtain ⟨rfl, a', b'⟩ := hG
    cases e with
    | match3 e e' _ => exact .mat (by simp [Lab.dir]) (tl_inc a a' e).weak (tl_inc b b' e')
    | one e => exact .under (tl_inc (F := .cons .n k r) ⟨rfl, a, b⟩ a' e)
    | two e => exact .skip (tl_inc (F := .cons .n k r) ⟨rfl, a, b⟩ b' e)
    | three e => cases e

theorem pad_inc {i j : ℕ} (h : i ≤ j) : Inc true (pad i) (pad j) := by
  induction h with
  | refl => exact .refl _
  | step _ i => exact i.right _

theorem pc_under {s : Bool} {j : ℕ} {a b : Expr} {c : Cnf} {X : Frt} (h : Inc false X (cE a) ∨ Inc false X (cE b) ∨ Inc false X (bl j c)) :
    Inc s X (pc (.move j a b c)) := by
  rw [pc_move]
  refine Inc.left (.under (Inc.left ?_ _)) _
  rcases h with h | h | h
  · exact .under h
  · exact .skip (.under h)
  · exact .skip (.skip h)
/-- Through the steps of the level. A tree with another label than 3 passes them; a move at the level k can use some of them. -/
theorem up_other {i : Fin 4} (h : i ≠ 3) {x y z X : Four} : ∀ {m : ℕ}, Four.Emb (.branch i x y z) (up3 X m) → Four.Emb (.branch i x y z) X
  | 0, e => e
  | m+1, e => by
    cases e with
    | match3 => exact (h rfl).elim
    | one e => cases e
    | two e => cases e
    | three e => exact up_other h e
theorem up_move {j : ℕ} {a b : Expr} {s : Cnf} {X : Four} : ∀ {m k l : ℕ}, k ≤ l → k ≤ j → Four.Emb (th k (.move j a b s)) (up3 X m) →
    ∃ k', k' ≤ l + m ∧ k' ≤ j ∧ Four.Emb (th k' (.move j a b s)) X
  | 0, k, l, h, h', e => ⟨k, h, h', e⟩
  | m+1, k, l, h, h', e => by
    rw [th, up3] at e
    cases d : j - k with
    | zero =>
      rw [d, up3] at e
      cases e with
      | one e => cases e
      | two e => cases e
      | three e =>
        obtain ⟨k', x, y, z⟩ := up_move (a := a) (b := b) (s := s) (X := X) (m := m) (l := l) h h' (by rw [th, d, up3]; exact e)
        exact ⟨k', by omega, y, z⟩
    | succ n =>
      rw [d, up3] at e
      cases e with
      | match3 _ _ e =>
        obtain ⟨k', x, y, z⟩ := up_move (a := a) (b := b) (s := s) (X := X) (m := m) (j := j) (k := k+1) (l := l+1) (by omega) (by omega) (by rw [th, show j - (k+1) = n by omega]; exact e)
        exact ⟨k', by omega, y, z⟩
      | one e => cases e
      | two e => cases e
      | three e =>
        obtain ⟨k', x, y, z⟩ := up_move (a := a) (b := b) (s := s) (X := X) (m := m) (l := l) h h' (by rw [th, d, up3]; exact e)
        exact ⟨k', by omega, y, z⟩

/-- The claims for all targets of weight < n: for a move, and for a list of blocks. -/
theorem emb_main (n : ℕ) :
    (∀ q : Expr, q.wt < n → ∀ l, Printable l q →
      (∀ p k, k ≤ l → Printable k p → Four.Emb (th k p) (th l q) → Inc false (pc p) (pc q)) ∧
      ∀ s k, k ≤ l → PrintableSum k s → Four.Emb (ts k s) (th l q) → Inc false (bl k s) (pc q)) ∧
    ∀ t : Cnf, cnfWt t < n → ∀ l, PrintableSum l t →
      (∀ p k, k ≤ l → Printable k p → Four.Emb (th k p) (ts l t) → Inc false (pc p) (bl l t)) ∧
      ∀ s k, k ≤ l → PrintableSum k s → Four.Emb (ts k s) (ts l t) → Inc false (bl k s) (bl l t) := by
  induction n with
  | zero => exact ⟨fun _ h => by omega, fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨E, S⟩ := ih
    constructor
    · intro q w l hq
      cases q with
      | seed =>
        constructor
        · intro p k _ _ e
          cases p with
          | seed => exact .nil _ _
          | move j a b s => rw [th, th] at e; cases d : j - k <;> rw [d, up3] at e <;> cases e
        · intro s k _ hs e
          match s, hs, e with
          | [], _, _ => rw [bl]; exact .nil _ _
          | (none, _) :: _, hs, _ => simp [PrintableSum] at hs
          | (some _, _) :: _, _, e => simp only [ts, th] at e; cases e
      | move j' a' b' s' =>
        simp only [Printable] at hq
        obtain ⟨li, ha, hb, hs'⟩ := hq
        simp only [Expr.wt] at w
        constructor
        · intro p k hk hp e
          cases p with
          | seed => exact .nil _ _
          | move j a b s =>
            have hp₀ := hp
            simp only [Printable] at hp
            obtain ⟨lj, pa, pb, ps⟩ := hp
            rw [show th l (.move j' a' b' s') = _ from by rw [th]] at e
            obtain ⟨k', h₁, h₂, e⟩ := up_move hk lj e
            have hk' : k' ≤ j' := by omega
            have hp' : Printable k' (.move j a b s) := by simp only [Printable]; exact ⟨h₂, pa, pb, ps⟩
            have one := fun e => pc_under (s := false) (j := j') (b := b') (c := s') (.inl (((E a' (by omega) _ ha).1 _ _ hk' hp' e).left fp))
            have two := fun e => pc_under (s := false) (j := j') (a := a') (c := s') (.inr (.inl (((E b' (by omega) _ hb).1 _ _ hk' hp' e).left fp)))
            have three := fun e => pc_under (s := false) (j := j') (a := a') (b := b') (.inr (.inr ((S s' (by omega) _ hs').1 _ _ hk' hp' e)))
            rw [th] at e one two three
            cases d : j - k' with
            | zero =>
              rw [d, up3] at e one two three
              cases e with
              | match3 ea eb es =>
                have l : j ≤ j' := by omega
                rw [pc_move, pc_move]
                have i₁ := (E a' (by omega) _ ha).1 a _ l pa ea
                refine i₁.app (.mat (by simp [Lab.dir]) ?_ (.nil _ _))
                exact (pad_inc l).app (.mat (fun _ => rfl) ((Inc.refl fp).app i₁.weak)
                  (.mat (fun _ => rfl) ((Inc.refl fp).app ((E b' (by omega) _ hb).1 b _ l pb eb).weak) ((S s' (by omega) _ hs').2 s j l ps es).weak))
              | one e => exact one e
              | two e => exact two e
              | three e => exact three e
            | succ m =>
              rw [d, up3] at e one two three
              cases e with
              | one e => exact one e
              | two e => exact two e
              | three e => exact three e
        · intro s k hk hs e
          have hk' : k ≤ j' := by omega
          have one := fun e => pc_under (s := false) (j := j') (b := b') (c := s') (.inl (((E a' (by omega) _ ha).2 _ _ hk' hs e).left fp))
          have two := fun e => pc_under (s := false) (j := j') (a := a') (c := s') (.inr (.inl (((E b' (by omega) _ hb).2 _ _ hk' hs e).left fp)))
          have three := fun e => pc_under (s := false) (j := j') (a := a') (b := b') (.inr (.inr ((S s' (by omega) _ hs').2 _ _ hk' hs e)))
          match s, hs, e, one, two, three with
          | [], _, _, _, _, _ => rw [bl]; exact .nil _ _
          | (none, _) :: _, hs, _, _, _, _ => simp [PrintableSum] at hs
          | (some u, f) :: s, _, e, one, two, three =>
            rw [th, ts] at e
            rw [ts] at one two three
            have e := up_other (by decide) e
            cases e with
            | one e => exact one e
            | two e => exact two e
            | three e => exact three e
    · intro t w l ht
      match t, w, ht with
      | [], _, _ =>
        constructor
        · intro p k _ _ e
          cases p with
          | seed => exact .nil _ _
          | move j a b s => rw [th, ts] at e; cases d : j - k <;> rw [d, up3] at e <;> cases e
        · intro s k _ hs e
          match s, hs, e with
          | [], _, _ => rw [bl]; exact .nil _ _
          | (none, _) :: _, hs, _ => simp [PrintableSum] at hs
          | (some _, _) :: _, _, e => simp only [ts] at e; cases e
      | (none, _) :: _, _, ht => simp [PrintableSum] at ht
      | (some u', f') :: t, w, ht =>
        simp only [PrintableSum] at ht
        simp only [cnfWt] at w
        have go : ∀ {X : Frt}, Inc false X (cE u') → Inc false X (bl l ((some u', f') :: t)) := fun h => by rw [bl_some]; exact .under (Inc.left (.under h) _)
        constructor
        · intro p k hk hp e
          cases p with
          | seed => exact .nil _ _
          | move j a b s =>
            have one := fun e => go (((E u' (by omega) _ ht.1).1 _ _ hk hp e).left fp)
            have three := fun e => Inc.skip (l := .k) (k := pad l ++ .cons .n (cE u') (lk f'.val)) ((S t (by omega) _ ht.2).1 _ _ hk hp e)
            rw [← bl_some] at three
            rw [ts] at e
            rw [th] at e one three
            cases d : j - k with
            | zero =>
              rw [d, up3] at e one three
              cases e with
              | one e => exact one e
              | two e => exact (not_tl (by decide) e).elim
              | three e => exact three e
            | succ m =>
              rw [d, up3] at e one three
              cases e with
              | one e => exact one e
              | two e => exact (not_tl (by decide) e).elim
              | three e => exact three e
        · intro s k hk hs e
          have one := fun e => go (((E u' (by omega) _ ht.1).2 _ _ hk hs e).left fp)
          have three := fun e => Inc.skip (l := .k) (k := pad l ++ .cons .n (cE u') (lk f'.val)) ((S t (by omega) _ ht.2).2 _ _ hk hs e)
          rw [← bl_some] at three
          match s, hs, e, one, three with
          | [], _, _, _, _ => rw [bl]; exact .nil _ _
          | (none, _) :: _, hs, _, _, _ => simp [PrintableSum] at hs
          | (some u, f) :: s, hs, e, one, three =>
            simp only [PrintableSum] at hs
            rw [ts, ts] at e
            rw [ts] at one three
            cases e with
            | match3 e₁ e₂ e₃ =>
              rw [bl_some, bl_some]
              refine .mat (by simp [Lab.dir]) ((pad_inc hk).app (.mat (fun _ => rfl) ((Inc.refl fp).app ((E u' (by omega) _ ht.1).1 _ _ hk hs.1 e₁).weak) (tl_inc (pure_lk _) (pure_lk _) e₂).weak)) ?_
              exact (S t (by omega) _ ht.2).2 _ _ hk hs.2 e₃
            | one e => exact one e
            | two e => exact (not_tl (by decide) e).elim
            | three e => exact three e

/-- **Lemma G on forests.** -/
theorem inc_of_emb {p q : Expr} (hp : Printable 0 p) (hq : Printable 0 q) (e : Four.Emb (th 0 p) (th 0 q)) : Inc true (cE p) (cE q) :=
  (Inc.refl fp).app (((emb_main (q.wt + 1)).1 q (Nat.lt_succ_self _) 0 hq).1 p 0 le_rfl hp e).weak
/-- **Theorem 2 on forests.** -/
theorem inc_wqo (f : ℕ → Expr) (h : ∀ i, Printable 0 (f i)) : ∃ i j, i < j ∧ Inc true (cE (f i)) (cE (f j)) := by
  obtain ⟨i, j, l, e⟩ := Four.wqo fun n => th 0 (f n)
  exact ⟨i, j, l, inc_of_emb (h i) (h j) e⟩

end LogicUnity.CrossRepo.MixedRows
