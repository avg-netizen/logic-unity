import LogicUnity.CrossRepo.RoadMixedRowsKruskal
import LogicUnity.CrossRepo.RoadMixedRowsMap

/-!
# Covering of canonical Mixed tapes by a map of row positions, part 6: Lemma S, the reader on described rows

A row is described by its label, the place that it names, and its first entry (`Tr`). `ct e c n`: the described rows of the content of e after a row at the place n that names c.
`runL` is the reader of part 1 when the labels are given. **`run_ct`**: it reads the forest `cE e`.
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.MixedRows
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open Frt

abbrev Tr := Lab × ℕ × ℕ
def fsz : Frt → ℕ | .nil => 0 | .cons _ k r => 1 + fsz k + fsz r
/-- The links of a forest at the place n; the roots name p. -/
def lr (p : ℕ) : ℕ → Frt → List Tr | _, .nil => [] | n, .cons _ k r => (.n, p, 0) :: lr n (n+1) k ++ lr p (n+1+fsz k) r
/-- The pads of the piece at m. -/
def pd (m c : ℕ) : ℕ → List Tr
  | 0 => [(.n, m, 0), (.b, m, c), (.n, m, 0), (.c, m, c), (.n, m, 0)]
  | j+1 => pd m c j ++ [(.c, m, c), (.n, m, 0), (.b, m, c), (.n, m, 0), (.c, m, c), (.n, m, 0)]
mutual
  /-- The number of rows of the content. -/
  def sz : Expr → ℕ | .seed => 4 | .move j a b s => sz a + (8 + 6 * j + sz a + sz b) + sb (8 + 6 * j + sz a + sz b) s
  def sb (w : ℕ) : Cnf → ℕ
    | [] => 0
    | (none, _) :: s => sb w s
    | (some u, f) :: s => w + (1 + sz u + fsz (lk f.val)) + sb w s
end
/-- The rows of a piece at m after its first row: pads, copy of the first part, copy of the second part. -/
def pk (A B : ℕ → ℕ → List Tr) (na c m j : ℕ) : List Tr :=
  pd m c j ++ ((.nc, m+4+6*j, 0) :: A (m+4+6*j) (m+6+6*j)) ++ (.nb, m+2+6*j, 0) :: B (m+2+6*j) (m+7+6*j+na)
mutual
  def ct : Expr → ℕ → ℕ → List Tr
    | .seed => fun c n => [(.a, n, c), (.b, n+1, c), (.g, n+2, n+1), (.nb, n+2, 0)]
    | .move j a b s => fun c n => ct a c n ++ ((.a, n, c) :: pk (ct a) (ct b) (sz a) c (n+1+sz a) j) ++
        bk (ct a) (ct b) (sz a) (8 + 6 * j + sz a + sz b) j s c n (n+1+sz a+(8 + 6 * j + sz a + sz b))
  /-- The blocks from the place q. -/
  def bk (A B : ℕ → ℕ → List Tr) (na w j : ℕ) : Cnf → ℕ → ℕ → ℕ → List Tr
    | [] => fun _ _ _ => []
    | (none, _) :: s => bk A B na w j s
    | (some u, f) :: s => fun c n q => ((.k, n, c) :: pk A B na c q j ++ ((.n, q, 0) :: ct u q (q+w)) ++ lr q (q+w+1+sz u) (lk f.val)) ++
        bk A B na w j s c n (q + (w + (1 + sz u + fsz (lk f.val))))
end

theorem pd_len (m c : ℕ) : ∀ j, (pd m c j).length = 5 + 6 * j | 0 => rfl | j+1 => by simp [pd, pd_len m c j]; omega
theorem lr_len : ∀ (F : Frt) (p n : ℕ), (lr p n F).length = fsz F
  | .nil, _, _ => rfl
  | .cons _ k r, p, n => by simp [lr, fsz, lr_len k, lr_len r]; omega
theorem pk_len {A B : ℕ → ℕ → List Tr} {na nb : ℕ} (hA : ∀ c n, (A c n).length = na) (hB : ∀ c n, (B c n).length = nb) (c m j : ℕ) :
    (pk A B na c m j).length = 7 + 6 * j + na + nb := by simp [pk, pd_len, hA, hB]; omega
mutual
  theorem ct_len : ∀ (e : Expr) (c n : ℕ), (ct e c n).length = sz e
    | .seed, _, _ => by simp [ct, sz]
    | .move j a b s, c, n => by
      simp only [ct, sz, List.length_append, List.length_cons, ct_len a, pk_len (ct_len a) (ct_len b), bk_len (ct_len a) (ct_len b) j s]
      omega
  theorem bk_len {A B : ℕ → ℕ → List Tr} {na nb : ℕ} (hA : ∀ c n, (A c n).length = na) (hB : ∀ c n, (B c n).length = nb) (j : ℕ) :
      ∀ (s : Cnf) (c n q : ℕ), (bk A B na (8 + 6 * j + na + nb) j s c n q).length = sb (8 + 6 * j + na + nb) s
    | [], _, _, _ => by simp [bk, sb]
    | (none, _) :: s, c, n, q => by simp only [bk, sb]; exact bk_len hA hB j s c n q
    | (some u, f) :: s, c, n, q => by
      simp only [bk, sb, List.length_append, List.length_cons, ct_len u, pk_len hA hB, lr_len, bk_len hA hB j s]
      omega
end

/-! ### The names in a content are its own places -/

theorem lr_ge : ∀ (F : Frt) (p n : ℕ), p ≤ n → ∀ r ∈ lr p n F, p ≤ r.2.1
  | .nil, _, _, _, _, h => by simp [lr] at h
  | .cons _ k r, p, n, l, x, h => by
    simp only [lr, List.cons_append, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact le_rfl
    · exact l.trans (lr_ge k n (n+1) (by omega) x h)
    · exact lr_ge r p _ (by omega) x h
theorem pd_ge (m c : ℕ) : ∀ j, ∀ r ∈ pd m c j, m ≤ r.2.1
  | 0, r, h => by simp [pd] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> exact le_rfl
  | j+1, r, h => by
    simp only [pd, List.mem_append] at h
    rcases h with h | h
    · exact pd_ge m c j r h
    · simp at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact le_rfl
theorem pk_ge {A B : ℕ → ℕ → List Tr} (hA : ∀ c n, ∀ r ∈ A c n, n ≤ r.2.1) (hB : ∀ c n, ∀ r ∈ B c n, n ≤ r.2.1) (na c m j : ℕ) : ∀ r ∈ pk A B na c m j, m ≤ r.2.1 := by
  intro r h
  simp only [pk, List.mem_append, List.mem_cons] at h
  rcases h with (h | rfl | h) | rfl | h
  · exact pd_ge m c j r h
  · show m ≤ m+4+6*j; omega
  · have := hA _ _ r h; omega
  · show m ≤ m+2+6*j; omega
  · have := hB _ _ r h; omega
mutual
  theorem ct_ge : ∀ (e : Expr) (c n : ℕ), ∀ r ∈ ct e c n, n ≤ r.2.1
    | .seed, c, n, r, h => by simp [ct] at h; rcases h with rfl | rfl | rfl | rfl <;> simp
    | .move j a b s, c, n, r, h => by
      simp only [ct, List.mem_append, List.mem_cons] at h
      rcases h with (h | rfl | h) | h
      · exact ct_ge a c n r h
      · exact le_rfl
      · have := pk_ge (ct_ge a) (ct_ge b) _ _ _ _ r h; omega
      · exact bk_ge (ct_ge a) (ct_ge b) _ _ j s c n _ (by omega) r h
  theorem bk_ge {A B : ℕ → ℕ → List Tr} (hA : ∀ c n, ∀ r ∈ A c n, n ≤ r.2.1) (hB : ∀ c n, ∀ r ∈ B c n, n ≤ r.2.1) (na w j : ℕ) :
      ∀ (s : Cnf) (c n q : ℕ), n ≤ q → ∀ r ∈ bk A B na w j s c n q, n ≤ r.2.1
    | [], _, _, _, _, r, h => by simp [bk] at h
    | (none, _) :: s, c, n, q, l, r, h => by simp only [bk] at h; exact bk_ge hA hB na w j s c n q l r h
    | (some u, f) :: s, c, n, q, l, r, h => by
      simp only [bk, List.mem_append, List.mem_cons] at h
      rcases h with (((rfl | h) | rfl | h) | h) | h
      · exact le_rfl
      · exact l.trans (pk_ge hA hB _ _ _ _ r h)
      · exact l
      · have := ct_ge u _ _ r h; omega
      · exact l.trans (lr_ge _ _ _ (by omega) r h)
      · exact bk_ge hA hB na w j s c n _ (by omega) r h
end

/-! ### The reader with given labels -/

def runL : ℕ → List Ent → List Tr → Ls
  | _, _, [] => []
  | n, st, (l, x, _) :: Z =>
    let st' := st.dropWhile (fun e => x < e.pl)
    let e := ent n l st'
    (if e.st = 2 then [] else [(e.dep, l)]) ++ runL (n+1) (e :: st') Z

/-- The rows L from the place n lie in the open section P, and Out is what is read. lo: they may follow rows whose places are larger; hi: a lower bound for the places left open. -/
def Ch (P : Ent) (n lo : ℕ) (L : List Tr) (Out : Ls) (hi : ℕ) : Prop :=
  ∀ (X : List Ent) (Z : List Tr) (st : List Ent), (∀ e ∈ X, lo < e.pl) → ∃ X' : List Ent, (∀ e ∈ X', hi ≤ e.pl) ∧ runL n (X ++ P :: st) (L ++ Z) = Out ++ runL (n + L.length) (X' ++ P :: st) Z

theorem drop_all {x : ℕ} {P : Ent} {st : List Ent} (hP : P.pl ≤ x) : ∀ X : List Ent, (∀ e ∈ X, x < e.pl) → (X ++ P :: st).dropWhile (fun e => decide (x < e.pl)) = P :: st
  | [], _ => by simp [List.dropWhile, Nat.not_lt.mpr hP]
  | e :: X, h => by
    rw [List.cons_append, List.dropWhile_cons_of_pos (by simpa using h e List.mem_cons_self)]
    exact drop_all hP X fun e m => h e (List.mem_cons_of_mem _ m)
variable {P : Ent} {n lo hi : ℕ} {L L' : List Tr} {O O' : Ls}
theorem Ch.nil : Ch P n lo [] [] (lo+1) := fun X Z st h => ⟨X, fun e m => h e m, rfl⟩
theorem Ch.mono (h : Ch P n lo L O hi) {hi' lo' : ℕ} (l : hi' ≤ hi) (l' : lo ≤ lo') : Ch P n lo' L O hi' := fun X Z st a => by
  obtain ⟨X', b, c⟩ := h X Z st fun e m => l'.trans_lt (a e m)
  exact ⟨X', fun e m => l.trans (b e m), c⟩
theorem Ch.app (h : Ch P n lo L O hi) {lo' hi' : ℕ} (k : Ch P (n + L.length) lo' L' O' hi') (l : lo' < hi) : Ch P n lo (L ++ L') (O ++ O') hi' := fun X Z st a => by
  obtain ⟨X', b, c⟩ := h X (L' ++ Z) st a
  obtain ⟨X'', b', c'⟩ := k X' Z st fun e m => l.trans_le (b e m)
  exact ⟨X'', b', by rw [List.append_assoc, c, c', List.append_assoc, List.length_append, Nat.add_assoc]⟩
/-- A row with its children. -/
theorem Ch.node {l : Lab} {x f lo' hi' : ℕ} (hP : P.pl ≤ x) (hx : x ≤ lo) (hs : (ent n l [P]).st ≠ 2) (k : Ch (ent n l [P]) (n+1) lo' L O hi') (h₁ : hi ≤ n) (h₂ : hi ≤ hi') :
    Ch P n lo ((l, x, f) :: L) (((ent n l [P]).dep, l) :: O) hi := fun X Z st a => by
  obtain ⟨X', b, c⟩ := k [] Z (P :: st) (by simp)
  refine ⟨X' ++ [ent n l [P]], fun e m => ?_, ?_⟩
  · rcases List.mem_append.mp m with m | m
    · exact h₂.trans (b e m)
    · rw [List.mem_singleton.mp m]; exact h₁
  · rw [List.cons_append, runL, drop_all hP X fun e m => hx.trans_lt (a e m)]
    show (if (ent n l [P]).st = 2 then [] else [((ent n l [P]).dep, l)]) ++ runL (n+1) (ent n l [P] :: P :: st) (L ++ Z) = _
    rw [if_neg hs, show ent n l [P] :: P :: st = [] ++ ent n l [P] :: P :: st from rfl, c]
    simp [Nat.add_assoc, Nat.add_comm 1]
/-- Rows in a section that is left out. -/
theorem run_out {R : Ent} (hR : R.st = 2) : ∀ (L Z : List Tr) (n : ℕ) (X st : List Ent), R.pl ≤ n → (∀ r ∈ L, R.pl ≤ r.2.1) → (∀ e ∈ X, e.st = 2 ∧ R.pl ≤ e.pl) →
    ∃ X' : List Ent, (∀ e ∈ X', e.st = 2 ∧ R.pl ≤ e.pl) ∧ runL n (X ++ R :: st) (L ++ Z) = runL (n + L.length) (X' ++ R :: st) Z
  | [], Z, n, X, st, _, _, hX => ⟨X, hX, rfl⟩
  | (l, x, f) :: L, Z, n, X, st, hn, hL, hX => by
    have hx : R.pl ≤ x := hL _ List.mem_cons_self
    obtain ⟨Y, hY, e⟩ : ∃ Y : List Ent, (∀ e ∈ Y, e.st = 2 ∧ R.pl ≤ e.pl) ∧ (X ++ R :: st).dropWhile (fun e => decide (x < e.pl)) = Y ++ R :: st := by
      clear hL
      induction X with
      | nil => exact ⟨[], by simp, by simp [List.dropWhile, Nat.not_lt.mpr hx]⟩
      | cons y X ih =>
        by_cases c : x < y.pl
        · rw [List.cons_append, List.dropWhile_cons_of_pos (by simpa using c)]
          exact ih fun e m => hX e (List.mem_cons_of_mem _ m)
        · rw [List.cons_append, List.dropWhile_cons_of_neg (by simpa using c)]
          exact ⟨y :: X, hX, rfl⟩
    have h2 : (ent n l (Y ++ R :: st)).st = 2 ∧ (ent n l (Y ++ R :: st)).pl = n := by
      cases Y with
      | nil => exact ⟨by simp [ent, hR], rfl⟩
      | cons y Y => exact ⟨by simp [ent, (hY y List.mem_cons_self).1], rfl⟩
    obtain ⟨X', a, b⟩ := run_out hR L Z (n+1) (ent n l (Y ++ R :: st) :: Y) st (by omega) (fun r m => hL r (List.mem_cons_of_mem _ m)) (by
      intro e m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨h2.1, by rw [h2.2]; exact hn⟩
      · exact hY e m)
    refine ⟨X', a, ?_⟩
    rw [List.cons_append, runL, e]
    show (if (ent n l (Y ++ R :: st)).st = 2 then [] else _) ++ _ = _
    rw [if_pos h2.1, List.nil_append]
    rw [List.cons_append] at b
    rw [b]; simp [Nat.add_assoc, Nat.add_comm 1]
/-- A repeated row with its section. -/
theorem Ch.out {l : Lab} {x f : ℕ} (hP : P.pl ≤ x) (hx : x ≤ lo) (hs : P.st = 1) (hl : l = .nc ∨ l = .nb) (hL : ∀ r ∈ L, n ≤ r.2.1) : Ch P n lo ((l, x, f) :: L) [] n := fun X Z st a => by
  have h2 : (ent n l [P]).st = 2 := by simp [ent, hs, hl]
  obtain ⟨X', b, c⟩ := run_out h2 L Z (n+1) [] (P :: st) (by simp [ent]) (by simpa [ent] using hL) (by simp)
  refine ⟨X' ++ [ent n l [P]], fun e m => ?_, ?_⟩
  · rcases List.mem_append.mp m with m | m
    · simpa [ent] using (b e m).2
    · rw [List.mem_singleton.mp m]; simp [ent]
  · rw [List.cons_append, runL, drop_all hP X fun e m => hx.trans_lt (a e m)]
    show (if (ent n l [P]).st = 2 then [] else [((ent n l [P]).dep, l)]) ++ runL (n+1) (ent n l [P] :: P :: st) (L ++ Z) = _
    rw [if_pos h2, show ent n l [P] :: P :: st = [] ++ ent n l [P] :: P :: st from rfl, List.nil_append, c]
    simp [Nat.add_assoc, Nat.add_comm 1]

/-! ### The parts of a content -/

theorem ent_n {l : Lab} (h : P.st ≠ 2) (hl : l ≠ .k) (h' : P.st = 1 → l ≠ .nc ∧ l ≠ .nb) : ent n l [P] = ⟨n, P.dep+1, 0⟩ := by
  have : ¬ (P.st = 2 ∨ P.st = 1 ∧ (l = .nc ∨ l = .nb)) := by rintro (a | ⟨a, b⟩); exacts [h a, by have := h' a; tauto]
  simp [ent, hl, this]
/-- A row with children that is not a kid row. -/
theorem Ch.nd {l : Lab} {x f lo' hi' : ℕ} (h : P.st ≠ 2) (hl : l ≠ .k) (h' : P.st = 1 → l ≠ .nc ∧ l ≠ .nb) (hP : P.pl ≤ x) (hx : x ≤ lo) (k : Ch ⟨n, P.dep+1, 0⟩ (n+1) lo' L O hi')
    (h₁ : hi ≤ n) (h₂ : hi ≤ hi') : Ch P n lo ((l, x, f) :: L) ((P.dep+1, l) :: O) hi := by
  have e := ent_n (n := n) h hl h'
  have := Ch.node (P := P) (n := n) (l := l) (f := f) (hi := hi) hP hx (by rw [e]; simp) (by rw [e]; exact k) h₁ h₂
  rwa [e] at this
theorem Ch.leaf {l : Lab} {x f : ℕ} (h : P.st ≠ 2) (hl : l ≠ .k) (h' : P.st = 1 → l ≠ .nc ∧ l ≠ .nb) (hP : P.pl ≤ x) (hx : x ≤ lo) : Ch P n lo [(l, x, f)] [(P.dep+1, l)] n :=
  Ch.nd h hl h' hP hx (Ch.nil (lo := n)) le_rfl (Nat.le_succ n)

theorem run_pd (h : P.st ≠ 2) {m c : ℕ} (hm : P.pl = m) : ∀ (j n : ℕ), m < n → Ch P n m (pd m c j) (fl (P.dep+1) (pad j)) (n+4+6*j) := by
  have go : ∀ {l : Lab} {f n lo : ℕ}, l ≠ .k → l ≠ .nc → l ≠ .nb → m ≤ lo → Ch P n lo [(l, m, f)] [(P.dep+1, l)] n := fun a b c d => .leaf h a (fun _ => ⟨b, c⟩) hm.le d
  intro j
  induction j with
  | zero =>
    intro n l
    exact ((((go (l := .n) (f := 0) (n := n) (lo := m) (by simp) (by simp) (by simp) le_rfl).app (go (l := .b) (f := c) (lo := m) (by simp) (by simp) (by simp) le_rfl) l).app
      (go (l := .n) (f := 0) (lo := m) (by simp) (by simp) (by simp) le_rfl) (by simp; omega)).app (go (l := .c) (f := c) (lo := m) (by simp) (by simp) (by simp) le_rfl) (by simp; omega)).app
      (go (l := .n) (f := 0) (lo := m) (by simp) (by simp) (by simp) le_rfl) (by simp; omega)
  | succ j ih =>
    intro n l
    have := ((((((ih n l).app (go (l := .c) (f := c) (lo := m) (by simp) (by simp) (by simp) le_rfl) (by omega)).app
      (go (l := .n) (f := 0) (lo := m) (by simp) (by simp) (by simp) le_rfl) (by omega)).app (go (l := .b) (f := c) (lo := m) (by simp) (by simp) (by simp) le_rfl) (by simp; omega)).app
      (go (l := .n) (f := 0) (lo := m) (by simp) (by simp) (by simp) le_rfl) (by simp; omega)).app (go (l := .c) (f := c) (lo := m) (by simp) (by simp) (by simp) le_rfl) (by simp; omega)).app
      (go (l := .n) (f := 0) (lo := m) (by simp) (by simp) (by simp) le_rfl) (by simp; omega)
    have := this.mono (hi' := n+4+6*(j+1)) (lo' := m) (by simp [pd_len]; omega) le_rfl
    simpa [pd, pad, fl_app, fl] using this

theorem run_lr : ∀ (F : Frt) {P : Ent} {n lo : ℕ}, Pure F → P.st ≠ 2 → P.pl ≤ lo → P.pl < n → Ch P n lo (lr P.pl n F) (fl (P.dep+1) F) (P.pl+1)
  | .nil, P, n, lo, _, _, h, _ => Ch.nil.mono (by omega) le_rfl
  | .cons l k r, P, n, lo, ⟨e, hk, hr⟩, h, h', h'' => by
    subst e
    have a := Ch.nd (P := P) (n := n) (l := .n) (x := P.pl) (f := 0) (hi := n) h (by simp) (by simp) le_rfl h' (run_lr k (P := ⟨n, P.dep+1, 0⟩) (n := n+1) (lo := n) hk (by simp) le_rfl (Nat.lt_succ_self n)) le_rfl (Nat.le_succ n)
    refine a.app (lo' := P.pl) ?_ h''
    rw [show n + ((Lab.n, P.pl, 0) :: lr n (n+1) k).length = n + 1 + fsz k by simp [lr_len]; omega]
    exact run_lr r hr h le_rfl (by omega)

/-- What is to be shown for the content of e. -/
def Rd (e : Expr) : Prop := ∀ (P : Ent) (c : ℕ), P.st = 0 → Ch P (P.pl+1) P.pl (ct e c P.pl) (fl (P.dep+1) (cE e)) (P.pl+1)

section
variable {a b : Expr} (ha : Rd a) (hb : Rd b)
include ha hb
theorem run_pk (P : Ent) (c j : ℕ) (h : P.st = 0) :
    Ch P (P.pl+1) P.pl (pk (ct a) (ct b) (sz a) c P.pl j) (fl (P.dep+1) (pad j ++ .cons .nc (cE a) (.cons .nb (cE b) .nil))) (P.pl+1) := by
  have h2 : P.st ≠ 2 := by simp [h]
  have p := run_pd h2 (m := P.pl) (c := c) rfl j (P.pl+1) (Nat.lt_succ_self _)
  have A := ha ⟨P.pl+6+6*j, P.dep+1, 0⟩ (P.pl+4+6*j) rfl
  have B := hb ⟨P.pl+7+6*j+sz a, P.dep+1, 0⟩ (P.pl+2+6*j) rfl
  have A := Ch.nd (P := P) (l := .nc) (x := P.pl+4+6*j) (f := 0) (lo := P.pl+4+6*j) (hi := P.pl+6+6*j) h2 (by simp) (by simp [h]) (by omega) le_rfl A le_rfl (Nat.le_succ _)
  have B := Ch.nd (P := P) (l := .nb) (x := P.pl+2+6*j) (f := 0) (lo := P.pl+2+6*j) (hi := P.pl+1) h2 (by simp) (by simp [h]) (by omega) le_rfl B (by omega) (by simp; omega)
  have l₁ : P.pl+1 + (pd P.pl c j).length = P.pl+6+6*j := by rw [pd_len]; omega
  have r₁ := p.app (by rw [l₁]; exact A) (by omega)
  have r₂ := r₁.app (L' := (.nb, P.pl+2+6*j, 0) :: ct b (P.pl+2+6*j) (P.pl+7+6*j+sz a)) (by
    rw [show P.pl+1 + (pd P.pl c j ++ (Lab.nc, P.pl+4+6*j, 0) :: ct a (P.pl+4+6*j) (P.pl+6+6*j)).length = P.pl+7+6*j+sz a by simp [pd_len, ct_len]; omega]; exact B) (by omega)
  simpa [pk, fl_app, fl] using r₂
omit ha hb in
theorem run_pk' (P : Ent) (c j : ℕ) (h : P.st = 1) :
    Ch P (P.pl+1) P.pl (pk (ct a) (ct b) (sz a) c P.pl j) (fl (P.dep+1) (pad j)) (P.pl+1) := by
  have p := run_pd (P := P) (by simp [h]) (m := P.pl) (c := c) rfl j (P.pl+1) (Nat.lt_succ_self _)
  have A : Ch P (P.pl+6+6*j) (P.pl+4+6*j) ((.nc, P.pl+4+6*j, 0) :: ct a (P.pl+4+6*j) (P.pl+6+6*j)) [] (P.pl+6+6*j) := Ch.out (by omega) le_rfl h (.inl rfl) (ct_ge a _ _)
  have B : Ch P (P.pl+7+6*j+sz a) (P.pl+2+6*j) ((.nb, P.pl+2+6*j, 0) :: ct b (P.pl+2+6*j) (P.pl+7+6*j+sz a)) [] (P.pl+7+6*j+sz a) := Ch.out (by omega) le_rfl h (.inr rfl) (ct_ge b _ _)
  have l₁ : P.pl+1 + (pd P.pl c j).length = P.pl+6+6*j := by rw [pd_len]; omega
  have r₁ := p.app (by rw [l₁]; exact A) (by omega)
  have r₂ := r₁.app (L' := (.nb, P.pl+2+6*j, 0) :: ct b (P.pl+2+6*j) (P.pl+7+6*j+sz a)) (by
    rw [show P.pl+1 + (pd P.pl c j ++ (Lab.nc, P.pl+4+6*j, 0) :: ct a (P.pl+4+6*j) (P.pl+6+6*j)).length = P.pl+7+6*j+sz a by simp [pd_len, ct_len]; omega]; exact B) (by omega)
  simpa [pk] using r₂.mono (hi' := P.pl+1) (by omega) le_rfl
end

mutual
  theorem run_ct {i : ℕ} : ∀ e : Expr, Printable i e → Rd e
    | .seed, _, P, c, h => by
      have h2 : P.st ≠ 2 := by simp [h]
      have x₁ := Ch.leaf (P := ⟨P.pl+2, P.dep+2, 0⟩) (n := P.pl+3) (lo := P.pl+2) (l := .g) (x := P.pl+2) (f := P.pl+1) (by simp) (by simp) (by simp) le_rfl le_rfl
      have x₂ := Ch.leaf (P := ⟨P.pl+2, P.dep+2, 0⟩) (n := P.pl+4) (lo := P.pl+2) (l := .nb) (x := P.pl+2) (f := 0) (by simp) (by simp) (by simp) le_rfl le_rfl
      have y := Ch.nd (P := ⟨P.pl+1, P.dep+1, 0⟩) (n := P.pl+2) (l := .b) (x := P.pl+1) (f := c) (lo := P.pl+1) (hi := P.pl+2) (by simp) (by simp) (by simp) le_rfl le_rfl (x₁.app x₂ (by simp)) le_rfl (by simp)
      have z := Ch.nd (P := P) (n := P.pl+1) (l := .a) (x := P.pl) (f := c) (lo := P.pl) (hi := P.pl+1) h2 (by simp) (by simp) le_rfl le_rfl y le_rfl (by simp)
      simpa [ct, cE, fp, pc, fl] using z
    | .move j a b s, hp, P, c, h => by
      simp only [Printable] at hp
      have h2 : P.st ≠ 2 := by simp [h]
      have ha := run_ct a hp.2.1
      have hb := run_ct b hp.2.2.1
      have K := run_pk ha hb ⟨P.pl+1+sz a, P.dep+1, 0⟩ c j rfl
      have K := Ch.nd (P := P) (n := P.pl+1+sz a) (l := .a) (x := P.pl) (f := c) (lo := P.pl) (hi := P.pl+1) h2 (by simp) (by simp) le_rfl le_rfl K (by omega) (by simp; omega)
      have r₁ := (ha P c h).app (by rw [ct_len]; exact K) (Nat.lt_succ_self _)
      have S := run_bk (a := a) (b := b) (j := j) s hp.2.2.2 P c (P.pl+1+sz a+(8 + 6 * j + sz a + sz b)) h (by omega)
      have r₂ := r₁.app (L' := bk (ct a) (ct b) (sz a) (8 + 6 * j + sz a + sz b) j s c P.pl (P.pl+1+sz a+(8 + 6 * j + sz a + sz b))) (by
        rw [show P.pl + 1 + (ct a c P.pl ++ (Lab.a, P.pl, c) :: pk (ct a) (ct b) (sz a) c (P.pl+1+sz a) j).length = P.pl+1+sz a+(8 + 6 * j + sz a + sz b) by
          simp [ct_len, pk_len (ct_len a) (ct_len b)]; omega]
        exact S) (Nat.lt_succ_self _)
      simpa [ct, cE, pc_move, KA, fl_app, fl] using r₂
  theorem run_bk {i : ℕ} {a b : Expr} {j : ℕ} : ∀ s : Cnf, PrintableSum i s → ∀ (P : Ent) (c q : ℕ), P.st = 0 → P.pl < q →
      Ch P q P.pl (bk (ct a) (ct b) (sz a) (8 + 6 * j + sz a + sz b) j s c P.pl q) (fl (P.dep+2) (bl j s)) (P.pl+1)
    | [], _, _, _, _, _, _ => by simp only [bk, bl, fl]; exact Ch.nil
    | (none, _) :: _, hp, _, _, _, _, _ => by simp [PrintableSum] at hp
    | (some u, f) :: s, hp, P, c, q, h, hq => by
      simp only [PrintableSum] at hp
      have h2 : P.st ≠ 2 := by simp [h]
      have K := run_pk' (a := a) (b := b) ⟨q, P.dep+2, 1⟩ c j rfl
      have U := run_ct u hp.1 ⟨q+(8 + 6 * j + sz a + sz b), P.dep+3, 0⟩ q rfl
      have U := Ch.nd (P := ⟨q, P.dep+2, 1⟩) (n := q+(8 + 6 * j + sz a + sz b)) (l := .n) (x := q) (f := 0) (lo := q) (hi := q+1) (by simp) (by simp) (by simp) le_rfl le_rfl U (by omega) (by simp)
      have r₁ := K.app (by rw [show q + 1 + (pk (ct a) (ct b) (sz a) c q j).length = q+(8 + 6 * j + sz a + sz b) by rw [pk_len (ct_len a) (ct_len b)]; omega]; exact U) (Nat.lt_succ_self _)
      have V := run_lr (lk f.val) (P := ⟨q, P.dep+2, 1⟩) (n := q+(8 + 6 * j + sz a + sz b)+1+sz u) (lo := q) (pure_lk _) (by simp) le_rfl (by simp; omega)
      have r₂ := r₁.app (L' := lr q (q+(8 + 6 * j + sz a + sz b)+1+sz u) (lk f.val)) (by
        rw [show q + 1 + (pk (ct a) (ct b) (sz a) c q j ++ (Lab.n, q, 0) :: ct u q (q+(8 + 6 * j + sz a + sz b))).length = q+(8 + 6 * j + sz a + sz b)+1+sz u by
          simp [ct_len, pk_len (ct_len a) (ct_len b)]; omega]
        exact V) (Nat.lt_succ_self _)
      have e : ent q .k [P] = ⟨q, P.dep+2, 1⟩ := by simp [ent, h]
      have N := Ch.node (P := P) (n := q) (l := .k) (x := P.pl) (f := c) (lo := P.pl) (hi := P.pl+1) le_rfl le_rfl (by rw [e]; simp) (by rw [e]; exact r₂) hq (by simp; omega)
      rw [e] at N
      have R := run_bk (a := a) (b := b) (j := j) s hp.2 P c (q + ((8 + 6 * j + sz a + sz b) + (1 + sz u + fsz (lk f.val)))) h (by omega)
      have r₃ := N.app (L' := bk (ct a) (ct b) (sz a) (8 + 6 * j + sz a + sz b) j s c P.pl (q + ((8 + 6 * j + sz a + sz b) + (1 + sz u + fsz (lk f.val))))) (by
        convert R using 1
        simp [ct_len, lr_len, pk_len (ct_len a) (ct_len b)]; omega) (Nat.lt_succ_self _)
      simpa [bk, bl_some, fl_app, fl, cE] using r₃
end

/-- **The reader with given labels reads the forest.** -/
theorem run_all {i : ℕ} {e : Expr} (h : Printable i e) : runL 4 [] ((.n, 3, 0) :: ct e 3 4) = fl 0 (.cons .n (cE e) .nil) := by
  obtain ⟨X', _, k⟩ := run_ct e h ⟨4, 0, 0⟩ 3 rfl [] [] [] (by simp)
  simp only [List.nil_append, List.append_nil] at k
  show [(0, Lab.n)] ++ runL 5 [⟨4, 0, 0⟩] (ct e 3 4) = _
  rw [k]; simp [runL, fl]

end LogicUnity.CrossRepo.MixedRows
